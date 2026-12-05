module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen M. McGovern, "Adaptive Step
   Selection for a Filtered Implicit Method", arXiv:2504.00405,
   https://arxiv.org/abs/2504.00405, DOI: https://doi.org/10.1007/s10915-025-02861-w. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00405.CurvatureAndFilters

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Adaptive Step Pre-Filter for Filtered Implicit Euler

Formalization of Section 3.1 ("Adaptive Step Pre-filter", `arXiv:2504.00405`,
`ex_article.tex`, lines 143–211) of S. M. McGovern,
*Adaptive Step Selection for a Filtered Implicit Method*: the variable-step pre-filter
coefficient `adaptiveAlpha`, the pre-filtered Implicit Euler residual `preFilteredDefect`
and its variable-step multistep expansion, Taylor expansion coefficients around `t_{n+1}`,
the sharp `iff` characterization of second-order polynomial exactness together with exact
cubic non-vanishing, and Banach-space `C³` local truncation and nonlinear one-step error
bounds.

## Main declarations

* **Adaptive pre-filter coefficient**:
  `Papers.arxiv_2504_00405.adaptiveAlpha`,
  `Papers.arxiv_2504_00405.adaptiveAlpha_def`,
  `Papers.arxiv_2504_00405.adaptiveAlpha_zero_right`,
  `Papers.arxiv_2504_00405.adaptiveAlpha_pos`,
  `Papers.arxiv_2504_00405.adaptiveAlpha_nonneg`,
  `Papers.arxiv_2504_00405.adaptiveAlpha_mul_left`,
  `Papers.arxiv_2504_00405.adaptiveAlpha_const_step`.
* **Pre-filtered Implicit Euler residual & multistep equivalence**:
  `Papers.arxiv_2504_00405.preFilteredDefect`,
  `Papers.arxiv_2504_00405.preFilteredDefect_def`,
  `Papers.arxiv_2504_00405.preFilteredDefect_zero`,
  `Papers.arxiv_2504_00405.preFilteredDefect_neg`,
  `Papers.arxiv_2504_00405.preFilteredDefect_add`,
  `Papers.arxiv_2504_00405.preFilteredDefect_sub`,
  `Papers.arxiv_2504_00405.preFilteredDefect_smul`,
  `Papers.arxiv_2504_00405.map_preFilteredDefect`,
  `Papers.arxiv_2504_00405.preFilteredDefect_eq_zero_iff_isImplicitEulerStep`,
  `Papers.arxiv_2504_00405.preFilteredDefect_eq_multistep`,
  `Papers.arxiv_2504_00405.preFilteredDefect_one_const_step_eq_iePre2`,
  `Papers.arxiv_2504_00405.preFilteredDefect_adaptiveAlpha_const_step_eq_iePre2`.
* **Taylor expansion coefficients around `t_{n+1}`**:
  `Papers.arxiv_2504_00405.preFilter_taylorCoeff_zero`,
  `Papers.arxiv_2504_00405.preFilter_taylorCoeff_one`,
  `Papers.arxiv_2504_00405.preFilterTaylorCoeffTwo`,
  `Papers.arxiv_2504_00405.preFilterTaylorCoeffTwo_def`,
  `Papers.arxiv_2504_00405.preFilterTaylorCoeffTwo_eq`,
  `Papers.arxiv_2504_00405.preFilterTaylorCoeffTwo_eq_zero_iff`,
  `Papers.arxiv_2504_00405.preFilterTaylorCoeffTwo_adaptiveAlpha`.
* **Second-order polynomial exactness & cubic non-vanishing**:
  `Papers.arxiv_2504_00405.preFilteredDefect_const`,
  `Papers.arxiv_2504_00405.preFilteredDefect_centered_linear`,
  `Papers.arxiv_2504_00405.preFilteredDefect_centered_affine`,
  `Papers.arxiv_2504_00405.preFilteredDefect_affine`,
  `Papers.arxiv_2504_00405.preFilteredDefect_centered_sq_smul`,
  `Papers.arxiv_2504_00405.preFilteredDefect_centered_quadratic_eq`,
  `Papers.arxiv_2504_00405.preFilteredDefect_adaptiveAlpha_centered_quadratic`,
  `Papers.arxiv_2504_00405.preFilteredDefect_adaptiveAlpha_quadratic`,
  `Papers.arxiv_2504_00405.preFilteredDefect_poly_degree_le_two_eq_zero_iff`,
  `Papers.arxiv_2504_00405.preFilteredDefect_adaptiveAlpha_centered_cube`,
  `Papers.arxiv_2504_00405.preFilteredDefect_adaptiveAlpha_centered_cube_lt_zero`,
  `Papers.arxiv_2504_00405.preFilteredDefect_adaptiveAlpha_centered_cube_ne_zero`,
  `Papers.arxiv_2504_00405.not_forall_degree_le_three_preFilteredDefect_eq_zero`.
* **Banach-space `C³` truncation & nonlinear one-step error bounds**:
  `Papers.arxiv_2504_00405.norm_preFilteredDefect_adaptiveAlpha_le_exact`,
  `Papers.arxiv_2504_00405.norm_preFilteredDefect_adaptiveAlpha_le`,
  `Papers.arxiv_2504_00405.norm_sub_isImplicitEulerStep_adaptiveAlpha_exact_le`,
  `Papers.arxiv_2504_00405.norm_sub_isImplicitEulerStep_adaptiveAlpha_le`,
  `Papers.arxiv_2504_00405.existsUnique_isImplicitEulerStep_adaptiveAlpha`.

## Source correspondence

* `ex_article.tex`, Section 3.1 (`\label{sec:main}`,
  *Adaptive Step Pre-filter*, lines 143–211):
  - Proposition 1 (lines 146–150) and constant-step reduction (line 210):
    `adaptiveAlpha`, `adaptiveAlpha_const_step`, `preFilterTaylorCoeffTwo_eq_zero_iff`,
    `preFilteredDefect_poly_degree_le_two_eq_zero_iff`.
  - Equivalent variable-step multistep form (lines 153–161):
    `preFilteredDefect`, `preFilteredDefect_eq_zero_iff_isImplicitEulerStep`,
    `preFilteredDefect_eq_multistep`, `preFilteredDefect_one_const_step_eq_iePre2`.
  - Taylor expansion around `t_{n+1}` (lines 163–208):
    `preFilter_taylorCoeff_zero`, `preFilter_taylorCoeff_one`, `preFilterTaylorCoeffTwo`,
    `preFilterTaylorCoeffTwo_eq`, `preFilterTaylorCoeffTwo_eq_zero_iff`.
  - Local truncation order `O((k_n + k_{n-1} + k_{n-2})^3)` and second-order local error
    (line 210): `norm_preFilteredDefect_adaptiveAlpha_le_exact`,
    `norm_preFilteredDefect_adaptiveAlpha_le`,
    `norm_sub_isImplicitEulerStep_adaptiveAlpha_exact_le`,
    `norm_sub_isImplicitEulerStep_adaptiveAlpha_le`,
    `existsUnique_isImplicitEulerStep_adaptiveAlpha`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_00405

open Polynomial

/-! ### Adaptive Pre-Filter Coefficient -/

section AdaptiveAlpha

/-- Adaptive pre-filter coefficient `α_n = k_n ^ 2 / (k_nm1 * k_nm2)` for variable-step
pre-filtered Implicit Euler time integration. -/
noncomputable def adaptiveAlpha (k_nm2 k_nm1 k_n : ℝ) : ℝ :=
  k_n ^ 2 / (k_nm1 * k_nm2)

/-- Definitional unfolding of `adaptiveAlpha`. -/
lemma adaptiveAlpha_def (k_nm2 k_nm1 k_n : ℝ) :
    adaptiveAlpha k_nm2 k_nm1 k_n = k_n ^ 2 / (k_nm1 * k_nm2) := rfl

@[simp, grind =] lemma adaptiveAlpha_zero_right (k_nm2 k_nm1 : ℝ) :
    adaptiveAlpha k_nm2 k_nm1 0 = 0 := by
  simp [adaptiveAlpha_def]

/-- Strict positivity of `adaptiveAlpha k_nm2 k_nm1 k_n` for positive step sizes
`0 < k_nm2`, `0 < k_nm1`, and `0 < k_n`. -/
theorem adaptiveAlpha_pos {k_nm2 k_nm1 k_n : ℝ}
    (hk_nm2 : 0 < k_nm2) (hk_nm1 : 0 < k_nm1) (hk_n : 0 < k_n) :
    0 < adaptiveAlpha k_nm2 k_nm1 k_n := by
  rw [adaptiveAlpha_def]
  positivity

/-- Nonnegativity of `adaptiveAlpha k_nm2 k_nm1 k_n` when `0 ≤ k_nm2` and `0 ≤ k_nm1`. -/
theorem adaptiveAlpha_nonneg {k_nm2 k_nm1 k_n : ℝ}
    (hk_nm2 : 0 ≤ k_nm2) (hk_nm1 : 0 ≤ k_nm1) :
    0 ≤ adaptiveAlpha k_nm2 k_nm1 k_n := by
  rw [adaptiveAlpha_def]
  positivity

/-- Scale invariance of `adaptiveAlpha` under simultaneous nonzero rescaling of all three
step sizes. -/
theorem adaptiveAlpha_mul_left {h : ℝ} (hh : h ≠ 0) (k_nm2 k_nm1 k_n : ℝ) :
    adaptiveAlpha (h * k_nm2) (h * k_nm1) (h * k_n) = adaptiveAlpha k_nm2 k_nm1 k_n := by
  rw [adaptiveAlpha_def, adaptiveAlpha_def,
    show (h * k_n) ^ 2 = h ^ 2 * k_n ^ 2 by ring,
    show (h * k_nm1) * (h * k_nm2) = h ^ 2 * (k_nm1 * k_nm2) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 hh)]

/-- Constant-step reduction `adaptiveAlpha k k k = 1` for `k ≠ 0`. -/
@[simp, grind =] theorem adaptiveAlpha_const_step {k : ℝ} (hk : k ≠ 0) :
    adaptiveAlpha k k k = 1 := by
  rw [adaptiveAlpha_def, sq, div_self (mul_ne_zero hk hk)]

end AdaptiveAlpha

/-! ### Pre-Filtered Implicit Euler Residual and Multistep Equivalence -/

section PreFilteredDefect

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Pre-filtered Implicit Euler residual
`(y_np1 - preFilter α_n k_nm2 k_nm1 y_nm2 y_nm1 y_n) - k_n • dy_np1`. -/
noncomputable def preFilteredDefect (α_n k_nm2 k_nm1 k_n : ℝ)
    (y_nm2 y_nm1 y_n y_np1 dy_np1 : E) : E :=
  (y_np1 - preFilter α_n k_nm2 k_nm1 y_nm2 y_nm1 y_n) - k_n • dy_np1

/-- Definitional unfolding of `preFilteredDefect`. -/
lemma preFilteredDefect_def (α_n k_nm2 k_nm1 k_n : ℝ)
    (y_nm2 y_nm1 y_n y_np1 dy_np1 : E) :
    preFilteredDefect α_n k_nm2 k_nm1 k_n y_nm2 y_nm1 y_n y_np1 dy_np1 =
      (y_np1 - preFilter α_n k_nm2 k_nm1 y_nm2 y_nm1 y_n) - k_n • dy_np1 := rfl

@[simp, grind =] lemma preFilteredDefect_zero (α_n k_nm2 k_nm1 k_n : ℝ) :
    preFilteredDefect α_n k_nm2 k_nm1 k_n (0 : E) 0 0 0 0 = 0 := by
  simp [preFilteredDefect_def]

/-- Negation equivariance of `preFilteredDefect`. -/
lemma preFilteredDefect_neg (α_n k_nm2 k_nm1 k_n : ℝ)
    (y_nm2 y_nm1 y_n y_np1 dy_np1 : E) :
    preFilteredDefect α_n k_nm2 k_nm1 k_n (-y_nm2) (-y_nm1) (-y_n) (-y_np1) (-dy_np1) =
      -preFilteredDefect α_n k_nm2 k_nm1 k_n y_nm2 y_nm1 y_n y_np1 dy_np1 := by
  rw [preFilteredDefect_def, preFilteredDefect_def,
    show preFilter α_n k_nm2 k_nm1 (-y_nm2) (-y_nm1) (-y_n) =
      -preFilter α_n k_nm2 k_nm1 y_nm2 y_nm1 y_n by
      simpa using preFilter_sub α_n k_nm2 k_nm1 (0 : E) 0 0 y_nm2 y_nm1 y_n]
  module

/-- Additivity of `preFilteredDefect`. -/
lemma preFilteredDefect_add (α_n k_nm2 k_nm1 k_n : ℝ)
    (y_nm2 y_nm1 y_n y_np1 dy_np1 z_nm2 z_nm1 z_n z_np1 dz_np1 : E) :
    preFilteredDefect α_n k_nm2 k_nm1 k_n
        (y_nm2 + z_nm2) (y_nm1 + z_nm1) (y_n + z_n) (y_np1 + z_np1) (dy_np1 + dz_np1) =
      preFilteredDefect α_n k_nm2 k_nm1 k_n y_nm2 y_nm1 y_n y_np1 dy_np1 +
        preFilteredDefect α_n k_nm2 k_nm1 k_n z_nm2 z_nm1 z_n z_np1 dz_np1 := by
  simp only [preFilteredDefect_def, preFilter_add]
  module

/-- Subtractivity of `preFilteredDefect`. -/
lemma preFilteredDefect_sub (α_n k_nm2 k_nm1 k_n : ℝ)
    (y_nm2 y_nm1 y_n y_np1 dy_np1 z_nm2 z_nm1 z_n z_np1 dz_np1 : E) :
    preFilteredDefect α_n k_nm2 k_nm1 k_n
        (y_nm2 - z_nm2) (y_nm1 - z_nm1) (y_n - z_n) (y_np1 - z_np1) (dy_np1 - dz_np1) =
      preFilteredDefect α_n k_nm2 k_nm1 k_n y_nm2 y_nm1 y_n y_np1 dy_np1 -
        preFilteredDefect α_n k_nm2 k_nm1 k_n z_nm2 z_nm1 z_n z_np1 dz_np1 := by
  simp only [preFilteredDefect_def, preFilter_sub]
  module

/-- Real scalar homogeneity of `preFilteredDefect`. -/
lemma preFilteredDefect_smul (α_n k_nm2 k_nm1 k_n c : ℝ)
    (y_nm2 y_nm1 y_n y_np1 dy_np1 : E) :
    preFilteredDefect α_n k_nm2 k_nm1 k_n
        (c • y_nm2) (c • y_nm1) (c • y_n) (c • y_np1) (c • dy_np1) =
      c • preFilteredDefect α_n k_nm2 k_nm1 k_n y_nm2 y_nm1 y_n y_np1 dy_np1 := by
  simp only [preFilteredDefect_def, preFilter_smul, smul_sub, smul_comm k_n c]

/-- Linear-map naturality of `preFilteredDefect`. -/
lemma map_preFilteredDefect {F : Type*} [AddCommGroup F] [Module ℝ F] (φ : E →ₗ[ℝ] F)
    (α_n k_nm2 k_nm1 k_n : ℝ) (y_nm2 y_nm1 y_n y_np1 dy_np1 : E) :
    φ (preFilteredDefect α_n k_nm2 k_nm1 k_n y_nm2 y_nm1 y_n y_np1 dy_np1) =
      preFilteredDefect α_n k_nm2 k_nm1 k_n
        (φ y_nm2) (φ y_nm1) (φ y_n) (φ y_np1) (φ dy_np1) := by
  simp only [preFilteredDefect_def, map_sub, map_smul, map_preFilter]

/-- Vanishing of `preFilteredDefect` at `f t_np1 y_np1` is equivalent to `IsImplicitEulerStep`
from the pre-filtered state `preFilter α_n k_nm2 k_nm1 y_nm2 y_nm1 y_n`. -/
@[simp, grind =_] theorem preFilteredDefect_eq_zero_iff_isImplicitEulerStep
    {f : ℝ → E → E} {t_np1 α_n k_nm2 k_nm1 k_n : ℝ} {y_nm2 y_nm1 y_n y_np1 : E} :
    preFilteredDefect α_n k_nm2 k_nm1 k_n y_nm2 y_nm1 y_n y_np1 (f t_np1 y_np1) = 0 ↔
      IsImplicitEulerStep f t_np1 k_n (preFilter α_n k_nm2 k_nm1 y_nm2 y_nm1 y_n) y_np1 := by
  rw [preFilteredDefect_def, sub_eq_zero, isImplicitEulerStep_iff]

/-- Variable-step linear multistep expansion of `preFilteredDefect` when `k_nm1 + k_nm2 ≠ 0`. -/
theorem preFilteredDefect_eq_multistep {k_nm2 k_nm1 : ℝ} (hsum : k_nm1 + k_nm2 ≠ 0)
    (α_n k_n : ℝ) (y_nm2 y_nm1 y_n y_np1 dy_np1 : E) :
    preFilteredDefect α_n k_nm2 k_nm1 k_n y_nm2 y_nm1 y_n y_np1 dy_np1 =
      y_np1 + (((α_n - 1) * k_nm2 - k_nm1) / (k_nm1 + k_nm2)) • y_n -
        α_n • y_nm1 + ((α_n * k_nm1) / (k_nm1 + k_nm2)) • y_nm2 - k_n • dy_np1 := by
  rw [preFilteredDefect_def, preFilter_eq_linear_comb]
  have hc : -(1 - α_n * k_nm2 / (k_nm1 + k_nm2)) =
      ((α_n - 1) * k_nm2 - k_nm1) / (k_nm1 + k_nm2) := by
    field_simp [hsum]
    ring
  rw [show y_np1 - ((1 - α_n * k_nm2 / (k_nm1 + k_nm2)) • y_n + α_n • y_nm1 -
        (α_n * k_nm1 / (k_nm1 + k_nm2)) • y_nm2) - k_n • dy_np1 =
      y_np1 + (-(1 - α_n * k_nm2 / (k_nm1 + k_nm2))) • y_n -
        α_n • y_nm1 + ((α_n * k_nm1) / (k_nm1 + k_nm2)) • y_nm2 - k_n • dy_np1 by module,
    hc]

/-- Constant-step identity equating `preFilteredDefect 1 k k k` with `iePre2.multistepDefect`
for `k ≠ 0`. -/
theorem preFilteredDefect_one_const_step_eq_iePre2 (y y' : ℝ → E) (t : ℝ) {k : ℝ}
    (hk : k ≠ 0) :
    preFilteredDefect 1 k k k (y t) (y (t + k)) (y (t + 2 * k)) (y (t + 3 * k))
        (y' (t + 3 * k)) =
      iePre2.multistepDefect y y' t k := by
  rw [preFilteredDefect_def, multistepDefect_iePre2_eq y y' t hk]

/-- Constant-step identity equating `preFilteredDefect (adaptiveAlpha k k k) k k k` with
`iePre2.multistepDefect` for `k ≠ 0`. -/
theorem preFilteredDefect_adaptiveAlpha_const_step_eq_iePre2 (y y' : ℝ → E) (t : ℝ) {k : ℝ}
    (hk : k ≠ 0) :
    preFilteredDefect (adaptiveAlpha k k k) k k k (y t) (y (t + k)) (y (t + 2 * k))
        (y (t + 3 * k)) (y' (t + 3 * k)) =
      iePre2.multistepDefect y y' t k := by
  rw [adaptiveAlpha_const_step hk, preFilteredDefect_one_const_step_eq_iePre2 y y' t hk]

end PreFilteredDefect

/-! ### Taylor Expansion Coefficients Around `t_{n+1}` -/

section TaylorCoefficients

/-- Identical vanishing of the zeroth-order Taylor coefficient of `preFilteredDefect` around
`t_{n+1}` for every filter parameter `α_n : ℝ` when `k_nm1 + k_nm2 ≠ 0`. -/
theorem preFilter_taylorCoeff_zero (α_n : ℝ) {k_nm2 k_nm1 : ℝ} (hsum : k_nm1 + k_nm2 ≠ 0) :
    1 + (((α_n - 1) * k_nm2 - k_nm1) / (k_nm1 + k_nm2)) + (-α_n) +
      ((α_n * k_nm1) / (k_nm1 + k_nm2)) = 0 := by
  field_simp [hsum]
  ring

/-- Identical vanishing of the first-order Taylor coefficient of `preFilteredDefect` around
`t_{n+1}` for every filter parameter `α_n : ℝ` when `k_nm1 + k_nm2 ≠ 0`. -/
theorem preFilter_taylorCoeff_one (α_n k_n : ℝ) {k_nm2 k_nm1 : ℝ}
    (hsum : k_nm1 + k_nm2 ≠ 0) :
    -(((α_n - 1) * k_nm2 - k_nm1) / (k_nm1 + k_nm2)) * k_n + α_n * (k_n + k_nm1) -
      ((α_n * k_nm1) / (k_nm1 + k_nm2)) * (k_n + k_nm1 + k_nm2) - k_n = 0 := by
  field_simp [hsum]
  ring

/-- Second-order Taylor coefficient of `preFilteredDefect` around `t_{n+1}` multiplying
`y''(t_{n+1})`. -/
noncomputable def preFilterTaylorCoeffTwo (α_n k_nm2 k_nm1 k_n : ℝ) : ℝ :=
  (((α_n - 1) * k_nm2 - k_nm1) / (k_nm1 + k_nm2)) * (k_n ^ 2 / 2) -
    α_n * ((k_n + k_nm1) ^ 2 / 2) +
    ((α_n * k_nm1) / (k_nm1 + k_nm2)) * ((k_n + k_nm1 + k_nm2) ^ 2 / 2)

/-- Definitional unfolding of `preFilterTaylorCoeffTwo`. -/
lemma preFilterTaylorCoeffTwo_def (α_n k_nm2 k_nm1 k_n : ℝ) :
    preFilterTaylorCoeffTwo α_n k_nm2 k_nm1 k_n =
      (((α_n - 1) * k_nm2 - k_nm1) / (k_nm1 + k_nm2)) * (k_n ^ 2 / 2) -
        α_n * ((k_n + k_nm1) ^ 2 / 2) +
        ((α_n * k_nm1) / (k_nm1 + k_nm2)) * ((k_n + k_nm1 + k_nm2) ^ 2 / 2) := rfl

/-- Algebraic simplification `preFilterTaylorCoeffTwo α_n k_nm2 k_nm1 k_n =
(α_n * k_nm1 * k_nm2 - k_n ^ 2) / 2` when `k_nm1 + k_nm2 ≠ 0`. -/
theorem preFilterTaylorCoeffTwo_eq {α_n k_nm2 k_nm1 k_n : ℝ}
    (hsum : k_nm1 + k_nm2 ≠ 0) :
    preFilterTaylorCoeffTwo α_n k_nm2 k_nm1 k_n =
      (α_n * k_nm1 * k_nm2 - k_n ^ 2) / 2 := by
  rw [preFilterTaylorCoeffTwo_def]
  field_simp [hsum]
  ring

/-- Characterization of second-order Taylor vanishing: when `k_nm2 ≠ 0`, `k_nm1 ≠ 0`, and
`k_nm1 + k_nm2 ≠ 0`, `preFilterTaylorCoeffTwo α_n k_nm2 k_nm1 k_n = 0` holds if and only if
`α_n = adaptiveAlpha k_nm2 k_nm1 k_n`. -/
theorem preFilterTaylorCoeffTwo_eq_zero_iff {α_n k_nm2 k_nm1 k_n : ℝ}
    (hk_nm2 : k_nm2 ≠ 0) (hk_nm1 : k_nm1 ≠ 0) (hsum : k_nm1 + k_nm2 ≠ 0) :
    preFilterTaylorCoeffTwo α_n k_nm2 k_nm1 k_n = 0 ↔
      α_n = adaptiveAlpha k_nm2 k_nm1 k_n := by
  rw [preFilterTaylorCoeffTwo_eq hsum, adaptiveAlpha_def, div_eq_zero_iff,
    or_iff_left (two_ne_zero' ℝ), sub_eq_zero, mul_assoc,
    eq_div_iff (mul_ne_zero hk_nm1 hk_nm2)]

/-- Vanishing of `preFilterTaylorCoeffTwo` at `adaptiveAlpha k_nm2 k_nm1 k_n` when `k_nm2 ≠ 0`,
`k_nm1 ≠ 0`, and `k_nm1 + k_nm2 ≠ 0`. -/
@[simp, grind =] theorem preFilterTaylorCoeffTwo_adaptiveAlpha {k_nm2 k_nm1 k_n : ℝ}
    (hk_nm2 : k_nm2 ≠ 0) (hk_nm1 : k_nm1 ≠ 0) (hsum : k_nm1 + k_nm2 ≠ 0) :
    preFilterTaylorCoeffTwo (adaptiveAlpha k_nm2 k_nm1 k_n) k_nm2 k_nm1 k_n = 0 :=
  (preFilterTaylorCoeffTwo_eq_zero_iff hk_nm2 hk_nm1 hsum).mpr rfl

end TaylorCoefficients

/-! ### Order-2 Polynomial Exactness and Cubic Non-Vanishing -/

section PolynomialExactness

section VectorValued

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Exact vanishing of `preFilteredDefect` on constant functions for arbitrary `α_n : ℝ` when
`k_nm1 + k_nm2 ≠ 0`. -/
theorem preFilteredDefect_const {k_nm2 k_nm1 : ℝ} (hsum : k_nm1 + k_nm2 ≠ 0)
    (α_n k_n : ℝ) (c₀ : E) :
    preFilteredDefect α_n k_nm2 k_nm1 k_n c₀ c₀ c₀ c₀ 0 = 0 := by
  rw [preFilteredDefect_eq_multistep hsum, smul_zero, sub_zero,
    show c₀ + (((α_n - 1) * k_nm2 - k_nm1) / (k_nm1 + k_nm2)) • c₀ - α_n • c₀ +
        ((α_n * k_nm1) / (k_nm1 + k_nm2)) • c₀ =
      (1 + (((α_n - 1) * k_nm2 - k_nm1) / (k_nm1 + k_nm2)) + (-α_n) +
        ((α_n * k_nm1) / (k_nm1 + k_nm2))) • c₀ by module,
    preFilter_taylorCoeff_zero α_n hsum, zero_smul]

/-- Exact vanishing of `preFilteredDefect` on centered linear functions
`fun t ↦ (t - t_np1) • c₁` for arbitrary `α_n : ℝ` when `k_nm1 + k_nm2 ≠ 0`. -/
theorem preFilteredDefect_centered_linear {t_nm2 t_nm1 t_n t_np1 k_nm2 k_nm1 k_n : ℝ}
    (hn1 : t_nm1 = t_nm2 + k_nm2) (hn : t_n = t_nm1 + k_nm1) (hnp1 : t_np1 = t_n + k_n)
    (hsum : k_nm1 + k_nm2 ≠ 0) (α_n : ℝ) (c₁ : E) :
    preFilteredDefect α_n k_nm2 k_nm1 k_n
        ((t_nm2 - t_np1) • c₁) ((t_nm1 - t_np1) • c₁) ((t_n - t_np1) • c₁)
        ((t_np1 - t_np1) • c₁) c₁ = 0 := by
  rw [preFilteredDefect_eq_multistep hsum,
    show t_np1 - t_np1 = 0 by ring,
    show t_n - t_np1 = -k_n by linarith,
    show t_nm1 - t_np1 = -(k_n + k_nm1) by linarith,
    show t_nm2 - t_np1 = -(k_n + k_nm1 + k_nm2) by linarith,
    zero_smul, zero_add,
    show (((α_n - 1) * k_nm2 - k_nm1) / (k_nm1 + k_nm2)) • ((-k_n) • c₁) -
        α_n • ((-(k_n + k_nm1)) • c₁) +
        ((α_n * k_nm1) / (k_nm1 + k_nm2)) • ((-(k_n + k_nm1 + k_nm2)) • c₁) - k_n • c₁ =
      (-(((α_n - 1) * k_nm2 - k_nm1) / (k_nm1 + k_nm2)) * k_n + α_n * (k_n + k_nm1) -
        ((α_n * k_nm1) / (k_nm1 + k_nm2)) * (k_n + k_nm1 + k_nm2) - k_n) • c₁ by
      simp only [smul_smul]; module,
    preFilter_taylorCoeff_one α_n k_n hsum, zero_smul]

/-- Exact vanishing of `preFilteredDefect` on centered affine functions
`fun t ↦ c₀ + (t - t_np1) • c₁` for arbitrary `α_n : ℝ` when `k_nm1 + k_nm2 ≠ 0`. -/
theorem preFilteredDefect_centered_affine {t_nm2 t_nm1 t_n t_np1 k_nm2 k_nm1 k_n : ℝ}
    (hn1 : t_nm1 = t_nm2 + k_nm2) (hn : t_n = t_nm1 + k_nm1) (hnp1 : t_np1 = t_n + k_n)
    (hsum : k_nm1 + k_nm2 ≠ 0) (α_n : ℝ) (c₀ c₁ : E) :
    preFilteredDefect α_n k_nm2 k_nm1 k_n
        (c₀ + (t_nm2 - t_np1) • c₁) (c₀ + (t_nm1 - t_np1) • c₁) (c₀ + (t_n - t_np1) • c₁)
        (c₀ + (t_np1 - t_np1) • c₁) c₁ = 0 := by
  have h := preFilteredDefect_add α_n k_nm2 k_nm1 k_n c₀ c₀ c₀ c₀ 0
    ((t_nm2 - t_np1) • c₁) ((t_nm1 - t_np1) • c₁) ((t_n - t_np1) • c₁)
    ((t_np1 - t_np1) • c₁) c₁
  rw [preFilteredDefect_const hsum α_n k_n c₀,
    preFilteredDefect_centered_linear hn1 hn hnp1 hsum α_n c₁, add_zero] at h
  simpa using h

/-- Exact vanishing of `preFilteredDefect` on affine functions `fun t ↦ d₀ + t • d₁` for
arbitrary `α_n : ℝ` when `k_nm1 + k_nm2 ≠ 0`. -/
theorem preFilteredDefect_affine {t_nm2 t_nm1 t_n t_np1 k_nm2 k_nm1 k_n : ℝ}
    (hn1 : t_nm1 = t_nm2 + k_nm2) (hn : t_n = t_nm1 + k_nm1) (hnp1 : t_np1 = t_n + k_n)
    (hsum : k_nm1 + k_nm2 ≠ 0) (α_n : ℝ) (d₀ d₁ : E) :
    preFilteredDefect α_n k_nm2 k_nm1 k_n
        (d₀ + t_nm2 • d₁) (d₀ + t_nm1 • d₁) (d₀ + t_n • d₁) (d₀ + t_np1 • d₁) d₁ = 0 := by
  have hshift (t : ℝ) : (d₀ + t_np1 • d₁) + (t - t_np1) • d₁ = d₀ + t • d₁ := by module
  simpa only [hshift] using
    preFilteredDefect_centered_affine hn1 hn hnp1 hsum α_n (d₀ + t_np1 • d₁) d₁

/-- Exact evaluation of `preFilteredDefect` on centered quadratic monomials
`fun t ↦ ((t - t_np1) ^ 2) • c₂` when `k_nm1 + k_nm2 ≠ 0`. -/
theorem preFilteredDefect_centered_sq_smul {t_nm2 t_nm1 t_n t_np1 k_nm2 k_nm1 k_n : ℝ}
    (hn1 : t_nm1 = t_nm2 + k_nm2) (hn : t_n = t_nm1 + k_nm1) (hnp1 : t_np1 = t_n + k_n)
    (hsum : k_nm1 + k_nm2 ≠ 0) (α_n : ℝ) (c₂ : E) :
    preFilteredDefect α_n k_nm2 k_nm1 k_n
        (((t_nm2 - t_np1) ^ 2) • c₂) (((t_nm1 - t_np1) ^ 2) • c₂) (((t_n - t_np1) ^ 2) • c₂)
        (((t_np1 - t_np1) ^ 2) • c₂) 0 =
      (2 * preFilterTaylorCoeffTwo α_n k_nm2 k_nm1 k_n) • c₂ := by
  rw [preFilteredDefect_eq_multistep hsum, preFilterTaylorCoeffTwo_def, smul_zero, sub_zero,
    show (t_np1 - t_np1) ^ 2 = 0 by ring,
    show (t_n - t_np1) ^ 2 = k_n ^ 2 by rw [show t_n - t_np1 = -k_n by linarith]; ring,
    show (t_nm1 - t_np1) ^ 2 = (k_n + k_nm1) ^ 2 by
      rw [show t_nm1 - t_np1 = -(k_n + k_nm1) by linarith]; ring,
    show (t_nm2 - t_np1) ^ 2 = (k_n + k_nm1 + k_nm2) ^ 2 by
      rw [show t_nm2 - t_np1 = -(k_n + k_nm1 + k_nm2) by linarith]; ring,
    zero_smul, zero_add]
  simp only [smul_smul, ← sub_smul, ← add_smul]
  congr 1
  ring

/-- Exact evaluation of `preFilteredDefect` on general vector-valued centered quadratic
functions `fun t ↦ c₀ + (t - t_np1) • c₁ + ((t - t_np1) ^ 2) • c₂` when `k_nm1 + k_nm2 ≠ 0`. -/
theorem preFilteredDefect_centered_quadratic_eq {t_nm2 t_nm1 t_n t_np1 k_nm2 k_nm1 k_n : ℝ}
    (hn1 : t_nm1 = t_nm2 + k_nm2) (hn : t_n = t_nm1 + k_nm1) (hnp1 : t_np1 = t_n + k_n)
    (hsum : k_nm1 + k_nm2 ≠ 0) (α_n : ℝ) (c₀ c₁ c₂ : E) :
    preFilteredDefect α_n k_nm2 k_nm1 k_n
        (c₀ + (t_nm2 - t_np1) • c₁ + ((t_nm2 - t_np1) ^ 2) • c₂)
        (c₀ + (t_nm1 - t_np1) • c₁ + ((t_nm1 - t_np1) ^ 2) • c₂)
        (c₀ + (t_n - t_np1) • c₁ + ((t_n - t_np1) ^ 2) • c₂)
        (c₀ + (t_np1 - t_np1) • c₁ + ((t_np1 - t_np1) ^ 2) • c₂) c₁ =
      (2 * preFilterTaylorCoeffTwo α_n k_nm2 k_nm1 k_n) • c₂ := by
  have h := preFilteredDefect_add α_n k_nm2 k_nm1 k_n
    (c₀ + (t_nm2 - t_np1) • c₁) (c₀ + (t_nm1 - t_np1) • c₁)
    (c₀ + (t_n - t_np1) • c₁) (c₀ + (t_np1 - t_np1) • c₁) c₁
    (((t_nm2 - t_np1) ^ 2) • c₂) (((t_nm1 - t_np1) ^ 2) • c₂)
    (((t_n - t_np1) ^ 2) • c₂) (((t_np1 - t_np1) ^ 2) • c₂) 0
  rw [preFilteredDefect_centered_affine hn1 hn hnp1 hsum α_n c₀ c₁,
    preFilteredDefect_centered_sq_smul hn1 hn hnp1 hsum α_n c₂, zero_add] at h
  simpa using h

/-- Exactness of `preFilteredDefect (adaptiveAlpha k_nm2 k_nm1 k_n)` on vector-valued centered
quadratic functions `fun t ↦ c₀ + (t - t_np1) • c₁ + ((t - t_np1) ^ 2) • c₂` when `k_nm2 ≠ 0`,
`k_nm1 ≠ 0`, and `k_nm1 + k_nm2 ≠ 0`. -/
theorem preFilteredDefect_adaptiveAlpha_centered_quadratic
    {t_nm2 t_nm1 t_n t_np1 k_nm2 k_nm1 k_n : ℝ}
    (hn1 : t_nm1 = t_nm2 + k_nm2) (hn : t_n = t_nm1 + k_nm1) (hnp1 : t_np1 = t_n + k_n)
    (hk_nm2 : k_nm2 ≠ 0) (hk_nm1 : k_nm1 ≠ 0) (hsum : k_nm1 + k_nm2 ≠ 0) (c₀ c₁ c₂ : E) :
    preFilteredDefect (adaptiveAlpha k_nm2 k_nm1 k_n) k_nm2 k_nm1 k_n
        (c₀ + (t_nm2 - t_np1) • c₁ + ((t_nm2 - t_np1) ^ 2) • c₂)
        (c₀ + (t_nm1 - t_np1) • c₁ + ((t_nm1 - t_np1) ^ 2) • c₂)
        (c₀ + (t_n - t_np1) • c₁ + ((t_n - t_np1) ^ 2) • c₂)
        (c₀ + (t_np1 - t_np1) • c₁ + ((t_np1 - t_np1) ^ 2) • c₂) c₁ = 0 := by
  rw [preFilteredDefect_centered_quadratic_eq hn1 hn hnp1 hsum,
    preFilterTaylorCoeffTwo_adaptiveAlpha hk_nm2 hk_nm1 hsum, mul_zero, zero_smul]

/-- Exactness of `preFilteredDefect (adaptiveAlpha k_nm2 k_nm1 k_n)` on vector-valued quadratic
functions `fun t ↦ d₀ + t • d₁ + (t ^ 2) • d₂` when `k_nm2 ≠ 0`, `k_nm1 ≠ 0`, and
`k_nm1 + k_nm2 ≠ 0`. -/
theorem preFilteredDefect_adaptiveAlpha_quadratic
    {t_nm2 t_nm1 t_n t_np1 k_nm2 k_nm1 k_n : ℝ}
    (hn1 : t_nm1 = t_nm2 + k_nm2) (hn : t_n = t_nm1 + k_nm1) (hnp1 : t_np1 = t_n + k_n)
    (hk_nm2 : k_nm2 ≠ 0) (hk_nm1 : k_nm1 ≠ 0) (hsum : k_nm1 + k_nm2 ≠ 0) (d₀ d₁ d₂ : E) :
    preFilteredDefect (adaptiveAlpha k_nm2 k_nm1 k_n) k_nm2 k_nm1 k_n
        (d₀ + t_nm2 • d₁ + (t_nm2 ^ 2) • d₂)
        (d₀ + t_nm1 • d₁ + (t_nm1 ^ 2) • d₂)
        (d₀ + t_n • d₁ + (t_n ^ 2) • d₂)
        (d₀ + t_np1 • d₁ + (t_np1 ^ 2) • d₂)
        (d₁ + (2 * t_np1) • d₂) = 0 := by
  have hshift (t : ℝ) :
      (d₀ + t_np1 • d₁ + (t_np1 ^ 2) • d₂) +
        (t - t_np1) • (d₁ + (2 * t_np1) • d₂) + ((t - t_np1) ^ 2) • d₂ =
      d₀ + t • d₁ + (t ^ 2) • d₂ := by
    simp only [smul_add, smul_smul]
    module
  have h := preFilteredDefect_adaptiveAlpha_centered_quadratic hn1 hn hnp1 hk_nm2 hk_nm1 hsum
    (d₀ + t_np1 • d₁ + (t_np1 ^ 2) • d₂) (d₁ + (2 * t_np1) • d₂) d₂
  rwa [hshift t_nm2, hshift t_nm1, hshift t_n, hshift t_np1] at h

/-- Exact evaluation of `preFilteredDefect (adaptiveAlpha k_nm2 k_nm1 k_n)` on centered cubic
monomials `fun t ↦ ((t - t_np1) ^ 3) • c₃` when `k_nm2 ≠ 0`, `k_nm1 ≠ 0`, and
`k_nm1 + k_nm2 ≠ 0`: the residual equals `(-k_n ^ 2 * (2 * k_n + 2 * k_nm1 + k_nm2)) • c₃`. -/
theorem preFilteredDefect_adaptiveAlpha_centered_cube
    {t_nm2 t_nm1 t_n t_np1 k_nm2 k_nm1 k_n : ℝ}
    (hn1 : t_nm1 = t_nm2 + k_nm2) (hn : t_n = t_nm1 + k_nm1) (hnp1 : t_np1 = t_n + k_n)
    (hk_nm2 : k_nm2 ≠ 0) (hk_nm1 : k_nm1 ≠ 0) (hsum : k_nm1 + k_nm2 ≠ 0) (c₃ : E) :
    preFilteredDefect (adaptiveAlpha k_nm2 k_nm1 k_n) k_nm2 k_nm1 k_n
        (((t_nm2 - t_np1) ^ 3) • c₃) (((t_nm1 - t_np1) ^ 3) • c₃) (((t_n - t_np1) ^ 3) • c₃)
        (((t_np1 - t_np1) ^ 3) • c₃) 0 =
      (-k_n ^ 2 * (2 * k_n + 2 * k_nm1 + k_nm2)) • c₃ := by
  rw [preFilteredDefect_eq_multistep hsum, adaptiveAlpha_def, smul_zero, sub_zero,
    show (t_np1 - t_np1) ^ 3 = 0 by ring,
    show (t_n - t_np1) ^ 3 = -k_n ^ 3 by rw [show t_n - t_np1 = -k_n by linarith]; ring,
    show (t_nm1 - t_np1) ^ 3 = -(k_n + k_nm1) ^ 3 by
      rw [show t_nm1 - t_np1 = -(k_n + k_nm1) by linarith]; ring,
    show (t_nm2 - t_np1) ^ 3 = -(k_n + k_nm1 + k_nm2) ^ 3 by
      rw [show t_nm2 - t_np1 = -(k_n + k_nm1 + k_nm2) by linarith]; ring,
    zero_smul, zero_add]
  simp only [smul_smul]
  have hscalar :
      (((k_n ^ 2 / (k_nm1 * k_nm2) - 1) * k_nm2 - k_nm1) / (k_nm1 + k_nm2)) * (-k_n ^ 3) -
        (k_n ^ 2 / (k_nm1 * k_nm2)) * (-(k_n + k_nm1) ^ 3) +
        ((k_n ^ 2 / (k_nm1 * k_nm2) * k_nm1) / (k_nm1 + k_nm2)) *
          (-(k_n + k_nm1 + k_nm2) ^ 3) =
      -k_n ^ 2 * (2 * k_n + 2 * k_nm1 + k_nm2) := by
    field_simp [hk_nm2, hk_nm1, hsum]
    ring
  rw [show (((k_n ^ 2 / (k_nm1 * k_nm2) - 1) * k_nm2 - k_nm1) / (k_nm1 + k_nm2) * -k_n ^ 3) •
        c₃ - (k_n ^ 2 / (k_nm1 * k_nm2) * -(k_n + k_nm1) ^ 3) • c₃ +
        (k_n ^ 2 / (k_nm1 * k_nm2) * k_nm1 / (k_nm1 + k_nm2) *
          -(k_n + k_nm1 + k_nm2) ^ 3) • c₃ =
      ((((k_n ^ 2 / (k_nm1 * k_nm2) - 1) * k_nm2 - k_nm1) / (k_nm1 + k_nm2)) * (-k_n ^ 3) -
        (k_n ^ 2 / (k_nm1 * k_nm2)) * (-(k_n + k_nm1) ^ 3) +
        ((k_n ^ 2 / (k_nm1 * k_nm2) * k_nm1) / (k_nm1 + k_nm2)) *
          (-(k_n + k_nm1 + k_nm2) ^ 3)) • c₃ by module,
    hscalar]

end VectorValued

section RealPolynomials

/-- Sharp characterization of second-order polynomial exactness: when `t_nm1 = t_nm2 + k_nm2`,
`t_n = t_nm1 + k_nm1`, `t_np1 = t_n + k_n`, `k_nm2 ≠ 0`, `k_nm1 ≠ 0`, and `k_nm1 + k_nm2 ≠ 0`,
`preFilteredDefect α_n k_nm2 k_nm1 k_n` vanishes on all real polynomials `P : ℝ[X]` of degree
at most `2` if and only if `α_n = adaptiveAlpha k_nm2 k_nm1 k_n`. -/
theorem preFilteredDefect_poly_degree_le_two_eq_zero_iff
    {t_nm2 t_nm1 t_n t_np1 α_n k_nm2 k_nm1 k_n : ℝ}
    (hn1 : t_nm1 = t_nm2 + k_nm2) (hn : t_n = t_nm1 + k_nm1) (hnp1 : t_np1 = t_n + k_n)
    (hk_nm2 : k_nm2 ≠ 0) (hk_nm1 : k_nm1 ≠ 0) (hsum : k_nm1 + k_nm2 ≠ 0) :
    (∀ P : ℝ[X], P.degree ≤ 2 →
      preFilteredDefect α_n k_nm2 k_nm1 k_n
        (P.eval t_nm2) (P.eval t_nm1) (P.eval t_n) (P.eval t_np1)
        (P.derivative.eval t_np1) = 0) ↔
      α_n = adaptiveAlpha k_nm2 k_nm1 k_n := by
  refine ⟨fun hpoly ↦ ?_, fun hα P hPdeg ↦ ?_⟩
  · let Q : ℝ[X] := (X - C t_np1) ^ 2
    have hQdeg : Q.degree ≤ 2 := by
      calc Q.degree ≤ 2 • (X - C t_np1).degree := degree_pow_le _ 2
        _ = 2 := by rw [degree_X_sub_C]; rfl
    have hQ := hpoly Q hQdeg
    have hQderiv : Q.derivative.eval t_np1 = 0 := by
      simp [Q, sq, derivative_mul, sub_self]
    have hQeval (t : ℝ) : Q.eval t = ((t - t_np1) ^ 2) • (1 : ℝ) := by
      simp [Q]
    rw [hQderiv, hQeval t_nm2, hQeval t_nm1, hQeval t_n, hQeval t_np1,
      preFilteredDefect_centered_sq_smul hn1 hn hnp1 hsum α_n (1 : ℝ), smul_eq_mul, mul_one,
      mul_eq_zero, or_iff_right (two_ne_zero' ℝ)] at hQ
    exact (preFilterTaylorCoeffTwo_eq_zero_iff hk_nm2 hk_nm1 hsum).mp hQ
  · subst hα
    have hnat : P.natDegree < 3 := Nat.lt_succ_of_le (natDegree_le_of_degree_le hPdeg)
    have hexp : P = C (P.coeff 0) + C (P.coeff 1) * X + C (P.coeff 2) * X ^ 2 := by
      simpa [Finset.sum_range_succ, ← C_mul_X_pow_eq_monomial, pow_one] using
        as_sum_range' P 3 hnat
    have heval (t : ℝ) : P.eval t =
        P.coeff 0 + t • P.coeff 1 + (t ^ 2) • P.coeff 2 := by
      conv_lhs => rw [hexp]
      simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, smul_eq_mul]
      ring
    have hderiv : P.derivative.eval t_np1 =
        P.coeff 1 + (2 * t_np1) • P.coeff 2 := by
      conv_lhs => rw [hexp]
      simp only [derivative_add, derivative_C, derivative_C_mul_X, derivative_C_mul_X_pow,
        Nat.cast_ofNat, Nat.reduceSub, pow_one, zero_add, eval_add, eval_mul, eval_C, eval_X,
        smul_eq_mul]
      ring
    rw [heval t_nm2, heval t_nm1, heval t_n, heval t_np1, hderiv]
    exact preFilteredDefect_adaptiveAlpha_quadratic hn1 hn hnp1 hk_nm2 hk_nm1 hsum
      (P.coeff 0) (P.coeff 1) (P.coeff 2)

/-- Strict negativity of `preFilteredDefect (adaptiveAlpha k_nm2 k_nm1 k_n)` on the cubic
polynomial `(X - C t_np1) ^ 3` for positive step sizes `0 < k_nm2`, `0 < k_nm1`, `0 < k_n`. -/
theorem preFilteredDefect_adaptiveAlpha_centered_cube_lt_zero
    {t_nm2 t_nm1 t_n t_np1 k_nm2 k_nm1 k_n : ℝ}
    (hn1 : t_nm1 = t_nm2 + k_nm2) (hn : t_n = t_nm1 + k_nm1) (hnp1 : t_np1 = t_n + k_n)
    (hk_nm2 : 0 < k_nm2) (hk_nm1 : 0 < k_nm1) (hk_n : 0 < k_n) :
    preFilteredDefect (adaptiveAlpha k_nm2 k_nm1 k_n) k_nm2 k_nm1 k_n
        (((X - C t_np1) ^ 3 : ℝ[X]).eval t_nm2)
        (((X - C t_np1) ^ 3 : ℝ[X]).eval t_nm1)
        (((X - C t_np1) ^ 3 : ℝ[X]).eval t_n)
        (((X - C t_np1) ^ 3 : ℝ[X]).eval t_np1)
        (((X - C t_np1) ^ 3 : ℝ[X]).derivative.eval t_np1) < 0 := by
  have heval (t : ℝ) : ((X - C t_np1) ^ 3 : ℝ[X]).eval t = ((t - t_np1) ^ 3) • (1 : ℝ) := by
    simp
  have hderiv : ((X - C t_np1) ^ 3 : ℝ[X]).derivative.eval t_np1 = 0 := by
    simp [pow_succ, derivative_mul, sub_self]
  rw [heval t_nm2, heval t_nm1, heval t_n, heval t_np1, hderiv,
    preFilteredDefect_adaptiveAlpha_centered_cube hn1 hn hnp1 hk_nm2.ne' hk_nm1.ne'
      (by linarith) (1 : ℝ),
    smul_eq_mul, mul_one]
  have hpos : 0 < k_n ^ 2 * (2 * k_n + 2 * k_nm1 + k_nm2) := by positivity
  linarith

/-- Non-vanishing of `preFilteredDefect (adaptiveAlpha k_nm2 k_nm1 k_n)` on the cubic
polynomial `(X - C t_np1) ^ 3` for positive step sizes `0 < k_nm2`, `0 < k_nm1`, `0 < k_n`. -/
theorem preFilteredDefect_adaptiveAlpha_centered_cube_ne_zero
    {t_nm2 t_nm1 t_n t_np1 k_nm2 k_nm1 k_n : ℝ}
    (hn1 : t_nm1 = t_nm2 + k_nm2) (hn : t_n = t_nm1 + k_nm1) (hnp1 : t_np1 = t_n + k_n)
    (hk_nm2 : 0 < k_nm2) (hk_nm1 : 0 < k_nm1) (hk_n : 0 < k_n) :
    preFilteredDefect (adaptiveAlpha k_nm2 k_nm1 k_n) k_nm2 k_nm1 k_n
        (((X - C t_np1) ^ 3 : ℝ[X]).eval t_nm2)
        (((X - C t_np1) ^ 3 : ℝ[X]).eval t_nm1)
        (((X - C t_np1) ^ 3 : ℝ[X]).eval t_n)
        (((X - C t_np1) ^ 3 : ℝ[X]).eval t_np1)
        (((X - C t_np1) ^ 3 : ℝ[X]).derivative.eval t_np1) ≠ 0 :=
  (preFilteredDefect_adaptiveAlpha_centered_cube_lt_zero hn1 hn hnp1 hk_nm2 hk_nm1 hk_n).ne

/-- Sharp order barrier for pre-filtering without post-filtering: for positive step sizes
`0 < k_nm2`, `0 < k_nm1`, `0 < k_n` and every choice of `α_n : ℝ`, `preFilteredDefect` cannot
vanish on all real polynomials of degree at most `3`. -/
theorem not_forall_degree_le_three_preFilteredDefect_eq_zero
    {t_nm2 t_nm1 t_n t_np1 k_nm2 k_nm1 k_n : ℝ}
    (hn1 : t_nm1 = t_nm2 + k_nm2) (hn : t_n = t_nm1 + k_nm1) (hnp1 : t_np1 = t_n + k_n)
    (hk_nm2 : 0 < k_nm2) (hk_nm1 : 0 < k_nm1) (hk_n : 0 < k_n) (α_n : ℝ) :
    ¬ (∀ P : ℝ[X], P.degree ≤ 3 →
      preFilteredDefect α_n k_nm2 k_nm1 k_n
        (P.eval t_nm2) (P.eval t_nm1) (P.eval t_n) (P.eval t_np1)
        (P.derivative.eval t_np1) = 0) := by
  intro h3
  have h2 : ∀ P : ℝ[X], P.degree ≤ 2 →
      preFilteredDefect α_n k_nm2 k_nm1 k_n
        (P.eval t_nm2) (P.eval t_nm1) (P.eval t_n) (P.eval t_np1)
        (P.derivative.eval t_np1) = 0 :=
    fun P hP ↦ h3 P (hP.trans (by norm_num))
  have hα := (preFilteredDefect_poly_degree_le_two_eq_zero_iff hn1 hn hnp1 hk_nm2.ne'
    hk_nm1.ne' (by linarith)).mp h2
  subst hα
  have hdeg3 : ((X - C t_np1) ^ 3 : ℝ[X]).degree ≤ 3 := by
    calc ((X - C t_np1) ^ 3 : ℝ[X]).degree ≤ 3 • (X - C t_np1).degree := degree_pow_le _ 3
      _ = 3 := by rw [degree_X_sub_C]; rfl
  exact preFilteredDefect_adaptiveAlpha_centered_cube_ne_zero hn1 hn hnp1 hk_nm2 hk_nm1 hk_n
    (h3 ((X - C t_np1) ^ 3) hdeg3)

end RealPolynomials

end PolynomialExactness

/-! ### Banach-Space `C³` Truncation and Nonlinear One-Step Error Bounds -/

section TruncationAndErrorBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def backwardTaylorRemainder (y : ℝ → E) (t_np1 u : ℝ) : E :=
  -∫ s in (0 : ℝ)..u, ((u - s) ^ 2 / 2) • iteratedDeriv 3 y (t_np1 - s)

private lemma backwardTaylorRemainder_zero (y : ℝ → E) (t_np1 : ℝ) :
    backwardTaylorRemainder y t_np1 0 = 0 := by
  simp [backwardTaylorRemainder]

private lemma norm_backwardTaylorRemainder_le {y : ℝ → E} {t_np1 u M₃ : ℝ} (hu : 0 ≤ u)
    (hy_bound : ∀ s ∈ Set.Icc (t_np1 - u) t_np1, ‖iteratedDeriv 3 y s‖ ≤ M₃) :
    ‖backwardTaylorRemainder y t_np1 u‖ ≤ (M₃ / 6) * u ^ 3 := by
  have hint : IntervalIntegrable (fun s ↦ ((u - s) ^ 2 / 2) * M₃)
      MeasureTheory.volume (0 : ℝ) u :=
    Continuous.intervalIntegrable (by fun_prop) 0 u
  have hdom : ∀ s ∈ Set.Ioc (0 : ℝ) u,
      ‖((u - s) ^ 2 / 2) • iteratedDeriv 3 y (t_np1 - s)‖ ≤ ((u - s) ^ 2 / 2) * M₃ := by
    intro s hs
    have hs_mem : t_np1 - s ∈ Set.Icc (t_np1 - u) t_np1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hy_bound (t_np1 - s) hs_mem) (by positivity)
  have h1 := intervalIntegral.norm_integral_le_of_norm_le hu
    (Filter.Eventually.of_forall hdom) hint
  have hint_pow : ∫ s in (0 : ℝ)..u, (u - s) ^ 2 / 2 = u ^ 3 / 6 := by
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_comp_sub_left (fun r ↦ r ^ 2) u, sub_self, sub_zero,
      integral_pow]
    norm_num
    ring
  rw [intervalIntegral.integral_mul_const, hint_pow] at h1
  rw [backwardTaylorRemainder, norm_neg]
  exact h1.trans_eq (by ring)

variable [CompleteSpace E]

private lemma eq_centered_quadratic_add_backwardTaylorRemainder {y : ℝ → E}
    (hy : ContDiff ℝ (3 : ℕ) y) (t_np1 t : ℝ) :
    y t =
      (y t_np1 + (t - t_np1) • deriv y t_np1 +
          ((t - t_np1) ^ 2) • ((1 / 2 : ℝ) • iteratedDeriv 2 y t_np1)) +
        backwardTaylorRemainder y t_np1 (t_np1 - t) := by
  rcases eq_or_ne t t_np1 with rfl | hne
  · simp [backwardTaylorRemainder_zero]
  · let u : ℝ := t_np1 - t
    have hu_ne : (0 : ℝ) ≠ u := by
      dsimp [u]
      intro h
      apply hne
      linarith
    let g : ℝ → E := fun τ ↦ y (t_np1 - τ)
    have hg : ContDiff ℝ (3 : ℕ) g := hy.comp (contDiff_const.sub contDiff_id)
    have huniq : UniqueDiffOn ℝ (Set.uIcc 0 u) := uniqueDiffOn_uIcc hu_ne
    have hrem := taylor_integral_remainder (x₀ := (0 : ℝ)) (x := u) (n := 2) hg.contDiffOn
    have hpoly : taylorWithinEval g 2 (Set.uIcc 0 u) 0 u =
        ∑ q ∈ Finset.range 3, ((u ^ q / (q.factorial : ℝ)) • iteratedDeriv q g 0) := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hq_le : (q : WithTop ℕ∞) ≤ (3 : ℕ) := by
        exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)).trans (Nat.le_succ 2)
      rw [iteratedDerivWithin_eq_iteratedDeriv huniq (hg.contDiffAt.of_le hq_le)
        Set.left_mem_uIcc, sub_zero, div_eq_inv_mul]
    rw [hpoly, intervalIntegral.integral_congr fun s hs ↦ by
      rw [iteratedDerivWithin_eq_iteratedDeriv huniq hg.contDiffAt hs]] at hrem
    have hgu := eq_add_of_sub_eq' hrem
    have hg_val : g u = y t := by
      dsimp [g, u]
      rw [sub_sub_cancel]
    have hsum_eq : ∑ q ∈ Finset.range 3, ((u ^ q / (q.factorial : ℝ)) • iteratedDeriv q g 0) =
        y t_np1 + (t - t_np1) • deriv y t_np1 +
          ((t - t_np1) ^ 2) • ((1 / 2 : ℝ) • iteratedDeriv 2 y t_np1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have hd1 : iteratedDeriv 1 g 0 = -deriv y t_np1 := by
        simpa [g, iteratedDeriv_one] using congr_fun (iteratedDeriv_comp_const_sub 1 y t_np1) 0
      have hd2 : iteratedDeriv 2 g 0 = iteratedDeriv 2 y t_np1 := by
        simpa [g] using congr_fun (iteratedDeriv_comp_const_sub 2 y t_np1) 0
      rw [iteratedDeriv_zero, hd1, hd2]
      dsimp [g, u]
      simp only [sub_zero, pow_zero, pow_one, Nat.cast_one, div_one, one_smul, smul_neg,
        smul_smul]
      module
    have hint_eq :
        (∫ s in (0 : ℝ)..u, ((u - s) ^ 2 / (Nat.factorial 2 : ℝ)) • iteratedDeriv 3 g s) =
          backwardTaylorRemainder y t_np1 u := by
      have hd3 (s : ℝ) : iteratedDeriv 3 g s = -iteratedDeriv 3 y (t_np1 - s) := by
        have h3 := congr_fun (iteratedDeriv_comp_const_sub 3 y t_np1) s
        simpa [g, show (-1 : ℝ) ^ 3 = -1 by norm_num] using h3
      simp only [backwardTaylorRemainder, hd3, Nat.factorial_two, Nat.cast_ofNat, smul_neg,
        intervalIntegral.integral_neg]
    rw [← hg_val, hgu, hsum_eq, hint_eq]

/-- Exact step-ratio-free Banach-space `C³` local truncation bound for `preFilteredDefect` at
`adaptiveAlpha k_nm2 k_nm1 k_n`: for positive step sizes and `‖y'''(s)‖ ≤ M₃` on
`[t_nm2, t_np1]`, the pre-filtered Implicit Euler residual is bounded by `(M₃ / 6)` times the
explicit cubic step combination. -/
theorem norm_preFilteredDefect_adaptiveAlpha_le_exact {y : ℝ → E}
    (hy : ContDiff ℝ (3 : ℕ) y) {t_nm2 t_nm1 t_n t_np1 k_nm2 k_nm1 k_n M₃ : ℝ}
    (hn1 : t_nm1 = t_nm2 + k_nm2) (hn : t_n = t_nm1 + k_nm1) (hnp1 : t_np1 = t_n + k_n)
    (hk_nm2 : 0 < k_nm2) (hk_nm1 : 0 < k_nm1) (hk_n : 0 < k_n)
    (hy_bound : ∀ s ∈ Set.Icc t_nm2 t_np1, ‖iteratedDeriv 3 y s‖ ≤ M₃) :
    ‖preFilteredDefect (adaptiveAlpha k_nm2 k_nm1 k_n) k_nm2 k_nm1 k_n
        (y t_nm2) (y t_nm1) (y t_n) (y t_np1) (deriv y t_np1)‖ ≤
      (M₃ / 6) *
        (|((adaptiveAlpha k_nm2 k_nm1 k_n - 1) * k_nm2 - k_nm1) / (k_nm1 + k_nm2)| * k_n ^ 3 +
          adaptiveAlpha k_nm2 k_nm1 k_n * (k_n + k_nm1) ^ 3 +
          (adaptiveAlpha k_nm2 k_nm1 k_n * k_nm1 / (k_nm1 + k_nm2)) *
            (k_n + k_nm1 + k_nm2) ^ 3) := by
  let α : ℝ := adaptiveAlpha k_nm2 k_nm1 k_n
  have hα_pos : 0 < α := adaptiveAlpha_pos hk_nm2 hk_nm1 hk_n
  have hsum_pos : 0 < k_nm1 + k_nm2 := by linarith
  let c₀ : E := y t_np1
  let c₁ : E := deriv y t_np1
  let c₂ : E := (1 / 2 : ℝ) • iteratedDeriv 2 y t_np1
  let q : ℝ → E := fun t ↦ c₀ + (t - t_np1) • c₁ + ((t - t_np1) ^ 2) • c₂
  have hy_nm2 : y t_nm2 = q t_nm2 + backwardTaylorRemainder y t_np1 (k_n + k_nm1 + k_nm2) := by
    simpa [q, c₀, c₁, c₂, show t_np1 - t_nm2 = k_n + k_nm1 + k_nm2 by linarith] using
      eq_centered_quadratic_add_backwardTaylorRemainder hy t_np1 t_nm2
  have hy_nm1 : y t_nm1 = q t_nm1 + backwardTaylorRemainder y t_np1 (k_n + k_nm1) := by
    simpa [q, c₀, c₁, c₂, show t_np1 - t_nm1 = k_n + k_nm1 by linarith] using
      eq_centered_quadratic_add_backwardTaylorRemainder hy t_np1 t_nm1
  have hy_n : y t_n = q t_n + backwardTaylorRemainder y t_np1 k_n := by
    simpa [q, c₀, c₁, c₂, show t_np1 - t_n = k_n by linarith] using
      eq_centered_quadratic_add_backwardTaylorRemainder hy t_np1 t_n
  have hy_np1 : y t_np1 = q t_np1 + 0 := by
    simp [q, c₀]
  have hdy_np1 : deriv y t_np1 = c₁ + 0 := (add_zero c₁).symm
  have hdefect :
      preFilteredDefect α k_nm2 k_nm1 k_n (y t_nm2) (y t_nm1) (y t_n) (y t_np1)
          (deriv y t_np1) =
        (((α - 1) * k_nm2 - k_nm1) / (k_nm1 + k_nm2)) • backwardTaylorRemainder y t_np1 k_n -
          α • backwardTaylorRemainder y t_np1 (k_n + k_nm1) +
          ((α * k_nm1) / (k_nm1 + k_nm2)) •
            backwardTaylorRemainder y t_np1 (k_n + k_nm1 + k_nm2) := by
    rw [hy_nm2, hy_nm1, hy_n, hy_np1, hdy_np1, preFilteredDefect_add,
      preFilteredDefect_adaptiveAlpha_centered_quadratic hn1 hn hnp1 hk_nm2.ne' hk_nm1.ne'
        hsum_pos.ne' c₀ c₁ c₂,
      zero_add, preFilteredDefect_eq_multistep hsum_pos.ne', zero_add, smul_zero, sub_zero]
  have hR1 : ‖backwardTaylorRemainder y t_np1 k_n‖ ≤ (M₃ / 6) * k_n ^ 3 :=
    norm_backwardTaylorRemainder_le hk_n.le fun s hs ↦
      hy_bound s ⟨by linarith [hs.1], hs.2⟩
  have hR2 : ‖backwardTaylorRemainder y t_np1 (k_n + k_nm1)‖ ≤
      (M₃ / 6) * (k_n + k_nm1) ^ 3 :=
    norm_backwardTaylorRemainder_le (by positivity) fun s hs ↦
      hy_bound s ⟨by linarith [hs.1], hs.2⟩
  have hR3 : ‖backwardTaylorRemainder y t_np1 (k_n + k_nm1 + k_nm2)‖ ≤
      (M₃ / 6) * (k_n + k_nm1 + k_nm2) ^ 3 :=
    norm_backwardTaylorRemainder_le (by positivity) fun s hs ↦
      hy_bound s ⟨by linarith [hs.1], hs.2⟩
  have hγ_nonneg : 0 ≤ α * k_nm1 / (k_nm1 + k_nm2) := by positivity
  calc ‖preFilteredDefect α k_nm2 k_nm1 k_n (y t_nm2) (y t_nm1) (y t_n) (y t_np1)
          (deriv y t_np1)‖
      ≤ ‖(((α - 1) * k_nm2 - k_nm1) / (k_nm1 + k_nm2)) • backwardTaylorRemainder y t_np1 k_n -
            α • backwardTaylorRemainder y t_np1 (k_n + k_nm1)‖ +
          ‖((α * k_nm1) / (k_nm1 + k_nm2)) •
            backwardTaylorRemainder y t_np1 (k_n + k_nm1 + k_nm2)‖ := by
          rw [hdefect]; exact norm_add_le _ _
    _ ≤ (‖(((α - 1) * k_nm2 - k_nm1) / (k_nm1 + k_nm2)) • backwardTaylorRemainder y t_np1 k_n‖ +
            ‖α • backwardTaylorRemainder y t_np1 (k_n + k_nm1)‖) +
          ‖((α * k_nm1) / (k_nm1 + k_nm2)) •
            backwardTaylorRemainder y t_np1 (k_n + k_nm1 + k_nm2)‖ := by
          gcongr; exact norm_sub_le _ _
    _ = |((α - 1) * k_nm2 - k_nm1) / (k_nm1 + k_nm2)| * ‖backwardTaylorRemainder y t_np1 k_n‖ +
          α * ‖backwardTaylorRemainder y t_np1 (k_n + k_nm1)‖ +
          (α * k_nm1 / (k_nm1 + k_nm2)) *
            ‖backwardTaylorRemainder y t_np1 (k_n + k_nm1 + k_nm2)‖ := by
          simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos, abs_of_nonneg hγ_nonneg]
    _ ≤ |((α - 1) * k_nm2 - k_nm1) / (k_nm1 + k_nm2)| * ((M₃ / 6) * k_n ^ 3) +
          α * ((M₃ / 6) * (k_n + k_nm1) ^ 3) +
          (α * k_nm1 / (k_nm1 + k_nm2)) * ((M₃ / 6) * (k_n + k_nm1 + k_nm2) ^ 3) := by
          gcongr
    _ = (M₃ / 6) *
          (|((α - 1) * k_nm2 - k_nm1) / (k_nm1 + k_nm2)| * k_n ^ 3 +
            α * (k_n + k_nm1) ^ 3 +
            (α * k_nm1 / (k_nm1 + k_nm2)) * (k_n + k_nm1 + k_nm2) ^ 3) := by
          ring

/-- Banach-space `C³` local truncation bound of order `O((k_n + k_nm1 + k_nm2) ^ 3)` for
`preFilteredDefect` at `adaptiveAlpha k_nm2 k_nm1 k_n` when `adaptiveAlpha k_nm2 k_nm1 k_n ≤ A`. -/
theorem norm_preFilteredDefect_adaptiveAlpha_le {y : ℝ → E}
    (hy : ContDiff ℝ (3 : ℕ) y) {t_nm2 t_nm1 t_n t_np1 k_nm2 k_nm1 k_n M₃ A : ℝ}
    (hn1 : t_nm1 = t_nm2 + k_nm2) (hn : t_n = t_nm1 + k_nm1) (hnp1 : t_np1 = t_n + k_n)
    (hk_nm2 : 0 < k_nm2) (hk_nm1 : 0 < k_nm1) (hk_n : 0 < k_n)
    (hy_bound : ∀ s ∈ Set.Icc t_nm2 t_np1, ‖iteratedDeriv 3 y s‖ ≤ M₃)
    (hA : adaptiveAlpha k_nm2 k_nm1 k_n ≤ A) :
    ‖preFilteredDefect (adaptiveAlpha k_nm2 k_nm1 k_n) k_nm2 k_nm1 k_n
        (y t_nm2) (y t_nm1) (y t_n) (y t_np1) (deriv y t_np1)‖ ≤
      ((1 + 2 * A) / 6) * M₃ * (k_n + k_nm1 + k_nm2) ^ 3 := by
  let α : ℝ := adaptiveAlpha k_nm2 k_nm1 k_n
  have hα_pos : 0 < α := adaptiveAlpha_pos hk_nm2 hk_nm1 hk_n
  have hsum_pos : 0 < k_nm1 + k_nm2 := by linarith
  have hM₃ : 0 ≤ M₃ :=
    (norm_nonneg _).trans (hy_bound t_np1 ⟨by linarith, le_rfl⟩)
  let K : ℝ := k_n + k_nm1 + k_nm2
  have hk1_pow : k_n ^ 3 ≤ K ^ 3 :=
    pow_le_pow_left₀ hk_n.le (by dsimp [K]; linarith) 3
  have hk2_pow : (k_n + k_nm1) ^ 3 ≤ K ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by dsimp [K]; linarith) 3
  have hcoeff_split : ((α - 1) * k_nm2 - k_nm1) / (k_nm1 + k_nm2) =
      (α * k_nm2 / (k_nm1 + k_nm2)) - 1 := by
    field_simp [hsum_pos.ne']
    ring
  have habs_le : |((α - 1) * k_nm2 - k_nm1) / (k_nm1 + k_nm2)| ≤
      (α * k_nm2 / (k_nm1 + k_nm2)) + 1 := by
    have hθ_nonneg : 0 ≤ α * k_nm2 / (k_nm1 + k_nm2) := by positivity
    rw [hcoeff_split, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hpart : α * k_nm2 / (k_nm1 + k_nm2) + α * k_nm1 / (k_nm1 + k_nm2) = α := by
    field_simp [hsum_pos.ne']
    ring
  have hsum_coeff :
      |((α - 1) * k_nm2 - k_nm1) / (k_nm1 + k_nm2)| + α + (α * k_nm1 / (k_nm1 + k_nm2)) ≤
        1 + 2 * A := by
    linarith [habs_le, hpart, hA]
  have hcubic_comb :
      |((α - 1) * k_nm2 - k_nm1) / (k_nm1 + k_nm2)| * k_n ^ 3 +
          α * (k_n + k_nm1) ^ 3 + (α * k_nm1 / (k_nm1 + k_nm2)) * K ^ 3 ≤
        (1 + 2 * A) * K ^ 3 := by
    calc |((α - 1) * k_nm2 - k_nm1) / (k_nm1 + k_nm2)| * k_n ^ 3 +
            α * (k_n + k_nm1) ^ 3 + (α * k_nm1 / (k_nm1 + k_nm2)) * K ^ 3
        ≤ |((α - 1) * k_nm2 - k_nm1) / (k_nm1 + k_nm2)| * K ^ 3 +
            α * K ^ 3 + (α * k_nm1 / (k_nm1 + k_nm2)) * K ^ 3 := by
            gcongr
      _ = (|((α - 1) * k_nm2 - k_nm1) / (k_nm1 + k_nm2)| + α +
            (α * k_nm1 / (k_nm1 + k_nm2))) * K ^ 3 := by ring
      _ ≤ (1 + 2 * A) * K ^ 3 := by
            exact mul_le_mul_of_nonneg_right hsum_coeff (by dsimp [K]; positivity)
  calc ‖preFilteredDefect α k_nm2 k_nm1 k_n (y t_nm2) (y t_nm1) (y t_n) (y t_np1)
          (deriv y t_np1)‖
      ≤ (M₃ / 6) *
          (|((α - 1) * k_nm2 - k_nm1) / (k_nm1 + k_nm2)| * k_n ^ 3 +
            α * (k_n + k_nm1) ^ 3 + (α * k_nm1 / (k_nm1 + k_nm2)) * K ^ 3) :=
        norm_preFilteredDefect_adaptiveAlpha_le_exact hy hn1 hn hnp1 hk_nm2 hk_nm1 hk_n hy_bound
    _ ≤ (M₃ / 6) * ((1 + 2 * A) * K ^ 3) :=
        mul_le_mul_of_nonneg_left hcubic_comb (by positivity)
    _ = ((1 + 2 * A) / 6) * M₃ * K ^ 3 := by ring

/-- Step-ratio-free nonlinear Banach-space one-step local error bound for pre-filtered
Implicit Euler with `adaptiveAlpha k_nm2 k_nm1 k_n`. -/
theorem norm_sub_isImplicitEulerStep_adaptiveAlpha_exact_le
    {f : ℝ → E → E} {y : ℝ → E} (hy : ContDiff ℝ (3 : ℕ) y)
    {t_nm2 t_nm1 t_n t_np1 k_nm2 k_nm1 k_n M₃ : ℝ} {L : NNReal} {y_2nd : E}
    (hn1 : t_nm1 = t_nm2 + k_nm2) (hn : t_n = t_nm1 + k_nm1) (hnp1 : t_np1 = t_n + k_n)
    (hk_nm2 : 0 < k_nm2) (hk_nm1 : 0 < k_nm1) (hk_n : 0 < k_n)
    (hy_bound : ∀ s ∈ Set.Icc t_nm2 t_np1, ‖iteratedDeriv 3 y s‖ ≤ M₃)
    (hderiv : HasDerivAt y (f t_np1 (y t_np1)) t_np1)
    (hf : LipschitzWith L (f t_np1)) (hkL : k_n * (L : ℝ) < 1)
    (hstep : IsImplicitEulerStep f t_np1 k_n
      (preFilter (adaptiveAlpha k_nm2 k_nm1 k_n) k_nm2 k_nm1 (y t_nm2) (y t_nm1) (y t_n))
      y_2nd) :
    ‖y_2nd - y t_np1‖ ≤
      (1 - k_n * (L : ℝ))⁻¹ *
        ((M₃ / 6) *
          (|((adaptiveAlpha k_nm2 k_nm1 k_n - 1) * k_nm2 - k_nm1) / (k_nm1 + k_nm2)| * k_n ^ 3 +
            adaptiveAlpha k_nm2 k_nm1 k_n * (k_n + k_nm1) ^ 3 +
            (adaptiveAlpha k_nm2 k_nm1 k_n * k_nm1 / (k_nm1 + k_nm2)) *
              (k_n + k_nm1 + k_nm2) ^ 3)) := by
  have hk_abs : |k_n| * (L : ℝ) < 1 := by rwa [abs_of_pos hk_n]
  have hstab := norm_sub_of_isImplicitEulerStep hf hk_abs hstep (y t_np1)
  rw [abs_of_pos hk_n, ← hderiv.deriv, ← preFilteredDefect_def] at hstab
  have hpos : 0 < 1 - k_n * (L : ℝ) := sub_pos.mpr hkL
  exact hstab.trans <| mul_le_mul_of_nonneg_left
    (norm_preFilteredDefect_adaptiveAlpha_le_exact hy hn1 hn hnp1 hk_nm2 hk_nm1 hk_n hy_bound)
    (inv_nonneg.mpr hpos.le)

/-- Nonlinear Banach-space one-step local error bound of order `O((k_n + k_nm1 + k_nm2) ^ 3)` for
pre-filtered Implicit Euler with `adaptiveAlpha k_nm2 k_nm1 k_n ≤ A`. -/
theorem norm_sub_isImplicitEulerStep_adaptiveAlpha_le
    {f : ℝ → E → E} {y : ℝ → E} (hy : ContDiff ℝ (3 : ℕ) y)
    {t_nm2 t_nm1 t_n t_np1 k_nm2 k_nm1 k_n M₃ A : ℝ} {L : NNReal} {y_2nd : E}
    (hn1 : t_nm1 = t_nm2 + k_nm2) (hn : t_n = t_nm1 + k_nm1) (hnp1 : t_np1 = t_n + k_n)
    (hk_nm2 : 0 < k_nm2) (hk_nm1 : 0 < k_nm1) (hk_n : 0 < k_n)
    (hy_bound : ∀ s ∈ Set.Icc t_nm2 t_np1, ‖iteratedDeriv 3 y s‖ ≤ M₃)
    (hderiv : HasDerivAt y (f t_np1 (y t_np1)) t_np1)
    (hf : LipschitzWith L (f t_np1)) (hkL : k_n * (L : ℝ) < 1)
    (hA : adaptiveAlpha k_nm2 k_nm1 k_n ≤ A)
    (hstep : IsImplicitEulerStep f t_np1 k_n
      (preFilter (adaptiveAlpha k_nm2 k_nm1 k_n) k_nm2 k_nm1 (y t_nm2) (y t_nm1) (y t_n))
      y_2nd) :
    ‖y_2nd - y t_np1‖ ≤
      (1 - k_n * (L : ℝ))⁻¹ * (((1 + 2 * A) / 6) * M₃ * (k_n + k_nm1 + k_nm2) ^ 3) := by
  have hk_abs : |k_n| * (L : ℝ) < 1 := by rwa [abs_of_pos hk_n]
  have hstab := norm_sub_of_isImplicitEulerStep hf hk_abs hstep (y t_np1)
  rw [abs_of_pos hk_n, ← hderiv.deriv, ← preFilteredDefect_def] at hstab
  have hpos : 0 < 1 - k_n * (L : ℝ) := sub_pos.mpr hkL
  exact hstab.trans <| mul_le_mul_of_nonneg_left
    (norm_preFilteredDefect_adaptiveAlpha_le hy hn1 hn hnp1 hk_nm2 hk_nm1 hk_n hy_bound hA)
    (inv_nonneg.mpr hpos.le)

/-- Joint Banach-space existence, uniqueness, and `O((k_n + k_nm1 + k_nm2) ^ 3)` local error
bound for the adaptive pre-filtered Implicit Euler step when `f t_np1` is `L`-Lipschitz and
`k_n * L < 1`. -/
theorem existsUnique_isImplicitEulerStep_adaptiveAlpha
    {f : ℝ → E → E} {y : ℝ → E} (hy : ContDiff ℝ (3 : ℕ) y)
    {t_nm2 t_nm1 t_n t_np1 k_nm2 k_nm1 k_n M₃ A : ℝ} {L : NNReal}
    (hn1 : t_nm1 = t_nm2 + k_nm2) (hn : t_n = t_nm1 + k_nm1) (hnp1 : t_np1 = t_n + k_n)
    (hk_nm2 : 0 < k_nm2) (hk_nm1 : 0 < k_nm1) (hk_n : 0 < k_n)
    (hy_bound : ∀ s ∈ Set.Icc t_nm2 t_np1, ‖iteratedDeriv 3 y s‖ ≤ M₃)
    (hderiv : HasDerivAt y (f t_np1 (y t_np1)) t_np1)
    (hf : LipschitzWith L (f t_np1)) (hkL : k_n * (L : ℝ) < 1)
    (hA : adaptiveAlpha k_nm2 k_nm1 k_n ≤ A) :
    ∃! y_2nd : E,
      IsImplicitEulerStep f t_np1 k_n
        (preFilter (adaptiveAlpha k_nm2 k_nm1 k_n) k_nm2 k_nm1 (y t_nm2) (y t_nm1) (y t_n))
        y_2nd ∧
      ‖y_2nd - y t_np1‖ ≤
        (1 - k_n * (L : ℝ))⁻¹ * (((1 + 2 * A) / 6) * M₃ * (k_n + k_nm1 + k_nm2) ^ 3) := by
  have hk_abs : |k_n| * (L : ℝ) < 1 := by rwa [abs_of_pos hk_n]
  obtain ⟨y_2nd, hstep, huniq⟩ := existsUnique_isImplicitEulerStep hf hk_abs
    (preFilter (adaptiveAlpha k_nm2 k_nm1 k_n) k_nm2 k_nm1 (y t_nm2) (y t_nm1) (y t_n))
  refine ⟨y_2nd, ⟨hstep, norm_sub_isImplicitEulerStep_adaptiveAlpha_le hy hn1 hn hnp1 hk_nm2
    hk_nm1 hk_n hy_bound hderiv hf hkL hA hstep⟩, fun z hz ↦ huniq z hz.1⟩

end TruncationAndErrorBounds

end Papers.arxiv_2504_00405
