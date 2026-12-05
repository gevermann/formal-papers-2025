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

public import Papers.arxiv_2504_00405.AdaptivePreFilter

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Adaptive Step Post-Filter for Filtered Implicit Euler

Formalization of Section 3.2 ("Adaptive Step Post-filter", `arXiv:2504.00405`,
`ex_article.tex`, lines 212–298) of S. M. McGovern,
*Adaptive Step Selection for a Filtered Implicit Method*: the adaptive post-filter numerator
`adaptiveBetaNum`, denominator `adaptiveBetaDenom`, and ratio `adaptiveBeta` together with its
`(5 / 11)` constant-step reduction; McGovern's step-elimination operator `postFilterInv`,
multistep residual `postFilteredMultistepDefect`, and exact unshifted cubic polynomial derivation;
4-point errata disproofs for unrestricted variable step sizes `k_{n-2} ≠ k_n`; and the sharp
repaired `k_{n-2} = k_n` third-order exactness theory with Banach-space `C⁴` local truncation and
nonlinear one-step error bounds.

## Main declarations

* **Adaptive post-filter coefficients & constant-step reduction**:
  `Papers.arxiv_2504_00405.adaptiveBetaNum`, `adaptiveBetaNum_def`,
  `Papers.arxiv_2504_00405.adaptiveBetaDenom`, `adaptiveBetaDenom_def`,
  `Papers.arxiv_2504_00405.adaptiveBeta`, `adaptiveBeta_def`,
  `adaptiveBetaNum_zero_right`, `adaptiveBeta_zero_right`, `adaptiveBetaNum_neg_of_pos`,
  `adaptiveBetaDenom_zero_right`, `adaptiveBetaDenom_zero_right_pos`,
  `adaptiveBetaNum_mul_left`, `adaptiveBetaDenom_mul_left`, `adaptiveBeta_mul_left`,
  `adaptiveBetaNum_const_step`, `adaptiveBetaDenom_const_step`, `adaptiveBeta_const_step`.
* **Step-elimination inversion & unshifted cubic derivation**:
  `Papers.arxiv_2504_00405.postFilterInv`, `postFilterInv_def`,
  `postFilter_eq_iff_postFilterInv`, `postFilterInv_five_elevenths_const_step`,
  `Papers.arxiv_2504_00405.postFilteredMultistepDefect`,
  `postFilteredMultistepDefect_def`, `postFilteredMultistepDefect_linear_eq_zero`,
  `postFilteredMultistepDefect_const_step_eq_iePrePost3`,
  `postFilteredMultistepDefect_unshifted_cube_mul_eq`,
  `postFilteredMultistepDefect_unshifted_cube_eq_zero_iff`,
  `postFilteredMultistepDefect_unshifted_cube_iff_eq`.
* **Ideal post-filtered step & 4-point errata disproofs for `k_{n-2} ≠ k_n`**:
  `Papers.arxiv_2504_00405.filteredIE23IdealStep`, `filteredIE23IdealStep_def`,
  `adaptiveBetaDenom_five_six_three_three`, `exists_pos_steps_adaptiveBetaDenom_eq_zero`,
  `filteredIE23IdealStep_centered_sq_smul`, `filteredIE23IdealStep_sq_sub_eq`,
  `not_exists_beta_poly_degree_le_three_of_ne`, `adaptiveBetaDenom_doubling_step`,
  `adaptiveBetaDenom_doubling_step_ne_zero`, `adaptiveBeta_doubling_step`,
  `isImplicitEulerStep_sq_doubling_step`, `postFilter_doubling_step_sq_sub_eq`,
  `not_exists_order_three_bound_doubling_step`,
  `postFilteredMultistepDefect_doubling_step_sq_eq`,
  `not_exists_multistep_order_three_bound_doubling_step`.
* **Sharp repaired `k_{n-2} = k_n` order-3 theory & Banach-space `C⁴` bounds**:
  `adaptiveBetaNum_eq_of_eq`, `adaptiveBetaDenom_eq_of_eq`, `adaptiveBetaDenom_neg_of_eq`,
  `adaptiveBetaDenom_ne_zero_of_eq`, `adaptiveBeta_eq_of_eq`, `adaptiveBeta_pos_of_eq`,
  `adaptiveBeta_lt_adaptiveAlpha_of_eq`, `adaptiveBeta_le_adaptiveAlpha_of_eq`,
  `one_sub_two_mul_adaptiveBeta_div_eq`, `one_sub_two_mul_adaptiveBeta_div_pos_of_eq`,
  `one_sub_two_mul_adaptiveBeta_div_lt_one_of_eq`, `filteredIE23IdealStep_eq_linear_comb_of_eq`,
  `filteredIE23IdealStep_centered_cube_smul_of_eq`,
  `filteredIE23IdealStep_adaptiveBeta_centered_cubic_of_eq`,
  `filteredIE23IdealStep_adaptiveBeta_cubic_of_eq`,
  `filteredIE23IdealStep_poly_degree_le_three_iff`,
  `postFilteredMultistepDefect_adaptiveBeta_cubic_of_eq`,
  `postFilteredMultistepDefect_poly_degree_le_three_of_eq`,
  `norm_filteredIE23IdealStep_sub_le_exact`, `norm_filteredIE23IdealStep_sub_le`,
  `norm_postFilter_isImplicitEulerStep_sub_le`, `existsUnique_filteredIE23_step_of_eq`.

## Source correspondence

* `ex_article.tex`, Section 3.2 (`\label{sec:main}`,
  *Adaptive Step Post-filter*, lines 212–298):
  - Proposition 2 formula (lines 222–231, 276–283): `adaptiveBetaNum`, `adaptiveBetaDenom`,
    `adaptiveBeta`.
  - Step-elimination inversion and unshifted cubic derivation on `y(t) = t³` at `(k₀, k₁, k₂, k₃)`
    (lines 233–275): `postFilterInv`, `postFilter_eq_iff_postFilterInv`,
    `postFilteredMultistepDefect`, `postFilteredMultistepDefect_unshifted_cube_mul_eq`,
    `postFilteredMultistepDefect_unshifted_cube_eq_zero_iff`.
  - Constant-step `(5 / 11)` reduction Lemma (lines 285–297): `adaptiveBetaNum_const_step`,
    `adaptiveBetaDenom_const_step`, `adaptiveBeta_const_step`.

## Formalization Notes

* **Proposition 2 (`ex_article.tex`, lines 222–284)**: McGovern derives `β_n = β_{n1} / β_{n2}` by
  enforcing exactness of the step-eliminated multistep equation solely on the unshifted monomial
  `y(t) = t³` with `t_{n-2} = k_{n-3}`, assuming quadratic exactness from Step 1 + Step 2 persists
  after Step 3. However, on `y(t) = t²`, Guzel–Layton discrete curvatures satisfy
  `κ_n(t²) - κ_{n-1}(t²) = 2 k_{n-1} (k_n - k_{n-2})`. Consequently, when `k_{n-2} ≠ k_n`:
  1. `β_{n2}` depends on the time-origin shift `k_{n-3}` and can vanish on strictly positive step
     sizes (`adaptiveBetaDenom 5 6 3 3 = 0` with `adaptiveBetaNum 6 3 3 = -972`,
     `exists_pos_steps_adaptiveBetaDenom_eq_zero`);
  2. Step 3 introduces a quadratic error `-2 β_n k_{n-1} (k_n - k_{n-2})`
     (`filteredIE23IdealStep_sq_sub_eq`), so no `β_n : ℝ` achieves degree-`≤ 3` polynomial
     exactness when `k_{n-2} ≠ k_n` (`not_exists_beta_poly_degree_le_three_of_ne`);
  3. Even on the valid halving/doubling step tuple `(h, h, h, 2h)` (`h > 0`), the nonlinear IVP
     `y' = 2t`, `y(t) = t²` incurs an exact `-(21 / 13) h²` one-step error after Step 3
     (`postFilter_doubling_step_sq_sub_eq`, `not_exists_order_three_bound_doubling_step`) and an
     exact `(7 / 2) h²` multistep residual (`postFilteredMultistepDefect_doubling_step_sq_eq`,
     `not_exists_multistep_order_three_bound_doubling_step`), refuting unrestricted third-order
     accuracy under both one-step and multistep formulations;
  4. **Sharp repair (`k_{n-2} = k_n`)**: Degree-`≤ 3` exactness holds if and only if
     `k_{n-2} = k_n` and `β_n = adaptiveBeta k_{n-3} k_{n-2} k_{n-1} k_n`
     (`filteredIE23IdealStep_poly_degree_le_three_iff`), in which case `β_{n2}` is independent of
     `k_{n-3}` and strictly negative on positive steps, `postFilteredMultistepDefect` vanishes on
     all polynomials of degree `≤ 3` for every origin `t_{n-2}`, and the Banach-space nonlinear
     method achieves `O((2 k_n + k_{n-1})⁴)` local error
     (`norm_postFilter_isImplicitEulerStep_sub_le`).
-/

@[expose] public section

namespace Papers.arxiv_2504_00405

open Polynomial

/-! ### Adaptive Post-Filter Coefficients and Constant-Step Reduction -/

section AdaptiveBeta

/-- Numerator `β_{n1} = -k_n ^ 2 * (k_nm1 + k_n) * (k_nm2 + 2 * (k_nm1 + k_n))` of the variable-step
post-filter coefficient. -/
noncomputable def adaptiveBetaNum (k_nm2 k_nm1 k_n : ℝ) : ℝ :=
  -k_n ^ 2 * (k_nm1 + k_n) * (k_nm2 + 2 * (k_nm1 + k_n))

/-- Definitional unfolding of `adaptiveBetaNum`. -/
lemma adaptiveBetaNum_def (k_nm2 k_nm1 k_n : ℝ) :
    adaptiveBetaNum k_nm2 k_nm1 k_n =
      -k_n ^ 2 * (k_nm1 + k_n) * (k_nm2 + 2 * (k_nm1 + k_n)) := rfl

/-- Denominator `β_{n2}` of the variable-step post-filter coefficient. -/
noncomputable def adaptiveBetaDenom (k_nm3 k_nm2 k_nm1 k_n : ℝ) : ℝ :=
  2 * k_nm1 * (2 * (k_nm1 + k_n) * k_nm2 ^ 2 +
    (k_nm1 ^ 2 - 5 * k_n * k_nm1 - 7 * k_n ^ 2) * k_nm2 +
    3 * k_nm3 * (k_nm2 - k_n) * (k_nm1 + k_n) - 2 * k_nm1 * k_n * (k_nm1 + k_n))

/-- Definitional unfolding of `adaptiveBetaDenom`. -/
lemma adaptiveBetaDenom_def (k_nm3 k_nm2 k_nm1 k_n : ℝ) :
    adaptiveBetaDenom k_nm3 k_nm2 k_nm1 k_n =
      2 * k_nm1 * (2 * (k_nm1 + k_n) * k_nm2 ^ 2 +
        (k_nm1 ^ 2 - 5 * k_n * k_nm1 - 7 * k_n ^ 2) * k_nm2 +
        3 * k_nm3 * (k_nm2 - k_n) * (k_nm1 + k_n) - 2 * k_nm1 * k_n * (k_nm1 + k_n)) := rfl

/-- Variable-step post-filter coefficient `β_n = β_{n1} / β_{n2}`. -/
noncomputable def adaptiveBeta (k_nm3 k_nm2 k_nm1 k_n : ℝ) : ℝ :=
  adaptiveBetaNum k_nm2 k_nm1 k_n / adaptiveBetaDenom k_nm3 k_nm2 k_nm1 k_n

/-- Definitional unfolding of `adaptiveBeta`. -/
lemma adaptiveBeta_def (k_nm3 k_nm2 k_nm1 k_n : ℝ) :
    adaptiveBeta k_nm3 k_nm2 k_nm1 k_n =
      adaptiveBetaNum k_nm2 k_nm1 k_n / adaptiveBetaDenom k_nm3 k_nm2 k_nm1 k_n := rfl

@[simp, grind =] lemma adaptiveBetaNum_zero_right (k_nm2 k_nm1 : ℝ) :
    adaptiveBetaNum k_nm2 k_nm1 0 = 0 := by simp [adaptiveBetaNum_def]

@[simp, grind =] lemma adaptiveBeta_zero_right (k_nm3 k_nm2 k_nm1 : ℝ) :
    adaptiveBeta k_nm3 k_nm2 k_nm1 0 = 0 := by simp [adaptiveBeta_def]

/-- Strict negativity of `adaptiveBetaNum k_nm2 k_nm1 k_n` for positive step sizes. -/
theorem adaptiveBetaNum_neg_of_pos {k_nm2 k_nm1 k_n : ℝ}
    (hk_nm2 : 0 < k_nm2) (hk_nm1 : 0 < k_nm1) (hk_n : 0 < k_n) :
    adaptiveBetaNum k_nm2 k_nm1 k_n < 0 := by
  rw [adaptiveBetaNum_def]
  have hpos : 0 < k_n ^ 2 * (k_nm1 + k_n) * (k_nm2 + 2 * (k_nm1 + k_n)) := by positivity
  linarith

/-- Closed-form factorization of `adaptiveBetaDenom` at `k_n = 0`. -/
theorem adaptiveBetaDenom_zero_right (k_nm3 k_nm2 k_nm1 : ℝ) :
    adaptiveBetaDenom k_nm3 k_nm2 k_nm1 0 =
      2 * k_nm1 ^ 2 * k_nm2 * (2 * k_nm2 + k_nm1 + 3 * k_nm3) := by
  rw [adaptiveBetaDenom_def]; ring

/-- Strict positivity of `adaptiveBetaDenom k_nm3 k_nm2 k_nm1 0` for positive history steps. -/
theorem adaptiveBetaDenom_zero_right_pos {k_nm3 k_nm2 k_nm1 : ℝ}
    (hk_nm3 : 0 < k_nm3) (hk_nm2 : 0 < k_nm2) (hk_nm1 : 0 < k_nm1) :
    0 < adaptiveBetaDenom k_nm3 k_nm2 k_nm1 0 := by
  rw [adaptiveBetaDenom_zero_right]; positivity

/-- Quartic homogeneity of `adaptiveBetaNum` under simultaneous step rescaling. -/
theorem adaptiveBetaNum_mul_left (h k_nm2 k_nm1 k_n : ℝ) :
    adaptiveBetaNum (h * k_nm2) (h * k_nm1) (h * k_n) =
      h ^ 4 * adaptiveBetaNum k_nm2 k_nm1 k_n := by
  rw [adaptiveBetaNum_def, adaptiveBetaNum_def]; ring

/-- Quartic homogeneity of `adaptiveBetaDenom` under simultaneous step rescaling. -/
theorem adaptiveBetaDenom_mul_left (h k_nm3 k_nm2 k_nm1 k_n : ℝ) :
    adaptiveBetaDenom (h * k_nm3) (h * k_nm2) (h * k_nm1) (h * k_n) =
      h ^ 4 * adaptiveBetaDenom k_nm3 k_nm2 k_nm1 k_n := by
  rw [adaptiveBetaDenom_def, adaptiveBetaDenom_def]; ring

/-- Scale invariance of `adaptiveBeta` under simultaneous nonzero rescaling of all four steps. -/
theorem adaptiveBeta_mul_left {h : ℝ} (hh : h ≠ 0) (k_nm3 k_nm2 k_nm1 k_n : ℝ) :
    adaptiveBeta (h * k_nm3) (h * k_nm2) (h * k_nm1) (h * k_n) =
      adaptiveBeta k_nm3 k_nm2 k_nm1 k_n := by
  rw [adaptiveBeta_def, adaptiveBeta_def, adaptiveBetaNum_mul_left, adaptiveBetaDenom_mul_left,
    mul_div_mul_left _ _ (pow_ne_zero 4 hh)]

/-- Constant-step simplification `adaptiveBetaNum k k k = -10 * k ^ 4`. -/
theorem adaptiveBetaNum_const_step (k : ℝ) : adaptiveBetaNum k k k = -10 * k ^ 4 := by
  rw [adaptiveBetaNum_def]; ring

/-- Constant-step simplification `adaptiveBetaDenom k k k k = -22 * k ^ 4`. -/
theorem adaptiveBetaDenom_const_step (k : ℝ) : adaptiveBetaDenom k k k k = -22 * k ^ 4 := by
  rw [adaptiveBetaDenom_def]; ring

/-- Constant-step reduction `adaptiveBeta k k k k = 5 / 11` for `k ≠ 0`. -/
@[simp, grind =] theorem adaptiveBeta_const_step {k : ℝ} (hk : k ≠ 0) :
    adaptiveBeta k k k k = 5 / 11 := by
  rw [adaptiveBeta_def, adaptiveBetaNum_const_step, adaptiveBetaDenom_const_step]
  have hk4 : k ^ 4 ≠ 0 := pow_ne_zero 4 hk
  field_simp [hk4]; norm_num

end AdaptiveBeta

/-! ### Step-Elimination Inversion and Unshifted Cubic Derivation -/

section StepElimination

section VectorValued

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Algebraic inverse of `postFilter` solving `postFilter β_n k_nm2 k_nm1 k_n y_nm2 y_nm1 y_n y^* =
y_np1` for the intermediate Implicit Euler state `y^*`. -/
noncomputable def postFilterInv (β_n k_nm2 k_nm1 k_n : ℝ) (y_nm2 y_nm1 y_n y_np1 : E) : E :=
  ((2 * β_n * k_nm1) / ((k_nm2 + k_nm1) * ((2 * β_n * k_nm1) / (k_nm1 + k_n) - 1))) • y_nm2 -
    ((β_n * ((2 * k_n) / (k_nm1 + k_n) + 2)) / ((2 * β_n * k_nm1) / (k_nm1 + k_n) - 1)) • y_nm1 -
    ((β_n * (-(2 * k_nm2) / (k_nm2 + k_nm1) - 2)) /
      ((2 * β_n * k_nm1) / (k_nm1 + k_n) - 1)) • y_n -
    (1 / ((2 * β_n * k_nm1) / (k_nm1 + k_n) - 1)) • y_np1

/-- Definitional unfolding of `postFilterInv`. -/
lemma postFilterInv_def (β_n k_nm2 k_nm1 k_n : ℝ) (y_nm2 y_nm1 y_n y_np1 : E) :
    postFilterInv β_n k_nm2 k_nm1 k_n y_nm2 y_nm1 y_n y_np1 =
      ((2 * β_n * k_nm1) / ((k_nm2 + k_nm1) * ((2 * β_n * k_nm1) / (k_nm1 + k_n) - 1))) • y_nm2 -
        ((β_n * ((2 * k_n) / (k_nm1 + k_n) + 2)) /
          ((2 * β_n * k_nm1) / (k_nm1 + k_n) - 1)) • y_nm1 -
        ((β_n * (-(2 * k_nm2) / (k_nm2 + k_nm1) - 2)) /
          ((2 * β_n * k_nm1) / (k_nm1 + k_n) - 1)) • y_n -
        (1 / ((2 * β_n * k_nm1) / (k_nm1 + k_n) - 1)) • y_np1 := rfl

@[simp, grind =] lemma postFilterInv_zero (β_n k_nm2 k_nm1 k_n : ℝ) :
    postFilterInv β_n k_nm2 k_nm1 k_n (0 : E) 0 0 0 = 0 := by simp [postFilterInv_def]

lemma map_postFilterInv {F : Type*} [AddCommGroup F] [Module ℝ F] (φ : E →ₗ[ℝ] F)
    (β_n k_nm2 k_nm1 k_n : ℝ) (y_nm2 y_nm1 y_n y_np1 : E) :
    φ (postFilterInv β_n k_nm2 k_nm1 k_n y_nm2 y_nm1 y_n y_np1) =
      postFilterInv β_n k_nm2 k_nm1 k_n (φ y_nm2) (φ y_nm1) (φ y_n) (φ y_np1) := by
  simp only [postFilterInv_def, map_sub, map_smul]

private lemma smul_postFilterInv_eq {β_n k_nm1 k_n : ℝ} (k_nm2 : ℝ)
    (hd : (2 * β_n * k_nm1) / (k_nm1 + k_n) - 1 ≠ 0) (y_nm2 y_nm1 y_n y_np1 : E) :
    ((2 * β_n * k_nm1) / (k_nm1 + k_n) - 1) •
        postFilterInv β_n k_nm2 k_nm1 k_n y_nm2 y_nm1 y_n y_np1 =
      ((2 * β_n * k_nm1) / (k_nm2 + k_nm1)) • y_nm2 -
        (β_n * ((2 * k_n) / (k_nm1 + k_n) + 2)) • y_nm1 -
        (β_n * (-(2 * k_nm2) / (k_nm2 + k_nm1) - 2)) • y_n - y_np1 := by
  rw [postFilterInv_def, div_mul_eq_div_div]
  simp only [smul_sub, smul_smul, mul_div_cancel₀ _ hd, one_smul]

/-- Exact equivalence between `postFilter β_n k_nm2 k_nm1 k_n y_nm2 y_nm1 y_n y_star = y_np1`
and `y_star = postFilterInv β_n k_nm2 k_nm1 k_n y_nm2 y_nm1 y_n y_np1` whenever
`(2 * β_n * k_nm1) / (k_nm1 + k_n) - 1 ≠ 0`. -/
theorem postFilter_eq_iff_postFilterInv {β_n k_nm2 k_nm1 k_n : ℝ}
    (hd : (2 * β_n * k_nm1) / (k_nm1 + k_n) - 1 ≠ 0)
    (y_nm2 y_nm1 y_n y_star y_np1 : E) :
    postFilter β_n k_nm2 k_nm1 k_n y_nm2 y_nm1 y_n y_star = y_np1 ↔
      y_star = postFilterInv β_n k_nm2 k_nm1 k_n y_nm2 y_nm1 y_n y_np1 := by
  let d : ℝ := (2 * β_n * k_nm1) / (k_nm1 + k_n) - 1
  have hd' : d ≠ 0 := hd
  have h1d : 1 - (2 * β_n * k_nm1) / (k_nm1 + k_n) = -d := by dsimp [d]; ring
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [postFilter_eq_linear_comb, h1d] at h
    have hdiff : d • (y_star - postFilterInv β_n k_nm2 k_nm1 k_n y_nm2 y_nm1 y_n y_np1) = 0 := by
      rw [smul_sub, smul_postFilterInv_eq k_nm2 hd, ← h]; module
    have hzero := congrArg (fun x : E ↦ d⁻¹ • x) hdiff
    rw [smul_smul, inv_mul_cancel₀ hd', one_smul, smul_zero] at hzero
    exact sub_eq_zero.mp hzero
  · rw [h, postFilter_eq_linear_comb, h1d, neg_smul, smul_postFilterInv_eq k_nm2 hd]; module

/-- Constant-step reduction of `postFilterInv (5 / 11) k k k` for `k ≠ 0`. -/
theorem postFilterInv_five_elevenths_const_step {k : ℝ} (hk : k ≠ 0)
    (y_nm2 y_nm1 y_n y_np1 : E) :
    postFilterInv (5 / 11) k k k y_nm2 y_nm1 y_n y_np1 =
      (11 / 6 : ℝ) • y_np1 - (5 / 2 : ℝ) • y_n +
        (5 / 2 : ℝ) • y_nm1 - (5 / 6 : ℝ) • y_nm2 := by
  have hd : (2 * (5 / 11 : ℝ) * k) / (k + k) - 1 ≠ 0 := by
    have h2k : k + k ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero hk
    rw [show (2 * (5 / 11 : ℝ) * k) / (k + k) - 1 = -6 / 11 by field_simp [h2k]; ring]; norm_num
  symm
  rw [← postFilter_eq_iff_postFilterInv hd, postFilter_five_elevenths_eq_iff hk]

/-- Variable-step step-eliminated multistep residual `(y^*_{n+1} - ỹ_n) - k_n • (y^*_{n+1})'`
formed by substituting `postFilterInv` into the pre-filtered Implicit Euler equation. -/
noncomputable def postFilteredMultistepDefect (β_n k_nm2 k_nm1 k_n : ℝ)
    (y_nm2 y_nm1 y_n y_np1 dy_nm2 dy_nm1 dy_n dy_np1 : E) : E :=
  (postFilterInv β_n k_nm2 k_nm1 k_n y_nm2 y_nm1 y_n y_np1 -
    preFilter (adaptiveAlpha k_nm2 k_nm1 k_n) k_nm2 k_nm1 y_nm2 y_nm1 y_n) -
    k_n • postFilterInv β_n k_nm2 k_nm1 k_n dy_nm2 dy_nm1 dy_n dy_np1

/-- Definitional unfolding of `postFilteredMultistepDefect`. -/
lemma postFilteredMultistepDefect_def (β_n k_nm2 k_nm1 k_n : ℝ)
    (y_nm2 y_nm1 y_n y_np1 dy_nm2 dy_nm1 dy_n dy_np1 : E) :
    postFilteredMultistepDefect β_n k_nm2 k_nm1 k_n
        y_nm2 y_nm1 y_n y_np1 dy_nm2 dy_nm1 dy_n dy_np1 =
      (postFilterInv β_n k_nm2 k_nm1 k_n y_nm2 y_nm1 y_n y_np1 -
        preFilter (adaptiveAlpha k_nm2 k_nm1 k_n) k_nm2 k_nm1 y_nm2 y_nm1 y_n) -
        k_n • postFilterInv β_n k_nm2 k_nm1 k_n dy_nm2 dy_nm1 dy_n dy_np1 := rfl

@[simp, grind =] lemma postFilteredMultistepDefect_zero (β_n k_nm2 k_nm1 k_n : ℝ) :
    postFilteredMultistepDefect β_n k_nm2 k_nm1 k_n (0 : E) 0 0 0 0 0 0 0 = 0 := by
  simp [postFilteredMultistepDefect_def]

/-- For an autonomous linear vector field `L : E →ₗ[ℝ] E`, any trajectory step generated by
`preFilter (adaptiveAlpha k_nm2 k_nm1 k_n)`, `IsImplicitEulerStep`, and `postFilter β_n` with
`(2 * β_n * k_nm1) / (k_nm1 + k_n) - 1 ≠ 0` satisfies `postFilteredMultistepDefect = 0`. -/
theorem postFilteredMultistepDefect_linear_eq_zero (L : E →ₗ[ℝ] E) (t_np1 : ℝ)
    {β_n k_nm2 k_nm1 k_n : ℝ} (hd : (2 * β_n * k_nm1) / (k_nm1 + k_n) - 1 ≠ 0)
    {y_nm2 y_nm1 y_n y_star y_np1 : E}
    (hie : IsImplicitEulerStep (fun _ u ↦ L u) t_np1 k_n
      (preFilter (adaptiveAlpha k_nm2 k_nm1 k_n) k_nm2 k_nm1 y_nm2 y_nm1 y_n) y_star)
    (hpost : postFilter β_n k_nm2 k_nm1 k_n y_nm2 y_nm1 y_n y_star = y_np1) :
    postFilteredMultistepDefect β_n k_nm2 k_nm1 k_n
        y_nm2 y_nm1 y_n y_np1 (L y_nm2) (L y_nm1) (L y_n) (L y_np1) = 0 := by
  have hy_star := (postFilter_eq_iff_postFilterInv hd y_nm2 y_nm1 y_n y_star y_np1).mp hpost
  rw [postFilteredMultistepDefect_def, ← map_postFilterInv, ← hy_star, sub_eq_zero]
  exact isImplicitEulerStep_iff.mp hie

/-- Constant-step identity relating `postFilteredMultistepDefect (adaptiveBeta k k k k) k k k`
to `iePrePost3.multistepDefect` for `k ≠ 0`. -/
theorem postFilteredMultistepDefect_const_step_eq_iePrePost3 (y y' : ℝ → E) (t : ℝ)
    {k : ℝ} (hk : k ≠ 0) :
    (6 / 11 : ℝ) • postFilteredMultistepDefect (adaptiveBeta k k k k) k k k
        (y t) (y (t + k)) (y (t + 2 * k)) (y (t + 3 * k))
        (y' t) (y' (t + k)) (y' (t + 2 * k)) (y' (t + 3 * k)) =
      iePrePost3.multistepDefect y y' t k := by
  rw [postFilteredMultistepDefect_def, adaptiveBeta_const_step hk, adaptiveAlpha_const_step hk,
    postFilterInv_five_elevenths_const_step hk, postFilterInv_five_elevenths_const_step hk,
    multistepDefect_iePrePost3_eq y y' t hk]

end VectorValued

section UnshiftedCubicDerivation

private lemma mul_postFilteredMultistepDefect_real_eq {β k₂ k₃ : ℝ} (k₁ : ℝ)
    (hd : (2 * β * k₂) / (k₂ + k₃) - 1 ≠ 0) (y₁ y₂ y₃ y₄ dy₁ dy₂ dy₃ dy₄ : ℝ) :
    ((2 * β * k₂) / (k₂ + k₃) - 1) *
        ((postFilterInv β k₁ k₂ k₃ y₁ y₂ y₃ y₄ -
            preFilter (adaptiveAlpha k₁ k₂ k₃) k₁ k₂ y₁ y₂ y₃) -
          k₃ * postFilterInv β k₁ k₂ k₃ dy₁ dy₂ dy₃ dy₄) =
      (((2 * β * k₂) / (k₁ + k₂)) * y₁ - β * ((2 * k₃) / (k₂ + k₃) + 2) * y₂ -
          β * (-(2 * k₁) / (k₁ + k₂) - 2) * y₃ - y₄) -
        ((2 * β * k₂) / (k₂ + k₃) - 1) * preFilter (adaptiveAlpha k₁ k₂ k₃) k₁ k₂ y₁ y₂ y₃ -
        k₃ * (((2 * β * k₂) / (k₁ + k₂)) * dy₁ - β * ((2 * k₃) / (k₂ + k₃) + 2) * dy₂ -
          β * (-(2 * k₁) / (k₁ + k₂) - 2) * dy₃ - dy₄) := by
  have h1 := smul_postFilterInv_eq (E := ℝ) k₁ hd y₁ y₂ y₃ y₄
  have h2 := smul_postFilterInv_eq (E := ℝ) k₁ hd dy₁ dy₂ dy₃ dy₄
  simp only [smul_eq_mul] at h1 h2
  calc ((2 * β * k₂) / (k₂ + k₃) - 1) *
          ((postFilterInv β k₁ k₂ k₃ y₁ y₂ y₃ y₄ -
              preFilter (adaptiveAlpha k₁ k₂ k₃) k₁ k₂ y₁ y₂ y₃) -
            k₃ * postFilterInv β k₁ k₂ k₃ dy₁ dy₂ dy₃ dy₄)
      = ((2 * β * k₂) / (k₂ + k₃) - 1) * postFilterInv β k₁ k₂ k₃ y₁ y₂ y₃ y₄ -
          ((2 * β * k₂) / (k₂ + k₃) - 1) * preFilter (adaptiveAlpha k₁ k₂ k₃) k₁ k₂ y₁ y₂ y₃ -
          k₃ * (((2 * β * k₂) / (k₂ + k₃) - 1) * postFilterInv β k₁ k₂ k₃ dy₁ dy₂ dy₃ dy₄) := by
          ring
    _ = _ := by rw [h1, h2]

/-- Exact algebraic identity underlying the unshifted cubic derivation at `n = 3`: for
`k₁ ≠ 0`, `k₂ ≠ 0`, `k₁ + k₂ ≠ 0`, `k₂ + k₃ ≠ 0`, and `(2 * β * k₂) / (k₂ + k₃) - 1 ≠ 0`,
rescaling the step-eliminated residual on `y(t) = t³` at `(k₀, k₀ + k₁, k₀ + k₁ + k₂,
k₀ + k₁ + k₂ + k₃)` yields `adaptiveBetaDenom k₀ k₁ k₂ k₃ * β - adaptiveBetaNum k₁ k₂ k₃`. -/
theorem postFilteredMultistepDefect_unshifted_cube_mul_eq
    {k₀ k₁ k₂ k₃ β : ℝ} (hk1 : k₁ ≠ 0) (hk2 : k₂ ≠ 0)
    (hk12 : k₁ + k₂ ≠ 0) (hk23 : k₂ + k₃ ≠ 0)
    (hd : (2 * β * k₂) / (k₂ + k₃) - 1 ≠ 0) :
    (k₂ + k₃) * ((2 * β * k₂) / (k₂ + k₃) - 1) *
        ((postFilterInv β k₁ k₂ k₃ (k₀ ^ 3) ((k₀ + k₁) ^ 3) ((k₀ + k₁ + k₂) ^ 3)
              ((k₀ + k₁ + k₂ + k₃) ^ 3) -
            preFilter (adaptiveAlpha k₁ k₂ k₃) k₁ k₂ (k₀ ^ 3) ((k₀ + k₁) ^ 3)
              ((k₀ + k₁ + k₂) ^ 3)) -
          k₃ * postFilterInv β k₁ k₂ k₃ (3 * k₀ ^ 2) (3 * (k₀ + k₁) ^ 2)
            (3 * (k₀ + k₁ + k₂) ^ 2) (3 * (k₀ + k₁ + k₂ + k₃) ^ 2)) =
      adaptiveBetaDenom k₀ k₁ k₂ k₃ * β - adaptiveBetaNum k₁ k₂ k₃ := by
  have hk21 : k₂ + k₁ ≠ 0 := by rwa [add_comm]
  rw [mul_assoc, mul_postFilteredMultistepDefect_real_eq k₁ hd, preFilter_eq_linear_comb,
    adaptiveAlpha_def, adaptiveBetaDenom_def, adaptiveBetaNum_def]
  simp only [smul_eq_mul]
  field_simp [hk1, hk2, hk12, hk21, hk23]
  ring

/-- Equivalence between exactness of the step-eliminated equation on `y(t) = t³` at
`(k₀, k₀ + k₁, k₀ + k₁ + k₂, k₀ + k₁ + k₂ + k₃)` and the linear equation
`adaptiveBetaDenom k₀ k₁ k₂ k₃ * β = adaptiveBetaNum k₁ k₂ k₃`. -/
theorem postFilteredMultistepDefect_unshifted_cube_eq_zero_iff
    {k₀ k₁ k₂ k₃ β : ℝ} (hk1 : k₁ ≠ 0) (hk2 : k₂ ≠ 0)
    (hk12 : k₁ + k₂ ≠ 0) (hk23 : k₂ + k₃ ≠ 0)
    (hd : (2 * β * k₂) / (k₂ + k₃) - 1 ≠ 0) :
    (postFilterInv β k₁ k₂ k₃ (k₀ ^ 3) ((k₀ + k₁) ^ 3) ((k₀ + k₁ + k₂) ^ 3)
          ((k₀ + k₁ + k₂ + k₃) ^ 3) -
        preFilter (adaptiveAlpha k₁ k₂ k₃) k₁ k₂ (k₀ ^ 3) ((k₀ + k₁) ^ 3)
          ((k₀ + k₁ + k₂) ^ 3) =
      k₃ * postFilterInv β k₁ k₂ k₃ (3 * k₀ ^ 2) (3 * (k₀ + k₁) ^ 2)
        (3 * (k₀ + k₁ + k₂) ^ 2) (3 * (k₀ + k₁ + k₂ + k₃) ^ 2)) ↔
      adaptiveBetaDenom k₀ k₁ k₂ k₃ * β = adaptiveBetaNum k₁ k₂ k₃ := by
  rw [← sub_eq_zero, ← sub_eq_zero (a := adaptiveBetaDenom k₀ k₁ k₂ k₃ * β),
    ← postFilteredMultistepDefect_unshifted_cube_mul_eq hk1 hk2 hk12 hk23 hd,
    mul_eq_zero, or_iff_right (mul_ne_zero hk23 hd)]

/-- When `adaptiveBetaDenom k₀ k₁ k₂ k₃ ≠ 0`, exactness of the step-eliminated equation on
`y(t) = t³` at `(k₀, k₀ + k₁, k₀ + k₁ + k₂, k₀ + k₁ + k₂ + k₃)` holds if and only if
`β = adaptiveBeta k₀ k₁ k₂ k₃`. -/
theorem postFilteredMultistepDefect_unshifted_cube_iff_eq
    {k₀ k₁ k₂ k₃ β : ℝ} (hk1 : k₁ ≠ 0) (hk2 : k₂ ≠ 0)
    (hk12 : k₁ + k₂ ≠ 0) (hk23 : k₂ + k₃ ≠ 0)
    (hd : (2 * β * k₂) / (k₂ + k₃) - 1 ≠ 0)
    (hdenom : adaptiveBetaDenom k₀ k₁ k₂ k₃ ≠ 0) :
    (postFilterInv β k₁ k₂ k₃ (k₀ ^ 3) ((k₀ + k₁) ^ 3) ((k₀ + k₁ + k₂) ^ 3)
          ((k₀ + k₁ + k₂ + k₃) ^ 3) -
        preFilter (adaptiveAlpha k₁ k₂ k₃) k₁ k₂ (k₀ ^ 3) ((k₀ + k₁) ^ 3)
          ((k₀ + k₁ + k₂) ^ 3) =
      k₃ * postFilterInv β k₁ k₂ k₃ (3 * k₀ ^ 2) (3 * (k₀ + k₁) ^ 2)
        (3 * (k₀ + k₁ + k₂) ^ 2) (3 * (k₀ + k₁ + k₂ + k₃) ^ 2)) ↔
      β = adaptiveBeta k₀ k₁ k₂ k₃ := by
  rw [postFilteredMultistepDefect_unshifted_cube_eq_zero_iff hk1 hk2 hk12 hk23 hd,
    adaptiveBeta_def, mul_comm, eq_div_iff hdenom]

end UnshiftedCubicDerivation

end StepElimination

/-! ### Ideal Post-Filtered Step and Errata Disproofs for Unrestricted Variable Steps -/

section UnrestrictedStepDisproofs

section IdealStep

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Ideal one-step Filtered-IE23 operator applying `preFilter (adaptiveAlpha k_nm2 k_nm1 k_n)`,
an exact Implicit Euler increment `k_n • dy_np1`, and `postFilter β_n`. -/
noncomputable def filteredIE23IdealStep (β_n k_nm2 k_nm1 k_n : ℝ)
    (y_nm2 y_nm1 y_n dy_np1 : E) : E :=
  postFilter β_n k_nm2 k_nm1 k_n y_nm2 y_nm1 y_n
    (preFilter (adaptiveAlpha k_nm2 k_nm1 k_n) k_nm2 k_nm1 y_nm2 y_nm1 y_n + k_n • dy_np1)

/-- Definitional unfolding of `filteredIE23IdealStep`. -/
lemma filteredIE23IdealStep_def (β_n k_nm2 k_nm1 k_n : ℝ)
    (y_nm2 y_nm1 y_n dy_np1 : E) :
    filteredIE23IdealStep β_n k_nm2 k_nm1 k_n y_nm2 y_nm1 y_n dy_np1 =
      postFilter β_n k_nm2 k_nm1 k_n y_nm2 y_nm1 y_n
        (preFilter (adaptiveAlpha k_nm2 k_nm1 k_n) k_nm2 k_nm1 y_nm2 y_nm1 y_n +
          k_n • dy_np1) := rfl

@[simp, grind =] lemma filteredIE23IdealStep_zero (β_n k_nm2 k_nm1 k_n : ℝ) :
    filteredIE23IdealStep β_n k_nm2 k_nm1 k_n (0 : E) 0 0 0 = 0 := by
  simp [filteredIE23IdealStep_def]

lemma filteredIE23IdealStep_add (β_n k_nm2 k_nm1 k_n : ℝ)
    (y_nm2 y_nm1 y_n dy_np1 z_nm2 z_nm1 z_n dz_np1 : E) :
    filteredIE23IdealStep β_n k_nm2 k_nm1 k_n
        (y_nm2 + z_nm2) (y_nm1 + z_nm1) (y_n + z_n) (dy_np1 + dz_np1) =
      filteredIE23IdealStep β_n k_nm2 k_nm1 k_n y_nm2 y_nm1 y_n dy_np1 +
        filteredIE23IdealStep β_n k_nm2 k_nm1 k_n z_nm2 z_nm1 z_n dz_np1 := by
  rw [filteredIE23IdealStep_def, filteredIE23IdealStep_def, filteredIE23IdealStep_def,
    preFilter_add, smul_add, add_add_add_comm, postFilter_add]

private lemma eq_of_preFilteredDefect_eq_zero {α_n k_nm2 k_nm1 k_n : ℝ}
    {y_nm2 y_nm1 y_n y_np1 dy_np1 : E}
    (h : preFilteredDefect α_n k_nm2 k_nm1 k_n y_nm2 y_nm1 y_n y_np1 dy_np1 = 0) :
    preFilter α_n k_nm2 k_nm1 y_nm2 y_nm1 y_n + k_n • dy_np1 = y_np1 := by
  rw [preFilteredDefect_def, sub_eq_zero, sub_eq_iff_eq_add'] at h; exact h.symm

/-- Exactness of `filteredIE23IdealStep` on constant functions for arbitrary `β_n : ℝ` when
`k_nm1 + k_nm2 ≠ 0` and `k_n + k_nm1 ≠ 0`. -/
theorem filteredIE23IdealStep_const {k_nm2 k_nm1 k_n : ℝ}
    (h12 : k_nm1 + k_nm2 ≠ 0) (h23 : k_n + k_nm1 ≠ 0) (β_n : ℝ) (c₀ : E) :
    filteredIE23IdealStep β_n k_nm2 k_nm1 k_n c₀ c₀ c₀ 0 = c₀ := by
  rw [filteredIE23IdealStep_def,
    eq_of_preFilteredDefect_eq_zero
      (preFilteredDefect_const h12 (adaptiveAlpha k_nm2 k_nm1 k_n) k_n c₀),
    postFilter_def, discreteCurvature_const h23, discreteCurvature_const h12,
    sub_self, smul_zero, sub_zero]

/-- Exactness of `filteredIE23IdealStep` on centered affine functions
`fun t ↦ c₀ + (t - t_np1) • c₁` for arbitrary `β_n : ℝ` when `k_nm1 + k_nm2 ≠ 0` and
`k_n + k_nm1 ≠ 0`. -/
theorem filteredIE23IdealStep_centered_affine {t_nm2 t_nm1 t_n t_np1 k_nm2 k_nm1 k_n : ℝ}
    (hn1 : t_nm1 = t_nm2 + k_nm2) (hn : t_n = t_nm1 + k_nm1) (hnp1 : t_np1 = t_n + k_n)
    (h12 : k_nm1 + k_nm2 ≠ 0) (h23 : k_n + k_nm1 ≠ 0) (β_n : ℝ) (c₀ c₁ : E) :
    filteredIE23IdealStep β_n k_nm2 k_nm1 k_n
        (c₀ + (t_nm2 - t_np1) • c₁) (c₀ + (t_nm1 - t_np1) • c₁)
        (c₀ + (t_n - t_np1) • c₁) c₁ = c₀ := by
  have hpre := eq_of_preFilteredDefect_eq_zero
    (preFilteredDefect_centered_affine hn1 hn hnp1 h12 (adaptiveAlpha k_nm2 k_nm1 k_n) c₀ c₁)
  rw [sub_self, zero_smul, add_zero] at hpre
  let b₀ : E := c₀ - t_np1 • c₁
  have hval (t : ℝ) : c₀ + (t - t_np1) • c₁ = b₀ + t • c₁ := by dsimp [b₀]; module
  have hc₀ : c₀ = b₀ + t_np1 • c₁ := by dsimp [b₀]; module
  rw [filteredIE23IdealStep_def, hpre, hval t_nm2, hval t_nm1, hval t_n]
  nth_rw 1 [hc₀]
  rw [postFilter_def]
  have hcurv1 : discreteCurvature k_nm1 k_n (b₀ + t_nm1 • c₁) (b₀ + t_n • c₁) (b₀ + t_np1 • c₁) =
      0 := by
    rw [hnp1, hn]; exact discreteCurvature_affine h23 t_nm1 b₀ c₁
  have hcurv2 : discreteCurvature k_nm2 k_nm1 (b₀ + t_nm2 • c₁) (b₀ + t_nm1 • c₁) (b₀ + t_n • c₁) =
      0 := by
    rw [hn, hn1]; exact discreteCurvature_affine h12 t_nm2 b₀ c₁
  rw [hcurv1, hcurv2, sub_self, smul_zero, sub_zero, ← hc₀]

/-- Exact evaluation of `filteredIE23IdealStep` on centered quadratic monomials
`fun t ↦ ((t - t_np1) ^ 2) • c₂`: when `k_nm2 ≠ 0`, `k_nm1 ≠ 0`, `k_nm1 + k_nm2 ≠ 0`, and
`k_n + k_nm1 ≠ 0`, the step output equals `(-2 * β_n * k_nm1 * (k_n - k_nm2)) • c₂`. -/
theorem filteredIE23IdealStep_centered_sq_smul {t_nm2 t_nm1 t_n t_np1 k_nm2 k_nm1 k_n : ℝ}
    (hn1 : t_nm1 = t_nm2 + k_nm2) (hn : t_n = t_nm1 + k_nm1) (hnp1 : t_np1 = t_n + k_n)
    (hk_nm2 : k_nm2 ≠ 0) (hk_nm1 : k_nm1 ≠ 0)
    (h12 : k_nm1 + k_nm2 ≠ 0) (h23 : k_n + k_nm1 ≠ 0) (β_n : ℝ) (c₂ : E) :
    filteredIE23IdealStep β_n k_nm2 k_nm1 k_n
        (((t_nm2 - t_np1) ^ 2) • c₂) (((t_nm1 - t_np1) ^ 2) • c₂)
        (((t_n - t_np1) ^ 2) • c₂) 0 =
      (-2 * β_n * k_nm1 * (k_n - k_nm2)) • c₂ := by
  have hdef := preFilteredDefect_centered_sq_smul hn1 hn hnp1 h12
    (adaptiveAlpha k_nm2 k_nm1 k_n) c₂
  rw [preFilterTaylorCoeffTwo_adaptiveAlpha hk_nm2 hk_nm1 h12, mul_zero, zero_smul] at hdef
  have hpre := eq_of_preFilteredDefect_eq_zero hdef
  rw [sub_self, zero_pow (by decide), zero_smul] at hpre
  have hu2 : t_nm1 - t_np1 = (t_nm2 - t_np1) + k_nm2 := by linarith
  have hu3 : t_n - t_np1 = (t_nm2 - t_np1) + k_nm2 + k_nm1 := by linarith
  have hu4 : (0 : E) = (((t_nm2 - t_np1) + k_nm2 + k_nm1 + k_n) ^ 2) • c₂ := by
    rw [show (t_nm2 - t_np1) + k_nm2 + k_nm1 + k_n = 0 by linarith, zero_pow (by decide),
      zero_smul]
  rw [filteredIE23IdealStep_def, hpre, postFilter_def, zero_sub, hu2, hu3]
  nth_rw 1 [hu4]
  rw [discreteCurvature_sub_sq h12 h23 (t_nm2 - t_np1) c₂, smul_smul, ← neg_smul]
  congr 1; ring

end IdealStep

section Counterexamples

/-- Explicit positive-step witness `(5, 6, 3, 3)` on which `adaptiveBetaDenom` vanishes while
`adaptiveBetaNum` is nonzero (`-972`). -/
theorem adaptiveBetaDenom_five_six_three_three :
    adaptiveBetaDenom 5 6 3 3 = 0 ∧ adaptiveBetaNum 6 3 3 = -972 := by
  rw [adaptiveBetaDenom_def, adaptiveBetaNum_def]; norm_num

/-- Existence of strictly positive step sizes `(k_nm3, k_nm2, k_nm1, k_n)` for which the
post-filter denominator `adaptiveBetaDenom` vanishes while `adaptiveBetaNum ≠ 0`. -/
theorem exists_pos_steps_adaptiveBetaDenom_eq_zero :
    ∃ k_nm3 k_nm2 k_nm1 k_n : ℝ,
      0 < k_nm3 ∧ 0 < k_nm2 ∧ 0 < k_nm1 ∧ 0 < k_n ∧
      adaptiveBetaDenom k_nm3 k_nm2 k_nm1 k_n = 0 ∧ adaptiveBetaNum k_nm2 k_nm1 k_n ≠ 0 := by
  refine ⟨5, 6, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num,
    adaptiveBetaDenom_five_six_three_three.1, ?_⟩
  rw [adaptiveBetaDenom_five_six_three_three.2]; norm_num

/-- Exact quadratic error formula for `filteredIE23IdealStep` on `t ↦ t ^ 2` (`dy = 2 * t`) for
positive step sizes: the one-step error equals `-2 * β_n * k_nm1 * (k_n - k_nm2)`. -/
theorem filteredIE23IdealStep_sq_sub_eq {t_nm2 t_nm1 t_n t_np1 β_n k_nm2 k_nm1 k_n : ℝ}
    (hn1 : t_nm1 = t_nm2 + k_nm2) (hn : t_n = t_nm1 + k_nm1) (hnp1 : t_np1 = t_n + k_n)
    (hk_nm2 : 0 < k_nm2) (hk_nm1 : 0 < k_nm1) (hk_n : 0 < k_n) :
    filteredIE23IdealStep β_n k_nm2 k_nm1 k_n
        (t_nm2 ^ 2) (t_nm1 ^ 2) (t_n ^ 2) (2 * t_np1) - t_np1 ^ 2 =
      -2 * β_n * k_nm1 * (k_n - k_nm2) := by
  have h12 : k_nm1 + k_nm2 ≠ 0 := by linarith
  have h23 : k_n + k_nm1 ≠ 0 := by linarith
  have hsh (t : ℝ) : t ^ 2 =
      (t_np1 ^ 2 + (t - t_np1) • (2 * t_np1)) + ((t - t_np1) ^ 2) • (1 : ℝ) := by
    simp only [smul_eq_mul]; ring
  have hsplit := filteredIE23IdealStep_add β_n k_nm2 k_nm1 k_n
    (t_np1 ^ 2 + (t_nm2 - t_np1) • (2 * t_np1))
    (t_np1 ^ 2 + (t_nm1 - t_np1) • (2 * t_np1))
    (t_np1 ^ 2 + (t_n - t_np1) • (2 * t_np1)) (2 * t_np1)
    (((t_nm2 - t_np1) ^ 2) • (1 : ℝ)) (((t_nm1 - t_np1) ^ 2) • (1 : ℝ))
    (((t_n - t_np1) ^ 2) • (1 : ℝ)) 0
  rw [← hsh t_nm2, ← hsh t_nm1, ← hsh t_n, add_zero,
    filteredIE23IdealStep_centered_affine hn1 hn hnp1 h12 h23 β_n (t_np1 ^ 2) (2 * t_np1),
    filteredIE23IdealStep_centered_sq_smul hn1 hn hnp1 hk_nm2.ne' hk_nm1.ne' h12 h23 β_n (1 : ℝ),
    smul_eq_mul, mul_one] at hsplit
  rw [hsplit, add_sub_cancel_left]

/-- Impossibility of third-order polynomial exactness when `k_nm2 ≠ k_n`: for any positive steps
`0 < k_nm2`, `0 < k_nm1`, `0 < k_n` with `k_nm2 ≠ k_n`, no post-filter parameter `β_n : ℝ` makes
`filteredIE23IdealStep` exact on all real polynomials of degree at most `3`. -/
theorem not_exists_beta_poly_degree_le_three_of_ne
    {t_nm2 t_nm1 t_n t_np1 k_nm2 k_nm1 k_n : ℝ}
    (hn1 : t_nm1 = t_nm2 + k_nm2) (hn : t_n = t_nm1 + k_nm1) (hnp1 : t_np1 = t_n + k_n)
    (hk_nm2 : 0 < k_nm2) (hk_nm1 : 0 < k_nm1) (hk_n : 0 < k_n) (hne : k_nm2 ≠ k_n) :
    ¬ ∃ β_n : ℝ, ∀ P : ℝ[X], P.degree ≤ 3 →
      filteredIE23IdealStep β_n k_nm2 k_nm1 k_n
        (P.eval t_nm2) (P.eval t_nm1) (P.eval t_n) (P.derivative.eval t_np1) =
        P.eval t_np1 := by
  rintro ⟨β_n, hpoly⟩
  have hsq := hpoly (X ^ 2) ((degree_X_pow 2).trans_le (by norm_num))
  have hd_sq : (X ^ 2 : ℝ[X]).derivative.eval t_np1 = 2 * t_np1 := by
    rw [sq, derivative_mul, derivative_X, mul_one, one_mul, eval_add, eval_X, two_mul]
  simp only [eval_pow, eval_X, hd_sq] at hsq
  have hsub := filteredIE23IdealStep_sq_sub_eq hn1 hn hnp1 hk_nm2 hk_nm1 hk_n (β_n := β_n)
  rw [hsq, sub_self] at hsub
  have hβ0 : β_n = 0 := by
    have hmul : (-2 * k_nm1 * (k_n - k_nm2)) * β_n = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) hk_nm1.ne') (sub_ne_zero.mpr hne.symm))
  subst hβ0
  have hdeg3 : ((X - C t_np1) ^ 3 : ℝ[X]).degree ≤ 3 := by
    calc ((X - C t_np1) ^ 3 : ℝ[X]).degree ≤ 3 • (X - C t_np1).degree := degree_pow_le _ 3
      _ = 3 := by rw [degree_X_sub_C]; rfl
  have hcube := hpoly ((X - C t_np1) ^ 3) hdeg3
  rw [filteredIE23IdealStep_def, postFilter_zero_coeff] at hcube
  refine preFilteredDefect_adaptiveAlpha_centered_cube_ne_zero hn1 hn hnp1 hk_nm2 hk_nm1 hk_n ?_
  rw [preFilteredDefect_def, smul_eq_mul, ← hcube]; ring

/-- Closed-form value `adaptiveBetaDenom h h h (2 * h) = -104 * h ^ 4` on `(h, h, h, 2 * h)`. -/
theorem adaptiveBetaDenom_doubling_step (h : ℝ) :
    adaptiveBetaDenom h h h (2 * h) = -104 * h ^ 4 := by
  rw [adaptiveBetaDenom_def]; ring

/-- Non-vanishing of `adaptiveBetaDenom h h h (2 * h)` for `0 < h`. -/
theorem adaptiveBetaDenom_doubling_step_ne_zero {h : ℝ} (hh : 0 < h) :
    adaptiveBetaDenom h h h (2 * h) ≠ 0 := by
  rw [adaptiveBetaDenom_doubling_step]; exact mul_ne_zero (by norm_num) (pow_ne_zero 4 hh.ne')

/-- Closed-form value `adaptiveBeta h h h (2 * h) = 21 / 26` for `0 < h`. -/
theorem adaptiveBeta_doubling_step {h : ℝ} (hh : 0 < h) :
    adaptiveBeta h h h (2 * h) = 21 / 26 := by
  have h1 : h = h * 1 := (mul_one h).symm
  rw [show 2 * h = h * 2 from mul_comm 2 h]
  nth_rw 1 [h1]; nth_rw 2 [h1]; nth_rw 3 [h1]
  rw [adaptiveBeta_mul_left hh.ne' 1 1 1 2, adaptiveBeta_def, adaptiveBetaNum_def,
    adaptiveBetaDenom_def]
  norm_num

/-- On the scalar IVP `y'(t) = 2 * t` (`f(t, u) = 2 * t`, `0`-Lipschitz in `u`) with exact
solution `y(t) = t ^ 2` on `(h, 2 * h, 3 * h, 5 * h)` (`0 < h`), Step 1 and Step 2 satisfy
`IsImplicitEulerStep` with exact intermediate value `y_2nd = (5 * h) ^ 2`. -/
theorem isImplicitEulerStep_sq_doubling_step {h : ℝ} (hh : 0 < h) :
    LipschitzWith 0 (fun (_ : ℝ) ↦ 2 * (5 * h)) ∧
      (2 * h) * ((0 : NNReal) : ℝ) < 1 ∧
      IsImplicitEulerStep (fun t _ ↦ 2 * t) (5 * h) (2 * h)
        (preFilter (adaptiveAlpha h h (2 * h)) h h (h ^ 2) ((2 * h) ^ 2) ((3 * h) ^ 2))
        ((5 * h) ^ 2) := by
  refine ⟨LipschitzWith.const _, by norm_num, ?_⟩
  rw [← preFilteredDefect_eq_zero_iff_isImplicitEulerStep]
  simpa using preFilteredDefect_adaptiveAlpha_quadratic (E := ℝ)
    (t_nm2 := h) (t_nm1 := 2 * h) (t_n := 3 * h) (t_np1 := 5 * h)
    (k_nm2 := h) (k_nm1 := h) (k_n := 2 * h)
    (by ring) (by ring) (by ring) hh.ne' hh.ne' (by linarith) 0 0 1

/-- Applying Step 3 (`postFilter (adaptiveBeta h h h (2 * h))`) after the exact Step 1 + Step 2
solve on `y(t) = t ^ 2` at `(h, h, h, 2 * h)` (`0 < h`) incurs an exact `-(21 / 13) * h ^ 2`
error. -/
theorem postFilter_doubling_step_sq_sub_eq {h : ℝ} (hh : 0 < h) :
    postFilter (adaptiveBeta h h h (2 * h)) h h (2 * h)
        (h ^ 2) ((2 * h) ^ 2) ((3 * h) ^ 2) ((5 * h) ^ 2) - (5 * h) ^ 2 =
      -(21 / 13) * h ^ 2 := by
  have h12 : h + h ≠ 0 := by linarith
  have h23 : h + 2 * h ≠ 0 := by linarith
  rw [adaptiveBeta_doubling_step hh, postFilter_eq_linear_comb]
  simp only [smul_eq_mul]; field_simp [h12, h23]; ring

private lemma not_exists_quartic_bound_of_quadratic {a : ℝ} (ha : 1 < a) {g : ℝ → ℝ}
    (hg : ∀ h : ℝ, 0 < h → |g h| = a * h ^ 2) :
    ¬ ∃ C : ℝ, ∀ h : ℝ, 0 < h → |g h| ≤ C * (2 * h + h + h) ^ 4 := by
  rintro ⟨C, hC⟩
  have h1 := hC 1 zero_lt_one
  rw [hg 1 zero_lt_one] at h1
  have hC_pos : 0 < C := by nlinarith
  let h₀ : ℝ := 1 / (128 * C + 1)
  have hh₀_pos : 0 < h₀ := by positivity
  have h_small := hC h₀ hh₀_pos
  rw [hg h₀ hh₀_pos, show C * (2 * h₀ + h₀ + h₀) ^ 4 = (256 * C * h₀ ^ 2) * h₀ ^ 2 by ring]
    at h_small
  have hdiv : a ≤ 256 * C * h₀ ^ 2 := le_of_mul_le_mul_right h_small (pow_pos hh₀_pos 2)
  have hh₀_le : 256 * C * h₀ ^ 2 ≤ 1 := by
    have hden : 0 < 128 * C + 1 := by positivity
    dsimp [h₀]
    rw [div_pow, one_pow, mul_div_assoc', div_le_one (pow_pos hden 2)]
    nlinarith [sq_nonneg C]
  linarith

/-- Asymptotic disproof of unrestricted third-order local error on the doubling step family
`(h, h, h, 2 * h)`: no constant `C : ℝ` bounds the one-step error on `y(t) = t ^ 2` by
`C * (2 * h + h + h) ^ 4` for all `0 < h`. -/
theorem not_exists_order_three_bound_doubling_step :
    ¬ ∃ C : ℝ, ∀ h : ℝ, 0 < h →
      |postFilter (adaptiveBeta h h h (2 * h)) h h (2 * h)
          (h ^ 2) ((2 * h) ^ 2) ((3 * h) ^ 2) ((5 * h) ^ 2) - (5 * h) ^ 2| ≤
        C * (2 * h + h + h) ^ 4 := by
  refine not_exists_quartic_bound_of_quadratic (a := 21 / 13) (by norm_num) fun h hh ↦ ?_
  rw [postFilter_doubling_step_sq_sub_eq hh,
    show -(21 / 13 : ℝ) * h ^ 2 = -((21 / 13) * h ^ 2) by ring, abs_neg,
    abs_of_pos (by positivity)]

/-- On `y(t) = t ^ 2` (`y'(t) = 2 * t`) at the doubling step grid `(h, h, h, 2 * h)` (`0 < h`),
the step-eliminated multistep residual equals `(7 / 2) * h ^ 2`. -/
theorem postFilteredMultistepDefect_doubling_step_sq_eq {h : ℝ} (hh : 0 < h) :
    postFilteredMultistepDefect (adaptiveBeta h h h (2 * h)) h h (2 * h)
        (h ^ 2) ((2 * h) ^ 2) ((3 * h) ^ 2) ((5 * h) ^ 2)
        (2 * h) (2 * (2 * h)) (2 * (3 * h)) (2 * (5 * h)) =
      (7 / 2) * h ^ 2 := by
  have hh_ne : h ≠ 0 := hh.ne'
  have h12 : h + h ≠ 0 := by linarith
  have h23 : h + 2 * h ≠ 0 := by linarith
  have hd_val : (2 * (21 / 26 : ℝ) * h) / (h + 2 * h) - 1 = -6 / 13 := by
    field_simp [h23]; ring
  have hd : (2 * (21 / 26 : ℝ) * h) / (h + 2 * h) - 1 ≠ 0 := by rw [hd_val]; norm_num
  rw [adaptiveBeta_doubling_step hh, postFilteredMultistepDefect_def]
  simp only [smul_eq_mul]
  refine mul_left_cancel₀ hd ?_
  rw [mul_postFilteredMultistepDefect_real_eq h hd, preFilter_eq_linear_comb, adaptiveAlpha_def,
    hd_val]
  simp only [smul_eq_mul]
  field_simp [hh_ne, h12, h23]; ring

/-- Asymptotic disproof of unrestricted third-order multistep consistency on the doubling step
family `(h, h, h, 2 * h)`: no constant `C : ℝ` bounds `|postFilteredMultistepDefect|` on
`y(t) = t ^ 2` by `C * (2 * h + h + h) ^ 4` for all `0 < h`. -/
theorem not_exists_multistep_order_three_bound_doubling_step :
    ¬ ∃ C : ℝ, ∀ h : ℝ, 0 < h →
      |postFilteredMultistepDefect (adaptiveBeta h h h (2 * h)) h h (2 * h)
          (h ^ 2) ((2 * h) ^ 2) ((3 * h) ^ 2) ((5 * h) ^ 2)
          (2 * h) (2 * (2 * h)) (2 * (3 * h)) (2 * (5 * h))| ≤
        C * (2 * h + h + h) ^ 4 := by
  refine not_exists_quartic_bound_of_quadratic (a := 7 / 2) (by norm_num) fun h hh ↦ ?_
  rw [postFilteredMultistepDefect_doubling_step_sq_eq hh, abs_of_pos (by positivity)]

end Counterexamples

end UnrestrictedStepDisproofs

/-! ### Repaired Third-Order Theory and Banach-Space `C⁴` Error Bounds (`k_{n-2} = k_n`) -/

section RepairedOrderThreeTheory

section ClosedFormCoefficients

/-- Closed-form simplification of `adaptiveBetaNum` when `k_nm2 = k_n`. -/
theorem adaptiveBetaNum_eq_of_eq (k_nm1 k_n : ℝ) :
    adaptiveBetaNum k_n k_nm1 k_n = -k_n ^ 2 * (k_nm1 + k_n) * (2 * k_nm1 + 3 * k_n) := by
  rw [adaptiveBetaNum_def]; ring

/-- Closed-form simplification of `adaptiveBetaDenom` when `k_nm2 = k_n`, eliminating `k_nm3`. -/
theorem adaptiveBetaDenom_eq_of_eq (k_nm3 k_nm1 k_n : ℝ) :
    adaptiveBetaDenom k_nm3 k_n k_nm1 k_n =
      -2 * k_nm1 * k_n * (k_nm1 ^ 2 + 5 * k_nm1 * k_n + 5 * k_n ^ 2) := by
  rw [adaptiveBetaDenom_def]; ring

/-- Strict negativity of `adaptiveBetaDenom k_nm3 k_n k_nm1 k_n` for `0 < k_nm1` and `0 < k_n`. -/
theorem adaptiveBetaDenom_neg_of_eq (k_nm3 : ℝ) {k_nm1 k_n : ℝ}
    (hk_nm1 : 0 < k_nm1) (hk_n : 0 < k_n) :
    adaptiveBetaDenom k_nm3 k_n k_nm1 k_n < 0 := by
  rw [adaptiveBetaDenom_eq_of_eq]
  have hpos : 0 < 2 * k_nm1 * k_n * (k_nm1 ^ 2 + 5 * k_nm1 * k_n + 5 * k_n ^ 2) := by positivity
  linarith

/-- Non-vanishing of `adaptiveBetaDenom k_nm3 k_n k_nm1 k_n` for `0 < k_nm1` and `0 < k_n`. -/
theorem adaptiveBetaDenom_ne_zero_of_eq (k_nm3 : ℝ) {k_nm1 k_n : ℝ}
    (hk_nm1 : 0 < k_nm1) (hk_n : 0 < k_n) :
    adaptiveBetaDenom k_nm3 k_n k_nm1 k_n ≠ 0 :=
  (adaptiveBetaDenom_neg_of_eq k_nm3 hk_nm1 hk_n).ne

/-- Positive-numerator closed-form expression for `adaptiveBeta k_nm3 k_n k_nm1 k_n` when
`0 < k_nm1` and `0 < k_n` (independent of `k_nm3`). -/
theorem adaptiveBeta_eq_of_eq (k_nm3 : ℝ) {k_nm1 k_n : ℝ}
    (hk_nm1 : 0 < k_nm1) (hk_n : 0 < k_n) :
    adaptiveBeta k_nm3 k_n k_nm1 k_n =
      (k_n * (k_nm1 + k_n) * (2 * k_nm1 + 3 * k_n)) /
        (2 * k_nm1 * (k_nm1 ^ 2 + 5 * k_nm1 * k_n + 5 * k_n ^ 2)) := by
  have hd_pos : 0 < k_nm1 ^ 2 + 5 * k_nm1 * k_n + 5 * k_n ^ 2 := by positivity
  rw [adaptiveBeta_def, adaptiveBetaNum_eq_of_eq, adaptiveBetaDenom_eq_of_eq]
  field_simp [hk_nm1.ne', hk_n.ne', hd_pos.ne']

/-- Strict positivity of `adaptiveBeta k_nm3 k_n k_nm1 k_n` when `0 < k_nm1` and `0 < k_n`. -/
theorem adaptiveBeta_pos_of_eq (k_nm3 : ℝ) {k_nm1 k_n : ℝ}
    (hk_nm1 : 0 < k_nm1) (hk_n : 0 < k_n) :
    0 < adaptiveBeta k_nm3 k_n k_nm1 k_n := by
  rw [adaptiveBeta_eq_of_eq k_nm3 hk_nm1 hk_n]; positivity

/-- Sharp strict upper bound `adaptiveBeta k_nm3 k_n k_nm1 k_n < adaptiveAlpha k_n k_nm1 k_n`
for `0 < k_nm1` and `0 < k_n`. -/
theorem adaptiveBeta_lt_adaptiveAlpha_of_eq (k_nm3 : ℝ) {k_nm1 k_n : ℝ}
    (hk_nm1 : 0 < k_nm1) (hk_n : 0 < k_n) :
    adaptiveBeta k_nm3 k_n k_nm1 k_n < adaptiveAlpha k_n k_nm1 k_n := by
  have hd_pos : 0 < k_nm1 ^ 2 + 5 * k_nm1 * k_n + 5 * k_n ^ 2 := by positivity
  have hα : adaptiveAlpha k_n k_nm1 k_n = k_n / k_nm1 := by
    rw [adaptiveAlpha_def]; field_simp [hk_nm1.ne', hk_n.ne']
  rw [adaptiveBeta_eq_of_eq k_nm3 hk_nm1 hk_n, hα, div_lt_div_iff₀ (by positivity) hk_nm1]
  have hdiff : k_n * (2 * k_nm1 * (k_nm1 ^ 2 + 5 * k_nm1 * k_n + 5 * k_n ^ 2)) -
      k_n * (k_nm1 + k_n) * (2 * k_nm1 + 3 * k_n) * k_nm1 =
      k_n ^ 2 * k_nm1 * (5 * k_nm1 + 7 * k_n) := by ring
  have hpos : 0 < k_n ^ 2 * k_nm1 * (5 * k_nm1 + 7 * k_n) := by positivity
  linarith

/-- Upper bound `adaptiveBeta k_nm3 k_n k_nm1 k_n ≤ adaptiveAlpha k_n k_nm1 k_n` for
`0 < k_nm1` and `0 < k_n`. -/
theorem adaptiveBeta_le_adaptiveAlpha_of_eq (k_nm3 : ℝ) {k_nm1 k_n : ℝ}
    (hk_nm1 : 0 < k_nm1) (hk_n : 0 < k_n) :
    adaptiveBeta k_nm3 k_n k_nm1 k_n ≤ adaptiveAlpha k_n k_nm1 k_n :=
  (adaptiveBeta_lt_adaptiveAlpha_of_eq k_nm3 hk_nm1 hk_n).le

/-- Closed-form damping factor `1 - (2 * adaptiveBeta k_nm3 k_n k_nm1 k_n * k_nm1) / (k_nm1 + k_n)`
when `0 < k_nm1` and `0 < k_n`. -/
theorem one_sub_two_mul_adaptiveBeta_div_eq (k_nm3 : ℝ) {k_nm1 k_n : ℝ}
    (hk_nm1 : 0 < k_nm1) (hk_n : 0 < k_n) :
    1 - (2 * adaptiveBeta k_nm3 k_n k_nm1 k_n * k_nm1) / (k_nm1 + k_n) =
      ((k_nm1 + k_n) * (k_nm1 + 2 * k_n)) /
        (k_nm1 ^ 2 + 5 * k_nm1 * k_n + 5 * k_n ^ 2) := by
  have hsum : 0 < k_nm1 + k_n := by positivity
  have hd_pos : 0 < k_nm1 ^ 2 + 5 * k_nm1 * k_n + 5 * k_n ^ 2 := by positivity
  rw [adaptiveBeta_eq_of_eq k_nm3 hk_nm1 hk_n]
  field_simp [hk_nm1.ne', hsum.ne', hd_pos.ne']; ring

/-- Strict positivity of `1 - (2 * adaptiveBeta k_nm3 k_n k_nm1 k_n * k_nm1) / (k_nm1 + k_n)`
when `0 < k_nm1` and `0 < k_n`. -/
theorem one_sub_two_mul_adaptiveBeta_div_pos_of_eq (k_nm3 : ℝ) {k_nm1 k_n : ℝ}
    (hk_nm1 : 0 < k_nm1) (hk_n : 0 < k_n) :
    0 < 1 - (2 * adaptiveBeta k_nm3 k_n k_nm1 k_n * k_nm1) / (k_nm1 + k_n) := by
  rw [one_sub_two_mul_adaptiveBeta_div_eq k_nm3 hk_nm1 hk_n]; positivity

/-- Strict contraction bound
`1 - (2 * adaptiveBeta k_nm3 k_n k_nm1 k_n * k_nm1) / (k_nm1 + k_n) < 1` when `0 < k_nm1` and
`0 < k_n`. -/
theorem one_sub_two_mul_adaptiveBeta_div_lt_one_of_eq (k_nm3 : ℝ) {k_nm1 k_n : ℝ}
    (hk_nm1 : 0 < k_nm1) (hk_n : 0 < k_n) :
    1 - (2 * adaptiveBeta k_nm3 k_n k_nm1 k_n * k_nm1) / (k_nm1 + k_n) < 1 := by
  rw [one_sub_two_mul_adaptiveBeta_div_eq k_nm3 hk_nm1 hk_n, div_lt_one (by positivity)]
  nlinarith

end ClosedFormCoefficients

section VectorPolynomialExactness

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Explicit variable-step BDF3 linear-combination representation of `filteredIE23IdealStep` at
`k_nm2 = k_n` and `adaptiveBeta k_nm3 k_n k_nm1 k_n` when `0 < k_nm1` and `0 < k_n`. -/
theorem filteredIE23IdealStep_eq_linear_comb_of_eq (k_nm3 : ℝ) {k_nm1 k_n : ℝ}
    (hk_nm1 : 0 < k_nm1) (hk_n : 0 < k_n) (y_nm2 y_nm1 y_n dy_np1 : E) :
    filteredIE23IdealStep (adaptiveBeta k_nm3 k_n k_nm1 k_n) k_n k_nm1 k_n
        y_nm2 y_nm1 y_n dy_np1 =
      ((k_n * (k_nm1 + k_n)) / (k_nm1 ^ 2 + 5 * k_nm1 * k_n + 5 * k_n ^ 2)) • y_nm2 -
        ((k_n * (k_nm1 + 2 * k_n) ^ 2) /
          (k_nm1 * (k_nm1 ^ 2 + 5 * k_nm1 * k_n + 5 * k_n ^ 2))) • y_nm1 +
        (((k_nm1 + k_n) * (k_nm1 + 2 * k_n) ^ 2) /
          (k_nm1 * (k_nm1 ^ 2 + 5 * k_nm1 * k_n + 5 * k_n ^ 2))) • y_n +
        ((k_n * (k_nm1 + k_n) * (k_nm1 + 2 * k_n)) /
          (k_nm1 ^ 2 + 5 * k_nm1 * k_n + 5 * k_n ^ 2)) • dy_np1 := by
  let D : ℝ := k_nm1 ^ 2 + 5 * k_nm1 * k_n + 5 * k_n ^ 2
  have hD : D ≠ 0 := (by dsimp [D]; positivity : 0 < D).ne'
  have hsum1 : k_n + k_nm1 ≠ 0 := (by positivity : 0 < k_n + k_nm1).ne'
  have hsum2 : k_nm1 + k_n ≠ 0 := (by positivity : 0 < k_nm1 + k_n).ne'
  let β : ℝ := adaptiveBeta k_nm3 k_n k_nm1 k_n
  let α : ℝ := adaptiveAlpha k_n k_nm1 k_n
  have hβ_eq : β = (k_n * (k_nm1 + k_n) * (2 * k_nm1 + 3 * k_n)) / (2 * k_nm1 * D) :=
    adaptiveBeta_eq_of_eq k_nm3 hk_nm1 hk_n
  have hα_eq : α = k_n ^ 2 / (k_nm1 * k_n) := adaptiveAlpha_def k_n k_nm1 k_n
  change filteredIE23IdealStep β k_n k_nm1 k_n y_nm2 y_nm1 y_n dy_np1 =
      ((k_n * (k_nm1 + k_n)) / D) • y_nm2 -
        ((k_n * (k_nm1 + 2 * k_n) ^ 2) / (k_nm1 * D)) • y_nm1 +
        (((k_nm1 + k_n) * (k_nm1 + 2 * k_n) ^ 2) / (k_nm1 * D)) • y_n +
        ((k_n * (k_nm1 + k_n) * (k_nm1 + 2 * k_n)) / D) • dy_np1
  rw [filteredIE23IdealStep_def, postFilter_eq_linear_comb, preFilter_eq_linear_comb]
  change ((2 * β * k_nm1) / (k_n + k_nm1)) • y_nm2 -
        (β * ((2 * k_n) / (k_nm1 + k_n) + 2)) • y_nm1 -
        (β * (-(2 * k_n) / (k_n + k_nm1) - 2)) • y_n +
        (1 - (2 * β * k_nm1) / (k_nm1 + k_n)) •
          (((1 - α * k_n / (k_nm1 + k_n)) • y_n + α • y_nm1 -
              (α * k_nm1 / (k_nm1 + k_n)) • y_nm2) + k_n • dy_np1) = _
  have hgroup :
      ((2 * β * k_nm1) / (k_n + k_nm1)) • y_nm2 -
          (β * ((2 * k_n) / (k_nm1 + k_n) + 2)) • y_nm1 -
          (β * (-(2 * k_n) / (k_n + k_nm1) - 2)) • y_n +
          (1 - (2 * β * k_nm1) / (k_nm1 + k_n)) •
            (((1 - α * k_n / (k_nm1 + k_n)) • y_n + α • y_nm1 -
                (α * k_nm1 / (k_nm1 + k_n)) • y_nm2) + k_n • dy_np1) =
        ((2 * β * k_nm1) / (k_n + k_nm1) -
            (1 - (2 * β * k_nm1) / (k_nm1 + k_n)) * (α * k_nm1 / (k_nm1 + k_n))) • y_nm2 -
          (β * ((2 * k_n) / (k_nm1 + k_n) + 2) -
            (1 - (2 * β * k_nm1) / (k_nm1 + k_n)) * α) • y_nm1 +
          (-(β * (-(2 * k_n) / (k_n + k_nm1) - 2)) +
            (1 - (2 * β * k_nm1) / (k_nm1 + k_n)) * (1 - α * k_n / (k_nm1 + k_n))) • y_n +
          ((1 - (2 * β * k_nm1) / (k_nm1 + k_n)) * k_n) • dy_np1 := by
    simp only [smul_add, smul_sub, smul_smul]; module
  rw [hgroup,
    show (2 * β * k_nm1) / (k_n + k_nm1) -
        (1 - (2 * β * k_nm1) / (k_nm1 + k_n)) * (α * k_nm1 / (k_nm1 + k_n)) =
      (k_n * (k_nm1 + k_n)) / D by
      rw [hβ_eq, hα_eq]; field_simp [hk_nm1.ne', hk_n.ne', hsum1, hsum2, hD]; ring,
    show β * ((2 * k_n) / (k_nm1 + k_n) + 2) -
        (1 - (2 * β * k_nm1) / (k_nm1 + k_n)) * α =
      (k_n * (k_nm1 + 2 * k_n) ^ 2) / (k_nm1 * D) by
      rw [hβ_eq, hα_eq]; field_simp [hk_nm1.ne', hk_n.ne', hsum1, hsum2, hD]; ring,
    show -(β * (-(2 * k_n) / (k_n + k_nm1) - 2)) +
        (1 - (2 * β * k_nm1) / (k_nm1 + k_n)) * (1 - α * k_n / (k_nm1 + k_n)) =
      ((k_nm1 + k_n) * (k_nm1 + 2 * k_n) ^ 2) / (k_nm1 * D) by
      rw [hβ_eq, hα_eq]; field_simp [hk_nm1.ne', hk_n.ne', hsum1, hsum2, hD]; ring,
    show (1 - (2 * β * k_nm1) / (k_nm1 + k_n)) * k_n =
      (k_n * (k_nm1 + k_n) * (k_nm1 + 2 * k_n)) / D by
      rw [hβ_eq]; field_simp [hk_nm1.ne', hsum2, hD]; ring]

/-- Exact evaluation of `filteredIE23IdealStep` on centered cubic monomials
`fun t ↦ ((t - t_np1) ^ 3) • c₃` when `k_nm2 = k_n`, `0 < k_nm1`, and `0 < k_n` for arbitrary
`β_n : ℝ`. -/
theorem filteredIE23IdealStep_centered_cube_smul_of_eq
    {t_nm2 t_nm1 t_n t_np1 k_nm1 k_n : ℝ} (k_nm3 β_n : ℝ)
    (hn1 : t_nm1 = t_nm2 + k_n) (hn : t_n = t_nm1 + k_nm1) (hnp1 : t_np1 = t_n + k_n)
    (hk_nm1 : 0 < k_nm1) (hk_n : 0 < k_n) (c₃ : E) :
    filteredIE23IdealStep β_n k_n k_nm1 k_n
        (((t_nm2 - t_np1) ^ 3) • c₃) (((t_nm1 - t_np1) ^ 3) • c₃)
        (((t_n - t_np1) ^ 3) • c₃) 0 =
      ((adaptiveBetaDenom k_nm3 k_n k_nm1 k_n * β_n - adaptiveBetaNum k_n k_nm1 k_n) /
        (k_nm1 + k_n)) • c₃ := by
  have hsum1 : k_n + k_nm1 ≠ 0 := (by positivity : 0 < k_n + k_nm1).ne'
  have hsum2 : k_nm1 + k_n ≠ 0 := (by positivity : 0 < k_nm1 + k_n).ne'
  rw [filteredIE23IdealStep_def, postFilter_eq_linear_comb, preFilter_eq_linear_comb,
    adaptiveAlpha_def, smul_zero, add_zero,
    show (t_n - t_np1) ^ 3 = -k_n ^ 3 by rw [show t_n - t_np1 = -k_n by linarith]; ring,
    show (t_nm1 - t_np1) ^ 3 = -(k_n + k_nm1) ^ 3 by
      rw [show t_nm1 - t_np1 = -(k_n + k_nm1) by linarith]; ring,
    show (t_nm2 - t_np1) ^ 3 = -(2 * k_n + k_nm1) ^ 3 by
      rw [show t_nm2 - t_np1 = -(2 * k_n + k_nm1) by linarith]; ring]
  simp only [smul_smul, ← sub_smul, ← add_smul]
  congr 1
  rw [adaptiveBetaDenom_eq_of_eq, adaptiveBetaNum_eq_of_eq]
  field_simp [hk_nm1.ne', hk_n.ne', hsum1, hsum2]; ring

/-- Vector-valued degree-`≤ 3` polynomial exactness of `filteredIE23IdealStep` at `k_nm2 = k_n`
and `adaptiveBeta k_nm3 k_n k_nm1 k_n` on centered cubic polynomials
`fun t ↦ c₀ + (t - t_np1) • c₁ + ((t - t_np1) ^ 2) • c₂ + ((t - t_np1) ^ 3) • c₃`. -/
theorem filteredIE23IdealStep_adaptiveBeta_centered_cubic_of_eq
    {t_nm2 t_nm1 t_n t_np1 k_nm1 k_n : ℝ} (k_nm3 : ℝ)
    (hn1 : t_nm1 = t_nm2 + k_n) (hn : t_n = t_nm1 + k_nm1) (hnp1 : t_np1 = t_n + k_n)
    (hk_nm1 : 0 < k_nm1) (hk_n : 0 < k_n) (c₀ c₁ c₂ c₃ : E) :
    filteredIE23IdealStep (adaptiveBeta k_nm3 k_n k_nm1 k_n) k_n k_nm1 k_n
        (c₀ + (t_nm2 - t_np1) • c₁ + ((t_nm2 - t_np1) ^ 2) • c₂ + ((t_nm2 - t_np1) ^ 3) • c₃)
        (c₀ + (t_nm1 - t_np1) • c₁ + ((t_nm1 - t_np1) ^ 2) • c₂ + ((t_nm1 - t_np1) ^ 3) • c₃)
        (c₀ + (t_n - t_np1) • c₁ + ((t_n - t_np1) ^ 2) • c₂ + ((t_n - t_np1) ^ 3) • c₃)
        c₁ = c₀ := by
  let β : ℝ := adaptiveBeta k_nm3 k_n k_nm1 k_n
  have h12 : k_nm1 + k_n ≠ 0 := (by positivity : 0 < k_nm1 + k_n).ne'
  have h23 : k_n + k_nm1 ≠ 0 := (by positivity : 0 < k_n + k_nm1).ne'
  have h1 := filteredIE23IdealStep_add β k_n k_nm1 k_n
    (c₀ + (t_nm2 - t_np1) • c₁) (c₀ + (t_nm1 - t_np1) • c₁) (c₀ + (t_n - t_np1) • c₁) c₁
    (((t_nm2 - t_np1) ^ 2) • c₂) (((t_nm1 - t_np1) ^ 2) • c₂) (((t_n - t_np1) ^ 2) • c₂) 0
  rw [add_zero,
    filteredIE23IdealStep_centered_affine hn1 hn hnp1 h12 h23 β c₀ c₁,
    filteredIE23IdealStep_centered_sq_smul hn1 hn hnp1 hk_n.ne' hk_nm1.ne' h12 h23 β c₂,
    sub_self, mul_zero, zero_smul, add_zero] at h1
  have h2 := filteredIE23IdealStep_add β k_n k_nm1 k_n
    (c₀ + (t_nm2 - t_np1) • c₁ + ((t_nm2 - t_np1) ^ 2) • c₂)
    (c₀ + (t_nm1 - t_np1) • c₁ + ((t_nm1 - t_np1) ^ 2) • c₂)
    (c₀ + (t_n - t_np1) • c₁ + ((t_n - t_np1) ^ 2) • c₂) c₁
    (((t_nm2 - t_np1) ^ 3) • c₃) (((t_nm1 - t_np1) ^ 3) • c₃) (((t_n - t_np1) ^ 3) • c₃) 0
  have hnum : adaptiveBetaDenom k_nm3 k_n k_nm1 k_n * β - adaptiveBetaNum k_n k_nm1 k_n = 0 := by
    dsimp [β]
    rw [adaptiveBeta_def,
      mul_div_cancel₀ _ (adaptiveBetaDenom_ne_zero_of_eq k_nm3 hk_nm1 hk_n), sub_self]
  rw [add_zero, h1,
    filteredIE23IdealStep_centered_cube_smul_of_eq k_nm3 β hn1 hn hnp1 hk_nm1 hk_n c₃,
    hnum, zero_div, zero_smul, add_zero] at h2
  exact h2

/-- Vector-valued degree-`≤ 3` polynomial exactness of `filteredIE23IdealStep` at `k_nm2 = k_n`
and `adaptiveBeta k_nm3 k_n k_nm1 k_n` on unshifted cubic polynomials
`fun t ↦ d₀ + t • d₁ + (t ^ 2) • d₂ + (t ^ 3) • d₃`. -/
theorem filteredIE23IdealStep_adaptiveBeta_cubic_of_eq
    {t_nm2 t_nm1 t_n t_np1 k_nm1 k_n : ℝ} (k_nm3 : ℝ)
    (hn1 : t_nm1 = t_nm2 + k_n) (hn : t_n = t_nm1 + k_nm1) (hnp1 : t_np1 = t_n + k_n)
    (hk_nm1 : 0 < k_nm1) (hk_n : 0 < k_n) (d₀ d₁ d₂ d₃ : E) :
    filteredIE23IdealStep (adaptiveBeta k_nm3 k_n k_nm1 k_n) k_n k_nm1 k_n
        (d₀ + t_nm2 • d₁ + (t_nm2 ^ 2) • d₂ + (t_nm2 ^ 3) • d₃)
        (d₀ + t_nm1 • d₁ + (t_nm1 ^ 2) • d₂ + (t_nm1 ^ 3) • d₃)
        (d₀ + t_n • d₁ + (t_n ^ 2) • d₂ + (t_n ^ 3) • d₃)
        (d₁ + (2 * t_np1) • d₂ + (3 * t_np1 ^ 2) • d₃) =
      d₀ + t_np1 • d₁ + (t_np1 ^ 2) • d₂ + (t_np1 ^ 3) • d₃ := by
  let c₀ : E := d₀ + t_np1 • d₁ + (t_np1 ^ 2) • d₂ + (t_np1 ^ 3) • d₃
  let c₁ : E := d₁ + (2 * t_np1) • d₂ + (3 * t_np1 ^ 2) • d₃
  let c₂ : E := d₂ + (3 * t_np1) • d₃
  have hshift (t : ℝ) :
      c₀ + (t - t_np1) • c₁ + ((t - t_np1) ^ 2) • c₂ + ((t - t_np1) ^ 3) • d₃ =
        d₀ + t • d₁ + (t ^ 2) • d₂ + (t ^ 3) • d₃ := by
    dsimp [c₀, c₁, c₂]; simp only [smul_add, smul_smul]; module
  have h := filteredIE23IdealStep_adaptiveBeta_centered_cubic_of_eq k_nm3 hn1 hn hnp1 hk_nm1 hk_n
    c₀ c₁ c₂ d₃
  rwa [hshift t_nm2, hshift t_nm1, hshift t_n] at h

/-- Vector-valued degree-`≤ 3` exactness of the step-eliminated multistep residual
`postFilteredMultistepDefect` at `k_nm2 = k_n` and `adaptiveBeta k_nm3 k_n k_nm1 k_n` for every
origin `t_nm2 : ℝ`. -/
theorem postFilteredMultistepDefect_adaptiveBeta_cubic_of_eq
    {t_nm2 t_nm1 t_n t_np1 k_nm1 k_n : ℝ} (k_nm3 : ℝ)
    (hn1 : t_nm1 = t_nm2 + k_n) (hn : t_n = t_nm1 + k_nm1) (hnp1 : t_np1 = t_n + k_n)
    (hk_nm1 : 0 < k_nm1) (hk_n : 0 < k_n) (d₀ d₁ d₂ d₃ : E) :
    postFilteredMultistepDefect (adaptiveBeta k_nm3 k_n k_nm1 k_n) k_n k_nm1 k_n
        (d₀ + t_nm2 • d₁ + (t_nm2 ^ 2) • d₂ + (t_nm2 ^ 3) • d₃)
        (d₀ + t_nm1 • d₁ + (t_nm1 ^ 2) • d₂ + (t_nm1 ^ 3) • d₃)
        (d₀ + t_n • d₁ + (t_n ^ 2) • d₂ + (t_n ^ 3) • d₃)
        (d₀ + t_np1 • d₁ + (t_np1 ^ 2) • d₂ + (t_np1 ^ 3) • d₃)
        (d₁ + (2 * t_nm2) • d₂ + (3 * t_nm2 ^ 2) • d₃)
        (d₁ + (2 * t_nm1) • d₂ + (3 * t_nm1 ^ 2) • d₃)
        (d₁ + (2 * t_n) • d₂ + (3 * t_n ^ 2) • d₃)
        (d₁ + (2 * t_np1) • d₂ + (3 * t_np1 ^ 2) • d₃) = 0 := by
  let β : ℝ := adaptiveBeta k_nm3 k_n k_nm1 k_n
  have h12 : k_nm1 + k_n ≠ 0 := (by positivity : 0 < k_nm1 + k_n).ne'
  have h23 : k_n + k_nm1 ≠ 0 := (by positivity : 0 < k_n + k_nm1).ne'
  have hd : (2 * β * k_nm1) / (k_nm1 + k_n) - 1 ≠ 0 := by
    have hpos := one_sub_two_mul_adaptiveBeta_div_pos_of_eq k_nm3 hk_nm1 hk_n
    dsimp [β]; linarith
  let P : ℝ → E := fun t ↦ d₀ + t • d₁ + (t ^ 2) • d₂ + (t ^ 3) • d₃
  let dP : ℝ → E := fun t ↦ d₁ + (2 * t) • d₂ + (3 * t ^ 2) • d₃
  have hpost_aff :
      postFilter β k_n k_nm1 k_n (d₁ + t_nm2 • ((2 : ℝ) • d₂)) (d₁ + t_nm1 • ((2 : ℝ) • d₂))
        (d₁ + t_n • ((2 : ℝ) • d₂)) (d₁ + t_np1 • ((2 : ℝ) • d₂)) =
      d₁ + t_np1 • ((2 : ℝ) • d₂) := by
    rw [postFilter_def]
    have hc1 : discreteCurvature k_nm1 k_n (d₁ + t_nm1 • ((2 : ℝ) • d₂))
        (d₁ + t_n • ((2 : ℝ) • d₂)) (d₁ + t_np1 • ((2 : ℝ) • d₂)) = 0 := by
      rw [hnp1, hn]; exact discreteCurvature_affine h23 t_nm1 d₁ ((2 : ℝ) • d₂)
    have hc2 : discreteCurvature k_n k_nm1 (d₁ + t_nm2 • ((2 : ℝ) • d₂))
        (d₁ + t_nm1 • ((2 : ℝ) • d₂)) (d₁ + t_n • ((2 : ℝ) • d₂)) = 0 := by
      rw [hn, hn1]; exact discreteCurvature_affine h12 t_nm2 d₁ ((2 : ℝ) • d₂)
    rw [hc1, hc2, sub_self, smul_zero, sub_zero]
  have hpost_sq :
      postFilter β k_n k_nm1 k_n ((t_nm2 ^ 2) • ((3 : ℝ) • d₃)) ((t_nm1 ^ 2) • ((3 : ℝ) • d₃))
        ((t_n ^ 2) • ((3 : ℝ) • d₃)) ((t_np1 ^ 2) • ((3 : ℝ) • d₃)) =
      (t_np1 ^ 2) • ((3 : ℝ) • d₃) := by
    rw [postFilter_def]
    have hcsq : discreteCurvature k_nm1 k_n ((t_nm1 ^ 2) • ((3 : ℝ) • d₃))
        ((t_n ^ 2) • ((3 : ℝ) • d₃)) ((t_np1 ^ 2) • ((3 : ℝ) • d₃)) -
      discreteCurvature k_n k_nm1 ((t_nm2 ^ 2) • ((3 : ℝ) • d₃))
        ((t_nm1 ^ 2) • ((3 : ℝ) • d₃)) ((t_n ^ 2) • ((3 : ℝ) • d₃)) = 0 := by
      rw [hnp1, hn, hn1, discreteCurvature_sub_sq h12 h23 t_nm2 ((3 : ℝ) • d₃),
        sub_self, mul_zero, zero_smul]
    rw [hcsq, smul_zero, sub_zero]
  have hdP_post : postFilter β k_n k_nm1 k_n (dP t_nm2) (dP t_nm1) (dP t_n) (dP t_np1) =
      dP t_np1 := by
    have hdP_eq (t : ℝ) :
        dP t = (d₁ + t • ((2 : ℝ) • d₂)) + (t ^ 2) • ((3 : ℝ) • d₃) := by
      dsimp [dP]; simp only [smul_smul]; rw [mul_comm t 2, mul_comm (t ^ 2) 3]
    rw [hdP_eq t_nm2, hdP_eq t_nm1, hdP_eq t_n, hdP_eq t_np1,
      postFilter_add, hpost_aff, hpost_sq]
  have hdP_inv : postFilterInv β k_n k_nm1 k_n (dP t_nm2) (dP t_nm1) (dP t_n) (dP t_np1) =
      dP t_np1 :=
    ((postFilter_eq_iff_postFilterInv hd (dP t_nm2) (dP t_nm1) (dP t_n) (dP t_np1)
      (dP t_np1)).mp hdP_post).symm
  have hP_ideal := filteredIE23IdealStep_adaptiveBeta_cubic_of_eq k_nm3 hn1 hn hnp1 hk_nm1 hk_n
    d₀ d₁ d₂ d₃
  rw [filteredIE23IdealStep_def] at hP_ideal
  have hP_inv : postFilterInv β k_n k_nm1 k_n (P t_nm2) (P t_nm1) (P t_n) (P t_np1) =
      preFilter (adaptiveAlpha k_n k_nm1 k_n) k_n k_nm1 (P t_nm2) (P t_nm1) (P t_n) +
        k_n • dP t_np1 :=
    ((postFilter_eq_iff_postFilterInv hd (P t_nm2) (P t_nm1) (P t_n)
      (preFilter (adaptiveAlpha k_n k_nm1 k_n) k_n k_nm1 (P t_nm2) (P t_nm1) (P t_n) +
        k_n • dP t_np1)
      (P t_np1)).mp hP_ideal).symm
  change postFilteredMultistepDefect β k_n k_nm1 k_n (P t_nm2) (P t_nm1) (P t_n) (P t_np1)
      (dP t_nm2) (dP t_nm1) (dP t_n) (dP t_np1) = 0
  rw [postFilteredMultistepDefect_def, hP_inv, hdP_inv]; abel

end VectorPolynomialExactness

section RealPolynomialCharacterization

private lemma eval_and_deriv_degree_le_three {P : ℝ[X]} (hPdeg : P.degree ≤ 3) :
    (∀ t : ℝ, P.eval t =
      P.coeff 0 + t • P.coeff 1 + (t ^ 2) • P.coeff 2 + (t ^ 3) • P.coeff 3) ∧
    (∀ t : ℝ, P.derivative.eval t =
      P.coeff 1 + (2 * t) • P.coeff 2 + (3 * t ^ 2) • P.coeff 3) := by
  have hnat : P.natDegree < 4 := Nat.lt_succ_of_le (natDegree_le_of_degree_le hPdeg)
  have hexp : P =
      C (P.coeff 0) + C (P.coeff 1) * X + C (P.coeff 2) * X ^ 2 + C (P.coeff 3) * X ^ 3 := by
    simpa [Finset.sum_range_succ, ← C_mul_X_pow_eq_monomial, pow_one, add_assoc] using
      as_sum_range' P 4 hnat
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · conv_lhs => rw [hexp]
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, smul_eq_mul]; ring
  · conv_lhs => rw [hexp]
    simp only [derivative_add, derivative_C, derivative_C_mul_X, derivative_C_mul_X_pow,
      Nat.cast_ofNat, Nat.reduceSub, pow_one, zero_add, eval_add, eval_mul, eval_pow, eval_C,
      eval_X, smul_eq_mul]; ring

/-- Sharp joint characterization of third-order polynomial exactness: for positive step sizes
`0 < k_nm2`, `0 < k_nm1`, `0 < k_n` and any `k_nm3 β_n : ℝ`, `filteredIE23IdealStep` is exact on
all real polynomials `P : ℝ[X]` of degree at most `3` if and only if `k_nm2 = k_n` and
`β_n = adaptiveBeta k_nm3 k_nm2 k_nm1 k_n`. -/
theorem filteredIE23IdealStep_poly_degree_le_three_iff
    {t_nm2 t_nm1 t_n t_np1 k_nm2 k_nm1 k_n : ℝ} (k_nm3 β_n : ℝ)
    (hn1 : t_nm1 = t_nm2 + k_nm2) (hn : t_n = t_nm1 + k_nm1) (hnp1 : t_np1 = t_n + k_n)
    (hk_nm2 : 0 < k_nm2) (hk_nm1 : 0 < k_nm1) (hk_n : 0 < k_n) :
    (∀ P : ℝ[X], P.degree ≤ 3 →
      filteredIE23IdealStep β_n k_nm2 k_nm1 k_n
        (P.eval t_nm2) (P.eval t_nm1) (P.eval t_n) (P.derivative.eval t_np1) =
        P.eval t_np1) ↔
      (k_nm2 = k_n ∧ β_n = adaptiveBeta k_nm3 k_nm2 k_nm1 k_n) := by
  refine ⟨fun hpoly ↦ ?_, fun ⟨heq, hβ⟩ P hPdeg ↦ ?_⟩
  · have hkeq : k_nm2 = k_n := by
      by_contra hne
      exact not_exists_beta_poly_degree_le_three_of_ne hn1 hn hnp1 hk_nm2 hk_nm1 hk_n hne
        ⟨β_n, hpoly⟩
    subst hkeq
    refine ⟨rfl, ?_⟩
    let Q : ℝ[X] := (X - C t_np1) ^ 3
    have hQdeg : Q.degree ≤ 3 := by
      calc Q.degree ≤ 3 • (X - C t_np1).degree := degree_pow_le _ 3
        _ = 3 := by rw [degree_X_sub_C]; rfl
    have hQ := hpoly Q hQdeg
    have hQeval (t : ℝ) : Q.eval t = ((t - t_np1) ^ 3) • (1 : ℝ) := by simp [Q]
    have hQderiv : Q.derivative.eval t_np1 = 0 := by simp [Q, pow_succ, derivative_mul, sub_self]
    rw [hQeval t_nm2, hQeval t_nm1, hQeval t_n, hQeval t_np1, hQderiv,
      filteredIE23IdealStep_centered_cube_smul_of_eq k_nm3 β_n hn1 hn hnp1 hk_nm1 hk_nm2 (1 : ℝ),
      sub_self, zero_pow (by decide), zero_smul, smul_eq_mul, mul_one,
      div_eq_zero_iff, or_iff_left (by positivity : k_nm1 + k_nm2 ≠ 0), sub_eq_zero,
      mul_comm, ← eq_div_iff (adaptiveBetaDenom_ne_zero_of_eq k_nm3 hk_nm1 hk_nm2),
      ← adaptiveBeta_def] at hQ
    exact hQ
  · subst heq; subst hβ
    obtain ⟨heval, hderiv⟩ := eval_and_deriv_degree_le_three hPdeg
    rw [heval t_nm2, heval t_nm1, heval t_n, heval t_np1, hderiv t_np1]
    exact filteredIE23IdealStep_adaptiveBeta_cubic_of_eq k_nm3 hn1 hn hnp1 hk_nm1 hk_n
      (P.coeff 0) (P.coeff 1) (P.coeff 2) (P.coeff 3)

/-- When `k_nm2 = k_n` (`0 < k_nm1`, `0 < k_n`), the step-eliminated multistep residual
`postFilteredMultistepDefect` at `adaptiveBeta k_nm3 k_n k_nm1 k_n` vanishes identically on every
real polynomial `P : ℝ[X]` of degree at most `3` and every grid origin `t_nm2 : ℝ`. -/
theorem postFilteredMultistepDefect_poly_degree_le_three_of_eq
    {t_nm2 t_nm1 t_n t_np1 k_nm1 k_n : ℝ} (k_nm3 : ℝ)
    (hn1 : t_nm1 = t_nm2 + k_n) (hn : t_n = t_nm1 + k_nm1) (hnp1 : t_np1 = t_n + k_n)
    (hk_nm1 : 0 < k_nm1) (hk_n : 0 < k_n) {P : ℝ[X]} (hPdeg : P.degree ≤ 3) :
    postFilteredMultistepDefect (adaptiveBeta k_nm3 k_n k_nm1 k_n) k_n k_nm1 k_n
        (P.eval t_nm2) (P.eval t_nm1) (P.eval t_n) (P.eval t_np1)
        (P.derivative.eval t_nm2) (P.derivative.eval t_nm1)
        (P.derivative.eval t_n) (P.derivative.eval t_np1) = 0 := by
  obtain ⟨heval, hderiv⟩ := eval_and_deriv_degree_le_three hPdeg
  rw [heval t_nm2, heval t_nm1, heval t_n, heval t_np1,
    hderiv t_nm2, hderiv t_nm1, hderiv t_n, hderiv t_np1]
  exact postFilteredMultistepDefect_adaptiveBeta_cubic_of_eq k_nm3 hn1 hn hnp1 hk_nm1 hk_n
    (P.coeff 0) (P.coeff 1) (P.coeff 2) (P.coeff 3)

end RealPolynomialCharacterization

/-! ### Banach-Space `C⁴` Local Truncation and Nonlinear One-Step Error Bounds -/

section BanachErrorBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def backwardTaylorRemainderFour (y : ℝ → E) (t_np1 u : ℝ) : E :=
  ∫ s in (0 : ℝ)..u, ((u - s) ^ 3 / 6) • iteratedDeriv 4 y (t_np1 - s)

private lemma norm_backwardTaylorRemainderFour_le {y : ℝ → E} {t_np1 u M₄ : ℝ} (hu : 0 ≤ u)
    (hy_bound : ∀ s ∈ Set.Icc (t_np1 - u) t_np1, ‖iteratedDeriv 4 y s‖ ≤ M₄) :
    ‖backwardTaylorRemainderFour y t_np1 u‖ ≤ (M₄ / 24) * u ^ 4 := by
  have hint : IntervalIntegrable (fun s ↦ ((u - s) ^ 3 / 6) * M₄)
      MeasureTheory.volume (0 : ℝ) u :=
    Continuous.intervalIntegrable (by fun_prop) 0 u
  have hdom : ∀ s ∈ Set.Ioc (0 : ℝ) u,
      ‖((u - s) ^ 3 / 6) • iteratedDeriv 4 y (t_np1 - s)‖ ≤ ((u - s) ^ 3 / 6) * M₄ := by
    intro s hs
    have hs_mem : t_np1 - s ∈ Set.Icc (t_np1 - u) t_np1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hnonneg : 0 ≤ (u - s) ^ 3 / 6 := by
      have hus : 0 ≤ u - s := by linarith [hs.2]
      positivity
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact mul_le_mul_of_nonneg_left (hy_bound (t_np1 - s) hs_mem) hnonneg
  have h1 := intervalIntegral.norm_integral_le_of_norm_le hu
    (Filter.Eventually.of_forall hdom) hint
  have hint_pow : ∫ s in (0 : ℝ)..u, (u - s) ^ 3 / 6 = u ^ 4 / 24 := by
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_comp_sub_left (fun r ↦ r ^ 3) u, sub_self, sub_zero, integral_pow]
    norm_num; ring
  rw [intervalIntegral.integral_mul_const, hint_pow] at h1
  exact h1.trans_eq (by ring)

variable [CompleteSpace E]

private lemma eq_centered_cubic_add_backwardTaylorRemainderFour {y : ℝ → E}
    (hy : ContDiff ℝ (4 : ℕ) y) (t_np1 t : ℝ) :
    y t =
      (y t_np1 + (t - t_np1) • deriv y t_np1 +
          ((t - t_np1) ^ 2) • ((1 / 2 : ℝ) • iteratedDeriv 2 y t_np1) +
          ((t - t_np1) ^ 3) • ((1 / 6 : ℝ) • iteratedDeriv 3 y t_np1)) +
        backwardTaylorRemainderFour y t_np1 (t_np1 - t) := by
  rcases eq_or_ne t t_np1 with rfl | hne
  · simp [backwardTaylorRemainderFour]
  · let u : ℝ := t_np1 - t
    have hu_ne : (0 : ℝ) ≠ u := by dsimp [u]; intro h; apply hne; linarith
    let g : ℝ → E := fun τ ↦ y (t_np1 - τ)
    have hg : ContDiff ℝ (4 : ℕ) g := hy.comp (contDiff_const.sub contDiff_id)
    have huniq : UniqueDiffOn ℝ (Set.uIcc 0 u) := uniqueDiffOn_uIcc hu_ne
    have hrem := taylor_integral_remainder (x₀ := (0 : ℝ)) (x := u) (n := 3) hg.contDiffOn
    have hpoly : taylorWithinEval g 3 (Set.uIcc 0 u) 0 u =
        ∑ q ∈ Finset.range 4, ((u ^ q / (q.factorial : ℝ)) • iteratedDeriv q g 0) := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hq_le : (q : WithTop ℕ∞) ≤ (4 : ℕ) := by
        exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)).trans (Nat.le_succ 3)
      rw [iteratedDerivWithin_eq_iteratedDeriv huniq (hg.contDiffAt.of_le hq_le)
        Set.left_mem_uIcc, sub_zero, div_eq_inv_mul]
    rw [hpoly, intervalIntegral.integral_congr fun s hs ↦ by
      rw [iteratedDerivWithin_eq_iteratedDeriv huniq hg.contDiffAt hs]] at hrem
    have hgu := eq_add_of_sub_eq' hrem
    have hg_val : g u = y t := by dsimp [g, u]; rw [sub_sub_cancel]
    have hfac3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
    have hsum_eq : ∑ q ∈ Finset.range 4, ((u ^ q / (q.factorial : ℝ)) • iteratedDeriv q g 0) =
        y t_np1 + (t - t_np1) • deriv y t_np1 +
          ((t - t_np1) ^ 2) • ((1 / 2 : ℝ) • iteratedDeriv 2 y t_np1) +
          ((t - t_np1) ^ 3) • ((1 / 6 : ℝ) • iteratedDeriv 3 y t_np1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have hd1 : iteratedDeriv 1 g 0 = -deriv y t_np1 := by
        simpa [g, iteratedDeriv_one] using congr_fun (iteratedDeriv_comp_const_sub 1 y t_np1) 0
      have hd2 : iteratedDeriv 2 g 0 = iteratedDeriv 2 y t_np1 := by
        simpa [g] using congr_fun (iteratedDeriv_comp_const_sub 2 y t_np1) 0
      have hd3 : iteratedDeriv 3 g 0 = -iteratedDeriv 3 y t_np1 := by
        simpa [g, show (-1 : ℝ) ^ 3 = -1 by norm_num] using
          congr_fun (iteratedDeriv_comp_const_sub 3 y t_np1) 0
      rw [iteratedDeriv_zero, hd1, hd2, hd3, Nat.factorial_two, hfac3]
      dsimp [g, u]
      simp only [sub_zero, pow_zero, pow_one, Nat.cast_one, div_one, one_smul, smul_neg, smul_smul]
      rw [show (t_np1 - t) ^ 2 = (t - t_np1) ^ 2 by ring,
        show (t_np1 - t) ^ 3 = -(t - t_np1) ^ 3 by ring]
      module
    have hint_eq :
        (∫ s in (0 : ℝ)..u, ((u - s) ^ 3 / (Nat.factorial 3 : ℝ)) • iteratedDeriv 4 g s) =
          backwardTaylorRemainderFour y t_np1 u := by
      have hd4 (s : ℝ) : iteratedDeriv 4 g s = iteratedDeriv 4 y (t_np1 - s) := by
        simpa [g, show (-1 : ℝ) ^ 4 = 1 by norm_num] using
          congr_fun (iteratedDeriv_comp_const_sub 4 y t_np1) s
      simp only [backwardTaylorRemainderFour, hd4, hfac3]
    rw [← hg_val, hgu, hsum_eq, hint_eq]

/-- Exact step-ratio-free Banach-space `C⁴` local truncation bound for `filteredIE23IdealStep`
when `k_nm2 = k_n`, `0 < k_nm1`, `0 < k_n`, and `‖y⁽⁴⁾(s)‖ ≤ M₄` on `[t_nm2, t_np1]`. -/
theorem norm_filteredIE23IdealStep_sub_le_exact {y : ℝ → E} (hy : ContDiff ℝ (4 : ℕ) y)
    {t_nm2 t_nm1 t_n t_np1 k_nm1 k_n M₄ : ℝ} (k_nm3 : ℝ)
    (hn1 : t_nm1 = t_nm2 + k_n) (hn : t_n = t_nm1 + k_nm1) (hnp1 : t_np1 = t_n + k_n)
    (hk_nm1 : 0 < k_nm1) (hk_n : 0 < k_n)
    (hy_bound : ∀ s ∈ Set.Icc t_nm2 t_np1, ‖iteratedDeriv 4 y s‖ ≤ M₄) :
    ‖filteredIE23IdealStep (adaptiveBeta k_nm3 k_n k_nm1 k_n) k_n k_nm1 k_n
        (y t_nm2) (y t_nm1) (y t_n) (deriv y t_np1) - y t_np1‖ ≤
      (M₄ / 24) *
        (((k_n * (k_nm1 + k_n)) / (k_nm1 ^ 2 + 5 * k_nm1 * k_n + 5 * k_n ^ 2)) *
            (2 * k_n + k_nm1) ^ 4 +
          ((k_n * (k_nm1 + 2 * k_n) ^ 2) /
            (k_nm1 * (k_nm1 ^ 2 + 5 * k_nm1 * k_n + 5 * k_n ^ 2))) * (k_n + k_nm1) ^ 4 +
          (((k_nm1 + k_n) * (k_nm1 + 2 * k_n) ^ 2) /
            (k_nm1 * (k_nm1 ^ 2 + 5 * k_nm1 * k_n + 5 * k_n ^ 2))) * k_n ^ 4) := by
  let c₀ : E := y t_np1
  let c₁ : E := deriv y t_np1
  let c₂ : E := (1 / 2 : ℝ) • iteratedDeriv 2 y t_np1
  let c₃ : E := (1 / 6 : ℝ) • iteratedDeriv 3 y t_np1
  let p : ℝ → E := fun t ↦ c₀ + (t - t_np1) • c₁ + ((t - t_np1) ^ 2) • c₂ + ((t - t_np1) ^ 3) • c₃
  have hy_nm2 : y t_nm2 = p t_nm2 + backwardTaylorRemainderFour y t_np1 (2 * k_n + k_nm1) := by
    simpa [p, c₀, c₁, c₂, c₃, show t_np1 - t_nm2 = 2 * k_n + k_nm1 by linarith] using
      eq_centered_cubic_add_backwardTaylorRemainderFour hy t_np1 t_nm2
  have hy_nm1 : y t_nm1 = p t_nm1 + backwardTaylorRemainderFour y t_np1 (k_n + k_nm1) := by
    simpa [p, c₀, c₁, c₂, c₃, show t_np1 - t_nm1 = k_n + k_nm1 by linarith] using
      eq_centered_cubic_add_backwardTaylorRemainderFour hy t_np1 t_nm1
  have hy_n : y t_n = p t_n + backwardTaylorRemainderFour y t_np1 k_n := by
    simpa [p, c₀, c₁, c₂, c₃, show t_np1 - t_n = k_n by linarith] using
      eq_centered_cubic_add_backwardTaylorRemainderFour hy t_np1 t_n
  let D : ℝ := k_nm1 ^ 2 + 5 * k_nm1 * k_n + 5 * k_n ^ 2
  let w_nm2 : ℝ := (k_n * (k_nm1 + k_n)) / D
  let w_nm1 : ℝ := (k_n * (k_nm1 + 2 * k_n) ^ 2) / (k_nm1 * D)
  let w_n : ℝ := ((k_nm1 + k_n) * (k_nm1 + 2 * k_n) ^ 2) / (k_nm1 * D)
  have hw_nm2_pos : 0 < w_nm2 := by dsimp [w_nm2, D]; positivity
  have hw_nm1_pos : 0 < w_nm1 := by dsimp [w_nm1, D]; positivity
  have hw_n_pos : 0 < w_n := by dsimp [w_n, D]; positivity
  have hrem_eq :
      filteredIE23IdealStep (adaptiveBeta k_nm3 k_n k_nm1 k_n) k_n k_nm1 k_n
          (y t_nm2) (y t_nm1) (y t_n) (deriv y t_np1) - y t_np1 =
        w_nm2 • backwardTaylorRemainderFour y t_np1 (2 * k_n + k_nm1) -
          w_nm1 • backwardTaylorRemainderFour y t_np1 (k_n + k_nm1) +
          w_n • backwardTaylorRemainderFour y t_np1 k_n := by
    have hsplit := filteredIE23IdealStep_add (adaptiveBeta k_nm3 k_n k_nm1 k_n) k_n k_nm1 k_n
      (p t_nm2) (p t_nm1) (p t_n) c₁
      (backwardTaylorRemainderFour y t_np1 (2 * k_n + k_nm1))
      (backwardTaylorRemainderFour y t_np1 (k_n + k_nm1))
      (backwardTaylorRemainderFour y t_np1 k_n) 0
    rw [← hy_nm2, ← hy_nm1, ← hy_n, add_zero] at hsplit
    rw [hsplit,
      filteredIE23IdealStep_adaptiveBeta_centered_cubic_of_eq k_nm3 hn1 hn hnp1 hk_nm1 hk_n
        c₀ c₁ c₂ c₃,
      add_sub_cancel_left, filteredIE23IdealStep_eq_linear_comb_of_eq k_nm3 hk_nm1 hk_n,
      smul_zero, add_zero]
  have hR_nm2 : ‖backwardTaylorRemainderFour y t_np1 (2 * k_n + k_nm1)‖ ≤
      (M₄ / 24) * (2 * k_n + k_nm1) ^ 4 :=
    norm_backwardTaylorRemainderFour_le (by positivity) fun s hs ↦
      hy_bound s ⟨by linarith [hs.1], hs.2⟩
  have hR_nm1 : ‖backwardTaylorRemainderFour y t_np1 (k_n + k_nm1)‖ ≤
      (M₄ / 24) * (k_n + k_nm1) ^ 4 :=
    norm_backwardTaylorRemainderFour_le (by positivity) fun s hs ↦
      hy_bound s ⟨by linarith [hs.1], hs.2⟩
  have hR_n : ‖backwardTaylorRemainderFour y t_np1 k_n‖ ≤ (M₄ / 24) * k_n ^ 4 :=
    norm_backwardTaylorRemainderFour_le hk_n.le fun s hs ↦ hy_bound s ⟨by linarith [hs.1], hs.2⟩
  let R_nm2 : E := backwardTaylorRemainderFour y t_np1 (2 * k_n + k_nm1)
  let R_nm1 : E := backwardTaylorRemainderFour y t_np1 (k_n + k_nm1)
  let R_n : E := backwardTaylorRemainderFour y t_np1 k_n
  calc ‖filteredIE23IdealStep (adaptiveBeta k_nm3 k_n k_nm1 k_n) k_n k_nm1 k_n
          (y t_nm2) (y t_nm1) (y t_n) (deriv y t_np1) - y t_np1‖
      ≤ ‖w_nm2 • R_nm2 - w_nm1 • R_nm1‖ + ‖w_n • R_n‖ := by rw [hrem_eq]; exact norm_add_le _ _
    _ ≤ (‖w_nm2 • R_nm2‖ + ‖w_nm1 • R_nm1‖) + ‖w_n • R_n‖ := by gcongr; exact norm_sub_le _ _
    _ = w_nm2 * ‖R_nm2‖ + w_nm1 * ‖R_nm1‖ + w_n * ‖R_n‖ := by
          simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hw_nm2_pos, abs_of_pos hw_nm1_pos,
            abs_of_pos hw_n_pos]
    _ ≤ w_nm2 * ((M₄ / 24) * (2 * k_n + k_nm1) ^ 4) +
          w_nm1 * ((M₄ / 24) * (k_n + k_nm1) ^ 4) +
          w_n * ((M₄ / 24) * k_n ^ 4) := by gcongr
    _ = (M₄ / 24) * (w_nm2 * (2 * k_n + k_nm1) ^ 4 + w_nm1 * (k_n + k_nm1) ^ 4 +
          w_n * k_n ^ 4) := by ring

/-- Banach-space `C⁴` local truncation bound of order `O((2 * k_n + k_nm1) ^ 4)` for
`filteredIE23IdealStep` at `k_nm2 = k_n` when `adaptiveAlpha k_n k_nm1 k_n ≤ A`. -/
theorem norm_filteredIE23IdealStep_sub_le {y : ℝ → E} (hy : ContDiff ℝ (4 : ℕ) y)
    {t_nm2 t_nm1 t_n t_np1 k_nm1 k_n M₄ A : ℝ} (k_nm3 : ℝ)
    (hn1 : t_nm1 = t_nm2 + k_n) (hn : t_n = t_nm1 + k_nm1) (hnp1 : t_np1 = t_n + k_n)
    (hk_nm1 : 0 < k_nm1) (hk_n : 0 < k_n)
    (hy_bound : ∀ s ∈ Set.Icc t_nm2 t_np1, ‖iteratedDeriv 4 y s‖ ≤ M₄)
    (hA : adaptiveAlpha k_n k_nm1 k_n ≤ A) :
    ‖filteredIE23IdealStep (adaptiveBeta k_nm3 k_n k_nm1 k_n) k_n k_nm1 k_n
        (y t_nm2) (y t_nm1) (y t_n) (deriv y t_np1) - y t_np1‖ ≤
      ((1 + 2 * A) / 24) * M₄ * (2 * k_n + k_nm1) ^ 4 := by
  have hM₄ : 0 ≤ M₄ := (norm_nonneg _).trans (hy_bound t_np1 ⟨by linarith, le_rfl⟩)
  let K : ℝ := 2 * k_n + k_nm1
  let D : ℝ := k_nm1 ^ 2 + 5 * k_nm1 * k_n + 5 * k_n ^ 2
  have hD_pos : 0 < D := by dsimp [D]; positivity
  let w_nm2 : ℝ := (k_n * (k_nm1 + k_n)) / D
  let w_nm1 : ℝ := (k_n * (k_nm1 + 2 * k_n) ^ 2) / (k_nm1 * D)
  let w_n : ℝ := ((k_nm1 + k_n) * (k_nm1 + 2 * k_n) ^ 2) / (k_nm1 * D)
  have hw_nm1_nonneg : 0 ≤ w_nm1 := by dsimp [w_nm1, D]; positivity
  have hw_n_nonneg : 0 ≤ w_n := by dsimp [w_n, D]; positivity
  have hk1_pow : (k_n + k_nm1) ^ 4 ≤ K ^ 4 :=
    pow_le_pow_left₀ (by positivity) (by dsimp [K]; linarith) 4
  have hk2_pow : k_n ^ 4 ≤ K ^ 4 := pow_le_pow_left₀ hk_n.le (by dsimp [K]; linarith) 4
  have hw_sum : w_nm2 + w_nm1 + w_n ≤ 1 + 2 * adaptiveAlpha k_n k_nm1 k_n := by
    have hsum_id : w_nm2 - w_nm1 + w_n = 1 := by
      dsimp [w_nm2, w_nm1, w_n, D]; field_simp [hk_nm1.ne', hD_pos.ne']; ring
    have hα : adaptiveAlpha k_n k_nm1 k_n = k_n / k_nm1 := by
      rw [adaptiveAlpha_def]; field_simp [hk_nm1.ne', hk_n.ne']
    have hw_nm1_le : w_nm1 ≤ adaptiveAlpha k_n k_nm1 k_n := by
      rw [hα]; dsimp [w_nm1]
      rw [div_le_div_iff₀ (mul_pos hk_nm1 hD_pos) hk_nm1]
      have hdiff : k_n * (k_nm1 * D) - k_n * (k_nm1 + 2 * k_n) ^ 2 * k_nm1 =
          k_nm1 * k_n ^ 2 * (k_nm1 + k_n) := by dsimp [D]; ring
      have hpos : 0 < k_nm1 * k_n ^ 2 * (k_nm1 + k_n) := by positivity
      linarith
    linarith
  have hquartic_comb :
      w_nm2 * K ^ 4 + w_nm1 * (k_n + k_nm1) ^ 4 + w_n * k_n ^ 4 ≤ (1 + 2 * A) * K ^ 4 := by
    calc w_nm2 * K ^ 4 + w_nm1 * (k_n + k_nm1) ^ 4 + w_n * k_n ^ 4
        ≤ w_nm2 * K ^ 4 + w_nm1 * K ^ 4 + w_n * K ^ 4 := by gcongr
      _ = (w_nm2 + w_nm1 + w_n) * K ^ 4 := by ring
      _ ≤ (1 + 2 * A) * K ^ 4 :=
          mul_le_mul_of_nonneg_right (by linarith [hw_sum, hA]) (by dsimp [K]; positivity)
  calc ‖filteredIE23IdealStep (adaptiveBeta k_nm3 k_n k_nm1 k_n) k_n k_nm1 k_n
          (y t_nm2) (y t_nm1) (y t_n) (deriv y t_np1) - y t_np1‖
      ≤ (M₄ / 24) * (w_nm2 * K ^ 4 + w_nm1 * (k_n + k_nm1) ^ 4 + w_n * k_n ^ 4) :=
        norm_filteredIE23IdealStep_sub_le_exact hy k_nm3 hn1 hn hnp1 hk_nm1 hk_n hy_bound
    _ ≤ (M₄ / 24) * ((1 + 2 * A) * K ^ 4) :=
        mul_le_mul_of_nonneg_left hquartic_comb (by positivity)
    _ = ((1 + 2 * A) / 24) * M₄ * K ^ 4 := by ring

/-- Nonlinear Banach-space one-step `O((2 * k_n + k_nm1) ^ 4)` local error bound for the repaired
Filtered-IE23 method at `k_nm2 = k_n` (`0 < k_nm1`, `0 < k_n`) when `f t_np1` is `L`-Lipschitz and
`k_n * L < 1`. -/
theorem norm_postFilter_isImplicitEulerStep_sub_le
    {f : ℝ → E → E} {y : ℝ → E} (hy : ContDiff ℝ (4 : ℕ) y)
    {t_nm2 t_nm1 t_n t_np1 k_nm3 k_nm1 k_n M₃ M₄ A : ℝ} {L : NNReal} {y_2nd y_3rd : E}
    (hn1 : t_nm1 = t_nm2 + k_n) (hn : t_n = t_nm1 + k_nm1) (hnp1 : t_np1 = t_n + k_n)
    (hk_nm1 : 0 < k_nm1) (hk_n : 0 < k_n)
    (hy3_bound : ∀ s ∈ Set.Icc t_nm2 t_np1, ‖iteratedDeriv 3 y s‖ ≤ M₃)
    (hy4_bound : ∀ s ∈ Set.Icc t_nm2 t_np1, ‖iteratedDeriv 4 y s‖ ≤ M₄)
    (hderiv : HasDerivAt y (f t_np1 (y t_np1)) t_np1)
    (hf : LipschitzWith L (f t_np1)) (hkL : k_n * (L : ℝ) < 1)
    (hA : adaptiveAlpha k_n k_nm1 k_n ≤ A)
    (hstep : IsImplicitEulerStep f t_np1 k_n
      (preFilter (adaptiveAlpha k_n k_nm1 k_n) k_n k_nm1 (y t_nm2) (y t_nm1) (y t_n)) y_2nd)
    (hpost : y_3rd = postFilter (adaptiveBeta k_nm3 k_n k_nm1 k_n) k_n k_nm1 k_n
      (y t_nm2) (y t_nm1) (y t_n) y_2nd) :
    ‖y_3rd - y t_np1‖ ≤
      (((1 + 2 * A) / 24) * M₄ +
        (L : ℝ) * (1 - k_n * (L : ℝ))⁻¹ * ((1 + 2 * A) / 6) * M₃) *
        (2 * k_n + k_nm1) ^ 4 := by
  let β : ℝ := adaptiveBeta k_nm3 k_n k_nm1 k_n
  let α : ℝ := adaptiveAlpha k_n k_nm1 k_n
  let y_tilde : E := preFilter α k_n k_nm1 (y t_nm2) (y t_nm1) (y t_n)
  let y_ideal : E := y_tilde + k_n • deriv y t_np1
  let K : ℝ := 2 * k_n + k_nm1
  have hy3_smooth : ContDiff ℝ (3 : ℕ) y :=
    hy.of_le (by norm_num : ((3 : ℕ) : WithTop ℕ∞) ≤ (4 : ℕ))
  have hM₃ : 0 ≤ M₃ := (norm_nonneg _).trans (hy3_bound t_np1 ⟨by linarith, le_rfl⟩)
  have hA_pos : 0 < A := (adaptiveAlpha_pos hk_n hk_nm1 hk_n).trans_le hA
  have h1mL_pos : 0 < 1 - k_n * (L : ℝ) := sub_pos.mpr hkL
  have hγ_pos : 0 < 1 - (2 * β * k_nm1) / (k_nm1 + k_n) :=
    one_sub_two_mul_adaptiveBeta_div_pos_of_eq k_nm3 hk_nm1 hk_n
  have hγ_lt_one : 1 - (2 * β * k_nm1) / (k_nm1 + k_n) < 1 :=
    one_sub_two_mul_adaptiveBeta_div_lt_one_of_eq k_nm3 hk_nm1 hk_n
  have hdiff_post :
      y_3rd - filteredIE23IdealStep β k_n k_nm1 k_n (y t_nm2) (y t_nm1) (y t_n) (deriv y t_np1) =
        (1 - (2 * β * k_nm1) / (k_nm1 + k_n)) • (y_2nd - y_ideal) := by
    rw [hpost, filteredIE23IdealStep_def]
    change postFilter β k_n k_nm1 k_n (y t_nm2) (y t_nm1) (y t_n) y_2nd -
        postFilter β k_n k_nm1 k_n (y t_nm2) (y t_nm1) (y t_n) y_ideal = _
    rw [← postFilter_sub, sub_self, sub_self, sub_self, postFilter_eq_linear_comb]
    simp only [smul_zero, sub_zero, zero_add]
  have hy_2nd_sub : y_2nd - y_ideal = k_n • (f t_np1 y_2nd - f t_np1 (y t_np1)) := by
    have hie := isImplicitEulerStep_iff.mp hstep
    dsimp [y_ideal, y_tilde, α] at hie ⊢
    rw [hderiv.deriv, smul_sub, ← hie]; abel
  have h2nd_err := norm_sub_isImplicitEulerStep_adaptiveAlpha_le hy3_smooth hn1 hn hnp1 hk_n
    hk_nm1 hk_n hy3_bound hderiv hf hkL hA hstep
  rw [show k_n + k_nm1 + k_n = K by dsimp [K]; ring] at h2nd_err
  have hpert_norm :
      ‖y_3rd - filteredIE23IdealStep β k_n k_nm1 k_n (y t_nm2) (y t_nm1) (y t_n) (deriv y t_np1)‖ ≤
        ((L : ℝ) * (1 - k_n * (L : ℝ))⁻¹ * ((1 + 2 * A) / 6) * M₃) * K ^ 4 := by
    calc ‖y_3rd - filteredIE23IdealStep β k_n k_nm1 k_n
            (y t_nm2) (y t_nm1) (y t_n) (deriv y t_np1)‖
        = |1 - (2 * β * k_nm1) / (k_nm1 + k_n)| * ‖y_2nd - y_ideal‖ := by
            rw [hdiff_post, norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * ‖y_2nd - y_ideal‖ := by
            rw [abs_of_pos hγ_pos]; exact mul_le_mul_of_nonneg_right hγ_lt_one.le (norm_nonneg _)
      _ = k_n * ‖f t_np1 y_2nd - f t_np1 (y t_np1)‖ := by
            rw [one_mul, hy_2nd_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hk_n]
      _ ≤ k_n * ((L : ℝ) * ‖y_2nd - y t_np1‖) := by
            gcongr; simpa [dist_eq_norm] using hf.dist_le_mul y_2nd (y t_np1)
      _ ≤ k_n * ((L : ℝ) * ((1 - k_n * (L : ℝ))⁻¹ * (((1 + 2 * A) / 6) * M₃ * K ^ 3))) := by gcongr
      _ = ((L : ℝ) * (1 - k_n * (L : ℝ))⁻¹ * ((1 + 2 * A) / 6) * M₃) * (k_n * K ^ 3) := by ring
      _ ≤ ((L : ℝ) * (1 - k_n * (L : ℝ))⁻¹ * ((1 + 2 * A) / 6) * M₃) * (K * K ^ 3) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (by dsimp [K]; positivity)
      _ = ((L : ℝ) * (1 - k_n * (L : ℝ))⁻¹ * ((1 + 2 * A) / 6) * M₃) * K ^ 4 := by ring
  have hideal_norm := norm_filteredIE23IdealStep_sub_le hy k_nm3 hn1 hn hnp1 hk_nm1 hk_n
    hy4_bound hA
  let y_id3 : E := filteredIE23IdealStep β k_n k_nm1 k_n (y t_nm2) (y t_nm1) (y t_n) (deriv y t_np1)
  calc ‖y_3rd - y t_np1‖
      ≤ ‖y_3rd - y_id3‖ + ‖y_id3 - y t_np1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ((L : ℝ) * (1 - k_n * (L : ℝ))⁻¹ * ((1 + 2 * A) / 6) * M₃) * K ^ 4 +
          ((1 + 2 * A) / 24) * M₄ * K ^ 4 := add_le_add hpert_norm hideal_norm
    _ = (((1 + 2 * A) / 24) * M₄ +
          (L : ℝ) * (1 - k_n * (L : ℝ))⁻¹ * ((1 + 2 * A) / 6) * M₃) * K ^ 4 := by ring

/-- Joint Banach-space existence, uniqueness, and `O((2 * k_n + k_nm1) ^ 4)` post-filtered error
bound for the repaired Filtered-IE23 step at `k_nm2 = k_n` when `f t_np1` is `L`-Lipschitz and
`k_n * L < 1`. -/
theorem existsUnique_filteredIE23_step_of_eq
    {f : ℝ → E → E} {y : ℝ → E} (hy : ContDiff ℝ (4 : ℕ) y)
    {t_nm2 t_nm1 t_n t_np1 k_nm3 k_nm1 k_n M₃ M₄ A : ℝ} {L : NNReal}
    (hn1 : t_nm1 = t_nm2 + k_n) (hn : t_n = t_nm1 + k_nm1) (hnp1 : t_np1 = t_n + k_n)
    (hk_nm1 : 0 < k_nm1) (hk_n : 0 < k_n)
    (hy3_bound : ∀ s ∈ Set.Icc t_nm2 t_np1, ‖iteratedDeriv 3 y s‖ ≤ M₃)
    (hy4_bound : ∀ s ∈ Set.Icc t_nm2 t_np1, ‖iteratedDeriv 4 y s‖ ≤ M₄)
    (hderiv : HasDerivAt y (f t_np1 (y t_np1)) t_np1)
    (hf : LipschitzWith L (f t_np1)) (hkL : k_n * (L : ℝ) < 1)
    (hA : adaptiveAlpha k_n k_nm1 k_n ≤ A) :
    ∃! y_2nd : E,
      IsImplicitEulerStep f t_np1 k_n
        (preFilter (adaptiveAlpha k_n k_nm1 k_n) k_n k_nm1 (y t_nm2) (y t_nm1) (y t_n)) y_2nd ∧
      ‖postFilter (adaptiveBeta k_nm3 k_n k_nm1 k_n) k_n k_nm1 k_n
          (y t_nm2) (y t_nm1) (y t_n) y_2nd - y t_np1‖ ≤
        (((1 + 2 * A) / 24) * M₄ +
          (L : ℝ) * (1 - k_n * (L : ℝ))⁻¹ * ((1 + 2 * A) / 6) * M₃) *
          (2 * k_n + k_nm1) ^ 4 := by
  have hk_abs : |k_n| * (L : ℝ) < 1 := by rwa [abs_of_pos hk_n]
  obtain ⟨y_2nd, hstep, huniq⟩ := existsUnique_isImplicitEulerStep hf hk_abs
    (preFilter (adaptiveAlpha k_n k_nm1 k_n) k_n k_nm1 (y t_nm2) (y t_nm1) (y t_n))
  refine ⟨y_2nd, ⟨hstep, norm_postFilter_isImplicitEulerStep_sub_le hy hn1 hn hnp1 hk_nm1 hk_n
    hy3_bound hy4_bound hderiv hf hkL hA hstep rfl⟩, fun z hz ↦ huniq z hz.1⟩

end BanachErrorBounds

end RepairedOrderThreeTheory

end Papers.arxiv_2504_00405
