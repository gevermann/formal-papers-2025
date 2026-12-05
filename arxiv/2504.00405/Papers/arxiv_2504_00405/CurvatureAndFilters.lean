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

public import PaperLib.NumericalAnalysis.FiniteDifference.Stencil
public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Dahlquist
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Discrete Curvature, Adaptive Filtering Operators, and Constant-Step Methods

Formalization of Sections 1 and 2 of S. M. McGovern, *Adaptive Step Selection for a Filtered
Implicit Method* (`arXiv:2504.00405`, `ex_article.tex`,
lines 58–136): the quadratic Lagrange interpolant and its second derivative, Guzel–Layton discrete
curvature, variable-step and constant-step pre-filter / implicit Euler / post-filter operators,
Banach-contraction implicit step solvability with perturbation bounds, the embedded error
estimator, and full linear stability/consistency analysis of the constant-step methods `IE-Pre-2`
and `IE-Pre-Post-3` on `LinearMultistep 3`.

## Main declarations

* **Quadratic Lagrange interpolant & second derivative**:
  `Papers.arxiv_2504_00405.quadraticLagrange`,
  `Papers.arxiv_2504_00405.quadraticLagrange_def`,
  `Papers.arxiv_2504_00405.eval_quadraticLagrange_nm1`,
  `Papers.arxiv_2504_00405.eval_quadraticLagrange_n`,
  `Papers.arxiv_2504_00405.eval_quadraticLagrange_np1`,
  `Papers.arxiv_2504_00405.eval_quadraticLagrange_eq`,
  `Papers.arxiv_2504_00405.iteratedDeriv_two_quadraticLagrange_eq`,
  `Papers.arxiv_2504_00405.iteratedDeriv_two_quadraticLagrange_steps_eq`,
  `Papers.arxiv_2504_00405.iteratedDeriv_two_quadraticLagrange_pos_steps_eq`.
* **Guzel–Layton discrete curvature**:
  `Papers.arxiv_2504_00405.discreteCurvature`,
  `Papers.arxiv_2504_00405.discreteCurvature_def`,
  `Papers.arxiv_2504_00405.discreteCurvature_real_eq_mul_iteratedDeriv_two`,
  `Papers.arxiv_2504_00405.discreteCurvature_zero`,
  `Papers.arxiv_2504_00405.discreteCurvature_neg`,
  `Papers.arxiv_2504_00405.discreteCurvature_add`,
  `Papers.arxiv_2504_00405.discreteCurvature_sub`,
  `Papers.arxiv_2504_00405.discreteCurvature_smul`,
  `Papers.arxiv_2504_00405.map_discreteCurvature`,
  `Papers.arxiv_2504_00405.discreteCurvature_const`,
  `Papers.arxiv_2504_00405.discreteCurvature_affine`,
  `Papers.arxiv_2504_00405.discreteCurvature_sq`,
  `Papers.arxiv_2504_00405.discreteCurvature_sub_sq`,
  `Papers.arxiv_2504_00405.discreteCurvature_const_step`,
  `Papers.arxiv_2504_00405.discreteCurvature_sub_const_step`.
* **Filtered implicit Euler operators & embedded error estimator**:
  `Papers.arxiv_2504_00405.preFilter`,
  `Papers.arxiv_2504_00405.preFilter_def`,
  `Papers.arxiv_2504_00405.preFilter_eq_expanded`,
  `Papers.arxiv_2504_00405.preFilter_eq_linear_comb`,
  `Papers.arxiv_2504_00405.preFilter_one_const_step`,
  `Papers.arxiv_2504_00405.IsImplicitEulerStep`,
  `Papers.arxiv_2504_00405.isImplicitEulerStep_def`,
  `Papers.arxiv_2504_00405.isImplicitEulerStep_iff`,
  `Papers.arxiv_2504_00405.isImplicitEulerStep_iff_div`,
  `Papers.arxiv_2504_00405.existsUnique_isImplicitEulerStep`,
  `Papers.arxiv_2504_00405.implicitEulerSolve`,
  `Papers.arxiv_2504_00405.implicitEulerSolve_def`,
  `Papers.arxiv_2504_00405.implicitEulerSolve_spec`,
  `Papers.arxiv_2504_00405.eq_implicitEulerSolve_of_isImplicitEulerStep`,
  `Papers.arxiv_2504_00405.norm_sub_of_isImplicitEulerStep`,
  `Papers.arxiv_2504_00405.postFilter`,
  `Papers.arxiv_2504_00405.postFilter_def`,
  `Papers.arxiv_2504_00405.postFilter_eq_expanded`,
  `Papers.arxiv_2504_00405.postFilter_eq_linear_comb`,
  `Papers.arxiv_2504_00405.postFilter_const_step`,
  `Papers.arxiv_2504_00405.postFilter_five_elevenths_const_step`,
  `Papers.arxiv_2504_00405.errorEstimator`,
  `Papers.arxiv_2504_00405.errorEstimator_def`,
  `Papers.arxiv_2504_00405.errorEstimator_self`,
  `Papers.arxiv_2504_00405.errorEstimator_nonneg`,
  `Papers.arxiv_2504_00405.errorEstimator_symm`,
  `Papers.arxiv_2504_00405.errorEstimator_real_eq_abs`,
  `Papers.arxiv_2504_00405.errorEstimator_postFilter_eq`.
* **Constant-step `IE-Pre-2` and `IE-Pre-Post-3` on `LinearMultistep 3`**:
  `Papers.arxiv_2504_00405.iePre2`,
  `Papers.arxiv_2504_00405.iePre2_def`,
  `Papers.arxiv_2504_00405.multistepDefect_iePre2_eq`,
  `Papers.arxiv_2504_00405.isNormalized_iePre2`,
  `Papers.arxiv_2504_00405.isConsistentOfOrder_iePre2`,
  `Papers.arxiv_2504_00405.errorConstant_three_iePre2`,
  `Papers.arxiv_2504_00405.not_isConsistentOfOrder_three_iePre2`,
  `Papers.arxiv_2504_00405.satisfiesDahlquistRootCondition_iePre2`,
  `Papers.arxiv_2504_00405.isZeroStable_iePre2`,
  `Papers.arxiv_2504_00405.isMultistepAStable_iePre2`,
  `Papers.arxiv_2504_00405.iePre2_stabilityPoly_root_lt_of_norm_ge`,
  `Papers.arxiv_2504_00405.isLStable_iePre2`,
  `Papers.arxiv_2504_00405.iePrePost3`,
  `Papers.arxiv_2504_00405.iePrePost3_def`,
  `Papers.arxiv_2504_00405.isNormalized_iePrePost3`,
  `Papers.arxiv_2504_00405.isConsistentOfOrder_iePrePost3`,
  `Papers.arxiv_2504_00405.errorConstant_four_iePrePost3`,
  `Papers.arxiv_2504_00405.not_isConsistentOfOrder_four_iePrePost3`,
  `Papers.arxiv_2504_00405.satisfiesDahlquistRootCondition_iePrePost3`,
  `Papers.arxiv_2504_00405.isZeroStable_iePrePost3`,
  `Papers.arxiv_2504_00405.iePrePost3_boundary_witness`,
  `Papers.arxiv_2504_00405.not_isMultistepAStable_iePrePost3`,
  `Papers.arxiv_2504_00405.postFilter_five_elevenths_eq_iff`,
  `Papers.arxiv_2504_00405.sub_preFilter_one_of_postFilter_five_elevenths`,
  `Papers.arxiv_2504_00405.multistepDefect_iePrePost3_eq`,
  `Papers.arxiv_2504_00405.multistepDefect_iePrePost3_eq_of_postFilter`,
  `Papers.arxiv_2504_00405.multistepDefect_iePrePost3_linear_eq_zero`.

## Source correspondence

* `ex_article.tex`:
  - Section 1 (`\label{sec:intro}`, lines 65–90): constant-step `IE-Pre-2` (`iePre2`) and
    `IE-Pre-Post-3` (`iePrePost3`), variable-step `preFilter`, `IsImplicitEulerStep`,
    `postFilter`, and embedded error estimator `errorEstimator`.
  - Section 2 (`\label{sec:background}`, lines 97–136): quadratic Lagrange interpolant
    `quadraticLagrange`, second derivative `iteratedDeriv_two_quadraticLagrange_eq` /
    `iteratedDeriv_two_quadraticLagrange_steps_eq`, Guzel–Layton discrete curvature
    `discreteCurvature`, scalar curvature bridge `discreteCurvature_real_eq_mul_iteratedDeriv_two`,
    and constant-step reductions `discreteCurvature_const_step` /
    `discreteCurvature_sub_const_step`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_00405

open Polynomial

/-! ### Quadratic Lagrange Interpolant and Second Derivative -/

section QuadraticLagrange

/-- Quadratic Lagrange interpolating polynomial through the three nodes `(t_nm1, y_nm1)`,
`(t_n, y_n)`, `(t_np1, y_np1)`. -/
noncomputable def quadraticLagrange (t_nm1 t_n t_np1 y_nm1 y_n y_np1 : ℝ) : ℝ[X] :=
  Lagrange.interpolate Finset.univ (![t_nm1, t_n, t_np1]) (![y_nm1, y_n, y_np1])

/-- Definitional unfolding of `quadraticLagrange`. -/
lemma quadraticLagrange_def (t_nm1 t_n t_np1 y_nm1 y_n y_np1 : ℝ) :
    quadraticLagrange t_nm1 t_n t_np1 y_nm1 y_n y_np1 =
      Lagrange.interpolate Finset.univ (![t_nm1, t_n, t_np1]) (![y_nm1, y_n, y_np1]) := rfl

private lemma fin3_vec_injective {a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective ![a, b, c] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

private lemma eval_quadraticLagrange_fin3 {t_nm1 t_n t_np1 : ℝ}
    (h12 : t_nm1 ≠ t_n) (h13 : t_nm1 ≠ t_np1) (h23 : t_n ≠ t_np1)
    (y_nm1 y_n y_np1 : ℝ) (i : Fin 3) :
    (quadraticLagrange t_nm1 t_n t_np1 y_nm1 y_n y_np1).eval (![t_nm1, t_n, t_np1] i) =
      ![y_nm1, y_n, y_np1] i := by
  rw [quadraticLagrange_def]
  exact Lagrange.eval_interpolate_at_node (![y_nm1, y_n, y_np1])
    (fin3_vec_injective h12 h13 h23).injOn (Finset.mem_univ i)

/-- Nodal interpolation of `quadraticLagrange` at `t_nm1`. -/
theorem eval_quadraticLagrange_nm1 {t_nm1 t_n t_np1 : ℝ}
    (h12 : t_nm1 ≠ t_n) (h13 : t_nm1 ≠ t_np1) (h23 : t_n ≠ t_np1)
    (y_nm1 y_n y_np1 : ℝ) :
    (quadraticLagrange t_nm1 t_n t_np1 y_nm1 y_n y_np1).eval t_nm1 = y_nm1 :=
  eval_quadraticLagrange_fin3 h12 h13 h23 y_nm1 y_n y_np1 0

/-- Nodal interpolation of `quadraticLagrange` at `t_n`. -/
theorem eval_quadraticLagrange_n {t_nm1 t_n t_np1 : ℝ}
    (h12 : t_nm1 ≠ t_n) (h13 : t_nm1 ≠ t_np1) (h23 : t_n ≠ t_np1)
    (y_nm1 y_n y_np1 : ℝ) :
    (quadraticLagrange t_nm1 t_n t_np1 y_nm1 y_n y_np1).eval t_n = y_n :=
  eval_quadraticLagrange_fin3 h12 h13 h23 y_nm1 y_n y_np1 1

/-- Nodal interpolation of `quadraticLagrange` at `t_np1`. -/
theorem eval_quadraticLagrange_np1 {t_nm1 t_n t_np1 : ℝ}
    (h12 : t_nm1 ≠ t_n) (h13 : t_nm1 ≠ t_np1) (h23 : t_n ≠ t_np1)
    (y_nm1 y_n y_np1 : ℝ) :
    (quadraticLagrange t_nm1 t_n t_np1 y_nm1 y_n y_np1).eval t_np1 = y_np1 :=
  eval_quadraticLagrange_fin3 h12 h13 h23 y_nm1 y_n y_np1 2

private lemma degree_quadratic_basis_term_le (c a b : ℝ) :
    (C c * ((X - C a) * (X - C b))).degree ≤ (2 : WithBot ℕ) := by
  have h1 : ((X - C a) * (X - C b)).degree ≤ (2 : WithBot ℕ) := by
    calc ((X - C a) * (X - C b)).degree
        ≤ (X - C a).degree + (X - C b).degree := degree_mul_le _ _
      _ = (1 : WithBot ℕ) + (1 : WithBot ℕ) := by rw [degree_X_sub_C, degree_X_sub_C]
      _ = (2 : WithBot ℕ) := rfl
  calc (C c * ((X - C a) * (X - C b))).degree
      ≤ (C c).degree + ((X - C a) * (X - C b)).degree := degree_mul_le _ _
    _ ≤ 0 + (2 : WithBot ℕ) := add_le_add degree_C_le h1
    _ = (2 : WithBot ℕ) := zero_add _

private lemma quadraticLagrange_eq_poly {t_nm1 t_n t_np1 : ℝ}
    (h12 : t_nm1 ≠ t_n) (h13 : t_nm1 ≠ t_np1) (h23 : t_n ≠ t_np1)
    (y_nm1 y_n y_np1 : ℝ) :
    quadraticLagrange t_nm1 t_n t_np1 y_nm1 y_n y_np1 =
      C (y_np1 / ((t_np1 - t_nm1) * (t_np1 - t_n))) * ((X - C t_nm1) * (X - C t_n)) +
        C (y_n / ((t_n - t_nm1) * (t_n - t_np1))) * ((X - C t_nm1) * (X - C t_np1)) +
        C (y_nm1 / ((t_nm1 - t_n) * (t_nm1 - t_np1))) * ((X - C t_n) * (X - C t_np1)) := by
  let Q : ℝ[X] :=
    C (y_np1 / ((t_np1 - t_nm1) * (t_np1 - t_n))) * ((X - C t_nm1) * (X - C t_n)) +
      C (y_n / ((t_n - t_nm1) * (t_n - t_np1))) * ((X - C t_nm1) * (X - C t_np1)) +
      C (y_nm1 / ((t_nm1 - t_n) * (t_nm1 - t_np1))) * ((X - C t_n) * (X - C t_np1))
  have hdeg : Q.degree < (Finset.univ : Finset (Fin 3)).card := by
    have h2 : Q.degree ≤ (2 : WithBot ℕ) :=
      (degree_add_le _ _).trans <| max_le
        ((degree_add_le _ _).trans <| max_le
          (degree_quadratic_basis_term_le _ _ _)
          (degree_quadratic_basis_term_le _ _ _))
        (degree_quadratic_basis_term_le _ _ _)
    refine h2.trans_lt ?_
    rw [Finset.card_univ, Fintype.card_fin]
    exact WithBot.coe_lt_coe.mpr (by decide)
  have heval : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      Q.eval (![t_nm1, t_n, t_np1] i) = ![y_nm1, y_n, y_np1] i := by
    intro i _
    have h12' : t_nm1 - t_n ≠ 0 := sub_ne_zero.mpr h12
    have h13' : t_nm1 - t_np1 ≠ 0 := sub_ne_zero.mpr h13
    have h21' : t_n - t_nm1 ≠ 0 := sub_ne_zero.mpr h12.symm
    have h23' : t_n - t_np1 ≠ 0 := sub_ne_zero.mpr h23
    have h31' : t_np1 - t_nm1 ≠ 0 := sub_ne_zero.mpr h13.symm
    have h32' : t_np1 - t_n ≠ 0 := sub_ne_zero.mpr h23.symm
    fin_cases i <;> dsimp [Q] <;> simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X]
    · field_simp [h12', h13']; ring
    · field_simp [h21', h23']; ring
    · field_simp [h31', h32']; ring
  rw [quadraticLagrange_def]
  exact (Lagrange.eq_interpolate_of_eval_eq (![y_nm1, y_n, y_np1])
    (fin3_vec_injective h12 h13 h23).injOn hdeg heval).symm

/-- Explicit three-term Lagrange representation of `quadraticLagrange` evaluated at `t : ℝ`. -/
theorem eval_quadraticLagrange_eq {t_nm1 t_n t_np1 : ℝ}
    (h12 : t_nm1 ≠ t_n) (h13 : t_nm1 ≠ t_np1) (h23 : t_n ≠ t_np1)
    (y_nm1 y_n y_np1 t : ℝ) :
    (quadraticLagrange t_nm1 t_n t_np1 y_nm1 y_n y_np1).eval t =
      y_np1 * (((t - t_nm1) * (t - t_n)) / ((t_np1 - t_nm1) * (t_np1 - t_n))) +
        y_n * (((t - t_nm1) * (t - t_np1)) / ((t_n - t_nm1) * (t_n - t_np1))) +
        y_nm1 * (((t - t_n) * (t - t_np1)) / ((t_nm1 - t_n) * (t_nm1 - t_np1))) := by
  rw [quadraticLagrange_eq_poly h12 h13 h23]
  simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X]
  ring

private lemma derivative_two_C_mul_linear_prod (c a b : ℝ) :
    Polynomial.derivative (Polynomial.derivative (C c * ((X - C a) * (X - C b)))) =
      C (2 * c) := by
  have hpoly : C c * ((X - C a) * (X - C b)) =
      C c * X ^ 2 - C (c * (a + b)) * X + C (c * (a * b)) := by
    simp only [map_add, map_mul]; ring
  rw [hpoly]
  simp only [derivative_add, derivative_sub, derivative_C_mul, derivative_X_pow,
    derivative_X, derivative_C, Nat.cast_ofNat, Nat.reduceSub, Nat.cast_one,
    pow_zero, map_one, mul_one, sub_zero, add_zero]
  rw [← map_mul, mul_comm c 2]

/-- Second derivative of the quadratic Lagrange interpolant in nodal coordinates. -/
theorem iteratedDeriv_two_quadraticLagrange_eq {t_nm1 t_n t_np1 : ℝ}
    (h12 : t_nm1 ≠ t_n) (h13 : t_nm1 ≠ t_np1) (h23 : t_n ≠ t_np1)
    (y_nm1 y_n y_np1 t : ℝ) :
    iteratedDeriv 2
        (fun s ↦ (quadraticLagrange t_nm1 t_n t_np1 y_nm1 y_n y_np1).eval s) t =
      (2 / ((t_np1 - t_nm1) * (t_np1 - t_n))) * y_np1 +
        (2 / ((t_n - t_nm1) * (t_n - t_np1))) * y_n +
        (2 / ((t_nm1 - t_n) * (t_nm1 - t_np1))) * y_nm1 := by
  rw [NumericalAnalysis.iteratedDeriv_polynomial_eval, quadraticLagrange_eq_poly h12 h13 h23,
    Function.iterate_succ_apply', Function.iterate_one]
  simp only [derivative_add]
  rw [derivative_two_C_mul_linear_prod, derivative_two_C_mul_linear_prod,
    derivative_two_C_mul_linear_prod]
  simp only [eval_add, eval_C]
  ring

/-- Second derivative of the quadratic Lagrange interpolant in step-size coordinates
`t_n = t_nm1 + k_nm1` and `t_np1 = t_n + k_n`. -/
theorem iteratedDeriv_two_quadraticLagrange_steps_eq {t_nm1 t_n t_np1 k_nm1 k_n : ℝ}
    (hn : t_n = t_nm1 + k_nm1) (hnp1 : t_np1 = t_n + k_n)
    (hk1 : k_nm1 ≠ 0) (hk2 : k_n ≠ 0) (hk12 : k_nm1 + k_n ≠ 0)
    (y_nm1 y_n y_np1 t : ℝ) :
    iteratedDeriv 2
        (fun s ↦ (quadraticLagrange t_nm1 t_n t_np1 y_nm1 y_n y_np1).eval s) t =
      (2 / ((k_nm1 + k_n) * k_n)) * y_np1 + (2 / (k_nm1 * (-k_n))) * y_n +
        (2 / ((-k_nm1) * (-(k_n + k_nm1)))) * y_nm1 := by
  have h12 : t_nm1 ≠ t_n := by intro h; apply hk1; linarith
  have h23 : t_n ≠ t_np1 := by intro h; apply hk2; linarith
  have h13 : t_nm1 ≠ t_np1 := by intro h; apply hk12; linarith
  rw [iteratedDeriv_two_quadraticLagrange_eq h12 h13 h23, hnp1, hn,
    show t_nm1 + k_nm1 + k_n - t_nm1 = k_nm1 + k_n by ring,
    show t_nm1 + k_nm1 + k_n - (t_nm1 + k_nm1) = k_n by ring,
    show t_nm1 + k_nm1 - t_nm1 = k_nm1 by ring,
    show t_nm1 + k_nm1 - (t_nm1 + k_nm1 + k_n) = -k_n by ring,
    show t_nm1 - (t_nm1 + k_nm1) = -k_nm1 by ring,
    show t_nm1 - (t_nm1 + k_nm1 + k_n) = -(k_n + k_nm1) by ring]

/-- Positive-step corollary for the second derivative of the quadratic Lagrange interpolant. -/
theorem iteratedDeriv_two_quadraticLagrange_pos_steps_eq {t_nm1 t_n t_np1 k_nm1 k_n : ℝ}
    (hn : t_n = t_nm1 + k_nm1) (hnp1 : t_np1 = t_n + k_n)
    (hk1 : 0 < k_nm1) (hk2 : 0 < k_n) (y_nm1 y_n y_np1 t : ℝ) :
    iteratedDeriv 2
        (fun s ↦ (quadraticLagrange t_nm1 t_n t_np1 y_nm1 y_n y_np1).eval s) t =
      (2 / ((k_nm1 + k_n) * k_n)) * y_np1 + (2 / (k_nm1 * (-k_n))) * y_n +
        (2 / ((-k_nm1) * (-(k_n + k_nm1)))) * y_nm1 :=
  iteratedDeriv_two_quadraticLagrange_steps_eq hn hnp1 hk1.ne' hk2.ne' (by linarith)
    y_nm1 y_n y_np1 t

end QuadraticLagrange

/-! ### Guzel–Layton Discrete Curvature -/

section DiscreteCurvature

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Guzel–Layton discrete curvature operator
`κ_n = (2 * k_{n-1} / (k_n + k_{n-1})) • y_{n+1} - 2 • y_n +
(2 * k_n / (k_n + k_{n-1})) • y_{n-1}`. -/
noncomputable def discreteCurvature (k_nm1 k_n : ℝ) (y_nm1 y_n y_np1 : E) : E :=
  ((2 * k_nm1) / (k_n + k_nm1)) • y_np1 - (2 : ℝ) • y_n +
    ((2 * k_n) / (k_n + k_nm1)) • y_nm1

/-- Definitional unfolding of `discreteCurvature`. -/
lemma discreteCurvature_def (k_nm1 k_n : ℝ) (y_nm1 y_n y_np1 : E) :
    discreteCurvature k_nm1 k_n y_nm1 y_n y_np1 =
      ((2 * k_nm1) / (k_n + k_nm1)) • y_np1 - (2 : ℝ) • y_n +
        ((2 * k_n) / (k_n + k_nm1)) • y_nm1 := rfl

/-- Scalar bridge identifying Guzel–Layton `discreteCurvature` with `k_nm1 * k_n * ϕ''(t)`
for the quadratic Lagrange interpolant `ϕ`. -/
theorem discreteCurvature_real_eq_mul_iteratedDeriv_two {t_nm1 t_n t_np1 k_nm1 k_n : ℝ}
    (hn : t_n = t_nm1 + k_nm1) (hnp1 : t_np1 = t_n + k_n)
    (hk1 : k_nm1 ≠ 0) (hk2 : k_n ≠ 0) (hk12 : k_nm1 + k_n ≠ 0)
    (y_nm1 y_n y_np1 t : ℝ) :
    discreteCurvature k_nm1 k_n y_nm1 y_n y_np1 =
      k_nm1 * k_n *
        iteratedDeriv 2
          (fun s ↦ (quadraticLagrange t_nm1 t_n t_np1 y_nm1 y_n y_np1).eval s) t := by
  rw [iteratedDeriv_two_quadraticLagrange_steps_eq hn hnp1 hk1 hk2 hk12, discreteCurvature_def]
  simp only [smul_eq_mul]
  have hk21 : k_n + k_nm1 ≠ 0 := by rwa [add_comm]
  field_simp [hk1, hk2, hk12, hk21]
  ring

/-- Vanishing of `discreteCurvature` at zero. -/
@[simp, grind =] lemma discreteCurvature_zero (k_nm1 k_n : ℝ) :
    discreteCurvature k_nm1 k_n (0 : E) 0 0 = 0 := by
  simp [discreteCurvature_def]

/-- Negation equivariance of `discreteCurvature`. -/
lemma discreteCurvature_neg (k_nm1 k_n : ℝ) (y_nm1 y_n y_np1 : E) :
    discreteCurvature k_nm1 k_n (-y_nm1) (-y_n) (-y_np1) =
      -discreteCurvature k_nm1 k_n y_nm1 y_n y_np1 := by
  simp only [discreteCurvature_def]; module

/-- Additivity of `discreteCurvature`. -/
lemma discreteCurvature_add (k_nm1 k_n : ℝ) (y_nm1 y_n y_np1 z_nm1 z_n z_np1 : E) :
    discreteCurvature k_nm1 k_n (y_nm1 + z_nm1) (y_n + z_n) (y_np1 + z_np1) =
      discreteCurvature k_nm1 k_n y_nm1 y_n y_np1 +
        discreteCurvature k_nm1 k_n z_nm1 z_n z_np1 := by
  simp only [discreteCurvature_def]; module

/-- Subtractivity of `discreteCurvature`. -/
lemma discreteCurvature_sub (k_nm1 k_n : ℝ) (y_nm1 y_n y_np1 z_nm1 z_n z_np1 : E) :
    discreteCurvature k_nm1 k_n (y_nm1 - z_nm1) (y_n - z_n) (y_np1 - z_np1) =
      discreteCurvature k_nm1 k_n y_nm1 y_n y_np1 -
        discreteCurvature k_nm1 k_n z_nm1 z_n z_np1 := by
  simp only [discreteCurvature_def]; module

/-- Real scalar homogeneity of `discreteCurvature`. -/
lemma discreteCurvature_smul (k_nm1 k_n c : ℝ) (y_nm1 y_n y_np1 : E) :
    discreteCurvature k_nm1 k_n (c • y_nm1) (c • y_n) (c • y_np1) =
      c • discreteCurvature k_nm1 k_n y_nm1 y_n y_np1 := by
  simp only [discreteCurvature_def, smul_sub, smul_add, smul_comm _ c]

/-- Linear-map naturality of `discreteCurvature`. -/
lemma map_discreteCurvature {F : Type*} [AddCommGroup F] [Module ℝ F] (φ : E →ₗ[ℝ] F)
    (k_nm1 k_n : ℝ) (y_nm1 y_n y_np1 : E) :
    φ (discreteCurvature k_nm1 k_n y_nm1 y_n y_np1) =
      discreteCurvature k_nm1 k_n (φ y_nm1) (φ y_n) (φ y_np1) := by
  simp only [discreteCurvature_def, map_add, map_sub, map_smul]

/-- Exact annihilation of constant grid samples by `discreteCurvature` when `k_n + k_nm1 ≠ 0`. -/
theorem discreteCurvature_const {k_nm1 k_n : ℝ} (hsum : k_n + k_nm1 ≠ 0) (c : E) :
    discreteCurvature k_nm1 k_n c c c = 0 := by
  rw [discreteCurvature_def,
    show ((2 * k_nm1) / (k_n + k_nm1)) • c - (2 : ℝ) • c + ((2 * k_n) / (k_n + k_nm1)) • c =
      (((2 * k_nm1) / (k_n + k_nm1)) - 2 + ((2 * k_n) / (k_n + k_nm1))) • c by module,
    show ((2 * k_nm1) / (k_n + k_nm1)) - 2 + ((2 * k_n) / (k_n + k_nm1)) = 0 by
      field_simp [hsum]; ring,
    zero_smul]

/-- Exact annihilation of affine grid samples by `discreteCurvature` when `k_n + k_nm1 ≠ 0`. -/
theorem discreteCurvature_affine {k_nm1 k_n : ℝ} (hsum : k_n + k_nm1 ≠ 0)
    (t_nm1 : ℝ) (c v : E) :
    discreteCurvature k_nm1 k_n
        (c + t_nm1 • v) (c + (t_nm1 + k_nm1) • v) (c + (t_nm1 + k_nm1 + k_n) • v) = 0 := by
  rw [discreteCurvature_add, discreteCurvature_const hsum, zero_add, discreteCurvature_def,
    show ((2 * k_nm1) / (k_n + k_nm1)) • ((t_nm1 + k_nm1 + k_n) • v) -
        (2 : ℝ) • ((t_nm1 + k_nm1) • v) + ((2 * k_n) / (k_n + k_nm1)) • (t_nm1 • v) =
      (((2 * k_nm1) / (k_n + k_nm1)) * (t_nm1 + k_nm1 + k_n) - 2 * (t_nm1 + k_nm1) +
        ((2 * k_n) / (k_n + k_nm1)) * t_nm1) • v by
      simp only [smul_smul]; module,
    show ((2 * k_nm1) / (k_n + k_nm1)) * (t_nm1 + k_nm1 + k_n) - 2 * (t_nm1 + k_nm1) +
        ((2 * k_n) / (k_n + k_nm1)) * t_nm1 = 0 by
      field_simp [hsum]; ring,
    zero_smul]

/-- Exact evaluation of `discreteCurvature` on quadratic grid samples when `k_n + k_nm1 ≠ 0`. -/
theorem discreteCurvature_sq {k_nm1 k_n : ℝ} (hsum : k_n + k_nm1 ≠ 0) (t_nm1 : ℝ) (v : E) :
    discreteCurvature k_nm1 k_n
        ((t_nm1 ^ 2) • v) (((t_nm1 + k_nm1) ^ 2) • v) (((t_nm1 + k_nm1 + k_n) ^ 2) • v) =
      (2 * k_nm1 * k_n) • v := by
  rw [discreteCurvature_def,
    show ((2 * k_nm1) / (k_n + k_nm1)) • (((t_nm1 + k_nm1 + k_n) ^ 2) • v) -
        (2 : ℝ) • (((t_nm1 + k_nm1) ^ 2) • v) +
        ((2 * k_n) / (k_n + k_nm1)) • ((t_nm1 ^ 2) • v) =
      (((2 * k_nm1) / (k_n + k_nm1)) * (t_nm1 + k_nm1 + k_n) ^ 2 - 2 * (t_nm1 + k_nm1) ^ 2 +
        ((2 * k_n) / (k_n + k_nm1)) * t_nm1 ^ 2) • v by
      simp only [smul_smul]; module,
    show ((2 * k_nm1) / (k_n + k_nm1)) * (t_nm1 + k_nm1 + k_n) ^ 2 - 2 * (t_nm1 + k_nm1) ^ 2 +
        ((2 * k_n) / (k_n + k_nm1)) * t_nm1 ^ 2 = 2 * k_nm1 * k_n by
      field_simp [hsum]; ring]

/-- Difference of consecutive discrete curvatures on quadratic grid samples. -/
theorem discreteCurvature_sub_sq {k_nm2 k_nm1 k_n : ℝ}
    (h1 : k_nm1 + k_nm2 ≠ 0) (h2 : k_n + k_nm1 ≠ 0) (t_nm2 : ℝ) (v : E) :
    discreteCurvature k_nm1 k_n
        (((t_nm2 + k_nm2) ^ 2) • v) (((t_nm2 + k_nm2 + k_nm1) ^ 2) • v)
        (((t_nm2 + k_nm2 + k_nm1 + k_n) ^ 2) • v) -
      discreteCurvature k_nm2 k_nm1
        ((t_nm2 ^ 2) • v) (((t_nm2 + k_nm2) ^ 2) • v) (((t_nm2 + k_nm2 + k_nm1) ^ 2) • v) =
      (2 * k_nm1 * (k_n - k_nm2)) • v := by
  rw [discreteCurvature_sq h2 (t_nm2 + k_nm2) v, discreteCurvature_sq h1 t_nm2 v, ← sub_smul]
  congr 1; ring

/-- Constant-step reduction of `discreteCurvature` for `k ≠ 0`. -/
theorem discreteCurvature_const_step {k : ℝ} (hk : k ≠ 0) (y_nm1 y_n y_np1 : E) :
    discreteCurvature k k y_nm1 y_n y_np1 = y_np1 - (2 : ℝ) • y_n + y_nm1 := by
  have hkk : (2 * k) / (k + k) = 1 := by
    rw [show k + k = 2 * k by ring, div_self (mul_ne_zero two_ne_zero hk)]
  rw [discreteCurvature_def]
  simp only [hkk, one_smul]

/-- Constant-step reduction of `κ_n - κ_{n-1}` for `k ≠ 0`. -/
theorem discreteCurvature_sub_const_step {k : ℝ} (hk : k ≠ 0)
    (y_nm2 y_nm1 y_n y_np1 : E) :
    discreteCurvature k k y_nm1 y_n y_np1 - discreteCurvature k k y_nm2 y_nm1 y_n =
      y_np1 - (3 : ℝ) • y_n + (3 : ℝ) • y_nm1 - y_nm2 := by
  rw [discreteCurvature_const_step hk, discreteCurvature_const_step hk]; module

end DiscreteCurvature

/-! ### Filtered Implicit Euler Operators and Embedded Error Estimator -/

section FilteredOperators

section Algebraic
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Adaptive pre-filter operator `ỹ_n = y_n - (α_n / 2) • κ_{n-1}`. -/
noncomputable def preFilter (α_n k_nm2 k_nm1 : ℝ) (y_nm2 y_nm1 y_n : E) : E :=
  y_n - (α_n / 2) • discreteCurvature k_nm2 k_nm1 y_nm2 y_nm1 y_n

/-- Definitional unfolding of `preFilter`. -/
lemma preFilter_def (α_n k_nm2 k_nm1 : ℝ) (y_nm2 y_nm1 y_n : E) :
    preFilter α_n k_nm2 k_nm1 y_nm2 y_nm1 y_n =
      y_n - (α_n / 2) • discreteCurvature k_nm2 k_nm1 y_nm2 y_nm1 y_n := rfl

/-- Vanishing of `preFilter` at zero states. -/
@[simp, grind =] lemma preFilter_zero (α_n k_nm2 k_nm1 : ℝ) :
    preFilter α_n k_nm2 k_nm1 (0 : E) 0 0 = 0 := by
  simp [preFilter_def]

/-- Identity property of `preFilter` at filter parameter `α_n = 0`. -/
@[simp, grind =] lemma preFilter_zero_coeff (k_nm2 k_nm1 : ℝ) (y_nm2 y_nm1 y_n : E) :
    preFilter 0 k_nm2 k_nm1 y_nm2 y_nm1 y_n = y_n := by
  simp [preFilter_def]

/-- Additivity of `preFilter`. -/
lemma preFilter_add (α_n k_nm2 k_nm1 : ℝ) (y_nm2 y_nm1 y_n z_nm2 z_nm1 z_n : E) :
    preFilter α_n k_nm2 k_nm1 (y_nm2 + z_nm2) (y_nm1 + z_nm1) (y_n + z_n) =
      preFilter α_n k_nm2 k_nm1 y_nm2 y_nm1 y_n +
        preFilter α_n k_nm2 k_nm1 z_nm2 z_nm1 z_n := by
  simp only [preFilter_def, discreteCurvature_add]; module

/-- Subtractivity of `preFilter`. -/
lemma preFilter_sub (α_n k_nm2 k_nm1 : ℝ) (y_nm2 y_nm1 y_n z_nm2 z_nm1 z_n : E) :
    preFilter α_n k_nm2 k_nm1 (y_nm2 - z_nm2) (y_nm1 - z_nm1) (y_n - z_n) =
      preFilter α_n k_nm2 k_nm1 y_nm2 y_nm1 y_n -
        preFilter α_n k_nm2 k_nm1 z_nm2 z_nm1 z_n := by
  simp only [preFilter_def, discreteCurvature_sub]; module

/-- Real scalar homogeneity of `preFilter`. -/
lemma preFilter_smul (α_n k_nm2 k_nm1 c : ℝ) (y_nm2 y_nm1 y_n : E) :
    preFilter α_n k_nm2 k_nm1 (c • y_nm2) (c • y_nm1) (c • y_n) =
      c • preFilter α_n k_nm2 k_nm1 y_nm2 y_nm1 y_n := by
  simp only [preFilter_def, discreteCurvature_smul, smul_sub, smul_comm _ c]

/-- Linear-map naturality of `preFilter`. -/
lemma map_preFilter {F : Type*} [AddCommGroup F] [Module ℝ F] (φ : E →ₗ[ℝ] F)
    (α_n k_nm2 k_nm1 : ℝ) (y_nm2 y_nm1 y_n : E) :
    φ (preFilter α_n k_nm2 k_nm1 y_nm2 y_nm1 y_n) =
      preFilter α_n k_nm2 k_nm1 (φ y_nm2) (φ y_nm1) (φ y_n) := by
  simp only [preFilter_def, map_sub, map_smul, map_discreteCurvature]

/-- Expanded formula for `preFilter` displaying the discrete curvature explicitly. -/
theorem preFilter_eq_expanded (α_n k_nm2 k_nm1 : ℝ) (y_nm2 y_nm1 y_n : E) :
    preFilter α_n k_nm2 k_nm1 y_nm2 y_nm1 y_n =
      y_n - (α_n / 2) • (((2 * k_nm2) / (k_nm1 + k_nm2)) • y_n - (2 : ℝ) • y_nm1 +
        ((2 * k_nm1) / (k_nm1 + k_nm2)) • y_nm2) := rfl

/-- Three-point linear-combination expansion of `preFilter`. -/
theorem preFilter_eq_linear_comb (α_n k_nm2 k_nm1 : ℝ) (y_nm2 y_nm1 y_n : E) :
    preFilter α_n k_nm2 k_nm1 y_nm2 y_nm1 y_n =
      (1 - α_n * k_nm2 / (k_nm1 + k_nm2)) • y_n + α_n • y_nm1 -
        (α_n * k_nm1 / (k_nm1 + k_nm2)) • y_nm2 := by
  rw [preFilter_def, discreteCurvature_def]
  have hc1 : (α_n / 2) * ((2 * k_nm2) / (k_nm1 + k_nm2)) = α_n * k_nm2 / (k_nm1 + k_nm2) := by
    ring
  have hc2 : (α_n / 2) * ((2 * k_nm1) / (k_nm1 + k_nm2)) = α_n * k_nm1 / (k_nm1 + k_nm2) := by
    ring
  simp only [smul_add, smul_sub, smul_smul, hc1, hc2, show (α_n / 2) * 2 = α_n by ring]
  module

/-- Constant-step reduction of `preFilter 1 k k` for `k ≠ 0`. -/
theorem preFilter_one_const_step {k : ℝ} (hk : k ≠ 0) (y_nm2 y_nm1 y_n : E) :
    preFilter 1 k k y_nm2 y_nm1 y_n = y_n - (1 / 2 : ℝ) • (y_n - (2 : ℝ) • y_nm1 + y_nm2) := by
  rw [preFilter_def, discreteCurvature_const_step hk]

/-- Implicit Euler solve predicate `y_{n+1} - ỹ_n = k_n • f(t_{n+1}, y_{n+1})`. -/
def IsImplicitEulerStep (f : ℝ → E → E) (t_np1 k_n : ℝ) (y_tilde y_np1 : E) : Prop :=
  y_np1 - y_tilde = k_n • f t_np1 y_np1

/-- Definitional equality unfolding `IsImplicitEulerStep`. -/
lemma isImplicitEulerStep_def (f : ℝ → E → E) (t_np1 k_n : ℝ) (y_tilde y_np1 : E) :
    IsImplicitEulerStep f t_np1 k_n y_tilde y_np1 =
      (y_np1 - y_tilde = k_n • f t_np1 y_np1) := rfl

/-- Characterization of `IsImplicitEulerStep`. -/
@[simp, grind =] lemma isImplicitEulerStep_iff {f : ℝ → E → E} {t_np1 k_n : ℝ}
    {y_tilde y_np1 : E} :
    IsImplicitEulerStep f t_np1 k_n y_tilde y_np1 ↔
      y_np1 - y_tilde = k_n • f t_np1 y_np1 := Iff.rfl

/-- Difference-quotient characterization of `IsImplicitEulerStep` for `k_n ≠ 0`. -/
theorem isImplicitEulerStep_iff_div {f : ℝ → E → E} {t_np1 k_n : ℝ} (hk : k_n ≠ 0)
    {y_tilde y_np1 : E} :
    IsImplicitEulerStep f t_np1 k_n y_tilde y_np1 ↔
      k_n⁻¹ • (y_np1 - y_tilde) = f t_np1 y_np1 := by
  rw [isImplicitEulerStep_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h, smul_smul, inv_mul_cancel₀ hk, one_smul]
  · rw [← h, smul_smul, mul_inv_cancel₀ hk, one_smul]

/-- Adaptive post-filter operator `y^{3rd}_{n+1} = y_{n+1} - β_n • (κ_n - κ_{n-1})`. -/
noncomputable def postFilter (β_n k_nm2 k_nm1 k_n : ℝ) (y_nm2 y_nm1 y_n y_np1 : E) : E :=
  y_np1 - β_n • (discreteCurvature k_nm1 k_n y_nm1 y_n y_np1 -
    discreteCurvature k_nm2 k_nm1 y_nm2 y_nm1 y_n)

/-- Definitional unfolding of `postFilter`. -/
lemma postFilter_def (β_n k_nm2 k_nm1 k_n : ℝ) (y_nm2 y_nm1 y_n y_np1 : E) :
    postFilter β_n k_nm2 k_nm1 k_n y_nm2 y_nm1 y_n y_np1 =
      y_np1 - β_n • (discreteCurvature k_nm1 k_n y_nm1 y_n y_np1 -
        discreteCurvature k_nm2 k_nm1 y_nm2 y_nm1 y_n) := rfl

/-- Vanishing of `postFilter` at zero states. -/
@[simp, grind =] lemma postFilter_zero (β_n k_nm2 k_nm1 k_n : ℝ) :
    postFilter β_n k_nm2 k_nm1 k_n (0 : E) 0 0 0 = 0 := by
  simp [postFilter_def]

/-- Identity property of `postFilter` at filter parameter `β_n = 0`. -/
@[simp, grind =] lemma postFilter_zero_coeff (k_nm2 k_nm1 k_n : ℝ)
    (y_nm2 y_nm1 y_n y_np1 : E) :
    postFilter 0 k_nm2 k_nm1 k_n y_nm2 y_nm1 y_n y_np1 = y_np1 := by
  simp [postFilter_def]

/-- Additivity of `postFilter`. -/
lemma postFilter_add (β_n k_nm2 k_nm1 k_n : ℝ)
    (y_nm2 y_nm1 y_n y_np1 z_nm2 z_nm1 z_n z_np1 : E) :
    postFilter β_n k_nm2 k_nm1 k_n
        (y_nm2 + z_nm2) (y_nm1 + z_nm1) (y_n + z_n) (y_np1 + z_np1) =
      postFilter β_n k_nm2 k_nm1 k_n y_nm2 y_nm1 y_n y_np1 +
        postFilter β_n k_nm2 k_nm1 k_n z_nm2 z_nm1 z_n z_np1 := by
  simp only [postFilter_def, discreteCurvature_add]; module

/-- Subtractivity of `postFilter`. -/
lemma postFilter_sub (β_n k_nm2 k_nm1 k_n : ℝ)
    (y_nm2 y_nm1 y_n y_np1 z_nm2 z_nm1 z_n z_np1 : E) :
    postFilter β_n k_nm2 k_nm1 k_n
        (y_nm2 - z_nm2) (y_nm1 - z_nm1) (y_n - z_n) (y_np1 - z_np1) =
      postFilter β_n k_nm2 k_nm1 k_n y_nm2 y_nm1 y_n y_np1 -
        postFilter β_n k_nm2 k_nm1 k_n z_nm2 z_nm1 z_n z_np1 := by
  simp only [postFilter_def, discreteCurvature_sub]; module

/-- Real scalar homogeneity of `postFilter`. -/
lemma postFilter_smul (β_n k_nm2 k_nm1 k_n c : ℝ) (y_nm2 y_nm1 y_n y_np1 : E) :
    postFilter β_n k_nm2 k_nm1 k_n (c • y_nm2) (c • y_nm1) (c • y_n) (c • y_np1) =
      c • postFilter β_n k_nm2 k_nm1 k_n y_nm2 y_nm1 y_n y_np1 := by
  simp only [postFilter_def, discreteCurvature_smul, ← smul_sub, smul_comm _ c]

/-- Linear-map naturality of `postFilter`. -/
lemma map_postFilter {F : Type*} [AddCommGroup F] [Module ℝ F] (φ : E →ₗ[ℝ] F)
    (β_n k_nm2 k_nm1 k_n : ℝ) (y_nm2 y_nm1 y_n y_np1 : E) :
    φ (postFilter β_n k_nm2 k_nm1 k_n y_nm2 y_nm1 y_n y_np1) =
      postFilter β_n k_nm2 k_nm1 k_n (φ y_nm2) (φ y_nm1) (φ y_n) (φ y_np1) := by
  simp only [postFilter_def, map_sub, map_smul, map_discreteCurvature]

/-- Expanded formula for `postFilter` displaying `κ_n - κ_{n-1}` explicitly. -/
theorem postFilter_eq_expanded (β_n k_nm2 k_nm1 k_n : ℝ) (y_nm2 y_nm1 y_n y_np1 : E) :
    postFilter β_n k_nm2 k_nm1 k_n y_nm2 y_nm1 y_n y_np1 =
      y_np1 - β_n •
        ((((2 * k_nm1) / (k_n + k_nm1)) • y_np1 - (2 : ℝ) • y_n +
            ((2 * k_n) / (k_n + k_nm1)) • y_nm1) -
          (((2 * k_nm2) / (k_nm1 + k_nm2)) • y_n - (2 : ℝ) • y_nm1 +
            ((2 * k_nm1) / (k_nm1 + k_nm2)) • y_nm2)) := rfl

/-- Four-point linear-combination expansion of `postFilter`. -/
theorem postFilter_eq_linear_comb (β_n k_nm2 k_nm1 k_n : ℝ) (y_nm2 y_nm1 y_n y_np1 : E) :
    postFilter β_n k_nm2 k_nm1 k_n y_nm2 y_nm1 y_n y_np1 =
      ((2 * β_n * k_nm1) / (k_nm2 + k_nm1)) • y_nm2 -
        (β_n * ((2 * k_n) / (k_nm1 + k_n) + 2)) • y_nm1 -
        (β_n * (-(2 * k_nm2) / (k_nm2 + k_nm1) - 2)) • y_n +
        (1 - (2 * β_n * k_nm1) / (k_nm1 + k_n)) • y_np1 := by
  rw [postFilter_def, discreteCurvature_def, discreteCurvature_def]
  simp only [smul_add, smul_sub, smul_smul]
  have h1 : k_n + k_nm1 = k_nm1 + k_n := add_comm k_n k_nm1
  have h2 : k_nm1 + k_nm2 = k_nm2 + k_nm1 := add_comm k_nm1 k_nm2
  rw [h1, h2,
    show β_n * ((2 * k_nm1) / (k_nm1 + k_n)) = (2 * β_n * k_nm1) / (k_nm1 + k_n) by ring,
    show β_n * ((2 * k_nm1) / (k_nm2 + k_nm1)) = (2 * β_n * k_nm1) / (k_nm2 + k_nm1) by ring,
    show β_n * ((2 * k_n) / (k_nm1 + k_n)) =
      β_n * ((2 * k_n) / (k_nm1 + k_n) + 2) - 2 * β_n by ring,
    show β_n * ((2 * k_nm2) / (k_nm2 + k_nm1)) =
      -(β_n * (-(2 * k_nm2) / (k_nm2 + k_nm1) - 2)) - 2 * β_n by ring]
  module

/-- Constant-step reduction of `postFilter β_n k k k` for `k ≠ 0`. -/
theorem postFilter_const_step (β_n : ℝ) {k : ℝ} (hk : k ≠ 0) (y_nm2 y_nm1 y_n y_np1 : E) :
    postFilter β_n k k k y_nm2 y_nm1 y_n y_np1 =
      y_np1 - β_n • (y_np1 - (3 : ℝ) • y_n + (3 : ℝ) • y_nm1 - y_nm2) := by
  rw [postFilter_def, discreteCurvature_sub_const_step hk]

/-- Constant-step reduction of `postFilter (5 / 11) k k k` for `k ≠ 0`. -/
theorem postFilter_five_elevenths_const_step {k : ℝ} (hk : k ≠ 0)
    (y_nm2 y_nm1 y_n y_np1 : E) :
    postFilter (5 / 11) k k k y_nm2 y_nm1 y_n y_np1 =
      y_np1 - (5 / 11 : ℝ) • (y_np1 - (3 : ℝ) • y_n + (3 : ℝ) • y_nm1 - y_nm2) :=
  postFilter_const_step (5 / 11) hk y_nm2 y_nm1 y_n y_np1

end Algebraic

section BanachSolve
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma contractingWith_ieMap {f : ℝ → E → E} {t_np1 k_n : ℝ} {L : NNReal}
    (hf : LipschitzWith L (f t_np1)) (hk : |k_n| * (L : ℝ) < 1) (y_tilde : E) :
    ContractingWith ⟨|k_n| * (L : ℝ), by positivity⟩ (fun z : E ↦ y_tilde + k_n • f t_np1 z) := by
  refine ⟨by exact_mod_cast hk, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs]
  have hfz : ‖f t_np1 z₁ - f t_np1 z₂‖ ≤ (L : ℝ) * ‖z₁ - z₂‖ := by
    simpa [dist_eq_norm] using hf.dist_le_mul z₁ z₂
  calc |k_n| * ‖f t_np1 z₁ - f t_np1 z₂‖
      ≤ |k_n| * ((L : ℝ) * ‖z₁ - z₂‖) := mul_le_mul_of_nonneg_left hfz (abs_nonneg k_n)
    _ = (⟨|k_n| * (L : ℝ), by positivity⟩ : NNReal) * ‖z₁ - z₂‖ := by
        change _ = (|k_n| * (L : ℝ)) * _; ring

/-- Banach-contraction solvability of the implicit Euler step equation on a Banach space `E`
when `f t_np1` is `L`-Lipschitz and `|k_n| * L < 1`. -/
theorem existsUnique_isImplicitEulerStep [CompleteSpace E]
    {f : ℝ → E → E} {t_np1 k_n : ℝ} {L : NNReal}
    (hf : LipschitzWith L (f t_np1)) (hk : |k_n| * (L : ℝ) < 1) :
    ∀ y_tilde : E, ∃! y_np1 : E, IsImplicitEulerStep f t_np1 k_n y_tilde y_np1 := by
  intro y_tilde
  have hcontr := contractingWith_ieMap hf hk y_tilde
  have heq (z : E) : IsImplicitEulerStep f t_np1 k_n y_tilde z ↔
      (y_tilde + k_n • f t_np1 z = z) := by
    rw [isImplicitEulerStep_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · nth_rw 1 [← h]; abel
    · nth_rw 1 [← h]; abel
  refine ⟨hcontr.fixedPoint _, (heq _).mpr hcontr.fixedPoint_isFixedPt, fun z hz ↦ ?_⟩
  exact hcontr.fixedPoint_unique ((heq z).mp hz)

/-- Unique implicit Euler step solution selected by Banach's contraction mapping theorem. -/
noncomputable def implicitEulerSolve [CompleteSpace E]
    (f : ℝ → E → E) (t_np1 k_n : ℝ) {L : NNReal}
    (hf : LipschitzWith L (f t_np1)) (hk : |k_n| * (L : ℝ) < 1) (y_tilde : E) : E :=
  Classical.choose (existsUnique_isImplicitEulerStep hf hk y_tilde).exists

/-- Definitional unfolding of `implicitEulerSolve`. -/
lemma implicitEulerSolve_def [CompleteSpace E]
    (f : ℝ → E → E) (t_np1 k_n : ℝ) {L : NNReal}
    (hf : LipschitzWith L (f t_np1)) (hk : |k_n| * (L : ℝ) < 1) (y_tilde : E) :
    implicitEulerSolve f t_np1 k_n hf hk y_tilde =
      Classical.choose (existsUnique_isImplicitEulerStep hf hk y_tilde).exists := rfl

/-- The implicit Euler solver `implicitEulerSolve` satisfies `IsImplicitEulerStep`. -/
theorem implicitEulerSolve_spec [CompleteSpace E]
    (f : ℝ → E → E) (t_np1 k_n : ℝ) {L : NNReal}
    (hf : LipschitzWith L (f t_np1)) (hk : |k_n| * (L : ℝ) < 1) (y_tilde : E) :
    IsImplicitEulerStep f t_np1 k_n y_tilde (implicitEulerSolve f t_np1 k_n hf hk y_tilde) :=
  Classical.choose_spec (existsUnique_isImplicitEulerStep hf hk y_tilde).exists

/-- Any solution of `IsImplicitEulerStep` coincides with `implicitEulerSolve`. -/
theorem eq_implicitEulerSolve_of_isImplicitEulerStep [CompleteSpace E]
    {f : ℝ → E → E} {t_np1 k_n : ℝ} {L : NNReal}
    (hf : LipschitzWith L (f t_np1)) (hk : |k_n| * (L : ℝ) < 1)
    {y_tilde y_np1 : E} (hy : IsImplicitEulerStep f t_np1 k_n y_tilde y_np1) :
    y_np1 = implicitEulerSolve f t_np1 k_n hf hk y_tilde :=
  (existsUnique_isImplicitEulerStep hf hk y_tilde).unique hy
    (implicitEulerSolve_spec f t_np1 k_n hf hk y_tilde)

/-- Nonlinear stability and residual-perturbation bound for `IsImplicitEulerStep`:
`‖y_{n+1} - z‖ ≤ (1 - |k_n| * L)⁻¹ * ‖z - ỹ_n - k_n • f(t_{n+1}, z)‖`. -/
theorem norm_sub_of_isImplicitEulerStep
    {f : ℝ → E → E} {t_np1 k_n : ℝ} {L : NNReal}
    (hf : LipschitzWith L (f t_np1)) (hk : |k_n| * (L : ℝ) < 1)
    {y_tilde y_np1 : E} (hy : IsImplicitEulerStep f t_np1 k_n y_tilde y_np1) (z : E) :
    ‖y_np1 - z‖ ≤ (1 - |k_n| * (L : ℝ))⁻¹ * ‖z - y_tilde - k_n • f t_np1 z‖ := by
  have hy_eq : y_np1 - y_tilde = k_n • f t_np1 y_np1 := isImplicitEulerStep_iff.mp hy
  have hsplit : y_np1 - z =
      k_n • (f t_np1 y_np1 - f t_np1 z) - (z - y_tilde - k_n • f t_np1 z) := by
    rw [smul_sub, ← hy_eq]; abel
  have htri : ‖y_np1 - z‖ ≤
      |k_n| * (L : ℝ) * ‖y_np1 - z‖ + ‖z - y_tilde - k_n • f t_np1 z‖ := by
    calc ‖y_np1 - z‖
        ≤ ‖k_n • (f t_np1 y_np1 - f t_np1 z)‖ + ‖z - y_tilde - k_n • f t_np1 z‖ := by
            rw [hsplit]; exact norm_sub_le _ _
      _ = |k_n| * ‖f t_np1 y_np1 - f t_np1 z‖ + ‖z - y_tilde - k_n • f t_np1 z‖ := by
            rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |k_n| * ((L : ℝ) * ‖y_np1 - z‖) + ‖z - y_tilde - k_n • f t_np1 z‖ := by
            gcongr; simpa [dist_eq_norm] using hf.dist_le_mul y_np1 z
      _ = |k_n| * (L : ℝ) * ‖y_np1 - z‖ + ‖z - y_tilde - k_n • f t_np1 z‖ := by ring
  have hpos : 0 < 1 - |k_n| * (L : ℝ) := sub_pos.mpr hk
  have hmul : (1 - |k_n| * (L : ℝ)) * ‖y_np1 - z‖ ≤ ‖z - y_tilde - k_n • f t_np1 z‖ := by
    linarith
  calc ‖y_np1 - z‖
      = (1 - |k_n| * (L : ℝ))⁻¹ * ((1 - |k_n| * (L : ℝ)) * ‖y_np1 - z‖) := by
          rw [inv_mul_cancel_left₀ hpos.ne']
    _ ≤ (1 - |k_n| * (L : ℝ))⁻¹ * ‖z - y_tilde - k_n • f t_np1 z‖ :=
          mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hpos.le)

end BanachSolve

section ErrorEstimator

/-- Embedded error estimator `EST = ‖y^{3rd}_{n+1} - y^{2nd}_{n+1}‖`. -/
def errorEstimator {E : Type*} [SeminormedAddCommGroup E] (y_2nd y_3rd : E) : ℝ :=
  ‖y_3rd - y_2nd‖

/-- Definitional unfolding of `errorEstimator`. -/
lemma errorEstimator_def {E : Type*} [SeminormedAddCommGroup E] (y_2nd y_3rd : E) :
    errorEstimator y_2nd y_3rd = ‖y_3rd - y_2nd‖ := rfl

/-- The embedded error estimator vanishes when `y_2nd = y_3rd`. -/
@[simp, grind =] lemma errorEstimator_self {E : Type*} [SeminormedAddCommGroup E] (a : E) :
    errorEstimator a a = 0 := by
  simp [errorEstimator_def]

/-- Nonnegativity of the embedded error estimator. -/
lemma errorEstimator_nonneg {E : Type*} [SeminormedAddCommGroup E] (y_2nd y_3rd : E) :
    0 ≤ errorEstimator y_2nd y_3rd :=
  norm_nonneg _

/-- Symmetry of the embedded error estimator. -/
lemma errorEstimator_symm {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    errorEstimator a b = errorEstimator b a := by
  simpa [errorEstimator_def] using norm_sub_rev b a

/-- Scalar identity `errorEstimator a b = |b - a|` on `ℝ`. -/
lemma errorEstimator_real_eq_abs (a b : ℝ) : errorEstimator a b = |b - a| := by
  simp [errorEstimator_def, Real.norm_eq_abs]

/-- Exact formula for `errorEstimator` applied to `postFilter`:
`errorEstimator y_{n+1} (postFilter β_n ... y_{n+1}) = |β_n| * ‖κ_n - κ_{n-1}‖`. -/
theorem errorEstimator_postFilter_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β_n k_nm2 k_nm1 k_n : ℝ) (y_nm2 y_nm1 y_n y_np1 : E) :
    errorEstimator y_np1 (postFilter β_n k_nm2 k_nm1 k_n y_nm2 y_nm1 y_n y_np1) =
      |β_n| * ‖discreteCurvature k_nm1 k_n y_nm1 y_n y_np1 -
        discreteCurvature k_nm2 k_nm1 y_nm2 y_nm1 y_n‖ := by
  rw [errorEstimator_def, postFilter_def, sub_sub_cancel_left, norm_neg, norm_smul,
    Real.norm_eq_abs]

end ErrorEstimator

end FilteredOperators

/-! ### Constant-Step `IE-Pre-2` and `IE-Pre-Post-3` on `LinearMultistep 3` -/

section ConstantStepMultistep

private lemma aeval_fin3_poly (c : Fin 4 → ℝ) (ζ : ℂ) :
    aeval ζ (∑ j : Fin 4, C (c j) * X ^ (j : ℕ)) =
      (c 0 : ℂ) + (c 1 : ℂ) * ζ + (c 2 : ℂ) * ζ ^ 2 + (c 3 : ℂ) * ζ ^ 3 := by
  rw [Fin.sum_univ_four, map_add, map_add, map_add]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl, pow_zero, mul_one, pow_one,
    map_mul, map_pow, aeval_C, aeval_X, Complex.coe_algebraMap]

private lemma aeval_fin3_poly_deriv (c : Fin 4 → ℝ) (ζ : ℂ) :
    aeval ζ (∑ j : Fin 4, C (c j) * X ^ (j : ℕ)).derivative =
      (c 1 : ℂ) + 2 * (c 2 : ℂ) * ζ + 3 * (c 3 : ℂ) * ζ ^ 2 := by
  rw [Fin.sum_univ_four, derivative_add, derivative_add, derivative_add]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl, pow_zero, mul_one, pow_one,
    derivative_C, derivative_C_mul_X, derivative_C_mul_X_pow, Nat.cast_ofNat,
    zero_add, map_add, map_mul, map_pow, aeval_C, aeval_X, Complex.coe_algebraMap]
  push_cast
  ring

private lemma fin3_succ_sum {M : Type*} [AddCommMonoid M] (g : Fin (3 + 1) → M) :
    (∑ j : Fin (3 + 1), g j) = g 0 + g 1 + g 2 + g 3 :=
  Fin.sum_univ_four g

/-- Constant-step second-order pre-filtered Implicit Euler method `IE-Pre-2` on `LinearMultistep 3`.
-/
noncomputable def iePre2 : LinearMultistep 3 :=
  ⟨![1 / 2, -1, -1 / 2, 1], ![0, 0, 0, 1]⟩

/-- Definitional unfolding of `iePre2`. -/
lemma iePre2_def :
    iePre2 = ⟨![1 / 2, -1, -1 / 2, 1], ![0, 0, 0, 1]⟩ := rfl

private lemma aeval_rhoPoly_iePre2 (ζ : ℂ) :
    aeval ζ iePre2.rhoPoly = (ζ - 1) * (ζ + 1) * (ζ - 1 / 2) := by
  rw [LinearMultistep.rhoPoly_def, aeval_fin3_poly]
  simp only [iePre2_def, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  push_cast
  ring

private lemma aeval_sigmaPoly_iePre2 (ζ : ℂ) :
    aeval ζ iePre2.sigmaPoly = ζ ^ 3 := by
  rw [LinearMultistep.sigmaPoly_def, aeval_fin3_poly]
  simp only [iePre2_def, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  push_cast
  ring

private lemma aeval_rhoPoly_deriv_iePre2 (ζ : ℂ) :
    aeval ζ iePre2.rhoPoly.derivative = 3 * ζ ^ 2 - ζ - 1 := by
  rw [LinearMultistep.rhoPoly_def, aeval_fin3_poly_deriv]
  simp only [iePre2_def, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  push_cast
  ring

/-- Constant-step defect identity identifying `iePre2.multistepDefect y y' t k` with the
pre-filtered Implicit Euler residual for `k ≠ 0`. -/
theorem multistepDefect_iePre2_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (y y' : ℝ → E) (t : ℝ) {k : ℝ} (hk : k ≠ 0) :
    iePre2.multistepDefect y y' t k =
      (y (t + 3 * k) - preFilter 1 k k (y t) (y (t + k)) (y (t + 2 * k))) -
        k • y' (t + 3 * k) := by
  rw [LinearMultistep.multistepDefect_apply, fin3_succ_sum, preFilter_one_const_step hk]
  simp only [iePre2_def, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin (3 + 1)) : ℕ) = 3 from rfl,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, add_zero, one_mul,
    mul_zero, zero_smul, sub_zero]
  module

/-- `iePre2` is normalized (`α_3 = 1`). -/
lemma isNormalized_iePre2 : iePre2.IsNormalized := by
  rw [LinearMultistep.isNormalized_iff, iePre2_def]
  rfl

/-- `iePre2` is consistent of order `2`. -/
theorem isConsistentOfOrder_iePre2 : iePre2.IsConsistentOfOrder 2 := by
  rw [LinearMultistep.isConsistentOfOrder_iff]
  intro q hq
  interval_cases q
  · rw [LinearMultistep.errorConstant_zero, Fin.sum_univ_four, iePre2_def]
    norm_num
  · rw [LinearMultistep.errorConstant_succ, Fin.sum_univ_four, iePre2_def]
    simp [Nat.factorial]
    norm_num
  · rw [LinearMultistep.errorConstant_succ, Fin.sum_univ_four, iePre2_def]
    simp [Nat.factorial]
    norm_num

/-- Third error constant of `iePre2` is `C_3 = -5 / 6`. -/
theorem errorConstant_three_iePre2 : iePre2.errorConstant 3 = -5 / 6 := by
  rw [LinearMultistep.errorConstant_succ, Fin.sum_univ_four, iePre2_def]
  simp [Nat.factorial]
  norm_num

/-- `iePre2` is not consistent of order `3` (since `C_3 = -5 / 6 ≠ 0`). -/
theorem not_isConsistentOfOrder_three_iePre2 : ¬ iePre2.IsConsistentOfOrder 3 := by
  intro h
  have h3 := LinearMultistep.isConsistentOfOrder_iff.mp h 3 le_rfl
  rw [errorConstant_three_iePre2] at h3
  norm_num at h3

/-- First generating polynomial `ρ` of `iePre2` satisfies the Dahlquist root condition. -/
theorem satisfiesDahlquistRootCondition_iePre2 :
    LinearMultistep.SatisfiesDahlquistRootCondition iePre2.rhoPoly := by
  rw [LinearMultistep.satisfiesDahlquistRootCondition_iff]
  intro ζ hζ
  rw [aeval_rhoPoly_iePre2] at hζ
  rcases mul_eq_zero.mp hζ with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · rcases sub_eq_zero.mp h1 with rfl
      refine ⟨by simp, fun _ hd ↦ ?_⟩
      rw [aeval_rhoPoly_deriv_iePre2] at hd
      have hre := congr_arg Complex.re hd
      norm_num at hre
    · have hζeq : ζ = -1 := eq_neg_of_add_eq_zero_left h2
      subst hζeq
      refine ⟨by simp, fun _ hd ↦ ?_⟩
      rw [aeval_rhoPoly_deriv_iePre2] at hd
      have hre := congr_arg Complex.re hd
      norm_num at hre
  · rcases sub_eq_zero.mp h3 with rfl
    exact ⟨by norm_num, fun h1 ↦ by norm_num at h1⟩

/-- `iePre2` is zero-stable. -/
theorem isZeroStable_iePre2 : iePre2.IsZeroStable :=
  (LinearMultistep.isZeroStable_iff_satisfiesDahlquistRootCondition (by decide)
    isNormalized_iePre2).mpr satisfiesDahlquistRootCondition_iePre2

/-- `iePre2` is multistep `A`-stable on `{Re q < 0}`. -/
theorem isMultistepAStable_iePre2 : iePre2.IsMultistepAStable := by
  rw [LinearMultistep.isMultistepAStable_iff]
  intro q hq
  refine ⟨fun h0 ↦ ?_, fun ζ hζ ↦ ?_⟩
  · have hre := congr_arg Complex.re h0
    rw [show (Fin.last 3 : Fin 4) = 3 from rfl] at hre
    simp only [iePre2_def, Fin.isValue, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hre
    linarith
  · by_contra! hge1
    have hζ_ne : ζ ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at hge1
      linarith
    rw [LinearMultistep.eval_stabilityPoly, aeval_rhoPoly_iePre2, aeval_sigmaPoly_iePre2] at hζ
    let w : ℂ := ζ⁻¹
    have hw_norm : ‖w‖ ≤ 1 := by
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ hge1
    have hw_sq : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
      have hns : Complex.normSq w ≤ 1 := by
        rw [Complex.normSq_eq_norm_sq]
        nlinarith [norm_nonneg w]
      simpa [Complex.normSq_apply, sq] using hns
    have hq_eq : q = (1 / 2 : ℂ) * (1 - w ^ 2) * (2 - w) := by
      have hζ_pow3 : ζ ^ 3 ≠ 0 := pow_ne_zero 3 hζ_ne
      apply mul_right_cancel₀ hζ_pow3
      have hzw : ζ * w = 1 := mul_inv_cancel₀ hζ_ne
      have hsub : q * ζ ^ 3 = (ζ - 1) * (ζ + 1) * (ζ - 1 / 2) := by
        linear_combination -hζ
      rw [hsub]
      exact (calc (1 / 2 : ℂ) * (1 - w ^ 2) * (2 - w) * ζ ^ 3
          = (1 / 2 : ℂ) * (ζ ^ 2 - (ζ * w) ^ 2) * (2 * ζ - ζ * w) := by ring
        _ = (ζ - 1) * (ζ + 1) * (ζ - 1 / 2) := by rw [hzw]; ring).symm
    have hre_eq : 2 * q.re = (1 - w.re ^ 2) * (2 - w.re) + w.im ^ 2 * (2 - 3 * w.re) := by
      have h2q := congr_arg Complex.re (congrArg (fun z : ℂ ↦ 2 * z) hq_eq)
      simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, pow_two] at h2q
      norm_num at h2q
      linarith
    have hw_re_le1 : w.re ≤ 1 := by nlinarith [sq_nonneg w.im]
    have hw_re_sq_le1 : w.re ^ 2 ≤ 1 := by nlinarith [sq_nonneg w.im]
    have hnonneg : 0 ≤ 2 * q.re := by
      rw [hre_eq]
      by_cases hcond : 0 ≤ 2 - 3 * w.re
      · exact add_nonneg (mul_nonneg (by linarith) (by linarith))
          (mul_nonneg (sq_nonneg w.im) hcond)
      · have hneg : 2 - 3 * w.re < 0 := lt_of_not_ge hcond
        have him_bound : (1 - w.re ^ 2) * (2 - 3 * w.re) ≤ w.im ^ 2 * (2 - 3 * w.re) :=
          mul_le_mul_of_nonpos_right (by linarith) hneg.le
        have hsum_bound : (1 - w.re ^ 2) * (4 - 4 * w.re) ≤
            (1 - w.re ^ 2) * (2 - w.re) + w.im ^ 2 * (2 - 3 * w.re) := by
          linarith
        exact le_trans (mul_nonneg (by linarith) (by linarith)) hsum_bound
    linarith

private lemma norm_iePre2_poly_le (ζ : ℂ) :
    ‖ζ ^ 3 - (1 / 2 : ℂ) * ζ ^ 2 - ζ + 1 / 2‖ ≤
      ‖ζ‖ ^ 3 + (1 / 2 : ℝ) * ‖ζ‖ ^ 2 + ‖ζ‖ + 1 / 2 := by
  calc ‖ζ ^ 3 - (1 / 2 : ℂ) * ζ ^ 2 - ζ + 1 / 2‖
      ≤ ‖ζ ^ 3 - (1 / 2 : ℂ) * ζ ^ 2 - ζ‖ + ‖(1 / 2 : ℂ)‖ := norm_add_le _ _
    _ ≤ (‖ζ ^ 3 - (1 / 2 : ℂ) * ζ ^ 2‖ + ‖ζ‖) + ‖(1 / 2 : ℂ)‖ := by
        gcongr; exact norm_sub_le _ _
    _ ≤ ((‖ζ ^ 3‖ + ‖(1 / 2 : ℂ) * ζ ^ 2‖) + ‖ζ‖) + ‖(1 / 2 : ℂ)‖ := by
        gcongr; exact norm_sub_le _ _
    _ = ‖ζ‖ ^ 3 + (1 / 2 : ℝ) * ‖ζ‖ ^ 2 + ‖ζ‖ + 1 / 2 := by
        rw [norm_pow, norm_mul, norm_pow]; norm_num

/-- Stiff damping at infinity for `iePre2`: for every `ε > 0`, there exists `R > 0` such that
every root `ζ` of `iePre2.stabilityPoly q` with `R ≤ ‖q‖` satisfies `‖ζ‖ < ε`. -/
theorem iePre2_stabilityPoly_root_lt_of_norm_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ R > 0, ∀ q : ℂ, R ≤ ‖q‖ → ∀ ζ : ℂ,
      (iePre2.stabilityPoly q).eval ζ = 0 → ‖ζ‖ < ε := by
  refine ⟨max 4 (4 / ε ^ 3), lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun q hq ζ hζ ↦ ?_⟩
  rw [LinearMultistep.eval_stabilityPoly, aeval_rhoPoly_iePre2, aeval_sigmaPoly_iePre2] at hζ
  have hq_ge4 : 4 ≤ ‖q‖ := le_trans (le_max_left _ _) hq
  have hq_ge_eps : 4 / ε ^ 3 ≤ ‖q‖ := le_trans (le_max_right _ _) hq
  have hq_eq : q * ζ ^ 3 = ζ ^ 3 - (1 / 2 : ℂ) * ζ ^ 2 - ζ + 1 / 2 := by
    linear_combination -hζ
  have hq_norm : ‖q‖ * ‖ζ‖ ^ 3 = ‖ζ ^ 3 - (1 / 2 : ℂ) * ζ ^ 2 - ζ + 1 / 2‖ := by
    rw [← norm_pow, ← norm_mul, hq_eq]
  have hζ_lt1 : ‖ζ‖ < 1 := by
    by_contra! hge1
    have hle1 : 1 ≤ ‖ζ‖ ^ 3 := one_le_pow₀ hge1
    have hle2 : ‖ζ‖ ≤ ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
    have hle3 : ‖ζ‖ ^ 2 ≤ ‖ζ‖ ^ 3 := by nlinarith [norm_nonneg ζ]
    have htri : ‖ζ ^ 3 - (1 / 2 : ℂ) * ζ ^ 2 - ζ + 1 / 2‖ ≤ 3 * ‖ζ‖ ^ 3 :=
      (norm_iePre2_poly_le ζ).trans (by linarith)
    have h4 : 4 * ‖ζ‖ ^ 3 ≤ ‖q‖ * ‖ζ‖ ^ 3 :=
      mul_le_mul_of_nonneg_right hq_ge4 (pow_nonneg (norm_nonneg ζ) 3)
    linarith
  have hbound3 : ‖q‖ * ‖ζ‖ ^ 3 ≤ 3 := by
    rw [hq_norm]
    have h1 : ‖ζ‖ ≤ 1 := hζ_lt1.le
    have h2 : ‖ζ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ζ]
    have h3 : ‖ζ‖ ^ 3 ≤ 1 := by nlinarith [norm_nonneg ζ]
    exact (norm_iePre2_poly_le ζ).trans (by linarith)
  have hq_pos : 0 < ‖q‖ := by linarith
  have hε3_pos : 0 < ε ^ 3 := pow_pos hε 3
  have h4_le : 4 ≤ ‖q‖ * ε ^ 3 := (div_le_iff₀ hε3_pos).mp hq_ge_eps
  have hpow_lt : ‖ζ‖ ^ 3 < ε ^ 3 := by
    nlinarith
  by_contra! hε_le
  have hpow_ge : ε ^ 3 ≤ ‖ζ‖ ^ 3 := pow_le_pow_left₀ hε.le hε_le 3
  linarith

/-- `iePre2` is `L`-stable: it is multistep `A`-stable and every root `ζ` of
`iePre2.stabilityPoly q` shrinks to `0` as `‖q‖ → ∞`. -/
theorem isLStable_iePre2 :
    iePre2.IsMultistepAStable ∧
      ∀ ε > 0, ∃ R > 0, ∀ q : ℂ, R ≤ ‖q‖ → ∀ ζ : ℂ,
        (iePre2.stabilityPoly q).eval ζ = 0 → ‖ζ‖ < ε :=
  ⟨isMultistepAStable_iePre2, fun _ hε ↦ iePre2_stabilityPoly_root_lt_of_norm_ge hε⟩

/-- Constant-step third-order pre-and-post-filtered Implicit Euler method `IE-Pre-Post-3` on
`LinearMultistep 3`. -/
noncomputable def iePrePost3 : LinearMultistep 3 :=
  ⟨![-2 / 11, 9 / 11, -18 / 11, 1], ![-5 / 11, 15 / 11, -15 / 11, 1]⟩

/-- Definitional unfolding of `iePrePost3`. -/
lemma iePrePost3_def :
    iePrePost3 = ⟨![-2 / 11, 9 / 11, -18 / 11, 1], ![-5 / 11, 15 / 11, -15 / 11, 1]⟩ := rfl

private lemma aeval_rhoPoly_iePrePost3 (ζ : ℂ) :
    aeval ζ iePrePost3.rhoPoly = (1 / 11 : ℂ) * (ζ - 1) * (11 * ζ ^ 2 - 7 * ζ + 2) := by
  rw [LinearMultistep.rhoPoly_def, aeval_fin3_poly]
  simp only [iePrePost3_def, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  push_cast
  ring

private lemma aeval_sigmaPoly_iePrePost3 (ζ : ℂ) :
    aeval ζ iePrePost3.sigmaPoly =
      ζ ^ 3 - (15 / 11 : ℂ) * ζ ^ 2 + (15 / 11 : ℂ) * ζ - 5 / 11 := by
  rw [LinearMultistep.sigmaPoly_def, aeval_fin3_poly]
  simp only [iePrePost3_def, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  push_cast
  ring

private lemma aeval_rhoPoly_deriv_iePrePost3 (ζ : ℂ) :
    aeval ζ iePrePost3.rhoPoly.derivative = 3 * ζ ^ 2 - (36 / 11 : ℂ) * ζ + 9 / 11 := by
  rw [LinearMultistep.rhoPoly_def, aeval_fin3_poly_deriv]
  simp only [iePrePost3_def, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  push_cast
  ring

/-- `iePrePost3` is normalized (`α_3 = 1`). -/
lemma isNormalized_iePrePost3 : iePrePost3.IsNormalized := by
  rw [LinearMultistep.isNormalized_iff, iePrePost3_def]
  rfl

/-- `iePrePost3` is consistent of order `3`. -/
theorem isConsistentOfOrder_iePrePost3 : iePrePost3.IsConsistentOfOrder 3 := by
  rw [LinearMultistep.isConsistentOfOrder_iff]
  intro q hq
  interval_cases q
  · rw [LinearMultistep.errorConstant_zero, Fin.sum_univ_four, iePrePost3_def]
    norm_num
  · rw [LinearMultistep.errorConstant_succ, Fin.sum_univ_four, iePrePost3_def]
    simp [Nat.factorial]
    norm_num
  · rw [LinearMultistep.errorConstant_succ, Fin.sum_univ_four, iePrePost3_def]
    simp [Nat.factorial]
    norm_num
  · rw [LinearMultistep.errorConstant_succ, Fin.sum_univ_four, iePrePost3_def]
    simp [Nat.factorial]
    norm_num

/-- Fourth error constant of `iePrePost3` is `C_4 = -13 / 22`. -/
theorem errorConstant_four_iePrePost3 : iePrePost3.errorConstant 4 = -13 / 22 := by
  rw [LinearMultistep.errorConstant_succ, Fin.sum_univ_four, iePrePost3_def]
  simp [Nat.factorial]
  norm_num

/-- `iePrePost3` is not consistent of order `4` (since `C_4 = -13 / 22 ≠ 0`). -/
theorem not_isConsistentOfOrder_four_iePrePost3 : ¬ iePrePost3.IsConsistentOfOrder 4 := by
  intro h
  have h4 := LinearMultistep.isConsistentOfOrder_iff.mp h 4 le_rfl
  rw [errorConstant_four_iePrePost3] at h4
  norm_num at h4

/-- First generating polynomial `ρ` of `iePrePost3` satisfies the Dahlquist root condition. -/
theorem satisfiesDahlquistRootCondition_iePrePost3 :
    LinearMultistep.SatisfiesDahlquistRootCondition iePrePost3.rhoPoly := by
  rw [LinearMultistep.satisfiesDahlquistRootCondition_iff]
  intro ζ hζ
  rw [aeval_rhoPoly_iePrePost3] at hζ
  rcases mul_eq_zero.mp hζ with h1 | hquad
  · rcases mul_eq_zero.mp h1 with hc | hlin
    · exfalso
      have hre := congr_arg Complex.re hc
      norm_num at hre
    · rcases sub_eq_zero.mp hlin with rfl
      refine ⟨by simp, fun _ hd ↦ ?_⟩
      rw [aeval_rhoPoly_deriv_iePrePost3] at hd
      have hre := congr_arg Complex.re hd
      norm_num at hre
  · have hlt1 : ‖ζ‖ < 1 := by
      have hre := congr_arg Complex.re hquad
      have him := congr_arg Complex.im hquad
      simp only [pow_two, Complex.add_re, Complex.sub_re, Complex.mul_re,
        Complex.add_im, Complex.sub_im, Complex.mul_im] at hre him
      norm_num at hre him
      have hre_val : ζ.re = 7 / 22 := by
        by_cases him0 : ζ.im = 0
        · exfalso
          rw [him0, mul_zero, sub_zero] at hre
          nlinarith [sq_nonneg (11 * ζ.re - 7 / 2)]
        · have hre0 : 22 * ζ.re - 7 = 0 :=
            (mul_eq_zero.mp (by linarith : ζ.im * (22 * ζ.re - 7) = 0)).resolve_left him0
          linarith
      have hsq_eq : ζ.re ^ 2 + ζ.im ^ 2 = 2 / 11 := by
        rw [hre_val] at hre ⊢
        linarith
      have hnorm_le : ‖ζ‖ ≤ 1 / 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2), Complex.norm_def]
        exact Real.sqrt_le_sqrt (by simpa [Complex.normSq_apply, sq] using
          (by linarith : ζ.re ^ 2 + ζ.im ^ 2 ≤ (1 / 2) ^ 2))
      linarith
    exact ⟨hlt1.le, fun h1 ↦ absurd h1 hlt1.ne⟩

/-- `iePrePost3` is zero-stable. -/
theorem isZeroStable_iePrePost3 : iePrePost3.IsZeroStable :=
  (LinearMultistep.isZeroStable_iff_satisfiesDahlquistRootCondition (by decide)
    isNormalized_iePrePost3).mpr satisfiesDahlquistRootCondition_iePrePost3

/-- Unit-circle instability witness for `iePrePost3` at `ζ = 3/5 + (4/5) i` and
`q = -4/5 + (12/5) i`, satisfying `Re q < 0`, `‖ζ‖ = 1`, `π(ζ; q) = 0`, and
`|Im q| / (-Re q) = 3` (illustrating the `A(α)` boundary ray near `71.5°`). -/
theorem iePrePost3_boundary_witness :
    let ζ : ℂ := 3 / 5 + (4 / 5 : ℂ) * Complex.I
    let q : ℂ := -4 / 5 + (12 / 5 : ℂ) * Complex.I
    q.re < 0 ∧ ‖ζ‖ = 1 ∧ (iePrePost3.stabilityPoly q).eval ζ = 0 ∧ |q.im| / (-q.re) = 3 := by
  intro ζ q
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [q]; norm_num
  · rw [← Real.sqrt_one, Complex.norm_def]
    congr 1
    simp [ζ, Complex.normSq_apply]
    norm_num
  · rw [LinearMultistep.eval_stabilityPoly, aeval_rhoPoly_iePrePost3, aeval_sigmaPoly_iePrePost3]
    apply Complex.ext <;> simp [ζ, q, pow_succ] <;> norm_num
  · simp [q]; norm_num

/-- `iePrePost3` loses multistep `A`-stability after adding the post-filter step. -/
theorem not_isMultistepAStable_iePrePost3 : ¬ iePrePost3.IsMultistepAStable := by
  rw [LinearMultistep.isMultistepAStable_iff]
  intro hast
  obtain ⟨hq_re, hζ_norm, hpi0, _⟩ := iePrePost3_boundary_witness
  have hlt1 := (hast (-4 / 5 + (12 / 5 : ℂ) * Complex.I) hq_re).2
    (3 / 5 + (4 / 5 : ℂ) * Complex.I) hpi0
  linarith

section StepElimination
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Algebraic inversion of the constant-step `(5 / 11)` post-filter solving for the intermediate
Implicit Euler iterate `y_star` when `k ≠ 0`. -/
theorem postFilter_five_elevenths_eq_iff {k : ℝ} (hk : k ≠ 0)
    (y_nm2 y_nm1 y_n y_star y_np1 : E) :
    postFilter (5 / 11) k k k y_nm2 y_nm1 y_n y_star = y_np1 ↔
      y_star = (11 / 6 : ℝ) • y_np1 - (5 / 2 : ℝ) • y_n +
        (5 / 2 : ℝ) • y_nm1 - (5 / 6 : ℝ) • y_nm2 := by
  rw [postFilter_five_elevenths_const_step hk]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hscaled := congrArg (fun x : E ↦ (11 / 6 : ℝ) • x) h
    simp only [smul_sub, smul_add, smul_smul] at hscaled
    rw [← hscaled]; module
  · rw [h]; module

/-- Combining the constant-step pre-filter and `(5 / 11)` post-filter yields the exact
`iePrePost3` state combination scaled by `11 / 6`. -/
theorem sub_preFilter_one_of_postFilter_five_elevenths {k : ℝ} (hk : k ≠ 0)
    {y_nm2 y_nm1 y_n y_star y_np1 : E}
    (hpost : postFilter (5 / 11) k k k y_nm2 y_nm1 y_n y_star = y_np1) :
    y_star - preFilter 1 k k y_nm2 y_nm1 y_n =
      (11 / 6 : ℝ) • (y_np1 - (18 / 11 : ℝ) • y_n + (9 / 11 : ℝ) • y_nm1 -
        (2 / 11 : ℝ) • y_nm2) := by
  rw [(postFilter_five_elevenths_eq_iff hk y_nm2 y_nm1 y_n y_star y_np1).mp hpost,
    preFilter_one_const_step hk]
  module

/-- Constant-step step-elimination formula expressing `iePrePost3.multistepDefect` via
`preFilter 1 k k` and the inverted `(5 / 11)` post-filter combinations. -/
theorem multistepDefect_iePrePost3_eq (y y' : ℝ → E) (t : ℝ) {k : ℝ} (hk : k ≠ 0) :
    iePrePost3.multistepDefect y y' t k =
      (6 / 11 : ℝ) •
        (((11 / 6 : ℝ) • y (t + 3 * k) - (5 / 2 : ℝ) • y (t + 2 * k) +
            (5 / 2 : ℝ) • y (t + k) - (5 / 6 : ℝ) • y t) -
          preFilter 1 k k (y t) (y (t + k)) (y (t + 2 * k)) -
          k • ((11 / 6 : ℝ) • y' (t + 3 * k) - (5 / 2 : ℝ) • y' (t + 2 * k) +
            (5 / 2 : ℝ) • y' (t + k) - (5 / 6 : ℝ) • y' t)) := by
  rw [LinearMultistep.multistepDefect_apply, fin3_succ_sum, preFilter_one_const_step hk]
  simp only [iePrePost3_def, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin (3 + 1)) : ℕ) = 3 from rfl,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, add_zero, one_mul]
  module

/-- Step-elimination bridge relating `preFilter 1 k k` and `postFilter (5 / 11) k k k`
to `iePrePost3.multistepDefect`. -/
theorem multistepDefect_iePrePost3_eq_of_postFilter (y y' : ℝ → E) (t : ℝ)
    {k : ℝ} (hk : k ≠ 0) {y_star dy_star : E}
    (hpost_y : postFilter (5 / 11) k k k (y t) (y (t + k)) (y (t + 2 * k)) y_star =
      y (t + 3 * k))
    (hpost_dy : postFilter (5 / 11) k k k (y' t) (y' (t + k)) (y' (t + 2 * k)) dy_star =
      y' (t + 3 * k)) :
    (11 / 6 : ℝ) • iePrePost3.multistepDefect y y' t k =
      (y_star - preFilter 1 k k (y t) (y (t + k)) (y (t + 2 * k))) - k • dy_star := by
  rw [multistepDefect_iePrePost3_eq y y' t hk,
    (postFilter_five_elevenths_eq_iff hk (y t) (y (t + k)) (y (t + 2 * k)) y_star
      (y (t + 3 * k))).mp hpost_y,
    (postFilter_five_elevenths_eq_iff hk (y' t) (y' (t + k)) (y' (t + 2 * k)) dy_star
      (y' (t + 3 * k))).mp hpost_dy,
    smul_smul, show (11 / 6 : ℝ) * (6 / 11) = 1 by norm_num, one_smul]

/-- For a linear vector field `L : E →ₗ[ℝ] E`, completing constant-step `preFilter 1 k k`,
`IsImplicitEulerStep`, and `postFilter (5 / 11) k k k` solves the `iePrePost3` linear multistep
equation. -/
theorem multistepDefect_iePrePost3_linear_eq_zero (L : E →ₗ[ℝ] E) (t_np1 : ℝ)
    {k : ℝ} (hk : k ≠ 0) {y_nm2 y_nm1 y_n y_star y_np1 : E}
    (hie : IsImplicitEulerStep (fun _ u ↦ L u) t_np1 k
      (preFilter 1 k k y_nm2 y_nm1 y_n) y_star)
    (hpost : postFilter (5 / 11) k k k y_nm2 y_nm1 y_n y_star = y_np1) :
    ∑ j : Fin 4,
        (iePrePost3.alpha j • ![y_nm2, y_nm1, y_n, y_np1] j -
          (k * iePrePost3.beta j) • L (![y_nm2, y_nm1, y_n, y_np1] j)) = 0 := by
  have hy_star := (postFilter_five_elevenths_eq_iff hk y_nm2 y_nm1 y_n y_star y_np1).mp hpost
  have hie_eq : y_star - preFilter 1 k k y_nm2 y_nm1 y_n = k • L y_star :=
    isImplicitEulerStep_iff.mp hie
  have hLy : L y_star = (11 / 6 : ℝ) • L y_np1 - (5 / 2 : ℝ) • L y_n +
      (5 / 2 : ℝ) • L y_nm1 - (5 / 6 : ℝ) • L y_nm2 := by
    rw [hy_star, map_sub, map_add, map_sub, map_smul, map_smul, map_smul, map_smul]
  have hdiff : (y_star - preFilter 1 k k y_nm2 y_nm1 y_n) - k • L y_star = 0 :=
    sub_eq_zero.mpr hie_eq
  rw [sub_preFilter_one_of_postFilter_five_elevenths hk hpost, hLy] at hdiff
  have hscaled := congrArg (fun x : E ↦ (6 / 11 : ℝ) • x) hdiff
  rw [smul_zero] at hscaled
  rw [← hscaled]
  simp only [iePrePost3_def, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  module

end StepElimination

end ConstantStepMultistep

end Papers.arxiv_2504_00405
