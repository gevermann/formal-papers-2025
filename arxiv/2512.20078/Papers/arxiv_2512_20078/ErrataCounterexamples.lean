module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, Hyunseok Lee,
   Kyo-Shin Hwang, "Degenerate Euler- Seidel Method for degenerate Bernoulli, Euler, and
   Genocchi polynomials", arXiv:2512.20078 (v1), https://arxiv.org/abs/2512.20078. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_20078.PolynomialIdentities

/-!
# Intended-Domain Non-Vacuity Witnesses and Low-Degree Table Counterexamples

This module provides:
1. Concrete non-vacuity and separation witnesses on $\mathbb{Q}$,
   $\mathbb{Q}\llbracket X \rrbracket$, and $\mathbb{R}$ at non-degenerate parameters
   $(\lambda, x) = (2, 3)$ ($\lambda \neq 0$) verifying that the definitions, generating series,
   degenerate Euler--Seidel matrix, and shift identities are jointly inhabited and nontrivial.
2. Compiling counterexamples on genuine carriers ($\mathbb{R}$ with $\lambda \neq 0$) showing
   where the printed low-degree tables in Equations `\eqref{18}`, `\eqref{21}`, `\eqref{24}`, the
   unnumbered matrix display after Theorem 3.3, and Equation `\eqref{42}` of `arXiv:2512.20078v1`
   differ from the exact polynomial values derived from the paper's definitions.

## Main declarations

- `Papers.arxiv_2512_20078.intended_domain_nonvacuity_witness`: non-degenerate witness at
  $(\lambda, x) = (2, 3)$
- `Papers.arxiv_2512_20078.erratum_eq18_beta_three_counterexample`: counterexample to the printed
  $\beta_{3,\lambda}$ formula in `\eqref{18}` at $\lambda = 2 \neq 0$
- `Papers.arxiv_2512_20078.erratum_eq21_euler_counterexample`: counterexamples to printed
  $\mathcal{E}_{3,\lambda},\dots,\mathcal{E}_{6,\lambda}$ in `\eqref{21}` at $\lambda = 1 \neq 0$
- `Papers.arxiv_2512_20078.erratum_eq24_genocchi_counterexample`: counterexamples to printed
  $\mathcal{G}_{4,\lambda},\dots,\mathcal{G}_{7,\lambda}$ in `\eqref{24}` at $\lambda = 1 \neq 0$
- `Papers.arxiv_2512_20078.erratum_thm33_matrix_two_one_counterexample`: counterexample to the
  printed $(2,1)$ entry of the degenerate Bernoulli Euler--Seidel matrix at $(\lambda, x) = (2, 1)$
- `Papers.arxiv_2512_20078.erratum_eq42_matrix_two_one_counterexample`: counterexample to the
  printed $(2,1)$ entry in `\eqref{42}` at $(\lambda, x) = (1, 1)$

## Source correspondence

Source: compiled LaTeX source in `arXiv:2512.20078v1`,
Equations `\eqref{18}`, `\eqref{21}`, `\eqref{24}`, unnumbered matrix after Theorem 3.3 (line
418), and Equation `\eqref{42}` (line 471).

## Formalization notes

See `Papers/arxiv_2512_20078/README.md` (`## Formalization Notes`) for detailed notes on each
discrepancy documented here.
-/

public section

namespace Papers.arxiv_2512_20078

open Combinatorics Finset
open scoped PowerSeries

/-- Non-degenerate intended-domain witness on $\mathbb{Q}$, $\mathbb{Q}\llbracket X \rrbracket$,
and $\mathbb{R}$ at $(\lambda, x) = (2, 3)$ ($\lambda \neq 0$): exhibits explicit nonzero values
and strict separation from the classical $\lambda = 0$ specialization across degenerate rising
factorials, degenerate Bernoulli/Euler/Genocchi polynomials, the degenerate Euler--Seidel matrix,
and the shift identities. -/
theorem intended_domain_nonvacuity_witness :
    (2 : ℚ) ≠ 0 ∧
      degenerateAscFactorial (2 : ℚ) 3 3 = 105 ∧
      degenerateAscFactorial (0 : ℚ) 3 3 = 27 ∧
      (Polynomial.degenerateEuler (2 : ℚ) 1).eval 3 = 5 / 2 ∧
      (Polynomial.degenerateEuler (2 : ℚ) 2).eval 3 = 1 ∧
      degenerateGenocchi (2 : ℚ) 3 2 = 5 ∧
      degenerateEulerSeidel (2 : ℚ) (fun k ↦ Bernoulli.degenerateBernoulli 2 3 k) 2 0 = 3 / 2 ∧
      Bernoulli.degenerateBernoulli (2 : ℚ) (3 + 1 - 2) 2 = 3 / 2 ∧
      (Polynomial.degenerateEuler (2 : ℚ) 2).eval (3 + 1 - 2) = -1 ∧
      degenerateGenocchi (2 : ℚ) (3 + 1 - 2) 2 = 3 ∧
      Real.degenerateExp 2 (1 - 2) (1 / 4 : ℝ) = (3 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hasc2 : degenerateAscFactorial (2 : ℚ) 3 3 = 105 := by
    norm_num [degenerateAscFactorial_def, Finset.prod_range_succ]
  have hasc0 : degenerateAscFactorial (0 : ℚ) 3 3 = 27 := by norm_num
  have he1 : (Polynomial.degenerateEuler (2 : ℚ) 1).eval 3 = 5 / 2 := by
    rw [eval_degenerateEuler_eq_sum_choose]
    simp [Finset.sum_range_succ, Bernoulli.degenerateEulerNumber_one]
    norm_num
  have he2 : (Polynomial.degenerateEuler (2 : ℚ) 2).eval 3 = 1 := by
    rw [eval_degenerateEuler_eq_sum_choose]
    simp [Finset.sum_range_succ, Bernoulli.degenerateEulerNumber_one,
      Bernoulli.degenerateEulerNumber_two, degenerateDescFactorial_two]
    norm_num
  have hg2 : degenerateGenocchi (2 : ℚ) 3 2 = 5 := by
    rw [degenerateGenocchi_succ_eq_mul_degenerateEuler, he1]
    norm_num
  have hes20 :
      degenerateEulerSeidel (2 : ℚ) (fun k ↦ Bernoulli.degenerateBernoulli 2 3 k) 2 0 = 3 / 2 := by
    rw [degenerateEulerSeidel_degenerateBernoulli_eq_add,
      Bernoulli.degenerateBernoulli_eq_sum_choose]
    simp [Finset.sum_range_succ, Bernoulli.degenerateBernoulliNum_one,
      Bernoulli.degenerateBernoulliNum_two, degenerateDescFactorial_two]
    norm_num
  have hb_shift : Bernoulli.degenerateBernoulli (2 : ℚ) (3 + 1 - 2) 2 = 3 / 2 := by
    rw [thm_3_3]
    simp [Bernoulli.degenerateBernoulli_eq_sum_choose, Finset.sum_range_succ,
      Bernoulli.degenerateBernoulliNum_one, Bernoulli.degenerateBernoulliNum_two,
      degenerateDescFactorial_two]
    norm_num
  have he_shift : (Polynomial.degenerateEuler (2 : ℚ) 2).eval (3 + 1 - 2) = -1 := by
    rw [thm_3_4]
    simp [eval_degenerateEuler_eq_sum_choose, Finset.sum_range_succ,
      Bernoulli.degenerateEulerNumber_one, Bernoulli.degenerateEulerNumber_two,
      degenerateDescFactorial_two]
    norm_num
  have hg_shift : degenerateGenocchi (2 : ℚ) (3 + 1 - 2) 2 = 3 := by
    rw [thm_3_5]
    simp [degenerateGenocchi_eq_sum_choose, Finset.sum_range_succ, degenerateGenocchiNum_one,
      degenerateGenocchiNum_two]
    norm_num
  have hexp : Real.degenerateExp 2 (1 - 2) (1 / 4 : ℝ) = (3 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.degenerateExp_of_ne_zero (by norm_num)]
    congr 1 <;> norm_num
  refine ⟨by norm_num, hasc2, hasc0, he1, he2, hg2, hes20, hb_shift, he_shift, hg_shift, hexp⟩

/-- Counterexample on $\mathbb{R}$ ($\lambda = 2 \neq 0$) to the printed formula
$\beta_{3,\lambda} = -\frac{1}{4} + \frac{1}{4}\lambda^3$ in Equation `\eqref{18}`:
at $\lambda = 2$, $\beta_{3,2} = \frac{3}{2}$, whereas $-\frac{1}{4} + \frac{1}{4}\cdot 2^3 =
\frac{7}{4}$. -/
theorem erratum_eq18_beta_three_counterexample :
    (2 : ℝ) ≠ 0 ∧
      Bernoulli.degenerateBernoulliNum (2 : ℝ) 3 = 3 / 2 ∧
      Bernoulli.degenerateBernoulliNum (2 : ℝ) 3 ≠ -1 / 4 + (1 / 4 : ℝ) * (2 : ℝ) ^ 3 := by
  have hval : Bernoulli.degenerateBernoulliNum (2 : ℝ) 3 = 3 / 2 := by
    rw [degenerateBernoulliNum_three]
    norm_num
  exact ⟨by norm_num, hval, by rw [hval]; norm_num⟩

/-- Counterexamples on $\mathbb{R}$ ($\lambda = 1 \neq 0$) to the printed formulas for
$\mathcal{E}_{3,\lambda},\dots,\mathcal{E}_{6,\lambda}$ in Equation `\eqref{21}`:
at $\lambda = 1$, $(\mathcal{E}_{3,1}, \mathcal{E}_{4,1}, \mathcal{E}_{5,1}, \mathcal{E}_{6,1})
= (-\frac{3}{4}, \frac{3}{2}, -\frac{15}{4}, \frac{45}{4})$, whereas the printed expressions
evaluate to $(-\frac{1}{2}, 0, \frac{13}{4}, -\frac{105}{4})$. -/
theorem erratum_eq21_euler_counterexample :
    (1 : ℝ) ≠ 0 ∧
      Bernoulli.degenerateEulerNumber (1 : ℝ) 3 ≠ 1 / 4 - (3 / 4 : ℝ) * (1 : ℝ) ^ 2 ∧
      Bernoulli.degenerateEulerNumber (1 : ℝ) 4 ≠
        (-3 / 2 : ℝ) * 1 + (3 / 2 : ℝ) * (1 : ℝ) ^ 3 ∧
      Bernoulli.degenerateEulerNumber (1 : ℝ) 5 ≠
        -1 / 2 + (15 / 2 : ℝ) * (1 : ℝ) ^ 2 - (15 / 4 : ℝ) * (1 : ℝ) ^ 4 ∧
      Bernoulli.degenerateEulerNumber (1 : ℝ) 6 ≠
        (15 / 2 : ℝ) * 1 - 45 * (1 : ℝ) ^ 3 + (45 / 4 : ℝ) * (1 : ℝ) ^ 5 := by
  refine ⟨one_ne_zero, ?_, ?_, ?_, ?_⟩
  · rw [degenerateEulerNumber_three]; norm_num
  · rw [degenerateEulerNumber_four]; norm_num
  · rw [degenerateEulerNumber_five]; norm_num
  · rw [degenerateEulerNumber_six]; norm_num

/-- Counterexamples on $\mathbb{R}$ ($\lambda = 1 \neq 0$) to the printed formulas for
$\mathcal{G}_{4,\lambda},\dots,\mathcal{G}_{7,\lambda}$ in Equation `\eqref{24}`:
at $\lambda = 1$, $(\mathcal{G}_{4,1}, \mathcal{G}_{5,1}, \mathcal{G}_{6,1}, \mathcal{G}_{7,1})
= (-3, \frac{15}{2}, -\frac{45}{2}, \frac{315}{4})$, whereas the printed expressions evaluate to
$(-2, 0, \frac{39}{2}, -\frac{735}{4})$. -/
theorem erratum_eq24_genocchi_counterexample :
    (1 : ℝ) ≠ 0 ∧
      degenerateGenocchiNum (1 : ℝ) 4 ≠ 1 - 3 * (1 : ℝ) ^ 2 ∧
      degenerateGenocchiNum (1 : ℝ) 5 ≠ (-15 / 2 : ℝ) * 1 + (15 / 2 : ℝ) * (1 : ℝ) ^ 3 ∧
      degenerateGenocchiNum (1 : ℝ) 6 ≠
        -3 + 45 * (1 : ℝ) ^ 2 - (45 / 2 : ℝ) * (1 : ℝ) ^ 4 ∧
      degenerateGenocchiNum (1 : ℝ) 7 ≠
        (105 / 2 : ℝ) * 1 - 315 * (1 : ℝ) ^ 3 + (315 / 4 : ℝ) * (1 : ℝ) ^ 5 := by
  refine ⟨one_ne_zero, ?_, ?_, ?_, ?_⟩
  · rw [degenerateGenocchiNum_four]; norm_num
  · rw [degenerateGenocchiNum_five]; norm_num
  · rw [degenerateGenocchiNum_six]; norm_num
  · rw [degenerateGenocchiNum_seven]; norm_num

/-- Counterexample on $\mathbb{R}$ at $(\lambda, x) = (2, 1)$ ($\lambda \neq 0$) to the printed
$(2, 1)$ entry of the degenerate Bernoulli Euler--Seidel matrix following Theorem 3.3:
the true entry equals $-1$, whereas the printed polynomial evaluates to $\frac{49}{6}$. -/
theorem erratum_thm33_matrix_two_one_counterexample :
    (2 : ℝ) ≠ 0 ∧
      degenerateEulerSeidel (2 : ℝ) (fun k ↦ Bernoulli.degenerateBernoulli 2 1 k) 2 1 = -1 ∧
      degenerateEulerSeidel (2 : ℝ) (fun k ↦ Bernoulli.degenerateBernoulli 2 1 k) 2 1 ≠
        (1 : ℝ) ^ 3 + ((1 - 3 * (2 : ℝ)) / 2) * (1 : ℝ) ^ 2 +
          ((6 * (2 : ℝ) ^ 2 - 5 * 2 - 1) / 2) * 1 +
          (4 * (2 : ℝ) ^ 3 - 3 * 2 ^ 2 - 1) / 6 := by
  have hval :
      degenerateEulerSeidel (2 : ℝ) (fun k ↦ Bernoulli.degenerateBernoulli 2 1 k) 2 1 = -1 := by
    rw [degenerateEulerSeidel_degenerateBernoulli_two_one]
    norm_num
  exact ⟨by norm_num, hval, by rw [hval]; norm_num⟩

/-- Counterexample on $\mathbb{R}$ at $(\lambda, x) = (1, 1)$ ($\lambda \neq 0$) to the printed
$(2, 1)$ entry of the degenerate Euler Euler--Seidel matrix in Equation `\eqref{42}`:
the true entry equals $-\frac{1}{4}$, whereas the printed polynomial evaluates to $\frac{17}{4}$.
-/
theorem erratum_eq42_matrix_two_one_counterexample :
    (1 : ℝ) ≠ 0 ∧
      degenerateEulerSeidel (1 : ℝ)
        (fun k ↦ (Polynomial.degenerateEuler (1 : ℝ) k).eval 1) 2 1 = -1 / 4 ∧
      degenerateEulerSeidel (1 : ℝ)
        (fun k ↦ (Polynomial.degenerateEuler (1 : ℝ) k).eval 1) 2 1 ≠
        (1 : ℝ) ^ 3 + (1 / 2 + (1 : ℝ)) * (1 : ℝ) ^ 2 + (2 * (1 : ℝ) ^ 2 - 1) * 1 -
          (1 / 4 : ℝ) * (1 - 6 * 1 + 2 * (1 : ℝ) ^ 2) := by
  have hval :
      degenerateEulerSeidel (1 : ℝ)
        (fun k ↦ (Polynomial.degenerateEuler (1 : ℝ) k).eval 1) 2 1 = -1 / 4 := by
    rw [degenerateEulerSeidel_degenerateEuler_two_one]
    norm_num
  exact ⟨one_ne_zero, hval, by rw [hval]; norm_num⟩

end Papers.arxiv_2512_20078
