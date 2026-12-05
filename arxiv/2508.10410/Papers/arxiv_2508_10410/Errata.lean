module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franck Ramaharo, "The bracket polynomial of
   the Celtic link shadow $CK_4^{2n}$", arXiv:2508.10410, https://arxiv.org/abs/2508.10410.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10410.FourTangleClosedForm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formalization Notes: Counterexamples and Sharp Repairs (`arXiv:2508.10410v1`)

Compiling counterexamples on genuine carriers and sharp repaired statements for the four
typographical errors in Section 4 (`main.tex`, `arXiv:2508.10410v1`):

1. `main.tex:656`, `658`: $a_6^{(n)}$ and $a_7^{(n)}$ print `+ 4 r x^2 - 4` instead of
   `+ 4 r x^2 - 4 r`.
2. `main.tex:664`: $a_9^{(n)}$ prints `- 4 q x^2` instead of `- 4 q r x^2`.
3. `main.tex:687`: $\lambda_4$ prints $\frac{1}{2}(p + q)$ (duplicating $\lambda_5$) instead of
   $\frac{1}{2}(p - q)$.
4. `main.tex:743`: $\langle \overline{G_n} \rangle$ prints $\left(\frac{p + q}{2}\right)^n$ in
   both terms instead of $\left(\frac{p - q}{2}\right)^n$ in the second term.

See `README.md#formalization-notes` for detailed documentation.
-/

public section

namespace Papers.arxiv_2508_10410

open Polynomial

section Errata

/-- **Erratum 1 (`main.tex:656`, `658`)**: At $x = 3$, $r = 3$ ($r^2 = 2x + 3$), $n = 0$, the
true coefficient $a_6^{(0)} = a_7^{(0)} = 0$ gives LHS $0$, whereas the published RHS with
`+ 4 r x^2 - 4` evaluates to $24 \ne 0$. -/
theorem erratum_a6_a7_counterexample :
    let x : ℚ := 3
    let r : ℚ := 3
    let l2 := x + 2 - r
    let l3 := x + 2 + r
    let D := 4 * r * x * (x ^ 2 - 2)
    r ^ 2 = 2 * x + 3 ∧
    Polynomial.aeval x ((fundamentalTangle.iterConcat 0).coeff 5) = 0 ∧
    Polynomial.aeval x ((fundamentalTangle.iterConcat 0).coeff 6) = 0 ∧
    D * (x ^ 2 - 1) * Polynomial.aeval x ((fundamentalTangle.iterConcat 0).coeff 5) ≠
      x * (l2 ^ 0 * (-2 * x ^ 3 - (2 * r + 2) * x ^ 2 + 2 * x + 2 + 2 * r) +
        l3 ^ 0 * (2 * x ^ 3 + (2 - 2 * r) * x ^ 2 - 2 * x - 2 + 2 * r) + 4 * r * x ^ 2 - 4) := by
  intro x r l2 l3 D
  have ha5 : (fundamentalTangle.iterConcat 0).coeff 5 = 0 := by
    have := congrFun fundamentalTangle_iterConcat_bracketVec_zero 5
    rw [FourTangle.bracketVec_def, fundamentalInitVec14_def] at this
    simpa using this
  have ha6 : (fundamentalTangle.iterConcat 0).coeff 6 = 0 := by
    have := congrFun fundamentalTangle_iterConcat_bracketVec_zero 6
    rw [FourTangle.bracketVec_def, fundamentalInitVec14_def] at this
    simpa using this
  refine ⟨by dsimp [x, r]; norm_num, by simp [ha5], by simp [ha6], ?_⟩
  simp only [ha5, map_zero, mul_zero]
  dsimp [x, r, l2, l3, D]
  norm_num

/-- **Erratum 2 (`main.tex:664`)**: At $x = 3$, $r = 3$ ($r^2 = 2x + 3$),
$q = \sqrt{369}$ ($q^2 = x^4 + 4x^3 + 12x^2 + 20x + 12$), $n = 0$, the true coefficient
$a_9^{(0)} = 0$ gives LHS $0$, whereas the published RHS evaluates to $72\sqrt{369} \ne 0$. -/
theorem erratum_a9_counterexample :
    let x : ℝ := 3
    let r : ℝ := 3
    let q : ℝ := Real.sqrt 369
    let p := x ^ 2 + 4 * x + 4
    let l2 := x + 2 - r
    let l3 := x + 2 + r
    let l4 := (p - q) / 2
    let l5 := (p + q) / 2
    let D := 4 * r * x * (x ^ 2 - 2)
    r ^ 2 = 2 * x + 3 ∧
    q ^ 2 = x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 20 * x + 12 ∧
    Polynomial.aeval x ((fundamentalTangle.iterConcat 0).coeff 8) = 0 ∧
    D * (x ^ 2 - 1) * q * Polynomial.aeval x ((fundamentalTangle.iterConcat 0).coeff 8) ≠
      l2 ^ 0 * q * (4 * x ^ 4 + 4 * x ^ 3 + (4 * r - 8) * x ^ 2 - 4 * x + 4 - 4 * r) +
      l3 ^ 0 * q * (-4 * x ^ 4 - 4 * x ^ 3 + (4 * r + 8) * x ^ 2 + 4 * x - 4 - 4 * r) +
      l4 ^ 0 * r * (x ^ 7 + 4 * x ^ 6 + 6 * x ^ 5 + 2 * x ^ 4 - (q ^ 2 + 8) * x ^ 3 -
        (2 * q + 16) * x ^ 2 + (2 * q ^ 2 - 16) * x + 4 * q - 8) +
      l5 ^ 0 * r * (-x ^ 7 - 4 * x ^ 6 - 6 * x ^ 5 - 2 * x ^ 4 + (q ^ 2 + 8) * x ^ 3 +
        (16 - 2 * q) * x ^ 2 + (16 - 2 * q ^ 2) * x + 4 * q + 8) -
      4 * q * x ^ 2 := by
  intro x r q p l2 l3 l4 l5 D
  have ha8 : (fundamentalTangle.iterConcat 0).coeff 8 = 0 := by
    have := congrFun fundamentalTangle_iterConcat_bracketVec_zero 8
    rw [FourTangle.bracketVec_def, fundamentalInitVec14_def] at this
    simpa using this
  have hq_sq : q ^ 2 = 369 := Real.sq_sqrt (by norm_num)
  have hq_pos : 0 < q := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨by dsimp [x, r]; norm_num, ?_, by simp [ha8], ?_⟩
  · dsimp [x]
    linarith
  · simp only [ha8, map_zero, mul_zero, pow_zero, one_mul]
    dsimp [x, r]
    intro h_eq
    have h_alg :
        q * (4 * (3 : ℝ) ^ 4 + 4 * 3 ^ 3 + (4 * 3 - 8) * 3 ^ 2 - 4 * 3 + 4 - 4 * 3) +
        q * (-4 * 3 ^ 4 - 4 * 3 ^ 3 + (4 * 3 + 8) * 3 ^ 2 + 4 * 3 - 4 - 4 * 3) +
        3 * ((3 : ℝ) ^ 7 + 4 * 3 ^ 6 + 6 * 3 ^ 5 + 2 * 3 ^ 4 - (q ^ 2 + 8) * 3 ^ 3 -
          (2 * q + 16) * 3 ^ 2 + (2 * q ^ 2 - 16) * 3 + 4 * q - 8) +
        3 * (-(3 : ℝ) ^ 7 - 4 * 3 ^ 6 - 6 * 3 ^ 5 - 2 * 3 ^ 4 + (q ^ 2 + 8) * 3 ^ 3 +
          (16 - 2 * q) * 3 ^ 2 + (16 - 2 * q ^ 2) * 3 + 4 * q + 8) -
        4 * q * 3 ^ 2 = 72 * q := by ring
    linarith

/-- **Erratum 3 (`main.tex:687`)**: Defining $\lambda_4 = \frac{1}{2}(p + q)$ duplicates
$\lambda_5$ and fails to give the second root of $\lambda^2 - (x + 2)^2 \lambda + (x + 1)^3 = 0$
(at $x = 1$, $q = 7$, $\lambda_4^{\mathrm{pub}} = \lambda_5 = 8$ gives $\lambda_4^{\mathrm{pub}}
+ \lambda_5 = 16 \ne 9$). Using $\lambda_4 = \frac{1}{2}(p - q)$ gives the distinct root. -/
theorem erratum_lambda4_counterexample_and_repair :
    let x : ℚ := 1
    let q : ℚ := 7
    let p := x ^ 2 + 4 * x + 4
    let l4_pub := (p + q) / 2
    let l4_rep := (p - q) / 2
    let l5 := (p + q) / 2
    q ^ 2 = x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 20 * x + 12 ∧
    l4_pub + l5 ≠ (x + 2) ^ 2 ∧
    l4_rep + l5 = (x + 2) ^ 2 ∧
    l4_rep * l5 = (x + 1) ^ 3 := by
  dsimp only
  norm_num

/-- **Erratum 4 (`main.tex:743`)**: At $x = -1$, $q = 1$ ($q^2 = x^4 + 4x^3 + 12x^2 + 20x + 12$),
$n = 1$, the true value $\langle \overline{G_1} \rangle = x(x + 1)^3 = 0$ gives LHS $0$,
whereas the published RHS with $\left(\frac{p + q}{2}\right)^n$ in both terms evaluates
to $4 \ne 0$. -/
theorem erratum_G_closure_counterexample :
    let x : ℚ := -1
    let q : ℚ := 1
    let p := x ^ 2 + 4 * x + 4
    q ^ 2 = x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 20 * x + 12 ∧
    2 * q * Polynomial.aeval x (shadowBracket (fundamentalTangle.iterConcat 1).closure) ≠
      x * (((p + q) / 2) ^ 1 * (x ^ 3 + 2 * x ^ 2 + (q + 2) * x + 2) -
        ((p + q) / 2) ^ 1 * (x ^ 3 + 2 * x ^ 2 - (q - 2) * x + 2)) := by
  intro x q p
  have : Invertible (2 : ℚ) := ⟨1 / 2, by norm_num, by norm_num⟩
  have hinv2 : (⅟(2 : ℚ)) = 1 / 2 := by
    have h22 : (2 : ℚ) * ⅟2 = 1 := mul_invOf_self 2
    linarith
  have hq : q ^ 2 = x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 20 * x + 12 := by
    dsimp [x, q]; norm_num
  have htrue := shadowBracket_fundamentalTangle_iterConcat_closure_closedForm_mul x q hq 1
  dsimp only [p] at htrue ⊢
  refine ⟨hq, ?_⟩
  rw [htrue, hinv2]
  dsimp [x, q]
  norm_num

end Errata

end Papers.arxiv_2508_10410
