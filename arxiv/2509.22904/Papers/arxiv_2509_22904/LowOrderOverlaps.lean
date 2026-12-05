module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yannick Wunderlich, Kyungseon Joo, Victor
   I. Mokeev, "General integral-identities involving Legendre polynomials and their
   derivatives", arXiv:2509.22904 (v1), https://arxiv.org/abs/2509.22904v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_22904.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Low-Order Derivative Overlap Integrals of Legendre Polynomials

Formalizes the low-order derivative overlap integrals on $[-1, 1]$ from Sections 2, 3, and 5 of
`arXiv:2509.22904v1`:

* $\int_{-1}^{1} P_n(x) P_m'(x)\,dx$ via single integration by parts, parity vanishing for even
  $n + m$, Legendre re-expansion vanishing for $m < n$, and boundary evaluation for odd $n + m$
  with $n < m$, together with the Heaviside step-function representation.
* $\int_{-1}^{1} P_n(x) P_m''(x)\,dx$ via two successive integrations by parts, first-derivative
  endpoint evaluations $P_n'(\pm 1)$, parity vanishing for odd $n + m$, Legendre re-expansion
  vanishing for $n \ge m - 1$, and the Heaviside step-function representation.
* $\int_{-1}^{1} P_n'(x) P_m'(x)\,dx$ via integration by parts reducing to the second-derivative
  overlap integral, yielding both the Heaviside expression and the explicit piecewise formula.

## Main declarations

* `Papers.arxiv_2509_22904.integral_legendre_mul_derivative_legendre_ibp`,
  `Papers.arxiv_2509_22904.integral_legendre_mul_derivative_legendre_eq_zero_of_even`,
  `Papers.arxiv_2509_22904.integral_legendre_mul_derivative_legendre_pieces`,
  `Papers.arxiv_2509_22904.integral_legendre_mul_derivative_legendre`.
* `Papers.arxiv_2509_22904.integral_legendre_mul_iterate_derivative_two_ibp`,
  `Papers.arxiv_2509_22904.integral_legendre_mul_iterate_derivative_two_pieces`,
  `Papers.arxiv_2509_22904.integral_legendre_mul_iterate_derivative_two`.
* `Papers.arxiv_2509_22904.integral_derivative_legendre_mul_derivative_legendre_ibp`,
  `Papers.arxiv_2509_22904.integral_derivative_legendre_mul_derivative_legendre`,
  `Papers.arxiv_2509_22904.integral_derivative_legendre_mul_derivative_legendre_pieces`.

## Source correspondence

* `Note_on_LegendrePolynomials_arXiv.tex` (`arXiv:2509.22904v1`):
  - Section 2: `\label{eq:LegPolIntRelation}`,
    `\label{eq:IntByPartsProofI}`–`\label{eq:IntByPartsProofIII}`,
    `\label{eq:LegPolIntRelationConcise}`.
  - Section 3: `\label{eq:IntByParts2ndDerivProofI}`,
    `\label{eq:2ndLegPolIntResultConcise}`.
  - Section 5: `\label{eq:LegPolTwo1stIntStepI}`,
    `\label{eq:LegPolTwo1stIntResult}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_22904

open Polynomial MeasureTheory
open scoped Real

/-! ### Overlap of ordinary Legendre polynomial with first-order derivative -/

section FirstOrderDerivative

/-- Integration-by-parts identity for the overlap of `P_n` and `P_m'` on `[-1, 1]`:
`∫_{-1}^1 P_n(x) P_m'(x) dx = [1 - (-1)^{m + n}] - ∫_{-1}^1 P_n'(x) P_m(x) dx`. -/
theorem integral_legendre_mul_derivative_legendre_ibp (n m : ℕ) :
    ∫ x in (-1 : ℝ)..1, (legendre n).eval x * (derivative (legendre m)).eval x =
      (1 - (-1 : ℝ) ^ (m + n)) -
        ∫ x in (-1 : ℝ)..1, (derivative (legendre n)).eval x * (legendre m).eval x := by
  have h := integral_iterDeriv_legendre_step_ibp m n 0 0
  simp only [Function.iterate_zero_apply, zero_add, add_zero, Function.iterate_one,
    legendre_eval_one, mul_one] at h
  have hcomm1 :
      ∫ x in (-1 : ℝ)..1, (derivative (legendre m)).eval x * (legendre n).eval x =
        ∫ x in (-1 : ℝ)..1, (legendre n).eval x * (derivative (legendre m)).eval x := by
    congr 1; ext x; ring
  have hcomm2 :
      ∫ x in (-1 : ℝ)..1, (legendre m).eval x * (derivative (legendre n)).eval x =
        ∫ x in (-1 : ℝ)..1, (derivative (legendre n)).eval x * (legendre m).eval x := by
    congr 1; ext x; ring
  rw [hcomm1, hcomm2] at h
  exact h

/-- Parity vanishing for the overlap of `P_n` and `P_m'` on `[-1, 1]` when `n + m` is even:
the integrand `x ↦ P_n(x) P_m'(x)` satisfies `f(-x) = (-1)^{m + n + 1} f(x) = -f(x)`. -/
theorem integral_legendre_mul_derivative_legendre_eq_zero_of_even {n m : ℕ}
    (heven : Even (n + m)) :
    ∫ x in (-1 : ℝ)..1, (legendre n).eval x * (derivative (legendre m)).eval x = 0 := by
  have hodd : Odd (n + m + 0 + 1) := by
    obtain ⟨r, hr⟩ := heven
    exact ⟨r, by omega⟩
  simpa using integral_iterDeriv_legendre_mul_eq_zero_of_odd
    (n := n) (m := m) (q := 0) (k := 1) hodd

/-- Three-way piecewise formula for `∫_{-1}^1 P_n(x) P_m'(x) dx`: `0` when `n + m` is even,
`0` when `n + m` is odd and `m < n`, and `2` when `n + m` is odd and `n < m`. -/
theorem integral_legendre_mul_derivative_legendre_pieces (n m : ℕ) :
    (Even (n + m) →
      ∫ x in (-1 : ℝ)..1, (legendre n).eval x * (derivative (legendre m)).eval x = 0) ∧
    (Odd (n + m) ∧ m < n →
      ∫ x in (-1 : ℝ)..1, (legendre n).eval x * (derivative (legendre m)).eval x = 0) ∧
    (Odd (n + m) ∧ n < m →
      ∫ x in (-1 : ℝ)..1, (legendre n).eval x * (derivative (legendre m)).eval x = 2) := by
  refine ⟨fun heven ↦ integral_legendre_mul_derivative_legendre_eq_zero_of_even heven, ?_, ?_⟩
  · rintro ⟨_, hmn⟩
    have hdeg : (m : ℤ) - ((1 : ℤ) - 1) ≤ (n : ℤ) := by omega
    simpa using integral_legendre_mul_iterDeriv_eq_zero_of_le (n := n) (m := m) (k := 1) hdeg
  · rintro ⟨hodd, hnm⟩
    rw [integral_legendre_mul_derivative_legendre_ibp]
    have hcomm :
        ∫ x in (-1 : ℝ)..1, (derivative (legendre n)).eval x * (legendre m).eval x =
          ∫ x in (-1 : ℝ)..1, (legendre m).eval x * (derivative (legendre n)).eval x := by
      congr 1; ext x; ring
    have hdeg : (n : ℤ) - ((1 : ℤ) - 1) ≤ (m : ℤ) := by omega
    have hrem :
        ∫ x in (-1 : ℝ)..1, (legendre m).eval x * (derivative (legendre n)).eval x = 0 := by
      simpa using integral_legendre_mul_iterDeriv_eq_zero_of_le (n := m) (m := n) (k := 1) hdeg
    have hodd' : Odd (m + n) := by rwa [Nat.add_comm]
    rw [hcomm, hrem, one_sub_neg_one_pow_of_odd hodd', sub_zero]

/-- Concise Heaviside representation of the first-derivative Legendre overlap integral:
`∫_{-1}^1 P_n(x) P_m'(x) dx = θ(m - n) [1 - (-1)^{m + n}]`. -/
theorem integral_legendre_mul_derivative_legendre (n m : ℕ) :
    ∫ x in (-1 : ℝ)..1, (legendre n).eval x * (derivative (legendre m)).eval x =
      heaviside ((m : ℝ) - (n : ℝ)) * (1 - (-1 : ℝ) ^ (m + n)) := by
  obtain ⟨heven_case, hlt_case, hgt_case⟩ :=
    integral_legendre_mul_derivative_legendre_pieces n m
  rcases Nat.even_or_odd (n + m) with heven | hodd
  · have heven' : Even (m + n) := by rwa [Nat.add_comm]
    rw [heven_case heven, one_sub_neg_one_pow_of_even heven', mul_zero]
  · rcases lt_or_ge n m with hnm | hmn
    · have hθ : heaviside ((m : ℝ) - (n : ℝ)) = 1 := by
        simpa using heaviside_sub_intCast_of_lt (a := (n : ℤ)) (b := (m : ℤ)) (by omega)
      rw [hgt_case ⟨hodd, hnm⟩, hθ, one_mul, one_sub_neg_one_pow_of_odd (by rwa [Nat.add_comm])]
    · have hne : m ≠ n := by
        rintro rfl
        obtain ⟨r, hr⟩ := hodd
        omega
      have hθ : heaviside ((m : ℝ) - (n : ℝ)) = 0 := by
        simpa using heaviside_sub_intCast_of_le (a := (n : ℤ)) (b := (m : ℤ)) (by omega)
      rw [hlt_case ⟨hodd, by omega⟩, hθ, zero_mul]

end FirstOrderDerivative

/-! ### Overlap of ordinary Legendre polynomial with second-order derivative -/

section SecondOrderDerivative

/-- Double integration-by-parts identity for the overlap of `P_n` and `P_m''` on `[-1, 1]`:
`∫_{-1}^1 P_n(x) P_m''(x) dx =
(m(m+1)/2 - n(n+1)/2)[1 - (-1)^{n+m+1}] + ∫_{-1}^1 P_n''(x) P_m(x) dx`. -/
theorem integral_legendre_mul_iterate_derivative_two_ibp (n m : ℕ) :
    ∫ x in (-1 : ℝ)..1, (legendre n).eval x * (derivative^[2] (legendre m)).eval x =
      ((m : ℝ) * (m + 1) / 2 - (n : ℝ) * (n + 1) / 2) * (1 - (-1 : ℝ) ^ (n + m + 1)) +
        ∫ x in (-1 : ℝ)..1, (derivative^[2] (legendre n)).eval x * (legendre m).eval x := by
  have h := integral_legendre_mul_iterDeriv_iter_ibp n m 2
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_pair (by decide)] at h
  have hsub21 : (2 : ℕ) - 1 = 1 := rfl
  rw [hsub21] at h
  simp only [Nat.sub_self, pow_zero, one_mul, Function.iterate_zero_apply,
    Function.iterate_one, legendre_eval_one, mul_one, pow_one,
    derivative_legendre_eval_one] at h
  have hexp : n + m + 2 - 1 = n + m + 1 := by omega
  have hsq : (-1 : ℝ) ^ 2 = 1 := by norm_num
  rw [hexp, hsq, one_mul] at h
  rw [h]
  ring

/-- Three-way piecewise formula for `∫_{-1}^1 P_n(x) P_m''(x) dx`: `0` when `n + m` is odd,
`0` when `n + m` is even and `m - 1 ≤ n`, and `m(m + 1) - n(n + 1)` when `n + m` is even and
`n < m - 1`. -/
theorem integral_legendre_mul_iterate_derivative_two_pieces (n m : ℕ) :
    (Odd (n + m) →
      ∫ x in (-1 : ℝ)..1, (legendre n).eval x * (derivative^[2] (legendre m)).eval x = 0) ∧
    (Even (n + m) ∧ (m : ℤ) - 1 ≤ (n : ℤ) →
      ∫ x in (-1 : ℝ)..1, (legendre n).eval x * (derivative^[2] (legendre m)).eval x = 0) ∧
    (Even (n + m) ∧ (n : ℤ) < (m : ℤ) - 1 →
      ∫ x in (-1 : ℝ)..1, (legendre n).eval x * (derivative^[2] (legendre m)).eval x =
        (m : ℝ) * (m + 1) - (n : ℝ) * (n + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hodd
    have hodd' : Odd (n + m + 0 + 2) := by
      obtain ⟨r, hr⟩ := hodd
      exact ⟨r + 1, by omega⟩
    simpa using integral_iterDeriv_legendre_mul_eq_zero_of_odd
      (n := n) (m := m) (q := 0) (k := 2) hodd'
  · rintro ⟨_, hle⟩
    have hdeg : (m : ℤ) - ((2 : ℤ) - 1) ≤ (n : ℤ) := by omega
    simpa using integral_legendre_mul_iterDeriv_eq_zero_of_le (n := n) (m := m) (k := 2) hdeg
  · rintro ⟨heven, hlt⟩
    rw [integral_legendre_mul_iterate_derivative_two_ibp]
    have hcomm :
        ∫ x in (-1 : ℝ)..1, (derivative^[2] (legendre n)).eval x * (legendre m).eval x =
          ∫ x in (-1 : ℝ)..1, (legendre m).eval x * (derivative^[2] (legendre n)).eval x := by
      congr 1; ext x; ring
    have hdeg : (n : ℤ) - ((2 : ℤ) - 1) ≤ (m : ℤ) := by omega
    have hrem :
        ∫ x in (-1 : ℝ)..1, (legendre m).eval x * (derivative^[2] (legendre n)).eval x = 0 := by
      simpa using integral_legendre_mul_iterDeriv_eq_zero_of_le (n := m) (m := n) (k := 2) hdeg
    have hodd : Odd (n + m + 1) := by
      obtain ⟨r, hr⟩ := heven
      exact ⟨r, by omega⟩
    rw [hcomm, hrem, one_sub_neg_one_pow_of_odd hodd]
    ring

/-- Concise Heaviside representation of the second-derivative Legendre overlap integral:
`∫_{-1}^1 P_n(x) P_m''(x) dx = θ([m - 1] - n) [1 - (-1)^{n + m + 1}] (m(m+1)/2 - n(n+1)/2)`. -/
theorem integral_legendre_mul_iterate_derivative_two (n m : ℕ) :
    ∫ x in (-1 : ℝ)..1, (legendre n).eval x * (derivative^[2] (legendre m)).eval x =
      heaviside (((m : ℝ) - 1) - (n : ℝ)) * (1 - (-1 : ℝ) ^ (n + m + 1)) *
        ((m : ℝ) * (m + 1) / 2 - (n : ℝ) * (n + 1) / 2) := by
  obtain ⟨hodd_case, hle_case, hlt_case⟩ :=
    integral_legendre_mul_iterate_derivative_two_pieces n m
  rcases Nat.even_or_odd (n + m) with heven | hodd
  · rcases le_or_gt ((m : ℤ) - 1) (n : ℤ) with hle | hlt
    · have hθ : heaviside (((m : ℝ) - 1) - (n : ℝ)) = 0 := by
        have h := heaviside_sub_intCast_of_le (a := (n : ℤ)) (b := (m : ℤ) - 1) hle
        push_cast at h
        exact h
      rw [hle_case ⟨heven, hle⟩, hθ, zero_mul, zero_mul]
    · have hθ : heaviside (((m : ℝ) - 1) - (n : ℝ)) = 1 := by
        have h := heaviside_sub_intCast_of_lt (a := (n : ℤ)) (b := (m : ℤ) - 1) hlt
        push_cast at h
        exact h
      have hodd' : Odd (n + m + 1) := by
        obtain ⟨r, hr⟩ := heven
        exact ⟨r, by omega⟩
      rw [hlt_case ⟨heven, hlt⟩, hθ, one_sub_neg_one_pow_of_odd hodd']
      ring
  · have heven' : Even (n + m + 1) := by
      obtain ⟨r, hr⟩ := hodd
      exact ⟨r + 1, by omega⟩
    rw [hodd_case hodd, one_sub_neg_one_pow_of_even heven', mul_zero, zero_mul]

end SecondOrderDerivative

/-! ### Overlap between two first-order differentiated Legendre polynomials -/

section TwoFirstOrderDerivatives

/-- Integration-by-parts reduction for the overlap of `P_n'` and `P_m'` on `[-1, 1]`:
`∫_{-1}^1 P_n'(x) P_m'(x) dx = (m(m+1)/2)[1 - (-1)^{n+m+1}] - ∫_{-1}^1 P_n(x) P_m''(x) dx`. -/
theorem integral_derivative_legendre_mul_derivative_legendre_ibp (n m : ℕ) :
    ∫ x in (-1 : ℝ)..1, (derivative (legendre n)).eval x * (derivative (legendre m)).eval x =
      ((m : ℝ) * (m + 1) / 2) * (1 - (-1 : ℝ) ^ (n + m + 1)) -
        ∫ x in (-1 : ℝ)..1, (legendre n).eval x * (derivative^[2] (legendre m)).eval x := by
  have h := integral_iterDeriv_legendre_step_ibp n m 0 1
  simp only [Function.iterate_zero_apply, zero_add, Function.iterate_one, legendre_eval_one,
    mul_one, derivative_legendre_eval_one] at h
  rw [h]
  ring

/-- Concise Heaviside representation of the overlap of two first-order Legendre derivatives:
`∫_{-1}^1 P_n'(x) P_m'(x) dx =
[1 - (-1)^{n+m+1}] { (m(m+1)/2)[1 - θ([m-1]-n)] + (n(n+1)/2) θ([m-1]-n) }`. -/
theorem integral_derivative_legendre_mul_derivative_legendre (n m : ℕ) :
    ∫ x in (-1 : ℝ)..1, (derivative (legendre n)).eval x * (derivative (legendre m)).eval x =
      (1 - (-1 : ℝ) ^ (n + m + 1)) *
        ((m : ℝ) * (m + 1) / 2 * (1 - heaviside (((m : ℝ) - 1) - (n : ℝ))) +
          (n : ℝ) * (n + 1) / 2 * heaviside (((m : ℝ) - 1) - (n : ℝ))) := by
  rw [integral_derivative_legendre_mul_derivative_legendre_ibp,
    integral_legendre_mul_iterate_derivative_two]
  ring

/-- Explicit three-way piecewise evaluation of `∫_{-1}^1 P_n'(x) P_m'(x) dx`: `0` when `n + m` is
odd, `m(m + 1)` when `n + m` is even and `m - 1 ≤ n`, and `n(n + 1)` when `n + m` is even and
`n < m - 1`. -/
theorem integral_derivative_legendre_mul_derivative_legendre_pieces (n m : ℕ) :
    (Odd (n + m) →
      ∫ x in (-1 : ℝ)..1,
        (derivative (legendre n)).eval x * (derivative (legendre m)).eval x = 0) ∧
    (Even (n + m) ∧ (m : ℤ) - 1 ≤ (n : ℤ) →
      ∫ x in (-1 : ℝ)..1,
        (derivative (legendre n)).eval x * (derivative (legendre m)).eval x =
          (m : ℝ) * (m + 1)) ∧
    (Even (n + m) ∧ (n : ℤ) < (m : ℤ) - 1 →
      ∫ x in (-1 : ℝ)..1,
        (derivative (legendre n)).eval x * (derivative (legendre m)).eval x =
          (n : ℝ) * (n + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hodd
    rw [integral_derivative_legendre_mul_derivative_legendre]
    have heven : Even (n + m + 1) := by
      obtain ⟨r, hr⟩ := hodd
      exact ⟨r + 1, by omega⟩
    rw [one_sub_neg_one_pow_of_even heven, zero_mul]
  · rintro ⟨heven, hle⟩
    rw [integral_derivative_legendre_mul_derivative_legendre]
    have hodd : Odd (n + m + 1) := by
      obtain ⟨r, hr⟩ := heven
      exact ⟨r, by omega⟩
    have hθ : heaviside (((m : ℝ) - 1) - (n : ℝ)) = 0 := by
      have h := heaviside_sub_intCast_of_le (a := (n : ℤ)) (b := (m : ℤ) - 1) hle
      push_cast at h
      exact h
    rw [one_sub_neg_one_pow_of_odd hodd, hθ]
    ring
  · rintro ⟨heven, hlt⟩
    rw [integral_derivative_legendre_mul_derivative_legendre]
    have hodd : Odd (n + m + 1) := by
      obtain ⟨r, hr⟩ := heven
      exact ⟨r, by omega⟩
    have hθ : heaviside (((m : ℝ) - 1) - (n : ℝ)) = 1 := by
      have h := heaviside_sub_intCast_of_lt (a := (n : ℤ)) (b := (m : ℤ) - 1) hlt
      push_cast at h
      exact h
    rw [one_sub_neg_one_pow_of_odd hodd, hθ]
    ring

end TwoFirstOrderDerivatives

end Papers.arxiv_2509_22904
