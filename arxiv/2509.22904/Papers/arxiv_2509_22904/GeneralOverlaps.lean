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

public import Papers.arxiv_2509_22904.BoundaryValues
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Papers.arxiv_2509_22904.LowOrderOverlaps
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# General Derivative Overlap Integrals of Legendre Polynomials (`arXiv:2509.22904v1`)

Formalizes Sections 4 and 6
of Wunderlich, Joo, and Mokeev (`arXiv:2509.22904v1`) under standard Lean axioms:

1. **General $k$-th derivative overlap $\int_{-1}^{1} P_n(x) P_m^{(k)}(x)\,dx$ (`k ≥ 1`)**:
   - Parity vanishing for odd $n + m + k$
     (`integral_legendre_mul_iterate_derivative_eq_zero_of_odd`),
   - Legendre re-expansion vanishing for $m - (k - 1) \le n$
     (`integral_legendre_mul_iterate_derivative_eq_zero_of_le`),
   - Closed-form endpoint boundary sum (`boundaryTermZeroKth`, `boundaryTermZeroKth_factorial`),
   - Complete Heaviside step-function evaluation (`integral_legendre_mul_iterate_derivative`),
   - Low-order specializations recovering $k = 1$ and $k = 2$
     (`integral_legendre_mul_iterate_derivative_one`,
     `integral_legendre_mul_iterate_derivative_two_of_general`),
   - Complex Gamma-function ratio identity and analytic-continuation representation
     (`complex_gamma_ratio_eq_choose`, `integral_legendre_mul_iterate_derivative_gamma`).
2. **General $(q, k)$-th derivative overlap $\int_{-1}^{1} P_n^{(q)}(x) P_m^{(k)}(x)\,dx$
   (`q + k ≥ 1`)**:
   - Closed-form $q$-step integration-by-parts boundary sum (`boundaryTermGeneralQK`),
   - Complete Heaviside step-function formula
     (`integral_iterate_derivative_legendre_mul_iterate_derivative`),
   - Specializations to $q = 0$, $(q, k) = (1, 1)$, and $(q, k) = (10, 3)$
     (`integral_iterate_derivative_legendre_zero_left`,
     `integral_iterate_derivative_legendre_one_one`,
     `integral_iterate_derivative_legendre_ten_three`),
   - Exact integer benchmark values for $(n, m) \in \{(10, 3), (10, 5), (11, 4)\}$ at
     $(q, k) = (10, 3)$ (`integral_iterate_derivative_legendre_ten_three_ten_three`,
     `integral_iterate_derivative_legendre_ten_three_ten_five`,
     `integral_iterate_derivative_legendre_ten_three_eleven_four`).

## Main declarations

* `Papers.arxiv_2509_22904.integral_legendre_mul_iterate_derivative_eq_zero_of_odd`,
  `Papers.arxiv_2509_22904.integral_legendre_mul_iterate_derivative_eq_zero_of_le`,
  `Papers.arxiv_2509_22904.boundaryTermZeroKth`,
  `Papers.arxiv_2509_22904.boundaryTermZeroKth_factorial`,
  `Papers.arxiv_2509_22904.integral_legendre_mul_iterate_derivative`,
  `Papers.arxiv_2509_22904.integral_legendre_mul_iterate_derivative_one`,
  `Papers.arxiv_2509_22904.integral_legendre_mul_iterate_derivative_two_of_general`,
  `Papers.arxiv_2509_22904.complex_gamma_ratio_eq_choose`,
  `Papers.arxiv_2509_22904.integral_legendre_mul_iterate_derivative_gamma`.
* `Papers.arxiv_2509_22904.boundaryTermGeneralQK`,
  `Papers.arxiv_2509_22904.integral_iterate_derivative_legendre_mul_iterate_derivative`,
  `Papers.arxiv_2509_22904.integral_iterate_derivative_legendre_zero_left`,
  `Papers.arxiv_2509_22904.integral_iterate_derivative_legendre_one_one`,
  `Papers.arxiv_2509_22904.integral_iterate_derivative_legendre_ten_three`,
  `Papers.arxiv_2509_22904.integral_iterate_derivative_legendre_ten_three_ten_three`,
  `Papers.arxiv_2509_22904.integral_iterate_derivative_legendre_ten_three_ten_five`,
  `Papers.arxiv_2509_22904.integral_iterate_derivative_legendre_ten_three_eleven_four`.

## Source correspondence

* `Note_on_LegendrePolynomials_arXiv.tex` (`arXiv:2509.22904v1`):
  - Section 4: `\label{eq:GeneralCaseVanishingCondition}`,
    `\label{eq:GeneralIntkthDerivativeFinalResultGammaFct}`.
  - Section 6:
    `\label{eq:LegPolTwoQthKthBoundaryTerms}`,
    `\label{eq:ExtremeExampleCaseI}`–`\label{eq:ExtremeExampleCaseIII}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_22904

open Polynomial MeasureTheory
open scoped Nat Real

/-! ### Section 4: Overlap with $k$-th order derivative (`k ≥ 1`) -/

section KthOrderDerivative

/-- Parity vanishing on `[-1, 1]`: when `n + m + k` is odd,
`∫_{-1}^1 P_n(x) P_m^{(k)}(x) dx = 0`. -/
theorem integral_legendre_mul_iterate_derivative_eq_zero_of_odd {n m k : ℕ}
    (hodd : Odd (n + m + k)) :
    ∫ x in (-1 : ℝ)..1,
      (legendre n).eval x * ((derivative^[k]) (legendre m)).eval x = 0 := by
  have hodd' : Odd (n + m + 0 + k) := by simpa using hodd
  simpa using integral_iterDeriv_legendre_mul_eq_zero_of_odd
    (n := n) (m := m) (q := 0) (k := k) hodd'

/-- Legendre re-expansion vanishing on `[-1, 1]`: when `(m : ℤ) - (k - 1) ≤ n`,
`∫_{-1}^1 P_n(x) P_m^{(k)}(x) dx = 0`. -/
theorem integral_legendre_mul_iterate_derivative_eq_zero_of_le {n m k : ℕ}
    (hdeg : (m : ℤ) - ((k : ℤ) - 1) ≤ (n : ℤ)) :
    ∫ x in (-1 : ℝ)..1, (legendre n).eval x * ((derivative^[k]) (legendre m)).eval x = 0 :=
  integral_legendre_mul_iterDeriv_eq_zero_of_le hdeg

/-- Closed-form binomial-factorial evaluation of the `k`-step integration-by-parts boundary sum
for `∫_{-1}^1 P_n(x) P_m^{(k)}(x) dx` (`1 ≤ k`), valid unconditionally for all `n, m : ℕ`. -/
theorem boundaryTermZeroKth {n m k : ℕ} (hk : 1 ≤ k) :
    (1 - (-1 : ℝ) ^ (n + m + k - 1)) *
      ∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j - 1) *
        ((derivative^[j - 1]) (legendre n)).eval 1 *
        ((derivative^[k - j]) (legendre m)).eval 1 =
    (1 - (-1 : ℝ) ^ (n + m + k - 1)) * (1 / (2 : ℝ) ^ (k - 1)) *
      ∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j - 1) *
        (((j - 1 + n).choose (j - 1) * (j - 1).factorial * n.choose (j - 1) : ℕ) : ℝ) *
        (((k - j + m).choose (k - j) * (k - j).factorial * m.choose (k - j) : ℕ) : ℝ) := by
  have hsum :
      ∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j - 1) *
        ((derivative^[j - 1]) (legendre n)).eval 1 *
        ((derivative^[k - j]) (legendre m)).eval 1 =
      (1 / (2 : ℝ) ^ (k - 1)) *
        ∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j - 1) *
          (((j - 1 + n).choose (j - 1) * (j - 1).factorial * n.choose (j - 1) : ℕ) : ℝ) *
          (((k - j + m).choose (k - j) * (k - j).factorial * m.choose (k - j) : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
    rw [iterate_derivative_legendre_eval_one_eq_choose n (j - 1),
      iterate_derivative_legendre_eval_one_eq_choose m (k - j),
      show n + (j - 1) = j - 1 + n by omega, show m + (k - j) = k - j + m by omega]
    have hpow : (2 : ℝ) ^ (j - 1) * (2 : ℝ) ^ (k - j) = (2 : ℝ) ^ (k - 1) := by
      rw [← pow_add, show j - 1 + (k - j) = k - 1 by omega]
    calc (-1 : ℝ) ^ (j - 1) *
          ((((j - 1 + n).choose (j - 1) * (j - 1).factorial * n.choose (j - 1) : ℕ) : ℝ) /
            (2 : ℝ) ^ (j - 1)) *
          ((((k - j + m).choose (k - j) * (k - j).factorial * m.choose (k - j) : ℕ) : ℝ) /
            (2 : ℝ) ^ (k - j))
        = ((-1 : ℝ) ^ (j - 1) *
            (((j - 1 + n).choose (j - 1) * (j - 1).factorial * n.choose (j - 1) : ℕ) : ℝ) *
            (((k - j + m).choose (k - j) * (k - j).factorial * m.choose (k - j) : ℕ) : ℝ)) /
          ((2 : ℝ) ^ (j - 1) * (2 : ℝ) ^ (k - j)) := by ring
      _ = (1 / (2 : ℝ) ^ (k - 1)) *
            ((-1 : ℝ) ^ (j - 1) *
              (((j - 1 + n).choose (j - 1) * (j - 1).factorial * n.choose (j - 1) : ℕ) : ℝ) *
              (((k - j + m).choose (k - j) * (k - j).factorial * m.choose (k - j) : ℕ) : ℝ)) := by
          rw [hpow]; ring
  rw [hsum, mul_assoc]

/-- Direct factorial-quotient form of the `k`-step boundary sum when `k - 1 ≤ n` and
`k - 1 ≤ m`. -/
theorem boundaryTermZeroKth_factorial {n m k : ℕ} (hk : 1 ≤ k)
    (hn : k - 1 ≤ n) (hm : k - 1 ≤ m) :
    (1 - (-1 : ℝ) ^ (n + m + k - 1)) *
      ∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j - 1) *
        ((derivative^[j - 1]) (legendre n)).eval 1 *
        ((derivative^[k - j]) (legendre m)).eval 1 =
    (1 - (-1 : ℝ) ^ (n + m + k - 1)) * (1 / (2 : ℝ) ^ (k - 1)) *
      ∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j - 1) *
        (((j - 1 + n).factorial : ℝ) /
          (((j - 1).factorial : ℝ) * ((n - (j - 1)).factorial : ℝ))) *
        (((k - j + m).factorial : ℝ) /
          (((k - j).factorial : ℝ) * ((m - (k - j)).factorial : ℝ))) := by
  have hsum :
      ∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j - 1) *
        ((derivative^[j - 1]) (legendre n)).eval 1 *
        ((derivative^[k - j]) (legendre m)).eval 1 =
      (1 / (2 : ℝ) ^ (k - 1)) *
        ∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j - 1) *
          (((j - 1 + n).factorial : ℝ) /
            (((j - 1).factorial : ℝ) * ((n - (j - 1)).factorial : ℝ))) *
          (((k - j + m).factorial : ℝ) /
            (((k - j).factorial : ℝ) * ((m - (k - j)).factorial : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
    rw [iterate_derivative_legendre_eval_one_of_le (by omega : j - 1 ≤ n),
      iterate_derivative_legendre_eval_one_of_le (by omega : k - j ≤ m),
      show n + (j - 1) = j - 1 + n by omega, show m + (k - j) = k - j + m by omega]
    have hpow : (2 : ℝ) ^ (j - 1) * (2 : ℝ) ^ (k - j) = (2 : ℝ) ^ (k - 1) := by
      rw [← pow_add, show j - 1 + (k - j) = k - 1 by omega]
    calc (-1 : ℝ) ^ (j - 1) *
          (((j - 1 + n).factorial : ℝ) /
            ((2 : ℝ) ^ (j - 1) * ((j - 1).factorial : ℝ) * ((n - (j - 1)).factorial : ℝ))) *
          (((k - j + m).factorial : ℝ) /
            ((2 : ℝ) ^ (k - j) * ((k - j).factorial : ℝ) * ((m - (k - j)).factorial : ℝ)))
        = ((-1 : ℝ) ^ (j - 1) *
            (((j - 1 + n).factorial : ℝ) /
              (((j - 1).factorial : ℝ) * ((n - (j - 1)).factorial : ℝ))) *
            (((k - j + m).factorial : ℝ) /
              (((k - j).factorial : ℝ) * ((m - (k - j)).factorial : ℝ)))) /
          ((2 : ℝ) ^ (j - 1) * (2 : ℝ) ^ (k - j)) := by ring
      _ = (1 / (2 : ℝ) ^ (k - 1)) *
            ((-1 : ℝ) ^ (j - 1) *
              (((j - 1 + n).factorial : ℝ) /
                (((j - 1).factorial : ℝ) * ((n - (j - 1)).factorial : ℝ))) *
              (((k - j + m).factorial : ℝ) /
                (((k - j).factorial : ℝ) * ((m - (k - j)).factorial : ℝ)))) := by
          rw [hpow]; ring
  rw [hsum, mul_assoc]

/-- Concise Heaviside representation of the overlap integral between `P_n` and `P_m^{(k)}`
for `1 ≤ k`:
`∫_{-1}^1 P_n(x) P_m^{(k)}(x) dx = θ(m - (k - 1) - n) [1 - (-1)^{n + m + k - 1}] (1 / 2^{k - 1})
  ∑_{j=1}^k (-1)^{j - 1} C(j - 1 + n, j - 1) (j - 1)! C(n, j - 1)
    C(k - j + m, k - j) (k - j)! C(m, k - j)`. -/
theorem integral_legendre_mul_iterate_derivative {n m k : ℕ} (hk : 1 ≤ k) :
    ∫ x in (-1 : ℝ)..1, (legendre n).eval x * ((derivative^[k]) (legendre m)).eval x =
      heaviside (((m : ℝ) - ((k : ℝ) - 1)) - (n : ℝ)) *
        (1 - (-1 : ℝ) ^ (n + m + k - 1)) * (1 / (2 : ℝ) ^ (k - 1)) *
        ∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j - 1) *
          (((j - 1 + n).choose (j - 1) * (j - 1).factorial * n.choose (j - 1) : ℕ) : ℝ) *
          (((k - j + m).choose (k - j) * (k - j).factorial * m.choose (k - j) : ℕ) : ℝ) := by
  rcases Nat.even_or_odd (n + m + k) with heven | hodd
  · rcases le_or_gt ((m : ℤ) - ((k : ℤ) - 1)) (n : ℤ) with hle | hlt
    · rw [integral_legendre_mul_iterate_derivative_eq_zero_of_le hle]
      have hθ : heaviside (((m : ℝ) - ((k : ℝ) - 1)) - (n : ℝ)) = 0 := by
        have h := heaviside_sub_intCast_of_le (a := (n : ℤ)) (b := (m : ℤ) - ((k : ℤ) - 1)) hle
        push_cast at h
        exact h
      rw [hθ, zero_mul, zero_mul, zero_mul]
    · have hθ : heaviside (((m : ℝ) - ((k : ℝ) - 1)) - (n : ℝ)) = 1 := by
        have h := heaviside_sub_intCast_of_lt (a := (n : ℤ)) (b := (m : ℤ) - ((k : ℤ) - 1)) hlt
        push_cast at h
        exact h
      rw [integral_legendre_mul_iterDeriv_iter_ibp n m k]
      have hcomm :
          ∫ x in (-1 : ℝ)..1, ((derivative^[k]) (legendre n)).eval x * (legendre m).eval x =
            ∫ x in (-1 : ℝ)..1, (legendre m).eval x * ((derivative^[k]) (legendre n)).eval x := by
        congr 1; ext x; ring
      have hdeg_rev : (n : ℤ) - ((k : ℤ) - 1) ≤ (m : ℤ) := by omega
      have hrem :
          ∫ x in (-1 : ℝ)..1, (legendre m).eval x * ((derivative^[k]) (legendre n)).eval x = 0 :=
        integral_legendre_mul_iterate_derivative_eq_zero_of_le hdeg_rev
      rw [hcomm, hrem, mul_zero, add_zero, boundaryTermZeroKth hk, hθ, one_mul]
  · rw [integral_legendre_mul_iterate_derivative_eq_zero_of_odd hodd]
    have heven' : Even (n + m + k - 1) := by
      obtain ⟨r, hr⟩ := hodd
      exact ⟨r, by omega⟩
    rw [one_sub_neg_one_pow_of_even heven', mul_zero, zero_mul, zero_mul]

/-- Specialization `k = 1` of `integral_legendre_mul_iterate_derivative`, recovering
`∫_{-1}^1 P_n(x) P_m^{(1)}(x) dx = θ(m - n) [1 - (-1)^{n + m}]`. -/
theorem integral_legendre_mul_iterate_derivative_one (n m : ℕ) :
    ∫ x in (-1 : ℝ)..1, (legendre n).eval x * ((derivative^[1]) (legendre m)).eval x =
      heaviside ((m : ℝ) - (n : ℝ)) * (1 - (-1 : ℝ) ^ (n + m)) := by
  rw [integral_legendre_mul_iterate_derivative (n := n) (m := m) (k := 1) le_rfl]
  have hIcc : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_singleton]
  simp only [Nat.cast_one, sub_self, sub_zero, zero_add, Nat.sub_self, pow_zero,
    Nat.choose_zero_right, Nat.factorial_zero, Nat.add_sub_cancel, mul_one, div_one]

/-- Specialization `k = 2` of `integral_legendre_mul_iterate_derivative`, recovering
`∫_{-1}^1 P_n(x) P_m^{(2)}(x) dx = θ([m - 1] - n) [1 - (-1)^{n + m + 1}] (m(m+1)/2 - n(n+1)/2)`. -/
theorem integral_legendre_mul_iterate_derivative_two_of_general (n m : ℕ) :
    ∫ x in (-1 : ℝ)..1, (legendre n).eval x * ((derivative^[2]) (legendre m)).eval x =
      heaviside (((m : ℝ) - 1) - (n : ℝ)) * (1 - (-1 : ℝ) ^ (n + m + 1)) *
        ((m : ℝ) * (m + 1) / 2 - (n : ℝ) * (n + 1) / 2) := by
  rw [integral_legendre_mul_iterate_derivative (n := n) (m := m) (k := 2) (by decide)]
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  have hsub21 : (2 : ℕ) - 1 = 1 := rfl
  have hsub22 : (2 : ℕ) - 2 = 0 := rfl
  rw [hsub21, hsub22]
  simp only [Nat.cast_ofNat, zero_add, pow_zero, one_mul, Nat.choose_zero_right,
    Nat.factorial_zero, mul_one, pow_one, Nat.factorial_one, Nat.choose_one_right,
    show 1 + m = m + 1 by omega, show 1 + n = n + 1 by omega,
    show n + m + 2 - 1 = n + m + 1 by omega]
  push_cast
  norm_num
  ring

/-- Complex Gamma-function ratio identity
`Γ(r + 1 + n) / (Γ(r + 1) * Γ(n - r + 1)) = C(n + r, r) * r! * C(n, r)`,
valid for all `n, r : ℕ` (including `n < r`, where the pole of `Γ` at `n - r + 1 ≤ 0` yields `0`
by Mathlib's `Complex.Gamma (-m) = 0` convention). -/
theorem complex_gamma_ratio_eq_choose (n r : ℕ) :
    Complex.Gamma ((r + 1 + n : ℕ) : ℂ) /
      (Complex.Gamma ((r + 1 : ℕ) : ℂ) *
        Complex.Gamma (((n : ℤ) - (r : ℤ) + 1 : ℤ) : ℂ)) =
      (((n + r).choose r * r.factorial * n.choose r : ℕ) : ℂ) := by
  have hnum : Complex.Gamma ((r + 1 + n : ℕ) : ℂ) = (((n + r).factorial : ℕ) : ℂ) := by
    have h := Complex.Gamma_nat_eq_factorial (n + r)
    rw [show ((n + r : ℕ) : ℂ) + 1 = ((r + 1 + n : ℕ) : ℂ) by push_cast; ring] at h
    exact h
  have hden1 : Complex.Gamma ((r + 1 : ℕ) : ℂ) = ((r.factorial : ℕ) : ℂ) := by
    have h := Complex.Gamma_nat_eq_factorial r
    rw [show (r : ℂ) + 1 = ((r + 1 : ℕ) : ℂ) by push_cast; ring] at h
    exact h
  rw [hnum, hden1]
  rcases le_or_gt r n with hrn | hnr
  · have hden2 :
        Complex.Gamma (((n : ℤ) - (r : ℤ) + 1 : ℤ) : ℂ) = (((n - r).factorial : ℕ) : ℂ) := by
      have h := Complex.Gamma_nat_eq_factorial (n - r)
      have harg : (((n - r : ℕ) : ℂ) + 1) = (((n : ℤ) - (r : ℤ) + 1 : ℤ) : ℂ) := by
        have hint : ((n - r : ℕ) : ℤ) + 1 = (n : ℤ) - (r : ℤ) + 1 := by omega
        exact_mod_cast hint
      rwa [harg] at h
    rw [hden2]
    have h1 : (n + r).choose r * r.factorial * n.factorial = (n + r).factorial := by
      simpa [Nat.add_sub_cancel] using
        Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ n + r)
    have h2 : n.choose r * r.factorial * (n - r).factorial = n.factorial :=
      Nat.choose_mul_factorial_mul_factorial hrn
    have hnat : (n + r).choose r * r.factorial * n.choose r * (r.factorial * (n - r).factorial) =
        (n + r).factorial := by
      calc (n + r).choose r * r.factorial * n.choose r * (r.factorial * (n - r).factorial)
          = (n + r).choose r * r.factorial * (n.choose r * r.factorial * (n - r).factorial) := by
              ring
        _ = (n + r).choose r * r.factorial * n.factorial := by rw [h2]
        _ = (n + r).factorial := h1
    have hcomplex : (((n + r).choose r * r.factorial * n.choose r : ℕ) : ℂ) *
        (((r.factorial : ℕ) : ℂ) * (((n - r).factorial : ℕ) : ℂ)) =
        (((n + r).factorial : ℕ) : ℂ) := by
      exact_mod_cast hnat
    have hden_ne : ((r.factorial : ℕ) : ℂ) * (((n - r).factorial : ℕ) : ℂ) ≠ 0 := by
      exact mul_ne_zero (Nat.cast_ne_zero.mpr r.factorial_ne_zero)
        (Nat.cast_ne_zero.mpr (n - r).factorial_ne_zero)
    rw [div_eq_iff hden_ne]
    exact hcomplex.symm
  · have hden2 : Complex.Gamma (((n : ℤ) - (r : ℤ) + 1 : ℤ) : ℂ) = 0 := by
      have harg : (((n : ℤ) - (r : ℤ) + 1 : ℤ) : ℂ) = -((r - n - 1 : ℕ) : ℂ) := by
        have hint : (n : ℤ) - (r : ℤ) + 1 = -((r - n - 1 : ℕ) : ℤ) := by omega
        exact_mod_cast hint
      rw [harg]
      exact Complex.Gamma_neg_nat_eq_zero (r - n - 1)
    rw [hden2, mul_zero, div_zero, Nat.choose_eq_zero_of_lt hnr]
    simp

private lemma complex_exp_I_mul_pi_mul_nat (N : ℕ) :
    Complex.exp (Complex.I * Real.pi * (N : ℂ)) = (-1 : ℂ) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have harg : Complex.I * Real.pi * ((N + 1 : ℕ) : ℂ) =
        Complex.I * Real.pi * (N : ℂ) + Real.pi * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_add, ih, Complex.exp_pi_mul_I, pow_succ]

/-- Complex Gamma-function representation of `∫_{-1}^1 P_n(x) P_m^{(k)}(x) dx` (`1 ≤ k`),
expressing `(-1)^m = exp(i π m)` and factorial ratios in terms of `Complex.Gamma`. -/
theorem integral_legendre_mul_iterate_derivative_gamma {n m k : ℕ} (hk : 1 ≤ k) :
    ((∫ x in (-1 : ℝ)..1,
        (legendre n).eval x * ((derivative^[k]) (legendre m)).eval x : ℝ) : ℂ) =
      (heaviside (((m : ℝ) - ((k : ℝ) - 1)) - (n : ℝ)) : ℂ) *
        (1 - Complex.exp (Complex.I * Real.pi * ((n + m + k - 1 : ℕ) : ℂ))) *
        (1 / (2 : ℂ) ^ (k - 1)) *
        ∑ j ∈ Finset.Icc 1 k,
          Complex.exp (Complex.I * Real.pi * ((j - 1 : ℕ) : ℂ)) *
          (Complex.Gamma ((j + n : ℕ) : ℂ) /
            (Complex.Gamma (j : ℂ) * Complex.Gamma (((n : ℤ) - (j : ℤ) + 2 : ℤ) : ℂ))) *
          (Complex.Gamma ((k - j + m + 1 : ℕ) : ℂ) /
            (Complex.Gamma ((k - j + 1 : ℕ) : ℂ) *
              Complex.Gamma (((m : ℤ) - ((k - j : ℕ) : ℤ) + 1 : ℤ) : ℂ))) := by
  rw [integral_legendre_mul_iterate_derivative hk]
  push_cast
  rw [complex_exp_I_mul_pi_mul_nat (n + m + k - 1)]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
  rw [complex_exp_I_mul_pi_mul_nat (j - 1)]
  have h1 :
      Complex.Gamma ((j : ℂ) + (n : ℂ)) /
        (Complex.Gamma (j : ℂ) * Complex.Gamma ((n : ℂ) - (j : ℂ) + 2)) =
      (((j - 1 + n).choose (j - 1) : ℕ) : ℂ) * (((j - 1).factorial : ℕ) : ℂ) *
        ((n.choose (j - 1) : ℕ) : ℂ) := by
    have h := complex_gamma_ratio_eq_choose n (j - 1)
    have ha : ((j - 1 + 1 + n : ℕ) : ℂ) = (j : ℂ) + (n : ℂ) := by
      have : j - 1 + 1 + n = j + n := by omega
      rw [this, Nat.cast_add]
    have hb : ((j - 1 + 1 : ℕ) : ℂ) = (j : ℂ) := by
      have : j - 1 + 1 = j := by omega
      exact_mod_cast this
    have hc : (((n : ℤ) - ((j - 1 : ℕ) : ℤ) + 1 : ℤ) : ℂ) =
        (n : ℂ) - (j : ℂ) + 2 := by
      have : (n : ℤ) - ((j - 1 : ℕ) : ℤ) + 1 = (n : ℤ) - (j : ℤ) + 2 := by omega
      rw [this]; push_cast; ring
    rw [ha, hb, hc, show n + (j - 1) = j - 1 + n by omega] at h
    push_cast at h
    exact h
  have h2 :
      Complex.Gamma (((k - j : ℕ) : ℂ) + (m : ℂ) + 1) /
        (Complex.Gamma (((k - j : ℕ) : ℂ) + 1) *
          Complex.Gamma ((m : ℂ) - ((k - j : ℕ) : ℂ) + 1)) =
      (((k - j + m).choose (k - j) : ℕ) : ℂ) * (((k - j).factorial : ℕ) : ℂ) *
        ((m.choose (k - j) : ℕ) : ℂ) := by
    have h := complex_gamma_ratio_eq_choose m (k - j)
    have ha : ((k - j + 1 + m : ℕ) : ℂ) = ((k - j : ℕ) : ℂ) + (m : ℂ) + 1 := by
      push_cast; ring
    have hb : ((k - j + 1 : ℕ) : ℂ) = ((k - j : ℕ) : ℂ) + 1 := by
      push_cast; ring
    have hc : (((m : ℤ) - ((k - j : ℕ) : ℤ) + 1 : ℤ) : ℂ) =
        (m : ℂ) - ((k - j : ℕ) : ℂ) + 1 := by
      push_cast; ring
    rw [ha, hb, hc, show m + (k - j) = k - j + m by omega] at h
    push_cast at h
    exact h
  rw [h1, h2]

end KthOrderDerivative

/-! ### Section 6: Overlap between $P_n^{(q)}$ and $P_m^{(k)}$ (`q + k ≥ 1`) -/

section GeneralQKDerivative

/-- Closed-form binomial-factorial evaluation of the `q`-step integration-by-parts boundary sum
for `∫_{-1}^1 P_n^{(q)}(x) P_m^{(k)}(x) dx`. -/
theorem boundaryTermGeneralQK (n m q k : ℕ) :
    (1 - (-1 : ℝ) ^ (n + m + k + q - 1)) *
      ∑ j ∈ Finset.Icc 1 q, (-1 : ℝ) ^ (j - 1) *
        ((derivative^[q - j]) (legendre n)).eval 1 *
        ((derivative^[k + j - 1]) (legendre m)).eval 1 =
    ((1 - (-1 : ℝ) ^ (n + m + k + q - 1)) / (2 : ℝ) ^ (k + q - 1)) *
      ∑ j ∈ Finset.Icc 1 q, (-1 : ℝ) ^ (j - 1) *
        (((q - j + n).choose (q - j) * (q - j).factorial * n.choose (q - j) : ℕ) : ℝ) *
        (((k + j - 1 + m).choose (k + j - 1) * (k + j - 1).factorial *
          m.choose (k + j - 1) : ℕ) : ℝ) := by
  have hsum :
      ∑ j ∈ Finset.Icc 1 q, (-1 : ℝ) ^ (j - 1) *
        ((derivative^[q - j]) (legendre n)).eval 1 *
        ((derivative^[k + j - 1]) (legendre m)).eval 1 =
      (1 / (2 : ℝ) ^ (k + q - 1)) *
        ∑ j ∈ Finset.Icc 1 q, (-1 : ℝ) ^ (j - 1) *
          (((q - j + n).choose (q - j) * (q - j).factorial * n.choose (q - j) : ℕ) : ℝ) *
          (((k + j - 1 + m).choose (k + j - 1) * (k + j - 1).factorial *
            m.choose (k + j - 1) : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hj1, hjq⟩ := Finset.mem_Icc.mp hj
    rw [iterate_derivative_legendre_eval_one_eq_choose n (q - j),
      iterate_derivative_legendre_eval_one_eq_choose m (k + j - 1),
      show n + (q - j) = q - j + n by omega, show m + (k + j - 1) = k + j - 1 + m by omega]
    have hpow : (2 : ℝ) ^ (q - j) * (2 : ℝ) ^ (k + j - 1) = (2 : ℝ) ^ (k + q - 1) := by
      rw [← pow_add, show q - j + (k + j - 1) = k + q - 1 by omega]
    calc (-1 : ℝ) ^ (j - 1) *
          ((((q - j + n).choose (q - j) * (q - j).factorial * n.choose (q - j) : ℕ) : ℝ) /
            (2 : ℝ) ^ (q - j)) *
          ((((k + j - 1 + m).choose (k + j - 1) * (k + j - 1).factorial *
            m.choose (k + j - 1) : ℕ) : ℝ) / (2 : ℝ) ^ (k + j - 1))
        = ((-1 : ℝ) ^ (j - 1) *
            (((q - j + n).choose (q - j) * (q - j).factorial * n.choose (q - j) : ℕ) : ℝ) *
            (((k + j - 1 + m).choose (k + j - 1) * (k + j - 1).factorial *
              m.choose (k + j - 1) : ℕ) : ℝ)) /
          ((2 : ℝ) ^ (q - j) * (2 : ℝ) ^ (k + j - 1)) := by ring
      _ = (1 / (2 : ℝ) ^ (k + q - 1)) *
            ((-1 : ℝ) ^ (j - 1) *
              (((q - j + n).choose (q - j) * (q - j).factorial * n.choose (q - j) : ℕ) : ℝ) *
              (((k + j - 1 + m).choose (k + j - 1) * (k + j - 1).factorial *
                m.choose (k + j - 1) : ℕ) : ℝ)) := by
          rw [hpow]; ring
  rw [hsum]
  ring

/-- General closed-form overlap integral between `P_n^{(q)}` and `P_m^{(k)}` on `[-1, 1]`
for `1 ≤ q + k`. -/
theorem integral_iterate_derivative_legendre_mul_iterate_derivative {n m q k : ℕ}
    (hqk : 1 ≤ q + k) :
    ∫ x in (-1 : ℝ)..1,
        ((derivative^[q]) (legendre n)).eval x * ((derivative^[k]) (legendre m)).eval x =
      ((1 - (-1 : ℝ) ^ (n + m + k + q - 1)) / (2 : ℝ) ^ (k + q - 1)) *
        (∑ j ∈ Finset.Icc 1 q, (-1 : ℝ) ^ (j - 1) *
          (((q - j + n).choose (q - j) * (q - j).factorial * n.choose (q - j) : ℕ) : ℝ) *
          (((k + j - 1 + m).choose (k + j - 1) * (k + j - 1).factorial *
            m.choose (k + j - 1) : ℕ) : ℝ) +
        (-1 : ℝ) ^ q * heaviside (((m : ℝ) - ((k + q : ℝ) - 1)) - (n : ℝ)) *
          ∑ j ∈ Finset.Icc 1 (k + q), (-1 : ℝ) ^ (j - 1) *
            (((j - 1 + n).choose (j - 1) * (j - 1).factorial * n.choose (j - 1) : ℕ) : ℝ) *
            (((k + q - j + m).choose (k + q - j) * (k + q - j).factorial *
              m.choose (k + q - j) : ℕ) : ℝ)) := by
  rw [integral_iterDeriv_legendre_iter_ibp n m q k,
    show n + m + q + k - 1 = n + m + k + q - 1 by omega, boundaryTermGeneralQK n m q k,
    integral_legendre_mul_iterate_derivative (n := n) (m := m) (k := k + q) (by omega)]
  push_cast
  ring_nf

/-- Specialization `q = 0` (`1 ≤ k`) of
`integral_iterate_derivative_legendre_mul_iterate_derivative`, recovering
`integral_legendre_mul_iterate_derivative`. -/
theorem integral_iterate_derivative_legendre_zero_left {n m k : ℕ} (hk : 1 ≤ k) :
    ∫ x in (-1 : ℝ)..1,
        ((derivative^[0]) (legendre n)).eval x * ((derivative^[k]) (legendre m)).eval x =
      heaviside (((m : ℝ) - ((k : ℝ) - 1)) - (n : ℝ)) *
        (1 - (-1 : ℝ) ^ (n + m + k - 1)) * (1 / (2 : ℝ) ^ (k - 1)) *
        ∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j - 1) *
          (((j - 1 + n).choose (j - 1) * (j - 1).factorial * n.choose (j - 1) : ℕ) : ℝ) *
          (((k - j + m).choose (k - j) * (k - j).factorial * m.choose (k - j) : ℕ) : ℝ) := by
  rw [integral_iterate_derivative_legendre_mul_iterate_derivative (q := 0) (k := k) (by omega)]
  have hk0 : k + 0 - 1 = k - 1 := rfl
  have hnk0 : n + m + k + 0 - 1 = n + m + k - 1 := rfl
  rw [hk0, hnk0]
  simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty, zero_add,
    pow_zero, one_mul, Nat.cast_zero, add_zero]
  ring_nf

/-- Specialization `(q, k) = (1, 1)` of
`integral_iterate_derivative_legendre_mul_iterate_derivative`, recovering
`((1 - (-1)^{n + m + 1}) / 2) * (m(m + 1) - θ(m - 1 - n) (m(m + 1) - n(n + 1)))`. -/
theorem integral_iterate_derivative_legendre_one_one (n m : ℕ) :
    ∫ x in (-1 : ℝ)..1,
        ((derivative^[1]) (legendre n)).eval x * ((derivative^[1]) (legendre m)).eval x =
      ((1 - (-1 : ℝ) ^ (n + m + 1)) / 2) *
        ((m : ℝ) * (m + 1) -
          heaviside (((m : ℝ) - 1) - (n : ℝ)) *
            ((m : ℝ) * (m + 1) - (n : ℝ) * (n + 1))) := by
  rw [integral_iterate_derivative_legendre_mul_iterate_derivative (q := 1) (k := 1) (by decide)]
  have hIcc1 : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
  have hIcc2 : Finset.Icc 1 (1 + 1) = ({1, 2} : Finset ℕ) := by decide
  rw [hIcc1, hIcc2, Finset.sum_singleton, Finset.sum_pair (by decide)]
  have hsub11 : (1 : ℕ) - 1 = 0 := rfl
  have hsub21 : (1 + 1 : ℕ) - 1 = 1 := rfl
  rw [hsub11, hsub21]
  simp only [Nat.cast_one, zero_add, pow_zero, one_mul, Nat.choose_zero_right,
    Nat.factorial_zero, mul_one, pow_one, Nat.factorial_one, Nat.choose_one_right,
    show n + m + 1 + 1 - 1 = n + m + 1 by omega,
    show 1 + m = m + 1 by omega, show 1 + n = n + 1 by omega]
  have h2 : (1 : ℝ) + 1 - 1 = 1 := by norm_num
  rw [h2]
  push_cast
  ring

/-- Specialization `(q, k) = (10, 3)` of
`integral_iterate_derivative_legendre_mul_iterate_derivative`. -/
theorem integral_iterate_derivative_legendre_ten_three (n m : ℕ) :
    ∫ x in (-1 : ℝ)..1,
        ((derivative^[10]) (legendre n)).eval x * ((derivative^[3]) (legendre m)).eval x =
      ((1 - (-1 : ℝ) ^ (n + m)) / (2 : ℝ) ^ 12) *
        (∑ j ∈ Finset.Icc 1 10, (-1 : ℝ) ^ (j - 1) *
          (((10 - j + n).choose (10 - j) * (10 - j).factorial * n.choose (10 - j) : ℕ) : ℝ) *
          (((j + 2 + m).choose (j + 2) * (j + 2).factorial * m.choose (j + 2) : ℕ) : ℝ) +
        heaviside (((m : ℝ) - 12) - (n : ℝ)) *
          ∑ j ∈ Finset.Icc 1 13, (-1 : ℝ) ^ (j - 1) *
            (((j - 1 + n).choose (j - 1) * (j - 1).factorial * n.choose (j - 1) : ℕ) : ℝ) *
            (((13 - j + m).choose (13 - j) * (13 - j).factorial * m.choose (13 - j) : ℕ) : ℝ)) := by
  rw [integral_iterate_derivative_legendre_mul_iterate_derivative (q := 10) (k := 3) (by decide)]
  have hpow_parity : (-1 : ℝ) ^ (n + m + 3 + 10 - 1) = (-1 : ℝ) ^ (n + m) := by
    have hexp : n + m + 3 + 10 - 1 = (n + m) + 12 := by omega
    rw [hexp, pow_add]
    norm_num
  have hpow10 : (-1 : ℝ) ^ (10 : ℕ) = 1 := by norm_num
  have h12 : ((3 : ℕ) : ℝ) + ((10 : ℕ) : ℝ) - 1 = 12 := by norm_num
  rw [hpow_parity, hpow10, one_mul, h12]
  congr 2

private def altIccSum (f : ℕ → ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => altIccSum f k + (-1 : ℤ) ^ k * (f (k + 1) : ℤ)

private lemma sum_Icc_one_eq_cast_altIccSum (f : ℕ → ℕ) (k : ℕ) :
    (∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j - 1) * (f j : ℝ)) = (altIccSum f k : ℝ) := by
  induction k with
  | zero => simp [altIccSum]
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp), ih]
    simp only [altIccSum, Nat.add_sub_cancel, Int.cast_add, Int.cast_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one, Int.cast_natCast]
    ring

private def tenThreeTerm (n m j : ℕ) : ℕ :=
  ((10 - j + n).choose (10 - j) * (10 - j).factorial * n.choose (10 - j)) *
    ((j + 2 + m).choose (j + 2) * (j + 2).factorial * m.choose (j + 2))

private lemma integral_ten_three_eval_of_odd_of_le_twelve {n m : ℕ}
    (hodd : Odd (n + m)) (hm : m ≤ 12) :
    ∫ x in (-1 : ℝ)..1,
        ((derivative^[10]) (legendre n)).eval x * ((derivative^[3]) (legendre m)).eval x =
      (2 / (2 : ℝ) ^ 12) * (altIccSum (tenThreeTerm n m) 10 : ℝ) := by
  rw [integral_iterate_derivative_legendre_ten_three n m, one_sub_neg_one_pow_of_odd hodd]
  have hθ : heaviside (((m : ℝ) - 12) - (n : ℝ)) = 0 := by
    have h := heaviside_sub_intCast_of_le (a := (n : ℤ)) (b := (m : ℤ) - 12) (by omega)
    push_cast at h
    exact h
  rw [hθ, zero_mul, add_zero, ← sum_Icc_one_eq_cast_altIccSum (tenThreeTerm n m) 10]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [tenThreeTerm]
  push_cast
  ring

/-- Exact benchmark integral `∫_{-1}^1 P_{10}^{(10)}(x) P_3^{(3)}(x) dx = 19641872250`. -/
theorem integral_iterate_derivative_legendre_ten_three_ten_three :
    ∫ x in (-1 : ℝ)..1,
        ((derivative^[10]) (legendre 10)).eval x * ((derivative^[3]) (legendre 3)).eval x =
      19641872250 := by
  rw [integral_ten_three_eval_of_odd_of_le_twelve (by decide) (by decide)]
  have hsum : altIccSum (tenThreeTerm 10 3) 10 = 40226554368000 := by decide
  have hsumR : (altIccSum (tenThreeTerm 10 3) 10 : ℝ) = (40226554368000 : ℤ) := by
    exact_mod_cast hsum
  rw [hsumR]
  norm_num

/-- Exact benchmark integral `∫_{-1}^1 P_{10}^{(10)}(x) P_5^{(3)}(x) dx = 137493105750`. -/
theorem integral_iterate_derivative_legendre_ten_three_ten_five :
    ∫ x in (-1 : ℝ)..1,
        ((derivative^[10]) (legendre 10)).eval x * ((derivative^[3]) (legendre 5)).eval x =
      137493105750 := by
  rw [integral_ten_three_eval_of_odd_of_le_twelve (by decide) (by decide)]
  have hsum : altIccSum (tenThreeTerm 10 5) 10 = 281585880576000 := by decide
  have hsumR : (altIccSum (tenThreeTerm 10 5) 10 : ℝ) = (281585880576000 : ℤ) := by
    exact_mod_cast hsum
  rw [hsumR]
  norm_num

/-- Exact benchmark integral `∫_{-1}^1 P_{11}^{(10)}(x) P_4^{(3)}(x) dx = 962451740250`. -/
theorem integral_iterate_derivative_legendre_ten_three_eleven_four :
    ∫ x in (-1 : ℝ)..1,
        ((derivative^[10]) (legendre 11)).eval x * ((derivative^[3]) (legendre 4)).eval x =
      962451740250 := by
  rw [integral_ten_three_eval_of_odd_of_le_twelve (by decide) (by decide)]
  have hsum : altIccSum (tenThreeTerm 11 4) 10 = 1971101164032000 := by decide
  have hsumR : (altIccSum (tenThreeTerm 11 4) 10 : ℝ) = (1971101164032000 : ℤ) := by
    exact_mod_cast hsum
  rw [hsumR]
  norm_num

end GeneralQKDerivative

end Papers.arxiv_2509_22904
