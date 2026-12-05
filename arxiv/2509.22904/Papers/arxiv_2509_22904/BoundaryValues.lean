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
public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerGenerating

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Boundary Evaluations of Iterated Derivatives of Legendre Polynomials (`arXiv:2509.22904v1`)

Formalizes Appendix A and Appendix B of Wunderlich, Joo, and Mokeev (`arXiv:2509.22904v1`),
establishing the closed-form right-endpoint evaluation
$$P_n^{(k)}(1) = \frac{(n + k)!}{2^k k! (n - k)!} \qquad (0 \le k \le n)$$
together with its unconditional binomial and double-factorial representations by two independent
methods:
1. **Recurrence and triangular uniqueness (Appendix A)**: differentiating the derivative recurrence
   for $P_n$ via Leibniz's rule (`iterate_derivative_legendre_recurrence`), evaluating at $x = 1$
   (`iterate_derivative_legendre_eval_one_recurrence`), verifying that the factorial formula
   `boundaryDerivFormula` solves the triangular recurrence (`boundaryDerivFormula_recurrence`,
   `boundaryDerivFormula_diag_recurrence`), and concluding by uniqueness on the triangular domain
   (`unique_triangular_recurrence`, `iterate_derivative_legendre_eval_one_of_le`).
2. **Generating-function and double-factorial derivation (Appendix B)**: identifying
   $C_n^{1/2} = P_n$ (`gegenbauerPoly_half_eq_legendre`) to obtain the Legendre generating function
   `hasSum_legendre_mul_pow`, differentiating the generating kernel $k$ times in $x$
   (`iteratedDeriv_inv_sqrt_one_sub_two_mul_add_sq`), expanding $(1 - t)^{-(2k+1)}$ at $t = 0$
   (`hasSum_inv_one_sub_pow`), relating $(2k)!$ and $(2k-1)!!$
   (`factorial_two_mul_eq_two_pow_mul_factorial_mul_doubleFactorial`), and matching power-series
   coefficients (`iterate_derivative_legendre_eval_one_of_le_via_genFun`).

## Main declarations

* `Papers.arxiv_2509_22904.iterate_derivative_legendre_recurrence`,
  `Papers.arxiv_2509_22904.iterate_derivative_legendre_eval_one_recurrence`,
  `Papers.arxiv_2509_22904.boundaryDerivFormula`,
  `Papers.arxiv_2509_22904.boundaryDerivFormula_def`,
  `Papers.arxiv_2509_22904.boundaryDerivFormula_recurrence`,
  `Papers.arxiv_2509_22904.boundaryDerivFormula_diag_recurrence`,
  `Papers.arxiv_2509_22904.unique_triangular_recurrence`,
  `Papers.arxiv_2509_22904.iterate_derivative_legendre_eval_one_of_le`,
  `Papers.arxiv_2509_22904.iterate_derivative_legendre_eval_one_eq_choose`,
  `Papers.arxiv_2509_22904.iterate_derivative_legendre_eval_one_eq_doubleFactorial`.
* `Papers.arxiv_2509_22904.gegenbauerPoly_half_eq_legendre`,
  `Papers.arxiv_2509_22904.hasSum_legendre_mul_pow`,
  `Papers.arxiv_2509_22904.iteratedDeriv_inv_sqrt_one_sub_two_mul_add_sq`,
  `Papers.arxiv_2509_22904.hasSum_inv_one_sub_pow`,
  `Papers.arxiv_2509_22904.factorial_two_mul_eq_two_pow_mul_factorial_mul_doubleFactorial`,
  `Papers.arxiv_2509_22904.iterate_derivative_legendre_eval_one_of_le_via_genFun`.

## Source correspondence

* `Note_on_LegendrePolynomials_arXiv.tex` (`arXiv:2509.22904v1`):
  - `\label{eq:RecursionDerivationI}`–`\label{eq:BoundaryValuekthDerivativeAppendix}`:
    Appendix A recurrence and uniqueness derivation.
  - `\label{eq:BoundaryValuekthDerivativeAppII}`–`\label{eq:DoubleFactReprProofII}`:
    Appendix B generating-function and double-factorial derivation.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_22904

noncomputable section

open Filter Polynomial Set
open scoped Nat Real Topology

/-! ### Appendix A: Recurrence Relation and Triangular Uniqueness -/

section AppendixA

private lemma iterate_derivative_X_mul (m : ℕ) (p : ℝ[X]) :
    derivative^[m] (X * p) = C (m : ℝ) * derivative^[m - 1] p + X * derivative^[m] p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases m with _ | r
    · simp
    · rw [Function.iterate_succ_apply' derivative (r + 1), ih, derivative_add, derivative_C_mul,
        derivative_mul, derivative_X, one_mul, Nat.add_sub_cancel,
        ← Function.iterate_succ_apply' derivative r,
        ← Function.iterate_succ_apply' derivative (r + 1)]
      have hc : C (((r + 1 + 1 : ℕ) : ℝ)) = C ((r + 1 : ℕ) : ℝ) + C 1 := by
        rw [← C_add]; congr 1; push_cast; ring
      rw [hc, map_one]; simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; ring

private lemma iterate_derivative_C_mul (m : ℕ) (a : ℝ) (p : ℝ[X]) :
    derivative^[m] (C a * p) = C a * derivative^[m] p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply' derivative m, ih, derivative_C_mul,
      ← Function.iterate_succ_apply' derivative m]

private lemma iterate_derivative_add (m : ℕ) (p q : ℝ[X]) :
    derivative^[m] (p + q) = derivative^[m] p + derivative^[m] q := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply' derivative m, ih, derivative_add,
      ← Function.iterate_succ_apply' derivative m, ← Function.iterate_succ_apply' derivative m]

/-- Iterated derivative recurrence for real Legendre polynomials: for `1 ≤ n` and `1 ≤ k`,
`P_n^{(k)}(X) = (n + k - 1) P_{n-1}^{(k-1)}(X) + X P_{n-1}^{(k)}(X)`. -/
theorem iterate_derivative_legendre_recurrence {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    derivative^[k] (legendre n) =
      C ((n : ℝ) + k - 1) * derivative^[k - 1] (legendre (n - 1)) +
        X * derivative^[k] (legendre (n - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = r + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [Function.iterate_succ_apply derivative r, derivative_legendre_succ m,
    iterate_derivative_add, iterate_derivative_C_mul, iterate_derivative_X_mul,
    ← Function.iterate_succ_apply derivative r]
  rcases r with _ | s
  · simp
  · rw [Nat.add_sub_cancel, ← Function.iterate_succ_apply derivative s]
    have hcoeff : C ((m : ℝ) + 1) + C ((s + 1 : ℕ) : ℝ) =
        C (((m + 1 : ℕ) : ℝ) + ((s + 1 + 1 : ℕ) : ℝ) - 1) := by
      rw [← C_add]; congr 1; push_cast; ring
    linear_combination derivative^[s + 1] (legendre m) * hcoeff

/-- Right-endpoint recurrence for iterated derivatives of real Legendre polynomials:
for `1 ≤ n` and `1 ≤ k`,
`P_n^{(k)}(1) = P_{n-1}^{(k)}(1) + (n + k - 1) P_{n-1}^{(k-1)}(1)`. -/
theorem iterate_derivative_legendre_eval_one_recurrence {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ((derivative^[k]) (legendre n)).eval 1 =
      ((derivative^[k]) (legendre (n - 1))).eval 1 +
        ((n : ℝ) + k - 1) * ((derivative^[k - 1]) (legendre (n - 1))).eval 1 := by
  have h := congr_arg (eval (1 : ℝ)) (iterate_derivative_legendre_recurrence hn hk)
  simp only [eval_add, eval_mul, eval_C, eval_X, one_mul] at h
  linarith

/-- Closed-form factorial expression `(n + k)! / (2^k k! (n - k)!)` for `P_n^{(k)}(1)`. -/
def boundaryDerivFormula (n k : ℕ) : ℝ :=
  ((n + k).factorial : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ) * ((n - k).factorial : ℝ))

/-- Definitional unfolding of `boundaryDerivFormula`. -/
lemma boundaryDerivFormula_def (n k : ℕ) :
    boundaryDerivFormula n k =
      ((n + k).factorial : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ) * ((n - k).factorial : ℝ)) :=
  rfl

/-- At `k = 0`, `boundaryDerivFormula n 0 = 1`. -/
@[simp]
theorem boundaryDerivFormula_zero_right (n : ℕ) : boundaryDerivFormula n 0 = 1 := by
  rw [boundaryDerivFormula_def]
  simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero]

private lemma cast_factorial_eq_mul_of_eq {a b c : ℕ} (h : a = b + 1) (hb : b = c) :
    ((a.factorial : ℕ) : ℝ) = (a : ℝ) * ((c.factorial : ℕ) : ℝ) := by
  subst hb
  have hnat : a.factorial = a * b.factorial := by
    conv_lhs => rw [h, Nat.factorial_succ]
    congr 1; omega
  exact_mod_cast hnat

/-- Interior recurrence step (`1 ≤ k < n`) satisfied by `boundaryDerivFormula`. -/
theorem boundaryDerivFormula_recurrence {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    boundaryDerivFormula (n - 1) k +
      ((n : ℝ) + k - 1) * boundaryDerivFormula (n - 1) (k - 1) =
      boundaryDerivFormula n k := by
  rw [boundaryDerivFormula_def, boundaryDerivFormula_def, boundaryDerivFormula_def]
  have hnum1 : (((n - 1 + k).factorial : ℕ) : ℝ) = (((n + k - 1).factorial : ℕ) : ℝ) := by
    rw [show n - 1 + k = n + k - 1 by omega]
  have hnum2 : (((n + k).factorial : ℕ) : ℝ) =
      ((n : ℝ) + k) * (((n + k - 1).factorial : ℕ) : ℝ) := by
    simpa [Nat.cast_add] using
      cast_factorial_eq_mul_of_eq (show n + k = (n + k - 1) + 1 by omega) rfl
  have hnum3 : (((n + k - 1).factorial : ℕ) : ℝ) =
      ((n : ℝ) + k - 1) * (((n - 1 + (k - 1)).factorial : ℕ) : ℝ) := by
    have h := cast_factorial_eq_mul_of_eq
      (show n + k - 1 = (n - 1 + (k - 1)) + 1 by omega) rfl
    rw [Nat.cast_sub (by omega : 1 ≤ n + k), Nat.cast_add, Nat.cast_one] at h
    exact h
  have hfk : ((k.factorial : ℕ) : ℝ) = (k : ℝ) * (((k - 1).factorial : ℕ) : ℝ) :=
    cast_factorial_eq_mul_of_eq (show k = (k - 1) + 1 by omega) rfl
  have hfnk : (((n - k).factorial : ℕ) : ℝ) =
      ((n : ℝ) - k) * (((n - 1 - k).factorial : ℕ) : ℝ) := by
    have h := cast_factorial_eq_mul_of_eq (show n - k = (n - 1 - k) + 1 by omega) rfl
    rwa [Nat.cast_sub (by omega : k ≤ n)] at h
  have hfnk2 : (((n - 1 - (k - 1)).factorial : ℕ) : ℝ) = (((n - k).factorial : ℕ) : ℝ) := by
    rw [show n - 1 - (k - 1) = n - k by omega]
  have hpow2 : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    ring
  rw [hnum1, hnum2, hnum3, hfk, hfnk2, hfnk, hpow2]
  have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnkne : ((n : ℝ) - k) ≠ 0 := by
    have : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hkn
    linarith
  field_simp [pow_ne_zero (k - 1) (two_ne_zero (α := ℝ)),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1)),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1 - k)), hkne, hnkne]
  ring

/-- Diagonal step (`k = n ≥ 1`) satisfied by `boundaryDerivFormula`. -/
theorem boundaryDerivFormula_diag_recurrence {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) + n - 1) * boundaryDerivFormula (n - 1) (n - 1) = boundaryDerivFormula n n := by
  rw [boundaryDerivFormula_def, boundaryDerivFormula_def]
  simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one]
  have hnum : (((n + n).factorial : ℕ) : ℝ) =
      (2 * (n : ℝ)) * (((n : ℝ) + n - 1) * (((n - 1 + (n - 1)).factorial : ℕ) : ℝ)) := by
    have h1 := cast_factorial_eq_mul_of_eq (show n + n = (2 * n - 1) + 1 by omega) rfl
    have h2 := cast_factorial_eq_mul_of_eq
      (show 2 * n - 1 = (2 * n - 2) + 1 by omega) (show 2 * n - 2 = n - 1 + (n - 1) by omega)
    rw [h2, Nat.cast_sub (by omega : 1 ≤ 2 * n)] at h1
    push_cast at h1 ⊢
    linear_combination h1
  have hfn : ((n.factorial : ℕ) : ℝ) = (n : ℝ) * (((n - 1).factorial : ℕ) : ℝ) :=
    cast_factorial_eq_mul_of_eq (show n = (n - 1) + 1 by omega) rfl
  have hpow2 : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    ring
  rw [hnum, hfn, hpow2]
  have hnne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [pow_ne_zero (n - 1) (two_ne_zero (α := ℝ)),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1)), hnne]

/-- Uniqueness on the triangular domain `k ≤ n` for solutions to the boundary-derivative
difference equation with prescribed `k = 0` values and vanishing above the diagonal `n < k`. -/
theorem unique_triangular_recurrence (f g : ℕ → ℕ → ℝ)
    (h0 : ∀ n : ℕ, f n 0 = g n 0)
    (hgt : ∀ n k : ℕ, n < k → f n k = 0 ∧ g n k = 0)
    (hf : ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → k ≤ n →
      f n k = f (n - 1) k + ((n : ℝ) + k - 1) * f (n - 1) (k - 1))
    (hg : ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → k ≤ n →
      g n k = g (n - 1) k + ((n : ℝ) + k - 1) * g (n - 1) (k - 1)) :
    ∀ n k : ℕ, k ≤ n → f n k = g n k := by
  intro n
  induction n with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    exact h0 0
  | succ n ih =>
    intro k hk
    rcases k with _ | k
    · exact h0 (n + 1)
    · rw [hf (n + 1) (k + 1) (by omega) (by omega) hk,
        hg (n + 1) (k + 1) (by omega) (by omega) hk, Nat.add_sub_cancel, Nat.add_sub_cancel]
      have h1 : f n k = g n k := ih k (by omega)
      have h2 : f n (k + 1) = g n (k + 1) := by
        rcases le_or_gt (k + 1) n with hle | hlt
        · exact ih (k + 1) hle
        · exact (hgt n (k + 1) hlt).1.trans (hgt n (k + 1) hlt).2.symm
      rw [h1, h2]

/-- Closed-form right-endpoint evaluation of iterated derivatives of Legendre polynomials:
for `k ≤ n`, `P_n^{(k)}(1) = (n + k)! / (2^k k! (n - k)!)`. -/
theorem iterate_derivative_legendre_eval_one_of_le {n k : ℕ} (hkn : k ≤ n) :
    ((derivative^[k]) (legendre n)).eval 1 =
      ((n + k).factorial : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
  let g : ℕ → ℕ → ℝ := fun m j ↦ if j ≤ m then boundaryDerivFormula m j else 0
  have hfg := unique_triangular_recurrence
    (fun m j ↦ ((derivative^[j]) (legendre m)).eval 1) g
    (fun m ↦ by
      dsimp only [g]
      rw [Function.iterate_zero_apply, ite_eq_left_iff.mpr (by omega),
        boundaryDerivFormula_zero_right, legendre_eval_one])
    (fun m j hmj ↦ ⟨iterate_derivative_legendre_eval_one_of_gt hmj,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hmj)⟩)
    (fun m j hm hj hjm ↦ iterate_derivative_legendre_eval_one_recurrence hm hj)
    (fun m j hm hj hjm ↦ by
      dsimp only [g]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hjm h,
        ite_eq_left_iff.mpr fun h ↦ absurd (by omega : j - 1 ≤ m - 1) h]
      rcases lt_or_eq_of_le hjm with hlt | rfl
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : j ≤ m - 1) h]
        exact (boundaryDerivFormula_recurrence hj hlt).symm
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega : ¬(j ≤ j - 1)), zero_add]
        exact (boundaryDerivFormula_diag_recurrence hm).symm)
    n k hkn
  simpa [g, hkn, boundaryDerivFormula_def] using hfg

/-- Unconditional binomial-factorial closed form for `P_n^{(k)}(1)` valid for all `n, k : ℕ`
(vanishing automatically when `n < k`):
`P_n^{(k)}(1) = (C(n + k, k) * k! * C(n, k)) / 2^k`. -/
theorem iterate_derivative_legendre_eval_one_eq_choose (n k : ℕ) :
    ((derivative^[k]) (legendre n)).eval 1 =
      (((n + k).choose k * k.factorial * n.choose k : ℕ) : ℝ) / (2 : ℝ) ^ k := by
  rcases le_or_gt k n with hkn | hnk
  · rw [iterate_derivative_legendre_eval_one_of_le hkn]
    have h1 : (n + k).choose k * k.factorial * n.factorial = (n + k).factorial := by
      simpa [Nat.add_sub_cancel] using Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n + k)
    have h2 : n.choose k * k.factorial * (n - k).factorial = n.factorial :=
      Nat.choose_mul_factorial_mul_factorial hkn
    have hnat : (n + k).choose k * k.factorial * n.choose k * (k.factorial * (n - k).factorial) =
        (n + k).factorial := by
      calc (n + k).choose k * k.factorial * n.choose k * (k.factorial * (n - k).factorial)
          = (n + k).choose k * k.factorial * (n.choose k * k.factorial * (n - k).factorial) := by
              ring
        _ = (n + k).choose k * k.factorial * n.factorial := by rw [h2]
        _ = (n + k).factorial := h1
    have hreal : (((n + k).choose k * k.factorial * n.choose k : ℕ) : ℝ) *
        ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) = ((n + k).factorial : ℝ) := by
      exact_mod_cast hnat
    rw [div_eq_div_iff (by positivity) (by positivity)]
    calc ((n + k).factorial : ℝ) * (2 : ℝ) ^ k
        = (((n + k).choose k * k.factorial * n.choose k : ℕ) : ℝ) *
            ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) * (2 : ℝ) ^ k := by rw [hreal]
      _ = (((n + k).choose k * k.factorial * n.choose k : ℕ) : ℝ) *
            ((2 : ℝ) ^ k * (k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by ring
  · rw [iterate_derivative_legendre_eval_one_of_gt hnk, Nat.choose_eq_zero_of_lt hnk]; simp

end AppendixA

/-! ### Appendix B: Generating-Function and Double-Factorial Derivation -/

section AppendixB

/-- Real Gegenbauer polynomials at parameter `λ = 1 / 2` coincide with classical Legendre
polynomials: `C_n^{1/2} = P_n`. -/
theorem gegenbauerPoly_half_eq_legendre (n : ℕ) :
    Polynomial.gegenbauerPoly ℝ (1 / 2) n = Polynomial.legendre n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      have hm2 : (C ((m : ℝ) + 2) : ℝ[X]) ≠ 0 := by
        rw [Ne, C_eq_zero]; exact_mod_cast Nat.succ_ne_zero (m + 1)
      apply mul_left_cancel₀ hm2
      rw [gegenbauerPoly_add_two, ih (m + 1) (by omega), ih m (by omega), legendre_mul_add_two m]
      have hden : (m : ℝ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
      have h1 : C ((m : ℝ) + 2) * C (2 * ((m : ℝ) + 1 + 1 / 2) / ((m : ℝ) + 2)) =
          C (2 * (m : ℝ) + 3) := by
        rw [← C_mul]; congr 1; field_simp [hden]; ring
      have h2 : C ((m : ℝ) + 2) * C (((m : ℝ) + 2 * (1 / 2)) / ((m : ℝ) + 2)) =
          C ((m : ℝ) + 1) := by
        rw [← C_mul]; congr 1; field_simp [hden]
      linear_combination (X * legendre (m + 1)) * h1 - legendre m * h2

/-- Generating function for classical Legendre polynomials: for `x ∈ [-1, 1]` and `|t| < 1`,
`HasSum (fun n ↦ P_n(x) * t^n) (1 / √(1 - 2 x t + t^2))`. -/
theorem hasSum_legendre_mul_pow {x t : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ (Polynomial.legendre n).eval x * t ^ n)
      (1 / Real.sqrt (1 - 2 * x * t + t ^ 2)) := by
  have h := Polynomial.hasSum_gegenbauerPoly_mul_pow (show (0 : ℝ) < 1 / 2 by norm_num) hx ht
  simp_rw [gegenbauerPoly_half_eq_legendre] at h
  have hxt : x * t ≤ |t| := (le_abs_self _).trans <| by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (abs_le.mpr hx) (abs_nonneg t)).trans_eq (one_mul _)
  have hq : 0 ≤ 1 - 2 * x * t + t ^ 2 := by
    have hsq : (1 - |t|) ^ 2 = 1 - 2 * |t| + t ^ 2 := by rw [sub_sq, sq_abs]; ring
    nlinarith [sq_nonneg (1 - |t|)]
  rwa [Real.rpow_neg hq, ← Real.sqrt_eq_rpow, ← one_div] at h

private lemma iteratedDeriv_inv_sqrt_rpow (k : ℕ) {x t : ℝ}
    (hpos : 0 < 1 - 2 * x * t + t ^ 2) :
    iteratedDeriv k (fun y : ℝ ↦ 1 / Real.sqrt (1 - 2 * y * t + t ^ 2)) x =
      ((Nat.doubleFactorial (2 * k - 1) : ℕ) : ℝ) * t ^ k *
        (1 - 2 * x * t + t ^ 2) ^ (-((2 * (k : ℝ) + 1) / 2)) := by
  induction k generalizing x with
  | zero =>
    simp only [iteratedDeriv_zero, Nat.zero_sub, Nat.doubleFactorial,
      Nat.cast_one, pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_add]
    rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow, one_div]
  | succ k ih =>
    have hQ_cont : Continuous (fun y : ℝ ↦ 1 - 2 * y * t + t ^ 2) :=
      (continuous_const.sub ((continuous_const.mul continuous_id).mul_const t)).add
        continuous_const
    have hnhds : iteratedDeriv k (fun y : ℝ ↦ 1 / Real.sqrt (1 - 2 * y * t + t ^ 2)) =ᶠ[𝓝 x]
        fun y : ℝ ↦ ((Nat.doubleFactorial (2 * k - 1) : ℕ) : ℝ) * t ^ k *
          (1 - 2 * y * t + t ^ 2) ^ (-((2 * (k : ℝ) + 1) / 2)) := by
      filter_upwards [(isOpen_lt continuous_const hQ_cont).mem_nhds hpos] with y hy
      exact ih hy
    rw [iteratedDeriv_succ, hnhds.deriv_eq]
    have hQd : HasDerivAt (fun y : ℝ ↦ 1 - 2 * y * t + t ^ 2) (-2 * t) x :=
      (((hasDerivAt_const x (1 : ℝ)).sub
        (((hasDerivAt_id x).const_mul 2).mul_const t)).add_const (t ^ 2)).congr_deriv (by ring)
    have hrp : HasDerivAt
        (fun y : ℝ ↦ (1 - 2 * y * t + t ^ 2) ^ (-((2 * (k : ℝ) + 1) / 2)))
        ((-((2 * (k : ℝ) + 1) / 2)) *
          (1 - 2 * x * t + t ^ 2) ^ (-((2 * (k : ℝ) + 1) / 2) - 1) * (-2 * t)) x :=
      (hQd.rpow_const (Or.inl hpos.ne')).congr_deriv (by ring)
    rw [(hrp.const_mul (((Nat.doubleFactorial (2 * k - 1) : ℕ) : ℝ) * t ^ k)).deriv]
    have hexp : -((2 * (k : ℝ) + 1) / 2) - 1 = -((2 * ((k + 1 : ℕ) : ℝ) + 1) / 2) := by
      push_cast; ring
    have hdf : (2 * k + 1) * Nat.doubleFactorial (2 * k - 1) =
        Nat.doubleFactorial (2 * (k + 1) - 1) := by
      rcases k with _ | m
      · rfl
      · rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
          show 2 * (m + 1 + 1) - 1 = (2 * m + 1) + 2 by omega, Nat.doubleFactorial_add_two]
        ring
    have hdf_real : ((2 * (k : ℝ) + 1) * ((Nat.doubleFactorial (2 * k - 1) : ℕ) : ℝ)) =
        ((Nat.doubleFactorial (2 * (k + 1) - 1) : ℕ) : ℝ) := by
      exact_mod_cast hdf
    rw [hexp, pow_succ t k]
    calc ((Nat.doubleFactorial (2 * k - 1) : ℕ) : ℝ) * t ^ k *
          ((-((2 * (k : ℝ) + 1) / 2)) *
            (1 - 2 * x * t + t ^ 2) ^ (-((2 * ((k + 1 : ℕ) : ℝ) + 1) / 2)) * (-2 * t))
        = ((2 * (k : ℝ) + 1) * ((Nat.doubleFactorial (2 * k - 1) : ℕ) : ℝ)) * (t ^ k * t) *
            (1 - 2 * x * t + t ^ 2) ^ (-((2 * ((k + 1 : ℕ) : ℝ) + 1) / 2)) := by ring
      _ = _ := by rw [hdf_real]

/-- `k`-th partial derivative of the Legendre generating kernel with respect to `x`:
`∂^k/∂x^k (1 / √(1 - 2 x t + t^2)) = (2k - 1)!! * t^k / √(1 - 2 x t + t^2)^{2k + 1}`. -/
theorem iteratedDeriv_inv_sqrt_one_sub_two_mul_add_sq (k : ℕ) {x t : ℝ}
    (hpos : 0 < 1 - 2 * x * t + t ^ 2) :
    iteratedDeriv k (fun y : ℝ ↦ 1 / Real.sqrt (1 - 2 * y * t + t ^ 2)) x =
      ((Nat.doubleFactorial (2 * k - 1) : ℕ) : ℝ) * t ^ k /
        Real.sqrt (1 - 2 * x * t + t ^ 2) ^ (2 * k + 1) := by
  set Q : ℝ := 1 - 2 * x * t + t ^ 2
  have hQ : 0 < Q := hpos
  rw [iteratedDeriv_inv_sqrt_rpow k hQ, Real.rpow_neg hQ.le, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast (Q ^ (1 / 2 : ℝ)) (2 * k + 1), ← Real.rpow_mul hQ.le, div_eq_mul_inv]
  congr 3; push_cast; ring

/-- Taylor series expansion of `(1 - t)^{-(2k + 1)}` around `t = 0` for `|t| < 1`:
`HasSum (fun m ↦ ((2k + m)! / (m! (2k)!)) * t^m) (1 / (1 - t)^{2k + 1})`. -/
theorem hasSum_inv_one_sub_pow (k : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun m : ℕ ↦
        (((2 * k + m).factorial : ℝ) / ((m.factorial : ℝ) * ((2 * k).factorial : ℝ))) * t ^ m)
      (1 / (1 - t) ^ (2 * k + 1)) := by
  have hball : -t ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_neg]
    exact ENNReal.ofReal_lt_one.mpr ht
  have hbin := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero
    (a := -((2 * k + 1 : ℕ) : ℝ))).hasSum hball
  have ht1 : 0 < 1 - t := by linarith [(abs_lt.mp ht).2]
  have hrhs : (1 + (0 + -t)) ^ (-((2 * k + 1 : ℕ) : ℝ)) = 1 / (1 - t) ^ (2 * k + 1) := by
    rw [zero_add, ← sub_eq_add_neg, Real.rpow_neg ht1.le, Real.rpow_natCast, one_div]
  rw [hrhs] at hbin
  refine hbin.congr_fun fun m ↦ ?_
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
  have hneg := Ring.choose_neg ((2 * k + 1 : ℕ) : ℝ) m
  rw [Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast] at hneg
  have hcho : Ring.choose (((2 * k + 1 : ℕ) : ℝ) + (m : ℝ) - 1) m =
      (((2 * k + m).choose m : ℕ) : ℝ) := by
    rw [show ((2 * k + 1 : ℕ) : ℝ) + (m : ℝ) - 1 = ((2 * k + m : ℕ) : ℝ) by push_cast; ring,
      Ring.choose_natCast]
  have hfac : (((2 * k + m).choose m : ℕ) : ℝ) =
      (((2 * k + m).factorial : ℝ) / ((m.factorial : ℝ) * ((2 * k).factorial : ℝ))) := by
    have hnat : (2 * k + m).choose m * m.factorial * (2 * k).factorial = (2 * k + m).factorial := by
      simpa [Nat.add_sub_cancel] using
        Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * k + m)
    have hreal : (((2 * k + m).choose m * m.factorial * (2 * k).factorial : ℕ) : ℝ) =
        ((2 * k + m).factorial : ℝ) := by
      exact_mod_cast hnat
    push_cast at hreal
    rw [eq_div_iff (by positivity)]
    linear_combination hreal
  rw [hneg, hcho, hfac, neg_eq_neg_one_mul t, mul_pow]
  have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [← mul_assoc ((-1 : ℝ) ^ m * _), mul_right_comm ((-1 : ℝ) ^ m), hsq, one_mul]

/-- Double-factorial identity `(2k)! = 2^k * k! * (2k - 1)!!`. -/
theorem factorial_two_mul_eq_two_pow_mul_factorial_mul_doubleFactorial (k : ℕ) :
    (2 * k).factorial = 2 ^ k * k.factorial * Nat.doubleFactorial (2 * k - 1) := by
  rcases k with _ | m
  · rfl
  · have h1 := Nat.factorial_eq_mul_doubleFactorial (2 * m + 1)
    have h2 := Nat.doubleFactorial_two_mul (m + 1)
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega] at h1
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, h1, h2]

/-- Unconditional integer closed form for `P_n^{(k)}(1)` valid for all `n, k : ℕ`:
`P_n^{(k)}(1) = (2k - 1)!! * C(n + k, 2k)`. -/
theorem iterate_derivative_legendre_eval_one_eq_doubleFactorial (n k : ℕ) :
    ((derivative^[k]) (legendre n)).eval 1 =
      ((Nat.doubleFactorial (2 * k - 1) * (n + k).choose (2 * k) : ℕ) : ℝ) := by
  rcases le_or_gt k n with hkn | hnk
  · rw [iterate_derivative_legendre_eval_one_of_le hkn]
    have hch : (n + k).choose (2 * k) * (2 * k).factorial * (n - k).factorial =
        (n + k).factorial := by
      simpa [show n + k - 2 * k = n - k by omega] using
        Nat.choose_mul_factorial_mul_factorial (by omega : 2 * k ≤ n + k)
    have hnat : Nat.doubleFactorial (2 * k - 1) * (n + k).choose (2 * k) *
        (2 ^ k * k.factorial * (n - k).factorial) = (n + k).factorial := by
      calc Nat.doubleFactorial (2 * k - 1) * (n + k).choose (2 * k) *
            (2 ^ k * k.factorial * (n - k).factorial)
          = (n + k).choose (2 * k) * (2 ^ k * k.factorial * Nat.doubleFactorial (2 * k - 1)) *
              (n - k).factorial := by ring
        _ = (n + k).choose (2 * k) * (2 * k).factorial * (n - k).factorial := by
              rw [← factorial_two_mul_eq_two_pow_mul_factorial_mul_doubleFactorial k]
        _ = (n + k).factorial := hch
    have hreal : ((Nat.doubleFactorial (2 * k - 1) * (n + k).choose (2 * k) : ℕ) : ℝ) *
        ((2 : ℝ) ^ k * (k.factorial : ℝ) * ((n - k).factorial : ℝ)) = ((n + k).factorial : ℝ) := by
      exact_mod_cast hnat
    rw [div_eq_iff (by positivity)]
    exact hreal.symm
  · rw [iterate_derivative_legendre_eval_one_of_gt hnk,
      Nat.choose_eq_zero_of_lt (by omega : n + k < 2 * k)]; simp

private lemma abs_legendre_eval_le_five_pow (n : ℕ) {y : ℝ} (hy : |y| ≤ 2) :
    |(legendre n).eval y| ≤ 5 ^ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp only [legendre_one, eval_X, pow_one]; linarith
    | m + 2 =>
      have hrec := congr_arg (eval y) (legendre_mul_add_two m)
      simp only [eval_mul, eval_sub, eval_C, eval_X] at hrec
      have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      have habs : ((m : ℝ) + 2) * |(legendre (m + 2)).eval y| ≤
          (2 * (m : ℝ) + 3) * 2 * 5 ^ (m + 1) + ((m : ℝ) + 1) * 5 ^ m := by
        rw [← abs_of_pos hm2, ← abs_mul, hrec]
        calc |(2 * (m : ℝ) + 3) * y * (legendre (m + 1)).eval y -
              ((m : ℝ) + 1) * (legendre m).eval y|
            ≤ |(2 * (m : ℝ) + 3) * y * (legendre (m + 1)).eval y| +
                |((m : ℝ) + 1) * (legendre m).eval y| := abs_sub _ _
          _ = (2 * (m : ℝ) + 3) * |y| * |(legendre (m + 1)).eval y| +
                ((m : ℝ) + 1) * |(legendre m).eval y| := by
              rw [abs_mul, abs_mul, abs_mul,
                abs_of_pos (by positivity : (0 : ℝ) < 2 * (m : ℝ) + 3),
                abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
          _ ≤ (2 * (m : ℝ) + 3) * 2 * 5 ^ (m + 1) + ((m : ℝ) + 1) * 5 ^ m := by gcongr
      have hpoly : (2 * (m : ℝ) + 3) * 2 * 5 ^ (m + 1) + ((m : ℝ) + 1) * 5 ^ m ≤
          ((m : ℝ) + 2) * 5 ^ (m + 2) := by
        rw [pow_succ (5 : ℝ) (m + 1), pow_succ (5 : ℝ) m]
        nlinarith [Nat.cast_nonneg (α := ℝ) m, pow_nonneg (by norm_num : (0 : ℝ) ≤ 5) m]
      nlinarith

private lemma abs_iterate_derivative_legendre_eval_le (m n : ℕ) {y : ℝ} (hy : |y| ≤ 2) :
    |((derivative^[m]) (legendre n)).eval y| ≤
      (((n + m).choose m * m.factorial : ℕ) : ℝ) * 5 ^ n := by
  suffices h : ∀ s m n : ℕ, n + m = s →
      |((derivative^[m]) (legendre n)).eval y| ≤
        (((n + m).choose m * m.factorial : ℕ) : ℝ) * 5 ^ n from h (n + m) m n rfl
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro m n hsum
    rcases m with _ | m'
    · simpa using abs_legendre_eval_le_five_pow n hy
    · rcases n with _ | n'
      · simp
      · have hrec := congr_arg (eval y)
          (iterate_derivative_legendre_recurrence (show 1 ≤ n' + 1 by omega)
            (show 1 ≤ m' + 1 by omega))
        simp only [eval_add, eval_mul, eval_C, eval_X, Nat.add_sub_cancel] at hrec
        have h1 := ih (n' + m') (by omega) m' n' rfl
        have h2 := ih (n' + (m' + 1)) (by omega) (m' + 1) n' rfl
        have hch_nat : (n' + m' + 1) * ((n' + m').choose m' * m'.factorial) =
            (n' + m' + 1).choose (m' + 1) * (m' + 1).factorial := by
          have ha := Nat.choose_mul_succ_eq (n' + m') m'
          have hb := Nat.choose_succ_right_eq (n' + m' + 1) m'
          calc (n' + m' + 1) * ((n' + m').choose m' * m'.factorial)
              = ((n' + m').choose m' * (n' + m' + 1)) * m'.factorial := by ring
            _ = ((n' + m' + 1).choose (m' + 1) * (m' + 1)) * m'.factorial := by rw [ha, ← hb]
            _ = (n' + m' + 1).choose (m' + 1) * (m' + 1).factorial := by
                rw [Nat.factorial_succ]; ring
        have hch_real : (((n' + 1 : ℕ) : ℝ) + ((m' + 1 : ℕ) : ℝ) - 1) *
            (((n' + m').choose m' * m'.factorial : ℕ) : ℝ) =
            (((n' + m' + 1).choose (m' + 1) * (m' + 1).factorial : ℕ) : ℝ) := by
          have h : ((n' + m' + 1 : ℕ) : ℝ) * (((n' + m').choose m' * m'.factorial : ℕ) : ℝ) =
              (((n' + m' + 1).choose (m' + 1) * (m' + 1).factorial : ℕ) : ℝ) := by
            exact_mod_cast hch_nat
          convert h using 2; push_cast; ring
        have hmono : (((n' + m' + 1).choose (m' + 1) * (m' + 1).factorial : ℕ) : ℝ) ≤
            (((n' + 1 + (m' + 1)).choose (m' + 1) * (m' + 1).factorial : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_le_mul_right _
            (Nat.choose_le_choose (m' + 1) (by omega : n' + m' + 1 ≤ n' + 1 + (m' + 1)))
        have hcoeff_nn : (0 : ℝ) ≤ ((n' + 1 : ℕ) : ℝ) + ((m' + 1 : ℕ) : ℝ) - 1 := by
          push_cast; linarith [Nat.cast_nonneg (α := ℝ) n', Nat.cast_nonneg (α := ℝ) m']
        rw [hrec]
        calc |(((n' + 1 : ℕ) : ℝ) + ((m' + 1 : ℕ) : ℝ) - 1) *
              ((derivative^[m']) (legendre n')).eval y +
              y * ((derivative^[m' + 1]) (legendre n')).eval y|
            ≤ (((n' + 1 : ℕ) : ℝ) + ((m' + 1 : ℕ) : ℝ) - 1) *
                |((derivative^[m']) (legendre n')).eval y| +
                |y| * |((derivative^[m' + 1]) (legendre n')).eval y| := by
              refine (abs_add_le _ _).trans ?_
              rw [abs_mul, abs_mul, abs_of_nonneg hcoeff_nn]
          _ ≤ (((n' + 1 : ℕ) : ℝ) + ((m' + 1 : ℕ) : ℝ) - 1) *
                ((((n' + m').choose m' * m'.factorial : ℕ) : ℝ) * 5 ^ n') +
                2 * ((((n' + (m' + 1)).choose (m' + 1) * (m' + 1).factorial : ℕ) : ℝ) *
                  5 ^ n') :=
              add_le_add (mul_le_mul_of_nonneg_left h1 hcoeff_nn)
                (mul_le_mul hy h2 (abs_nonneg _) (by norm_num))
          _ = 3 * (((n' + m' + 1).choose (m' + 1) * (m' + 1).factorial : ℕ) : ℝ) * 5 ^ n' := by
              rw [show n' + (m' + 1) = n' + m' + 1 by omega]
              linear_combination (5 : ℝ) ^ n' * hch_real
          _ ≤ 5 * (((n' + 1 + (m' + 1)).choose (m' + 1) * (m' + 1).factorial : ℕ) : ℝ) *
                5 ^ n' := by gcongr; norm_num
          _ = (((n' + 1 + (m' + 1)).choose (m' + 1) * (m' + 1).factorial : ℕ) : ℝ) *
                5 ^ (n' + 1) := by rw [pow_succ (5 : ℝ) n']; ring

private lemma summable_legendre_deriv_bound (m : ℕ) {t : ℝ} (ht : |t| < 1 / 20) :
    Summable (fun n : ℕ ↦
      (((n + m).choose m * m.factorial : ℕ) : ℝ) * 5 ^ n * |t| ^ n) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (by positivity) (by linarith : 10 * |t| < 1)).mul_left
      ((2 : ℝ) ^ m * (m.factorial : ℝ)))
  have hch : (((n + m).choose m : ℕ) : ℝ) ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ n := by
    have hnat : (n + m).choose m ≤ 2 ^ m * 2 ^ n := by
      rw [← pow_add, add_comm m n]; exact Nat.choose_le_two_pow (n + m) m
    exact_mod_cast hnat
  calc (((n + m).choose m * m.factorial : ℕ) : ℝ) * 5 ^ n * |t| ^ n
      = (((n + m).choose m : ℕ) : ℝ) * (m.factorial : ℝ) * (5 ^ n * |t| ^ n) := by push_cast; ring
    _ ≤ ((2 : ℝ) ^ m * (2 : ℝ) ^ n) * (m.factorial : ℝ) * (5 ^ n * |t| ^ n) := by gcongr
    _ = (2 : ℝ) ^ m * (m.factorial : ℝ) * (10 * |t|) ^ n := by
          rw [show (10 : ℝ) = 2 * 5 by norm_num, mul_pow, mul_pow]; ring

private lemma iteratedDeriv_tsum_legendre_eq (k : ℕ) {t : ℝ} (ht : |t| < 1 / 20) :
    ∀ x ∈ Ioo (1 / 2 : ℝ) (3 / 2),
      iteratedDeriv k (fun y : ℝ ↦ ∑' n : ℕ, (legendre n).eval y * t ^ n) x =
        ∑' n : ℕ, ((derivative^[k]) (legendre n)).eval x * t ^ n := by
  induction k with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hx
    have hnhds : iteratedDeriv k (fun y : ℝ ↦ ∑' n : ℕ, (legendre n).eval y * t ^ n) =ᶠ[𝓝 x]
        fun y : ℝ ↦ ∑' n : ℕ, ((derivative^[k]) (legendre n)).eval y * t ^ n := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy; exact ih y hy
    rw [iteratedDeriv_succ, hnhds.deriv_eq]
    let g : ℕ → ℝ → ℝ := fun n y ↦ ((derivative^[k]) (legendre n)).eval y * t ^ n
    let g' : ℕ → ℝ → ℝ := fun n y ↦ ((derivative^[k + 1]) (legendre n)).eval y * t ^ n
    have hg0 : Summable fun n : ℕ ↦ g n 1 :=
      Summable.of_norm_bounded (summable_legendre_deriv_bound k ht) fun n ↦ by
        dsimp only [g]; rw [Real.norm_eq_abs, abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_right
          (abs_iterate_derivative_legendre_eval_le k n (by norm_num)) (by positivity)
    exact (hasDerivAt_tsum_of_isPreconnected (g := g) (g' := g')
      (summable_legendre_deriv_bound (k + 1) ht) isOpen_Ioo
      (convex_Ioo (1 / 2 : ℝ) (3 / 2)).isPreconnected
      (fun n y _ ↦ by
        dsimp only [g, g']
        have hp := Polynomial.hasDerivAt ((derivative^[k]) (legendre n)) y
        rw [← Function.iterate_succ_apply' derivative k] at hp
        exact hp.mul_const (t ^ n))
      (fun n y hy ↦ by
        dsimp only [g']; rw [Real.norm_eq_abs, abs_mul, abs_pow]
        have hy2 : |y| ≤ 2 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
        exact mul_le_mul_of_nonneg_right (abs_iterate_derivative_legendre_eval_le (k + 1) n hy2)
          (by positivity))
      (show (1 : ℝ) ∈ Ioo (1 / 2 : ℝ) (3 / 2) by norm_num) hg0 hx).deriv

private lemma hasSum_legendre_iterDeriv_eval_one_genFun (k : ℕ) {t : ℝ} (ht : |t| < 1 / 20) :
    HasSum (fun n : ℕ ↦ ((derivative^[k]) (legendre n)).eval 1 * t ^ n)
      (((Nat.doubleFactorial (2 * k - 1) : ℕ) : ℝ) * t ^ k / (1 - t) ^ (2 * k + 1)) := by
  let F : ℝ → ℝ := fun y ↦ ∑' n : ℕ, (legendre n).eval y * t ^ n
  let G : ℝ → ℝ := fun y ↦ 1 / Real.sqrt (1 - 2 * y * t + t ^ 2)
  have hQ_pos : ∀ y ∈ Ioo (1 / 2 : ℝ) (3 / 2), 0 < 1 - 2 * y * t + t ^ 2 := by
    intro y hy
    have hyt : |2 * y * t| ≤ 3 * |t| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hy3 : |y| ≤ 3 / 2 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      nlinarith [abs_nonneg t]
    have hlt : 2 * y * t ≤ 3 * |t| := (le_abs_self _).trans hyt
    nlinarith [sq_nonneg t, (abs_lt.mp ht).2]
  have hFG_eq : ∀ y ∈ Ioo (1 / 2 : ℝ) 1, iteratedDeriv k F y = iteratedDeriv k G y := by
    intro y hy
    have hnhds : F =ᶠ[𝓝 y] G := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
      exact (hasSum_legendre_mul_pow ⟨by linarith [hz.1], by linarith [hz.2]⟩
        (by linarith : |t| < 1)).tsum_eq
    exact hnhds.iteratedDeriv_eq k
  have hF_cont : ContinuousAt (iteratedDeriv k F) 1 := by
    have hcongr : iteratedDeriv k F =ᶠ[𝓝 (1 : ℝ)]
        fun y : ℝ ↦ ∑' n : ℕ, ((derivative^[k]) (legendre n)).eval y * t ^ n := by
      filter_upwards [isOpen_Ioo.mem_nhds (show (1 : ℝ) ∈ Ioo (1 / 2 : ℝ) (3 / 2) by norm_num)]
        with y hy; exact iteratedDeriv_tsum_legendre_eq k ht y hy
    refine ContinuousAt.congr ?_ hcongr.symm
    refine (continuousOn_tsum (fun n ↦
        (((derivative^[k]) (legendre n)).continuous.mul continuous_const).continuousOn)
      (summable_legendre_deriv_bound k ht) fun n y hy ↦ ?_).continuousAt
      (isOpen_Ioo.mem_nhds (show (1 : ℝ) ∈ Ioo (1 / 2 : ℝ) (3 / 2) by norm_num))
    dsimp only [Pi.mul_apply]; rw [Real.norm_eq_abs, abs_mul, abs_pow]
    have hy2 : |y| ≤ 2 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact mul_le_mul_of_nonneg_right (abs_iterate_derivative_legendre_eval_le k n hy2)
      (by positivity)
  have hG_cont : ContinuousAt (iteratedDeriv k G) 1 := by
    have hcongr : iteratedDeriv k G =ᶠ[𝓝 (1 : ℝ)]
        fun y : ℝ ↦ ((Nat.doubleFactorial (2 * k - 1) : ℕ) : ℝ) * t ^ k *
          (1 - 2 * y * t + t ^ 2) ^ (-((2 * (k : ℝ) + 1) / 2)) := by
      filter_upwards [isOpen_Ioo.mem_nhds (show (1 : ℝ) ∈ Ioo (1 / 2 : ℝ) (3 / 2) by norm_num)]
        with y hy; exact iteratedDeriv_inv_sqrt_rpow k (hQ_pos y hy)
    refine ContinuousAt.congr ?_ hcongr.symm
    have hQ_cont : Continuous (fun y : ℝ ↦ 1 - 2 * y * t + t ^ 2) :=
      (continuous_const.sub ((continuous_const.mul continuous_id).mul_const t)).add
        continuous_const
    exact (hQ_cont.continuousAt.rpow_const
      (Or.inl (hQ_pos 1 (by norm_num)).ne')).const_mul _
  have h1_eq : iteratedDeriv k F 1 = iteratedDeriv k G 1 := by
    let seq : ℕ → ℝ := fun m ↦ 1 - 1 / ((m : ℝ) + 4)
    have hmem : ∀ m : ℕ, seq m ∈ Ioo (1 / 2 : ℝ) 1 := fun m ↦ by
      dsimp only [seq]
      have hm4 : (4 : ℝ) ≤ (m : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      exact ⟨by linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hm4],
        by linarith [one_div_pos.mpr (by linarith : (0 : ℝ) < (m : ℝ) + 4)]⟩
    have htend : Tendsto seq atTop (𝓝 (1 : ℝ)) := by
      have h0 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 4)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [seq] using tendsto_const_nhds.sub h0
    exact tendsto_nhds_unique (hF_cont.tendsto.comp htend)
      ((hG_cont.tendsto.comp htend).congr fun m ↦ (hFG_eq (seq m) (hmem m)).symm)
  have hF1 : iteratedDeriv k F 1 = ∑' n : ℕ, ((derivative^[k]) (legendre n)).eval 1 * t ^ n :=
    iteratedDeriv_tsum_legendre_eq k ht 1 (by norm_num)
  have hG1 : iteratedDeriv k G 1 =
      ((Nat.doubleFactorial (2 * k - 1) : ℕ) : ℝ) * t ^ k / (1 - t) ^ (2 * k + 1) := by
    rw [iteratedDeriv_inv_sqrt_one_sub_two_mul_add_sq k (hQ_pos 1 (by norm_num))]
    have h1t : 0 < 1 - t := by linarith [(abs_lt.mp ht).2]
    rw [show 1 - 2 * 1 * t + t ^ 2 = (1 - t) ^ 2 by ring, Real.sqrt_sq h1t.le]
  have hsum : Summable (fun n : ℕ ↦ ((derivative^[k]) (legendre n)).eval 1 * t ^ n) :=
    Summable.of_norm_bounded (summable_legendre_deriv_bound k ht) fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_right
        (abs_iterate_derivative_legendre_eval_le k n (by norm_num)) (by positivity)
  have hsum2 : HasSum (fun n : ℕ ↦ ((derivative^[k]) (legendre n)).eval 1 * t ^ n)
      (iteratedDeriv k F 1) := hF1 ▸ hsum.hasSum
  rwa [h1_eq, hG1] at hsum2

private lemma coeff_eq_of_hasSum_ball {a b : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (h : ∀ t : ℝ, |t| < r → HasSum (fun n : ℕ ↦ a n * t ^ n) (∑' n : ℕ, b n * t ^ n) ∧
      Summable (fun n : ℕ ↦ b n * t ^ n)) :
    ∀ n : ℕ, a n = b n := by
  let c : ℕ → ℝ := fun n ↦ a n - b n
  have hc : ∀ t : ℝ, |t| < r → HasSum (fun n : ℕ ↦ c n * t ^ n) 0 := fun t ht ↦ by
    have hsub := (h t ht).1.sub (h t ht).2.hasSum
    rw [sub_self] at hsub; exact hsub.congr_fun fun n ↦ by dsimp only [c]; ring
  suffices hzero : ∀ n : ℕ, c n = 0 from fun n ↦ sub_eq_zero.mp (hzero n)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hshift : ∀ t : ℝ, |t| < r → HasSum (fun m : ℕ ↦ c (m + n) * t ^ (m + n)) 0 := by
      intro t ht
      have h1 := (hasSum_nat_add_iff' n).mpr (hc t ht)
      have hfin : ∑ m ∈ Finset.range n, c m * t ^ m = 0 :=
        Finset.sum_eq_zero fun m hm ↦ by rw [ih m (Finset.mem_range.mp hm), zero_mul]
      rwa [hfin, sub_zero] at h1
    have hdiv : ∀ t : ℝ, t ≠ 0 → |t| < r → HasSum (fun m : ℕ ↦ c (m + n) * t ^ m) 0 := by
      intro t ht0 ht
      have hmul := (hshift t ht).mul_left ((t ^ n)⁻¹)
      rw [mul_zero] at hmul
      exact hmul.congr_fun fun m ↦ by
        have htn : t ^ n ≠ 0 := pow_ne_zero n ht0; rw [pow_add]; field_simp [htn]
    have hbound : Summable (fun m : ℕ ↦ |c (m + n)| * (r / 2) ^ m) := by
      have hs := (hshift (r / 2) (by rw [abs_of_pos (by positivity)]; linarith)).summable
      have hs_abs : Summable (fun m : ℕ ↦ |c (m + n)| * (r / 2) ^ n * (r / 2) ^ m) :=
        hs.abs.congr fun m ↦ by
          rw [abs_mul, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < r / 2), pow_add]; ring
      have hpos_rn : (0 : ℝ) < (r / 2) ^ n := pow_pos (by positivity) n
      exact (hs_abs.mul_right (((r / 2) ^ n)⁻¹)).congr fun m ↦ by field_simp [hpos_rn.ne']
    let g : ℝ → ℝ := fun t ↦ ∑' m : ℕ, c (m + n) * t ^ m
    have hg_cont : ContinuousOn g (Metric.ball (0 : ℝ) (r / 2)) :=
      continuousOn_tsum (fun m ↦ (continuous_const.mul (continuous_pow m)).continuousOn) hbound
        fun m t ht ↦ by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
          rw [Real.norm_eq_abs, abs_mul, abs_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) ht.le m) (abs_nonneg _)
    let seq : ℕ → ℝ := fun k ↦ (r / 4) / ((k : ℝ) + 1)
    have hseq_ball : ∀ k : ℕ, seq k ∈ Metric.ball (0 : ℝ) (r / 2) := fun k ↦ by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]; dsimp only [seq]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [abs_of_pos (by positivity)]
      linarith [div_le_self (by positivity : 0 ≤ r / 4) hk1]
    have hseq_zero : ∀ k : ℕ, g (seq k) = 0 := fun k ↦ by
      have hne : seq k ≠ 0 := by dsimp only [seq]; positivity
      have hlt : |seq k| < r := by
        have hb := hseq_ball k; rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hb; linarith
      exact (hdiv (seq k) hne hlt).tsum_eq
    have htend : Tendsto seq atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hg0 : g 0 = 0 := tendsto_nhds_unique
      ((hg_cont.continuousAt (Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self (by positivity)))).tendsto.comp htend)
      (tendsto_const_nhds.congr fun k ↦ (hseq_zero k).symm)
    have hg0_eval : g 0 = c n := by
      dsimp only [g]; rw [tsum_eq_single 0]; · simp
      · intro m hm; simp [zero_pow hm]
    linarith

/-- Generating-function proof of the closed-form right-endpoint evaluation of iterated
derivatives of Legendre polynomials: for `k ≤ n`,
`P_n^{(k)}(1) = (n + k)! / (2^k k! (n - k)!)`. -/
theorem iterate_derivative_legendre_eval_one_of_le_via_genFun {n k : ℕ} (hkn : k ≤ n) :
    ((derivative^[k]) (legendre n)).eval 1 =
      ((n + k).factorial : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
  let b : ℕ → ℝ := fun m ↦
    if k ≤ m then ((Nat.doubleFactorial (2 * k - 1) : ℕ) : ℝ) *
      (((m + k).factorial : ℝ) / (((m - k).factorial : ℝ) * ((2 * k).factorial : ℝ)))
    else 0
  have hb_hasSum : ∀ t : ℝ, |t| < 1 / 20 →
      HasSum (fun m : ℕ ↦ b m * t ^ m)
        (((Nat.doubleFactorial (2 * k - 1) : ℕ) : ℝ) * t ^ k / (1 - t) ^ (2 * k + 1)) := by
    intro t ht
    rw [← hasSum_nat_add_iff' k]
    have hfin : ∑ m ∈ Finset.range k, b m * t ^ m = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by simp [b, not_le.mpr (Finset.mem_range.mp hm)]
    rw [hfin, sub_zero, div_eq_mul_one_div]
    refine ((hasSum_inv_one_sub_pow k (by linarith : |t| < 1)).mul_left
      (((Nat.doubleFactorial (2 * k - 1) : ℕ) : ℝ) * t ^ k)).congr_fun fun m ↦ ?_
    dsimp only [b]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : k ≤ m + k) h,
      show m + k + k = 2 * k + m by omega, show m + k - k = m by omega, pow_add]
    ring
  have hcoeff := coeff_eq_of_hasSum_ball (show (0 : ℝ) < 1 / 20 by norm_num) (fun t ht ↦
    ⟨by rw [(hb_hasSum t ht).tsum_eq]; exact hasSum_legendre_iterDeriv_eval_one_genFun k ht,
      (hb_hasSum t ht).summable⟩) n
  dsimp only [b] at hcoeff
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hkn h] at hcoeff
  have hdf : (((2 * k).factorial : ℕ) : ℝ) =
      (2 : ℝ) ^ k * (k.factorial : ℝ) * ((Nat.doubleFactorial (2 * k - 1) : ℕ) : ℝ) := by
    exact_mod_cast factorial_two_mul_eq_two_pow_mul_factorial_mul_doubleFactorial k
  rw [hcoeff, hdf]
  field_simp [Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos (2 * k - 1)).ne',
    pow_ne_zero k (two_ne_zero (α := ℝ)), Nat.cast_ne_zero.mpr k.factorial_ne_zero,
    Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero]

end AppendixB

end

end Papers.arxiv_2509_22904
