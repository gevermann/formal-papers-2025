module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae san Kim, Jongkyum Kwon,
   Kyo-Shin Hwang, "Recurrence relations for harmonic and derangement numbers",
   arXiv:2509.10404, https://arxiv.org/abs/2509.10404. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10404.Defs
public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Bivariate Taylor-Shift Generating Series and Derangement Recurrence (Theorem 2.1)

This module formalizes the bivariate formal power series Taylor-shift operator
$\mathcal{T}(A)(X, Y) = \sum_{m=0}^{\infty} \left(\frac{d^m}{dX^m} A(X)\right) \frac{Y^m}{m!}
= \sum_{m,n=0}^{\infty} \binom{n+m}{m} a_{n+m} X^n Y^m$ in `PowerSeries (R⟦X⟧)`,
derives Equation `(14)` for the derangement exponential generating function, and proves
Theorem 2.1 of Kim, Kim, Kwon, and Hwang (`arXiv:2509.10404`).

## Main declarations

- `Papers.arxiv_2509_10404.taylorShift`, `Papers.arxiv_2509_10404.coeff_taylorShift`,
  `Papers.arxiv_2509_10404.coeff_coeff_taylorShift`, `Papers.arxiv_2509_10404.taylorShift_add`,
  `Papers.arxiv_2509_10404.taylorShift_mul`,
  `Papers.arxiv_2509_10404.taylorShift_one_sub_X`: formal bivariate Taylor-shift operator
  $A(X) \mapsto A(X + Y)$ in `PowerSeries (R⟦X⟧)` and its Leibniz multiplicativity.
- `Papers.arxiv_2509_10404.invOneSub_bivSeries`,
  `Papers.arxiv_2509_10404.taylorShift_invOneSub`,
  `Papers.arxiv_2509_10404.coeff_invOneSub_pow`,
  `Papers.arxiv_2509_10404.taylorShift_exp_neg`: bivariate generating-series identities for
  $(1 - X - Y)^{-1} = (1 - X)^{-1} (1 - Y / (1 - X))^{-1}$ and $e^{-(X + Y)} = e^{-X} e^{-Y}$.
- `Papers.arxiv_2509_10404.taylorShift_derangementGenSeries`: Equation `(14)` bivariate
  generating-series factorization for `derangementGenSeries R`.
- `Papers.arxiv_2509_10404.inv_factorial_mul_numDerangements_add`,
  `Papers.arxiv_2509_10404.inv_factorial_mul_numDerangements_add_rat`,
  `Papers.arxiv_2509_10404.inv_factorial_mul_numDerangements_add_real`: Theorem 2.1 recurrence
  relation for `numDerangements`.

## Source correspondence

- `recurrences_for_harmonic_and_derangement_numbers.tex` (Section 2):
  - Equation `(14)`: `taylorShift_derangementGenSeries`,
    `coeff_coeff_taylorShift_derangementGenSeries`.
  - Theorem 2.1: `inv_factorial_mul_numDerangements_add`,
    `inv_factorial_mul_numDerangements_add_rat`, `inv_factorial_mul_numDerangements_add_real`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset
open scoped PowerSeries

namespace Papers.arxiv_2509_10404

/-! ### 1. Bivariate Taylor-shift operator on formal power series -/

section TaylorShift

/-- Coefficient formula for iterated formal derivative:
`coeff n ((d⁄dX)^[m] A) = ((n + m).descFactorial m : R) * coeff (n + m) A`. -/
theorem coeff_iterate_derivative {R : Type*} [CommRing R] (A : R⟦X⟧) (m n : ℕ) :
    PowerSeries.coeff n (((PowerSeries.derivative (R := R))^[m]) A) =
      ((n + m).descFactorial m : R) * PowerSeries.coeff (n + m) A := by
  induction m generalizing n with
  | zero =>
    simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', PowerSeries.coeff_derivative, ih (n + 1)]
    have h1 : n + 1 + m = n + (m + 1) := by omega
    have hdesc : (n + (m + 1)).descFactorial (m + 1) =
        (n + 1) * (n + (m + 1)).descFactorial m := by
      rw [Nat.descFactorial_succ, show n + (m + 1) - m = n + 1 by omega]
    rw [h1, hdesc, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

/-- Formal bivariate Taylor-shift operator
$\mathcal{T}(A)(X, Y) = \sum_{m=0}^{\infty} \left(\frac{d^m}{dX^m} A(X)\right) \frac{Y^m}{m!}$
in `PowerSeries (R⟦X⟧)` over a commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def taylorShift {R : Type*} [CommRing R] [Algebra ℚ R] (A : R⟦X⟧) :
    PowerSeries (R⟦X⟧) :=
  PowerSeries.mk fun m ↦
    algebraMap ℚ R (m.factorial : ℚ)⁻¹ • (((PowerSeries.derivative (R := R))^[m]) A)

/-- Definitional unfolding of `taylorShift`. -/
theorem taylorShift_def {R : Type*} [CommRing R] [Algebra ℚ R] (A : R⟦X⟧) :
    taylorShift A =
      PowerSeries.mk fun m ↦
        algebraMap ℚ R (m.factorial : ℚ)⁻¹ • (((PowerSeries.derivative (R := R))^[m]) A) :=
  rfl

/-- Coefficient of $Y^m$ in `taylorShift A`. -/
@[grind =]
theorem coeff_taylorShift {R : Type*} [CommRing R] [Algebra ℚ R] (A : R⟦X⟧) (m : ℕ) :
    PowerSeries.coeff m (taylorShift A) =
      algebraMap ℚ R (m.factorial : ℚ)⁻¹ • (((PowerSeries.derivative (R := R))^[m]) A) :=
  PowerSeries.coeff_mk _ _

/-- Bivariate coefficient of $X^n Y^m$ in `taylorShift A`:
$[X^n Y^m]\,\mathcal{T}(A) = \binom{n + m}{m} [X^{n+m}]\,A$. -/
@[simp, grind =]
theorem coeff_coeff_taylorShift {R : Type*} [CommRing R] [Algebra ℚ R] (A : R⟦X⟧) (m n : ℕ) :
    PowerSeries.coeff n (PowerSeries.coeff m (taylorShift A)) =
      ((n + m).choose m : R) * PowerSeries.coeff (n + m) A := by
  rw [coeff_taylorShift, PowerSeries.coeff_smul, coeff_iterate_derivative, smul_eq_mul,
    ← mul_assoc]
  congr 1
  have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hdesc : (n + m).descFactorial m = (n + m).choose m * m.factorial :=
    Nat.descFactorial_eq_factorial_mul_choose (n + m) m |>.trans (mul_comm _ _)
  have hdescR : ((n + m).descFactorial m : R) =
      ((n + m).choose m : R) * ((m.factorial : ℕ) : R) := by
    simpa [Nat.cast_mul] using congrArg (Nat.cast : ℕ → R) hdesc
  rw [hdescR, mul_comm ((n + m).choose m : R), ← mul_assoc,
    ← map_natCast (algebraMap ℚ R) m.factorial, ← map_mul, inv_mul_cancel₀ hm0, map_one, one_mul]

/-- `taylorShift` is additive. -/
theorem taylorShift_add {R : Type*} [CommRing R] [Algebra ℚ R] (A B : R⟦X⟧) :
    taylorShift (A + B) = taylorShift A + taylorShift B := by
  ext m n
  simp [mul_add]

/-- `taylorShift` is $R$-linear in scalar multiplication. -/
theorem taylorShift_smul {R : Type*} [CommRing R] [Algebra ℚ R] (c : R) (A : R⟦X⟧) :
    taylorShift (c • A) = PowerSeries.C (PowerSeries.C c) * taylorShift A := by
  ext m n
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_coeff_taylorShift,
    coeff_coeff_taylorShift, PowerSeries.coeff_smul, smul_eq_mul]
  ring

/-- `taylorShift` maps `1` to `1`. -/
@[simp]
theorem taylorShift_one {R : Type*} [CommRing R] [Algebra ℚ R] :
    taylorShift (1 : R⟦X⟧) = 1 := by
  ext m n
  rw [coeff_coeff_taylorShift, PowerSeries.coeff_one, PowerSeries.coeff_one]
  cases m with
  | zero => simp
  | succ m => simp

/-- `taylorShift` maps `1 - X` to `1 - C X - Y`. -/
theorem taylorShift_one_sub_X {R : Type*} [CommRing R] [Algebra ℚ R] :
    taylorShift (1 - PowerSeries.X : R⟦X⟧) =
      1 - PowerSeries.C PowerSeries.X - PowerSeries.X := by
  ext m n
  rw [coeff_coeff_taylorShift]
  cases m with
  | zero =>
    simp [PowerSeries.coeff_one, PowerSeries.coeff_X]
  | succ m =>
    cases m with
    | zero =>
      simp only [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X, PowerSeries.coeff_C]
      cases n with
      | zero => simp
      | succ n => simp
    | succ m =>
      have h2 : n + (m + 2) ≠ 1 := by omega
      simp [PowerSeries.coeff_one, PowerSeries.coeff_X, h2]

private lemma nat_add_choose_eq (a b m : ℕ) :
    (a + b).choose m = ∑ j ∈ Finset.range (m + 1), a.choose j * b.choose (m - j) := by
  induction a generalizing m with
  | zero =>
    rw [zero_add, Finset.sum_range_succ']
    simp
  | succ a ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [Nat.succ_add, Nat.choose_succ_succ, ih (m + 1), ih m,
        Finset.sum_range_succ' (fun j ↦ a.choose j * b.choose (m + 1 - j)),
        Finset.sum_range_succ' (fun j ↦ (a + 1).choose j * b.choose (m + 1 - j))]
      simp only [Nat.succ_sub_succ, Nat.sub_zero, Nat.choose_zero_right, one_mul,
        Nat.choose_succ_succ, add_mul, Finset.sum_add_distrib]
      ac_rfl

/-- Leibniz rule: `taylorShift` is multiplicative on $R\llbracket X \rrbracket$. -/
theorem taylorShift_mul {R : Type*} [CommRing R] [Algebra ℚ R] (A B : R⟦X⟧) :
    taylorShift (A * B) = taylorShift A * taylorShift B := by
  ext m n
  rw [coeff_coeff_taylorShift, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sum, Finset.mul_sum]
  have hsum_swap :
      ∑ k ∈ Finset.range (n + m + 1),
        ((n + m).choose m : R) * (PowerSeries.coeff k A * PowerSeries.coeff (n + m - k) B) =
      ∑ j ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (n + 1),
        ((i + j).choose j : R) * PowerSeries.coeff (i + j) A *
          (((n - i + (m - j)).choose (m - j) : R) * PowerSeries.coeff (n - i + (m - j)) B) := by
    have hcoeff : ∀ k ∈ Finset.range (n + m + 1),
        ((n + m).choose m : R) * (PowerSeries.coeff k A * PowerSeries.coeff (n + m - k) B) =
          (∑ j ∈ Finset.range (m + 1),
            if j ≤ k ∧ k - j ≤ n then
              ((k).choose j : R) * ((n + m - k).choose (m - j) : R)
            else 0) * (PowerSeries.coeff k A * PowerSeries.coeff (n + m - k) B) := by
      intro k hk
      have hkm : k ≤ n + m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      congr 1
      have hvan : ((n + m).choose m : ℕ) =
          ∑ j ∈ Finset.range (m + 1),
            if j ≤ k ∧ k - j ≤ n then k.choose j * (n + m - k).choose (m - j) else 0 := by
        rw [← Finset.sum_filter]
        have hvan0 : ∀ j ∈ Finset.range (m + 1),
            j ∉ (Finset.range (m + 1)).filter (fun j ↦ j ≤ k ∧ k - j ≤ n) →
              k.choose j * (n + m - k).choose (m - j) = 0 := by
          intro j hj hnot
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          simp only [Finset.mem_filter, Finset.mem_range, not_and, not_le] at hnot
          by_cases hjk : j ≤ k
          · have hlt : n < k - j := hnot (Nat.lt_succ_of_le hjm) hjk
            have hlt2 : n + m - k < m - j := by omega
            simp [Nat.choose_eq_zero_of_lt hlt2]
          · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hjk)]
        have hch : (n + m).choose m =
            ∑ j ∈ Finset.range (m + 1), k.choose j * (n + m - k).choose (m - j) := by
          simpa [Nat.add_sub_of_le hkm] using nat_add_choose_eq k (n + m - k) m
        rw [Finset.sum_subset (Finset.filter_subset _ _) hvan0, ← hch]
      have hvanR : ((n + m).choose m : R) =
          ∑ j ∈ Finset.range (m + 1),
            if j ≤ k ∧ k - j ≤ n then
              (k.choose j : R) * ((n + m - k).choose (m - j) : R)
            else 0 := by
        have hcast := congrArg (Nat.cast : ℕ → R) hvan
        simpa [Nat.cast_sum, Nat.cast_mul, apply_ite (Nat.cast : ℕ → R)] using hcast
      exact hvanR
    rw [Finset.sum_congr rfl hcoeff]
    simp_rw [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun i _ ↦ i + j) ?_ ?_ ?_ ?_
    · intro i hi
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    · intro i₁ _ i₂ _ h
      omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      exact ⟨k - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i hi
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h2 : n + m - (i + j) = n - i + (m - j) := by omega
      rw [← h2]
      ring
  rw [hsum_swap]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coeff_coeff_taylorShift, coeff_coeff_taylorShift]

end TaylorShift

/-! ### 2. Bivariate generating series building blocks -/

section BivariateBuildingBlocks

/-- The bivariate power series $\frac{1}{1 - \frac{Y}{1 - X}} = \sum_{k=0}^{\infty}
\left(\frac{1}{1 - X}\right)^k Y^k$ in `PowerSeries (R⟦X⟧)`. -/
noncomputable def invOneSub_bivSeries (R : Type*) [CommRing R] :
    PowerSeries (R⟦X⟧) :=
  PowerSeries.mk fun k ↦ (PowerSeries.invOneSubPow R 1).val ^ k

/-- Definitional unfolding of `invOneSub_bivSeries`. -/
theorem invOneSub_bivSeries_def (R : Type*) [CommRing R] :
    invOneSub_bivSeries R = PowerSeries.mk fun k ↦ (PowerSeries.invOneSubPow R 1).val ^ k :=
  rfl

/-- Coefficient of $Y^k$ in `invOneSub_bivSeries R`. -/
@[simp, grind =]
theorem coeff_invOneSub_bivSeries (R : Type*) [CommRing R] (k : ℕ) :
    PowerSeries.coeff k (invOneSub_bivSeries R) = (PowerSeries.invOneSubPow R 1).val ^ k :=
  PowerSeries.coeff_mk _ _

/-- Coefficient of $X^j$ in $(1 - X)^{-k}$ equals $\binom{k + j - 1}{j}$ for all
$k, j \in \mathbb{N}$ (including $k = 0$, where $\binom{0 + 0 - 1}{0} = \binom{0}{0} = 1$ and
$\binom{j - 1}{j} = 0$ for $j \ge 1$). -/
theorem coeff_invOneSub_pow (R : Type*) [CommRing R] (k j : ℕ) :
    PowerSeries.coeff j ((PowerSeries.invOneSubPow R 1).val ^ k) =
      (Nat.choose (k + j - 1) j : R) := by
  cases k with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    cases j with
    | zero => simp
    | succ j =>
      have hlt : 0 + (j + 1) - 1 < j + 1 := by omega
      rw [Nat.choose_eq_zero_of_lt hlt]
      simp
  | succ d =>
    have hpow : (PowerSeries.invOneSubPow R 1).val ^ (d + 1) =
        (PowerSeries.invOneSubPow R (d + 1)).val := by
      have h1 : PowerSeries.invOneSubPow R 1 ^ (d + 1) = PowerSeries.invOneSubPow R (d + 1) := by
        rw [PowerSeries.invOneSubPow_eq_inv_one_sub_pow,
          PowerSeries.invOneSubPow_eq_inv_one_sub_pow, pow_one]
      exact congrArg Units.val h1
    rw [hpow, PowerSeries.invOneSubPow, PowerSeries.coeff_mk,
      show d + 1 + j - 1 = d + j by omega, Nat.choose_symm_add]

/-- Multiplication identity $(1 - C((1 - X)^{-1}) Y) \cdot \mathrm{invOneSub\_bivSeries} = 1$. -/
theorem one_sub_C_invOneSub_mul_X_mul_invOneSub_bivSeries
    (R : Type*) [CommRing R] :
    (1 - PowerSeries.C (PowerSeries.invOneSubPow R 1).val * PowerSeries.X) *
      invOneSub_bivSeries R = 1 := by
  ext m
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one]
  cases m with
  | zero => simp
  | succ m =>
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      coeff_invOneSub_bivSeries, coeff_invOneSub_bivSeries, pow_succ', sub_self]
    simp

/-- Bivariate Taylor shift of $(1 - X)^{-1}$:
$\mathcal{T}\left(\frac{1}{1 - X}\right) = \frac{1}{1 - X} \cdot \frac{1}{1 - \frac{Y}{1 - X}}$. -/
theorem taylorShift_invOneSub (R : Type*) [CommRing R] [Algebra ℚ R] :
    taylorShift (PowerSeries.invOneSubPow R 1).val =
      PowerSeries.C (PowerSeries.invOneSubPow R 1).val * invOneSub_bivSeries R := by
  set U : R⟦X⟧ := (PowerSeries.invOneSubPow R 1).val
  have hU : U * (1 - PowerSeries.X) = 1 := by
    have h := (PowerSeries.invOneSubPow R 1).val_inv
    rwa [PowerSeries.invOneSubPow_inv_eq_one_sub_pow, pow_one] at h
  have h1 : taylorShift (U * (1 - PowerSeries.X)) = 1 := by rw [hU, taylorShift_one]
  rw [taylorShift_mul, taylorShift_one_sub_X] at h1
  have hfac : (1 - PowerSeries.C PowerSeries.X - (PowerSeries.X : PowerSeries (R⟦X⟧))) =
      PowerSeries.C (1 - PowerSeries.X) *
        (1 - PowerSeries.C U * PowerSeries.X) := by
    rw [mul_sub, mul_one, ← mul_assoc, ← map_mul, mul_comm (1 - PowerSeries.X) U, hU, map_one,
      one_mul, map_sub, map_one, sub_sub]
  rw [hfac] at h1
  calc
    taylorShift U = taylorShift U * 1 := (mul_one _).symm
    _ = taylorShift U *
          ((PowerSeries.C (1 - PowerSeries.X) * (1 - PowerSeries.C U * PowerSeries.X)) *
            (PowerSeries.C U * invOneSub_bivSeries R)) := by
          congr 1
          calc
            (1 : PowerSeries (R⟦X⟧))
                = (PowerSeries.C (1 - PowerSeries.X) * PowerSeries.C U) *
                    ((1 - PowerSeries.C U * PowerSeries.X) * invOneSub_bivSeries R) := by
                  rw [← map_mul, mul_comm (1 - PowerSeries.X) U, hU, map_one,
                    one_sub_C_invOneSub_mul_X_mul_invOneSub_bivSeries, mul_one]
            _ = (PowerSeries.C (1 - PowerSeries.X) * (1 - PowerSeries.C U * PowerSeries.X)) *
                  (PowerSeries.C U * invOneSub_bivSeries R) := by ring
    _ = (taylorShift U *
          (PowerSeries.C (1 - PowerSeries.X) * (1 - PowerSeries.C U * PowerSeries.X))) *
          (PowerSeries.C U * invOneSub_bivSeries R) := by ring
    _ = PowerSeries.C U * invOneSub_bivSeries R := by rw [h1, one_mul]

/-- Bivariate Taylor shift of $e^{-X}$:
$\mathcal{T}(e^{-X}) = e^{-X} e^{-Y}$ in `PowerSeries (R⟦X⟧)`. -/
theorem taylorShift_exp_neg (R : Type*) [CommRing R] [Algebra ℚ R] :
    taylorShift (PowerSeries.rescale (-1 : R) (PowerSeries.exp R)) =
      PowerSeries.C (PowerSeries.rescale (-1 : R) (PowerSeries.exp R)) *
        PowerSeries.rescale (-1 : R⟦X⟧) (PowerSeries.exp (R⟦X⟧)) := by
  have hderiv : PowerSeries.derivative (R := R) (PowerSeries.rescale (-1 : R) (PowerSeries.exp R)) =
      -(PowerSeries.rescale (-1 : R) (PowerSeries.exp R)) := by
    ext n
    rw [PowerSeries.coeff_derivative, map_neg, PowerSeries.coeff_rescale,
      PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_exp, pow_succ',
      neg_one_mul]
    have hfac : ((n + 1).factorial : ℚ) = ((n + 1 : ℕ) : ℚ) * (n.factorial : ℚ) := by
      exact_mod_cast Nat.factorial_succ n
    have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have h1 : (algebraMap ℚ R) (1 / ((n + 1).factorial : ℚ)) * ((n + 1 : ℕ) : R) =
        (algebraMap ℚ R) (1 / (n.factorial : ℚ)) := by
      rw [← map_natCast (algebraMap ℚ R) (n + 1), ← map_mul, hfac, one_div, one_div,
        mul_inv, mul_comm ((n + 1 : ℕ) : ℚ)⁻¹, mul_assoc, inv_mul_cancel₀ hn1, mul_one]
    push_cast at h1 ⊢
    linear_combination -((-1 : R) ^ n) * h1
  have hsmul : ∀ (c : R) (F : R⟦X⟧),
      PowerSeries.derivative (R := R) (c • F) = c • PowerSeries.derivative (R := R) F := by
    intro c F
    ext k
    simp [PowerSeries.coeff_derivative, smul_eq_mul]
  have hiter : ∀ m : ℕ, ((PowerSeries.derivative (R := R))^[m])
      (PowerSeries.rescale (-1 : R) (PowerSeries.exp R)) =
      (-1 : R) ^ m • PowerSeries.rescale (-1 : R) (PowerSeries.exp R) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, hsmul, hderiv, smul_neg, pow_succ',
        neg_one_mul, neg_smul]
  refine PowerSeries.ext fun m ↦ ?_
  rw [coeff_taylorShift, hiter m, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp, smul_smul, Algebra.smul_def, one_div, map_mul, map_pow, map_neg,
    map_one, ← IsScalarTower.algebraMap_apply ℚ R (R⟦X⟧)]
  ring

end BivariateBuildingBlocks

/-! ### 3. Equation (14) and Theorem 2.1: Recurrence for derangement numbers -/

section DerangementRecurrence

/-- Bivariate generating-function factorization in `PowerSeries (R⟦X⟧)`:
$\mathcal{T}\left(\sum_{n=0}^{\infty} D_n \frac{X^n}{n!}\right)
= \left(\frac{e^{-X}}{1 - X}\right) \frac{1}{1 - \frac{Y}{1 - X}} e^{-Y}$. -/
theorem taylorShift_derangementGenSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    taylorShift (derangementGenSeries R) =
      PowerSeries.C (derangementGenSeries R) * invOneSub_bivSeries R *
        PowerSeries.rescale (-1 : R⟦X⟧) (PowerSeries.exp (R⟦X⟧)) := by
  rw [← invOneSub_mul_expNeg_eq_derangementGenSeries R, taylorShift_mul,
    taylorShift_invOneSub R, taylorShift_exp_neg R, map_mul]
  ring

/-- Coefficient comparison of the bivariate derangement generating series at $X^n Y^m$. -/
theorem coeff_coeff_taylorShift_derangementGenSeries
    (R : Type*) [CommRing R] [Algebra ℚ R] (m n : ℕ) :
    ((n + m).choose m : R) *
      ((numDerangements (n + m) : R) * algebraMap ℚ R ((n + m).factorial : ℚ)⁻¹) =
      algebraMap ℚ R (m.factorial : ℚ)⁻¹ *
        ∑ l ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
          (Nat.choose (k + n - l - 1) (n - l) : R) * (m.choose k : R) * (-1 : R) ^ (m - k) *
            (k.factorial : R) * algebraMap ℚ R (l.factorial : ℚ)⁻¹ *
              (numDerangements l : R) := by
  have h14 := congrArg (fun F ↦ PowerSeries.coeff n (PowerSeries.coeff m F))
    (taylorShift_derangementGenSeries R)
  rw [coeff_coeff_taylorShift, coeff_derangementGenSeries] at h14
  have hm_mul : PowerSeries.coeff m
      (invOneSub_bivSeries R * PowerSeries.rescale (-1 : R⟦X⟧) (PowerSeries.exp (R⟦X⟧))) =
      ∑ k ∈ Finset.range (m + 1),
        (PowerSeries.invOneSubPow R 1).val ^ k *
          PowerSeries.C ((-1 : R) ^ (m - k) * algebraMap ℚ R ((m - k).factorial : ℚ)⁻¹) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only
    rw [coeff_invOneSub_bivSeries, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, one_div,
      IsScalarTower.algebraMap_apply ℚ R (R⟦X⟧), ← PowerSeries.C_eq_algebraMap,
      ← map_one (PowerSeries.C : R →+* R⟦X⟧), ← map_neg, ← map_pow, ← map_mul]
  have houter : ∀ k ∈ Finset.range (m + 1),
      PowerSeries.coeff n (derangementGenSeries R * ((PowerSeries.invOneSubPow R 1).val ^ k *
        PowerSeries.C ((-1 : R) ^ (m - k) * algebraMap ℚ R ((m - k).factorial : ℚ)⁻¹))) =
      ∑ l ∈ Finset.range (n + 1),
        algebraMap ℚ R (m.factorial : ℚ)⁻¹ *
          ((Nat.choose (k + n - l - 1) (n - l) : R) * (m.choose k : R) * (-1 : R) ^ (m - k) *
            (k.factorial : R) * algebraMap ℚ R (l.factorial : ℚ)⁻¹ *
              (numDerangements l : R)) := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show derangementGenSeries R * ((PowerSeries.invOneSubPow R 1).val ^ k *
          PowerSeries.C ((-1 : R) ^ (m - k) * algebraMap ℚ R ((m - k).factorial : ℚ)⁻¹)) =
        PowerSeries.C ((-1 : R) ^ (m - k) * algebraMap ℚ R ((m - k).factorial : ℚ)⁻¹) *
          (derangementGenSeries R * (PowerSeries.invOneSubPow R 1).val ^ k) by ring,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    dsimp only
    rw [coeff_invOneSub_pow R k (n - l), coeff_derangementGenSeries,
      show k + (n - l) - 1 = k + n - l - 1 by omega]
    have hch : (m.choose k : ℚ) * (k.factorial : ℚ) * ((m - k).factorial : ℚ) =
        (m.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
    have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hmk0 : ((m - k).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
    have hq : algebraMap ℚ R ((m - k).factorial : ℚ)⁻¹ =
        algebraMap ℚ R (m.factorial : ℚ)⁻¹ * (m.choose k : R) * (k.factorial : R) := by
      have hq0 : ((m - k).factorial : ℚ)⁻¹ =
          (m.factorial : ℚ)⁻¹ * (m.choose k : ℚ) * (k.factorial : ℚ) := by
        field_simp [hm0, hmk0]; linarith
      have hmap := congrArg (algebraMap ℚ R) hq0
      simpa [map_mul, map_natCast] using hmap
    rw [hq]
    ring
  rw [h14, mul_assoc, PowerSeries.coeff_C_mul, hm_mul, Finset.mul_sum, map_sum,
    Finset.sum_congr rfl houter, Finset.sum_comm]
  simp_rw [← Finset.mul_sum]

/-- Recurrence relation for derangement numbers: for any integers $m, n \ge 0$, over any
commutative $\mathbb{Q}$-algebra $R$,
$$\frac{1}{n!} D_{m+n} = \sum_{l=0}^n \sum_{k=0}^m
\binom{k + n - l - 1}{n - l} \binom{m}{k} (-1)^{m - k} \frac{k!}{l!} D_l.$$ -/
theorem inv_factorial_mul_numDerangements_add
    {R : Type*} [CommRing R] [Algebra ℚ R] (m n : ℕ) :
    algebraMap ℚ R (n.factorial : ℚ)⁻¹ * (numDerangements (m + n) : R) =
      ∑ l ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
        (Nat.choose (k + n - l - 1) (n - l) : R) * (m.choose k : R) * (-1 : R) ^ (m - k) *
          (k.factorial : R) * algebraMap ℚ R (l.factorial : ℚ)⁻¹ *
            (numDerangements l : R) := by
  have hcoeff := coeff_coeff_taylorShift_derangementGenSeries R m n
  have hbin : ((n + m).choose m : ℚ) * (((n + m).factorial : ℚ))⁻¹ =
      (n.factorial : ℚ)⁻¹ * (m.factorial : ℚ)⁻¹ := by
    have h1 : (n + m).choose m * m.factorial * n.factorial = (n + m).factorial := by
      simpa [Nat.add_sub_cancel] using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left m n)
    have h1q : ((n + m).choose m : ℚ) * (m.factorial : ℚ) * (n.factorial : ℚ) =
        ((n + m).factorial : ℚ) := by exact_mod_cast h1
    have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hnm0 : ((n + m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + m))
    field_simp [hn0, hm0, hnm0]; linarith
  have hbinR : ((n + m).choose m : R) * algebraMap ℚ R ((n + m).factorial : ℚ)⁻¹ =
      algebraMap ℚ R (m.factorial : ℚ)⁻¹ * algebraMap ℚ R (n.factorial : ℚ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, hbin, mul_comm, map_mul]
  rw [mul_left_comm ((n + m).choose m : R), hbinR, add_comm n m] at hcoeff
  have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hinv_m : (m.factorial : R) * algebraMap ℚ R (m.factorial : ℚ)⁻¹ = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, mul_inv_cancel₀ hm0, map_one]
  have hmul := congrArg ((m.factorial : R) * ·) hcoeff
  calc
    algebraMap ℚ R (n.factorial : ℚ)⁻¹ * (numDerangements (m + n) : R)
        = (numDerangements (m + n) : R) *
            ((m.factorial : R) * algebraMap ℚ R (m.factorial : ℚ)⁻¹ *
              algebraMap ℚ R (n.factorial : ℚ)⁻¹) := by
          rw [hinv_m, one_mul, mul_comm]
    _ = (m.factorial : R) * ((numDerangements (m + n) : R) *
          (algebraMap ℚ R (m.factorial : ℚ)⁻¹ * algebraMap ℚ R (n.factorial : ℚ)⁻¹)) := by ring
    _ = (m.factorial : R) * (algebraMap ℚ R (m.factorial : ℚ)⁻¹ *
          ∑ l ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
            (Nat.choose (k + n - l - 1) (n - l) : R) * (m.choose k : R) * (-1 : R) ^ (m - k) *
              (k.factorial : R) * algebraMap ℚ R (l.factorial : ℚ)⁻¹ *
                (numDerangements l : R)) := hmul
    _ = ∑ l ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
          (Nat.choose (k + n - l - 1) (n - l) : R) * (m.choose k : R) * (-1 : R) ^ (m - k) *
            (k.factorial : R) * algebraMap ℚ R (l.factorial : ℚ)⁻¹ *
              (numDerangements l : R) := by
          rw [← mul_assoc, hinv_m, one_mul]

/-- Recurrence relation for derangement numbers specialized to $\mathbb{Q}$. -/
theorem inv_factorial_mul_numDerangements_add_rat (m n : ℕ) :
    (n.factorial : ℚ)⁻¹ * (numDerangements (m + n) : ℚ) =
      ∑ l ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
        (Nat.choose (k + n - l - 1) (n - l) : ℚ) * (m.choose k : ℚ) * (-1 : ℚ) ^ (m - k) *
          (k.factorial : ℚ) * (l.factorial : ℚ)⁻¹ * (numDerangements l : ℚ) := by
  simpa using inv_factorial_mul_numDerangements_add (R := ℚ) m n

/-- Recurrence relation for derangement numbers specialized to $\mathbb{R}$. -/
theorem inv_factorial_mul_numDerangements_add_real (m n : ℕ) :
    (n.factorial : ℝ)⁻¹ * (numDerangements (m + n) : ℝ) =
      ∑ l ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
        (Nat.choose (k + n - l - 1) (n - l) : ℝ) * (m.choose k : ℝ) * (-1 : ℝ) ^ (m - k) *
          (k.factorial : ℝ) * (l.factorial : ℝ)⁻¹ * (numDerangements l : ℝ) := by
  simpa using inv_factorial_mul_numDerangements_add (R := ℝ) m n

end DerangementRecurrence

end Papers.arxiv_2509_10404
