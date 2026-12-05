module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Petr, Pavel Turek, "The wreath matrix",
   arXiv:2501.07269, https://arxiv.org/abs/2501.07269. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_07269.EigenvaluesCoprime
public import Mathlib.Algebra.Polynomial.Roots

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial Structure and Roots of Coprime Wreath Eigenvalues

This module formalizes the remaining Section 4 and Concluding Remarks declarations of Jan Petr
and Pavel Turek, *The wreath matrix* (`arXiv:2501.07269`):

* `wreathEigenvalue_coprime_two`, `wreathEigenvalue_coprime_three`: Example `\label{ex:evalues}`
  (`main.tex:592-597`) giving explicit factored formulas for `λ_2` (`2 ≤ k`) and `λ_3` (`3 ≤ k`)
  when `gcd n k = 1` and `2 * k < n`.
* `eigPoly`, `wreathEigenvalue_eq_factorial_mul_eigPoly`, `natDegree_eigPoly`,
  `leadingCoeff_eigPoly`: Corollary `\label{co:poly}` (`main.tex:601-607`), proving
  `λ_l = (n - k - l)! P_{k,l}(n)` where `P_{k,l}` has degree `l` and leading coefficient
  `((2k - l + 1) k!) / (2(l + 1))`.
* `eigPoly_isRoot_self`, `eigPoly_isRoot_two_mul`: Proposition `\label{pr:root}`
  (`main.tex:611-639`), proving that `l` is a root of `P_{k,l}` and that `2k` is a root when `l`
  is odd.
* `WreathEigenvaluesPairwiseDistinctAt`, `WreathEigenvaluesPairwiseDistinct`: Question
  `\label{qu:distinct}` (`main.tex:698-700`), asking whether `λ_1, λ_2, …, λ_k` are pairwise
  distinct, together with explicit positive instances at `(n, k) = (5, 2)` and `(7, 3)`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.07269`), Section 4
(`\label{ex:evalues}`, lines 590–639) and Concluding
Remarks (`\label{qu:distinct}`, lines 698–700).

## Formalization Notes

None in this module. (As throughout Sections 3–4, `2 * k < n` is the standing hypothesis.)
-/

public section

open scoped BigOperators Finset

namespace Papers.arxiv_2501_07269

/-! ### 1. Binomial and Falling-Factorial Helpers -/

private lemma two_mul_choose_two (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
    cases k with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; ring

private lemma six_mul_choose_three (k : ℕ) :
    6 * (k + 1).choose 3 = (k + 1) * k * (k - 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.choose_succ_succ, mul_add, ih, show 6 = 3 * 2 by rfl, mul_assoc,
      two_mul_choose_two]
    cases k with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; ring

private lemma twentyFour_mul_choose_four (k : ℕ) :
    24 * (k + 1).choose 4 = (k + 1) * k * (k - 1) * (k - 2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.choose_succ_succ, mul_add, ih, show 24 = 4 * 6 by rfl, mul_assoc,
      six_mul_choose_three]
    cases k with
    | zero => simp
    | succ m =>
      cases m with
      | zero => simp
      | succ r =>
        simp only [Nat.add_sub_cancel, show r + 1 + 1 - 2 = r by omega,
          show r + 1 + 1 + 1 - 2 = r + 1 by omega]
        ring

private lemma prod_range_sub_eq_factorial_div {R : Type*} [Field R] [CharZero R]
    {a l : ℕ} (hl : l ≤ a) :
    ((a - l).factorial : R) * ∏ i ∈ Finset.range l, ((a : R) - (i : R)) = (a.factorial : R) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.prod_range_succ, Nat.sub_succ]
    have hpred : (a - l).factorial = (a - l) * (a - l - 1).factorial :=
      (Nat.mul_factorial_pred (by omega)).symm
    have hcast : ((a : R) - (l : R)) = ((a - l : ℕ) : R) := by
      rw [Nat.cast_sub (by omega)]
    calc
      ((a - l - 1).factorial : R) *
          ((∏ i ∈ Finset.range l, ((a : R) - (i : R))) * ((a : R) - (l : R)))
          = (((a - l - 1).factorial : R) * ((a - l : ℕ) : R)) *
              ∏ i ∈ Finset.range l, ((a : R) - (i : R)) := by rw [hcast]; ring
      _ = ((a - l).factorial : R) * ∏ i ∈ Finset.range l, ((a : R) - (i : R)) := by
            have h' : ((a - l - 1).factorial : R) * ((a - l : ℕ) : R) =
                ((a - l).factorial : R) := by
              exact_mod_cast (mul_comm (a - l - 1).factorial (a - l)).trans hpred.symm
            rw [h']
      _ = (a.factorial : R) := ih (by omega)

private lemma factorial_mul_prod_range_add_one {R : Type*} [CommRing R] (a j : ℕ) :
    (a.factorial : R) * ∏ i ∈ Finset.range j, ((a : R) + (i : R) + 1) =
      ((a + j).factorial : R) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, ← Nat.add_assoc, Nat.factorial_succ]
    push_cast
    ring

private lemma prod_range_add_eq_factorial_mul_choose (a l : ℕ) :
    ∏ i ∈ Finset.range l, (a + i) = l.factorial * (a + l - 1).choose l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.prod_range_succ, ih]
    by_cases ha : a = 0
    · subst ha
      rw [zero_add, zero_add]
      cases l with
      | zero => simp
      | succ m =>
        rw [Nat.add_sub_cancel, Nat.add_sub_cancel,
          Nat.choose_eq_zero_of_lt (by omega : m < m + 1),
          Nat.choose_eq_zero_of_lt (by omega : m + 1 < m + 2)]
        ring
    · have hch := Nat.add_one_mul_choose_eq (a + l - 1) l
      rw [show a + l - 1 + 1 = a + l by omega] at hch
      rw [show a + (l + 1) - 1 = a + l by omega]
      calc
        l.factorial * (a + l - 1).choose l * (a + l)
            = l.factorial * ((a + l) * (a + l - 1).choose l) := by ring
        _ = l.factorial * ((l + 1) * (a + l).choose (l + 1)) := by rw [hch, mul_comm (l + 1)]
        _ = (l + 1).factorial * (a + l).choose (l + 1) := by
            rw [Nat.factorial_succ]; ring

private lemma factorial_sub_mul_prod_range_sub {R : Type*} [Field R] [CharZero R]
    {k j : ℕ} (hk1 : 1 ≤ k) (hjk : j ≤ k) :
    ((k - j).factorial : R) * ∏ i ∈ Finset.range j, ((k - j : ℕ) + (i : R)) =
      ((k - 1).factorial : R) * ((k - j : ℕ) : R) := by
  by_cases heq : j = k
  · subst j
    have h0 : (0 : ℕ) ∈ Finset.range k := Finset.mem_range.mpr hk1
    have hprod : (∏ i ∈ Finset.range k, ((k - k : ℕ) + (i : R))) = 0 :=
      Finset.prod_eq_zero h0 (by simp)
    rw [Nat.sub_self] at hprod
    rw [Nat.sub_self, hprod, mul_zero, Nat.cast_zero, mul_zero]
  · have hlt : j < k := by omega
    have hfac : (k - j).factorial = (k - j) * (k - j - 1).factorial :=
      (Nat.mul_factorial_pred (by omega)).symm
    have hsub_add : k - j - 1 + j = k - 1 := by omega
    have hmul : (k - j - 1).factorial * ∏ i ∈ Finset.range j, (k - j + i) =
        (k - 1).factorial := by
      have hind : ∀ t : ℕ, (k - j - 1).factorial * ∏ i ∈ Finset.range t, (k - j + i) =
          (k - j - 1 + t).factorial := by
        intro t
        induction t with
        | zero => simp
        | succ t ih =>
          rw [Finset.prod_range_succ, ← mul_assoc, ih, show k - j - 1 + (t + 1) =
            (k - j - 1 + t) + 1 by omega, Nat.factorial_succ,
            show k - j + t = k - j - 1 + t + 1 by omega]
          ring
      simpa [hsub_add] using hind j
    have hmulR : ((k - j - 1).factorial : R) * ∏ i ∈ Finset.range j, ((k - j : ℕ) + (i : R)) =
        ((k - 1).factorial : R) := by
      exact_mod_cast hmul
    have hfacR : ((k - j).factorial : R) = ((k - j : ℕ) : R) * ((k - j - 1).factorial : R) := by
      exact_mod_cast hfac
    rw [hfacR]
    linear_combination ((k - j : ℕ) : R) * hmulR

private lemma sum_Icc_sub_eq (k l : ℕ) :
    2 * ∑ j ∈ Finset.Icc 0 l, ((k : ℚ) - (j : ℚ)) =
      ((l + 1 : ℕ) : ℚ) * (2 * (k : ℚ) - (l : ℚ)) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_Icc_succ_top (Nat.zero_le _), mul_add, ih]
    push_cast
    ring

private lemma mul_choose_pred_eq {k l : ℕ} (hk1 : 1 ≤ k) (hlk : l ≤ k) :
    (k : ℚ) * ((k - 1).choose l : ℚ) = ((k - l : ℕ) : ℚ) * (k.choose l : ℚ) := by
  by_cases heq : l = k
  · subst heq
    rw [Nat.sub_self, Nat.cast_zero, zero_mul, Nat.choose_eq_zero_of_lt (by omega),
      Nat.cast_zero, mul_zero]
  · have hlt : l < k := by omega
    have hnat : k * (k - 1).choose l = (k - l) * k.choose l := by
      have hden : 0 < l.factorial * (k - 1 - l).factorial :=
        mul_pos (Nat.factorial_pos l) (Nat.factorial_pos _)
      apply Nat.eq_of_mul_eq_mul_right hden
      have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : l ≤ k - 1)
      have h2 := Nat.choose_mul_factorial_mul_factorial hlk
      have hk_fac : k.factorial = k * (k - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
      have hkl_fac : (k - l).factorial = (k - l) * (k - 1 - l).factorial := by
        rw [show k - 1 - l = k - l - 1 by omega]
        exact (Nat.mul_factorial_pred (by omega)).symm
      calc
        k * (k - 1).choose l * (l.factorial * (k - 1 - l).factorial)
            = k * ((k - 1).choose l * l.factorial * (k - 1 - l).factorial) := by ring
        _ = k * (k - 1).factorial := by rw [h1]
        _ = k.factorial := hk_fac.symm
        _ = k.choose l * l.factorial * (k - l).factorial := h2.symm
        _ = k.choose l * l.factorial * ((k - l) * (k - 1 - l).factorial) := by rw [hkl_fac]
        _ = (k - l) * k.choose l * (l.factorial * (k - 1 - l).factorial) := by ring
    exact_mod_cast hnat

/-! ### 2. Explicit Coprime Formulas for `λ_2` and `λ_3` -/

/-- **Example `ex:evalues` (`l = 2`)** (`main.tex:592-594`): when `2 ≤ k`, `2 * k < n`, and
`Nat.Coprime n k`, `λ_2 = (1 / 6) * k! * (n - k - 2)! * (n - 2) * ((2k - 1)n - (3k^2 - k - 1))`.
-/
theorem wreathEigenvalue_coprime_two {n k : ℕ} [NeZero n] (hk2 : 2 ≤ k) (h2k : 2 * k < n)
    (hcop : Nat.Coprime n k) :
    wreathEigenvalue n 2 k =
      (1 / 6 : ℝ) * (k.factorial : ℝ) * ((n - k - 2).factorial : ℝ) * ((n : ℝ) - 2) *
        ((2 * (k : ℝ) - 1) * (n : ℝ) - (3 * (k : ℝ) ^ 2 - (k : ℝ) - 1)) := by
  rw [wreathEigenvalue_of_coprime le_rfl hk2 h2k hcop]
  have hsum : (∑ j ∈ Finset.Icc 0 2,
      (-1 : ℝ) ^ (2 - j) * ((k - j).factorial : ℝ) * ((n - k - 2 + j).factorial : ℝ)) =
      (k.factorial : ℝ) * ((n - k - 2).factorial : ℝ) -
        ((k - 1).factorial : ℝ) * ((n - k - 1).factorial : ℝ) +
        ((k - 2).factorial : ℝ) * ((n - k).factorial : ℝ) := by
    rw [Finset.sum_Icc_succ_top (by decide), Finset.sum_Icc_succ_top (by decide), Finset.Icc_self,
      Finset.sum_singleton]
    norm_num
    rw [show n - k - 2 + 1 = n - k - 1 by omega, show n - k - 2 + 2 = n - k by omega]
    ring
  rw [hsum]
  have hkf : (k.factorial : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k - 2).factorial : ℝ) := by
    have h1 := Nat.mul_factorial_pred (by omega : k ≠ 0)
    have h2 := Nat.mul_factorial_pred (by omega : k - 1 ≠ 0)
    have hk_eq : k.factorial = k * (k - 1) * (k - 2).factorial := by
      rw [← h1, ← h2, Nat.sub_sub]; ring
    have h1R : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hcast : (k.factorial : ℝ) = (k : ℝ) * ((k - 1 : ℕ) : ℝ) * ((k - 2).factorial : ℝ) := by
      exact_mod_cast hk_eq
    rwa [h1R] at hcast
  have hk1f : ((k - 1).factorial : ℝ) = ((k : ℝ) - 1) * ((k - 2).factorial : ℝ) := by
    have h2 := Nat.mul_factorial_pred (by omega : k - 1 ≠ 0)
    have h1R : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hcast : ((k - 1).factorial : ℝ) = ((k - 1 : ℕ) : ℝ) * ((k - 2).factorial : ℝ) := by
      exact_mod_cast (by simpa [Nat.sub_sub] using h2.symm)
    rwa [h1R] at hcast
  have hnf1 : ((n - k - 1).factorial : ℝ) =
      ((n : ℝ) - (k : ℝ) - 1) * ((n - k - 2).factorial : ℝ) := by
    have h1 := Nat.mul_factorial_pred (by omega : n - k - 1 ≠ 0)
    have hcast : ((n - k - 1).factorial : ℝ) =
        ((n - k - 1 : ℕ) : ℝ) * ((n - k - 2).factorial : ℝ) := by
      exact_mod_cast h1.symm
    rwa [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one] at hcast
  have hnf0 : ((n - k).factorial : ℝ) =
      ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - (k : ℝ) - 1) * ((n - k - 2).factorial : ℝ) := by
    have h1 := Nat.mul_factorial_pred (by omega : n - k ≠ 0)
    have h2 := Nat.mul_factorial_pred (by omega : n - k - 1 ≠ 0)
    have hnk : (n - k).factorial = (n - k) * (n - k - 1) * (n - k - 2).factorial := by
      rw [← h1, ← h2, show n - k - 1 - 1 = n - k - 2 by omega]; ring
    have hcast : ((n - k).factorial : ℝ) =
        ((n - k : ℕ) : ℝ) * ((n - k - 1 : ℕ) : ℝ) * ((n - k - 2).factorial : ℝ) := by
      exact_mod_cast hnk
    rwa [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega),
      Nat.cast_one] at hcast
  have hch2 : (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    have h := congrArg (fun z : ℕ ↦ (z : ℝ)) (two_mul_choose_two k)
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at h
    linarith
  have hch3 : ((k + 1).choose 3 : ℝ) =
      ((k : ℝ) + 1) * (k : ℝ) * ((k : ℝ) - 1) / 6 := by
    have h := congrArg (fun z : ℕ ↦ (z : ℝ)) (six_mul_choose_three k)
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
      Nat.cast_sub (by omega : 1 ≤ k)] at h
    linarith
  rw [hch2, hch3, hkf, hk1f, hnf1, hnf0]
  norm_num [Nat.factorial]
  ring

/-- **Example `ex:evalues` (`l = 3`)** (`main.tex:592, 595-596`): when `3 ≤ k`, `2 * k < n`, and
`Nat.Coprime n k`, `λ_3 = (1 / 4) * k! * (n - k - 3)! * (n - 3) * (n - 2k) *
((k - 1)n - (2k^2 - 2k - 2))`. -/
theorem wreathEigenvalue_coprime_three {n k : ℕ} [NeZero n] (hk3 : 3 ≤ k) (h2k : 2 * k < n)
    (hcop : Nat.Coprime n k) :
    wreathEigenvalue n 3 k =
      (1 / 4 : ℝ) * (k.factorial : ℝ) * ((n - k - 3).factorial : ℝ) * ((n : ℝ) - 3) *
        ((n : ℝ) - 2 * (k : ℝ)) *
        (((k : ℝ) - 1) * (n : ℝ) - (2 * (k : ℝ) ^ 2 - 2 * (k : ℝ) - 2)) := by
  rw [wreathEigenvalue_of_coprime (by decide) hk3 h2k hcop]
  have hsum : (∑ j ∈ Finset.Icc 0 3,
      (-1 : ℝ) ^ (3 - j) * ((k - j).factorial : ℝ) * ((n - k - 3 + j).factorial : ℝ)) =
      -(k.factorial : ℝ) * ((n - k - 3).factorial : ℝ) +
        ((k - 1).factorial : ℝ) * ((n - k - 2).factorial : ℝ) -
        ((k - 2).factorial : ℝ) * ((n - k - 1).factorial : ℝ) +
        ((k - 3).factorial : ℝ) * ((n - k).factorial : ℝ) := by
    rw [Finset.sum_Icc_succ_top (by decide), Finset.sum_Icc_succ_top (by decide),
      Finset.sum_Icc_succ_top (by decide), Finset.Icc_self, Finset.sum_singleton]
    norm_num
    rw [show n - k - 3 + 1 = n - k - 2 by omega, show n - k - 3 + 2 = n - k - 1 by omega,
      show n - k - 3 + 3 = n - k by omega]
    ring
  rw [hsum]
  have hk2f : ((k - 2).factorial : ℝ) = ((k : ℝ) - 2) * ((k - 3).factorial : ℝ) := by
    have h := Nat.mul_factorial_pred (by omega : k - 2 ≠ 0)
    have hcast : ((k - 2).factorial : ℝ) = ((k - 2 : ℕ) : ℝ) * ((k - 3).factorial : ℝ) := by
      exact_mod_cast (by simpa [Nat.sub_sub] using h.symm)
    rwa [Nat.cast_sub (by omega)] at hcast
  have hk1f : ((k - 1).factorial : ℝ) =
      ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k - 3).factorial : ℝ) := by
    have h1 := Nat.mul_factorial_pred (by omega : k - 1 ≠ 0)
    have h2 := Nat.mul_factorial_pred (by omega : k - 2 ≠ 0)
    have hnat : (k - 1).factorial = (k - 1) * (k - 2) * (k - 3).factorial := by
      rw [← h1, Nat.sub_sub, ← h2, Nat.sub_sub]; ring
    have hcast : ((k - 1).factorial : ℝ) =
        ((k - 1 : ℕ) : ℝ) * ((k - 2 : ℕ) : ℝ) * ((k - 3).factorial : ℝ) := by
      exact_mod_cast hnat
    rwa [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one] at hcast
  have hkf : (k.factorial : ℝ) =
      (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k - 3).factorial : ℝ) := by
    have h1 := Nat.mul_factorial_pred (by omega : k ≠ 0)
    have hcast : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
      exact_mod_cast h1.symm
    rw [hcast, hk1f]; ring
  have hnf2 : ((n - k - 2).factorial : ℝ) =
      ((n : ℝ) - (k : ℝ) - 2) * ((n - k - 3).factorial : ℝ) := by
    have h := Nat.mul_factorial_pred (by omega : n - k - 2 ≠ 0)
    have hcast : ((n - k - 2).factorial : ℝ) =
        ((n - k - 2 : ℕ) : ℝ) * ((n - k - 3).factorial : ℝ) := by
      exact_mod_cast h.symm
    rwa [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hcast
  have hnf1 : ((n - k - 1).factorial : ℝ) =
      ((n : ℝ) - (k : ℝ) - 1) * ((n : ℝ) - (k : ℝ) - 2) * ((n - k - 3).factorial : ℝ) := by
    have h := Nat.mul_factorial_pred (by omega : n - k - 1 ≠ 0)
    have hcast : ((n - k - 1).factorial : ℝ) =
        ((n - k - 1 : ℕ) : ℝ) * ((n - k - 2).factorial : ℝ) := by
      exact_mod_cast h.symm
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one] at hcast
    rw [hcast, hnf2]; ring
  have hnf0 : ((n - k).factorial : ℝ) =
      ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - (k : ℝ) - 1) * ((n : ℝ) - (k : ℝ) - 2) *
        ((n - k - 3).factorial : ℝ) := by
    have h := Nat.mul_factorial_pred (by omega : n - k ≠ 0)
    have hcast : ((n - k).factorial : ℝ) = ((n - k : ℕ) : ℝ) * ((n - k - 1).factorial : ℝ) := by
      exact_mod_cast h.symm
    rw [Nat.cast_sub (by omega)] at hcast
    rw [hcast, hnf1]; ring
  have hch3 : (k.choose 3 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6 := by
    have h := congrArg (fun z : ℕ ↦ (z : ℝ)) (six_mul_choose_three (k - 1))
    rw [show k - 1 + 1 = k by omega, show k - 1 - 1 = k - 2 by omega] at h
    simp only [Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ k),
      Nat.cast_sub (by omega : 2 ≤ k)] at h
    linarith
  have hch4 : ((k + 1).choose 4 : ℝ) =
      ((k : ℝ) + 1) * (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 24 := by
    have h := congrArg (fun z : ℕ ↦ (z : ℝ)) (twentyFour_mul_choose_four k)
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
      Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 2 ≤ k)] at h
    linarith
  rw [hch3, hch4, hkf, hk1f, hk2f, hnf2, hnf1, hnf0]
  norm_num [Nat.factorial]
  ring

/-! ### 3. The Eigenvalue Polynomial `P_{k,l}` and Its Roots -/

/-- The degree-`l` rational polynomial `P_{k,l}(X)` from Corollary `co:poly` (`main.tex:602`)
such that `λ_l = (n - k - l)! * P_{k,l}(n)` when `2 ≤ l ≤ k`, `2 * k < n`, and `gcd n k = 1`. -/
noncomputable def eigPoly (k l : ℕ) : Polynomial ℚ :=
  Polynomial.C
      ((-1 : ℚ) ^ l * (1 / 2 : ℚ) * (l.factorial : ℚ) * (k.factorial : ℚ) *
        (k.choose l : ℚ)) *
      (Polynomial.X - Polynomial.C ((2 * k + 1 : ℕ) : ℚ)) -
    Polynomial.C ((1 / 2 : ℚ) * (k.factorial : ℚ)) *
      ∏ i ∈ Finset.range l, (Polynomial.X - Polynomial.C ((k : ℚ) + (i : ℚ))) +
    Polynomial.C ((l.factorial : ℚ) * ((k + 1).choose (l + 1) : ℚ)) *
      ∑ j ∈ Finset.Icc 0 l,
        Polynomial.C ((-1 : ℚ) ^ (l - j) * ((k - j).factorial : ℚ)) *
          ∏ i ∈ Finset.range j,
            (Polynomial.X - Polynomial.C (((k + l : ℕ) : ℚ) - ((i + 1 : ℕ) : ℚ)))

/-- **Corollary `co:poly` (factorization)** (`main.tex:601-603`): for `2 ≤ l ≤ k`, `2 * k < n`,
and `Nat.Coprime n k`, `λ_l = (n - k - l)! * P_{k,l}(n)`. -/
theorem wreathEigenvalue_eq_factorial_mul_eigPoly {n l k : ℕ} [NeZero n] (hl2 : 2 ≤ l)
    (hlk : l ≤ k) (h2k : 2 * k < n) (hcop : Nat.Coprime n k) :
    wreathEigenvalue n l k =
      ((n - k - l).factorial : ℝ) * (((eigPoly k l).eval (n : ℚ) : ℚ) : ℝ) := by
  have hev : (eigPoly k l).eval (n : ℚ) =
      (-1 : ℚ) ^ l * (1 / 2 : ℚ) * (l.factorial : ℚ) * (k.factorial : ℚ) * (k.choose l : ℚ) *
          ((n : ℚ) - (2 * (k : ℚ) + 1)) -
        (1 / 2 : ℚ) * (k.factorial : ℚ) *
          ∏ i ∈ Finset.range l, ((n : ℚ) - ((k : ℚ) + (i : ℚ))) +
        (l.factorial : ℚ) * ((k + 1).choose (l + 1) : ℚ) *
          ∑ j ∈ Finset.Icc 0 l,
            (-1 : ℚ) ^ (l - j) * ((k - j).factorial : ℚ) *
              ∏ i ∈ Finset.range j, ((n : ℚ) - (((k + l : ℕ) : ℚ) - ((i + 1 : ℕ) : ℚ))) := by
    simp only [eigPoly, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_prod]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
    push_cast
    rfl
  have hmulQ : ((n - k - l).factorial : ℚ) * (eigPoly k l).eval (n : ℚ) =
      (-1 : ℚ) ^ l * (1 / 2 : ℚ) * (l.factorial : ℚ) * (k.factorial : ℚ) *
          ((n - k - l).factorial : ℚ) * ((n : ℚ) - 2 * (k : ℚ) - 1) * (k.choose l : ℚ) -
        (1 / 2 : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) +
        (l.factorial : ℚ) * ((k + 1).choose (l + 1) : ℚ) *
          ∑ j ∈ Finset.Icc 0 l,
            (-1 : ℚ) ^ (l - j) * ((k - j).factorial : ℚ) * ((n - k - l + j).factorial : ℚ) := by
    rw [hev, mul_add, mul_sub]
    have hprod2 : ((n - k - l).factorial : ℚ) *
        ∏ i ∈ Finset.range l, ((n : ℚ) - ((k : ℚ) + (i : ℚ))) = ((n - k).factorial : ℚ) := by
      have hsub : ∀ i : ℕ, (n : ℚ) - ((k : ℚ) + (i : ℚ)) = ((n - k : ℕ) : ℚ) - (i : ℚ) := by
        intro i; rw [Nat.cast_sub (by omega)]; ring
      simp_rw [hsub]
      exact prod_range_sub_eq_factorial_div (by omega : l ≤ n - k)
    have hprod3 : ∑ j ∈ Finset.Icc 0 l,
        (-1 : ℚ) ^ (l - j) * ((k - j).factorial : ℚ) *
          (((n - k - l).factorial : ℚ) *
            ∏ i ∈ Finset.range j, ((n : ℚ) - (((k + l : ℕ) : ℚ) - ((i + 1 : ℕ) : ℚ)))) =
        ∑ j ∈ Finset.Icc 0 l,
          (-1 : ℚ) ^ (l - j) * ((k - j).factorial : ℚ) * ((n - k - l + j).factorial : ℚ) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hadd : ∀ i : ℕ, (n : ℚ) - (((k + l : ℕ) : ℚ) - ((i + 1 : ℕ) : ℚ)) =
          ((n - k - l : ℕ) : ℚ) + (i : ℚ) + 1 := fun i ↦ by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast; ring
      simp_rw [hadd, factorial_mul_prod_range_add_one]
    have ht1 : ((n - k - l).factorial : ℚ) *
        ((-1 : ℚ) ^ l * (1 / 2 : ℚ) * (l.factorial : ℚ) * (k.factorial : ℚ) *
          (k.choose l : ℚ) * ((n : ℚ) - (2 * (k : ℚ) + 1))) =
        (-1 : ℚ) ^ l * (1 / 2 : ℚ) * (l.factorial : ℚ) * (k.factorial : ℚ) *
          ((n - k - l).factorial : ℚ) * ((n : ℚ) - 2 * (k : ℚ) - 1) * (k.choose l : ℚ) := by
      ring
    have ht2 : ((n - k - l).factorial : ℚ) * ((1 / 2 : ℚ) * (k.factorial : ℚ) *
        ∏ i ∈ Finset.range l, ((n : ℚ) - ((k : ℚ) + (i : ℚ)))) =
        (1 / 2 : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) := by
      linear_combination (1 / 2 : ℚ) * (k.factorial : ℚ) * hprod2
    have ht3 : ((n - k - l).factorial : ℚ) *
        ((l.factorial : ℚ) * ((k + 1).choose (l + 1) : ℚ) *
          ∑ j ∈ Finset.Icc 0 l, (-1 : ℚ) ^ (l - j) * ((k - j).factorial : ℚ) *
            ∏ i ∈ Finset.range j, ((n : ℚ) - (((k + l : ℕ) : ℚ) - ((i + 1 : ℕ) : ℚ)))) =
        (l.factorial : ℚ) * ((k + 1).choose (l + 1) : ℚ) *
          ∑ j ∈ Finset.Icc 0 l,
            (-1 : ℚ) ^ (l - j) * ((k - j).factorial : ℚ) * ((n - k - l + j).factorial : ℚ) := by
      rw [← hprod3]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [ht1, ht2, ht3]
  have hmulR := congrArg (fun q : ℚ ↦ (q : ℝ)) hmulQ
  push_cast at hmulR
  rw [wreathEigenvalue_of_coprime hl2 hlk h2k hcop, hmulR]

private lemma eigPoly_natDegree_le {k l : ℕ} (hl2 : 2 ≤ l) :
    (eigPoly k l).natDegree ≤ l := by
  dsimp only [eigPoly]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_C, zero_add]
      exact (Polynomial.natDegree_X_sub_C_le _).trans (by omega)
    · refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_finsetProd_X_sub_C_eq_card,
        Finset.card_range]
  · refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
    have hj_le : j ≤ l := (Finset.mem_Icc.mp hj).2
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_finsetProd_X_sub_C_eq_card,
      Finset.card_range]
    exact hj_le

private lemma eigPoly_coeff_self {k l : ℕ} (hl2 : 2 ≤ l) (hlk : l ≤ k) :
    (eigPoly k l).coeff l =
      ((2 * (k : ℚ) - (l : ℚ) + 1) * (k.factorial : ℚ)) / (2 * ((l : ℚ) + 1)) := by
  dsimp only [eigPoly]
  rw [Polynomial.coeff_add, Polynomial.coeff_sub]
  have h1_lt : (Polynomial.C ((-1 : ℚ) ^ l * (1 / 2 : ℚ) * (l.factorial : ℚ) *
      (k.factorial : ℚ) * (k.choose l : ℚ)) *
      (Polynomial.X - Polynomial.C ((2 * k + 1 : ℕ) : ℚ))).natDegree < l := by
    refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_C, zero_add]
    exact (Polynomial.natDegree_X_sub_C_le _).trans_lt (by omega)
  have hc1 : (Polynomial.C ((-1 : ℚ) ^ l * (1 / 2 : ℚ) * (l.factorial : ℚ) *
      (k.factorial : ℚ) * (k.choose l : ℚ)) *
      (Polynomial.X - Polynomial.C ((2 * k + 1 : ℕ) : ℚ))).coeff l = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt h1_lt
  have hc2 : (Polynomial.C ((1 / 2 : ℚ) * (k.factorial : ℚ)) *
      ∏ i ∈ Finset.range l, (Polynomial.X - Polynomial.C ((k : ℚ) + (i : ℚ)))).coeff l =
      (1 / 2 : ℚ) * (k.factorial : ℚ) := by
    rw [Polynomial.coeff_C_mul]
    have hmon : (∏ i ∈ Finset.range l,
        (Polynomial.X - Polynomial.C ((k : ℚ) + (i : ℚ)))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _
    have hdeg : (∏ i ∈ Finset.range l,
        (Polynomial.X - Polynomial.C ((k : ℚ) + (i : ℚ)))).natDegree = l := by
      rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Finset.card_range]
    have hlcoeff : (∏ i ∈ Finset.range l,
        (Polynomial.X - Polynomial.C ((k : ℚ) + (i : ℚ)))).coeff l = 1 := by
      rw [← hmon.leadingCoeff, Polynomial.leadingCoeff, hdeg]
    rw [hlcoeff, mul_one]
  have hl_mem : l ∈ Finset.Icc 0 l := Finset.mem_Icc.mpr ⟨Nat.zero_le l, le_rfl⟩
  have hc3 : (Polynomial.C ((l.factorial : ℚ) * ((k + 1).choose (l + 1) : ℚ)) *
      ∑ j ∈ Finset.Icc 0 l,
        Polynomial.C ((-1 : ℚ) ^ (l - j) * ((k - j).factorial : ℚ)) *
          ∏ i ∈ Finset.range j,
            (Polynomial.X - Polynomial.C (((k + l : ℕ) : ℚ) - ((i + 1 : ℕ) : ℚ)))).coeff l =
      (l.factorial : ℚ) * ((k + 1).choose (l + 1) : ℚ) * ((k - l).factorial : ℚ) := by
    rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff, ← Finset.add_sum_erase _ _ hl_mem]
    have htail : ∑ j ∈ (Finset.Icc 0 l).erase l,
        (Polynomial.C ((-1 : ℚ) ^ (l - j) * ((k - j).factorial : ℚ)) *
          ∏ i ∈ Finset.range j,
            (Polynomial.X - Polynomial.C (((k + l : ℕ) : ℚ) - ((i + 1 : ℕ) : ℚ)))).coeff l = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      obtain ⟨hj_ne, hj_icc⟩ := Finset.mem_erase.mp hj
      have hj_lt : j < l := lt_of_le_of_ne (Finset.mem_Icc.mp hj_icc).2 hj_ne
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_finsetProd_X_sub_C_eq_card,
        Finset.card_range]
      exact hj_lt
    have hmon_l : (∏ i ∈ Finset.range l,
        (Polynomial.X - Polynomial.C (((k + l : ℕ) : ℚ) - ((i + 1 : ℕ) : ℚ)))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _
    have hdeg_l : (∏ i ∈ Finset.range l,
        (Polynomial.X - Polynomial.C (((k + l : ℕ) : ℚ) - ((i + 1 : ℕ) : ℚ)))).natDegree = l := by
      rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Finset.card_range]
    have hcoeff_l : (∏ i ∈ Finset.range l,
        (Polynomial.X - Polynomial.C (((k + l : ℕ) : ℚ) - ((i + 1 : ℕ) : ℚ)))).coeff l = 1 := by
      rw [← hmon_l.leadingCoeff, Polynomial.leadingCoeff, hdeg_l]
    rw [htail, add_zero, Polynomial.coeff_C_mul, hcoeff_l, Nat.sub_self, pow_zero, one_mul,
      mul_one, mul_assoc]
  rw [hc1, hc2, hc3, zero_sub]
  have hpas : ((l + 1 : ℕ) : ℚ) * ((k + 1).choose (l + 1) : ℚ) =
      ((k + 1 : ℕ) : ℚ) * (k.choose l : ℚ) := by
    exact_mod_cast (mul_comm (l + 1) _).trans (Nat.add_one_mul_choose_eq k l).symm
  have hchk : (k.choose l : ℚ) * (l.factorial : ℚ) * ((k - l).factorial : ℚ) =
      (k.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hlk
  have hl1_ne : (2 * ((l : ℚ) + 1)) ≠ 0 := by positivity
  rw [eq_div_iff hl1_ne]
  have h1 : 2 * ((l : ℚ) + 1) *
      (-((1 / 2 : ℚ) * (k.factorial : ℚ)) +
        (l.factorial : ℚ) * ((k + 1).choose (l + 1) : ℚ) * ((k - l).factorial : ℚ)) =
      -((l : ℚ) + 1) * (k.factorial : ℚ) +
        2 * (l.factorial : ℚ) * ((k - l).factorial : ℚ) *
          (((l + 1 : ℕ) : ℚ) * ((k + 1).choose (l + 1) : ℚ)) := by
    push_cast; ring
  rw [mul_comm _ (2 * ((l : ℚ) + 1)), h1, hpas]
  push_cast
  linear_combination 2 * ((k : ℚ) + 1) * hchk

/-- **Corollary `co:poly` (degree)** (`main.tex:602`): `(eigPoly k l).natDegree = l` when
`2 ≤ l ≤ k`. -/
theorem natDegree_eigPoly {k l : ℕ} (hl2 : 2 ≤ l) (hlk : l ≤ k) :
    (eigPoly k l).natDegree = l := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (eigPoly_natDegree_le hl2) ?_
  rw [eigPoly_coeff_self hl2 hlk]
  have hnum_pos : 0 < (2 * (k : ℚ) - (l : ℚ) + 1) * (k.factorial : ℚ) := by
    have h1 : (0 : ℚ) < 2 * (k : ℚ) - (l : ℚ) + 1 := by
      have : (l : ℚ) ≤ (k : ℚ) := Nat.cast_le.mpr hlk
      linarith
    have h2 : (0 : ℚ) < (k.factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    exact mul_pos h1 h2
  have hden_pos : (0 : ℚ) < 2 * ((l : ℚ) + 1) := by positivity
  exact (div_pos hnum_pos hden_pos).ne'

/-- **Corollary `co:poly` (leading coefficient)** (`main.tex:602`): for `2 ≤ l ≤ k`,
`(eigPoly k l).leadingCoeff = ((2k - l + 1) k!) / (2(l + 1))`. -/
theorem leadingCoeff_eigPoly {k l : ℕ} (hl2 : 2 ≤ l) (hlk : l ≤ k) :
    (eigPoly k l).leadingCoeff =
      ((2 * (k : ℚ) - (l : ℚ) + 1) * (k.factorial : ℚ)) / (2 * ((l : ℚ) + 1)) := by
  rw [Polynomial.leadingCoeff, natDegree_eigPoly hl2 hlk, eigPoly_coeff_self hl2 hlk]

/-- **Proposition `pr:root` (i)** (`main.tex:614`): `l` is a root of `eigPoly k l` for
`2 ≤ l ≤ k`. -/
theorem eigPoly_isRoot_self {k l : ℕ} (hl2 : 2 ≤ l) (hlk : l ≤ k) :
    (eigPoly k l).IsRoot (l : ℚ) := by
  rw [Polynomial.IsRoot, eigPoly]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_prod]
  rw [← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
  have hk1 : 1 ≤ k := by omega
  have hterm2 : ∏ i ∈ Finset.range l, ((l : ℚ) - ((k : ℚ) + (i : ℚ))) =
      (-1 : ℚ) ^ l * (l.factorial : ℚ) * ((k - 1).choose l : ℚ) := by
    have hsub : ∀ i ∈ Finset.range l,
        ((l : ℚ) - ((k : ℚ) + (i : ℚ))) = (-1 : ℚ) * (((k - l : ℕ) + (i : ℕ) : ℕ) : ℚ) := by
      intro i hi
      have hil := Finset.mem_range.mp hi
      rw [Nat.cast_add, Nat.cast_sub hlk]
      ring
    rw [Finset.prod_congr rfl hsub, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range, ← Nat.cast_prod, prod_range_add_eq_factorial_mul_choose (k - l) l,
      show k - l + l - 1 = k - 1 by omega]
    push_cast
    ring
  have hterm3 : ∑ j ∈ Finset.Icc 0 l,
      (-1 : ℚ) ^ (l - j) * ((k - j).factorial : ℚ) *
        ∏ i ∈ Finset.range j, ((l : ℚ) - (((k + l : ℕ) : ℚ) - ((i + 1 : ℕ) : ℚ))) =
      (-1 : ℚ) ^ l * ((k - 1).factorial : ℚ) *
        ∑ j ∈ Finset.Icc 0 l, ((k : ℚ) - (j : ℚ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjl : j ≤ l := (Finset.mem_Icc.mp hj).2
    have hsub : ∀ i ∈ Finset.range j,
        ((l : ℚ) - (((k + l : ℕ) : ℚ) - ((i + 1 : ℕ) : ℚ))) =
          (-1 : ℚ) * (((k - 1 - i : ℕ) : ℚ)) := by
      intro i hi
      have hij : i < j := Finset.mem_range.mp hi
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add,
        Nat.cast_one]
      ring
    have hprod_rev : ∏ i ∈ Finset.range j, ((k - 1 - i : ℕ) : ℚ) =
        ∏ u ∈ Finset.range j, ((k - j : ℕ) + (u : ℚ)) := by
      refine Finset.prod_bij (fun i _ ↦ j - 1 - i)
        (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
        (fun i₁ hi₁ i₂ hi₂ h ↦ by
          have h1 := Finset.mem_range.mp hi₁
          have h2 := Finset.mem_range.mp hi₂
          omega)
        (fun u hu ↦ ⟨j - 1 - u, Finset.mem_range.mpr (by have := Finset.mem_range.mp hu; omega),
          by have := Finset.mem_range.mp hu; omega⟩)
        (fun i hi ↦ by
          have hij := Finset.mem_range.mp hi
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega),
            Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
          ring)
    rw [Finset.prod_congr rfl hsub, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range, hprod_rev]
    have hpow : (-1 : ℚ) ^ (l - j) * (-1 : ℚ) ^ j = (-1 : ℚ) ^ l := by
      rw [← pow_add, Nat.sub_add_cancel hjl]
    have hfac := factorial_sub_mul_prod_range_sub (R := ℚ) hk1 (hjl.trans hlk)
    calc
      (-1 : ℚ) ^ (l - j) * ((k - j).factorial : ℚ) *
          ((-1 : ℚ) ^ j * ∏ u ∈ Finset.range j, ((k - j : ℕ) + (u : ℚ)))
          = ((-1 : ℚ) ^ (l - j) * (-1 : ℚ) ^ j) *
              (((k - j).factorial : ℚ) * ∏ u ∈ Finset.range j, ((k - j : ℕ) + (u : ℚ))) := by
            ring
      _ = (-1 : ℚ) ^ l * (((k - 1).factorial : ℚ) * ((k - j : ℕ) : ℚ)) := by
            rw [hpow, hfac]
      _ = (-1 : ℚ) ^ l * ((k - 1).factorial : ℚ) * ((k : ℚ) - (j : ℚ)) := by
            rw [Nat.cast_sub (hjl.trans hlk)]; ring
  rw [hterm2, hterm3]
  have hsum := sum_Icc_sub_eq k l
  have hch_pred := mul_choose_pred_eq hk1 hlk
  have hpas : ((l + 1 : ℕ) : ℚ) * ((k + 1).choose (l + 1) : ℚ) =
      ((k + 1 : ℕ) : ℚ) * (k.choose l : ℚ) := by
    exact_mod_cast (mul_comm (l + 1) _).trans (Nat.add_one_mul_choose_eq k l).symm
  have hkf : (k.factorial : ℚ) = (k : ℚ) * ((k - 1).factorial : ℚ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega)).symm
  push_cast
  push_cast at hsum hpas
  rw [Nat.cast_sub hlk] at hch_pred
  rw [hkf]
  linear_combination
    -((-1 : ℚ) ^ l * (1 / 2 : ℚ) * (l.factorial : ℚ) * ((k - 1).factorial : ℚ) * hch_pred) +
      (-1 : ℚ) ^ l * (1 / 2 : ℚ) * (l.factorial : ℚ) * ((k - 1).factorial : ℚ) *
        ((k + 1).choose (l + 1) : ℚ) * hsum +
      (-1 : ℚ) ^ l * (1 / 2 : ℚ) * (l.factorial : ℚ) * ((k - 1).factorial : ℚ) *
        (2 * (k : ℚ) - (l : ℚ)) * hpas

/-- **Proposition `pr:root` (ii)** (`main.tex:615`): if `l ≤ k` and `l` is odd (in particular,
for `2 ≤ l ≤ k` as in `pr:root`), then `2k` is a root of `eigPoly k l`. -/
theorem eigPoly_isRoot_two_mul {k l : ℕ} (hlk : l ≤ k) (hodd : Odd l) :
    (eigPoly k l).IsRoot (2 * (k : ℚ)) := by
  rw [Polynomial.IsRoot]
  have hev : (eigPoly k l).eval (2 * (k : ℚ)) =
      (-1 : ℚ) ^ l * (1 / 2 : ℚ) * (l.factorial : ℚ) * (k.factorial : ℚ) * (k.choose l : ℚ) *
          (-1 : ℚ) -
        (1 / 2 : ℚ) * (k.factorial : ℚ) *
          ∏ i ∈ Finset.range l, ((k : ℚ) - (i : ℚ)) +
        (l.factorial : ℚ) * ((k + 1).choose (l + 1) : ℚ) *
          ∑ j ∈ Finset.Icc 0 l,
            (-1 : ℚ) ^ (l - j) * ((k - j).factorial : ℚ) *
              ∏ i ∈ Finset.range j, (((k - l : ℕ) : ℚ) + (i : ℚ) + 1) := by
    simp only [eigPoly, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_prod]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
    have ht1 : (2 * (k : ℚ) - ((2 * k + 1 : ℕ) : ℚ)) = -1 := by push_cast; ring
    have ht2 : ∀ i : ℕ, 2 * (k : ℚ) - ((k : ℚ) + (i : ℚ)) = (k : ℚ) - (i : ℚ) := fun i ↦ by ring
    have ht3 : ∀ i : ℕ,
        2 * (k : ℚ) - (((k + l : ℕ) : ℚ) - ((i + 1 : ℕ) : ℚ)) =
          ((k - l : ℕ) : ℚ) + (i : ℚ) + 1 := fun i ↦ by
      rw [Nat.cast_sub hlk]; push_cast; ring
    simp_rw [ht1, ht2, ht3]
  have hmul : ((k - l).factorial : ℚ) * (eigPoly k l).eval (2 * (k : ℚ)) =
      ((1 / 2 : ℚ) * (k.factorial : ℚ) ^ 2 - (1 / 2 : ℚ) * (k.factorial : ℚ) ^ 2) +
        (l.factorial : ℚ) * ((k + 1).choose (l + 1) : ℚ) *
          ∑ j ∈ Finset.Icc 0 l,
            (-1 : ℚ) ^ (l - j) * ((k - j).factorial : ℚ) * ((k - l + j).factorial : ℚ) := by
    rw [hev, mul_add, mul_sub]
    have hpow_neg : (-1 : ℚ) ^ l = -1 := hodd.neg_one_pow
    have hchk : (k.choose l : ℚ) * (l.factorial : ℚ) * ((k - l).factorial : ℚ) =
        (k.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hlk
    have hprod2 : ((k - l).factorial : ℚ) * ∏ i ∈ Finset.range l, ((k : ℚ) - (i : ℚ)) =
        (k.factorial : ℚ) := prod_range_sub_eq_factorial_div hlk
    have hsum3 : ((k - l).factorial : ℚ) *
        ∑ j ∈ Finset.Icc 0 l,
          (-1 : ℚ) ^ (l - j) * ((k - j).factorial : ℚ) *
            ∏ i ∈ Finset.range j, (((k - l : ℕ) : ℚ) + (i : ℚ) + 1) =
        ∑ j ∈ Finset.Icc 0 l,
          (-1 : ℚ) ^ (l - j) * ((k - j).factorial : ℚ) * ((k - l + j).factorial : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hfac := factorial_mul_prod_range_add_one (R := ℚ) (k - l) j
      linear_combination (-1 : ℚ) ^ (l - j) * ((k - j).factorial : ℚ) * hfac
    have ht1 : ((k - l).factorial : ℚ) *
        ((-1 : ℚ) ^ l * (1 / 2 : ℚ) * (l.factorial : ℚ) * (k.factorial : ℚ) * (k.choose l : ℚ) *
          (-1 : ℚ)) =
        (1 / 2 : ℚ) * (k.factorial : ℚ) ^ 2 := by
      rw [hpow_neg]
      linear_combination (1 / 2 : ℚ) * (k.factorial : ℚ) * hchk
    have ht2 : ((k - l).factorial : ℚ) *
        ((1 / 2 : ℚ) * (k.factorial : ℚ) * ∏ i ∈ Finset.range l, ((k : ℚ) - (i : ℚ))) =
        (1 / 2 : ℚ) * (k.factorial : ℚ) ^ 2 := by
      linear_combination (1 / 2 : ℚ) * (k.factorial : ℚ) * hprod2
    have ht3 : ((k - l).factorial : ℚ) *
        ((l.factorial : ℚ) * ((k + 1).choose (l + 1) : ℚ) *
          ∑ j ∈ Finset.Icc 0 l,
            (-1 : ℚ) ^ (l - j) * ((k - j).factorial : ℚ) *
              ∏ i ∈ Finset.range j, (((k - l : ℕ) : ℚ) + (i : ℚ) + 1)) =
        (l.factorial : ℚ) * ((k + 1).choose (l + 1) : ℚ) *
          ∑ j ∈ Finset.Icc 0 l,
            (-1 : ℚ) ^ (l - j) * ((k - j).factorial : ℚ) * ((k - l + j).factorial : ℚ) := by
      rw [← hsum3]; ring
    rw [ht1, ht2, ht3]
  have hsum_zero : (∑ j ∈ Finset.Icc 0 l,
      (-1 : ℚ) ^ (l - j) * ((k - j).factorial : ℚ) * ((k - l + j).factorial : ℚ)) = 0 := by
    let S : ℚ := ∑ j ∈ Finset.Icc 0 l,
      (-1 : ℚ) ^ (l - j) * ((k - j).factorial : ℚ) * ((k - l + j).factorial : ℚ)
    have hneg : S = -S := by
      dsimp only [S]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun j _ ↦ l - j)
        (fun j hj ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _,
          by have := (Finset.mem_Icc.mp hj).2; omega⟩)
        (fun j₁ h₁ j₂ h₂ h ↦ by
          have := (Finset.mem_Icc.mp h₁).2
          have := (Finset.mem_Icc.mp h₂).2
          omega)
        (fun i hi ↦ ⟨l - i, Finset.mem_Icc.mpr ⟨Nat.zero_le _,
          by have := (Finset.mem_Icc.mp hi).2; omega⟩,
          by have := (Finset.mem_Icc.mp hi).2; omega⟩)
        (fun j hj ↦ ?_)
      have hjl : j ≤ l := (Finset.mem_Icc.mp hj).2
      have hpow_mul : (-1 : ℚ) ^ (l - j) * (-1 : ℚ) ^ j = -1 := by
        rw [← pow_add, Nat.sub_add_cancel hjl, hodd.neg_one_pow]
      have hpow_neg : (-1 : ℚ) ^ (l - j) = -((-1 : ℚ) ^ (l - (l - j))) := by
        rw [Nat.sub_sub_self hjl]
        have hsq : (-1 : ℚ) ^ j * (-1 : ℚ) ^ j = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc
          (-1 : ℚ) ^ (l - j)
              = (-1 : ℚ) ^ (l - j) * ((-1 : ℚ) ^ j * (-1 : ℚ) ^ j) := by rw [hsq, mul_one]
          _ = ((-1 : ℚ) ^ (l - j) * (-1 : ℚ) ^ j) * (-1 : ℚ) ^ j := by ring
          _ = -((-1 : ℚ) ^ j) := by rw [hpow_mul]; ring
      rw [hpow_neg, show k - (l - j) = k - l + j by omega,
        show k - l + (l - j) = k - j by omega]
      ring
    change S = 0
    linarith
  rw [hsum_zero, sub_self, zero_add, mul_zero] at hmul
  have hfac_ne : ((k - l).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact (mul_eq_zero.mp hmul).resolve_left hfac_ne

/-! ### 4. Distinctness of Eigenvalues -/

/-- **Question `qu:distinct` (at `(n, k)`)** (`main.tex:698-700`): whether the eigenvalues
`λ_1, λ_2, …, λ_k` of `M(n, k)` from Theorem `thm:matrixresults` (indexed by `0` for `λ_1` and
`2 ≤ l ≤ k` for `λ_l`) are pairwise distinct. -/
def WreathEigenvaluesPairwiseDistinctAt (n k : ℕ) [NeZero n] : Prop :=
  Set.InjOn (fun l ↦ wreathEigenvalue n l k) (insert 0 (Finset.Icc 2 k))

theorem wreathEigenvaluesPairwiseDistinctAt_iff (n k : ℕ) [NeZero n] :
    WreathEigenvaluesPairwiseDistinctAt n k ↔
      Set.InjOn (fun l ↦ wreathEigenvalue n l k) (insert 0 (Finset.Icc 2 k)) :=
  Iff.rfl

/-- **Question `qu:distinct` (universal form)** (`main.tex:698-700`): whether the eigenvalues
`λ_1, λ_2, …, λ_k` of `M(n, k)` are pairwise distinct for all `2 ≤ k` and `2 * k < n`. -/
def WreathEigenvaluesPairwiseDistinct : Prop :=
  ∀ n k : ℕ, [NeZero n] → 2 ≤ k → 2 * k < n → WreathEigenvaluesPairwiseDistinctAt n k

theorem wreathEigenvaluesPairwiseDistinct_def :
    WreathEigenvaluesPairwiseDistinct ↔
      ∀ n k : ℕ, [NeZero n] → 2 ≤ k → 2 * k < n → WreathEigenvaluesPairwiseDistinctAt n k :=
  Iff.rfl

/-- Concrete positive witness for Question `qu:distinct` at `(n, k) = (5, 2)`:
`λ_1 = 30 ≠ 6 = λ_2`. -/
theorem wreathEigenvaluesPairwiseDistinctAt_five_two :
    wreathEigenvalue 5 0 2 = 30 ∧ wreathEigenvalue 5 2 2 = 6 ∧
      WreathEigenvaluesPairwiseDistinctAt 5 2 := by
  have h0 : wreathEigenvalue 5 0 2 = 30 := by
    rw [wreathEigenvalue_zero_eq_eigenvalues₀ (by decide) (by decide),
      wreathMatrix_eigenvalues₀_zero_of_not_dvd (by decide) (by decide) (by decide)]
    norm_num [show Nat.gcd 5 2 = 1 by decide, Nat.factorial]
  have h2 : wreathEigenvalue 5 2 2 = 6 := by
    rw [wreathEigenvalue_coprime_two (by decide) (by decide) (by decide)]
    norm_num [Nat.factorial]
  refine ⟨h0, h2, fun i hi j hj hij ↦ ?_⟩
  simp only [Finset.coe_Icc, Set.mem_insert_iff, Set.mem_Icc] at hi hj
  rcases hi with rfl | ⟨hi1, hi2⟩ <;> rcases hj with rfl | ⟨hj1, hj2⟩
  · rfl
  · have : j = 2 := by omega
    subst this; linarith
  · have : i = 2 := by omega
    subst this; linarith
  · have hi_eq : i = 2 := by omega
    have hj_eq : j = 2 := by omega
    rw [hi_eq, hj_eq]

/-- Concrete positive witness for Question `qu:distinct` at `(n, k) = (7, 3)`:
`λ_1 = 504`, `λ_2 = 120`, `λ_3 = 24` are pairwise distinct. -/
theorem wreathEigenvaluesPairwiseDistinctAt_seven_three :
    wreathEigenvalue 7 0 3 = 504 ∧ wreathEigenvalue 7 2 3 = 120 ∧
      wreathEigenvalue 7 3 3 = 24 ∧ WreathEigenvaluesPairwiseDistinctAt 7 3 := by
  have h0 : wreathEigenvalue 7 0 3 = 504 := by
    rw [wreathEigenvalue_zero_eq_eigenvalues₀ (by decide) (by decide),
      wreathMatrix_eigenvalues₀_zero_of_not_dvd (by decide) (by decide) (by decide)]
    norm_num [show Nat.gcd 7 3 = 1 by decide, Nat.factorial]
  have h2 : wreathEigenvalue 7 2 3 = 120 := by
    rw [wreathEigenvalue_coprime_two (by decide) (by decide) (by decide)]
    norm_num [Nat.factorial]
  have h3 : wreathEigenvalue 7 3 3 = 24 := by
    rw [wreathEigenvalue_coprime_three (by decide) (by decide) (by decide)]
    norm_num [Nat.factorial]
  refine ⟨h0, h2, h3, fun i hi j hj hij ↦ ?_⟩
  simp only [Finset.coe_Icc, Set.mem_insert_iff, Set.mem_Icc] at hi hj
  rcases hi with rfl | ⟨hi1, hi2⟩ <;> rcases hj with rfl | ⟨hj1, hj2⟩
  · rfl
  · rcases (by omega : j = 2 ∨ j = 3) with rfl | rfl <;> linarith
  · rcases (by omega : i = 2 ∨ i = 3) with rfl | rfl <;> linarith
  · rcases (by omega : i = 2 ∨ i = 3) with rfl | rfl <;>
      rcases (by omega : j = 2 ∨ j = 3) with rfl | rfl <;> first | rfl | linarith

end Papers.arxiv_2501_07269
