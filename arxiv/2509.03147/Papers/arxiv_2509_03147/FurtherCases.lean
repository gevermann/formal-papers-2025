module

/- Source paper attribution (adapted work):
   Title: Colored base-3 partitions, sequences of polynomials, and perfect numbers
   Authors: Karl Dilcher, Larry Ericksen
   Source: https://arxiv.org/abs/2509.03147 (arXiv:2509.03147, 2025-09-03)
   Copyright © 2025 Karl Dilcher, Larry Ericksen.
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   (legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
   Provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   No endorsement by the authors or licensor is implied. -/

public import PaperLib.Algebra.Polynomial.SelfReciprocal
public import Papers.arxiv_2509_03147.ChebyshevSubsequences

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Further Polynomial Specializations (Section 5.3)

Formalization of Section 5.3 ("Further cases") of Karl Dilcher and Larry Ericksen, *Colored base-3
partitions, sequences of polynomials, and perfect numbers* (`arXiv:2509.03147`,
`perfect7.tex`).

We define the six single-variable polynomial specializations `polyCase1`–`polyCase6` arising from
`base3Q` at `(z, z, 1, 1)`, `(z, z, z, z)`, `(1, 1, z, z^2)`, `(z, z, z, 1)`, `(1, z, z, z^2)`,
and `(z, 1, z, z^2)`, establish their recurrences, degrees, constant/leading coefficients,
combinatorial interpretations over `restrictedBase3Partitions ((3^n - 3)/2)`, palindromicity
(`Polynomial.IsSelfReciprocal`) for cases (1), (3), (5), and (6), zero-locus theorems via
Chebyshev polynomials `U_n` for cases (3), (5), and (6), and universal divisibility
(`m ∣ n → polyCase_i R m ∣ polyCase_i R n`) for all six families.

## Main declarations

- Symmetry: `base3Factor_swap_w_x`, `base3Seq_swap_w_x`, `base3Q_swap_w_x`, `base3W1_swap_w_x`,
  `base3W2_swap_w_x`.
- Case (1) `(z, z, 1, 1)`: `polyCase1`, `polyCase1_def`, `map_polyCase1`, `polyCase1_zero`,
  `polyCase1_one`, `polyCase1_two`, `base3W1_case1`, `base3W2_case1`, `polyCase1_add_two`,
  `polyCase1_recurrence`, `coeff_zero_polyCase1`, `monic_polyCase1`, `natDegree_polyCase1`,
  `coeff_polyCase1_eq_card`, `isSelfReciprocal_polyCase1`, `polyCase1_dvd_of_dvd`.
- Case (2) `(z, z, z, z)`: `polyCase2`, `polyCase2_def`, `map_polyCase2`, `polyCase2_zero`,
  `polyCase2_one`, `polyCase2_two`, `base3W1_case2`, `base3W2_case2`, `polyCase2_add_two`,
  `polyCase2_recurrence`, `monic_polyCase2`, `natDegree_polyCase2`, `coeff_zero_polyCase2`,
  `coeff_polyCase2_eq_card`, `polyCase2_dvd_of_dvd`, `not_isSelfReciprocal_polyCase2_two`.
- Case (3) `(1, 1, z, z^2)`: `polyCase3`, `polyCase3_def`, `map_polyCase3`, `polyCase3_zero`,
  `polyCase3_one`, `polyCase3_two`, `base3W1_case3`, `base3W2_case3`, `polyCase3_add_two`,
  `polyCase3_recurrence`, `coeff_zero_polyCase3`, `eval_neg_one_polyCase3`, `natDegree_polyCase3`,
  `leadingCoeff_polyCase3`, `isSelfReciprocal_polyCase3`, `isSelfReciprocal_polyCase3_of_charZero`,
  `coeff_polyCase3_eq_card`, `norm_eq_one_of_isRoot_polyCase3`, `isRoot_polyCase3_two`,
  `isRoot_polyCase3_zero_zero`, `polyCase3_dvd_of_dvd`.
- Case (4) `(z, z, z, 1)`: `polyCase4`, `polyCase4_def`, `map_polyCase4`, `polyCase4_zero`,
  `polyCase4_one`, `polyCase4_two`, `base3W1_case4`, `base3W2_case4`, `polyCase4_add_two`,
  `polyCase4_recurrence`, `monic_polyCase4`, `natDegree_polyCase4`, `coeff_zero_polyCase4`,
  `coeff_polyCase4_eq_card`, `polyCase4_dvd_of_dvd`, `not_isSelfReciprocal_polyCase4_two`.
- Case (5) `(1, z, z, z^2)`: `polyCase5`, `polyCase5_def`, `map_polyCase5`, `polyCase5_zero`,
  `polyCase5_one`, `polyCase5_two`, `base3W1_case5`, `base3W2_case5`, `polyCase5_add_two`,
  `polyCase5_recurrence`, `coeff_zero_polyCase5`, `monic_polyCase5`, `natDegree_polyCase5`,
  `coeff_polyCase5_eq_card`, `isSelfReciprocal_polyCase5`, `isRoot_polyCase5_locus`,
  `isRoot_polyCase5_locus_neg_four`, `exists_isRoot_polyCase5_three_neg_real`,
  `polyCase5_dvd_of_dvd`.
- Case (6) `(z, 1, z, z^2)`: `polyCase6`, `polyCase6_def`, `polyCase6_eq_polyCase5`,
  `map_polyCase6`, `polyCase6_zero`, `polyCase6_one`, `polyCase6_two`, `base3W1_case6`,
  `base3W2_case6`, `polyCase6_add_two`, `polyCase6_recurrence`, `coeff_zero_polyCase6`,
  `monic_polyCase6`, `natDegree_polyCase6`, `coeff_polyCase6_eq_card`,
  `isSelfReciprocal_polyCase6`, `isRoot_polyCase6_locus`, `isRoot_polyCase6_locus_neg_four`,
  `polyCase6_dvd_of_dvd`.

## Source correspondence

Anchored to `perfect7.tex` (Section 5.3):
- Case (1) `Z = (z, z, 1, 1)`: `polyCase1`, `coeff_polyCase1_eq_card`,
  `isSelfReciprocal_polyCase1`.
- Case (2) `Z = (z, z, z, z)`: `polyCase2`, `coeff_polyCase2_eq_card`.
- Case (3) `Z = (1, 1, z, z^2)`: `polyCase3`, `coeff_polyCase3_eq_card`,
  `isSelfReciprocal_polyCase3`, `norm_eq_one_of_isRoot_polyCase3`.
- Case (4) `Z = (z, z, z, 1)`: `polyCase4`, `coeff_polyCase4_eq_card`.
- Case (5) `Z = (1, z, z, z^2)`: `polyCase5`, `coeff_polyCase5_eq_card`,
  `isSelfReciprocal_polyCase5`, `isRoot_polyCase5_locus`, `isRoot_polyCase5_locus_neg_four`.
- Case (6) `Z = (z, 1, z, z^2)`: `polyCase6`, `polyCase6_eq_polyCase5`,
  `coeff_polyCase6_eq_card`, `isSelfReciprocal_polyCase6`, `isRoot_polyCase6_locus`,
  `isRoot_polyCase6_locus_neg_four`.

## Formalization notes

- In Section 5.3, the combinatorial coefficient interpretations and zero-locus claims tacitly assume
  `1 ≤ n` (`Q_0(Z) = 0` whereas `(3^0 - 3) / 2 = 0` in `ℕ`), so `coeff_polyCase1_eq_card`–
  `coeff_polyCase6_eq_card` and the zero-locus theorems carry `1 ≤ n` (witnessed by
  `isRoot_polyCase3_zero_zero`).
- Palindromicity (`Polynomial.IsSelfReciprocal`) holds for all `n : ℕ` (including `n = 0`); for
  Case (3) it holds over any commutative ring with `NoZeroDivisors` or `CharZero` (when `2` is
  nilpotent, such as `ℤ/4ℤ` at `n = 3`, the constant and degree-`2(n - 1)` coefficients vanish).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_03147

open Combinatorics
open scoped BigOperators Finset Polynomial

/-! ### Symmetry in `(w, x)` and reusable helpers -/

/-- Swapping `w` and `x` leaves each generating-product factor `base3Factor` unchanged. -/
theorem base3Factor_swap_w_x {R : Type*} [CommSemiring R] (w x y z : R) (j : ℕ) :
    base3Factor w x y z j = base3Factor x w y z j := by
  rw [base3Factor_def, base3Factor_def,
    mul_comm (1 + PowerSeries.C w * PowerSeries.X ^ (3 ^ j))]

/-- Swapping `w` and `x` leaves `base3Seq` unchanged. -/
theorem base3Seq_swap_w_x {R : Type*} [CommSemiring R] (w x y z : R) (n : ℕ) :
    base3Seq w x y z n = base3Seq x w y z n := by
  rw [base3Seq_def, base3Seq_def]; simp_rw [base3Factor_swap_w_x]

/-- Swapping `w` and `x` leaves `base3Q` unchanged. -/
theorem base3Q_swap_w_x {R : Type*} [CommSemiring R] (w x y z : R) (n : ℕ) :
    base3Q w x y z n = base3Q x w y z n := by
  rw [base3Q_def, base3Q_def, base3Seq_swap_w_x]

/-- Swapping `w` and `x` leaves `base3W1` unchanged. -/
theorem base3W1_swap_w_x {R : Type*} [CommSemiring R] (w x y z : R) :
    base3W1 w x y z = base3W1 x w y z := by rw [base3W1_def, base3W1_def]; ring

/-- Swapping `w` and `x` leaves `base3W2` unchanged. -/
theorem base3W2_swap_w_x {R : Type*} [CommSemiring R] (w x y z : R) :
    base3W2 w x y z = base3W2 x w y z := by rw [base3W2_def, base3W2_def]; ring

private lemma map_base3Q_X_pow {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (a b c d n : ℕ) :
    (base3Q ((Polynomial.X : R[X]) ^ a) (Polynomial.X ^ b) (Polynomial.X ^ c)
        (Polynomial.X ^ d) n).map φ =
      base3Q ((Polynomial.X : S[X]) ^ a) (Polynomial.X ^ b) (Polynomial.X ^ c)
        (Polynomial.X ^ d) n := by
  rw [← Polynomial.coe_mapRingHom, map_base3Q]
  simp only [map_pow, Polynomial.coe_mapRingHom, Polynomial.map_X]

private lemma eval_base3Q_X_pow {R : Type*} [CommRing R] (a b c d n : ℕ) (r : R) :
    (base3Q ((Polynomial.X : R[X]) ^ a) (Polynomial.X ^ b) (Polynomial.X ^ c)
        (Polynomial.X ^ d) n).eval r =
      base3Q (r ^ a) (r ^ b) (r ^ c) (r ^ d) n := by
  rw [← Polynomial.coe_evalRingHom, map_base3Q]
  simp only [map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_X]

private lemma coeff_base3Q_X_pow {R : Type*} [CommRing R] (a b c d : ℕ)
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (base3Q ((Polynomial.X : R[X]) ^ a) (Polynomial.X ^ b) (Polynomial.X ^ c)
        (Polynomial.X ^ d) n).coeff k =
      ((#{Λ ∈ restrictedBase3Partitions ((3 ^ n - 3) / 2) |
        a * overlineCount Λ + b * tildeCount Λ + c * singleUnmarkedCount Λ +
          d * pairUnmarkedCount Λ = k} : ℕ) : R) := by
  classical
  rw [base3Q_eq_base3Seq_of_pos _ _ _ _ hn, base3Seq_eq_sum_restrictedBase3Partitions,
    ← Polynomial.lcoeff_apply, map_sum, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun Λ _ ↦ ?_
  have hpow :
      ((Polynomial.X : R[X]) ^ a) ^ overlineCount Λ * ((Polynomial.X ^ b) ^ tildeCount Λ) *
        ((Polynomial.X ^ c) ^ singleUnmarkedCount Λ) *
        ((Polynomial.X ^ d) ^ pairUnmarkedCount Λ) =
      Polynomial.X ^ (a * overlineCount Λ + b * tildeCount Λ + c * singleUnmarkedCount Λ +
        d * pairUnmarkedCount Λ) := by simp only [← pow_mul, ← pow_add]
  rw [Polynomial.lcoeff_apply, hpow, Polynomial.coeff_X_pow]
  by_cases hk : a * overlineCount Λ + b * tildeCount Λ + c * singleUnmarkedCount Λ +
      d * pairUnmarkedCount Λ = k
  · simp [hk]
  · simp [hk, Ne.symm hk]

private lemma reflect_symm_quad {R : Type*} [CommRing R] (a b : R) :
    (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
        Polynomial.C a).natDegree ≤ 2 ∧
      (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
        Polynomial.C a).reflect 2 =
      Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C a := by
  have hd1 := Polynomial.natDegree_C_mul_X_pow_le a 2
  have hd2 : (Polynomial.C b * Polynomial.X).natDegree ≤ 1 := by
    simpa using Polynomial.natDegree_C_mul_X_pow_le b 1
  have hd3 := (Polynomial.natDegree_C a).le
  have h12 := Polynomial.natDegree_add_le (Polynomial.C a * Polynomial.X ^ 2)
    (Polynomial.C b * Polynomial.X)
  have h123 := Polynomial.natDegree_add_le
    (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X) (Polynomial.C a)
  refine ⟨by omega, ?_⟩
  rw [Polynomial.reflect_add, Polynomial.reflect_add, Polynomial.reflect_C_mul_X_pow,
    show Polynomial.revAt 2 2 = 0 by decide, pow_zero, mul_one,
    show Polynomial.C b * (Polynomial.X : R[X]) = Polynomial.C b * Polynomial.X ^ 1 by simp,
    Polynomial.reflect_C_mul_X_pow, show Polynomial.revAt 2 1 = 1 by decide, pow_one,
    Polynomial.reflect_C]
  ring

private lemma reflect_symm_cubic {R : Type*} [CommRing R] (a b : R) :
    (Polynomial.C a * Polynomial.X ^ 3 + Polynomial.C b * Polynomial.X ^ 2 +
        Polynomial.C b * Polynomial.X + Polynomial.C a).natDegree ≤ 3 ∧
      (Polynomial.C a * Polynomial.X ^ 3 + Polynomial.C b * Polynomial.X ^ 2 +
        Polynomial.C b * Polynomial.X + Polynomial.C a).reflect 3 =
      Polynomial.C a * Polynomial.X ^ 3 + Polynomial.C b * Polynomial.X ^ 2 +
        Polynomial.C b * Polynomial.X + Polynomial.C a := by
  have hd1 := Polynomial.natDegree_C_mul_X_pow_le a 3
  have hd2 := Polynomial.natDegree_C_mul_X_pow_le b 2
  have hd3 : (Polynomial.C b * Polynomial.X).natDegree ≤ 1 := by
    simpa using Polynomial.natDegree_C_mul_X_pow_le b 1
  have hd4 := (Polynomial.natDegree_C a).le
  have h12 := Polynomial.natDegree_add_le (Polynomial.C a * Polynomial.X ^ 3)
    (Polynomial.C b * Polynomial.X ^ 2)
  have h123 := Polynomial.natDegree_add_le
    (Polynomial.C a * Polynomial.X ^ 3 + Polynomial.C b * Polynomial.X ^ 2)
    (Polynomial.C b * Polynomial.X)
  have h1234 := Polynomial.natDegree_add_le (Polynomial.C a * Polynomial.X ^ 3 +
    Polynomial.C b * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X) (Polynomial.C a)
  refine ⟨by omega, ?_⟩
  rw [Polynomial.reflect_add, Polynomial.reflect_add, Polynomial.reflect_add,
    Polynomial.reflect_C_mul_X_pow, show Polynomial.revAt 3 3 = 0 by decide, pow_zero, mul_one,
    Polynomial.reflect_C_mul_X_pow, show Polynomial.revAt 3 2 = 1 by decide, pow_one,
    show Polynomial.C b * (Polynomial.X : R[X]) = Polynomial.C b * Polynomial.X ^ 1 by simp,
    Polynomial.reflect_C_mul_X_pow, show Polynomial.revAt 3 1 = 2 by decide, Polynomial.reflect_C]
  ring

private lemma reflect_two_X_pow_add_one_sq {R : Type*} [CommRing R] (k : ℕ) :
    (2 * Polynomial.X ^ k * (Polynomial.X + 1) ^ 2 : R[X]).natDegree ≤ 2 * k + 2 ∧
      (2 * Polynomial.X ^ k * (Polynomial.X + 1) ^ 2 : R[X]).reflect (2 * k + 2) =
        2 * Polynomial.X ^ k * (Polynomial.X + 1) ^ 2 := by
  have hq := reflect_symm_quad (2 : R) 4
  have hXk : (Polynomial.X ^ k : R[X]).natDegree ≤ 2 * k :=
    (Polynomial.natDegree_X_pow_le (R := R) (n := k)).trans (by omega)
  have hXk_ref : (Polynomial.X ^ k : R[X]).reflect (2 * k) = Polynomial.X ^ k := by
    rw [Polynomial.reflect_monomial, Polynomial.revAt_le (by omega), show 2 * k - k = k by omega]
  have heq : (Polynomial.C (2 : R) * Polynomial.X ^ 2 + Polynomial.C 4 * Polynomial.X +
      Polynomial.C 2) * Polynomial.X ^ k = 2 * Polynomial.X ^ k * (Polynomial.X + 1) ^ 2 := by
    simp only [map_ofNat]; ring
  rw [← heq]
  refine ⟨Polynomial.natDegree_mul_le.trans (by omega), ?_⟩
  rw [add_comm (2 * k) 2, Polynomial.reflect_mul _ (Polynomial.X ^ k) hq.1 hXk, hq.2, hXk_ref]

private lemma seq_natDegree_le_and_reflect {R : Type*} [CommRing R] {q : ℕ → R[X]}
    {W1 W2 : R[X]} {d : ℕ} (hq0 : q 0 = 0) (hq1 : q 1 = 1)
    (hrec : ∀ n, q (n + 2) = W1 * q (n + 1) - W2 * q n)
    (hdeg1 : W1.natDegree ≤ d) (hdeg2 : W2.natDegree ≤ 2 * d)
    (href1 : W1.reflect d = W1) (href2 : W2.reflect (2 * d) = W2) (n : ℕ) :
    (q (n + 1)).natDegree ≤ d * n ∧ (q (n + 1)).reflect (d * n) = q (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [hq1]
  | one =>
    have hq2 : q 2 = W1 := by rw [hrec 0, hq1, hq0, mul_one, mul_zero, sub_zero]
    simpa [hq2] using ⟨hdeg1, href1⟩
  | more n ih0 ih1 =>
    rw [hrec (n + 1)]
    have hd1 : (W1 * q (n + 2)).natDegree ≤ d * (n + 2) := Polynomial.natDegree_mul_le.trans
      (by have := ih1.1; nlinarith)
    have hd2 : (W2 * q (n + 1)).natDegree ≤ d * (n + 2) := Polynomial.natDegree_mul_le.trans
      (by have := ih0.1; nlinarith)
    refine ⟨by simpa using Polynomial.natDegree_sub_le_of_le hd1 hd2, ?_⟩
    rw [Polynomial.reflect_sub, show d * (n + 2) = d + d * (n + 1) by ring,
      Polynomial.reflect_mul W1 (q (n + 2)) hdeg1 ih1.1, href1, ih1.2,
      show d + d * (n + 1) = 2 * d + d * n by ring,
      Polynomial.reflect_mul W2 (q (n + 1)) hdeg2 ih0.1, href2, ih0.2]

private lemma seq_coeff_zero {R : Type*} [CommRing R] {q : ℕ → R[X]}
    {W1 W2 : R[X]} (hq0 : q 0 = 0) (hq1 : q 1 = 1)
    (hrec : ∀ n, q (n + 2) = W1 * q (n + 1) - W2 * q n)
    (hW2 : W2.coeff 0 = 0) (n : ℕ) : (q (n + 1)).coeff 0 = W1.coeff 0 ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [hq1]
  | one => simp [hrec 0, hq1, hq0]
  | more n _ ih1 =>
    rw [hrec (n + 1), Polynomial.coeff_sub, Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero,
      hW2, zero_mul, sub_zero, ih1, ← pow_succ']

private lemma isSelfReciprocal_of_natDegree_le_of_reflect {R : Type*} [CommRing R] {p : R[X]}
    {N : ℕ} (hdeg : p.natDegree ≤ N) (href : p.reflect N = p) (hc0 : p.coeff 0 ≠ 0) :
    p.natDegree = N ∧ p.leadingCoeff = p.coeff 0 ∧ p.IsSelfReciprocal := by
  have hcN : p.coeff N = p.coeff 0 := by
    conv_lhs => rw [← href]; exact Polynomial.coeff_reflect_self p N
  have hdeg_eq : p.natDegree = N :=
    le_antisymm hdeg (Polynomial.le_natDegree_of_ne_zero (hcN ▸ hc0))
  exact ⟨hdeg_eq, by rw [Polynomial.leadingCoeff, hdeg_eq, hcN],
    by rw [Polynomial.isSelfReciprocal_iff, Polynomial.reverse, hdeg_eq, href]⟩

private lemma seq_palindromic_unit_props {R : Type*} [CommRing R] {q : ℕ → R[X]}
    {W1 W2 : R[X]} {d : ℕ} (hq0 : q 0 = 0) (hq1 : q 1 = 1)
    (hrec : ∀ n, q (n + 2) = W1 * q (n + 1) - W2 * q n)
    (hdeg1 : W1.natDegree ≤ d) (hdeg2 : W2.natDegree ≤ 2 * d)
    (href1 : W1.reflect d = W1) (href2 : W2.reflect (2 * d) = W2)
    (hW1_c0 : W1.coeff 0 = 1) (hW2_c0 : W2.coeff 0 = 0) :
    (∀ {n}, 1 ≤ n → (q n).coeff 0 = 1) ∧ (∀ {n}, 1 ≤ n → (q n).Monic) ∧
      (∀ [Nontrivial R] {n}, 1 ≤ n → (q n).natDegree = d * (n - 1)) ∧
      (∀ n, (q n).IsSelfReciprocal) := by
  have hc0 : ∀ {n}, 1 ≤ n → (q n).coeff 0 = 1 := fun {n} hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [seq_coeff_zero hq0 hq1 hrec hW2_c0 m, hW1_c0, one_pow]
  refine ⟨hc0, fun {n} hn ↦ ?_, fun _ {n} hn ↦ ?_, fun n ↦ ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h := seq_natDegree_le_and_reflect hq0 hq1 hrec hdeg1 hdeg2 href1 href2 m
    have hcm : (q (m + 1)).coeff (d * m) = 1 := by
      conv_lhs => rw [← h.2]; rw [Polynomial.coeff_reflect_self, hc0 (by omega)]
    exact Polynomial.monic_of_natDegree_le_of_coeff_eq_one (d * m) h.1 hcm
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h := seq_natDegree_le_and_reflect hq0 hq1 hrec hdeg1 hdeg2 href1 href2 m
    simpa using (isSelfReciprocal_of_natDegree_le_of_reflect h.1 h.2
      (by rw [hc0 (by omega)]; exact one_ne_zero)).1
  · cases n with
    | zero => rw [hq0]; exact Polynomial.isSelfReciprocal_zero
    | succ m =>
      by_cases hsub : Subsingleton R
      · rw [Subsingleton.elim (q (m + 1)) 0]; exact Polynomial.isSelfReciprocal_zero
      · have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hsub
        have h := seq_natDegree_le_and_reflect hq0 hq1 hrec hdeg1 hdeg2 href1 href2 m
        exact (isSelfReciprocal_of_natDegree_le_of_reflect h.1 h.2
          (by rw [hc0 (by omega)]; exact one_ne_zero)).2.2

private lemma seq_monic_and_natDegree {R : Type*} [CommRing R] {q : ℕ → R[X]}
    {W1 W2 : R[X]} {d : ℕ} (hq0 : q 0 = 0) (hq1 : q 1 = 1)
    (hrec : ∀ n, q (n + 2) = W1 * q (n + 1) - W2 * q n)
    (hmon1 : W1.Monic) (hdeg1_nt : ∀ [Nontrivial R], W1.natDegree = d)
    (hdeg2 : ∀ [Nontrivial R], W2.natDegree < 2 * d) :
    (∀ {n}, 1 ≤ n → (q n).Monic) ∧
      (∀ [Nontrivial R] {n}, 1 ≤ n → (q n).natDegree = d * (n - 1)) := by
  have hnt : ∀ [Nontrivial R] n, (q (n + 1)).Monic ∧ (q (n + 1)).natDegree = d * n := by
    intro _ n; induction n using Nat.twoStepInduction with
    | zero => simp [hq1]
    | one =>
      have hq2 : q 2 = W1 := by rw [hrec 0, hq1, hq0, mul_one, mul_zero, sub_zero]
      simpa [hq2] using ⟨hmon1, hdeg1_nt⟩
    | more n ih0 ih1 =>
      rw [hrec (n + 1)]
      have hleft_mon : (W1 * q (n + 2)).Monic := hmon1.mul ih1.1
      have hleft_deg : (W1 * q (n + 2)).natDegree = d * (n + 2) := by
        rw [hmon1.natDegree_mul' ih1.1.ne_zero, hdeg1_nt, ih1.2]; ring
      have hright_deg : (W2 * q (n + 1)).natDegree < (W1 * q (n + 2)).natDegree :=
        Polynomial.natDegree_mul_le.trans_lt (by
          have h1 : W2.natDegree < 2 * d := hdeg2
          have h2 : (q (n + 1)).natDegree = d * n := ih0.2; linarith)
      have hlt_deg := Polynomial.degree_lt_degree hright_deg
      exact ⟨by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_sub_of_degree_lt hlt_deg]; exact hleft_mon,
        by rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hright_deg, hleft_deg]⟩
  refine ⟨fun {n} hn ↦ ?_, fun _ {n} hn ↦ ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    by_cases hsub : Subsingleton R
    · rw [Subsingleton.elim (q (m + 1)) 0]; exact Polynomial.monic_of_subsingleton 0
    · have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hsub; exact (hnt m).1
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; simpa using (hnt m).2

private lemma cubic_tail_monic_deg {R : Type*} [CommRing R] (a b c d e : ℕ) (he : e ≤ 5) :
    (Polynomial.X ^ 3 + ((a : ℕ) : R[X]) * Polynomial.X ^ 2 +
        ((b : ℕ) : R[X]) * Polynomial.X).Monic ∧
      (∀ [Nontrivial R], (Polynomial.X ^ 3 + ((a : ℕ) : R[X]) * Polynomial.X ^ 2 +
        ((b : ℕ) : R[X]) * Polynomial.X).natDegree = 3) ∧
      (∀ [Nontrivial R], (((c : ℕ) : R[X]) * Polynomial.X ^ 4 +
        ((d : ℕ) : R[X]) * Polynomial.X ^ e).natDegree < 2 * 3) := by
  have ha_d : (((a : ℕ) : R[X]) * Polynomial.X ^ 2).degree ≤ 2 := by
    rw [← Polynomial.C_eq_natCast]; exact Polynomial.degree_C_mul_X_pow_le 2 (a : R)
  have hb_d : (((b : ℕ) : R[X]) * Polynomial.X).degree ≤ 1 := by
    rw [← Polynomial.C_eq_natCast]; exact Polynomial.degree_C_mul_X_le (b : R)
  have hlt_deg : (((a : ℕ) : R[X]) * Polynomial.X ^ 2 +
      ((b : ℕ) : R[X]) * Polynomial.X).degree < 3 :=
    (Polynomial.degree_add_le _ _).trans_lt (max_lt
      (lt_of_le_of_lt ha_d (WithBot.coe_lt_coe.mpr (by decide)))
      (lt_of_le_of_lt hb_d (WithBot.coe_lt_coe.mpr (by decide))))
  have ha_n : (((a : ℕ) : R[X]) * Polynomial.X ^ 2).natDegree ≤ 2 := by
    rw [← Polynomial.C_eq_natCast]; exact Polynomial.natDegree_C_mul_X_pow_le (a : R) 2
  have hb_n : (((b : ℕ) : R[X]) * Polynomial.X).natDegree ≤ 1 := by
    rw [← Polynomial.C_eq_natCast]; simpa using Polynomial.natDegree_C_mul_X_pow_le (b : R) 1
  have hlt_nat : (((a : ℕ) : R[X]) * Polynomial.X ^ 2 +
      ((b : ℕ) : R[X]) * Polynomial.X).natDegree < 3 :=
    (Polynomial.natDegree_add_le _ _).trans_lt (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [add_assoc]
    exact Polynomial.monic_X_pow_add (by simpa [Polynomial.natDegree_X_pow] using hlt_deg)
  · intro _; rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (by simpa [Polynomial.natDegree_X_pow] using hlt_nat), Polynomial.natDegree_X_pow]
  · intro _
    have hc_n : (((c : ℕ) : R[X]) * Polynomial.X ^ 4).natDegree ≤ 4 := by
      rw [← Polynomial.C_eq_natCast]; exact Polynomial.natDegree_C_mul_X_pow_le (c : R) 4
    have hd_n : (((d : ℕ) : R[X]) * Polynomial.X ^ e).natDegree ≤ e := by
      rw [← Polynomial.C_eq_natCast]; exact Polynomial.natDegree_C_mul_X_pow_le (d : R) e
    exact (Polynomial.natDegree_add_le _ _).trans_lt (by omega)

private lemma chebyshev_root_real_of_base3Q {w x y z s : ℂ} (m : ℕ)
    (hs0 : s ≠ 0) (hs2 : s ^ 2 = base3W2 w x y z) (hQ : base3Q w x y z (m + 1) = 0) :
    ∃ r : ℝ, (r : ℂ) = base3W1 w x y z / (2 * s) ∧ -1 < r ∧ r < 1 := by
  rw [base3Q_succ_eq_mul_chebyshevU w x y z hs0 hs2 m] at hQ
  have hv_root : (Polynomial.Chebyshev.U ℂ m).IsRoot (base3W1 w x y z / (2 * s)) :=
    (mul_eq_zero.mp hQ).resolve_left (pow_ne_zero m hs0)
  have hcard :
      (Polynomial.Chebyshev.U ℝ m).roots.card = (Polynomial.Chebyshev.U ℝ m).natDegree := by
    rw [Polynomial.Chebyshev.roots_U_real, Polynomial.Chebyshev.natDegree_U_natCast]
    change ((Finset.range m).image (fun k : ℕ ↦ Real.cos ((k + 1) * Real.pi / (m + 1)))).card = m
    rw [Finset.card_image_of_injOn ((Finset.range m).nodup_map_iff_injOn.mp
      (Polynomial.Chebyshev.roots_U_real_nodup m)), Finset.card_range]
  have hroots : (Polynomial.Chebyshev.U ℂ m).roots =
      (Polynomial.Chebyshev.U ℝ m).roots.map Complex.ofRealHom := by
    rw [← Polynomial.Chebyshev.map_U Complex.ofRealHom m]
    exact (Polynomial.splits_iff_card_roots.mpr hcard).roots_map_of_injective
      Complex.ofReal_injective
  have hv_mem : base3W1 w x y z / (2 * s) ∈ (Polynomial.Chebyshev.U ℂ m).roots :=
    (Polynomial.mem_roots (Polynomial.Chebyshev.U_ne_zero ℂ m (by omega))).mpr hv_root
  rw [hroots, Multiset.mem_map] at hv_mem
  obtain ⟨r, hr_mem, hrv⟩ := hv_mem
  rw [Polynomial.Chebyshev.roots_U_real, Finset.mem_val, Finset.mem_image] at hr_mem
  obtain ⟨k, hk, rfl⟩ := hr_mem
  rw [Finset.mem_range] at hk
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hθ_pos : 0 < ((k : ℝ) + 1) * Real.pi / ((m : ℝ) + 1) := by positivity
  have hθ_lt : ((k : ℝ) + 1) * Real.pi / ((m : ℝ) + 1) < Real.pi := by
    rw [div_lt_iff₀ hm_pos]
    have hk_le : (k : ℝ) + 1 < (m : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hk
    nlinarith [Real.pi_pos]
  refine ⟨Real.cos (((k : ℝ) + 1) * Real.pi / ((m : ℝ) + 1)), hrv, ?_, ?_⟩
  · rw [← Real.cos_pi]; exact Real.cos_lt_cos_of_nonneg_of_le_pi hθ_pos.le le_rfl hθ_lt
  · conv_rhs => rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ_lt.le hθ_pos

private lemma quad_of_add_inv {z : ℂ} (hz : z ≠ 0) {t : ℝ} (ht : z + z⁻¹ = (t : ℂ)) :
    z ^ 2 - (t : ℂ) * z + 1 = 0 := by
  have hmul := congrArg (· * z) ht
  rw [add_mul, inv_mul_cancel₀ hz] at hmul; linear_combination hmul

private lemma norm_eq_one_of_add_inv_eq_ofReal {z : ℂ} (hz : z ≠ 0) {t : ℝ}
    (ht : z + z⁻¹ = (t : ℂ)) (hbd : t ^ 2 ≤ 4) : ‖z‖ = 1 := by
  have hquad := quad_of_add_inv hz ht
  let d : ℝ := Real.sqrt (4 - t ^ 2)
  have hd2 : d ^ 2 = 4 - t ^ 2 := Real.sq_sqrt (by linarith)
  have hid2 : ((d : ℂ) * Complex.I) ^ 2 = (t : ℂ) ^ 2 - 4 := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, hd2]; push_cast; ring
  have hfac : (2 * z - (t : ℂ) - (d : ℂ) * Complex.I) *
      (2 * z - (t : ℂ) + (d : ℂ) * Complex.I) = 0 := by
    calc (2 * z - (t : ℂ) - (d : ℂ) * Complex.I) * (2 * z - (t : ℂ) + (d : ℂ) * Complex.I)
        = (2 * z - (t : ℂ)) ^ 2 - ((d : ℂ) * Complex.I) ^ 2 := by ring
      _ = 4 * (z ^ 2 - (t : ℂ) * z + 1) := by rw [hid2]; ring
      _ = 0 := by rw [hquad, mul_zero]
  have hnormSq : Complex.normSq z = 1 := by
    rcases mul_eq_zero.mp hfac with h1 | h2
    · have hz_eq : z = ((t / 2 : ℝ) : ℂ) + ((d / 2 : ℝ) : ℂ) * Complex.I := by
        push_cast; linear_combination h1 / 2
      rw [hz_eq, Complex.normSq_add_mul_I]; nlinarith
    · have hz_eq : z = ((t / 2 : ℝ) : ℂ) - ((d / 2 : ℝ) : ℂ) * Complex.I := by
        push_cast; linear_combination h2 / 2
      rw [hz_eq, sub_eq_add_neg, ← neg_mul, ← Complex.ofReal_neg, Complex.normSq_add_mul_I]
      nlinarith
  have hns : z.re ^ 2 + z.im ^ 2 = 1 := by simpa [Complex.normSq_apply, ← sq] using hnormSq
  rw [Complex.norm_eq_sqrt_sq_add_sq, hns, Real.sqrt_one]

private lemma eq_ofReal_of_add_inv_eq_ofReal_lt {z : ℂ} (hz : z ≠ 0) {t : ℝ}
    (ht : z + z⁻¹ = (t : ℂ)) (hlt : t < -2) :
    ∃ r : ℝ, z = (r : ℂ) ∧ (t - Real.sqrt (t ^ 2 - 4)) / 2 ≤ r ∧
      r ≤ (t + Real.sqrt (t ^ 2 - 4)) / 2 := by
  have hquad := quad_of_add_inv hz ht
  let d : ℝ := Real.sqrt (t ^ 2 - 4)
  have hd_nn : 0 ≤ d := Real.sqrt_nonneg _
  have hd2 : d ^ 2 = t ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  have hd_c : (d : ℂ) ^ 2 = (t : ℂ) ^ 2 - 4 := by rw [← Complex.ofReal_pow, hd2]; push_cast; ring
  have hfac : (2 * z - (t : ℂ) - (d : ℂ)) * (2 * z - (t : ℂ) + (d : ℂ)) = 0 := by
    calc (2 * z - (t : ℂ) - (d : ℂ)) * (2 * z - (t : ℂ) + (d : ℂ))
        = (2 * z - (t : ℂ)) ^ 2 - (d : ℂ) ^ 2 := by ring
      _ = 4 * (z ^ 2 - (t : ℂ) * z + 1) := by rw [hd_c]; ring
      _ = 0 := by rw [hquad, mul_zero]
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact ⟨(t + d) / 2, by push_cast; linear_combination h1 / 2, by linarith, le_rfl⟩
  · exact ⟨(t - d) / 2, by push_cast; linear_combination h2 / 2, le_rfl, by linarith⟩

/-! ### Specialization `Z = (z, z, 1, 1)` -/

/-- Univariate polynomial specialization `Q_n(X, X, 1, 1) ∈ R[X]`. -/
noncomputable def polyCase1 (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  base3Q (Polynomial.X : R[X]) Polynomial.X 1 1 n
theorem polyCase1_def (R : Type*) [CommRing R] (n : ℕ) :
    polyCase1 R n = base3Q (Polynomial.X : R[X]) Polynomial.X 1 1 n := rfl
@[simp] theorem map_polyCase1 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) :
    (polyCase1 R n).map φ = polyCase1 S n := by
  rw [polyCase1_def, polyCase1_def]; simpa using map_base3Q_X_pow φ 1 1 0 0 n
@[simp] theorem polyCase1_zero (R : Type*) [CommRing R] : polyCase1 R 0 = 0 := by
  rw [polyCase1_def, base3Q_zero]
@[simp] theorem polyCase1_one (R : Type*) [CommRing R] : polyCase1 R 1 = 1 := by
  rw [polyCase1_def, base3Q_one]
/-- Recurrence parameter `W₁(X, X, 1, 1) = X² + 4X + 1`. -/
theorem base3W1_case1 (R : Type*) [CommRing R] :
    base3W1 (Polynomial.X : R[X]) Polynomial.X 1 1 =
      Polynomial.X ^ 2 + 4 * Polynomial.X + 1 := by rw [base3W1_def]; ring
/-- Recurrence parameter `W₂(X, X, 1, 1) = 2X(X + 1)²`. -/
theorem base3W2_case1 (R : Type*) [CommRing R] :
    base3W2 (Polynomial.X : R[X]) Polynomial.X 1 1 =
      2 * Polynomial.X * (Polynomial.X + 1) ^ 2 := by rw [base3W2_def]; ring
/-- Second-order linear recurrence for `polyCase1`. -/
theorem polyCase1_add_two (R : Type*) [CommRing R] (n : ℕ) :
    polyCase1 R (n + 2) =
      (Polynomial.X ^ 2 + 4 * Polynomial.X + 1) * polyCase1 R (n + 1) -
        2 * Polynomial.X * (Polynomial.X + 1) ^ 2 * polyCase1 R n := by
  rw [polyCase1_def, polyCase1_def, polyCase1_def, base3Q_add_two, base3W1_case1, base3W2_case1]
/-- Second-order linear recurrence for `polyCase1` indexed at `2 ≤ n`. -/
theorem polyCase1_recurrence (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    polyCase1 R n =
      (Polynomial.X ^ 2 + 4 * Polynomial.X + 1) * polyCase1 R (n - 1) -
        2 * Polynomial.X * (Polynomial.X + 1) ^ 2 * polyCase1 R (n - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; simpa using polyCase1_add_two R k
/-- Initial value `polyCase1 R 2 = X² + 4X + 1`. -/
theorem polyCase1_two (R : Type*) [CommRing R] :
    polyCase1 R 2 = Polynomial.X ^ 2 + 4 * Polynomial.X + 1 := by
  rw [polyCase1_add_two R 0, polyCase1_one, polyCase1_zero, mul_one, mul_zero, sub_zero]

private lemma case1_props (R : Type*) [CommRing R] :
    (∀ {n}, 1 ≤ n → (polyCase1 R n).coeff 0 = 1) ∧ (∀ {n}, 1 ≤ n → (polyCase1 R n).Monic) ∧
      (∀ [Nontrivial R] {n}, 1 ≤ n → (polyCase1 R n).natDegree = 2 * (n - 1)) ∧
      (∀ n, (polyCase1 R n).IsSelfReciprocal) := by
  have h1 := reflect_symm_quad (1 : R) 4
  have heq1 : (Polynomial.C (1 : R) * Polynomial.X ^ 2 + Polynomial.C 4 * Polynomial.X +
      Polynomial.C 1) = Polynomial.X ^ 2 + 4 * Polynomial.X + 1 := by simp [Polynomial.C_ofNat]
  rw [heq1] at h1
  have h2 := reflect_two_X_pow_add_one_sq (R := R) 1; simp only [pow_one] at h2
  exact seq_palindromic_unit_props (polyCase1_zero R) (polyCase1_one R) (polyCase1_add_two R)
    h1.1 h2.1 h1.2 h2.2 (by simp) (by simp)

/-- For `1 ≤ n`, `(polyCase1 R n).coeff 0 = 1`. -/
theorem coeff_zero_polyCase1 {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (polyCase1 R n).coeff 0 = 1 := (case1_props R).1 hn
/-- For `1 ≤ n`, `polyCase1 R n` is monic. -/
theorem monic_polyCase1 {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (polyCase1 R n).Monic := (case1_props R).2.1 hn
/-- Over any nontrivial commutative ring `R`, `polyCase1 R n` has degree `2 * (n - 1)` for
`1 ≤ n`. -/
theorem natDegree_polyCase1 {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} (hn : 1 ≤ n) :
    (polyCase1 R n).natDegree = 2 * (n - 1) := (case1_props R).2.2.1 hn
/-- For `1 ≤ n`, the coefficient of `X^k` in `polyCase1 R n` counts restricted base-3 partitions
of `(3^n - 3)/2` with `k` marked parts (`overlineCount Λ + tildeCount Λ = k`). -/
theorem coeff_polyCase1_eq_card {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (polyCase1 R n).coeff k =
      ((#{Λ ∈ restrictedBase3Partitions ((3 ^ n - 3) / 2) |
        overlineCount Λ + tildeCount Λ = k} : ℕ) : R) := by
  rw [polyCase1_def]
  simpa [pow_one, pow_zero, one_mul, zero_mul, add_zero] using
    coeff_base3Q_X_pow (R := R) 1 1 0 0 hn k
/-- `polyCase1 R n` is self-reciprocal over any commutative ring `R`. -/
theorem isSelfReciprocal_polyCase1 {R : Type*} [CommRing R] (n : ℕ) :
    (polyCase1 R n).IsSelfReciprocal := (case1_props R).2.2.2 n
/-- Divisibility sequence property for `polyCase1`: if `m ∣ n`, then
`polyCase1 R m ∣ polyCase1 R n`. -/
theorem polyCase1_dvd_of_dvd {R : Type*} [CommRing R] {m n : ℕ} (h : m ∣ n) :
    polyCase1 R m ∣ polyCase1 R n := by
  rw [polyCase1_def, polyCase1_def]; exact base3Q_dvd_of_dvd _ _ _ _ h

/-! ### Specialization `Z = (z, z, z, z)` -/

/-- Univariate polynomial specialization `Q_n(X, X, X, X) ∈ R[X]`. -/
noncomputable def polyCase2 (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  base3Q (Polynomial.X : R[X]) Polynomial.X Polynomial.X Polynomial.X n
theorem polyCase2_def (R : Type*) [CommRing R] (n : ℕ) :
    polyCase2 R n = base3Q (Polynomial.X : R[X]) Polynomial.X Polynomial.X Polynomial.X n := rfl
@[simp] theorem map_polyCase2 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) :
    (polyCase2 R n).map φ = polyCase2 S n := by
  rw [polyCase2_def, polyCase2_def]; simpa using map_base3Q_X_pow φ 1 1 1 1 n
@[simp] theorem polyCase2_zero (R : Type*) [CommRing R] : polyCase2 R 0 = 0 := by
  rw [polyCase2_def, base3Q_zero]
@[simp] theorem polyCase2_one (R : Type*) [CommRing R] : polyCase2 R 1 = 1 := by
  rw [polyCase2_def, base3Q_one]
/-- Recurrence parameter `W₁(X, X, X, X) = X³ + 2X² + 3X`. -/
theorem base3W1_case2 (R : Type*) [CommRing R] :
    base3W1 (Polynomial.X : R[X]) Polynomial.X Polynomial.X Polynomial.X =
      Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 + 3 * Polynomial.X := by rw [base3W1_def]; ring
/-- Recurrence parameter `W₂(X, X, X, X) = 3X⁴ + 5X³`. -/
theorem base3W2_case2 (R : Type*) [CommRing R] :
    base3W2 (Polynomial.X : R[X]) Polynomial.X Polynomial.X Polynomial.X =
      3 * Polynomial.X ^ 4 + 5 * Polynomial.X ^ 3 := by rw [base3W2_def]; ring
/-- Second-order linear recurrence for `polyCase2`. -/
theorem polyCase2_add_two (R : Type*) [CommRing R] (n : ℕ) :
    polyCase2 R (n + 2) =
      (Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 + 3 * Polynomial.X) * polyCase2 R (n + 1) -
        (3 * Polynomial.X ^ 4 + 5 * Polynomial.X ^ 3) * polyCase2 R n := by
  rw [polyCase2_def, polyCase2_def, polyCase2_def, base3Q_add_two, base3W1_case2, base3W2_case2]
/-- Second-order linear recurrence for `polyCase2` indexed at `2 ≤ n`. -/
theorem polyCase2_recurrence (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    polyCase2 R n =
      (Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 + 3 * Polynomial.X) * polyCase2 R (n - 1) -
        (3 * Polynomial.X ^ 4 + 5 * Polynomial.X ^ 3) * polyCase2 R (n - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; simpa using polyCase2_add_two R k
/-- Initial value `polyCase2 R 2 = X³ + 2X² + 3X`. -/
theorem polyCase2_two (R : Type*) [CommRing R] :
    polyCase2 R 2 = Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 + 3 * Polynomial.X := by
  rw [polyCase2_add_two R 0, polyCase2_one, polyCase2_zero, mul_one, mul_zero, sub_zero]

private lemma case2_props (R : Type*) [CommRing R] :
    (∀ {n}, 1 ≤ n → (polyCase2 R n).Monic) ∧
      (∀ [Nontrivial R] {n}, 1 ≤ n → (polyCase2 R n).natDegree = 3 * (n - 1)) := by
  have hp := cubic_tail_monic_deg (R := R) 2 3 3 5 3 (by decide)
  have hw1 : Polynomial.X ^ 3 + ((2 : ℕ) : R[X]) * Polynomial.X ^ 2 +
      ((3 : ℕ) : R[X]) * Polynomial.X =
      Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 + 3 * Polynomial.X := by norm_num
  have hw2 : ((3 : ℕ) : R[X]) * Polynomial.X ^ 4 + ((5 : ℕ) : R[X]) * Polynomial.X ^ 3 =
      3 * Polynomial.X ^ 4 + 5 * Polynomial.X ^ 3 := by norm_num
  rw [hw1] at hp; rw [hw2] at hp
  exact seq_monic_and_natDegree (polyCase2_zero R) (polyCase2_one R) (polyCase2_add_two R)
    hp.1 hp.2.1 hp.2.2

/-- For `1 ≤ n`, `polyCase2 R n` is monic. -/
theorem monic_polyCase2 {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (polyCase2 R n).Monic := (case2_props R).1 hn
/-- Over any nontrivial commutative ring `R`, `polyCase2 R n` has degree `3 * (n - 1)` for
`1 ≤ n`. -/
theorem natDegree_polyCase2 {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} (hn : 1 ≤ n) :
    (polyCase2 R n).natDegree = 3 * (n - 1) := (case2_props R).2 hn
/-- For `2 ≤ n`, `(polyCase2 R n).coeff 0 = 0`. -/
theorem coeff_zero_polyCase2 {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    (polyCase2 R n).coeff 0 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hW1 : (Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 + 3 * Polynomial.X : R[X]).coeff 0 = 0 := by
    simp
  rw [show m + 2 = (m + 1) + 1 by omega, seq_coeff_zero (polyCase2_zero R) (polyCase2_one R)
    (polyCase2_add_two R) (by simp) (m + 1), hW1, zero_pow (Nat.succ_ne_zero m)]
/-- Non-palindromic witness: `polyCase2 ℤ 2` is not self-reciprocal. -/
theorem not_isSelfReciprocal_polyCase2_two : ¬ (polyCase2 ℤ 2).IsSelfReciprocal := fun h ↦
  h.coeff_zero_ne_zero (monic_polyCase2 (R := ℤ) (by decide)).ne_zero
    (coeff_zero_polyCase2 (R := ℤ) le_rfl)
/-- For `1 ≤ n`, the coefficient of `X^k` in `polyCase2 R n` counts restricted base-3 partitions
of `(3^n - 3)/2` with `k` parts when pairs of unmarked parts are counted once
(`overlineCount Λ + tildeCount Λ + singleUnmarkedCount Λ + pairUnmarkedCount Λ = k`). -/
theorem coeff_polyCase2_eq_card {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (polyCase2 R n).coeff k =
      ((#{Λ ∈ restrictedBase3Partitions ((3 ^ n - 3) / 2) |
        overlineCount Λ + tildeCount Λ + singleUnmarkedCount Λ +
          pairUnmarkedCount Λ = k} : ℕ) : R) := by
  rw [polyCase2_def]; simpa [pow_one, one_mul] using coeff_base3Q_X_pow (R := R) 1 1 1 1 hn k
/-- Divisibility sequence property for `polyCase2`: if `m ∣ n`, then
`polyCase2 R m ∣ polyCase2 R n`. -/
theorem polyCase2_dvd_of_dvd {R : Type*} [CommRing R] {m n : ℕ} (h : m ∣ n) :
    polyCase2 R m ∣ polyCase2 R n := by
  rw [polyCase2_def, polyCase2_def]; exact base3Q_dvd_of_dvd _ _ _ _ h

/-! ### Specialization `Z = (1, 1, z, z^2)` -/

/-- Univariate polynomial specialization `Q_n(1, 1, X, X²) ∈ R[X]`. -/
noncomputable def polyCase3 (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  base3Q (1 : R[X]) 1 Polynomial.X (Polynomial.X ^ 2) n
theorem polyCase3_def (R : Type*) [CommRing R] (n : ℕ) :
    polyCase3 R n = base3Q (1 : R[X]) 1 Polynomial.X (Polynomial.X ^ 2) n := rfl
@[simp] theorem map_polyCase3 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) :
    (polyCase3 R n).map φ = polyCase3 S n := by
  rw [polyCase3_def, polyCase3_def]; simpa using map_base3Q_X_pow φ 0 0 1 2 n
@[simp] theorem polyCase3_zero (R : Type*) [CommRing R] : polyCase3 R 0 = 0 := by
  rw [polyCase3_def, base3Q_zero]
@[simp] theorem polyCase3_one (R : Type*) [CommRing R] : polyCase3 R 1 = 1 := by
  rw [polyCase3_def, base3Q_one]
/-- Recurrence parameter `W₁(1, 1, X, X²) = 2(X² + X + 1)`. -/
theorem base3W1_case3 (R : Type*) [CommRing R] :
    base3W1 (1 : R[X]) 1 Polynomial.X (Polynomial.X ^ 2) =
      2 * (Polynomial.X ^ 2 + Polynomial.X + 1) := by rw [base3W1_def]; ring
/-- Recurrence parameter `W₂(1, 1, X, X²) = 2X(X + 1)²`. -/
theorem base3W2_case3 (R : Type*) [CommRing R] :
    base3W2 (1 : R[X]) 1 Polynomial.X (Polynomial.X ^ 2) =
      2 * Polynomial.X * (Polynomial.X + 1) ^ 2 := by rw [base3W2_def]; ring
/-- Second-order linear recurrence for `polyCase3`. -/
theorem polyCase3_add_two (R : Type*) [CommRing R] (n : ℕ) :
    polyCase3 R (n + 2) =
      2 * (Polynomial.X ^ 2 + Polynomial.X + 1) * polyCase3 R (n + 1) -
        2 * Polynomial.X * (Polynomial.X + 1) ^ 2 * polyCase3 R n := by
  rw [polyCase3_def, polyCase3_def, polyCase3_def, base3Q_add_two, base3W1_case3, base3W2_case3]
/-- Second-order linear recurrence for `polyCase3` indexed at `2 ≤ n`. -/
theorem polyCase3_recurrence (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    polyCase3 R n =
      2 * (Polynomial.X ^ 2 + Polynomial.X + 1) * polyCase3 R (n - 1) -
        2 * Polynomial.X * (Polynomial.X + 1) ^ 2 * polyCase3 R (n - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; simpa using polyCase3_add_two R k
/-- Initial value `polyCase3 R 2 = 2(X² + X + 1)`. -/
theorem polyCase3_two (R : Type*) [CommRing R] :
    polyCase3 R 2 = 2 * (Polynomial.X ^ 2 + Polynomial.X + 1) := by
  rw [polyCase3_add_two R 0, polyCase3_one, polyCase3_zero, mul_one, mul_zero, sub_zero]

/-- For `1 ≤ n`, `(polyCase3 R n).coeff 0 = 2 ^ (n - 1)`. -/
theorem coeff_zero_polyCase3 {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (polyCase3 R n).coeff 0 = 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hW1 : (2 * (Polynomial.X ^ 2 + Polynomial.X + 1) : R[X]).coeff 0 = 2 := by
    simp
  rw [seq_coeff_zero (polyCase3_zero R) (polyCase3_one R) (polyCase3_add_two R) (by simp) m, hW1]
  simp

/-- For `1 ≤ n`, `(polyCase3 R n).eval (-1) = 2 ^ (n - 1)`. -/
theorem eval_neg_one_polyCase3 {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (polyCase3 R n).eval (-1) = 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; clear hn
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => rw [polyCase3_two]; norm_num
  | more k _ ih1 =>
    rw [polyCase3_add_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    have hev : ((-1 : R) ^ 2 + (-1) + 1) = 1 := by ring
    have hev0 : (-1 + 1 : R) = 0 := by ring
    rw [hev, hev0, zero_pow two_ne_zero, mul_zero, zero_mul, sub_zero, ih1]; simp [pow_succ']

private lemma polyCase3_props_of_pow_ne_zero {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (h2 : (2 : R) ^ (n - 1) ≠ 0) : (polyCase3 R n).natDegree = 2 * (n - 1) ∧
      (polyCase3 R n).leadingCoeff = 2 ^ (n - 1) ∧ (polyCase3 R n).IsSelfReciprocal := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 := reflect_symm_quad (2 : R) 2
  have heq1 : (Polynomial.C (2 : R) * Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X +
      Polynomial.C 2) = 2 * (Polynomial.X ^ 2 + Polynomial.X + 1) := by simp only [map_ofNat]; ring
  rw [heq1] at h1
  have h2r := reflect_two_X_pow_add_one_sq (R := R) 1; simp only [pow_one] at h2r
  have hdeg := seq_natDegree_le_and_reflect (polyCase3_zero R) (polyCase3_one R)
    (polyCase3_add_two R) h1.1 h2r.1 h1.2 h2r.2 m
  have hc0_eq : (polyCase3 R (m + 1)).coeff 0 = 2 ^ m := by
    simpa using coeff_zero_polyCase3 (R := R) (n := m + 1) (by omega)
  have hsr := isSelfReciprocal_of_natDegree_le_of_reflect hdeg.1 hdeg.2
    (by rw [hc0_eq]; simpa using h2)
  exact ⟨by simpa using hsr.1, by rw [hsr.2.1, hc0_eq]; simp, hsr.2.2⟩

/-- Over any commutative ring `R` with `(2 : R) ^ (n - 1) ≠ 0`, `polyCase3 R n` has degree
`2 * (n - 1)` for `1 ≤ n`. -/
theorem natDegree_polyCase3 {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (h2 : (2 : R) ^ (n - 1) ≠ 0) : (polyCase3 R n).natDegree = 2 * (n - 1) :=
  (polyCase3_props_of_pow_ne_zero hn h2).1

/-- Over any commutative ring `R` with `(2 : R) ^ (n - 1) ≠ 0`, `polyCase3 R n` has leading
coefficient `2 ^ (n - 1)` for `1 ≤ n`. -/
theorem leadingCoeff_polyCase3 {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (h2 : (2 : R) ^ (n - 1) ≠ 0) : (polyCase3 R n).leadingCoeff = 2 ^ (n - 1) :=
  (polyCase3_props_of_pow_ne_zero hn h2).2.1

/-- `polyCase3 R n` is self-reciprocal over any commutative ring `R` without zero divisors. -/
theorem isSelfReciprocal_polyCase3 {R : Type*} [CommRing R] [NoZeroDivisors R] (n : ℕ) :
    (polyCase3 R n).IsSelfReciprocal := by
  cases n with
  | zero => rw [polyCase3_zero]; exact Polynomial.isSelfReciprocal_zero
  | succ m =>
    by_cases h2 : (2 : R) = 0
    · cases m with
      | zero => rw [polyCase3_one]; exact Polynomial.isSelfReciprocal_one
      | succ k =>
        have h2p : (2 : R[X]) = 0 := by rw [← Polynomial.C_ofNat, h2, Polynomial.C_0]
        have hzero : ∀ j, polyCase3 R (j + 2) = 0 := fun j ↦ by
          induction j using Nat.twoStepInduction with
          | zero => rw [polyCase3_two, h2p, zero_mul]
          | one => rw [polyCase3_add_two, h2p]; simp
          | more r _ _ => rw [polyCase3_add_two, h2p]; simp
        rw [hzero k]; exact Polynomial.isSelfReciprocal_zero
    · exact (polyCase3_props_of_pow_ne_zero (Nat.succ_pos m) (pow_ne_zero _ h2)).2.2

/-- `polyCase3 R n` is self-reciprocal over any characteristic-zero commutative ring `R`. -/
theorem isSelfReciprocal_polyCase3_of_charZero {R : Type*} [CommRing R] [CharZero R] (n : ℕ) :
    (polyCase3 R n).IsSelfReciprocal := by
  cases n with
  | zero => rw [polyCase3_zero]; exact Polynomial.isSelfReciprocal_zero
  | succ m =>
    exact (polyCase3_props_of_pow_ne_zero (Nat.succ_pos m)
      (by exact_mod_cast (pow_ne_zero m (by decide : (2 : ℕ) ≠ 0)))).2.2

/-- For `1 ≤ n`, the coefficient of `X^k` in `polyCase3 R n` counts restricted base-3 partitions
of `(3^n - 3)/2` with `k` unmarked parts (`unmarkedParts Λ = k`). -/
theorem coeff_polyCase3_eq_card {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (polyCase3 R n).coeff k =
      ((#{Λ ∈ restrictedBase3Partitions ((3 ^ n - 3) / 2) | unmarkedParts Λ = k} : ℕ) : R) := by
  have hc := coeff_base3Q_X_pow (R := R) 0 0 1 2 hn k
  simp only [pow_zero, pow_one, zero_mul, zero_add, one_mul] at hc
  rw [polyCase3_def, hc]
  exact congrArg (Nat.cast (R := R)) (congrArg Finset.card
    (Finset.filter_congr fun Λ hΛ ↦ by
      rw [unmarkedParts_eq_of_isRestrictedBase3 (mem_restrictedBase3Partitions.mp hΛ)]))

/-- For `1 ≤ n`, every complex root of `polyCase3 ℂ n` lies on the unit circle (`‖z‖ = 1`). -/
theorem norm_eq_one_of_isRoot_polyCase3 {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : (polyCase3 ℂ n).IsRoot z) : ‖z‖ = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hz0 : z ≠ 0 := by
    rintro rfl
    have hev : (polyCase3 ℂ (m + 1)).eval 0 = (2 : ℂ) ^ m := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_zero_polyCase3 (by omega)]; simp
    rw [Polynomial.IsRoot.def, hev] at hz; exact pow_ne_zero m (by norm_num) hz
  have hz1 : z + 1 ≠ 0 := fun h ↦ by
    have hzeq : z = -1 := eq_neg_of_add_eq_zero_left h
    rw [Polynomial.IsRoot.def, hzeq, eval_neg_one_polyCase3 (by omega)] at hz; simp at hz
  have hQ : base3Q (1 : ℂ) 1 z (z ^ 2) (m + 1) = 0 := by
    have hev := eval_base3Q_X_pow 0 0 1 2 (m + 1) z
    simp only [pow_zero, pow_one, ← polyCase3_def] at hev; rw [← hev]; exact hz
  let ζ : ℂ := z ^ (1 / 2 : ℂ)
  have hζ2 : ζ ^ 2 = z := by simp [ζ]
  have hζ0 : ζ ≠ 0 := fun h ↦ hz0 (by rw [← hζ2, h, zero_pow two_ne_zero])
  let s : ℂ := (Real.sqrt 2 : ℂ) * (z + 1) * ζ
  have hs0 : s ≠ 0 := mul_ne_zero (mul_ne_zero
    (by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne') hz1) hζ0
  have hs2 : s ^ 2 = base3W2 (1 : ℂ) 1 z (z ^ 2) := by
    rw [base3W2_def]
    have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    calc s ^ 2 = ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 * (z + 1) ^ 2 * ζ ^ 2 := by dsimp [s]; ring
      _ = 2 * (z + 1) ^ 2 * z := by rw [hsq2, hζ2]
      _ = _ := by ring
  obtain ⟨x, hx_eq, hx_gt, hx_lt⟩ := chebyshev_root_real_of_base3Q m hs0 hs2 hQ
  let u : ℝ := x ^ 2
  have hu_nn : 0 ≤ u := sq_nonneg x
  have hu_lt : u < 1 := by dsimp [u]; nlinarith
  have hv_sq : (z ^ 2 + z + 1) ^ 2 = 2 * (u : ℂ) * z * (z + 1) ^ 2 := by
    have hW1 : base3W1 (1 : ℂ) 1 z (z ^ 2) = 2 * (z ^ 2 + z + 1) := by rw [base3W1_def]; ring
    have hv_mul : base3W1 (1 : ℂ) 1 z (z ^ 2) = 2 * s * (x : ℂ) := by
      rw [hx_eq, mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hs0)]
    have hsq := congrArg (· ^ 2) hv_mul
    simp only [hW1, mul_pow, hs2, base3W2_def] at hsq
    have hW2' : (1 ^ 2 * 1 * z + 1 ^ 2 * z ^ 2 + 1 * 1 ^ 2 * z + 1 * 1 * z ^ 2 +
        1 * 1 * z ^ 2 + 1 * z * z ^ 2 + 1 ^ 2 * z ^ 2 + 1 * z * z ^ 2 : ℂ) =
        2 * z * (z + 1) ^ 2 := by ring
    rw [hW2', ← Complex.ofReal_pow] at hsq; linear_combination hsq / 4
  let t : ℂ := z + z⁻¹
  have ht_eq : (t + 1) ^ 2 = 2 * (u : ℂ) * (t + 2) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hz0)
    have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
    have hzm1 : z * (t + 1) = z ^ 2 + z + 1 := by dsimp [t]; linear_combination hzz
    have hzm2 : z * (t + 2) = (z + 1) ^ 2 := by dsimp [t]; linear_combination hzz
    calc z ^ 2 * (t + 1) ^ 2 = (z * (t + 1)) ^ 2 := by ring
      _ = (z ^ 2 + z + 1) ^ 2 := by rw [hzm1]
      _ = 2 * (u : ℂ) * z * (z + 1) ^ 2 := hv_sq
      _ = z ^ 2 * (2 * (u : ℂ) * (t + 2)) := by rw [← hzm2]; ring
  let d : ℝ := Real.sqrt (u ^ 2 + 2 * u)
  have hd2 : d ^ 2 = u ^ 2 + 2 * u := Real.sq_sqrt (by positivity)
  have hfac_t : (t + (1 - (u : ℂ)) - (d : ℂ)) * (t + (1 - (u : ℂ)) + (d : ℂ)) = 0 := by
    have hd_c : (d : ℂ) ^ 2 = (u : ℂ) ^ 2 + 2 * (u : ℂ) := by
      rw [← Complex.ofReal_pow, hd2]; push_cast; ring
    calc (t + (1 - (u : ℂ)) - (d : ℂ)) * (t + (1 - (u : ℂ)) + (d : ℂ))
        = (t + (1 - (u : ℂ))) ^ 2 - (d : ℂ) ^ 2 := by ring
      _ = (t + 1) ^ 2 - 2 * (u : ℂ) * (t + 2) := by rw [hd_c]; ring
      _ = 0 := by rw [ht_eq, sub_self]
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, t = (t₀ : ℂ) := by
    rcases mul_eq_zero.mp hfac_t with h1 | h2
    · exact ⟨u - 1 + d, by push_cast; linear_combination h1⟩
    · exact ⟨u - 1 - d, by push_cast; linear_combination h2⟩
  have ht₀_eq : (t₀ + 1) ^ 2 = 2 * u * (t₀ + 2) := by
    apply Complex.ofReal_injective; push_cast; rw [← ht₀]; exact ht_eq
  have ht₀_bd : t₀ ^ 2 ≤ 4 := by
    rcases eq_or_lt_of_le hu_nn with hu0 | hu_pos
    · rw [← hu0] at ht₀_eq; nlinarith
    · have ht2 : 0 ≤ t₀ + 2 := by nlinarith [sq_nonneg (t₀ + 1)]
      have hsub : t₀ ^ 2 - 3 = 2 * (u - 1) * (t₀ + 2) := by linear_combination ht₀_eq
      nlinarith
  exact norm_eq_one_of_add_inv_eq_ofReal hz0 (ht₀ ▸ rfl) ht₀_bd

/-- Non-vacuity witness: `(-1 + √3 i)/2` is a root of `polyCase3 ℂ 2`. -/
theorem isRoot_polyCase3_two :
    (polyCase3 ℂ 2).IsRoot ((-1 / 2 : ℝ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) := by
  rw [Polynomial.IsRoot.def, polyCase3_two]
  simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one]
  have hsq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  push_cast; ring_nf; rw [hsq, hI]; norm_num
/-- Sharpness witness for `1 ≤ n`: at `n = 0`, `0` is a root of `polyCase3 ℂ 0 = 0` with
`‖(0 : ℂ)‖ ≠ 1`. -/
theorem isRoot_polyCase3_zero_zero : (polyCase3 ℂ 0).IsRoot 0 ∧ ‖(0 : ℂ)‖ ≠ 1 := by
  simp [polyCase3_zero]
/-- Divisibility sequence property for `polyCase3`: if `m ∣ n`, then
`polyCase3 R m ∣ polyCase3 R n`. -/
theorem polyCase3_dvd_of_dvd {R : Type*} [CommRing R] {m n : ℕ} (h : m ∣ n) :
    polyCase3 R m ∣ polyCase3 R n := by
  rw [polyCase3_def, polyCase3_def]; exact base3Q_dvd_of_dvd _ _ _ _ h

/-! ### Specialization `Z = (z, z, z, 1)` -/

/-- Univariate polynomial specialization `Q_n(X, X, X, 1) ∈ R[X]`. -/
noncomputable def polyCase4 (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  base3Q (Polynomial.X : R[X]) Polynomial.X Polynomial.X 1 n
theorem polyCase4_def (R : Type*) [CommRing R] (n : ℕ) :
    polyCase4 R n = base3Q (Polynomial.X : R[X]) Polynomial.X Polynomial.X 1 n := rfl
@[simp] theorem map_polyCase4 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) :
    (polyCase4 R n).map φ = polyCase4 S n := by
  rw [polyCase4_def, polyCase4_def]; simpa using map_base3Q_X_pow φ 1 1 1 0 n
@[simp] theorem polyCase4_zero (R : Type*) [CommRing R] : polyCase4 R 0 = 0 := by
  rw [polyCase4_def, base3Q_zero]
@[simp] theorem polyCase4_one (R : Type*) [CommRing R] : polyCase4 R 1 = 1 := by
  rw [polyCase4_def, base3Q_one]
/-- Recurrence parameter `W₁(X, X, X, 1) = X³ + 5X`. -/
theorem base3W1_case4 (R : Type*) [CommRing R] :
    base3W1 (Polynomial.X : R[X]) Polynomial.X Polynomial.X 1 =
      Polynomial.X ^ 3 + 5 * Polynomial.X := by rw [base3W1_def]; ring
/-- Recurrence parameter `W₂(X, X, X, 1) = 3X⁴ + 5X²`. -/
theorem base3W2_case4 (R : Type*) [CommRing R] :
    base3W2 (Polynomial.X : R[X]) Polynomial.X Polynomial.X 1 =
      3 * Polynomial.X ^ 4 + 5 * Polynomial.X ^ 2 := by rw [base3W2_def]; ring
/-- Second-order linear recurrence for `polyCase4`. -/
theorem polyCase4_add_two (R : Type*) [CommRing R] (n : ℕ) :
    polyCase4 R (n + 2) =
      (Polynomial.X ^ 3 + 5 * Polynomial.X) * polyCase4 R (n + 1) -
        (3 * Polynomial.X ^ 4 + 5 * Polynomial.X ^ 2) * polyCase4 R n := by
  rw [polyCase4_def, polyCase4_def, polyCase4_def, base3Q_add_two, base3W1_case4, base3W2_case4]
/-- Second-order linear recurrence for `polyCase4` indexed at `2 ≤ n`. -/
theorem polyCase4_recurrence (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    polyCase4 R n =
      (Polynomial.X ^ 3 + 5 * Polynomial.X) * polyCase4 R (n - 1) -
        (3 * Polynomial.X ^ 4 + 5 * Polynomial.X ^ 2) * polyCase4 R (n - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; simpa using polyCase4_add_two R k
/-- Initial value `polyCase4 R 2 = X³ + 5X`. -/
theorem polyCase4_two (R : Type*) [CommRing R] :
    polyCase4 R 2 = Polynomial.X ^ 3 + 5 * Polynomial.X := by
  rw [polyCase4_add_two R 0, polyCase4_one, polyCase4_zero, mul_one, mul_zero, sub_zero]

private lemma case4_props (R : Type*) [CommRing R] :
    (∀ {n}, 1 ≤ n → (polyCase4 R n).Monic) ∧
      (∀ [Nontrivial R] {n}, 1 ≤ n → (polyCase4 R n).natDegree = 3 * (n - 1)) := by
  have hp := cubic_tail_monic_deg (R := R) 0 5 3 5 2 (by decide)
  have hw1 : Polynomial.X ^ 3 + ((0 : ℕ) : R[X]) * Polynomial.X ^ 2 +
      ((5 : ℕ) : R[X]) * Polynomial.X = Polynomial.X ^ 3 + 5 * Polynomial.X := by norm_num
  have hw2 : ((3 : ℕ) : R[X]) * Polynomial.X ^ 4 + ((5 : ℕ) : R[X]) * Polynomial.X ^ 2 =
      3 * Polynomial.X ^ 4 + 5 * Polynomial.X ^ 2 := by norm_num
  rw [hw1] at hp; rw [hw2] at hp
  exact seq_monic_and_natDegree (polyCase4_zero R) (polyCase4_one R) (polyCase4_add_two R)
    hp.1 hp.2.1 hp.2.2

/-- For `1 ≤ n`, `polyCase4 R n` is monic. -/
theorem monic_polyCase4 {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (polyCase4 R n).Monic := (case4_props R).1 hn
/-- Over any nontrivial commutative ring `R`, `polyCase4 R n` has degree `3 * (n - 1)` for
`1 ≤ n`. -/
theorem natDegree_polyCase4 {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} (hn : 1 ≤ n) :
    (polyCase4 R n).natDegree = 3 * (n - 1) := (case4_props R).2 hn
/-- For `2 ≤ n`, `(polyCase4 R n).coeff 0 = 0`. -/
theorem coeff_zero_polyCase4 {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    (polyCase4 R n).coeff 0 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hW1 : (Polynomial.X ^ 3 + 5 * Polynomial.X : R[X]).coeff 0 = 0 := by simp
  rw [show m + 2 = (m + 1) + 1 by omega, seq_coeff_zero (polyCase4_zero R) (polyCase4_one R)
    (polyCase4_add_two R) (by simp) (m + 1), hW1, zero_pow (Nat.succ_ne_zero m)]
/-- Non-palindromic witness: `polyCase4 ℤ 2` is not self-reciprocal. -/
theorem not_isSelfReciprocal_polyCase4_two : ¬ (polyCase4 ℤ 2).IsSelfReciprocal := fun h ↦
  h.coeff_zero_ne_zero (monic_polyCase4 (R := ℤ) (by decide)).ne_zero
    (coeff_zero_polyCase4 (R := ℤ) le_rfl)
/-- For `1 ≤ n`, the coefficient of `X^k` in `polyCase4 R n` counts restricted base-3 partitions
of `(3^n - 3)/2` with `k` parts excluding pairs of unmarked parts
(`overlineCount Λ + tildeCount Λ + singleUnmarkedCount Λ = k`). -/
theorem coeff_polyCase4_eq_card {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (polyCase4 R n).coeff k =
      ((#{Λ ∈ restrictedBase3Partitions ((3 ^ n - 3) / 2) |
        overlineCount Λ + tildeCount Λ + singleUnmarkedCount Λ = k} : ℕ) : R) := by
  rw [polyCase4_def]
  simpa [pow_one, pow_zero, one_mul, zero_mul, add_zero] using
    coeff_base3Q_X_pow (R := R) 1 1 1 0 hn k
/-- Divisibility sequence property for `polyCase4`: if `m ∣ n`, then
`polyCase4 R m ∣ polyCase4 R n`. -/
theorem polyCase4_dvd_of_dvd {R : Type*} [CommRing R] {m n : ℕ} (h : m ∣ n) :
    polyCase4 R m ∣ polyCase4 R n := by
  rw [polyCase4_def, polyCase4_def]; exact base3Q_dvd_of_dvd _ _ _ _ h

/-! ### Specialization `Z = (1, z, z, z^2)` -/

/-- Univariate polynomial specialization `Q_n(1, X, X, X²) ∈ R[X]`. -/
noncomputable def polyCase5 (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  base3Q (1 : R[X]) Polynomial.X Polynomial.X (Polynomial.X ^ 2) n
theorem polyCase5_def (R : Type*) [CommRing R] (n : ℕ) :
    polyCase5 R n = base3Q (1 : R[X]) Polynomial.X Polynomial.X (Polynomial.X ^ 2) n := rfl
@[simp] theorem map_polyCase5 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) :
    (polyCase5 R n).map φ = polyCase5 S n := by
  rw [polyCase5_def, polyCase5_def]; simpa using map_base3Q_X_pow φ 0 1 1 2 n
@[simp] theorem polyCase5_zero (R : Type*) [CommRing R] : polyCase5 R 0 = 0 := by
  rw [polyCase5_def, base3Q_zero]
@[simp] theorem polyCase5_one (R : Type*) [CommRing R] : polyCase5 R 1 = 1 := by
  rw [polyCase5_def, base3Q_one]
/-- Recurrence parameter `W₁(1, X, X, X²) = (X + 1)(X² + X + 1)`. -/
theorem base3W1_case5 (R : Type*) [CommRing R] :
    base3W1 (1 : R[X]) Polynomial.X Polynomial.X (Polynomial.X ^ 2) =
      (Polynomial.X + 1) * (Polynomial.X ^ 2 + Polynomial.X + 1) := by rw [base3W1_def]; ring
/-- Recurrence parameter `W₂(1, X, X, X²) = 2X²(X + 1)²`. -/
theorem base3W2_case5 (R : Type*) [CommRing R] :
    base3W2 (1 : R[X]) Polynomial.X Polynomial.X (Polynomial.X ^ 2) =
      2 * Polynomial.X ^ 2 * (Polynomial.X + 1) ^ 2 := by rw [base3W2_def]; ring
/-- Second-order linear recurrence for `polyCase5`. -/
theorem polyCase5_add_two (R : Type*) [CommRing R] (n : ℕ) :
    polyCase5 R (n + 2) =
      (Polynomial.X + 1) * (Polynomial.X ^ 2 + Polynomial.X + 1) * polyCase5 R (n + 1) -
        2 * Polynomial.X ^ 2 * (Polynomial.X + 1) ^ 2 * polyCase5 R n := by
  rw [polyCase5_def, polyCase5_def, polyCase5_def, base3Q_add_two, base3W1_case5, base3W2_case5]
/-- Second-order linear recurrence for `polyCase5` indexed at `2 ≤ n`. -/
theorem polyCase5_recurrence (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    polyCase5 R n =
      (Polynomial.X + 1) * (Polynomial.X ^ 2 + Polynomial.X + 1) * polyCase5 R (n - 1) -
        2 * Polynomial.X ^ 2 * (Polynomial.X + 1) ^ 2 * polyCase5 R (n - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; simpa using polyCase5_add_two R k
/-- Initial value `polyCase5 R 2 = (X + 1)(X² + X + 1)`. -/
theorem polyCase5_two (R : Type*) [CommRing R] :
    polyCase5 R 2 = (Polynomial.X + 1) * (Polynomial.X ^ 2 + Polynomial.X + 1) := by
  rw [polyCase5_add_two R 0, polyCase5_one, polyCase5_zero, mul_one, mul_zero, sub_zero]

private lemma case5_props (R : Type*) [CommRing R] :
    (∀ {n}, 1 ≤ n → (polyCase5 R n).coeff 0 = 1) ∧ (∀ {n}, 1 ≤ n → (polyCase5 R n).Monic) ∧
      (∀ [Nontrivial R] {n}, 1 ≤ n → (polyCase5 R n).natDegree = 3 * (n - 1)) ∧
      (∀ n, (polyCase5 R n).IsSelfReciprocal) := by
  have h1 := reflect_symm_cubic (1 : R) 2
  have heq1 : (Polynomial.C (1 : R) * Polynomial.X ^ 3 + Polynomial.C 2 * Polynomial.X ^ 2 +
      Polynomial.C 2 * Polynomial.X + Polynomial.C 1) =
      (Polynomial.X + 1) * (Polynomial.X ^ 2 + Polynomial.X + 1) := by
    simp only [map_one, one_mul, map_ofNat]; ring
  rw [heq1] at h1
  have h2 := reflect_two_X_pow_add_one_sq (R := R) 2
  exact seq_palindromic_unit_props (polyCase5_zero R) (polyCase5_one R) (polyCase5_add_two R)
    h1.1 h2.1 h1.2 h2.2 (by simp) (by simp)

/-- For `1 ≤ n`, `(polyCase5 R n).coeff 0 = 1`. -/
theorem coeff_zero_polyCase5 {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (polyCase5 R n).coeff 0 = 1 := (case5_props R).1 hn
/-- For `1 ≤ n`, `polyCase5 R n` is monic. -/
theorem monic_polyCase5 {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (polyCase5 R n).Monic := (case5_props R).2.1 hn
/-- Over any nontrivial commutative ring `R`, `polyCase5 R n` has degree `3 * (n - 1)` for
`1 ≤ n`. -/
theorem natDegree_polyCase5 {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} (hn : 1 ≤ n) :
    (polyCase5 R n).natDegree = 3 * (n - 1) := (case5_props R).2.2.1 hn
/-- For `1 ≤ n`, the coefficient of `X^k` in `polyCase5 R n` counts restricted base-3 partitions
of `(3^n - 3)/2` with `k` parts not having an overline (`nonOverlineParts Λ = k`). -/
theorem coeff_polyCase5_eq_card {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (polyCase5 R n).coeff k =
      ((#{Λ ∈ restrictedBase3Partitions ((3 ^ n - 3) / 2) | nonOverlineParts Λ = k} : ℕ) : R) := by
  have hc := coeff_base3Q_X_pow (R := R) 0 1 1 2 hn k
  simp only [pow_zero, pow_one, zero_mul, zero_add, one_mul] at hc
  rw [polyCase5_def, hc]
  exact congrArg (Nat.cast (R := R)) (congrArg Finset.card
    (Finset.filter_congr fun Λ hΛ ↦ by
      rw [nonOverlineParts_eq_tildeCount_add_unmarkedParts,
        unmarkedParts_eq_of_isRestrictedBase3 (mem_restrictedBase3Partitions.mp hΛ), add_assoc]))
/-- `polyCase5 R n` is self-reciprocal over any commutative ring `R`. -/
theorem isSelfReciprocal_polyCase5 {R : Type*} [CommRing R] (n : ℕ) :
    (polyCase5 R n).IsSelfReciprocal := (case5_props R).2.2.2 n

/-- For `1 ≤ n`, every complex root `z` of `polyCase5 ℂ n` lies either on the unit circle or on
the negative real open segment `(-(2 * √2 + 1 + √(5 + 4 * √2)) / 2, 0)`. -/
theorem isRoot_polyCase5_locus {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : (polyCase5 ℂ n).IsRoot z) :
    ‖z‖ = 1 ∨
      (z.im = 0 ∧ -(2 * Real.sqrt 2 + 1 + Real.sqrt (5 + 4 * Real.sqrt 2)) / 2 < z.re ∧
        z.re < 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hz0 : z ≠ 0 := by
    rintro rfl
    have hev : (polyCase5 ℂ (m + 1)).eval 0 = 1 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_zero_polyCase5 (by omega)]
    rw [Polynomial.IsRoot.def, hev] at hz; exact one_ne_zero hz
  by_cases hz1 : z + 1 = 0
  · left; have hzeq : z = -1 := eq_neg_of_add_eq_zero_left hz1; simp [hzeq]
  have hQ : base3Q (1 : ℂ) z z (z ^ 2) (m + 1) = 0 := by
    have hev := eval_base3Q_X_pow 0 1 1 2 (m + 1) z
    simp only [pow_zero, pow_one, ← polyCase5_def] at hev; rw [← hev]; exact hz
  let s : ℂ := (Real.sqrt 2 : ℂ) * z * (z + 1)
  have hs0 : s ≠ 0 := mul_ne_zero (mul_ne_zero
    (by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne') hz0) hz1
  have hs2 : s ^ 2 = base3W2 (1 : ℂ) z z (z ^ 2) := by
    rw [base3W2_def]
    have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    calc s ^ 2 = ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 * z ^ 2 * (z + 1) ^ 2 := by dsimp [s]; ring
      _ = 2 * z ^ 2 * (z + 1) ^ 2 := by rw [hsq2]
      _ = _ := by ring
  obtain ⟨x, hx_eq, hx_gt, hx_lt⟩ := chebyshev_root_real_of_base3Q m hs0 hs2 hQ
  let t₀ : ℝ := 2 * Real.sqrt 2 * x - 1
  have ht_eq : z + z⁻¹ = (t₀ : ℂ) := by
    have hW1 : base3W1 (1 : ℂ) z z (z ^ 2) = (z + 1) * (z ^ 2 + z + 1) := by rw [base3W1_def]; ring
    have hv_mul : base3W1 (1 : ℂ) z z (z ^ 2) = 2 * s * (x : ℂ) := by
      rw [hx_eq, mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hs0)]
    rw [hW1] at hv_mul
    have hmul : (z + 1) * (z ^ 2 + z + 1 - 2 * (Real.sqrt 2 : ℂ) * z * (x : ℂ)) = 0 := by
      dsimp [s] at hv_mul; linear_combination hv_mul
    have hq0 := (mul_eq_zero.mp hmul).resolve_left hz1
    have hdiv := congrArg (· * z⁻¹) hq0; rw [zero_mul] at hdiv
    have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
    dsimp [t₀]; push_cast; linear_combination hdiv + (2 * (Real.sqrt 2 : ℂ) * (x : ℂ) - z - 1) * hzz
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have ht₀_gt : -(2 * Real.sqrt 2 + 1) < t₀ := by dsimp [t₀]; nlinarith
  have ht₀_lt : t₀ < 2 := by
    have h2sq : 2 * Real.sqrt 2 < 3 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    dsimp [t₀]; nlinarith
  by_cases hge : -2 ≤ t₀
  · exact Or.inl (norm_eq_one_of_add_inv_eq_ofReal hz0 ht_eq (by nlinarith))
  · right
    have hlt : t₀ < -2 := not_le.mp hge
    obtain ⟨r, rfl, hr_lo, hr_hi⟩ := eq_ofReal_of_add_inv_eq_ofReal_lt hz0 ht_eq hlt
    have hd_nn : 0 ≤ Real.sqrt (t₀ ^ 2 - 4) := Real.sqrt_nonneg _
    have hd2 : Real.sqrt (t₀ ^ 2 - 4) ^ 2 = t₀ ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
    have hd_lt_neg : Real.sqrt (t₀ ^ 2 - 4) < -t₀ := by nlinarith
    have hd_lt_bound : Real.sqrt (t₀ ^ 2 - 4) < Real.sqrt (5 + 4 * Real.sqrt 2) := by
      refine Real.sqrt_lt_sqrt (by nlinarith) ?_
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsq_t : t₀ ^ 2 < (2 * Real.sqrt 2 + 1) ^ 2 := by nlinarith
      nlinarith
    refine ⟨by simp, ?_, ?_⟩ <;> simp only [Complex.ofReal_re] <;> linarith

/-- For `1 ≤ n`, every complex root `z` of `polyCase5 ℂ n` lies either on the unit circle or in
`(-4, 0)` on the real axis. -/
theorem isRoot_polyCase5_locus_neg_four {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : (polyCase5 ℂ n).IsRoot z) :
    ‖z‖ = 1 ∨ (z.im = 0 ∧ -4 < z.re ∧ z.re < 0) := by
  rcases isRoot_polyCase5_locus hn hz with h | ⟨him, hlo, hhi⟩
  · exact Or.inl h
  · right
    have hsq2 : Real.sqrt 2 < 3 / 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    have hsq5 : Real.sqrt (5 + 4 * Real.sqrt 2) < 4 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 + 4 * Real.sqrt 2 by positivity),
        Real.sqrt_nonneg (5 + 4 * Real.sqrt 2)]
    exact ⟨him, by linarith, hhi⟩

/-- Non-vacuity witness: `polyCase5 ℂ 3` has a real negative root strictly off the unit circle. -/
theorem exists_isRoot_polyCase5_three_neg_real :
    ∃ z : ℂ, (polyCase5 ℂ 3).IsRoot z ∧ ‖z‖ ≠ 1 ∧ z.im = 0 ∧ z.re < 0 := by
  let a : ℝ := 1 + Real.sqrt 2
  let b : ℝ := Real.sqrt (2 * Real.sqrt 2 - 1)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_gt : 1 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have hb2 : b ^ 2 = 2 * Real.sqrt 2 - 1 := Real.sq_sqrt (by linarith)
  let r : ℝ := -(a + b) / 2
  refine ⟨(r : ℂ), ?_, ?_, by simp, by simp only [Complex.ofReal_re]; dsimp [r, a]; linarith⟩
  · have hpoly : polyCase5 ℂ 3 =
        (Polynomial.X + 1) ^ 2 *
          ((Polynomial.X ^ 2 + Polynomial.X + 1) ^ 2 - 2 * Polynomial.X ^ 2) := by
      rw [polyCase5_add_two ℂ 1, polyCase5_two, polyCase5_one]; ring
    rw [Polynomial.IsRoot.def, hpoly]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
    have hr_sq : r ^ 2 + a * r + 1 = 0 := by dsimp [r, a]; nlinarith [hb2, hsq2]
    have hr_c : (r : ℂ) ^ 2 + (1 + Real.sqrt 2 : ℂ) * (r : ℂ) + 1 = 0 := by
      simpa [a] using congrArg ((↑) : ℝ → ℂ) hr_sq
    have hr_fac : ((r : ℂ) ^ 2 + (r : ℂ) + 1) ^ 2 - 2 * (r : ℂ) ^ 2 = 0 := by
      have hsq2_c : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast hsq2
      linear_combination ((r : ℂ) ^ 2 + (1 - Real.sqrt 2 : ℂ) * (r : ℂ) + 1) * hr_c +
        (r : ℂ) ^ 2 * hsq2_c
    rw [hr_fac, mul_zero]
  · have hr_lt : r < -1 := by dsimp [r, a]; linarith
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; linarith

/-- Divisibility sequence property for `polyCase5`: if `m ∣ n`, then
`polyCase5 R m ∣ polyCase5 R n`. -/
theorem polyCase5_dvd_of_dvd {R : Type*} [CommRing R] {m n : ℕ} (h : m ∣ n) :
    polyCase5 R m ∣ polyCase5 R n := by
  rw [polyCase5_def, polyCase5_def]; exact base3Q_dvd_of_dvd _ _ _ _ h

/-! ### Specialization `Z = (z, 1, z, z^2)` -/

/-- Univariate polynomial specialization `Q_n(X, 1, X, X²) ∈ R[X]`. -/
noncomputable def polyCase6 (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  base3Q (Polynomial.X : R[X]) 1 Polynomial.X (Polynomial.X ^ 2) n
theorem polyCase6_def (R : Type*) [CommRing R] (n : ℕ) :
    polyCase6 R n = base3Q (Polynomial.X : R[X]) 1 Polynomial.X (Polynomial.X ^ 2) n := rfl
/-- `polyCase6 R n` coincides identically with `polyCase5 R n` by `(w, x)`-symmetry of `base3Q`. -/
theorem polyCase6_eq_polyCase5 (R : Type*) [CommRing R] (n : ℕ) :
    polyCase6 R n = polyCase5 R n := by rw [polyCase6_def, polyCase5_def, base3Q_swap_w_x]
@[simp] theorem map_polyCase6 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) :
    (polyCase6 R n).map φ = polyCase6 S n := by
  rw [polyCase6_eq_polyCase5, polyCase6_eq_polyCase5, map_polyCase5]
@[simp] theorem polyCase6_zero (R : Type*) [CommRing R] : polyCase6 R 0 = 0 := by
  rw [polyCase6_eq_polyCase5, polyCase5_zero]
@[simp] theorem polyCase6_one (R : Type*) [CommRing R] : polyCase6 R 1 = 1 := by
  rw [polyCase6_eq_polyCase5, polyCase5_one]
/-- Recurrence parameter `W₁(X, 1, X, X²) = (X + 1)(X² + X + 1)`. -/
theorem base3W1_case6 (R : Type*) [CommRing R] :
    base3W1 (Polynomial.X : R[X]) 1 Polynomial.X (Polynomial.X ^ 2) =
      (Polynomial.X + 1) * (Polynomial.X ^ 2 + Polynomial.X + 1) := by
  rw [base3W1_swap_w_x, base3W1_case5]
/-- Recurrence parameter `W₂(X, 1, X, X²) = 2X²(X + 1)²`. -/
theorem base3W2_case6 (R : Type*) [CommRing R] :
    base3W2 (Polynomial.X : R[X]) 1 Polynomial.X (Polynomial.X ^ 2) =
      2 * Polynomial.X ^ 2 * (Polynomial.X + 1) ^ 2 := by
  rw [base3W2_swap_w_x, base3W2_case5]
/-- Second-order linear recurrence for `polyCase6`. -/
theorem polyCase6_add_two (R : Type*) [CommRing R] (n : ℕ) :
    polyCase6 R (n + 2) =
      (Polynomial.X + 1) * (Polynomial.X ^ 2 + Polynomial.X + 1) * polyCase6 R (n + 1) -
        2 * Polynomial.X ^ 2 * (Polynomial.X + 1) ^ 2 * polyCase6 R n := by
  simp_rw [polyCase6_eq_polyCase5]; exact polyCase5_add_two R n
/-- Second-order linear recurrence for `polyCase6` indexed at `2 ≤ n`. -/
theorem polyCase6_recurrence (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    polyCase6 R n =
      (Polynomial.X + 1) * (Polynomial.X ^ 2 + Polynomial.X + 1) * polyCase6 R (n - 1) -
        2 * Polynomial.X ^ 2 * (Polynomial.X + 1) ^ 2 * polyCase6 R (n - 2) := by
  simp_rw [polyCase6_eq_polyCase5]; exact polyCase5_recurrence R hn
/-- Initial value `polyCase6 R 2 = (X + 1)(X² + X + 1)`. -/
theorem polyCase6_two (R : Type*) [CommRing R] :
    polyCase6 R 2 = (Polynomial.X + 1) * (Polynomial.X ^ 2 + Polynomial.X + 1) := by
  rw [polyCase6_eq_polyCase5, polyCase5_two]
/-- For `1 ≤ n`, `(polyCase6 R n).coeff 0 = 1`. -/
theorem coeff_zero_polyCase6 {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (polyCase6 R n).coeff 0 = 1 := by rw [polyCase6_eq_polyCase5]; exact coeff_zero_polyCase5 hn
/-- For `1 ≤ n`, `polyCase6 R n` is monic. -/
theorem monic_polyCase6 {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (polyCase6 R n).Monic := by rw [polyCase6_eq_polyCase5]; exact monic_polyCase5 hn
/-- Over any nontrivial commutative ring `R`, `polyCase6 R n` has degree `3 * (n - 1)` for
`1 ≤ n`. -/
theorem natDegree_polyCase6 {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} (hn : 1 ≤ n) :
    (polyCase6 R n).natDegree = 3 * (n - 1) := by
  rw [polyCase6_eq_polyCase5]; exact natDegree_polyCase5 hn
/-- For `1 ≤ n`, the coefficient of `X^k` in `polyCase6 R n` counts restricted base-3 partitions
of `(3^n - 3)/2` with `k` parts not having a tilde (`nonTildeParts Λ = k`). -/
theorem coeff_polyCase6_eq_card {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (polyCase6 R n).coeff k =
      ((#{Λ ∈ restrictedBase3Partitions ((3 ^ n - 3) / 2) | nonTildeParts Λ = k} : ℕ) : R) := by
  have hc := coeff_base3Q_X_pow (R := R) 1 0 1 2 hn k
  simp only [pow_zero, pow_one, zero_mul, add_zero, one_mul] at hc
  rw [polyCase6_def, hc]
  exact congrArg (Nat.cast (R := R)) (congrArg Finset.card
    (Finset.filter_congr fun Λ hΛ ↦ by
      rw [nonTildeParts_eq_overlineCount_add_unmarkedParts,
        unmarkedParts_eq_of_isRestrictedBase3 (mem_restrictedBase3Partitions.mp hΛ), add_assoc]))
/-- `polyCase6 R n` is self-reciprocal over any commutative ring `R`. -/
theorem isSelfReciprocal_polyCase6 {R : Type*} [CommRing R] (n : ℕ) :
    (polyCase6 R n).IsSelfReciprocal := by
  rw [polyCase6_eq_polyCase5]; exact isSelfReciprocal_polyCase5 n
/-- For `1 ≤ n`, every complex root `z` of `polyCase6 ℂ n` lies either on the unit circle or on
the negative real open segment `(-(2 * √2 + 1 + √(5 + 4 * √2)) / 2, 0)`. -/
theorem isRoot_polyCase6_locus {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : (polyCase6 ℂ n).IsRoot z) :
    ‖z‖ = 1 ∨
      (z.im = 0 ∧ -(2 * Real.sqrt 2 + 1 + Real.sqrt (5 + 4 * Real.sqrt 2)) / 2 < z.re ∧
        z.re < 0) :=
  isRoot_polyCase5_locus hn (by rwa [← polyCase6_eq_polyCase5])
/-- For `1 ≤ n`, every complex root `z` of `polyCase6 ℂ n` lies either on the unit circle or in
`(-4, 0)` on the real axis. -/
theorem isRoot_polyCase6_locus_neg_four {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : (polyCase6 ℂ n).IsRoot z) :
    ‖z‖ = 1 ∨ (z.im = 0 ∧ -4 < z.re ∧ z.re < 0) :=
  isRoot_polyCase5_locus_neg_four hn (by rwa [← polyCase6_eq_polyCase5])
/-- Divisibility sequence property for `polyCase6`: if `m ∣ n`, then
`polyCase6 R m ∣ polyCase6 R n`. -/
theorem polyCase6_dvd_of_dvd {R : Type*} [CommRing R] {m n : ℕ} (h : m ∣ n) :
    polyCase6 R m ∣ polyCase6 R n := by
  rw [polyCase6_eq_polyCase5, polyCase6_eq_polyCase5]; exact polyCase5_dvd_of_dvd h

end Papers.arxiv_2509_03147
