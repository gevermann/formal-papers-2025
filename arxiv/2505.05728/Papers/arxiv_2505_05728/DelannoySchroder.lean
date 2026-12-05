module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong-Hua Wang, Michael X. X. Zhong,
   "Congruences for sums of Delannoy numbers and polynomials", arXiv:2505.05728,
   https://arxiv.org/abs/2505.05728. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_05728/README.md.
-/

public import PaperLib.Combinatorics.Enumerative.WeightedDelannoy.Basic
public import PaperLib.NumberTheory.Supercongruence.PadicCongruence
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.NumberTheory.LegendreSymbol.Basic

import PaperLib.NumberTheory.Supercongruence.Wolstenholme
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Central Delannoy Polynomials, Generalized Trinomials, and Large Schröder Polynomials

This module formalizes the foundational polynomial, combinatorial, and modular arithmetic results
for central Delannoy polynomials, generalized central trinomial coefficients, and large Schröder
polynomials from Wang and Zhong, *"Congruences for sums of Delannoy numbers and polynomials"*
(`arXiv:2505.05728`), proved completely under standard Lean axioms.

## Main declarations

- **Central Delannoy polynomials and numbers**: `centralDelannoyPoly`, `centralDelannoyPoly_def`,
  `coeff_centralDelannoyPoly`, `centralDelannoyPoly_zero`, `centralDelannoyPoly_one`,
  `centralDelannoyPoly_eval_zero`, `centralDelannoyPoly_eval_one`,
  `centralDelannoyPoly_eval_eq_centralWeightedDelannoy`, `centralDelannoyPoly_eval_eq_sum_sq`,
  `centralDelannoyNumber_eq_sum_sq`, `centralDelannoyPoly_eval_recurrence`,
  `centralDelannoyPoly_eval_neg_sub_one`, `centralDelannoyPoly_eval_neg_one`.
- **Generalized central trinomial coefficients**: `genCentralTrinomial`,
  `genCentralTrinomial_def`, `genCentralTrinomial_eq_coeff`,
  `genCentralTrinomial_shift_expansion`, `genCentralTrinomial_eq_centralDelannoyPoly`.
- **Sun's Legendre-symbol congruences**:
  `sum_genCentralTrinomial_div_pow_modEq_legendreSym`,
  `sum_centralDelannoyPoly_modEq_legendreSym`,
  `sum_neg_one_pow_mul_centralDelannoyPoly_modEq_legendreSym`.
- **Large Schröder polynomials and numbers**: `largeSchroderPoly`, `largeSchroderPoly_def`,
  `coeff_largeSchroderPoly`, `largeSchroderPoly_eval_rat`, `largeSchroderNumber`,
  `largeSchroderNumber_def`, `largeSchroderPoly_eval_one`, `centralDelannoyPoly_succ_sub_pred`,
  `two_mul_mul_largeSchroderNumber`, `largeSchroderNumber_eq_sum_choose`.

## Source correspondence

- `Dn-20250509.tex`:
  - Section 1:
    `centralDelannoyPoly`, `genCentralTrinomial`,
    `sum_genCentralTrinomial_div_pow_modEq_legendreSym`,
    `sum_centralDelannoyPoly_modEq_legendreSym`, and
    `sum_neg_one_pow_mul_centralDelannoyPoly_modEq_legendreSym`.
  - Section 3: `largeSchroderPoly`, `largeSchroderNumber`,
    `centralDelannoyPoly_succ_sub_pred`, `two_mul_mul_largeSchroderNumber`, and
    `largeSchroderNumber_eq_sum_choose`.

## Formalization Notes

None.
-/

@[expose] public section

open Polynomial PaperLib

namespace Papers.arxiv_2505_05728

/-! ### Central Delannoy Polynomials and Numbers -/

/-- The `n`-th central Delannoy polynomial
`D_n(X) = ∑ k ∈ Finset.range (n + 1), C (n.choose k * (n + k).choose k) * X ^ k`
over a commutative semiring `R`. -/
noncomputable def centralDelannoyPoly (R : Type*) [CommSemiring R] (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C ((n.choose k * (n + k).choose k : ℕ) : R) * Polynomial.X ^ k

/-- Definitional unfolding lemma for `centralDelannoyPoly`. -/
theorem centralDelannoyPoly_def (R : Type*) [CommSemiring R] (n : ℕ) :
    centralDelannoyPoly R n = ∑ k ∈ Finset.range (n + 1),
      Polynomial.C ((n.choose k * (n + k).choose k : ℕ) : R) * Polynomial.X ^ k :=
  rfl

/-- Explicit coefficient formula for `centralDelannoyPoly R n`. -/
@[simp, grind =]
theorem coeff_centralDelannoyPoly {R : Type*} [CommSemiring R] (n k : ℕ) :
    (centralDelannoyPoly R n).coeff k = ((n.choose k * (n + k).choose k : ℕ) : R) := by
  rw [centralDelannoyPoly_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hk
  · rfl
  · have hlt : n < k := by simp only [Finset.mem_range, not_lt] at hk; omega
    simp [Nat.choose_eq_zero_of_lt hlt]

/-- The `0`-th central Delannoy polynomial is `1`. -/
@[simp]
theorem centralDelannoyPoly_zero {R : Type*} [CommSemiring R] :
    centralDelannoyPoly R 0 = 1 := by
  simp [centralDelannoyPoly_def]

/-- The `1`-st central Delannoy polynomial is `2 * X + 1`. -/
@[simp]
theorem centralDelannoyPoly_one {R : Type*} [CommSemiring R] :
    centralDelannoyPoly R 1 = 2 * Polynomial.X + 1 := by
  rw [centralDelannoyPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.add_zero, mul_one, Nat.cast_one, map_one, pow_zero,
    Nat.choose_self, Nat.reduceAdd, Nat.choose_one_right, one_mul, Nat.cast_ofNat, map_ofNat,
    pow_one]
  ring

/-- Evaluation of `centralDelannoyPoly R n` at `0` equals `1`. -/
@[simp]
theorem centralDelannoyPoly_eval_zero {R : Type*} [CommSemiring R] (n : ℕ) :
    (centralDelannoyPoly R n).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_centralDelannoyPoly]
  simp

/-- Evaluation of `centralDelannoyPoly R n` equals the central weighted Delannoy number
`Combinatorics.centralWeightedDelannoy z 1 1 n`. -/
theorem centralDelannoyPoly_eval_eq_centralWeightedDelannoy
    {R : Type*} [CommSemiring R] (n : ℕ) (z : R) :
    (centralDelannoyPoly R n).eval z = Combinatorics.centralWeightedDelannoy z 1 1 n := by
  rw [centralDelannoyPoly_def, Combinatorics.centralWeightedDelannoy_def,
    Combinatorics.weightedDelannoy_eq_sum_range, min_self,
    ← Finset.sum_range_reflect _ (n + 1)]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : n + 1 - 1 - k = n - k := by omega
  have h2 : n + n - k = n + (n - k) := by omega
  rw [h1, h2, Nat.choose_symm hkn, ← Nat.choose_symm (by omega : n ≤ n + (n - k)),
    show n + (n - k) - n = n - k by omega]
  simp only [one_pow, mul_one, Nat.cast_mul]
  ring

/-- Evaluation of `centralDelannoyPoly R n` at `1` equals `Nat.centralDelannoyNumber n`. -/
@[simp]
theorem centralDelannoyPoly_eval_one {R : Type*} [CommSemiring R] (n : ℕ) :
    (centralDelannoyPoly R n).eval 1 = (Nat.centralDelannoyNumber n : R) := by
  rw [centralDelannoyPoly_eval_eq_centralWeightedDelannoy,
    Combinatorics.centralWeightedDelannoy_one_one_one]

/-- Squared-binomial sum representation for `(centralDelannoyPoly R n).eval z`. -/
theorem centralDelannoyPoly_eval_eq_sum_sq {R : Type*} [CommSemiring R] (n : ℕ) (z : R) :
    (centralDelannoyPoly R n).eval z =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : R) ^ 2 * z ^ (n - k) * (z + 1) ^ k := by
  rw [centralDelannoyPoly_eval_eq_centralWeightedDelannoy,
    Combinatorics.centralWeightedDelannoy_eq_sum_range]
  simp only [mul_one]

/-- Squared-binomial sum formula `D_n = ∑ k ≤ n, C(n, k)^2 * 2^k` for central Delannoy
numbers. -/
theorem centralDelannoyNumber_eq_sum_sq (n : ℕ) :
    Nat.centralDelannoyNumber n = ∑ k ∈ Finset.range (n + 1), n.choose k ^ 2 * 2 ^ k := by
  have h := centralDelannoyPoly_eval_eq_sum_sq (R := ℕ) n 1
  rw [centralDelannoyPoly_eval_one] at h
  simpa using h

/-- Three-term recurrence for central Delannoy polynomial evaluations over any commutative ring. -/
theorem centralDelannoyPoly_eval_recurrence {R : Type*} [CommRing R] (n : ℕ) (z : R) :
    (n + 2 : R) * (centralDelannoyPoly R (n + 2)).eval z =
      (2 * n + 3 : R) * (2 * z + 1) * (centralDelannoyPoly R (n + 1)).eval z -
        (n + 1 : R) * (centralDelannoyPoly R n).eval z := by
  simp only [centralDelannoyPoly_eval_eq_centralWeightedDelannoy]
  have h := Combinatorics.centralWeightedDelannoy_recurrence z (1 : R) 1 n
  simpa using h

/-- Reflection symmetry `D_n(-z - 1) = (-1)^n * D_n(z)` for central Delannoy polynomials. -/
theorem centralDelannoyPoly_eval_neg_sub_one {R : Type*} [CommRing R] (n : ℕ) (z : R) :
    (centralDelannoyPoly R n).eval (-z - 1) = (-1 : R) ^ n * (centralDelannoyPoly R n).eval z := by
  rw [centralDelannoyPoly_eval_eq_sum_sq, centralDelannoyPoly_eval_eq_sum_sq, Finset.mul_sum,
    ← Finset.sum_range_reflect _ (n + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : n + 1 - 1 - k = n - k := by omega
  have h2 : n - (n - k) = k := by omega
  rw [h1, h2, Nat.choose_symm hkn]
  have hneg1 : (-z - 1 : R) = (-1 : R) * (z + 1) := by ring
  have hneg2 : (-z - 1 + 1 : R) = (-1 : R) * z := by ring
  rw [hneg2, hneg1, mul_pow, mul_pow]
  have hpow : (-1 : R) ^ k * (-1 : R) ^ (n - k) = (-1 : R) ^ n := by
    rw [← pow_add, Nat.add_sub_cancel' hkn]
  calc (n.choose k : R) ^ 2 * ((-1 : R) ^ k * (z + 1) ^ k) * ((-1 : R) ^ (n - k) * z ^ (n - k))
      = ((-1 : R) ^ k * (-1 : R) ^ (n - k)) *
          ((n.choose k : R) ^ 2 * z ^ (n - k) * (z + 1) ^ k) := by ring
    _ = (-1 : R) ^ n * ((n.choose k : R) ^ 2 * z ^ (n - k) * (z + 1) ^ k) := by rw [hpow]

/-- Evaluation of `centralDelannoyPoly R n` at `-1` equals `(-1)^n`. -/
@[simp]
theorem centralDelannoyPoly_eval_neg_one {R : Type*} [CommRing R] (n : ℕ) :
    (centralDelannoyPoly R n).eval (-1) = (-1 : R) ^ n := by
  have h := centralDelannoyPoly_eval_neg_sub_one (R := R) n 0
  simpa using h

/-! ### Generalized Central Trinomial Coefficients -/

/-- Generalized central trinomial coefficient
`T_n(b, c) = ∑ k ≤ n / 2, C(n, 2 * k) * C(2 * k, k) * b ^ (n - 2 * k) * c ^ k`. -/
def genCentralTrinomial (R : Type*) [CommRing R] (b c : R) (n : ℕ) : R :=
  ∑ k ∈ Finset.range (n / 2 + 1),
    ((n.choose (2 * k) * (2 * k).choose k : ℕ) : R) * b ^ (n - 2 * k) * c ^ k

/-- Definitional unfolding lemma for `genCentralTrinomial`. -/
theorem genCentralTrinomial_def (R : Type*) [CommRing R] (b c : R) (n : ℕ) :
    genCentralTrinomial R b c n = ∑ k ∈ Finset.range (n / 2 + 1),
      ((n.choose (2 * k) * (2 * k).choose k : ℕ) : R) * b ^ (n - 2 * k) * c ^ k :=
  rfl

/-- Generating polynomial characterization: `genCentralTrinomial R b c n` is the coefficient of
`X^n` in `(1 + b * X + c * X^2)^n`. -/
theorem genCentralTrinomial_eq_coeff {R : Type*} [CommRing R] (b c : R) (n : ℕ) :
    genCentralTrinomial R b c n =
      ((1 + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2) ^ n).coeff n := by
  have hpoly : 1 + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2 =
      Polynomial.C c * Polynomial.X ^ 2 + (1 + Polynomial.C b * Polynomial.X) := by ring
  rw [hpoly, add_pow, Polynomial.finsetSum_coeff]
  have hinner : ∀ k ∈ Finset.range (n + 1),
      ((Polynomial.C c * Polynomial.X ^ 2) ^ k * (1 + Polynomial.C b * Polynomial.X) ^ (n - k) *
        (n.choose k : R[X])).coeff n =
      if 2 * k ≤ n then
        ((n.choose (2 * k) * (2 * k).choose k : ℕ) : R) * b ^ (n - 2 * k) * c ^ k
      else 0 := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [add_comm 1 (Polynomial.C b * Polynomial.X), add_pow, Finset.mul_sum, Finset.sum_mul,
      Polynomial.finsetSum_coeff]
    by_cases h2k : 2 * k ≤ n
    · rw [ite_eq_left h2k]
      have hterm : ∀ i ∈ Finset.range (n - k + 1),
          ((Polynomial.C c * Polynomial.X ^ 2) ^ k *
            ((Polynomial.C b * Polynomial.X) ^ i * 1 ^ (n - k - i) * ((n - k).choose i : R[X])) *
            (n.choose k : R[X])).coeff n =
          if n - 2 * k = i then
            ((n.choose (2 * k) * (2 * k).choose k : ℕ) : R) * b ^ (n - 2 * k) * c ^ k
          else 0 := by
        intro i _hi
        have hcast :
            (Polynomial.C c * Polynomial.X ^ 2) ^ k *
              ((Polynomial.C b * Polynomial.X) ^ i * 1 ^ (n - k - i) *
                ((n - k).choose i : R[X])) * (n.choose k : R[X]) =
            Polynomial.C (c ^ k * b ^ i * ((n - k).choose i : R) * (n.choose k : R)) *
              Polynomial.X ^ (2 * k + i) := by
          simp only [mul_pow, one_pow, mul_one, ← Polynomial.C_pow, ← pow_mul, pow_add,
            map_mul, map_natCast]
          ring
        rw [hcast, Polynomial.coeff_C_mul_X_pow]
        split_ifs with h1 h2 h3
        · subst h2
          have hbin : n.choose (2 * k) * (2 * k).choose k =
              (n - k).choose (n - 2 * k) * n.choose k := by
            have hsym : (n - k).choose (n - 2 * k) = (n - k).choose k := by
              rw [← Nat.choose_symm (by omega : k ≤ n - k), show n - k - k = n - 2 * k by omega]
            have hcm := Nat.choose_mul (n := n) (k := 2 * k) (s := k) (by omega)
            rw [show 2 * k - k = k by omega] at hcm
            rw [hsym, hcm, mul_comm]
          have hcastBin : ((n.choose (2 * k) * (2 * k).choose k : ℕ) : R) =
              ((n - k).choose (n - 2 * k) : R) * (n.choose k : R) := by
            simpa using congrArg (Nat.cast : ℕ → R) hbin
          rw [hcastBin]
          ring
        · omega
        · omega
        · rfl
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq,
        ite_eq_left (Finset.mem_range.mpr (by omega))]
    · rw [ite_eq_right h2k]
      refine Finset.sum_eq_zero fun i _hi ↦ ?_
      have hcast :
          (Polynomial.C c * Polynomial.X ^ 2) ^ k *
            ((Polynomial.C b * Polynomial.X) ^ i * 1 ^ (n - k - i) *
              ((n - k).choose i : R[X])) * (n.choose k : R[X]) =
          Polynomial.C (c ^ k * b ^ i * ((n - k).choose i : R) * (n.choose k : R)) *
            Polynomial.X ^ (2 * k + i) := by
        simp only [mul_pow, one_pow, mul_one, ← Polynomial.C_pow, ← pow_mul, pow_add,
          map_mul, map_natCast]
        ring
      rw [hcast, Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, genCentralTrinomial_def]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- Shift expansion for generalized central trinomial coefficients:
`T_k(b, c) = ∑ s ≤ k, C(k, s) * m^(k - s) * T_s(b - m, c)`. -/
theorem genCentralTrinomial_shift_expansion {R : Type*} [CommRing R] (b c m : R) (k : ℕ) :
    genCentralTrinomial R b c k = ∑ s ∈ Finset.range (k + 1),
      (k.choose s : R) * m ^ (k - s) * genCentralTrinomial R (b - m) c s := by
  rw [genCentralTrinomial_eq_coeff]
  set P : R[X] := 1 + Polynomial.C (b - m) * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2
  have hsplit : 1 + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2 =
      P + Polynomial.C m * Polynomial.X := by
    simp only [P, map_sub]
    ring
  rw [hsplit, add_pow, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have hrew : P ^ s * (Polynomial.C m * Polynomial.X) ^ (k - s) * (k.choose s : R[X]) =
      (Polynomial.C ((k.choose s : R) * m ^ (k - s)) * P ^ s) * Polynomial.X ^ (k - s) := by
    simp only [mul_pow, ← Polynomial.C_pow, map_mul, map_natCast]
    ring
  rw [hrew, Polynomial.coeff_mul_X_pow', ite_eq_left (by omega), show k - (k - s) = s by omega,
    Polynomial.coeff_C_mul, ← genCentralTrinomial_eq_coeff]

/-- Specialization `T_n(2 * z + 1, z^2 + z) = D_n(z)` relating generalized central trinomial
coefficients and central Delannoy polynomials. -/
theorem genCentralTrinomial_eq_centralDelannoyPoly {R : Type*} [CommRing R] (z : R) (n : ℕ) :
    genCentralTrinomial R (2 * z + 1) (z ^ 2 + z) n = (centralDelannoyPoly R n).eval z := by
  rw [genCentralTrinomial_eq_coeff]
  have hfac : 1 + Polynomial.C (2 * z + 1) * Polynomial.X + Polynomial.C (z ^ 2 + z) *
      Polynomial.X ^ 2 =
      (1 + Polynomial.C z * Polynomial.X) * (1 + Polynomial.C (z + 1) * Polynomial.X) := by
    simp only [map_add, map_mul, map_pow, map_ofNat, map_one]
    ring
  rw [hfac, mul_pow, Polynomial.coeff_mul]
  have hanti : (∑ x ∈ Finset.antidiagonal n,
      ((1 + Polynomial.C z * Polynomial.X) ^ n).coeff x.1 *
        ((1 + Polynomial.C (z + 1) * Polynomial.X) ^ n).coeff x.2) =
      ∑ k ∈ Finset.range (n + 1),
        ((1 + Polynomial.C z * Polynomial.X) ^ n).coeff k *
          ((1 + Polynomial.C (z + 1) * Polynomial.X) ^ n).coeff (n - k) :=
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ ((1 + Polynomial.C z * Polynomial.X) ^ n).coeff i *
        ((1 + Polynomial.C (z + 1) * Polynomial.X) ^ n).coeff j) n
  rw [hanti, centralDelannoyPoly_eval_eq_sum_sq, ← Finset.sum_range_reflect _ (n + 1)]
  have hlin : ∀ (a : R) (m : ℕ), m ≤ n →
      ((1 + Polynomial.C a * Polynomial.X) ^ n).coeff m = (n.choose m : R) * a ^ m := by
    intro a m hmn
    rw [add_comm 1 (Polynomial.C a * Polynomial.X), add_pow, Polynomial.finsetSum_coeff]
    have ht : ∀ i ∈ Finset.range (n + 1),
        ((Polynomial.C a * Polynomial.X) ^ i * 1 ^ (n - i) * (n.choose i : R[X])).coeff m =
        if m = i then (n.choose m : R) * a ^ m else 0 := by
      intro i _hi
      have hcast : (Polynomial.C a * Polynomial.X) ^ i * 1 ^ (n - i) * (n.choose i : R[X]) =
          Polynomial.C ((n.choose i : R) * a ^ i) * Polynomial.X ^ i := by
        simp only [mul_pow, one_pow, mul_one, ← Polynomial.C_pow, map_mul, map_natCast]
        ring
      rw [hcast, Polynomial.coeff_C_mul_X_pow]
      split_ifs with him
      · subst him; rfl
      · rfl
    rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq,
      ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le hmn))]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : n + 1 - 1 - k = n - k := by omega
  have h2 : n - (n - k) = k := by omega
  rw [h1, h2, hlin z (n - k) (by omega), hlin (z + 1) k hkn, Nat.choose_symm hkn]
  ring

/-! ### Sun's Legendre-Symbol Congruences -/

private lemma sum_Ico_choose (s p : ℕ) (hsp : s ≤ p) :
    ∑ k ∈ Finset.Ico s p, k.choose s = p.choose (s + 1) := by
  induction p with
  | zero =>
    obtain rfl : s = 0 := by omega
    simp
  | succ n ih =>
    rcases eq_or_lt_of_le hsp with rfl | hlt
    · simp
    · rw [Finset.sum_Ico_succ_top (by omega), ih (by omega), Nat.choose_succ_succ]
      ring

private lemma zmod_prime_pred_choose_even {p : ℕ} [hp : Fact p.Prime] (r : ℕ) (hr : r ≤ p - 1) :
    ((p - 1).choose r : ZMod p) = (-1 : ZMod p) ^ r := by
  induction r with
  | zero => simp
  | succ k ih =>
    have hk : k ≤ p - 1 := by omega
    have hnat : (k + 1) * (p - 1).choose (k + 1) = (p - 1 - k) * (p - 1).choose k := by
      rw [mul_comm, Nat.choose_succ_right_eq, mul_comm]
    have hcast : ((k + 1 : ℕ) : ZMod p) * ((p - 1).choose (k + 1) : ZMod p) =
        ((p - 1 - k : ℕ) : ZMod p) * ((p - 1).choose k : ZMod p) := by
      simpa using congrArg (Nat.cast : ℕ → ZMod p) hnat
    have hsub : ((p - 1 - k : ℕ) : ZMod p) = -((k + 1 : ℕ) : ZMod p) := by
      have hp1 : k + 1 ≤ p := by omega
      rw [Nat.cast_sub (by omega : k ≤ p - 1), Nat.cast_sub hp.out.pos]
      simp
      ring
    have hk0 : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ k + 1 := (ZMod.natCast_eq_zero_iff (k + 1) p).mp h0
      have hle := Nat.le_of_dvd (Nat.succ_pos k) hdvd
      omega
    rw [ih hk, hsub] at hcast
    apply mul_left_cancel₀ hk0
    rw [hcast, pow_succ']
    ring

private lemma zmod_prime_centralBinom_half {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (j : ℕ) (hj : j ≤ (p - 1) / 2) :
    ((2 * j).choose j : ZMod p) = (((p - 1) / 2).choose j : ZMod p) * (-4 : ZMod p) ^ j := by
  set q : ℕ := (p - 1) / 2
  have hpOdd : 2 * q = p - 1 := by
    have hodd := hp.out.eq_two_or_odd.resolve_left hp2
    omega
  have h2q : (2 * (q : ZMod p)) = -1 := by
    have hcast : ((2 * q : ℕ) : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by rw [hpOdd]
    rw [Nat.cast_sub hp.out.pos] at hcast
    simpa using hcast
  induction j with
  | zero => simp
  | succ k ih =>
    have hk : k ≤ q := by omega
    have hnat1 : (k + 1) * (2 * (k + 1)).choose (k + 1) =
        2 * (2 * k + 1) * (2 * k).choose k := by
      have hcb := Nat.succ_mul_centralBinom_succ k
      simpa only [Nat.centralBinom_eq_two_mul_choose, show 2 * (k + 1) = 2 * k + 2 by ring,
        mul_assoc] using hcb
    have hnat2 : (k + 1) * q.choose (k + 1) = (q - k) * q.choose k := by
      rw [mul_comm, Nat.choose_succ_right_eq, mul_comm]
    have hcast1 : ((k + 1 : ℕ) : ZMod p) * ((2 * (k + 1)).choose (k + 1) : ZMod p) =
        (2 * (2 * (k : ZMod p) + 1)) * ((2 * k).choose k : ZMod p) := by
      simpa using congrArg (Nat.cast : ℕ → ZMod p) hnat1
    have hcast2 : ((k + 1 : ℕ) : ZMod p) * (q.choose (k + 1) : ZMod p) =
        ((q - k : ℕ) : ZMod p) * (q.choose k : ZMod p) := by
      simpa using congrArg (Nat.cast : ℕ → ZMod p) hnat2
    have hk0 : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ k + 1 := (ZMod.natCast_eq_zero_iff (k + 1) p).mp h0
      have hle := Nat.le_of_dvd (Nat.succ_pos k) hdvd
      omega
    have hsub : ((q - k : ℕ) : ZMod p) * (-4 : ZMod p) = 2 * (2 * (k : ZMod p) + 1) := by
      rw [Nat.cast_sub hk]
      linear_combination -2 * h2q
    apply mul_left_cancel₀ hk0
    rw [hcast1, ih hk, pow_succ', ← mul_assoc, ← hsub]
    calc (((q - k : ℕ) : ZMod p) * (-4 : ZMod p)) * (q.choose k : ZMod p) * (-4 : ZMod p) ^ k
        = (((q - k : ℕ) : ZMod p) * (q.choose k : ZMod p)) *
            ((-4 : ZMod p) * (-4 : ZMod p) ^ k) := by ring
      _ = (((k + 1 : ℕ) : ZMod p) * (q.choose (k + 1) : ZMod p)) *
            ((-4 : ZMod p) * (-4 : ZMod p) ^ k) := by rw [hcast2]
      _ = ((k + 1 : ℕ) : ZMod p) * ((q.choose (k + 1) : ZMod p) *
            ((-4 : ZMod p) * (-4 : ZMod p) ^ k)) := by ring

private lemma sum_genCentralTrinomial_zmod {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (b c m : ZMod p) (hm : m ≠ 0) :
    ∑ k ∈ Finset.range p, genCentralTrinomial (ZMod p) b c k * m⁻¹ ^ k =
      ((m - b) ^ 2 - 4 * c) ^ ((p - 1) / 2) := by
  have hshift :
      ∑ k ∈ Finset.range p, genCentralTrinomial (ZMod p) b c k * m⁻¹ ^ k =
      ∑ k ∈ Finset.range p, ∑ s ∈ Finset.range p,
        if s ≤ k then
          (k.choose s : ZMod p) * (genCentralTrinomial (ZMod p) (b - m) c s * m⁻¹ ^ s)
        else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkp : k < p := Finset.mem_range.mp hk
    rw [genCentralTrinomial_shift_expansion b c m k, Finset.sum_mul, ← Finset.sum_filter,
      show (Finset.range p).filter (· ≤ k) = Finset.range (k + 1) by
        ext s; simp only [Finset.mem_filter, Finset.mem_range]; omega]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hpow : m ^ (k - s) * m⁻¹ ^ k = m⁻¹ ^ s := by
      have hkEq : m⁻¹ ^ k = m⁻¹ ^ (k - s) * m⁻¹ ^ s := by
        rw [← pow_add, Nat.sub_add_cancel hsk]
      rw [hkEq, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hm, one_pow, one_mul]
    calc (k.choose s : ZMod p) * m ^ (k - s) * genCentralTrinomial (ZMod p) (b - m) c s * m⁻¹ ^ k
        = (k.choose s : ZMod p) *
            (genCentralTrinomial (ZMod p) (b - m) c s * (m ^ (k - s) * m⁻¹ ^ k)) := by ring
      _ = (k.choose s : ZMod p) * (genCentralTrinomial (ZMod p) (b - m) c s * m⁻¹ ^ s) := by
          rw [hpow]
  rw [hshift, Finset.sum_comm]
  have hcol : ∀ s ∈ Finset.range p,
      (∑ k ∈ Finset.range p,
        if s ≤ k then
          (k.choose s : ZMod p) * (genCentralTrinomial (ZMod p) (b - m) c s * m⁻¹ ^ s)
        else 0) =
      if s = p - 1 then genCentralTrinomial (ZMod p) (b - m) c (p - 1) else 0 := by
    intro s hs
    have hsp : s < p := Finset.mem_range.mp hs
    rw [← Finset.sum_filter,
      show (Finset.range p).filter (s ≤ ·) = Finset.Ico s p by
        ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega,
      ← Finset.sum_mul, ← Nat.cast_sum, sum_Ico_choose s p hsp.le]
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hsp) with rfl | hlt
    · rw [ite_eq_left rfl, Nat.sub_add_cancel hp.out.pos, Nat.choose_self, Nat.cast_one, one_mul]
      have hflt : m⁻¹ ^ (p - 1) = 1 := by
        rw [inv_pow, ZMod.pow_card_sub_one_eq_one hm, inv_one]
      rw [hflt, mul_one]
    · have hdvd : p ∣ p.choose (s + 1) :=
        Nat.Prime.dvd_choose_self hp.out (by omega) (by omega)
      have hzero : (p.choose (s + 1) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff (p.choose (s + 1)) p).mpr hdvd
      rw [hzero, zero_mul, ite_eq_right (by omega)]
  rw [Finset.sum_congr rfl hcol, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_range.mpr (Nat.sub_lt hp.out.pos Nat.one_pos)),
    genCentralTrinomial_def]
  set q : ℕ := (p - 1) / 2
  have hpOdd : 2 * q = p - 1 := by
    have hodd := hp.out.eq_two_or_odd.resolve_left hp2
    omega
  have hsub : (m - b) ^ 2 - 4 * c = -(4 * c) + (m - b) ^ 2 := by ring
  rw [hsub, add_pow]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjq : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Nat.cast_mul, zmod_prime_pred_choose_even (2 * j) (by omega),
    show (-1 : ZMod p) ^ (2 * j) = 1 by rw [pow_mul]; simp, one_mul,
    zmod_prime_centralBinom_half hp2 j hjq,
    show p - 1 - 2 * j = 2 * (q - j) by omega, pow_mul, show (b - m) ^ 2 = (m - b) ^ 2 by ring]
  ring

/-- Sun's Legendre-symbol congruence for generalized central trinomial coefficients:
for an odd prime `p` and `m` coprime to `p`,
`∑ k < p, T_k(b, c) / m^k ≡ ((m - b)^2 - 4 * c | p) (mod p)`. -/
theorem sum_genCentralTrinomial_div_pow_modEq_legendreSym
    {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (b c m : ℤ) (hm : Nat.Coprime m.natAbs p) :
    Rat.QModEq p
      (∑ k ∈ Finset.range p, (genCentralTrinomial ℤ b c k : ℚ) / (m : ℚ) ^ k)
      (legendreSym p ((m - b) ^ 2 - 4 * c) : ℚ) := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp only [Int.natAbs_zero, Nat.coprime_zero_left] at hm
    exact hp.out.ne_one hm
  have hsignInt : Int.sign m ^ 2 = 1 := by
    rcases Int.sign_trichotomy m with h | h | h
    · rw [h]; norm_num
    · exact (hm0 (Int.sign_eq_zero_iff_zero.mp h)).elim
    · rw [h]; norm_num
  have hmInt : m = Int.sign m * (m.natAbs : ℤ) := (Int.sign_mul_natAbs m).symm
  have hEq : ∀ k : ℕ, (genCentralTrinomial ℤ b c k : ℚ) / (m : ℚ) ^ k =
      ((genCentralTrinomial ℤ b c k * (Int.sign m) ^ k : ℤ) : ℚ) /
        ((m.natAbs ^ k : ℕ) : ℚ) := by
    intro k
    have hsignQ : (Int.sign m : ℚ) ^ 2 = 1 := by
      simpa using congrArg (Int.cast : ℤ → ℚ) hsignInt
    have hmQ : (m : ℚ) = (Int.sign m : ℚ) * (m.natAbs : ℚ) := by
      simpa using congrArg (Int.cast : ℤ → ℚ) hmInt
    have hsignInv : ((Int.sign m : ℚ) ^ k)⁻¹ = (Int.sign m : ℚ) ^ k := by
      apply inv_eq_of_mul_eq_one_left
      rw [← mul_pow, ← sq, hsignQ, one_pow]
    rw [hmQ, mul_pow, div_eq_mul_inv, mul_inv, hsignInv, Nat.cast_pow, Int.cast_mul, Int.cast_pow]
    ring
  have htermInt : ∀ k ∈ Finset.range p,
      Rat.IsModIntegral p ((genCentralTrinomial ℤ b c k : ℚ) / (m : ℚ) ^ k) := fun k _hk ↦
    (Rat.isModIntegral_and_dvd_num_of_eq_div
      (pow_ne_zero k (Int.natAbs_ne_zero.mpr hm0)) (hm.pow_left k) (hEq k)).1
  have hsumInt : Rat.IsModIntegral p
      (∑ k ∈ Finset.range p, (genCentralTrinomial ℤ b c k : ℚ) / (m : ℚ) ^ k) :=
    Rat.isModIntegral_sum (Finset.range p) _ htermInt
  rw [Rat.qModEq_iff_zmodOf_eq hsumInt (Rat.isModIntegral_intCast p _),
    Rat.zmodOf_sum (Finset.range p) _ htermInt, Rat.zmodOf_intCast]
  have hmZ0 : (m : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : (p : ℤ) ∣ m := (ZMod.intCast_zmod_eq_zero_iff_dvd m p).mp h0
    have hdvdNat : p ∣ m.natAbs := Int.natCast_dvd.mp hdvd
    exact hp.out.not_dvd_one (hm.gcd_eq_one ▸ Nat.dvd_gcd hdvdNat dvd_rfl)
  have htermZ : ∀ k ∈ Finset.range p,
      Rat.zmodOf p ((genCentralTrinomial ℤ b c k : ℚ) / (m : ℚ) ^ k) =
        genCentralTrinomial (ZMod p) (b : ZMod p) (c : ZMod p) k * (m : ZMod p)⁻¹ ^ k := by
    intro k _hk
    rw [Rat.zmodOf_eq_intCast_mul_inv_of_eq_div
      (pow_ne_zero k (Int.natAbs_ne_zero.mpr hm0)) (hm.pow_left k) (hEq k)]
    have hcastGen : ((genCentralTrinomial ℤ b c k : ℤ) : ZMod p) =
        genCentralTrinomial (ZMod p) (b : ZMod p) (c : ZMod p) k := by
      simp only [genCentralTrinomial_def, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
        Int.cast_pow]
    have hmZ : (m : ZMod p) = (Int.sign m : ZMod p) * (m.natAbs : ZMod p) := by
      simpa using congrArg (Int.cast : ℤ → ZMod p) hmInt
    have hsignZ : (Int.sign m : ZMod p) ^ 2 = 1 := by
      simpa using congrArg (Int.cast : ℤ → ZMod p) hsignInt
    have hmAbsZ0 : (m.natAbs : ZMod p) ≠ 0 := right_ne_zero_of_mul (hmZ ▸ hmZ0)
    have hinv : ((m.natAbs ^ k : ℕ) : ZMod p)⁻¹ * (Int.sign m : ZMod p) ^ k =
        (m : ZMod p)⁻¹ ^ k := by
      rw [inv_pow]
      symm
      apply inv_eq_of_mul_eq_one_left
      have hsignk : (Int.sign m : ZMod p) ^ k * (Int.sign m : ZMod p) ^ k = 1 := by
        rw [← mul_pow, ← sq, hsignZ, one_pow]
      calc ((m.natAbs ^ k : ℕ) : ZMod p)⁻¹ * (Int.sign m : ZMod p) ^ k * (m : ZMod p) ^ k
          = ((m.natAbs : ZMod p) ^ k)⁻¹ * (Int.sign m : ZMod p) ^ k *
              ((Int.sign m : ZMod p) ^ k * (m.natAbs : ZMod p) ^ k) := by
            rw [hmZ, mul_pow, Nat.cast_pow]
        _ = (((m.natAbs : ZMod p) ^ k)⁻¹ * (m.natAbs : ZMod p) ^ k) *
              ((Int.sign m : ZMod p) ^ k * (Int.sign m : ZMod p) ^ k) := by ring
        _ = 1 := by rw [inv_mul_cancel₀ (pow_ne_zero k hmAbsZ0), hsignk, mul_one]
    rw [Int.cast_mul, Int.cast_pow, hcastGen, mul_assoc,
      mul_comm ((Int.sign m : ZMod p) ^ k), hinv]
  rw [Finset.sum_congr rfl htermZ, sum_genCentralTrinomial_zmod hp2 (b : ZMod p) (c : ZMod p)
    (m : ZMod p) hmZ0, legendreSym.eq_pow]
  have hpDiv : p / 2 = (p - 1) / 2 := by
    have hodd := hp.out.eq_two_or_odd.resolve_left hp2
    omega
  rw [hpDiv]
  push_cast
  rfl

private lemma legendreSym_four_mul {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (a : ℤ) :
    legendreSym p (4 * a) = legendreSym p a := by
  have h2 : ((2 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp h0)
    exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.out.ne_one)
  rw [show (4 * a : ℤ) = 2 ^ 2 * a by ring, legendreSym.mul, legendreSym.sq_one' p h2, one_mul]

/-- Sun's congruence `∑ k < p, D_k(z) ≡ (-z | p) (mod p)` for odd primes `p`. -/
theorem sum_centralDelannoyPoly_modEq_legendreSym
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (z : ℤ) :
    ∑ k ∈ Finset.range p, (centralDelannoyPoly ℤ k).eval z ≡ legendreSym p (-z) [ZMOD p] := by
  have h := sum_genCentralTrinomial_div_pow_modEq_legendreSym (p := p) hp
    (2 * z + 1) (z ^ 2 + z) 1 (by simp)
  have harg : (1 - (2 * z + 1)) ^ 2 - 4 * (z ^ 2 + z) = 4 * (-z) := by ring
  rw [harg, legendreSym_four_mul hp] at h
  simp only [Int.cast_one, one_pow, div_one, genCentralTrinomial_eq_centralDelannoyPoly] at h
  rw [← Int.cast_sum, Rat.qModEq_intCast_iff] at h
  exact h

/-- Sun's alternating congruence `∑ k < p, (-1)^k * D_k(z) ≡ (z + 1 | p) (mod p)` for odd
primes `p`. -/
theorem sum_neg_one_pow_mul_centralDelannoyPoly_modEq_legendreSym
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (z : ℤ) :
    ∑ k ∈ Finset.range p, (-1 : ℤ) ^ k * (centralDelannoyPoly ℤ k).eval z ≡
      legendreSym p (z + 1) [ZMOD p] := by
  have h := sum_genCentralTrinomial_div_pow_modEq_legendreSym (p := p) hp
    (2 * z + 1) (z ^ 2 + z) (-1) (by simp)
  have harg : (-1 - (2 * z + 1)) ^ 2 - 4 * (z ^ 2 + z) = 4 * (z + 1) := by ring
  rw [harg, legendreSym_four_mul hp] at h
  have hsum : (∑ k ∈ Finset.range p,
      (genCentralTrinomial ℤ (2 * z + 1) (z ^ 2 + z) k : ℚ) / ((-1 : ℤ) : ℚ) ^ k) =
      ((∑ k ∈ Finset.range p, (-1 : ℤ) ^ k * (centralDelannoyPoly ℤ k).eval z : ℤ) : ℚ) := by
    push_cast
    refine Finset.sum_congr rfl fun k _hk ↦ ?_
    rw [genCentralTrinomial_eq_centralDelannoyPoly]
    have hpow : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by
      rw [← mul_pow]
      norm_num
    have hinv : ((-1 : ℚ) ^ k)⁻¹ = (-1 : ℚ) ^ k :=
      inv_eq_of_mul_eq_one_left hpow
    rw [div_eq_mul_inv, hinv, mul_comm]
  rw [hsum, Rat.qModEq_intCast_iff] at h
  exact h

/-! ### Large Schröder Polynomials and Numbers -/

/-- The `n`-th large Schröder polynomial
`S_n(X) = ∑ k ∈ Finset.range (n + 1), C ((n + k).choose (2 * k) * catalan k) * X ^ k`
in `ℤ[X]`. -/
noncomputable def largeSchroderPoly (n : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C (((n + k).choose (2 * k) * catalan k : ℕ) : ℤ) * Polynomial.X ^ k

/-- Definitional unfolding lemma for `largeSchroderPoly`. -/
theorem largeSchroderPoly_def (n : ℕ) :
    largeSchroderPoly n = ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (((n + k).choose (2 * k) * catalan k : ℕ) : ℤ) * Polynomial.X ^ k :=
  rfl

/-- Explicit coefficient formula for `largeSchroderPoly n`. -/
@[simp, grind =]
theorem coeff_largeSchroderPoly (n k : ℕ) :
    (largeSchroderPoly n).coeff k = (((n + k).choose (2 * k) * catalan k : ℕ) : ℤ) := by
  rw [largeSchroderPoly_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hk
  · rfl
  · have hlt : n + k < 2 * k := by simp only [Finset.mem_range, not_lt] at hk; omega
    simp [Nat.choose_eq_zero_of_lt hlt]

/-- Rational evaluation formula
`S_n(z) = ∑ k ≤ n, C(n, k) * C(n + k, k) / (k + 1) * z^k`
for `(largeSchroderPoly n).map (Int.castRingHom ℚ)` (which coincides with
`(largeSchroderPoly n).eval₂ (Int.castRingHom ℚ) z` by `Polynomial.eval_map`). -/
theorem largeSchroderPoly_eval_rat (n : ℕ) (z : ℚ) :
    ((largeSchroderPoly n).map (Int.castRingHom ℚ)).eval z =
      ∑ k ∈ Finset.range (n + 1),
        ((n.choose k * (n + k).choose k : ℕ) : ℚ) / ((k + 1 : ℕ) : ℚ) * z ^ k := by
  rw [Polynomial.eval_map, largeSchroderPoly_def, Polynomial.eval₂_finsetSum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
  simp only [eq_intCast, Int.cast_natCast]
  have hnat : (k + 1) * ((n + k).choose (2 * k) * catalan k) = n.choose k * (n + k).choose k := by
    have hcm := Nat.choose_mul (n := n + k) (k := 2 * k) (s := k) (by omega)
    rw [show 2 * k - k = k by omega] at hcm
    calc (k + 1) * ((n + k).choose (2 * k) * catalan k)
        = (n + k).choose (2 * k) * ((k + 1) * catalan k) := by ring
      _ = (n + k).choose (2 * k) * (2 * k).choose k := by
          rw [succ_mul_catalan_eq_centralBinom, Nat.centralBinom_eq_two_mul_choose]
      _ = n.choose k * (n + k).choose k := by rw [hcm, Nat.add_sub_cancel, mul_comm]
  have hcast : ((k + 1 : ℕ) : ℚ) * (((n + k).choose (2 * k) * catalan k : ℕ) : ℚ) =
      ((n.choose k * (n + k).choose k : ℕ) : ℚ) := by
    simpa using congrArg (Nat.cast : ℕ → ℚ) hnat
  have hk0 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hdiv : (((n + k).choose (2 * k) * catalan k : ℕ) : ℚ) =
      ((n.choose k * (n + k).choose k : ℕ) : ℚ) / ((k + 1 : ℕ) : ℚ) :=
    (eq_div_iff hk0).mpr (by rw [mul_comm]; exact hcast)
  rw [hdiv]

/-- The `n`-th large Schröder number `S_n = ∑ k ≤ n, C(n + k, 2 * k) * catalan k`. -/
def largeSchroderNumber (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), (n + k).choose (2 * k) * catalan k

/-- Definitional unfolding lemma for `largeSchroderNumber`. -/
theorem largeSchroderNumber_def (n : ℕ) :
    largeSchroderNumber n = ∑ k ∈ Finset.range (n + 1), (n + k).choose (2 * k) * catalan k :=
  rfl

/-- Evaluation of `largeSchroderPoly n` at `1` equals `largeSchroderNumber n`. -/
theorem largeSchroderPoly_eval_one (n : ℕ) :
    (largeSchroderPoly n).eval 1 = (largeSchroderNumber n : ℤ) := by
  rw [largeSchroderPoly_def, largeSchroderNumber_def]
  simp [Polynomial.eval_finsetSum]

private lemma choose_add_two_sub_choose (M K : ℕ) :
    ((M + 2).choose (K + 2) : ℤ) - (M.choose (K + 2) : ℤ) =
      (M.choose K : ℤ) + 2 * (M.choose (K + 1) : ℤ) := by
  have hnat : (M + 2).choose (K + 2) =
      M.choose K + 2 * M.choose (K + 1) + M.choose (K + 2) := by
    rw [Nat.choose_succ_succ (M + 1) (K + 1), Nat.choose_succ_succ M K,
      Nat.choose_succ_succ M (K + 1)]
    ring
  have hcast : ((M + 2).choose (K + 2) : ℤ) =
      (M.choose K : ℤ) + 2 * (M.choose (K + 1) : ℤ) + (M.choose (K + 2) : ℤ) := by
    exact_mod_cast hnat
  linarith

/-- Sun's polynomial difference identity `D_{n+1}(X) - D_{n-1}(X) = 2 * X * (2 * n + 1) * S_n(X)`
for `1 ≤ n`. -/
theorem centralDelannoyPoly_succ_sub_pred {n : ℕ} (hn : 1 ≤ n) :
    centralDelannoyPoly ℤ (n + 1) - centralDelannoyPoly ℤ (n - 1) =
      2 * Polynomial.X * Polynomial.C (2 * (n : ℤ) + 1) * largeSchroderPoly n := by
  ext k
  have hrew : 2 * Polynomial.X * Polynomial.C (2 * (n : ℤ) + 1) * largeSchroderPoly n =
      (Polynomial.C (2 * (2 * (n : ℤ) + 1)) * largeSchroderPoly n) * Polynomial.X := by
    simp only [map_mul, map_add, map_natCast, map_ofNat, map_one]
    ring
  rw [hrew, Polynomial.coeff_sub]
  cases k with
  | zero =>
    simp
  | succ j =>
    rw [Polynomial.coeff_mul_X, Polynomial.coeff_C_mul, coeff_centralDelannoyPoly,
      coeff_centralDelannoyPoly, coeff_largeSchroderPoly]
    by_cases hjn : j ≤ n
    · set M : ℕ := n + j
      set K : ℕ := 2 * j
      have hKM : K ≤ M := by omega
      have hprod1 : (n + 1).choose (j + 1) * (n + 1 + (j + 1)).choose (j + 1) =
          (M + 2).choose (K + 2) * (K + 2).choose (j + 1) := by
        have h1 : n + 1 + (j + 1) = M + 2 := by omega
        have h2 : M + 2 - (j + 1) = n + 1 := by omega
        have h3 : K + 2 - (j + 1) = j + 1 := by omega
        have hmul := Nat.choose_mul (n := M + 2) (k := K + 2) (s := j + 1) (by omega)
        rw [h2, h3] at hmul
        rw [h1, hmul, mul_comm]
      have hprod2 : (n - 1).choose (j + 1) * (n - 1 + (j + 1)).choose (j + 1) =
          M.choose (K + 2) * (K + 2).choose (j + 1) := by
        have h1 : n - 1 + (j + 1) = M := by omega
        have h2 : M - (j + 1) = n - 1 := by omega
        have h3 : K + 2 - (j + 1) = j + 1 := by omega
        have hmul := Nat.choose_mul (n := M) (k := K + 2) (s := j + 1) (by omega)
        rw [h2, h3] at hmul
        rw [h1, hmul, mul_comm]
      have hcat : (K + 2).choose (j + 1) = 2 * (K + 1) * catalan j := by
        have hcb : (j + 1) * (K + 2).choose (j + 1) = (j + 1) * (2 * (K + 1) * catalan j) := by
          have h1 := Nat.succ_mul_centralBinom_succ j
          rw [← succ_mul_catalan_eq_centralBinom j,
            Nat.centralBinom_eq_two_mul_choose (j + 1)] at h1
          rw [show 2 * (j + 1) = K + 2 by omega, show 2 * j + 1 = K + 1 by omega] at h1
          linarith
        exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos j) hcb
      have habs : ((K + 1 : ℕ) : ℤ) * (M.choose (K + 1) : ℤ) =
          ((M - K : ℕ) : ℤ) * (M.choose K : ℤ) := by
        have h := Nat.choose_succ_right_eq M K
        exact_mod_cast (by linarith : (K + 1) * M.choose (K + 1) = (M - K) * M.choose K)
      have hdiff := choose_add_two_sub_choose M K
      have hMN : ((K + 1 : ℕ) : ℤ) + 2 * ((M - K : ℕ) : ℤ) = 2 * (n : ℤ) + 1 := by
        rw [Nat.cast_sub hKM]
        push_cast [M, K]
        ring
      rw [hprod1, hprod2]
      push_cast
      rw [hcat]
      push_cast
      calc (((M + 2).choose (K + 2) : ℤ) * (2 * ((K : ℤ) + 1) * (catalan j : ℤ)) -
              ((M.choose (K + 2) : ℤ) * (2 * ((K : ℤ) + 1) * (catalan j : ℤ))))
          = (((M + 2).choose (K + 2) : ℤ) - (M.choose (K + 2) : ℤ)) *
              (2 * ((K : ℤ) + 1) * (catalan j : ℤ)) := by ring
        _ = ((M.choose K : ℤ) + 2 * (M.choose (K + 1) : ℤ)) *
              (2 * ((K : ℤ) + 1) * (catalan j : ℤ)) := by rw [hdiff]
        _ = 2 * (((K + 1 : ℕ) : ℤ) * (M.choose K : ℤ) +
              2 * (((K + 1 : ℕ) : ℤ) * (M.choose (K + 1) : ℤ))) * (catalan j : ℤ) := by
            push_cast; ring
        _ = 2 * (((K + 1 : ℕ) : ℤ) + 2 * ((M - K : ℕ) : ℤ)) *
              ((M.choose K : ℤ) * (catalan j : ℤ)) := by
            rw [habs]; ring
        _ = 2 * (2 * (n : ℤ) + 1) * ((M.choose K : ℤ) * (catalan j : ℤ)) := by rw [hMN]
    · have h1 : (n + 1).choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have h2 : (n - 1).choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have h3 : (n + j).choose (2 * j) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h1, h2, h3]

/-- Recurrence relation `2 * n * S_n + 3 * D_n = D_{n + 1}` for `1 ≤ n`. -/
theorem two_mul_mul_largeSchroderNumber {n : ℕ} (hn : 1 ≤ n) :
    2 * n * largeSchroderNumber n + 3 * Nat.centralDelannoyNumber n =
      Nat.centralDelannoyNumber (n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hpoly := congrArg (Polynomial.eval (1 : ℤ))
    (centralDelannoyPoly_succ_sub_pred (n := m + 1) (by omega))
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
    Polynomial.eval_C, centralDelannoyPoly_eval_one, largeSchroderPoly_eval_one,
    Nat.add_sub_cancel] at hpoly
  have hcomtet : ((m + 2 : ℕ) : ℤ) * (Nat.centralDelannoyNumber (m + 2) : ℤ) +
      ((m + 1 : ℕ) : ℤ) * (Nat.centralDelannoyNumber m : ℤ) =
      3 * (2 * (m : ℤ) + 3) * (Nat.centralDelannoyNumber (m + 1) : ℤ) := by
    have hrec := centralDelannoyPoly_eval_recurrence (R := ℤ) m 1
    simp only [centralDelannoyPoly_eval_one] at hrec
    push_cast
    linear_combination hrec
  have hfac : (2 * (m : ℤ) + 3) * (Nat.centralDelannoyNumber (m + 2) : ℤ) =
      (2 * (m : ℤ) + 3) *
        (2 * ((m + 1 : ℕ) : ℤ) * (largeSchroderNumber (m + 1) : ℤ) +
          3 * (Nat.centralDelannoyNumber (m + 1) : ℤ)) := by
    push_cast at hpoly hcomtet ⊢
    linear_combination hcomtet + ((m : ℤ) + 1) * hpoly
  have h2m3 : (2 * (m : ℤ) + 3) ≠ 0 := by omega
  have hZ := mul_left_cancel₀ h2m3 hfac
  exact_mod_cast hZ.symm

/-- Binomial sum formula
`S_n = (2 / n) * ∑ k < n, C(n, k) * C(n, k + 1) * 2^k` for `1 ≤ n`. -/
theorem largeSchroderNumber_eq_sum_choose {n : ℕ} (hn : 1 ≤ n) :
    (largeSchroderNumber n : ℚ) =
      (2 / (n : ℚ)) * ∑ k ∈ Finset.range n, ((n.choose k * n.choose (k + 1) : ℕ) : ℚ) * 2 ^ k := by
  let a : ℕ → ℕ := fun k ↦ n.choose k
  let b : ℕ → ℕ := fun k ↦ if k = 0 then 0 else n.choose (k - 1)
  have hpas : ∀ k, (n + 1).choose k ^ 2 * 2 ^ k =
      a k ^ 2 * 2 ^ k + b k ^ 2 * 2 ^ k + 2 * a k * b k * 2 ^ k := by
    intro k
    have hch : (n + 1).choose k = a k + b k := by
      cases k with
      | zero => simp [a, b]
      | succ j =>
        simp only [a, b, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.choose_succ_succ]
        ring
    rw [hch]
    ring
  have hDn1 : Nat.centralDelannoyNumber (n + 1) =
      (∑ k ∈ Finset.range (n + 2), a k ^ 2 * 2 ^ k) +
      (∑ k ∈ Finset.range (n + 2), b k ^ 2 * 2 ^ k) +
      (∑ k ∈ Finset.range (n + 2), 2 * a k * b k * 2 ^ k) := by
    rw [centralDelannoyNumber_eq_sum_sq (n + 1), Finset.sum_congr rfl fun k _hk ↦ hpas k,
      Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hsumA : ∑ k ∈ Finset.range (n + 2), a k ^ 2 * 2 ^ k = Nat.centralDelannoyNumber n := by
    rw [Finset.sum_range_succ, centralDelannoyNumber_eq_sum_sq n]
    simp [a]
  have hsumB : ∑ k ∈ Finset.range (n + 2), b k ^ 2 * 2 ^ k =
      2 * Nat.centralDelannoyNumber n := by
    rw [Finset.sum_range_succ' _ (n + 1), centralDelannoyNumber_eq_sum_sq n, Finset.mul_sum]
    simp only [b, ↓reduceIte, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero,
      Nat.succ_ne_zero, Nat.add_sub_cancel, pow_succ']
    refine Finset.sum_congr rfl fun j _hj ↦ ?_
    ring
  have hsumAB : ∑ k ∈ Finset.range (n + 2), 2 * a k * b k * 2 ^ k =
      4 * ∑ k ∈ Finset.range n, n.choose k * n.choose (k + 1) * 2 ^ k := by
    rw [Finset.sum_range_succ' _ (n + 1)]
    simp only [b, ↓reduceIte, mul_zero, zero_mul, add_zero, Nat.succ_ne_zero,
      Nat.add_sub_cancel]
    rw [Finset.sum_range_succ _ n, Finset.mul_sum]
    have hlast : 2 * a (n + 1) * n.choose n * 2 ^ (n + 1) = 0 := by
      simp [a]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun k _hk ↦ ?_
    simp only [a, pow_succ']
    ring
  rw [hsumA, hsumB, hsumAB] at hDn1
  have hnat : 2 * n * largeSchroderNumber n =
      4 * ∑ k ∈ Finset.range n, n.choose k * n.choose (k + 1) * 2 ^ k := by
    have hrec := two_mul_mul_largeSchroderNumber hn
    omega
  have hcast : (2 : ℚ) * (n : ℚ) * (largeSchroderNumber n : ℚ) =
      4 * ∑ k ∈ Finset.range n, ((n.choose k * n.choose (k + 1) : ℕ) : ℚ) * 2 ^ k := by
    exact_mod_cast hnat
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]
  linarith

end Papers.arxiv_2505_05728

end
