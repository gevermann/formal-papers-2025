module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mayank Manjrekar, "On Automating Proofs of
   Multiplier Adder Trees using the RTL Books", arXiv:2507.19010,
   https://arxiv.org/abs/2507.19010v1, DOI: https://doi.org/10.4204/EPTCS.423.5. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.Bitwise

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring

/-!
# RTL Bit-Vector Primitives and the 3:2 Compressor Identity

This module formalizes under standard Lean axioms the integer bit-vector primitives from the ACL2
RTL library and the fundamental 3:2 compressor (full-adder) identity underlying the verified clause
processor `ctv-cp` of Mayank Manjrekar, *On Automating Proofs of Multiplier Adder Trees using the
RTL Books* (`arXiv:2507.19010v1`, EPTCS 423, 2025, pp. 51–55).

All operations are defined directly on arbitrary two's-complement integers `ℤ` (matching ACL2's
`integerp` semantics for `bitn`, `bits`, `setbits`, `ash`, `logxor`, `logand`, and `logior`).

## Main declarations

* `Papers.arxiv_2507_19010.bitn`: extracts bit `n` of an integer `x : ℤ` as an integer in
  `{0, 1}`, together with bitwise homomorphism lemmas (`bitn_xor`, `bitn_land`, `bitn_lor`) and
  shift lemmas (`bitn_shiftLeft_nat`, `bitn_shiftRight_nat`, `bitn_shiftLeft_int`).
* `Papers.arxiv_2507_19010.eq_of_testBit_eq`,
  `Papers.arxiv_2507_19010.shiftRight_eq_ediv_two_pow`,
  `Papers.arxiv_2507_19010.shiftLeft_nat_eq_mul_pow`,
  `Papers.arxiv_2507_19010.shiftLeft_int_of_nonneg`,
  `Papers.arxiv_2507_19010.shiftLeft_int_of_neg`,
  `Papers.arxiv_2507_19010.testBit_shiftLeft_nat`, and
  `Papers.arxiv_2507_19010.testBit_shiftRight_nat`: extensionality, arithmetic, and bit-level
  characterizations of integer shifts.
* `Papers.arxiv_2507_19010.bits`: extracts the unsigned bit-slice `x[i:j]` as a non-negative
  integer in `[0, 2 ^ (i - j + 1))`, with binary expansion `sum_range_bitn_mul_two_pow` and modular
  addition compatibility `bits_add_eq_bits_sum_bits`.
* `Papers.arxiv_2507_19010.setbits`: updates bit-slice `[i:j]` of a `w`-bit integer `x` with the
  low `i - j + 1` bits of `y`, with bit-level characterization `testBit_setbits`, `bitn_setbits`,
  and zero-base specialization `setbits_zero_eq_bits`.
* `Papers.arxiv_2507_19010.compressorSum` and `Papers.arxiv_2507_19010.compressorCarry`: the
  bitwise sum `x ⊕ y ⊕ z` and carry `(x ∧ y) ∨ (x ∧ z) ∨ (y ∧ z)` of a 3:2 compressor.
* `Papers.arxiv_2507_19010.add3_eq`, `Papers.arxiv_2507_19010.add3_shift_eq`,
  `Papers.arxiv_2507_19010.add3_bits_modEq`, and `Papers.arxiv_2507_19010.add3_bitn_eq`: the
  exact integer, shifted, bit-sliced, and single-bit forms of the Add-3 identity.

## Source correspondence

* Section 1–2 RTL primitives (`bitn`, `bits`, `setbits`, `ash`, `logxor`, `logand`, `logior`):
  `bitn`, `bits`, `setbits`, `shiftRight_eq_ediv_two_pow`, `shiftLeft_nat_eq_mul_pow`,
  `sum_range_bitn_mul_two_pow`, `setbits_zero_eq_bits`.
* Section 2, Add-3: `compressorSum`, `compressorCarry`, `add3_eq`,
  `add3_shift_eq`, `add3_shift_step`, `add3_bits_modEq`, `add3_bitn_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_19010

/-! ### Extensionality and arithmetic shift characterizations on `ℤ` -/

/-- Two integers are equal when all of their two's-complement bits agree. -/
theorem eq_of_testBit_eq {x y : ℤ} (h : ∀ n : ℕ, x.testBit n = y.testBit n) : x = y := by
  rcases x with m | m <;> rcases y with n | n
  · exact congrArg Int.ofNat (Nat.eq_of_testBit_eq h)
  · exfalso
    let k := m + n + 1
    have hm : m < 2 ^ k := lt_of_le_of_lt (by omega) k.lt_two_pow_self
    have hn : n < 2 ^ k := lt_of_le_of_lt (by omega) k.lt_two_pow_self
    have hk := h k
    simp [Int.testBit, Nat.testBit_eq_false_of_lt hm, Nat.testBit_eq_false_of_lt hn] at hk
  · exfalso
    let k := m + n + 1
    have hm : m < 2 ^ k := lt_of_le_of_lt (by omega) k.lt_two_pow_self
    have hn : n < 2 ^ k := lt_of_le_of_lt (by omega) k.lt_two_pow_self
    have hk := h k
    simp [Int.testBit, Nat.testBit_eq_false_of_lt hm, Nat.testBit_eq_false_of_lt hn] at hk
  · exact congrArg Int.negSucc (Nat.eq_of_testBit_eq fun k ↦ Bool.not_inj (h k))

/-- Right-shifting an integer `x` by `j` bit positions equals Euclidean floor division by `2 ^ j`.
-/
theorem shiftRight_eq_ediv_two_pow (x : ℤ) (j : ℕ) : x >>> j = x / (2 ^ j : ℤ) := by
  simpa using Int.shiftRight_eq_div_pow x j

/-- Left-shifting an integer `x` by `j` bit positions equals multiplication by `2 ^ j`. -/
theorem shiftLeft_nat_eq_mul_pow (x : ℤ) (j : ℕ) : x <<< j = x * (2 ^ j : ℤ) :=
  Int.shiftLeft_eq x j

/-- Arithmetic shift `x <<< s` for a non-negative integer shift `s : ℤ` agrees with natural-number
left shift by `s.toNat`. -/
theorem shiftLeft_int_of_nonneg (x s : ℤ) (hs : 0 ≤ s) : x <<< s = x <<< s.toNat := by
  conv_lhs => rw [← Int.toNat_of_nonneg hs]
  exact Int.shiftLeft_natCast_right x s.toNat

/-- Arithmetic shift `x <<< s` for a negative integer shift `s : ℤ` agrees with natural-number
right shift by `(-s).toNat`. -/
theorem shiftLeft_int_of_neg (x s : ℤ) (hs : s < 0) : x <<< s = x >>> (-s).toNat := by
  have hns : (↑(-s).toNat : ℤ) = -s := Int.toNat_of_nonneg (by omega)
  have hs_eq : s = -(↑(-s).toNat : ℤ) := by omega
  conv_lhs => rw [hs_eq]
  rw [Int.shiftLeft_neg, Int.shiftRight_natCast_right]

/-- Two's-complement bit `n` of `x <<< s` vanishes below `s` and shifts indices by `s` at or above
`s`. -/
theorem testBit_shiftLeft_nat (x : ℤ) (s n : ℕ) :
    (x <<< s).testBit n = if s ≤ n then x.testBit (n - s) else false := by
  induction s generalizing n with
  | zero => simp
  | succ s ih =>
    have hbit : x <<< (s + 1) = Int.bit false (x <<< s) := by
      rw [Int.shiftLeft_succ', Int.bit_val]
      simp
    rw [hbit]
    cases n with
    | zero => simp
    | succ m =>
      rw [Int.testBit_bit_succ, ih m]
      by_cases h : s ≤ m
      · have h' : s + 1 ≤ m + 1 := by omega
        simp [h, h']
      · have h' : ¬ s + 1 ≤ m + 1 := by omega
        simp [h, h']

/-- Two's-complement bit `n` of `x >>> s` is bit `s + n` of `x`. -/
theorem testBit_shiftRight_nat (x : ℤ) (s n : ℕ) :
    (x >>> s).testBit n = x.testBit (s + n) := by
  rcases x with m | m
  · exact Nat.testBit_shiftRight m
  · simp only [Int.negSucc_shiftRight, Int.testBit, Nat.testBit_shiftRight]

/-! ### Single-bit extraction `bitn` -/

/-- Extract bit `n` of integer `x` as an integer in `{0, 1}` using two's-complement bit addressing,
matching the RTL library primitive `bitn`. -/
def bitn (x : ℤ) (n : ℕ) : ℤ :=
  if x.testBit n then 1 else 0

/-- Definitional unfolding of `bitn`. -/
theorem bitn_def (x : ℤ) (n : ℕ) : bitn x n = if x.testBit n then 1 else 0 :=
  rfl

/-- Every extracted bit `bitn x n` is either `0` or `1`. -/
theorem bitn_zero_or_one (x : ℤ) (n : ℕ) : bitn x n = 0 ∨ bitn x n = 1 := by
  rw [bitn_def]
  split_ifs <;> simp

/-- Every extracted bit `bitn x n` is non-negative. -/
theorem bitn_nonneg (x : ℤ) (n : ℕ) : 0 ≤ bitn x n := by
  rw [bitn_def]
  split_ifs <;> omega

/-- Every extracted bit `bitn x n` is at most `1`. -/
theorem bitn_le_one (x : ℤ) (n : ℕ) : bitn x n ≤ 1 := by
  rw [bitn_def]
  split_ifs <;> omega

@[simp, grind =]
theorem bitn_zero (n : ℕ) : bitn 0 n = 0 := by
  simp [bitn, Int.testBit]

theorem bitn_eq_one_iff (x : ℤ) (n : ℕ) : bitn x n = 1 ↔ x.testBit n = true := by
  rw [bitn_def]
  split_ifs with h <;> simp [h]

theorem bitn_eq_zero_iff (x : ℤ) (n : ℕ) : bitn x n = 0 ↔ x.testBit n = false := by
  rw [bitn_def]
  split_ifs with h <;> simp [h]

/-- Two integers are equal when all of their `bitn` values agree. -/
theorem eq_of_bitn_eq {x y : ℤ} (h : ∀ n : ℕ, bitn x n = bitn y n) : x = y := by
  refine eq_of_testBit_eq fun n ↦ ?_
  have hn := h n
  rw [bitn_def, bitn_def] at hn
  cases hx : x.testBit n <;> cases hy : y.testBit n <;> simp [hx, hy] at hn ⊢

@[simp, grind =]
theorem bitn_bitn_zero (x : ℤ) (k : ℕ) : bitn (bitn x k) 0 = bitn x k := by
  rcases bitn_zero_or_one x k with h | h <;> rw [h] <;> decide

/-- Bit extraction commutes with integer bitwise exclusive-or. -/
theorem bitn_xor (x y : ℤ) (n : ℕ) : bitn (Int.xor x y) n = Int.xor (bitn x n) (bitn y n) := by
  rw [bitn_def, bitn_def, bitn_def, Int.testBit_lxor]
  cases x.testBit n <;> cases y.testBit n <;> decide

/-- Bit extraction commutes with integer bitwise conjunction. -/
theorem bitn_land (x y : ℤ) (n : ℕ) : bitn (Int.land x y) n = Int.land (bitn x n) (bitn y n) := by
  rw [bitn_def, bitn_def, bitn_def, Int.testBit_land]
  cases x.testBit n <;> cases y.testBit n <;> decide

/-- Bit extraction commutes with integer bitwise disjunction. -/
theorem bitn_lor (x y : ℤ) (n : ℕ) : bitn (Int.lor x y) n = Int.lor (bitn x n) (bitn y n) := by
  rw [bitn_def, bitn_def, bitn_def, Int.testBit_lor]
  cases x.testBit n <;> cases y.testBit n <;> decide

/-- Extracting bit `n` after left-shifting `x` by `s : ℕ` yields `bitn x (n - s)` for `s ≤ n` and
`0` otherwise. -/
theorem bitn_shiftLeft_nat (x : ℤ) (s n : ℕ) :
    bitn (x <<< s) n = if s ≤ n then bitn x (n - s) else 0 := by
  rw [bitn_def, testBit_shiftLeft_nat]
  by_cases h : s ≤ n
  · simp only [h, ite_true]
    rfl
  · simp only [h, ite_false, Bool.false_eq_true]

/-- Extracting bit `n` after right-shifting `x` by `s : ℕ` yields `bitn x (s + n)`. -/
theorem bitn_shiftRight_nat (x : ℤ) (s n : ℕ) :
    bitn (x >>> s) n = bitn x (s + n) := by
  rw [bitn_def, bitn_def, testBit_shiftRight_nat]

/-- Extracting bit `n` of an arithmetic shift `x <<< s` for `s : ℤ` splits cleanly into left shift
when `0 ≤ s` and right shift when `s < 0`. -/
theorem bitn_shiftLeft_int (x s : ℤ) (n : ℕ) :
    bitn (x <<< s) n =
      if 0 ≤ s then
        if s.toNat ≤ n then bitn x (n - s.toNat) else 0
      else
        bitn x ((-s).toNat + n) := by
  by_cases hs : 0 ≤ s
  · rw [shiftLeft_int_of_nonneg x s hs, bitn_shiftLeft_nat]
    simp only [hs, ite_true]
  · rw [shiftLeft_int_of_neg x s (by omega), bitn_shiftRight_nat]
    simp only [hs, ite_false]

/-! ### Unsigned bit-slice extraction `bits` -/

private lemma two_pow_pos_int (w : ℕ) : (0 : ℤ) < 2 ^ w :=
  pow_pos (by decide : (0 : ℤ) < 2) w

private lemma bit_emod_two_pow_succ (b : Bool) (y : ℤ) (w : ℕ) :
    (Int.bit b y) % (2 ^ (w + 1) : ℤ) = Int.bit b (y % (2 ^ w : ℤ)) := by
  have hw : (0 : ℤ) < 2 ^ w := two_pow_pos_int w
  have h0 : 0 ≤ y % (2 ^ w : ℤ) := Int.emod_nonneg y (ne_of_gt hw)
  have hlt : y % (2 ^ w : ℤ) < 2 ^ w := Int.emod_lt_of_pos y hw
  have hy : y = 2 ^ w * (y / 2 ^ w) + y % 2 ^ w := (Int.mul_ediv_add_emod y (2 ^ w)).symm
  have hdecomp :
      Int.bit b y = (2 * (y % 2 ^ w) + cond b 1 0) + (y / 2 ^ w) * 2 ^ (w + 1) := by
    rw [Int.bit_val]
    conv_lhs => rw [hy]
    rw [pow_succ]
    ring
  rw [hdecomp, Int.add_mul_emod_self_right, Int.bit_val]
  cases b
  · change (2 * (y % 2 ^ w) + 0) % 2 ^ (w + 1) = 2 * (y % 2 ^ w) + 0
    refine Int.emod_eq_of_lt (by omega) ?_
    rw [pow_succ']
    omega
  · change (2 * (y % 2 ^ w) + 1) % 2 ^ (w + 1) = 2 * (y % 2 ^ w) + 1
    refine Int.emod_eq_of_lt (by omega) ?_
    rw [pow_succ']
    omega

private lemma testBit_emod_two_pow (x : ℤ) (w k : ℕ) :
    (x % (2 ^ w : ℤ)).testBit k = if k < w then x.testBit k else false := by
  induction w generalizing x k with
  | zero =>
    have hz : x % (2 ^ 0 : ℤ) = 0 := by simp
    rw [hz]
    simp [Int.testBit]
  | succ w ih =>
    conv_lhs => rw [← Int.bit_decomp x]
    rw [bit_emod_two_pow_succ]
    cases k with
    | zero =>
      rw [Int.testBit_bit_zero]
      conv_rhs => rw [← Int.bit_decomp x]
      simp
    | succ m =>
      rw [Int.testBit_bit_succ, ih]
      conv_rhs => rw [← Int.bit_decomp x]
      rw [Int.testBit_bit_succ]
      by_cases hm : m < w
      · have hm' : m + 1 < w + 1 := by omega
        simp [hm, hm']
      · have hm' : ¬ m + 1 < w + 1 := by omega
        simp [hm, hm']

/-- Extract the unsigned bit-slice `x[i:j]` of integer `x` as an integer in `[0, 2 ^ (i - j + 1))`
when `j ≤ i`, and `0` when `i < j`, matching the RTL library function `bits`. -/
def bits (x : ℤ) (i j : ℕ) : ℤ :=
  if j ≤ i then (x >>> j) % (2 ^ (i - j + 1) : ℤ) else 0

/-- Definitional unfolding of `bits`. -/
theorem bits_def (x : ℤ) (i j : ℕ) :
    bits x i j = if j ≤ i then (x >>> j) % (2 ^ (i - j + 1) : ℤ) else 0 :=
  rfl

@[simp, grind =]
theorem bits_zero (i j : ℕ) : bits 0 i j = 0 := by
  simp [bits]

/-- Every extracted bit-slice `bits x i j` is non-negative. -/
theorem bits_nonneg (x : ℤ) (i j : ℕ) : 0 ≤ bits x i j := by
  rw [bits_def]
  split_ifs with h
  · exact Int.emod_nonneg _ (ne_of_gt (two_pow_pos_int _))
  · exact le_rfl

/-- Every extracted bit-slice `bits x i j` is strictly bounded by `2 ^ (i - j + 1)`. -/
theorem bits_lt (x : ℤ) (i j : ℕ) : bits x i j < (2 ^ (i - j + 1) : ℤ) := by
  rw [bits_def]
  split_ifs with h
  · exact Int.emod_lt_of_pos _ (two_pow_pos_int _)
  · exact two_pow_pos_int _

/-- Extracting the low `w` bits `bits x (w - 1) 0` for `0 < w` equals `x % 2 ^ w`. -/
theorem bits_eq_emod (x : ℤ) {w : ℕ} (hw : 0 < w) :
    bits x (w - 1) 0 = x % (2 ^ w : ℤ) := by
  have hw1 : w - 1 - 0 + 1 = w := by omega
  rw [bits_def, ite_eq_left_iff.mpr fun h ↦ (h (Nat.zero_le _)).elim, Int.shiftRight_zero, hw1]

/-- Bit `k` of `bits x i j` equals bit `j + k` of `x` within width `i - j + 1` when `j ≤ i`, and
`false` otherwise. -/
theorem testBit_bits (x : ℤ) (i j k : ℕ) :
    (bits x i j).testBit k = if j ≤ i ∧ k ≤ i - j then x.testBit (j + k) else false := by
  rw [bits_def]
  by_cases hj : j ≤ i
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hj).elim, testBit_emod_two_pow, testBit_shiftRight_nat]
    by_cases hk : k < i - j + 1
    · have hcond : j ≤ i ∧ k ≤ i - j := by omega
      rw [ite_eq_left_iff.mpr fun h ↦ (h hk).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hcond).elim]
    · have hcond : ¬ (j ≤ i ∧ k ≤ i - j) := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ (hk h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hcond h).elim]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hj h).elim]
    have hcond : ¬ (j ≤ i ∧ k ≤ i - j) := fun hc ↦ hj hc.1
    rw [ite_eq_right_iff.mpr fun h ↦ (hcond h).elim]
    simp [Int.testBit]

/-- Single-bit extraction from `bits x i j` shifts the bit index by `j` inside `[0, i - j]` and
vanishes outside. -/
theorem bitn_bits (x : ℤ) (i j k : ℕ) :
    bitn (bits x i j) k = if j ≤ i ∧ k ≤ i - j then bitn x (j + k) else 0 := by
  rw [bitn_def, testBit_bits]
  by_cases h : j ≤ i ∧ k ≤ i - j
  · rw [ite_eq_left_iff.mpr fun hc ↦ (hc h).elim,
      ite_eq_left_iff.mpr fun hc ↦ (hc h).elim]
    rfl
  · rw [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim,
      ite_eq_right_iff.mpr fun hc ↦ (h hc).elim]
    simp

/-- Single-bit extraction from the low `w`-bit slice `bits x (w - 1) 0` for `0 < w`. -/
theorem bitn_bits_zero (x : ℤ) {w : ℕ} (hw : 0 < w) (k : ℕ) :
    bitn (bits x (w - 1) 0) k = if k < w then bitn x k else 0 := by
  rw [bitn_bits]
  by_cases hk : k < w
  · have hcond : 0 ≤ w - 1 ∧ k ≤ w - 1 - 0 := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ (h hcond).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hk).elim, Nat.zero_add]
  · have hcond : ¬ (0 ≤ w - 1 ∧ k ≤ w - 1 - 0) := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ (hcond h).elim,
      ite_eq_right_iff.mpr fun h ↦ (hk h).elim]

/-- Binary expansion of `x % 2 ^ w` as the weighted sum of `bitn x k * 2 ^ k` over `k < w`. -/
theorem sum_range_bitn_mul_two_pow (x : ℤ) (w : ℕ) :
    ∑ k ∈ Finset.range w, bitn x k * (2 ^ k : ℤ) = x % (2 ^ w : ℤ) := by
  induction w generalizing x with
  | zero => simp
  | succ w ih =>
    conv_lhs =>
      arg 2
      ext k
      rw [← Int.bit_decomp x]
    rw [Finset.sum_range_succ']
    have hsum :
        (∑ k ∈ Finset.range w, bitn (Int.bit x.bodd x.div2) (k + 1) * (2 ^ (k + 1) : ℤ)) =
          2 * ∑ k ∈ Finset.range w, bitn x.div2 k * (2 ^ k : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hbk : bitn (Int.bit x.bodd x.div2) (k + 1) = bitn x.div2 k := by
        rw [bitn_def, bitn_def, Int.testBit_bit_succ]
      rw [hbk, pow_succ]
      ring
    have hb0 : bitn (Int.bit x.bodd x.div2) 0 * (2 ^ 0 : ℤ) = cond x.bodd 1 0 := by
      rw [bitn_def, Int.testBit_bit_zero]
      cases x.bodd <;> rfl
    rw [hsum, hb0, ih x.div2, ← Int.bit_val, ← bit_emod_two_pow_succ, Int.bit_decomp]

/-- Binary expansion of the low `w`-bit slice `bits x (w - 1) 0` into shifted single-bit terms. -/
theorem sum_range_bitn_shiftLeft_eq_bits (x : ℤ) {w : ℕ} (hw : 0 < w) :
    ∑ k ∈ Finset.range w, (bitn x k <<< k) = bits x (w - 1) 0 := by
  rw [bits_eq_emod x hw, ← sum_range_bitn_mul_two_pow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact shiftLeft_nat_eq_mul_pow (bitn x k) k

/-- Modular addition compatibility for `w`-bit slices: `bits (a + b) (w - 1) 0` depends only on the
low `w`-bit slices of `a` and `b`. -/
theorem bits_add_eq_bits_sum_bits (a b : ℤ) {w : ℕ} (hw : 0 < w) :
    bits (a + b) (w - 1) 0 = bits (bits a (w - 1) 0 + bits b (w - 1) 0) (w - 1) 0 := by
  rw [bits_eq_emod _ hw, bits_eq_emod _ hw, bits_eq_emod _ hw, bits_eq_emod _ hw, Int.add_emod]

/-! ### Bit-slice update `setbits` -/

/-- Replace bit-slice `[i:j]` of the low `w` bits of integer `x` with the low `i - j + 1` bits of
integer `y`, matching the RTL library function `setbits`. -/
def setbits (x : ℤ) (w i j : ℕ) (y : ℤ) : ℤ :=
  if j ≤ i ∧ i < w then
    let hiPart := (bits x (w - 1) (i + 1)) <<< (i + 1)
    let midPart := (bits y (i - j) 0) <<< j
    let loPart := if 0 < j then bits x (j - 1) 0 else 0
    Int.lor hiPart (Int.lor midPart loPart)
  else
    if 0 < w then bits x (w - 1) 0 else 0

/-- Definitional unfolding of `setbits`. -/
theorem setbits_def (x : ℤ) (w i j : ℕ) (y : ℤ) :
    setbits x w i j y =
      if j ≤ i ∧ i < w then
        let hiPart := (bits x (w - 1) (i + 1)) <<< (i + 1)
        let midPart := (bits y (i - j) 0) <<< j
        let loPart := if 0 < j then bits x (j - 1) 0 else 0
        Int.lor hiPart (Int.lor midPart loPart)
      else
        if 0 < w then bits x (w - 1) 0 else 0 :=
  rfl

/-- Bit-level characterization of `setbits x w i j y` when `j ≤ i` and `i < w`: bits in `[j, i]`
come from `y` shifted by `j`, remaining bits below `w` come from `x`, and bits at or above `w`
are `false`. -/
theorem testBit_setbits (x : ℤ) {w i j : ℕ} (hj : j ≤ i) (hi : i < w) (y : ℤ) (k : ℕ) :
    (setbits x w i j y).testBit k =
      if k < w then
        if j ≤ k ∧ k ≤ i then y.testBit (k - j) else x.testBit k
      else
        false := by
  have hcond : j ≤ i ∧ i < w := ⟨hj, hi⟩
  rw [setbits_def, ite_eq_left_iff.mpr fun h ↦ (h hcond).elim]
  dsimp only
  rw [Int.testBit_lor, Int.testBit_lor, testBit_shiftLeft_nat, testBit_shiftLeft_nat]
  have hhi :
      (if i + 1 ≤ k then (bits x (w - 1) (i + 1)).testBit (k - (i + 1)) else false) =
        if i < k ∧ k < w then x.testBit k else false := by
    by_cases hik : i + 1 ≤ k
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hik).elim, testBit_bits]
      by_cases hkw : k < w
      · have hc1 : i + 1 ≤ w - 1 ∧ k - (i + 1) ≤ w - 1 - (i + 1) := by omega
        have hc2 : i < k ∧ k < w := by omega
        have hidx : i + 1 + (k - (i + 1)) = k := by omega
        rw [ite_eq_left_iff.mpr fun h ↦ (h hc1).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hc2).elim, hidx]
      · have hc1 : ¬ (i + 1 ≤ w - 1 ∧ k - (i + 1) ≤ w - 1 - (i + 1)) := by omega
        have hc2 : ¬ (i < k ∧ k < w) := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ (hc1 h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hc2 h).elim]
    · have hc2 : ¬ (i < k ∧ k < w) := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ (hik h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hc2 h).elim]
  have hmid :
      (if j ≤ k then (bits y (i - j) 0).testBit (k - j) else false) =
        if j ≤ k ∧ k ≤ i then y.testBit (k - j) else false := by
    by_cases hjk : j ≤ k
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hjk).elim, testBit_bits]
      by_cases hki : k ≤ i
      · have hc1 : 0 ≤ i - j ∧ k - j ≤ i - j - 0 := by omega
        have hc2 : j ≤ k ∧ k ≤ i := ⟨hjk, hki⟩
        rw [ite_eq_left_iff.mpr fun h ↦ (h hc1).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hc2).elim, Nat.zero_add]
      · have hc1 : ¬ (0 ≤ i - j ∧ k - j ≤ i - j - 0) := by omega
        have hc2 : ¬ (j ≤ k ∧ k ≤ i) := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ (hc1 h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hc2 h).elim]
    · have hc2 : ¬ (j ≤ k ∧ k ≤ i) := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ (hjk h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hc2 h).elim]
  have hlo :
      (if 0 < j then bits x (j - 1) 0 else 0).testBit k =
        if k < j then x.testBit k else false := by
    by_cases hj0 : 0 < j
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hj0).elim, testBit_bits]
      by_cases hkj : k < j
      · have hc1 : 0 ≤ j - 1 ∧ k ≤ j - 1 - 0 := by omega
        rw [ite_eq_left_iff.mpr fun h ↦ (h hc1).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hkj).elim, Nat.zero_add]
      · have hc1 : ¬ (0 ≤ j - 1 ∧ k ≤ j - 1 - 0) := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ (hc1 h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hkj h).elim]
    · have hkj : ¬ k < j := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ (hj0 h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hkj h).elim]
      simp [Int.testBit]
  rw [hhi, hmid, hlo]
  by_cases hkw : k < w
  · by_cases hjk : j ≤ k
    · by_cases hki : k ≤ i
      · have h1 : ¬ (i < k ∧ k < w) := by omega
        have h2 : j ≤ k ∧ k ≤ i := ⟨hjk, hki⟩
        have h3 : ¬ k < j := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
          ite_eq_left_iff.mpr fun h ↦ (h h2).elim,
          ite_eq_right_iff.mpr fun h ↦ (h3 h).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hkw).elim,
          ite_eq_left_iff.mpr fun h ↦ (h h2).elim]
        simp
      · have h1 : i < k ∧ k < w := by omega
        have h2 : ¬ (j ≤ k ∧ k ≤ i) := by omega
        have h3 : ¬ k < j := by omega
        rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim,
          ite_eq_right_iff.mpr fun h ↦ (h2 h).elim,
          ite_eq_right_iff.mpr fun h ↦ (h3 h).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hkw).elim,
          ite_eq_right_iff.mpr fun h ↦ (h2 h).elim]
        simp
    · have h1 : ¬ (i < k ∧ k < w) := by omega
      have h2 : ¬ (j ≤ k ∧ k ≤ i) := by omega
      have h3 : k < j := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
        ite_eq_right_iff.mpr fun h ↦ (h2 h).elim,
        ite_eq_left_iff.mpr fun h ↦ (h h3).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hkw).elim,
        ite_eq_right_iff.mpr fun h ↦ (h2 h).elim]
      simp
  · have h1 : ¬ (i < k ∧ k < w) := by omega
    have h2 : ¬ (j ≤ k ∧ k ≤ i) := by omega
    have h3 : ¬ k < j := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
      ite_eq_right_iff.mpr fun h ↦ (h2 h).elim,
      ite_eq_right_iff.mpr fun h ↦ (h3 h).elim,
      ite_eq_right_iff.mpr fun h ↦ (hkw h).elim]
    rfl

/-- Single-bit characterization of `setbits x w i j y` when `j ≤ i` and `i < w`. -/
theorem bitn_setbits (x : ℤ) {w i j : ℕ} (hj : j ≤ i) (hi : i < w) (y : ℤ) (k : ℕ) :
    bitn (setbits x w i j y) k =
      if k < w then
        if j ≤ k ∧ k ≤ i then bitn y (k - j) else bitn x k
      else
        0 := by
  rw [bitn_def, testBit_setbits x hj hi y k]
  by_cases hkw : k < w
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hkw).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hkw).elim]
    by_cases hmid : j ≤ k ∧ k ≤ i
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hmid).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hmid).elim]
      rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ (hmid h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hmid h).elim]
      rfl
  · rw [ite_eq_right_iff.mpr fun h ↦ (hkw h).elim,
      ite_eq_right_iff.mpr fun h ↦ (hkw h).elim]
    simp

/-- Writing the full `w`-bit range `[w - 1 : 0]` into `0` equals `bits y (w - 1) 0`. -/
theorem setbits_zero_eq_bits (y : ℤ) {w : ℕ} (hw : 0 < w) :
    setbits 0 w (w - 1) 0 y = bits y (w - 1) 0 := by
  have hj : 0 ≤ w - 1 := Nat.zero_le _
  have hi : w - 1 < w := Nat.sub_lt hw Nat.one_pos
  refine eq_of_testBit_eq fun k ↦ ?_
  rw [testBit_setbits 0 hj hi y k, testBit_bits]
  by_cases hkw : k < w
  · have hc1 : 0 ≤ k ∧ k ≤ w - 1 := by omega
    have hc2 : 0 ≤ w - 1 ∧ k ≤ w - 1 - 0 := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ (h hkw).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hc1).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hc2).elim, Nat.sub_zero, Nat.zero_add]
  · have hc2 : ¬ (0 ≤ w - 1 ∧ k ≤ w - 1 - 0) := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ (hkw h).elim,
      ite_eq_right_iff.mpr fun h ↦ (hc2 h).elim]

/-- Single-bit extraction from `setbits 0 w (w - 1) 0 y` for `0 < w`. -/
theorem bitn_setbits_zero (y : ℤ) {w : ℕ} (hw : 0 < w) (k : ℕ) :
    bitn (setbits 0 w (w - 1) 0 y) k = if k < w then bitn y k else 0 := by
  rw [setbits_zero_eq_bits y hw, bitn_bits_zero y hw k]

/-! ### 3:2 compressor (`compressorSum`, `compressorCarry`) and the Add-3 identity -/

/-- Sum output `x ⊕ y ⊕ z` of a 3:2 compressor on two's-complement integers. -/
def compressorSum (x y z : ℤ) : ℤ :=
  Int.xor (Int.xor x y) z

/-- Carry output `(x ∧ y) ∨ (x ∧ z) ∨ (y ∧ z)` of a 3:2 compressor on two's-complement integers. -/
def compressorCarry (x y z : ℤ) : ℤ :=
  Int.lor (Int.lor (Int.land x y) (Int.land x z)) (Int.land y z)

/-- Definitional unfolding of `compressorSum`. -/
theorem compressorSum_def (x y z : ℤ) :
    compressorSum x y z = Int.xor (Int.xor x y) z :=
  rfl

/-- Definitional unfolding of `compressorCarry`. -/
theorem compressorCarry_def (x y z : ℤ) :
    compressorCarry x y z = Int.lor (Int.lor (Int.land x y) (Int.land x z)) (Int.land y z) :=
  rfl

private lemma natAbs_div2_le (x : ℤ) : x.div2.natAbs ≤ x.natAbs := by
  rcases x with n | n <;> simp [Int.div2, Nat.div2_val] <;> omega

private lemma natAbs_div2_lt {x : ℤ} (hx0 : x ≠ 0) (hx1 : x ≠ -1) :
    x.div2.natAbs < x.natAbs := by
  rcases x with n | n
  · have hn : n ≠ 0 := fun h ↦ hx0 (by simp [h])
    simp [Int.div2, Nat.div2_val]
    omega
  · have hn : n ≠ 0 := fun h ↦ hx1 (by subst h; rfl)
    simp [Int.div2, Nat.div2_val]
    omega

private lemma add3_bool_cond (bx by_ bz : Bool) :
    (cond (xor (xor bx by_) bz) (1 : ℤ) 0) +
        2 * (cond (((bx && by_) || (bx && bz)) || (by_ && bz)) (1 : ℤ) 0) =
      (cond bx (1 : ℤ) 0) + (cond by_ (1 : ℤ) 0) + (cond bz (1 : ℤ) 0) := by
  cases bx <;> cases by_ <;> cases bz <;> decide

private def allBitsInt (b : Bool) : ℤ :=
  if b then -1 else 0

private lemma testBit_allBitsInt (b : Bool) (k : ℕ) : (allBitsInt b).testBit k = b := by
  cases b
  · simp [allBitsInt, Int.testBit]
  · change (Int.negSucc 0).testBit k = true
    simp [Int.testBit]

private lemma add3_allBitsInt (bx by_ bz : Bool) :
    compressorSum (allBitsInt bx) (allBitsInt by_) (allBitsInt bz) +
        2 * compressorCarry (allBitsInt bx) (allBitsInt by_) (allBitsInt bz) =
      allBitsInt bx + allBitsInt by_ + allBitsInt bz := by
  have hs :
      compressorSum (allBitsInt bx) (allBitsInt by_) (allBitsInt bz) =
        allBitsInt (xor (xor bx by_) bz) := by
    refine eq_of_testBit_eq fun k ↦ ?_
    simp [compressorSum, testBit_allBitsInt]
  have hc :
      compressorCarry (allBitsInt bx) (allBitsInt by_) (allBitsInt bz) =
        allBitsInt (((bx && by_) || (bx && bz)) || (by_ && bz)) := by
    refine eq_of_testBit_eq fun k ↦ ?_
    simp [compressorCarry, testBit_allBitsInt]
  rw [hs, hc]
  cases bx <;> cases by_ <;> cases bz <;> decide

private lemma add3_eq_aux (n : ℕ) :
    ∀ x y z : ℤ, x.natAbs + y.natAbs + z.natAbs ≤ n →
      compressorSum x y z + 2 * compressorCarry x y z = x + y + z := by
  induction n with
  | zero =>
    intro x y z hle
    have hx : x = 0 := Int.natAbs_eq_zero.mp (by omega)
    have hy : y = 0 := Int.natAbs_eq_zero.mp (by omega)
    have hz : z = 0 := Int.natAbs_eq_zero.mp (by omega)
    subst hx hy hz
    exact add3_allBitsInt false false false
  | succ n ih =>
    intro x y z hle
    by_cases hbase : (x = 0 ∨ x = -1) ∧ (y = 0 ∨ y = -1) ∧ (z = 0 ∨ z = -1)
    · rcases hbase with ⟨rfl | rfl, rfl | rfl, rfl | rfl⟩
      · exact add3_allBitsInt false false false
      · exact add3_allBitsInt false false true
      · exact add3_allBitsInt false true false
      · exact add3_allBitsInt false true true
      · exact add3_allBitsInt true false false
      · exact add3_allBitsInt true false true
      · exact add3_allBitsInt true true false
      · exact add3_allBitsInt true true true
    · have hlt :
          x.div2.natAbs + y.div2.natAbs + z.div2.natAbs <
            x.natAbs + y.natAbs + z.natAbs := by
        have hxl := natAbs_div2_le x
        have hyl := natAbs_div2_le y
        have hzl := natAbs_div2_le z
        by_cases hx : x = 0 ∨ x = -1
        · by_cases hy : y = 0 ∨ y = -1
          · have hz : ¬ (z = 0 ∨ z = -1) := fun hz ↦ hbase ⟨hx, hy, hz⟩
            push Not at hz
            have hzs := natAbs_div2_lt hz.1 hz.2
            omega
          · push Not at hy
            have hys := natAbs_div2_lt hy.1 hy.2
            omega
        · push Not at hx
          have hxs := natAbs_div2_lt hx.1 hx.2
          omega
      have hrec := ih x.div2 y.div2 z.div2 (by omega)
      have hsum :
          compressorSum x y z =
            2 * compressorSum x.div2 y.div2 z.div2 +
              cond (xor (xor x.bodd y.bodd) z.bodd) 1 0 := by
        conv_lhs =>
          rw [← Int.bit_decomp x, ← Int.bit_decomp y, ← Int.bit_decomp z]
        rw [compressorSum_def, Int.lxor_bit, Int.lxor_bit, Int.bit_val]
        rfl
      have hcarry :
          compressorCarry x y z =
            2 * compressorCarry x.div2 y.div2 z.div2 +
              cond (((x.bodd && y.bodd) || (x.bodd && z.bodd)) || (y.bodd && z.bodd)) 1 0 := by
        conv_lhs =>
          rw [← Int.bit_decomp x, ← Int.bit_decomp y, ← Int.bit_decomp z]
        rw [compressorCarry_def, Int.land_bit, Int.land_bit, Int.land_bit,
          Int.lor_bit, Int.lor_bit, Int.bit_val]
        rfl
      have hx_val : x = 2 * x.div2 + cond x.bodd 1 0 := by
        conv_lhs => rw [← Int.bit_decomp x]
        exact Int.bit_val x.bodd x.div2
      have hy_val : y = 2 * y.div2 + cond y.bodd 1 0 := by
        conv_lhs => rw [← Int.bit_decomp y]
        exact Int.bit_val y.bodd y.div2
      have hz_val : z = 2 * z.div2 + cond z.bodd 1 0 := by
        conv_lhs => rw [← Int.bit_decomp z]
        exact Int.bit_val z.bodd z.div2
      have hlow := add3_bool_cond x.bodd y.bodd z.bodd
      rw [hsum, hcarry]
      conv_rhs => rw [hx_val, hy_val, hz_val]
      omega

/-- Fundamental 3:2 compressor (Add-3) identity on integers: for any `x, y, z : ℤ`, the bitwise
compressor sum `s = x ⊕ y ⊕ z` and carry `c = (x ∧ y) ∨ (x ∧ z) ∨ (y ∧ z)` satisfy
`s + 2 * c = x + y + z`. -/
theorem add3_eq (x y z : ℤ) :
    compressorSum x y z + 2 * compressorCarry x y z = x + y + z :=
  add3_eq_aux (x.natAbs + y.natAbs + z.natAbs) x y z le_rfl

/-- Shifted form of the 3:2 compressor identity:
`compressorSum x y z + (compressorCarry x y z <<< 1) = x + y + z`. -/
theorem add3_shift_eq (x y z : ℤ) :
    compressorSum x y z + (compressorCarry x y z <<< (1 : ℕ)) = x + y + z := by
  have hshift : compressorCarry x y z <<< (1 : ℕ) = 2 * compressorCarry x y z := by
    rw [shiftLeft_nat_eq_mul_pow]
    ring
  rw [hshift]
  exact add3_eq x y z

/-- Shifted column-reduction identity at bit position `k`: a compressor sum at weight `k` plus its
compressor carry at weight `k + 1` equals the sum of the three inputs at weight `k`. -/
theorem add3_shift_step (x y z : ℤ) (k : ℕ) :
    (compressorSum x y z <<< k) + (compressorCarry x y z <<< (k + 1)) =
      (x <<< k) + (y <<< k) + (z <<< k) := by
  simp only [shiftLeft_nat_eq_mul_pow, pow_succ]
  calc
    compressorSum x y z * (2 ^ k : ℤ) + compressorCarry x y z * ((2 ^ k : ℤ) * 2)
      = (compressorSum x y z + 2 * compressorCarry x y z) * (2 ^ k : ℤ) := by ring
    _ = (x + y + z) * (2 ^ k : ℤ) := by rw [add3_eq]
    _ = x * (2 ^ k : ℤ) + y * (2 ^ k : ℤ) + z * (2 ^ k : ℤ) := by ring

/-- Width-`w` `setbits`/`bits` form of the 3:2 compressor identity for `0 < w`. -/
theorem add3_bits_modEq (x y z : ℤ) (w : ℕ) (hw : 0 < w) :
    bits (setbits 0 w (w - 1) 0 (compressorSum x y z) +
        setbits 0 w (w - 1) 0 (compressorCarry x y z <<< (1 : ℕ))) (w - 1) 0 =
      bits (x + y + z) (w - 1) 0 := by
  rw [setbits_zero_eq_bits _ hw, setbits_zero_eq_bits _ hw,
    ← bits_add_eq_bits_sum_bits _ _ hw, add3_shift_eq]

/-- Bit extraction commutes with `compressorSum`. -/
theorem bitn_compressorSum (x y z : ℤ) (k : ℕ) :
    bitn (compressorSum x y z) k = compressorSum (bitn x k) (bitn y k) (bitn z k) := by
  simp [compressorSum, bitn_xor]

/-- Bit extraction commutes with `compressorCarry`. -/
theorem bitn_compressorCarry (x y z : ℤ) (k : ℕ) :
    bitn (compressorCarry x y z) k = compressorCarry (bitn x k) (bitn y k) (bitn z k) := by
  simp [compressorCarry, bitn_lor, bitn_land]

/-- Single-bit full-adder identity at bit position `k`: the `k`-th sum bit plus twice the `k`-th
carry bit equals the sum of the `k`-th bits of `x`, `y`, and `z`. -/
theorem add3_bitn_eq (x y z : ℤ) (k : ℕ) :
    bitn (compressorSum x y z) k + 2 * bitn (compressorCarry x y z) k =
      bitn x k + bitn y k + bitn z k := by
  rw [bitn_compressorSum, bitn_compressorCarry, add3_eq]

end Papers.arxiv_2507_19010
