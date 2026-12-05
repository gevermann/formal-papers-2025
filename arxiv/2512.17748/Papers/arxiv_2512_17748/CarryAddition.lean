module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aurelia Kusumastuti, Nikolay Tcholtchev,
   Philipp Lämmel, Sebastian Bock, Manfred Hauswirth, "Methods and Tools for Secure Quantum
   Clouds with a specific Case Study on Homomorphic Encryption", arXiv:2512.17748,
   https://arxiv.org/abs/2512.17748. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Carry-Assisted Arithmetic Addition and Fixed-Width Bit Chunking

This module formalizes the binary arithmetic carry decomposition used in Sections 4.1, 4.3, 5.2,
and 5.4 of `arXiv:2512.17748` ("Methods and Tools for Secure Quantum Clouds with a specific Case
Study on Homomorphic Encryption") to upgrade XOR-homomorphic encryption schemes (Chen's McEliece
variant and the Quantum One-Time Pad) from bitwise parity addition to exact integer addition, as
well as the fixed-width bit segmentation (e.g. 4-bit segments for Hamming(7,4) in Section 5.2).

## Main definitions

* `Papers.arxiv_2512_17748.bitAnd`: bitwise conjunction on `Cslib.BitString n`.
* `Papers.arxiv_2512_17748.shiftLeftOne`: 1-bit left shift from `Cslib.BitString n` to
  `Cslib.BitString (n + 1)` (least significant bit first).
* `Papers.arxiv_2512_17748.extractChunk`: extracts the `j`-th `w`-bit block of a natural number
  as a binary vector in `Fin w → ZMod 2`.
* `Papers.arxiv_2512_17748.chunkToNat` and `Papers.arxiv_2512_17748.reassembleChunks`:
  reconstructs a natural number from `m` blocks of width `w`.

## Main results

* `Papers.arxiv_2512_17748.nat_add_eq_xor_add_shiftLeft_and`: for all `a b : ℕ`,
  `a + b = (a ^^^ b) + ((a &&& b) <<< 1)`.
* `Papers.arxiv_2512_17748.val_equivFin_add_eq_xor_add_shiftLeftOne_and`: exact carry-split
  identity on `Cslib.BitString n` via `Cslib.BitString.equivFin`.
* `Papers.arxiv_2512_17748.extractChunk_xor`: bitwise XOR decomposes chunkwise as vector addition
  over `ZMod 2`.
* `Papers.arxiv_2512_17748.reassembleChunks_extractChunk_xor`: reassembling chunkwise XORs
  recovers `a ^^^ b` exactly for `a, b < 2 ^ (w * m)`.
-/

public section

namespace Papers.arxiv_2512_17748

open Cslib Cslib.BitString

/-! ### Bitwise Carry-Split Identity on `ℕ` -/

private theorem bool_xor_toNat_add_two_mul_and (x y : Bool) :
    (x ^^ y).toNat + 2 * (x && y).toNat = x.toNat + y.toNat := by
  cases x <;> cases y <;> rfl

/-- Fundamental binary carry identity on `ℕ` (Sections 4.1 and 4.3 of `arXiv:2512.17748`):
integer addition equals bitwise parity sum (`^^^`) plus twice the bitwise conjunction (`&&&`). -/
theorem nat_add_eq_xor_add_two_mul_and (a b : ℕ) :
    a + b = (a ^^^ b) + 2 * (a &&& b) := by
  induction a using Nat.binaryRec generalizing b with
  | zero => simp
  | bit fa a' ih =>
    induction b using Nat.binaryRec with
    | zero => simp
    | bit fb b' _ =>
      have hxor : Nat.bit fa a' ^^^ Nat.bit fb b' = Nat.bit (fa ^^ fb) (a' ^^^ b') := by
        apply Nat.eq_of_testBit_eq
        intro i
        cases i <;> simp [Nat.testBit_bit_succ]
      have hand : Nat.bit fa a' &&& Nat.bit fb b' = Nat.bit (fa && fb) (a' &&& b') := by
        apply Nat.eq_of_testBit_eq
        intro i
        cases i <;> simp [Nat.testBit_bit_succ]
      rw [hxor, hand]
      have hih := ih b'
      cases fa <;> cases fb <;> simp [Nat.bit] <;> omega

/-- Carry-assisted arithmetic addition on `ℕ` (Section 4.1, line 371; Section 4.3, lines 473–479):
precomputing the left-shifted carry `(a &&& b) <<< 1` and adding it to the bitwise parity sum
`a ^^^ b` recovers `a + b` exactly. -/
theorem nat_add_eq_xor_add_shiftLeft_and (a b : ℕ) :
    a + b = (a ^^^ b) + ((a &&& b) <<< 1) := by
  rw [Nat.shiftLeft_eq, pow_one, mul_comm, nat_add_eq_xor_add_two_mul_and]

/-! ### Bitwise Carry-Split Identity on `Cslib.BitString n` -/

/-- Coordinatewise bitwise AND on `n`-bit strings (`Cslib.BitString n`). -/
def bitAnd {n : ℕ} (x y : BitString n) : BitString n :=
  fun i ↦ x i && y i

/-- Coordinate formula for `bitAnd`. -/
theorem bitAnd_apply {n : ℕ} (x y : BitString n) (i : Fin n) :
    bitAnd x y i = (x i && y i) := by
  rfl

/-- Left-shift an `n`-bit string (least significant bit first) by one position into an
`(n + 1)`-bit string by prepending `false` as bit 0. -/
def shiftLeftOne {n : ℕ} (x : BitString n) : BitString (n + 1) :=
  Fin.cons false x

/-- Bit 0 of `shiftLeftOne x` is `false`. -/
@[simp]
theorem shiftLeftOne_zero {n : ℕ} (x : BitString n) :
    shiftLeftOne x 0 = false := by
  rfl

/-- Bit `i.succ` of `shiftLeftOne x` is `x i`. -/
@[simp]
theorem shiftLeftOne_succ {n : ℕ} (x : BitString n) (i : Fin n) :
    shiftLeftOne x i.succ = x i := by
  simp [shiftLeftOne]

/-- Left-shifting a bit string by one bit doubles its unsigned integer value. -/
theorem val_equivFin_shiftLeftOne {n : ℕ} (x : BitString n) :
    (BitString.equivFin (n + 1) (shiftLeftOne x) : ℕ) = 2 * (BitString.equivFin n x : ℕ) := by
  rw [shiftLeftOne, BitString.val_equivFin_cons, Bool.toNat_false, zero_add]

/-- Carry-split addition identity on `n`-bit strings (`Cslib.BitString n`), where `+` on
`BitString n` is coordinatewise XOR (Boolean ring addition). -/
theorem val_equivFin_add_eq_xor_add_two_mul_and {n : ℕ} (x y : BitString n) :
    (BitString.equivFin n x : ℕ) + (BitString.equivFin n y : ℕ) =
      (BitString.equivFin n (x + y) : ℕ) + 2 * (BitString.equivFin n (bitAnd x y) : ℕ) := by
  rw [BitString.val_equivFin_eq_sum, BitString.val_equivFin_eq_sum, BitString.val_equivFin_eq_sum,
    BitString.val_equivFin_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hbit := bool_xor_toNat_add_two_mul_and (x i) (y i)
  have hadd : (x + y) i = (x i ^^ y i) := rfl
  rw [hadd, bitAnd_apply]
  have hpow :
      (x i).toNat * 2 ^ (i : ℕ) + (y i).toNat * 2 ^ (i : ℕ) =
        ((x i).toNat + (y i).toNat) * 2 ^ (i : ℕ) := by ring
  rw [hpow, ← hbit]
  ring

/-- Carry-split addition identity on `n`-bit strings using the explicit 1-bit left shift
`shiftLeftOne` (Section 4.3, lines 473–479 of `arXiv:2512.17748`). -/
theorem val_equivFin_add_eq_xor_add_shiftLeftOne_and {n : ℕ} (x y : BitString n) :
    (BitString.equivFin n x : ℕ) + (BitString.equivFin n y : ℕ) =
      (BitString.equivFin n (x + y) : ℕ) +
        (BitString.equivFin (n + 1) (shiftLeftOne (bitAnd x y)) : ℕ) := by
  rw [val_equivFin_shiftLeftOne, val_equivFin_add_eq_xor_add_two_mul_and]

/-! ### Fixed-Width Bit Segmentation over `ZMod 2` -/

/-- Extract the `j`-th `w`-bit block of a natural number `x` as a binary vector in
`Fin w → ZMod 2` (least significant bit first within each block). -/
def extractChunk (w : ℕ) (x : ℕ) (j : ℕ) : Fin w → ZMod 2 :=
  fun i ↦ ((x.testBit (w * j + i.val)).toNat : ZMod 2)

/-- Coordinate formula for `extractChunk`. -/
theorem extractChunk_apply (w x j : ℕ) (i : Fin w) :
    extractChunk w x j i = ((x.testBit (w * j + i.val)).toNat : ZMod 2) := by
  rfl

/-- Convert a `w`-bit vector over `ZMod 2` back to its unsigned natural value in `[0, 2 ^ w)`. -/
def chunkToNat {w : ℕ} (v : Fin w → ZMod 2) : ℕ :=
  ∑ i : Fin w, (v i).val * 2 ^ (i : ℕ)

/-- Reassemble `m` blocks of `w` bits (least significant block first) into a natural number. -/
def reassembleChunks (w m : ℕ) (chunks : Fin m → (Fin w → ZMod 2)) : ℕ :=
  ∑ j : Fin m, chunkToNat (chunks j) * 2 ^ (w * (j : ℕ))

private theorem zmod2_cast_bool_xor (a b : Bool) :
    (((a ^^ b).toNat : ℕ) : ZMod 2) = ((a.toNat : ℕ) : ZMod 2) + ((b.toNat : ℕ) : ZMod 2) := by
  cases a <;> cases b <;> decide

/-- Bitwise XOR on `ℕ` decomposes chunkwise as vector addition in `Fin w → ZMod 2`. -/
theorem extractChunk_xor (w a b j : ℕ) :
    extractChunk w (a ^^^ b) j = extractChunk w a j + extractChunk w b j := by
  funext i
  simp only [extractChunk_apply, Pi.add_apply, Nat.testBit_xor]
  exact zmod2_cast_bool_xor (a.testBit (w * j + i.val)) (b.testBit (w * j + i.val))

private theorem val_natCast_bool_zmod2 (b : Bool) :
    (((b.toNat : ℕ) : ZMod 2)).val = b.toNat := by
  cases b <;> rfl

private theorem sum_testBit_eq_self :
    ∀ (k x : ℕ), x < 2 ^ k → ∑ i : Fin k, (x.testBit (i : ℕ)).toNat * 2 ^ (i : ℕ) = x := by
  intro k
  induction k with
  | zero =>
    intro x hx
    simp only [pow_zero, Nat.lt_one_iff] at hx
    subst hx
    simp
  | succ k ih =>
    intro x hx
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    have hdiv : x / 2 < 2 ^ k := by
      rw [pow_succ'] at hx
      omega
    have hsum :
        ∑ i : Fin k, (x.testBit ((i : ℕ) + 1)).toNat * 2 ^ ((i : ℕ) + 1) =
          2 * ∑ i : Fin k, ((x / 2).testBit (i : ℕ)).toNat * 2 ^ (i : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.testBit_succ, pow_succ']
      ring
    rw [hsum, ih (x / 2) hdiv, Nat.testBit_zero]
    have hmod : (decide (x % 2 = 1)).toNat = x % 2 := by
      rcases Nat.mod_two_eq_zero_or_one x with hmod0 | hmod1
      · simp [hmod0]
      · simp [hmod1]
    rw [hmod]
    omega

/-- Reassembling the `m` extracted `w`-bit chunks of any natural number `x < 2 ^ (w * m)`
recovers `x` identically. -/
theorem reassembleChunks_extractChunk {w m x : ℕ} (hx : x < 2 ^ (w * m)) :
    reassembleChunks w m (fun j ↦ extractChunk w x j) = x := by
  unfold reassembleChunks chunkToNat
  have h1 :
      ∑ j : Fin m,
          (∑ i : Fin w, (extractChunk w x j i).val * 2 ^ (i : ℕ)) * 2 ^ (w * (j : ℕ)) =
        ∑ j : Fin m, ∑ i : Fin w,
          (x.testBit (w * (j : ℕ) + (i : ℕ))).toNat * 2 ^ (w * (j : ℕ) + (i : ℕ)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [extractChunk_apply, val_natCast_bool_zmod2, pow_add]
    ring
  rw [h1]
  have hprod :
      ∑ j : Fin m, ∑ i : Fin w,
          (x.testBit (w * (j : ℕ) + (i : ℕ))).toNat * 2 ^ (w * (j : ℕ) + (i : ℕ)) =
        ∑ t : Fin (w * m), (x.testBit (t : ℕ)).toNat * 2 ^ (t : ℕ) := by
    rw [← Fintype.sum_prod_type']
    let e : Fin m × Fin w ≃ Fin (w * m) :=
      finProdFinEquiv.trans (finCongr (Nat.mul_comm m w))
    refine Fintype.sum_equiv e _ _ fun ⟨j, i⟩ ↦ ?_
    have hval : (e (j, i) : ℕ) = w * (j : ℕ) + (i : ℕ) := by
      simp only [e, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finProdFinEquiv,
        Equiv.coe_fn_mk]
      ring
    rw [hval]
  rw [hprod]
  exact sum_testBit_eq_self (w * m) x hx

/-- Chunkwise vector addition over `ZMod 2` followed by reassembly recovers bitwise XOR `a ^^^ b`
for all `a, b < 2 ^ (w * m)` (used by Chen's 4-bit segmented protocol in Section 5.2). -/
theorem reassembleChunks_extractChunk_xor {w m a b : ℕ}
    (ha : a < 2 ^ (w * m)) (hb : b < 2 ^ (w * m)) :
    reassembleChunks w m (fun j ↦ extractChunk w a j + extractChunk w b j) = a ^^^ b := by
  have hchunk :
      (fun j : Fin m ↦ extractChunk w a j + extractChunk w b j) =
        fun j : Fin m ↦ extractChunk w (a ^^^ b) j := by
    funext j
    exact (extractChunk_xor w a b j).symm
  rw [hchunk]
  exact reassembleChunks_extractChunk (Nat.xor_lt_two_pow ha hb)

/-- Combining chunkwise XOR reassembly with the precomputed carry `(a &&& b) <<< 1` recovers
exact integer addition `a + b` for all `a, b < 2 ^ (w * m)`. -/
theorem reassembleChunks_xor_add_carry {w m a b : ℕ}
    (ha : a < 2 ^ (w * m)) (hb : b < 2 ^ (w * m)) :
    reassembleChunks w m (fun j ↦ extractChunk w a j + extractChunk w b j) +
        ((a &&& b) <<< 1) = a + b := by
  rw [reassembleChunks_extractChunk_xor ha hb, ← nat_add_eq_xor_add_shiftLeft_and]

end Papers.arxiv_2512_17748
