module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Sharuvan, Ahmed Naufal Abdul Hadee,
   "Using Data Redundancy Techniques to Detect and Correct Errors in Logical Data",
   arXiv:2503.15881, https://arxiv.org/abs/2503.15881, DOI:
   https://doi.org/10.1109/ICEST65883.2025.11428699. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Primitives.ByteString
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fletcher-16 Arithmetic Checksum and Error Detection (Section IV.A–B)

This module formalizes the modulus-255 Fletcher-16 checksum algorithm selected in Section IV.A–B of
Sharuvan and Abdul Hadee (`arXiv:2503.15881`, `paper.md` lines 126, 132, 259; citing Fletcher [13]
and Maxino [17]) on canonical byte strings `Cslib.Crypto.Byte` and `Cslib.Crypto.FixedBytes m`.

## Main definitions

- `Papers.arxiv_2503_15881.flipBitByte` — Bit-flip operation on a single byte at bit index
  `r : Fin 8`.
- `Papers.arxiv_2503_15881.flipByteAt` — Flip a single bit `(pos, bit)` inside a fixed-length
  byte block `Cslib.Crypto.FixedBytes m`.
- `Papers.arxiv_2503_15881.fletcher16Step`, `fletcher16Pair`, `fletcher16`, `fletcher16Fixed` —
  Modulus-255 Fletcher-16 accumulator and 16-bit checksum output `(c₁ <<< 8) | c₀`.

## Main results

- `Papers.arxiv_2503_15881.fletcher16Pair_fst_eq` / `fletcher16Pair_snd_eq` — Closed-form
  unweighted and position-weighted sum formulas modulo 255.
- `Papers.arxiv_2503_15881.fletcher16_range_bound` — Every Fletcher-16 output has both 8-bit
  halves strictly below 255 (at most `255 ^ 2 = 65025 < 2 ^ 16` achievable values).
- `Papers.arxiv_2503_15881.fletcher16Fixed_detects_single_bit` — Fletcher-16 detects every
  single-bit error in a byte block of arbitrary length.
- `Papers.arxiv_2503_15881.fletcher16Fixed_detects_single_byte` — Fletcher-16 detects every
  single-byte modification except the `0x00 ↔ 0xFF` equivalence modulo 255.
- `Papers.arxiv_2503_15881.fletcher16Fixed_detects_two_bits` — For every block of byte length
  `m ≤ 255`, Fletcher-16 detects every two-bit error.
- `Papers.arxiv_2503_15881.fletcher16Fixed_two_bit_collision_at_256` — Sharpness at byte length
  `256`: an explicit 256-byte block with an undetected two-bit error at offsets `0` and `255`
  (reflecting `paper.md` line 259 on block sizes above 256 bytes).
- `Papers.arxiv_2503_15881.fletcher16Fixed_zero_ff_collision` — Undetected 8-bit flip swapping
  `0x00` and `0xFF` in a single byte.
-/

public section

namespace Papers.arxiv_2503_15881

open Cslib.Crypto

/-- Flip bit `r` (`0 ≤ r < 8`) of a byte `b : Cslib.Crypto.Byte`. -/
def flipBitByte (b : Byte) (r : Fin 8) : Byte :=
  ⟨b.val ^^^ (1 <<< r.val), by
    have h1 : 1 <<< r.val < 2 ^ 8 := by
      rw [Nat.shiftLeft_eq, one_mul]
      exact Nat.pow_lt_pow_right (by decide) r.isLt
    exact Nat.xor_lt_two_pow b.isLt h1⟩

/-- Flip bit `r` inside byte `pos` of a fixed-length byte block `X : FixedBytes m`. -/
def flipByteAt {m : ℕ} (X : FixedBytes m) (pos : Fin m) (r : Fin 8) : FixedBytes m :=
  Function.update X pos (flipBitByte (X pos) r)

/-- One step of the modulus-255 Fletcher-16 checksum accumulator `(c₀, c₁)`. -/
def fletcher16Step (acc : ℕ × ℕ) (b : Byte) : ℕ × ℕ :=
  let c0 := (acc.1 + b.val) % 255
  let c1 := (acc.2 + c0) % 255
  (c0, c1)

/-- The modulus-255 Fletcher-16 accumulator pair `(c₀, c₁)` over a byte list. -/
def fletcher16Pair (data : List Byte) : ℕ × ℕ :=
  data.foldl fletcher16Step (0, 0)

/-- The 16-bit modulus-255 Fletcher-16 checksum `(c₁ * 256 + c₀) < 2 ^ 16` (`paper.md`
lines 126, 259). -/
def fletcher16 (data : List Byte) : ℕ :=
  let p := fletcher16Pair data
  p.2 * 256 + p.1

/-- The modulus-255 Fletcher-16 checksum of a fixed-length byte block `FixedBytes m`. -/
def fletcher16Fixed {m : ℕ} (data : FixedBytes m) : ℕ :=
  fletcher16 data.toList

/-- Flipping bit `r` at byte position `pos` updates that byte via `flipBitByte`. -/
@[simp]
theorem flipByteAt_self {m : ℕ} (X : FixedBytes m) (pos : Fin m) (r : Fin 8) :
    flipByteAt X pos r pos = flipBitByte (X pos) r := by
  simp [flipByteAt]

/-- Flipping bit `r` at byte position `pos` leaves every other byte `pos' ≠ pos` unchanged. -/
theorem flipByteAt_of_ne {m : ℕ} (X : FixedBytes m) {pos pos' : Fin m} (r : Fin 8)
    (hne : pos' ≠ pos) :
    flipByteAt X pos r pos' = X pos' := by
  simp [flipByteAt, Function.update_of_ne hne]

/-- Flipping the same bit twice restores the original byte. -/
@[simp]
theorem flipBitByte_self (b : Byte) (r : Fin 8) :
    flipBitByte (flipBitByte b r) r = b := by
  ext
  simp [flipBitByte, Nat.xor_assoc]

/-- Bit flips at two positions in a byte commute. -/
theorem flipBitByte_comm (b : Byte) (r₁ r₂ : Fin 8) :
    flipBitByte (flipBitByte b r₁) r₂ = flipBitByte (flipBitByte b r₂) r₁ := by
  ext
  simp [flipBitByte, Nat.xor_assoc, Nat.xor_comm (1 <<< r₁.val)]

/-- Bit flipping strictly changes the byte value. -/
theorem flipBitByte_ne (b : Byte) (r : Fin 8) : flipBitByte b r ≠ b := by
  intro h
  have hv : b.val ^^^ (1 <<< r.val) = b.val := congrArg Fin.val h
  have h0 : 1 <<< r.val = 0 := by
    have hxor := congrArg (fun x ↦ b.val ^^^ x) hv
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at hxor
    exact hxor
  rw [Nat.shiftLeft_eq, one_mul] at h0
  exact (Nat.pos_of_ne_zero (by positivity)).ne' h0

private theorem nat_xor_pow_two_eq (n r : ℕ) :
    (n ^^^ (1 <<< r) : ℤ) - (n : ℤ) =
      if n.testBit r then -(2 ^ r : ℤ) else (2 ^ r : ℤ) := by
  induction r generalizing n with
  | zero =>
    have hmod : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
    have htb : n.testBit 0 = decide (n % 2 = 1) := by simp [Nat.testBit_zero]
    rw [htb]
    rcases hmod with h0 | h1
    · have hx : n ^^^ 1 = n + 1 := by
        apply Nat.eq_of_testBit_eq
        intro k
        cases k with
        | zero => simp [Nat.testBit_zero, h0, Nat.add_mod]
        | succ k =>
          have hdiv : (n + 1) / 2 = n / 2 := by omega
          rw [Nat.testBit_xor, Nat.testBit_succ n, Nat.testBit_succ (n + 1), hdiv]
          have h1k : (1 : ℕ).testBit (k + 1) = false := by simp [Nat.testBit_succ]
          simp [h1k]
      simp [h0, hx]
    · have hx : n ^^^ 1 = n - 1 := by
        apply Nat.eq_of_testBit_eq
        intro k
        cases k with
        | zero =>
          have hsub : (n - 1) % 2 = 0 := by omega
          simp [Nat.testBit_zero, h1, hsub]
        | succ k =>
          have hdiv : (n - 1) / 2 = n / 2 := by omega
          rw [Nat.testBit_xor, Nat.testBit_succ n, Nat.testBit_succ (n - 1), hdiv]
          have h1k : (1 : ℕ).testBit (k + 1) = false := by simp [Nat.testBit_succ]
          simp [h1k]
      have hn1 : 1 ≤ n := by omega
      simp only [h1, decide_true, ↓reduceIte, Nat.shiftLeft_zero, hx, pow_zero]
      omega
  | succ r ih =>
    have hsh : 1 <<< (r + 1) = 2 * (1 <<< r) := by
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
      ring
    have hxor : n ^^^ (2 * (1 <<< r)) = 2 * ((n / 2) ^^^ (1 <<< r)) + n % 2 := by
      apply Nat.eq_of_testBit_eq
      intro k
      cases k with
      | zero =>
        simp [Nat.testBit_zero]
      | succ k =>
        have hdiv1 : (n ^^^ (2 * (1 <<< r))) / 2 = (n / 2) ^^^ (1 <<< r) := by
          apply Nat.eq_of_testBit_eq
          intro j
          rw [← Nat.testBit_succ, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_succ,
            Nat.testBit_succ, Nat.mul_div_cancel_left _ (by decide)]
        have hdiv2 : (2 * ((n / 2) ^^^ (1 <<< r)) + n % 2) / 2 = (n / 2) ^^^ (1 <<< r) := by
          omega
        simp [Nat.testBit_succ, hdiv1, hdiv2]
    rw [hsh, hxor, Nat.testBit_succ]
    have hsplit : (n : ℤ) = 2 * ((n / 2 : ℕ) : ℤ) + ((n % 2 : ℕ) : ℤ) := by omega
    have hpow : (2 ^ (r + 1) : ℤ) = 2 * (2 ^ r : ℤ) := by ring
    have h2 : ((2 * ((n / 2) ^^^ (1 <<< r)) + n % 2 : ℕ) : ℤ) =
        (2 : ℤ) * (((n / 2) ^^^ (1 <<< r) : ℕ) : ℤ) + ((n % 2 : ℕ) : ℤ) := by omega
    have hih := ih (n / 2)
    rw [h2, hpow]
    split_ifs at hih ⊢ <;> omega

/-- Signed integer difference caused by flipping bit `r` of a byte `b`. -/
theorem flipBitByte_val_sub (b : Byte) (r : Fin 8) :
    ((flipBitByte b r).val : ℤ) - (b.val : ℤ) =
      if b.val.testBit r.val then -(2 ^ r.val : ℤ) else (2 ^ r.val : ℤ) :=
  nat_xor_pow_two_eq b.val r.val

/-- Flipping bit `r₁` leaves bit `r₂` unchanged when `r₁ ≠ r₂`. -/
theorem testBit_flipBitByte_of_ne (b : Byte) {r₁ r₂ : Fin 8} (hne : r₁ ≠ r₂) :
    (flipBitByte b r₁).val.testBit r₂.val = b.val.testBit r₂.val := by
  simp only [flipBitByte, Nat.testBit_xor, Nat.testBit_shiftLeft]
  have hneq : r₁.val ≠ r₂.val := fun h ↦ hne (Fin.ext h)
  have hzero : (decide (r₁ ≤ r₂) && (1 : ℕ).testBit (r₂.val - r₁.val)) = false := by
    by_cases hle : r₁ ≤ r₂
    · have hval : r₁.val ≤ r₂.val := hle
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show r₂.val - r₁.val ≠ 0 by omega)
      simp [hle, hk, Nat.testBit_succ]
    · simp [hle]
  simp [hzero]

/-- Bit-level specification of `flipBitByte` for every bit index `t < 8`. -/
theorem testBit_flipBitByte (b : Byte) (r : Fin 8) {t : ℕ} (ht : t < 8) :
    (flipBitByte b r).val.testBit t = (b.val.testBit t ^^ decide (t = r.val)) := by
  by_cases htr : t = r.val
  · subst htr
    simp [flipBitByte, Nat.testBit_xor, Nat.testBit_shiftLeft]
  · have hne : r ≠ ⟨t, ht⟩ := fun h ↦ htr (congrArg Fin.val h).symm
    simpa [htr] using testBit_flipBitByte_of_ne b hne

private theorem foldl_fletcher16Step_lt (a : ℕ × ℕ) (ha0 : a.1 < 255) (ha1 : a.2 < 255)
    (data : List Byte) :
    (data.foldl fletcher16Step a).1 < 255 ∧ (data.foldl fletcher16Step a).2 < 255 := by
  induction data generalizing a with
  | nil => exact ⟨ha0, ha1⟩
  | cons b bs ih =>
    simp only [List.foldl_cons]
    exact ih (fletcher16Step a b) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

/-- Both components of `fletcher16Pair` lie strictly below `255`. -/
theorem fletcher16Pair_lt (data : List Byte) :
    (fletcher16Pair data).1 < 255 ∧ (fletcher16Pair data).2 < 255 :=
  foldl_fletcher16Step_lt (0, 0) (by decide) (by decide) data

/-- Every Fletcher-16 output fits in 16 bits with both 8-bit halves strictly below `255`
(at most `255 ^ 2 = 65025 < 65536 = 2 ^ 16` distinct outputs). -/
theorem fletcher16_range_bound (data : List Byte) :
    fletcher16 data % 256 < 255 ∧ fletcher16 data / 256 < 255 ∧ fletcher16 data < 2 ^ 16 := by
  have hlt := fletcher16Pair_lt data
  dsimp only [fletcher16]
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- Two byte lists have equal Fletcher-16 checksums iff their `(c₀, c₁)` pairs coincide. -/
theorem fletcher16_eq_iff (d₁ d₂ : List Byte) :
    fletcher16 d₁ = fletcher16 d₂ ↔ fletcher16Pair d₁ = fletcher16Pair d₂ := by
  have h₁ := fletcher16Pair_lt d₁
  have h₂ := fletcher16Pair_lt d₂
  constructor
  · intro heq
    dsimp only [fletcher16] at heq
    exact Prod.ext (by omega) (by omega)
  · intro heq
    simp [fletcher16, heq]

private theorem foldl_fletcher16Step_mod (a : ℕ × ℕ) (data : List Byte) :
    (data.foldl fletcher16Step a).1 % 255 =
        (a.1 + ∑ i : Fin data.length, (data[i]).val) % 255 ∧
      (data.foldl fletcher16Step a).2 % 255 =
        (a.2 + data.length * a.1 +
          ∑ i : Fin data.length, (data.length - i.val) * (data[i]).val) % 255 := by
  induction data generalizing a with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, List.length_cons]
    have hih := ih (fletcher16Step a b)
    rcases hih with ⟨h1, h2⟩
    have hsum1 : ∑ i : Fin (bs.length + 1), ((b :: bs)[i]).val =
        b.val + ∑ j : Fin bs.length, (bs[j]).val := by
      rw [Fin.sum_univ_succ]
      rfl
    have hsum2 : ∑ i : Fin (bs.length + 1), (bs.length + 1 - i.val) * ((b :: bs)[i]).val =
        (bs.length + 1) * b.val +
          ∑ j : Fin bs.length, (bs.length - j.val) * (bs[j]).val := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
      rfl
    constructor
    · rw [h1, hsum1]
      simp only [fletcher16Step]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
    · rw [h2, hsum2]
      simp only [fletcher16Step]
      have hmod1 : ((a.2 + (a.1 + b.val) % 255) % 255 +
          bs.length * ((a.1 + b.val) % 255) +
          ∑ j : Fin bs.length, (bs.length - j.val) * (bs[j]).val) % 255 =
        (a.2 + (a.1 + b.val) + bs.length * (a.1 + b.val) +
          ∑ j : Fin bs.length, (bs.length - j.val) * (bs[j]).val) % 255 := by
        change _ ≡ _ [MOD 255]
        rw [← ZMod.natCast_eq_natCast_iff]
        push_cast [ZMod.natCast_mod]
        ring
      rw [hmod1]
      congr 1
      ring

/-- Closed-form expression for the first Fletcher-16 accumulator `c₀`. -/
theorem fletcher16Pair_fst_eq (data : List Byte) :
    (fletcher16Pair data).1 = (∑ i : Fin data.length, (data[i]).val) % 255 := by
  rw [← Nat.mod_eq_of_lt (fletcher16Pair_lt data).1]
  simpa [fletcher16Pair] using (foldl_fletcher16Step_mod (0, 0) data).1

/-- Closed-form position-weighted sum expression for the second Fletcher-16 accumulator `c₁`. -/
theorem fletcher16Pair_snd_eq (data : List Byte) :
    (fletcher16Pair data).2 =
      (∑ i : Fin data.length, (data.length - i.val) * (data[i]).val) % 255 := by
  rw [← Nat.mod_eq_of_lt (fletcher16Pair_lt data).2]
  simpa [fletcher16Pair] using (foldl_fletcher16Step_mod (0, 0) data).2

/-- Closed-form `ZMod 255` identity for the first Fletcher-16 accumulator of a fixed byte block. -/
theorem fletcher16Fixed_fst_zmod {m : ℕ} (data : FixedBytes m) :
    ((fletcher16Pair data.toList).1 : ZMod 255) = ∑ i : Fin m, ((data i).val : ZMod 255) := by
  rw [fletcher16Pair_fst_eq, ZMod.natCast_mod, Nat.cast_sum]
  have hlen : data.toList.length = m := FixedBytes.length_toList data
  refine Fintype.sum_equiv (finCongr hlen) _ _ fun i ↦ ?_
  have hget : data.toList[i] = data (finCongr hlen i) := by
    change (List.ofFn data)[i.val]'(by simpa [FixedBytes.toList] using i.isLt) =
      data (finCongr hlen i)
    rw [List.getElem_ofFn]
    rfl
  rw [hget]

/-- Closed-form `ZMod 255` identity for the second Fletcher-16 accumulator of a fixed byte
block. -/
theorem fletcher16Fixed_snd_zmod {m : ℕ} (data : FixedBytes m) :
    ((fletcher16Pair data.toList).2 : ZMod 255) =
      ∑ i : Fin m, ((m - i.val : ℕ) : ZMod 255) * ((data i).val : ZMod 255) := by
  rw [fletcher16Pair_snd_eq, ZMod.natCast_mod, Nat.cast_sum]
  have hlen : data.toList.length = m := FixedBytes.length_toList data
  refine Fintype.sum_equiv (finCongr hlen) _ _ fun i ↦ ?_
  have hget : data.toList[i] = data (finCongr hlen i) := by
    change (List.ofFn data)[i.val]'(by simpa [FixedBytes.toList] using i.isLt) =
      data (finCongr hlen i)
    rw [List.getElem_ofFn]
    rfl
  rw [Nat.cast_mul, hget]
  congr 2
  exact congrArg (· - i.val) hlen

/-- Fletcher-16 detects every single-byte modification `b ↦ b'` except when `b` and `b'` are
congruent modulo `255` (i.e. `0x00` swapped with `0xFF`). -/
theorem fletcher16Fixed_detects_single_byte {m : ℕ} (data : FixedBytes m) (pos : Fin m)
    (b' : Byte) (hmod : (data pos).val % 255 ≠ b'.val % 255) :
    fletcher16Fixed (Function.update data pos b') ≠ fletcher16Fixed data := by
  intro heq
  have hpair := (fletcher16_eq_iff _ _).mp heq
  have hfst : ((fletcher16Pair (FixedBytes.toList (Function.update data pos b'))).1 : ZMod 255) =
      ((fletcher16Pair data.toList).1 : ZMod 255) := by
    rw [hpair]
  rw [fletcher16Fixed_fst_zmod, fletcher16Fixed_fst_zmod] at hfst
  have hdiff : ∑ i : Fin m,
      (((Function.update data pos b' i).val : ZMod 255) - ((data i).val : ZMod 255)) = 0 := by
    rw [Finset.sum_sub_distrib, hfst, sub_self]
  rw [Finset.sum_eq_single pos] at hdiff
  · simp only [Function.update_self, sub_eq_zero] at hdiff
    have hcong : b'.val ≡ (data pos).val [MOD 255] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hdiff
    exact hmod hcong.symm
  · intro i _ hi
    simp [Function.update_of_ne hi]
  · intro h
    exact absurd (Finset.mem_univ pos) h

/-- Fletcher-16 detects every single-bit error in a byte block of arbitrary length (`paper.md`
Section IV.A–B). -/
theorem fletcher16Fixed_detects_single_bit {m : ℕ} (data : FixedBytes m) (pos : Fin m)
    (r : Fin 8) :
    fletcher16Fixed (flipByteAt data pos r) ≠ fletcher16Fixed data := by
  apply fletcher16Fixed_detects_single_byte
  intro hmod
  have hdiff := flipBitByte_val_sub (data pos) r
  have hpow_pos : (0 : ℤ) < 2 ^ r.val := by positivity
  have hpow_le : (2 ^ r.val : ℤ) ≤ 128 := by
    have hr : r.val ≤ 7 := by omega
    calc (2 ^ r.val : ℤ) ≤ 2 ^ 7 := by exact_mod_cast Nat.pow_le_pow_right (by decide) hr
      _ = 128 := by norm_num
  have hdvd : (255 : ℤ) ∣ (((flipBitByte (data pos) r).val : ℤ) - ((data pos).val : ℤ)) := by
    omega
  rw [hdiff] at hdvd
  split_ifs at hdvd with htb
  · have : (255 : ℤ) ∣ (2 ^ r.val : ℤ) := dvd_neg.mp hdvd
    have hle := Int.le_of_dvd hpow_pos this
    omega
  · have hle := Int.le_of_dvd hpow_pos hdvd
    omega

private theorem two_pow_isUnit_zmod255 (r : ℕ) : IsUnit ((2 ^ r : ℕ) : ZMod 255) := by
  have h2 : IsUnit ((2 : ℕ) : ZMod 255) := by
    refine ⟨⟨2, 128, by decide, by decide⟩, rfl⟩
  push_cast
  exact h2.pow r

/-- Fletcher-16 detects every two-bit error (at two distinct bit locations
`(pos₁, r₁) ≠ (pos₂, r₂)`) in any byte block of length `m ≤ 255` (`paper.md` line 259). -/
theorem fletcher16Fixed_detects_two_bits {m : ℕ} (hm : m ≤ 255) (data : FixedBytes m)
    (pos₁ pos₂ : Fin m) (r₁ r₂ : Fin 8) (hne : (pos₁, r₁) ≠ (pos₂, r₂)) :
    fletcher16Fixed (flipByteAt (flipByteAt data pos₁ r₁) pos₂ r₂) ≠ fletcher16Fixed data := by
  intro heq
  have hpair := (fletcher16_eq_iff _ _).mp heq
  by_cases hpos : pos₁ = pos₂
  · subst hpos
    have hr : r₁ ≠ r₂ := fun h ↦ hne (by simp [h])
    set b := data pos₁
    set b1 := flipBitByte b r₁
    set b2 := flipBitByte b1 r₂
    have hupd : flipByteAt (flipByteAt data pos₁ r₁) pos₁ r₂ = Function.update data pos₁ b2 := by
      ext i
      by_cases hi : i = pos₁
      · subst hi; simp [flipByteAt, b, b1, b2]
      · simp [flipByteAt, hi]
    have hmod_ne : b.val % 255 ≠ b2.val % 255 := by
      intro hmod
      have hd1 := flipBitByte_val_sub b r₁
      have hd2 := flipBitByte_val_sub b1 r₂
      rw [testBit_flipBitByte_of_ne b hr] at hd2
      have hsum : (b2.val : ℤ) - (b.val : ℤ) =
          (if b.val.testBit r₁.val then -(2 ^ r₁.val : ℤ) else (2 ^ r₁.val : ℤ)) +
          (if b.val.testBit r₂.val then -(2 ^ r₂.val : ℤ) else (2 ^ r₂.val : ℤ)) := by
        linarith
      have hpow1_le : (2 ^ r₁.val : ℤ) ≤ 128 := by
        have h : r₁.val ≤ 7 := by omega
        calc (2 ^ r₁.val : ℤ) ≤ 2 ^ 7 := by exact_mod_cast Nat.pow_le_pow_right (by decide) h
          _ = 128 := by norm_num
      have hpow2_le : (2 ^ r₂.val : ℤ) ≤ 128 := by
        have h : r₂.val ≤ 7 := by omega
        calc (2 ^ r₂.val : ℤ) ≤ 2 ^ 7 := by exact_mod_cast Nat.pow_le_pow_right (by decide) h
          _ = 128 := by norm_num
      have hpow_ne : (2 ^ r₁.val : ℤ) ≠ (2 ^ r₂.val : ℤ) := by
        intro hp
        have hp' : 2 ^ r₁.val = 2 ^ r₂.val := by exact_mod_cast hp
        have hval := Nat.pow_right_injective (by decide : 1 < 2) hp'
        exact hr (Fin.ext hval)
      have hpow_sum_lt : (2 ^ r₁.val : ℤ) + (2 ^ r₂.val : ℤ) < 255 := by
        by_cases h1 : r₁.val = 7
        · have h2 : r₂.val ≤ 6 := by omega
          have hle2 : (2 ^ r₂.val : ℤ) ≤ 2 ^ 6 := by
            exact_mod_cast Nat.pow_le_pow_right (by decide) h2
          rw [h1]; norm_num at hle2 ⊢; omega
        · have hle1 : (2 ^ r₁.val : ℤ) ≤ 2 ^ 6 := by
            exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega : r₁.val ≤ 6)
          norm_num at hle1; omega
      have hpow1_pos : (0 : ℤ) < 2 ^ r₁.val := by positivity
      have hpow2_pos : (0 : ℤ) < 2 ^ r₂.val := by positivity
      have hdvd : (255 : ℤ) ∣ ((b2.val : ℤ) - (b.val : ℤ)) := by omega
      rw [hsum] at hdvd
      split_ifs at hdvd <;> {
        rcases hdvd with ⟨k, hk⟩
        have hk0 : k = 0 := by omega
        omega
      }
    rw [hupd] at heq
    exact fletcher16Fixed_detects_single_byte data pos₁ b2 hmod_ne heq
  · set data' := flipByteAt (flipByteAt data pos₁ r₁) pos₂ r₂
    set δ₁ : ℤ := ((flipBitByte (data pos₁) r₁).val : ℤ) - ((data pos₁).val : ℤ)
    set δ₂ : ℤ := ((flipBitByte (data pos₂) r₂).val : ℤ) - ((data pos₂).val : ℤ)
    have hδ₁_eq : δ₁ = if (data pos₁).val.testBit r₁.val
        then -(2 ^ r₁.val : ℤ) else (2 ^ r₁.val : ℤ) :=
      flipBitByte_val_sub (data pos₁) r₁
    have hδ₂_eq : δ₂ = if (data pos₂).val.testBit r₂.val
        then -(2 ^ r₂.val : ℤ) else (2 ^ r₂.val : ℤ) :=
      flipBitByte_val_sub (data pos₂) r₂
    have hdata'_pos₁ : data' pos₁ = flipBitByte (data pos₁) r₁ := by
      simp [data', flipByteAt, Function.update_of_ne hpos]
    have hdata'_pos₂ : data' pos₂ = flipBitByte (data pos₂) r₂ := by
      simp [data', flipByteAt, Function.update_of_ne (Ne.symm hpos)]
    have hdata'_other : ∀ i, i ≠ pos₁ → i ≠ pos₂ → data' i = data i := by
      intro i hi1 hi2
      simp [data', flipByteAt, Function.update_of_ne hi1, Function.update_of_ne hi2]
    have hfst : ((fletcher16Pair data'.toList).1 : ZMod 255) =
        ((fletcher16Pair data.toList).1 : ZMod 255) := by
      rw [hpair]
    have hsnd : ((fletcher16Pair data'.toList).2 : ZMod 255) =
        ((fletcher16Pair data.toList).2 : ZMod 255) := by
      rw [hpair]
    rw [fletcher16Fixed_fst_zmod, fletcher16Fixed_fst_zmod] at hfst
    rw [fletcher16Fixed_snd_zmod, fletcher16Fixed_snd_zmod] at hsnd
    have hsum_fst : ((δ₁ + δ₂ : ℤ) : ZMod 255) = 0 := by
      have h0 : ∑ i : Fin m, (((data' i).val : ZMod 255) - ((data i).val : ZMod 255)) = 0 := by
        rw [Finset.sum_sub_distrib, hfst, sub_self]
      have hpair_sum : ∑ i : Fin m, (((data' i).val : ZMod 255) - ((data i).val : ZMod 255)) =
          ∑ i ∈ ({pos₁, pos₂} : Finset (Fin m)),
            (((data' i).val : ZMod 255) - ((data i).val : ZMod 255)) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rw [hdata'_other i hi.1 hi.2, sub_self]
      rw [hpair_sum, Finset.sum_pair hpos, hdata'_pos₁, hdata'_pos₂] at h0
      simpa [δ₁, δ₂] using h0
    have hδ_sum_zero : δ₁ + δ₂ = 0 := by
      have hdvd : (255 : ℤ) ∣ (δ₁ + δ₂) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsum_fst
      have h1 : (2 ^ r₁.val : ℤ) ≤ 64 ∨ (2 ^ r₁.val : ℤ) = 128 := by
        fin_cases r₁ <;> norm_num
      have h2 : (2 ^ r₂.val : ℤ) ≤ 64 ∨ (2 ^ r₂.val : ℤ) = 128 := by
        fin_cases r₂ <;> norm_num
      have h1p : (0 : ℤ) < 2 ^ r₁.val := by positivity
      have h2p : (0 : ℤ) < 2 ^ r₂.val := by positivity
      have hbound : (-254 ≤ δ₁ + δ₂ ∧ δ₁ + δ₂ ≤ 254) ∨ δ₁ + δ₂ = 256 ∨ δ₁ + δ₂ = -256 := by
        rw [hδ₁_eq, hδ₂_eq]
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> split_ifs <;> omega
      rcases hdvd with ⟨k, hk⟩
      rcases hbound with ⟨hl, hu⟩ | h256 | hm256 <;> omega
    have hsum_snd : ((((m - pos₁.val : ℕ) : ZMod 255) * (δ₁ : ZMod 255) +
        ((m - pos₂.val : ℕ) : ZMod 255) * (δ₂ : ZMod 255))) = 0 := by
      have h0 : ∑ i : Fin m, ((m - i.val : ℕ) : ZMod 255) *
          (((data' i).val : ZMod 255) - ((data i).val : ZMod 255)) = 0 := by
        have : ∑ i : Fin m, ((m - i.val : ℕ) : ZMod 255) *
            (((data' i).val : ZMod 255) - ((data i).val : ZMod 255)) =
            (∑ i : Fin m, ((m - i.val : ℕ) : ZMod 255) * ((data' i).val : ZMod 255)) -
            (∑ i : Fin m, ((m - i.val : ℕ) : ZMod 255) * ((data i).val : ZMod 255)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        rw [this, hsnd, sub_self]
      have hpair_sum : ∑ i : Fin m, ((m - i.val : ℕ) : ZMod 255) *
            (((data' i).val : ZMod 255) - ((data i).val : ZMod 255)) =
          ∑ i ∈ ({pos₁, pos₂} : Finset (Fin m)), ((m - i.val : ℕ) : ZMod 255) *
            (((data' i).val : ZMod 255) - ((data i).val : ZMod 255)) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rw [hdata'_other i hi.1 hi.2, sub_self, mul_zero]
      rw [hpair_sum, Finset.sum_pair hpos, hdata'_pos₁, hdata'_pos₂] at h0
      simpa [δ₁, δ₂] using h0
    have hδ₂_neg : (δ₂ : ZMod 255) = -(δ₁ : ZMod 255) := by
      have : δ₂ = -δ₁ := by linarith
      rw [this, Int.cast_neg]
    rw [hδ₂_neg] at hsum_snd
    have hfactor : (((m - pos₁.val : ℕ) : ZMod 255) - ((m - pos₂.val : ℕ) : ZMod 255)) *
        (δ₁ : ZMod 255) = 0 := by
      linear_combination hsum_snd
    have hunit : IsUnit (δ₁ : ZMod 255) := by
      rw [hδ₁_eq]
      split_ifs
      · simpa using (two_pow_isUnit_zmod255 r₁.val).neg
      · simpa using two_pow_isUnit_zmod255 r₁.val
    have hdiff_zero : ((m - pos₁.val : ℕ) : ZMod 255) - ((m - pos₂.val : ℕ) : ZMod 255) = 0 :=
      (hunit.mul_left_eq_zero).mp hfactor
    have hmod_pos : (m - pos₁.val) % 255 = (m - pos₂.val) % 255 := by
      have heq' : ((m - pos₁.val : ℕ) : ZMod 255) = ((m - pos₂.val : ℕ) : ZMod 255) :=
        sub_eq_zero.mp hdiff_zero
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp heq'
    have hlt1 : m - pos₁.val ≤ 255 := by omega
    have hlt2 : m - pos₂.val ≤ 255 := by omega
    have hpos1 : 0 < m - pos₁.val := by omega
    have hpos2 : 0 < m - pos₂.val := by omega
    have heq_sub : m - pos₁.val = m - pos₂.val := by omega
    exact hpos (Fin.ext (by omega))

/-- Sharpness of the 255-byte threshold (`paper.md` line 259): at block length `256` bytes,
flipping bit `0` of byte `0` (`0 ↦ 1`) and bit `0` of byte `255` (`1 ↦ 0`) produces an
undetected two-bit error with identical Fletcher-16 checksum. -/
theorem fletcher16Fixed_two_bit_collision_at_256 :
    let data : FixedBytes 256 := Function.update (fun _ ↦ (0 : Byte)) (255 : Fin 256) (1 : Byte)
    let corrupted := flipByteAt (flipByteAt data (0 : Fin 256) 0) (255 : Fin 256) 0
    corrupted ≠ data ∧ fletcher16Fixed corrupted = fletcher16Fixed data := by
  intro data corrupted
  constructor
  · intro heq
    have h0 : corrupted (0 : Fin 256) = data (0 : Fin 256) := congrFun heq (0 : Fin 256)
    simp [corrupted, data, flipByteAt, flipBitByte] at h0
  · rw [fletcher16Fixed, fletcher16Fixed, fletcher16_eq_iff]
    have hlt1 := fletcher16Pair_lt corrupted.toList
    have hlt2 := fletcher16Pair_lt data.toList
    have hcor_zero : ∀ i : Fin 256, i ≠ 0 → i ≠ 255 → corrupted i = 0 := by
      intro i hi0 hi255
      simp [corrupted, data, flipByteAt, Function.update_of_ne hi0, Function.update_of_ne hi255]
    have hdat_zero : ∀ i : Fin 256, i ≠ 255 → data i = 0 := by
      intro i hi255
      simp [data, Function.update_of_ne hi255]
    have h1 : ((fletcher16Pair corrupted.toList).1 : ZMod 255) =
        ((fletcher16Pair data.toList).1 : ZMod 255) := by
      rw [fletcher16Fixed_fst_zmod, fletcher16Fixed_fst_zmod]
      have hcor : ∑ i : Fin 256, ((corrupted i).val : ZMod 255) = 1 := by
        rw [Finset.sum_eq_single (0 : Fin 256)]
        · simp [corrupted, data, flipByteAt, flipBitByte]
        · intro i _ hi
          by_cases h255 : i = 255
          · subst h255; simp [corrupted, data, flipByteAt, flipBitByte]
          · rw [hcor_zero i hi h255]; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      have hdat : ∑ i : Fin 256, ((data i).val : ZMod 255) = 1 := by
        rw [Finset.sum_eq_single (255 : Fin 256)]
        · simp [data]
        · intro i _ hi; rw [hdat_zero i hi]; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hcor, hdat]
    have h2 : ((fletcher16Pair corrupted.toList).2 : ZMod 255) =
        ((fletcher16Pair data.toList).2 : ZMod 255) := by
      rw [fletcher16Fixed_snd_zmod, fletcher16Fixed_snd_zmod]
      have hcor : ∑ i : Fin 256, ((256 - i.val : ℕ) : ZMod 255) *
          ((corrupted i).val : ZMod 255) = ((256 : ℕ) : ZMod 255) := by
        rw [Finset.sum_eq_single (0 : Fin 256)]
        · simp [corrupted, data, flipByteAt, flipBitByte]
        · intro i _ hi
          by_cases h255 : i = 255
          · subst h255; simp [corrupted, data, flipByteAt, flipBitByte]
          · rw [hcor_zero i hi h255]; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      have hdat : ∑ i : Fin 256, ((256 - i.val : ℕ) : ZMod 255) *
          ((data i).val : ZMod 255) = 1 := by
        rw [Finset.sum_eq_single (255 : Fin 256)]
        · simp [data]
        · intro i _ hi; rw [hdat_zero i hi]; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hcor, hdat]
      decide
    have h1' : (fletcher16Pair corrupted.toList).1 = (fletcher16Pair data.toList).1 := by
      have hc := (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
      rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1.1, Nat.mod_eq_of_lt hlt2.1] at hc
      exact hc
    have h2' : (fletcher16Pair corrupted.toList).2 = (fletcher16Pair data.toList).2 := by
      have hc := (ZMod.natCast_eq_natCast_iff _ _ _).mp h2
      rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1.2, Nat.mod_eq_of_lt hlt2.2] at hc
      exact hc
    exact Prod.ext h1' h2'

/-- Sharpness of single-byte detection: replacing byte `0x00` with `0xFF` produces an undetected
8-bit collision because `255 ≡ 0 (mod 255)`. -/
theorem fletcher16Fixed_zero_ff_collision :
    let d0 : FixedBytes 1 := fun _ ↦ ⟨0, by decide⟩
    let d1 : FixedBytes 1 := fun _ ↦ ⟨255, by decide⟩
    d1 ≠ d0 ∧ fletcher16Fixed d1 = fletcher16Fixed d0 := by
  refine ⟨?_, ?_⟩
  · intro h
    have := congrFun h 0
    simp at this
  · decide

end Papers.arxiv_2503_15881
