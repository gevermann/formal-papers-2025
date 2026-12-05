module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachith Dassanayaka, "Mixing Algorithm for
   Extending the Tiers of the Unapparent Information Send through the Audio Streams",
   arXiv:2502.12544, https://arxiv.org/abs/2502.12544. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Primitives.ByteString
import Mathlib.Data.List.GetD

/-!
# Audio Steganography Mixing Algorithm — Core Definitions

Core byte-level bit manipulation, capacity arithmetic, and the Regular and Excessive audio
steganography embedding, extraction, and removal algorithms from Section 3.4 and Section 4 of
Sachith Dassanayaka, *"Mixing Algorithm for Extending the Tiers of the Unapparent Information Send
through the Audio Streams"* (`arXiv:2502.12544`).

## Main definitions

* `Papers.arxiv_2502_12544.getLsb`, `Papers.arxiv_2502_12544.setLsb`,
  `Papers.arxiv_2502_12544.getBit7`, `Papers.arxiv_2502_12544.setBit7`: read and write the 8th
  (least significant) and 7th (second-least significant) bits of a `Cslib.Crypto.Byte`.
* `Papers.arxiv_2502_12544.HideMode`: the two hiding modes (`regular` and `excessive`).
* `Papers.arxiv_2502_12544.regularReserved`, `Papers.arxiv_2502_12544.excessiveReserved`,
  `Papers.arxiv_2502_12544.regularAdmissible`, `Papers.arxiv_2502_12544.excessiveAdmissible`:
  reserved-byte offsets (`R₁ = H + 41`, `R₂ = H + 21`) and capacity bounds.
* `Papers.arxiv_2502_12544.splitMessage`: splits an encrypted byte stream into halves `m₁`, `m₂`.
* `Papers.arxiv_2502_12544.embedRegular`, `Papers.arxiv_2502_12544.embedExcessive`,
  `Papers.arxiv_2502_12544.embed`: Regular, Excessive, and mode-dispatched embedding.
* `Papers.arxiv_2502_12544.extractRegular`, `Papers.arxiv_2502_12544.extractExcessive`,
  `Papers.arxiv_2502_12544.extract`: Regular, Excessive, and mode-dispatched extraction.
* `Papers.arxiv_2502_12544.removeRegular`, `Papers.arxiv_2502_12544.removeExcessive`,
  `Papers.arxiv_2502_12544.remove`: message deletion procedures.

## Main results

* `splitLen₁_add_splitLen₂`, `splitLen₂_le_splitLen₁`, `splitLen₁_of_even`, `splitLen₁_of_odd`,
  `splitLen₂_eq_div_two`: parity and length identities for the split message lengths `|m₁|`, `|m₂|`.
* `getLsb_setLsb`, `getBit7_setBit7`, `setLsb_getLsb`, `setBit7_setLsb_comm`,
  `natAbs_sub_setLsb_le`, `natAbs_sub_setBit7_setLsb_le`: bit-manipulation laws and bounds.
* `embed_take_header`, `readRegularSize_embedRegular`, `readExcessiveSize_embedExcessive`,
  `remove_take_header`, `readRegularSize_removeRegular`: header preservation and metadata readback.
-/

public section

namespace Papers.arxiv_2502_12544

open Cslib.Crypto Cslib.BitString

/-! ### Byte-level 8th-bit (LSB) and 7th-bit primitives (Section 3.4) -/

/-- Read the 8th (least significant, weight `2^0`) bit of a byte. -/
def getLsb (b : Byte) : Bool :=
  b.val.testBit 0

/-- Read the 7th (second-least significant, weight `2^1`) bit of a byte. -/
def getBit7 (b : Byte) : Bool :=
  b.val.testBit 1

/-- Set the 8th (least significant, weight `2^0`) bit of a byte, preserving all higher bits. -/
def setLsb (b : Byte) (bit : Bool) : Byte :=
  ⟨(b.val / 2) * 2 + bit.toNat, by
    have hb := b.isLt
    cases bit <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega⟩

/-- Set the 7th (second-least significant, weight `2^1`) bit of a byte, preserving the LSB and
all higher bits. -/
def setBit7 (b : Byte) (bit : Bool) : Byte :=
  ⟨(b.val / 4) * 4 + bit.toNat * 2 + b.val % 2, by
    have hb := b.isLt
    cases bit <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega⟩

/-- `getLsb` tests whether the unsigned byte value is odd. -/
theorem getLsb_eq_decide (b : Byte) : getLsb b = decide (b.val % 2 = 1) := by
  simp [getLsb, Nat.testBit_zero]

/-- `getBit7` tests whether `(b.val / 2) % 2 = 1`. -/
theorem getBit7_eq_decide (b : Byte) : getBit7 b = decide ((b.val / 2) % 2 = 1) := by
  simp [getBit7, Nat.testBit_succ, Nat.testBit_zero]

/-- Reading the LSB after `setLsb` recovers the written bit. -/
@[simp] theorem getLsb_setLsb (b : Byte) (bit : Bool) : getLsb (setLsb b bit) = bit := by
  rw [getLsb_eq_decide]
  cases bit <;> simp [setLsb]

/-- Writing the LSB does not disturb the 7th bit. -/
@[simp] theorem getBit7_setLsb (b : Byte) (bit : Bool) : getBit7 (setLsb b bit) = getBit7 b := by
  rw [getBit7_eq_decide, getBit7_eq_decide]
  have h : (setLsb b bit).val / 2 % 2 = b.val / 2 % 2 := by
    cases bit <;> simp only [setLsb, Bool.toNat_false, Bool.toNat_true] <;> omega
  rw [h]

/-- Reading the 7th bit after `setBit7` recovers the written bit. -/
@[simp] theorem getBit7_setBit7 (b : Byte) (bit : Bool) : getBit7 (setBit7 b bit) = bit := by
  rw [getBit7_eq_decide]
  cases bit
  · have h : (setBit7 b false).val / 2 % 2 = 0 := by
      simp only [setBit7, Bool.toNat_false]; omega
    simp [h]
  · have h : (setBit7 b true).val / 2 % 2 = 1 := by
      simp only [setBit7, Bool.toNat_true]; omega
    simp [h]

/-- Writing the 7th bit does not disturb the LSB. -/
@[simp] theorem getLsb_setBit7 (b : Byte) (bit : Bool) : getLsb (setBit7 b bit) = getLsb b := by
  rw [getLsb_eq_decide, getLsb_eq_decide]
  have h : (setBit7 b bit).val % 2 = b.val % 2 := by
    cases bit <;> simp only [setBit7, Bool.toNat_false, Bool.toNat_true] <;> omega
  rw [h]

/-- Writing the existing LSB leaves the byte unchanged (Section 4.1 conditional-write rule). -/
@[simp] theorem setLsb_getLsb (b : Byte) : setLsb b (getLsb b) = b := by
  apply Fin.ext
  rw [getLsb_eq_decide]
  by_cases h : b.val % 2 = 1
  · simp only [setLsb, h, decide_true, Bool.toNat_true]; omega
  · simp only [setLsb, h, decide_false, Bool.toNat_false]; omega

/-- Writing the existing 7th bit leaves the byte unchanged. -/
@[simp] theorem setBit7_getBit7 (b : Byte) : setBit7 b (getBit7 b) = b := by
  apply Fin.ext
  rw [getBit7_eq_decide]
  by_cases h : (b.val / 2) % 2 = 1
  · simp only [setBit7, h, decide_true, Bool.toNat_true]; omega
  · simp only [setBit7, h, decide_false, Bool.toNat_false]; omega

/-- Equivalence between `setLsb` and the conditional-write rule stated in Section 4.1: if the
carrier bit already matches the message bit, keep the byte unchanged; otherwise write the bit. -/
theorem setLsb_eq_cond_keep (b : Byte) (bit : Bool) :
    setLsb b bit = if getLsb b = bit then b else setLsb b bit := by
  split_ifs with h
  · rw [← h, setLsb_getLsb]
  · rfl

/-- Setting the 7th bit and setting the LSB commute. -/
theorem setBit7_setLsb_comm (b : Byte) (b8 b7 : Bool) :
    setBit7 (setLsb b b8) b7 = setLsb (setBit7 b b7) b8 := by
  apply Fin.ext
  cases b8 <;> cases b7 <;>
    simp only [setBit7, setLsb, Bool.toNat_false, Bool.toNat_true] <;> omega

/-- Setting the LSB twice keeps only the second bit. -/
@[simp] theorem setLsb_setLsb (b : Byte) (b₁ b₂ : Bool) :
    setLsb (setLsb b b₁) b₂ = setLsb b b₂ := by
  apply Fin.ext
  cases b₁ <;> cases b₂ <;> simp only [setLsb, Bool.toNat_false, Bool.toNat_true] <;> omega

/-- Setting the 7th bit twice keeps only the second bit. -/
@[simp] theorem setBit7_setBit7 (b : Byte) (b₁ b₂ : Bool) :
    setBit7 (setBit7 b b₁) b₂ = setBit7 b b₂ := by
  apply Fin.ext
  cases b₁ <;> cases b₂ <;> simp only [setBit7, Bool.toNat_false, Bool.toNat_true] <;> omega

/-- Setting the LSB preserves the upper 6 bits of the byte. -/
theorem highBits_setLsb (b : Byte) (bit : Bool) : (setLsb b bit).val / 4 = b.val / 4 := by
  cases bit <;> simp only [setLsb, Bool.toNat_false, Bool.toNat_true] <;> omega

/-- Setting the 7th bit preserves the upper 6 bits of the byte. -/
theorem highBits_setBit7 (b : Byte) (bit : Bool) : (setBit7 b bit).val / 4 = b.val / 4 := by
  cases bit <;> simp only [setBit7, Bool.toNat_false, Bool.toNat_true] <;> omega

/-- Modifying only the 8th bit (LSB) perturbs a byte's integer value by at most `1`. -/
theorem natAbs_sub_setLsb_le (b : Byte) (bit : Bool) :
    (((setLsb b bit).val : ℤ) - (b.val : ℤ)).natAbs ≤ 1 := by
  cases bit <;> simp only [setLsb, Bool.toNat_false, Bool.toNat_true] <;> omega

/-- Modifying only the 7th bit perturbs a byte's integer value by at most `2`. -/
theorem natAbs_sub_setBit7_le (b : Byte) (bit : Bool) :
    (((setBit7 b bit).val : ℤ) - (b.val : ℤ)).natAbs ≤ 2 := by
  cases bit <;> simp only [setBit7, Bool.toNat_false, Bool.toNat_true] <;> omega

/-- Modifying both the 8th bit (LSB) and 7th bit perturbs a byte's integer value by at most `3`. -/
theorem natAbs_sub_setBit7_setLsb_le (b : Byte) (b8 b7 : Bool) :
    (((setBit7 (setLsb b b8) b7).val : ℤ) - (b.val : ℤ)).natAbs ≤ 3 := by
  cases b8 <;> cases b7 <;>
    simp only [setBit7, setLsb, Bool.toNat_false, Bool.toNat_true] <;> omega

private theorem binaryWord_getElem_last {w a : ℕ} (hw : 0 < w) (ha : a < 2 ^ w) :
    (binaryWord w a)[w - 1]'(by rw [length_binaryWord ha]; omega) = a.testBit 0 := by
  have hlen : (binaryWord w a).length = w := length_binaryWord ha
  have htake : (binaryWord w a).take (w - 1) ++ [(binaryWord w a)[w - 1]'(by omega)] =
      binaryWord w a := by
    apply List.ext_getElem (by simp [hlen]; omega)
    intro i hi _
    by_cases hlt : i < w - 1
    · rw [List.getElem_append_left (by simp [hlen]; omega), List.getElem_take]
    · have heq : i = w - 1 := by simp [hlen] at hi; omega
      subst heq
      rw [List.getElem_append_right (by simp [hlen])]
      simp [hlen]
  have hval := congrArg binaryValue htake
  rw [binaryValue_snoc, binaryValue_binaryWord] at hval
  rw [Nat.testBit_zero]
  cases hbit : (binaryWord w a)[w - 1]'(by omega) <;>
    simp only [hbit, Bool.toNat_false, Bool.toNat_true] at hval ⊢
  · simp [show a % 2 = 0 by omega]
  · simp [show a % 2 = 1 by omega]

/-- Index `7` (the 8th bit in 1-indexed big-endian order) of `Cslib.Crypto.byteBitsBE b` is
`getLsb b`. -/
theorem byteBitsBE_getElem_seven (b : Byte) :
    (byteBitsBE b)[7]'(by rw [byteBitsBE, length_binaryWord b.isLt]; decide) = getLsb b := by
  simpa only [byteBitsBE, getLsb] using binaryWord_getElem_last (w := 8) (by decide) b.isLt

/-- Index `6` (the 7th bit in 1-indexed big-endian order) of `Cslib.Crypto.byteBitsBE b` is
`getBit7 b`. -/
theorem byteBitsBE_getElem_six (b : Byte) :
    (byteBitsBE b)[6]'(by rw [byteBitsBE, length_binaryWord b.isLt]; decide) = getBit7 b := by
  have hlen : (byteBitsBE b).length = 8 := length_binaryWord b.isLt
  have hsplit : (byteBitsBE b).take 6 ++
      [(byteBitsBE b)[6]'(by omega), (byteBitsBE b)[7]'(by omega)] = byteBitsBE b := by
    apply List.ext_getElem (by simp [hlen])
    intro i hi _
    by_cases hlt : i < 6
    · rw [List.getElem_append_left (by simp [hlen]; omega), List.getElem_take]
    · rw [List.getElem_append_right (by simp [hlen]; omega)]
      have hlen6 : ((byteBitsBE b).take 6).length = 6 := by simp [hlen]
      have : i = 6 ∨ i = 7 := by simp [hlen] at hi; omega
      rcases this with rfl | rfl <;> simp [hlen6]
  have hval := congrArg binaryValue hsplit
  have hstep : binaryValue ((byteBitsBE b).take 6 ++
      [(byteBitsBE b)[6]'(by omega), (byteBitsBE b)[7]'(by omega)]) =
      2 * (2 * binaryValue ((byteBitsBE b).take 6) +
        ((byteBitsBE b)[6]'(by omega)).toNat) +
        ((byteBitsBE b)[7]'(by omega)).toNat := by
    rw [show (byteBitsBE b).take 6 ++
        [(byteBitsBE b)[6]'(by omega), (byteBitsBE b)[7]'(by omega)] =
        ((byteBitsBE b).take 6 ++ [(byteBitsBE b)[6]'(by omega)]) ++
        [(byteBitsBE b)[7]'(by omega)] by rw [List.append_assoc]; rfl,
      binaryValue_snoc, binaryValue_snoc]
  rw [hstep, show binaryValue (byteBitsBE b) = b.val from binaryValue_binaryWord 8 b.val] at hval
  rw [getBit7_eq_decide]
  cases h6 : (byteBitsBE b)[6]'(by omega) <;>
    cases h7' : (byteBitsBE b)[7]'(by omega) <;>
    simp only [h6, h7', Bool.toNat_false, Bool.toNat_true] at hval ⊢
  · simp [show (b.val / 2) % 2 = 0 by omega]
  · simp [show (b.val / 2) % 2 = 0 by omega]
  · simp [show (b.val / 2) % 2 = 1 by omega]
  · simp [show (b.val / 2) % 2 = 1 by omega]

/-- Big-endian byte serialization `Cslib.Crypto.bytesToBitsBE` is injective. -/
theorem bytesToBitsBE_injective {X Y : List Byte} (h : bytesToBitsBE X = bytesToBitsBE Y) :
    X = Y := by
  induction X generalizing Y with
  | nil =>
    cases Y with
    | nil => rfl
    | cons y Y =>
      have hlen := congrArg List.length h
      simp [bytesToBitsBE, byteBitsBE, length_binaryWord y.isLt] at hlen
      omega
  | cons x X ih =>
    cases Y with
    | nil =>
      have hlen := congrArg List.length h
      simp [bytesToBitsBE, byteBitsBE, length_binaryWord x.isLt] at hlen
    | cons y Y =>
      have hx : (byteBitsBE x).length = 8 := length_binaryWord x.isLt
      have hy : (byteBitsBE y).length = 8 := length_binaryWord y.isLt
      have h1 : byteBitsBE x = byteBitsBE y := by
        have ht := congrArg (List.take 8) h
        simpa [bytesToBitsBE, List.take_append_of_le_length hx.symm.le,
          List.take_append_of_le_length hy.symm.le, List.take_of_length_le hx.le,
          List.take_of_length_le hy.le] using ht
      have h2 : bytesToBitsBE X = bytesToBitsBE Y := by
        have hd := congrArg (List.drop 8) h
        simpa [bytesToBitsBE, List.drop_append_of_le_length hx.symm.le,
          List.drop_append_of_le_length hy.symm.le, List.drop_of_length_le hx.le,
          List.drop_of_length_le hy.le] using hd
      have hxy : x = y := by
        have := congrArg byteOfBitsBE h1
        simpa only [byteOfBitsBE_byteBitsBE] using this
      exact congrArg₂ List.cons hxy (ih h2)

/-- Reconstructing `X.length` big-endian bytes from `bytesToBitsBE X` recovers `X`. -/
theorem bitsToFixedBytesBE_bytesToBitsBE (X : List Byte) :
    (bitsToFixedBytesBE X.length (bytesToBitsBE X)).toList = X :=
  bytesToBitsBE_injective
    (bytesToBitsBE_bitsToFixedBytesBE X.length (bytesToBitsBE X) (length_bytesToBitsBE X))

/-- Big-endian 4-byte (`32`-bit) bit serialization of a message byte length `m`. -/
def encodeSizeBits (m : ℕ) : List Bool :=
  bytesToBitsBE (natToFixedBytesBE 4 m).toList

/-- `encodeSizeBits m` always has length `32`. -/
@[simp] theorem length_encodeSizeBits (m : ℕ) : (encodeSizeBits m).length = 32 := by
  simp [encodeSizeBits]

/-- Decoding `encodeSizeBits m` recovers `m` whenever `m < 2 ^ 32`. -/
theorem binaryValue_encodeSizeBits {m : ℕ} (hm : m < 2 ^ 32) :
    binaryValue (encodeSizeBits m) = m := by
  rw [encodeSizeBits, bytesToBitsBE_natToFixedBytesBE, binaryValue_binaryWord]
  exact Nat.mod_eq_of_lt hm

/-! ### Hiding modes, reserved bytes, capacity bounds, and stream splitting (Section 4) -/

/-- The two hiding modes of Section 4 (`regular` uses binary `1` and 1 bit/byte; `excessive` uses
binary `0` and 2 bits/byte). -/
inductive HideMode where
  /-- Regular mode: binary indicator `1`, 1 bit per carrier byte via LSB. -/
  | regular
  /-- Excessive mode: binary indicator `0`, 2 bits per carrier byte via LSB and 7th bit. -/
  | excessive
  deriving DecidableEq, Repr

namespace HideMode

/-- Binary flag stored in the LSB of byte `H` (1-indexed `H + 1`): `true` for Regular (`1`),
`false` for Excessive (`0`). -/
def toBit : HideMode → Bool
  | .regular => true
  | .excessive => false

/-- Recover the hiding mode from the LSB of byte `H`. -/
def ofBit : Bool → HideMode
  | true => .regular
  | false => .excessive

/-- `toBit` followed by `ofBit` is the identity. -/
@[simp] theorem ofBit_toBit (mode : HideMode) : ofBit (toBit mode) = mode := by
  cases mode <;> rfl

/-- `ofBit` followed by `toBit` is the identity. -/
@[simp] theorem toBit_ofBit (b : Bool) : toBit (ofBit b) = b := by
  cases b <;> rfl

end HideMode

/-- Reserved header + metadata bytes for Regular mode: `R₁ = H + 1 + 8 + 32 = H + 41`
(Section 4.2 summary). -/
def regularReserved (H : ℕ) : ℕ := H + 41

/-- Reserved header + metadata bytes for Excessive mode: `R₂ = H + 1 + 4 + 16 = H + 21`
(Section 4.2 summary). -/
def excessiveReserved (H : ℕ) : ℕ := H + 21

/-- Reserved header + metadata bytes for a given mode. -/
def HideMode.reserved : HideMode → ℕ → ℕ
  | .regular, H => regularReserved H
  | .excessive, H => excessiveReserved H

/-- `regularReserved H` exceeds `excessiveReserved H` by `20` bytes. -/
theorem regularReserved_eq_excessiveReserved_add (H : ℕ) :
    regularReserved H = excessiveReserved H + 20 := by
  rfl

/-- Byte length of the first split stream `m₁`: `n` when `m = 2n`, and `n + 1` when `m = 2n + 1`. -/
def splitLen₁ (m : ℕ) : ℕ := (m + 1) / 2

/-- Byte length of the second split stream `m₂`: `n = m / 2`. -/
def splitLen₂ (m : ℕ) : ℕ := m / 2

/-- Split an encrypted byte stream into `(m₁, m₂)` where `|m₁| = |m₂|` if the length is even and
`|m₁| = |m₂| + 1` if odd (Section 4.1). -/
def splitMessage (ct : List Byte) : List Byte × List Byte :=
  (ct.take (splitLen₁ ct.length), ct.drop (splitLen₁ ct.length))

/-- Length of the first half `m₁` produced by `splitMessage`. -/
@[simp] theorem length_splitMessage_fst (ct : List Byte) :
    (splitMessage ct).1.length = splitLen₁ ct.length := by
  simp only [splitMessage, List.length_take, splitLen₁]
  omega

/-- Length of the second half `m₂` produced by `splitMessage`. -/
@[simp] theorem length_splitMessage_snd (ct : List Byte) :
    (splitMessage ct).2.length = splitLen₂ ct.length := by
  simp only [splitMessage, List.length_drop, splitLen₁, splitLen₂]
  omega

/-- Concatenating the two split streams recovers the full encrypted message. -/
@[simp] theorem splitMessage_append (ct : List Byte) :
    (splitMessage ct).1 ++ (splitMessage ct).2 = ct :=
  List.take_append_drop _ ct

/-- For an even-length ciphertext, `m₁` and `m₂` have equal byte lengths. -/
theorem splitMessage_length_eq_of_even {ct : List Byte} (heven : ct.length % 2 = 0) :
    (splitMessage ct).1.length = (splitMessage ct).2.length := by
  simp only [length_splitMessage_fst, length_splitMessage_snd, splitLen₁, splitLen₂]
  omega

/-- For an odd-length ciphertext, `m₁` has one more byte than `m₂`. -/
theorem splitMessage_length_eq_add_one_of_odd {ct : List Byte} (hodd : ct.length % 2 = 1) :
    (splitMessage ct).1.length = (splitMessage ct).2.length + 1 := by
  simp only [length_splitMessage_fst, length_splitMessage_snd, splitLen₁, splitLen₂]
  omega

/-- Exact number of carrier payload bytes spanned by Regular mode for an `m`-byte ciphertext:
`0` for `m = 0`, `8m` for even `m > 0`, and `8m + 7` for odd `m`. -/
def regularPayloadSpan (m : ℕ) : ℕ :=
  if m = 0 then 0 else if m % 2 = 0 then 8 * m else 8 * m + 7

/-- Exact number of carrier payload bytes spanned by Excessive mode for an `m`-byte ciphertext:
`8 * ((m + 1) / 2)` (`4m` for even `m`, `4m + 4` for odd `m`). -/
def excessivePayloadSpan (m : ℕ) : ℕ :=
  8 * splitLen₁ m

/-- Tight minimum carrier length required for Regular mode to embed an `m`-byte ciphertext after
an `H`-byte header. -/
def regularMinCarrierLen (H m : ℕ) : ℕ :=
  regularReserved H + regularPayloadSpan m

/-- Tight minimum carrier length required for Excessive mode to embed an `m`-byte ciphertext after
an `H`-byte header. -/
def excessiveMinCarrierLen (H m : ℕ) : ℕ :=
  excessiveReserved H + excessivePayloadSpan m

/-- Tight minimum carrier length required for the given hiding mode. -/
def HideMode.minCarrierLen : HideMode → ℕ → ℕ → ℕ
  | .regular, H, m => regularMinCarrierLen H m
  | .excessive, H, m => excessiveMinCarrierLen H m

/-- Paper's Section 4.1 capacity admissibility condition for Regular mode:
`(M - R₁) / 8 > m` (with `R₁ ≤ M`). -/
def regularAdmissible (M H m : ℕ) : Prop :=
  regularReserved H ≤ M ∧ m < (M - regularReserved H) / 8

/-- Paper's Section 4.1 / 4.2 capacity admissibility condition for Excessive mode:
`(M - R₂) / 4 > m` (with `R₂ ≤ M`). -/
def excessiveAdmissible (M H m : ℕ) : Prop :=
  excessiveReserved H ≤ M ∧ m < (M - excessiveReserved H) / 4

/-- Paper's capacity admissibility condition for the given hiding mode. -/
def admissible : HideMode → ℕ → ℕ → ℕ → Prop
  | .regular, M, H, m => regularAdmissible M H m
  | .excessive, M, H, m => excessiveAdmissible M H m

/-- Arithmetic characterization of `regularAdmissible`. -/
theorem regularAdmissible_iff (M H m : ℕ) :
    regularAdmissible M H m ↔ H + 41 + 8 * (m + 1) ≤ M := by
  simp only [regularAdmissible, regularReserved]
  omega

/-- Arithmetic characterization of `excessiveAdmissible`. -/
theorem excessiveAdmissible_iff (M H m : ℕ) :
    excessiveAdmissible M H m ↔ H + 21 + 4 * (m + 1) ≤ M := by
  simp only [excessiveAdmissible, excessiveReserved]
  omega

/-- `regularAdmissible` implies the tight carrier-length bound `regularMinCarrierLen H m ≤ M`. -/
theorem regularMinCarrierLen_le_of_admissible {M H m : ℕ} (h : regularAdmissible M H m) :
    regularMinCarrierLen H m ≤ M := by
  rw [regularAdmissible_iff] at h
  simp only [regularMinCarrierLen, regularReserved, regularPayloadSpan]
  split_ifs <;> omega

/-- `excessiveAdmissible` implies the tight carrier-length bound
`excessiveMinCarrierLen H m ≤ M`. -/
theorem excessiveMinCarrierLen_le_of_admissible {M H m : ℕ} (h : excessiveAdmissible M H m) :
    excessiveMinCarrierLen H m ≤ M := by
  rw [excessiveAdmissible_iff] at h
  simp only [excessiveMinCarrierLen, excessiveReserved, excessivePayloadSpan, splitLen₁]
  omega

/-- `admissible mode` implies `mode.minCarrierLen H m ≤ M`. -/
theorem minCarrierLen_le_of_admissible {mode : HideMode} {M H m : ℕ}
    (h : admissible mode M H m) : mode.minCarrierLen H m ≤ M := by
  cases mode with
  | regular => exact regularMinCarrierLen_le_of_admissible h
  | excessive => exact excessiveMinCarrierLen_le_of_admissible h

/-! ### Embedding algorithms (Sections 4.1.1 and 4.1.2) -/

/-- Regular Type embedding (Section 4.1.1): preserves bytes `0 .. H - 1`, writes mode bit `1`
into LSB of byte `H`, writes the 8 bits of `fmt` into LSBs of bytes `H + 1 .. H + 8`, writes the
32 bits of `ct.length` into LSBs of bytes `H + 9 .. H + 40`, and interleaves `m₁` (even offsets)
and `m₂` (odd offsets) in LSBs starting at byte `R₁ = H + 41`. -/
def embedRegular (H : ℕ) (cover : List Byte) (fmt : Byte) (ct : List Byte) : List Byte :=
  let fmtBits := byteBitsBE fmt
  let sizeBits := encodeSizeBits ct.length
  let halves := splitMessage ct
  let m1Bits := bytesToBitsBE halves.1
  let m2Bits := bytesToBitsBE halves.2
  cover.mapIdx fun i b =>
    if i < H then b
    else if i = H then setLsb b true
    else if i < H + 9 then setLsb b (fmtBits.getD (i - (H + 1)) false)
    else if i < H + 41 then setLsb b (sizeBits.getD (i - (H + 9)) false)
    else
      let off := i - (H + 41)
      if off % 2 = 0 ∧ off / 2 < m1Bits.length then
        setLsb b (m1Bits.getD (off / 2) false)
      else if off % 2 = 1 ∧ off / 2 < m2Bits.length then
        setLsb b (m2Bits.getD (off / 2) false)
      else b

/-- Excessive Type embedding (Section 4.1.2, with payload starting at `R₂ = H + 21` so that the
16-byte size field `H + 5 .. H + 20` is not overwritten): preserves bytes `0 .. H - 1`, writes
mode bit `0` into LSB of byte `H`, stores `fmt` in 4 bytes (4 bits in LSB, 4 in 7th bit), stores
`ct.length` in 16 bytes (16 bits in LSB, 16 in 7th bit), and writes `m₁` into LSB and `m₂` into
the 7th bit starting at byte `R₂ = H + 21`. -/
def embedExcessive (H : ℕ) (cover : List Byte) (fmt : Byte) (ct : List Byte) : List Byte :=
  let fmtBits := byteBitsBE fmt
  let sizeBits := encodeSizeBits ct.length
  let halves := splitMessage ct
  let m1Bits := bytesToBitsBE halves.1
  let m2Bits := bytesToBitsBE halves.2
  cover.mapIdx fun i b =>
    if i < H then b
    else if i = H then setLsb b false
    else if i < H + 5 then
      let j := i - (H + 1)
      setBit7 (setLsb b (fmtBits.getD j false)) (fmtBits.getD (j + 4) false)
    else if i < H + 21 then
      let j := i - (H + 5)
      setBit7 (setLsb b (sizeBits.getD j false)) (sizeBits.getD (j + 16) false)
    else
      let k := i - (H + 21)
      let b₁ := if k < m1Bits.length then setLsb b (m1Bits.getD k false) else b
      if k < m2Bits.length then setBit7 b₁ (m2Bits.getD k false) else b₁

/-- Mode-dispatched audio steganography embedding (Section 4.1). -/
def embed : HideMode → ℕ → List Byte → Byte → List Byte → List Byte
  | .regular, H, cover, fmt, ct => embedRegular H cover fmt ct
  | .excessive, H, cover, fmt, ct => embedExcessive H cover fmt ct

/-- `embedRegular` preserves the exact byte length of the cover audio stream. -/
@[simp] theorem length_embedRegular (H : ℕ) (cover : List Byte) (fmt : Byte) (ct : List Byte) :
    (embedRegular H cover fmt ct).length = cover.length := by
  simp [embedRegular]

/-- `embedExcessive` preserves the exact byte length of the cover audio stream. -/
@[simp] theorem length_embedExcessive (H : ℕ) (cover : List Byte) (fmt : Byte) (ct : List Byte) :
    (embedExcessive H cover fmt ct).length = cover.length := by
  simp [embedExcessive]

/-- `embed` preserves the exact byte length of the cover audio stream in both modes. -/
@[simp] theorem length_embed (mode : HideMode) (H : ℕ) (cover : List Byte) (fmt : Byte)
    (ct : List Byte) : (embed mode H cover fmt ct).length = cover.length := by
  cases mode <;> simp [embed]

/-- `embedRegular` leaves every header byte (`i < H`) completely unmodified. -/
theorem embedRegular_getElem_of_lt {H : ℕ} {cover : List Byte} {fmt : Byte} {ct : List Byte}
    {i : ℕ} (hi : i < cover.length) (hH : i < H) :
    (embedRegular H cover fmt ct)[i]'(by simp [hi]) = cover[i] := by
  simp [embedRegular, hH]

/-- `embedExcessive` leaves every header byte (`i < H`) completely unmodified. -/
theorem embedExcessive_getElem_of_lt {H : ℕ} {cover : List Byte} {fmt : Byte} {ct : List Byte}
    {i : ℕ} (hi : i < cover.length) (hH : i < H) :
    (embedExcessive H cover fmt ct)[i]'(by simp [hi]) = cover[i] := by
  simp [embedExcessive, hH]

/-- Both embedding modes preserve the first `H` header bytes verbatim (Section 4). -/
theorem embed_take_header (mode : HideMode) (H : ℕ) (cover : List Byte) (fmt : Byte)
    (ct : List Byte) : (embed mode H cover fmt ct).take H = cover.take H := by
  apply List.ext_getElem (by simp)
  intro i hi _
  have hiH : i < H := by simp at hi; omega
  have hic : i < cover.length := by simp at hi; omega
  simp only [List.getElem_take]
  cases mode with
  | regular => exact embedRegular_getElem_of_lt hic hiH
  | excessive => exact embedExcessive_getElem_of_lt hic hiH

/-- Mode byte written by `embedRegular` at index `H`. -/
theorem embedRegular_getElem_mode {H : ℕ} {cover : List Byte} {fmt : Byte} {ct : List Byte}
    (hH : H < cover.length) :
    (embedRegular H cover fmt ct)[H]'(by simp [hH]) = setLsb cover[H] true := by
  simp [embedRegular]

/-- Mode byte written by `embedExcessive` at index `H`. -/
theorem embedExcessive_getElem_mode {H : ℕ} {cover : List Byte} {fmt : Byte} {ct : List Byte}
    (hH : H < cover.length) :
    (embedExcessive H cover fmt ct)[H]'(by simp [hH]) = setLsb cover[H] false := by
  simp [embedExcessive]

/-- Format byte written by `embedRegular` at index `H + 1 + j` (`j < 8`). -/
theorem embedRegular_getElem_fmt {H : ℕ} {cover : List Byte} {fmt : Byte} {ct : List Byte}
    {j : ℕ} (hj : j < 8) (hcov : H + 1 + j < cover.length) :
    (embedRegular H cover fmt ct)[H + 1 + j]'(by simp [hcov]) =
      setLsb cover[H + 1 + j] ((byteBitsBE fmt).getD j false) := by
  simp only [embedRegular, List.getElem_mapIdx]
  have h1 : ¬ (H + 1 + j < H) := by omega
  have h2 : H + 1 + j ≠ H := by omega
  have h3 : H + 1 + j < H + 9 := by omega
  simp only [h1, ↓reduceIte, h2, h3, Nat.add_sub_cancel_left]

/-- Size byte written by `embedRegular` at index `H + 9 + j` (`j < 32`). -/
theorem embedRegular_getElem_size {H : ℕ} {cover : List Byte} {fmt : Byte} {ct : List Byte}
    {j : ℕ} (hj : j < 32) (hcov : H + 9 + j < cover.length) :
    (embedRegular H cover fmt ct)[H + 9 + j]'(by simp [hcov]) =
      setLsb cover[H + 9 + j] ((encodeSizeBits ct.length).getD j false) := by
  simp only [embedRegular, List.getElem_mapIdx]
  have h1 : ¬ (H + 9 + j < H) := by omega
  have h2 : H + 9 + j ≠ H := by omega
  have h3 : ¬ (H + 9 + j < H + 9) := by omega
  have h4 : H + 9 + j < H + 41 := by omega
  simp only [h1, ↓reduceIte, h2, h3, h4, Nat.add_sub_cancel_left]

/-- First-half (`m₁`) payload byte written by `embedRegular` at index `H + 41 + 2 * k`. -/
theorem embedRegular_getElem_m1 {H : ℕ} {cover : List Byte} {fmt : Byte} {ct : List Byte}
    {k : ℕ} (hk : k < 8 * splitLen₁ ct.length) (hcov : H + 41 + 2 * k < cover.length) :
    (embedRegular H cover fmt ct)[H + 41 + 2 * k]'(by simp [hcov]) =
      setLsb cover[H + 41 + 2 * k] ((bytesToBitsBE (splitMessage ct).1).getD k false) := by
  simp only [embedRegular, List.getElem_mapIdx]
  have h1 : ¬ (H + 41 + 2 * k < H) := by omega
  have h2 : H + 41 + 2 * k ≠ H := by omega
  have h3 : ¬ (H + 41 + 2 * k < H + 9) := by omega
  have h4 : ¬ (H + 41 + 2 * k < H + 41) := by omega
  have hlen : (bytesToBitsBE (splitMessage ct).1).length = 8 * splitLen₁ ct.length := by
    simp
  have hmod : (H + 41 + 2 * k - (H + 41)) % 2 = 0 := by omega
  have hdiv : (H + 41 + 2 * k - (H + 41)) / 2 = k := by omega
  simp only [h1, ↓reduceIte, h2, h3, h4, hmod, hdiv, hlen, hk, and_self]

/-- Second-half (`m₂`) payload byte written by `embedRegular` at index `H + 41 + 2 * k + 1`. -/
theorem embedRegular_getElem_m2 {H : ℕ} {cover : List Byte} {fmt : Byte} {ct : List Byte}
    {k : ℕ} (hk : k < 8 * splitLen₂ ct.length) (hcov : H + 41 + 2 * k + 1 < cover.length) :
    (embedRegular H cover fmt ct)[H + 41 + 2 * k + 1]'(by simp [hcov]) =
      setLsb cover[H + 41 + 2 * k + 1] ((bytesToBitsBE (splitMessage ct).2).getD k false) := by
  simp only [embedRegular, List.getElem_mapIdx]
  have h1 : ¬ (H + 41 + 2 * k + 1 < H) := by omega
  have h2 : H + 41 + 2 * k + 1 ≠ H := by omega
  have h3 : ¬ (H + 41 + 2 * k + 1 < H + 9) := by omega
  have h4 : ¬ (H + 41 + 2 * k + 1 < H + 41) := by omega
  have hlen : (bytesToBitsBE (splitMessage ct).2).length = 8 * splitLen₂ ct.length := by
    simp
  have hmod1 : (H + 41 + 2 * k + 1 - (H + 41)) % 2 = 1 := by omega
  have hdiv : (H + 41 + 2 * k + 1 - (H + 41)) / 2 = k := by omega
  simp only [h1, ↓reduceIte, h2, h3, h4, hmod1, Nat.one_ne_zero, false_and, hdiv, hlen, hk,
    and_self]

/-- Every byte beyond the Regular payload span (`i ≥ regularMinCarrierLen H ct.length`) is left
completely unchanged by `embedRegular`. -/
theorem embedRegular_getElem_of_ge {H : ℕ} {cover : List Byte} {fmt : Byte} {ct : List Byte}
    {i : ℕ} (hi : i < cover.length) (hge : regularMinCarrierLen H ct.length ≤ i) :
    (embedRegular H cover fmt ct)[i]'(by simp [hi]) = cover[i] := by
  simp only [embedRegular, List.getElem_mapIdx]
  simp only [regularMinCarrierLen, regularReserved, regularPayloadSpan] at hge
  have h1 : ¬ (i < H) := by split_ifs at hge <;> omega
  have h2 : i ≠ H := by split_ifs at hge <;> omega
  have h3 : ¬ (i < H + 9) := by split_ifs at hge <;> omega
  have h4 : ¬ (i < H + 41) := by split_ifs at hge <;> omega
  have hlen1 : (bytesToBitsBE (splitMessage ct).1).length = 8 * splitLen₁ ct.length := by simp
  have hlen2 : (bytesToBitsBE (splitMessage ct).2).length = 8 * splitLen₂ ct.length := by simp
  have hn1 : ¬ ((i - (H + 41)) % 2 = 0 ∧ (i - (H + 41)) / 2 < 8 * splitLen₁ ct.length) := by
    simp only [splitLen₁]; split_ifs at hge <;> omega
  have hn2 : ¬ ((i - (H + 41)) % 2 = 1 ∧ (i - (H + 41)) / 2 < 8 * splitLen₂ ct.length) := by
    simp only [splitLen₂]; split_ifs at hge <;> omega
  simp only [h1, ↓reduceIte, h2, h3, h4, hlen1, hlen2, hn1, hn2]

/-- Any odd-offset payload byte past the end of `m₂` is left completely unchanged by
`embedRegular`. -/
theorem embedRegular_getElem_odd_gap {H : ℕ} {cover : List Byte} {fmt : Byte} {ct : List Byte}
    {i : ℕ} (hi : i < cover.length) (hge : H + 41 ≤ i) (hodd : (i - (H + 41)) % 2 = 1)
    (hgt : 8 * splitLen₂ ct.length ≤ (i - (H + 41)) / 2) :
    (embedRegular H cover fmt ct)[i]'(by simp [hi]) = cover[i] := by
  simp only [embedRegular, List.getElem_mapIdx]
  have h1 : ¬ (i < H) := by omega
  have h2 : i ≠ H := by omega
  have h3 : ¬ (i < H + 9) := by omega
  have h4 : ¬ (i < H + 41) := by omega
  have hlen2 : (bytesToBitsBE (splitMessage ct).2).length = 8 * splitLen₂ ct.length := by simp
  have hlt2 : ¬ ((i - (H + 41)) / 2 < 8 * splitLen₂ ct.length) := by omega
  simp only [h1, ↓reduceIte, h2, h3, h4, hodd, Nat.one_ne_zero, false_and, hlen2, hlt2, and_false]

/-- Every byte produced by `embedRegular` is either unchanged or obtained by a single `setLsb`. -/
theorem embedRegular_getElem_eq_or_setLsb (H : ℕ) (cover : List Byte) (fmt : Byte) (ct : List Byte)
    (i : ℕ) (hi : i < cover.length) :
    (embedRegular H cover fmt ct)[i]'(by simp [hi]) = cover[i] ∨
      ∃ bit : Bool, (embedRegular H cover fmt ct)[i]'(by simp [hi]) = setLsb cover[i] bit := by
  simp only [embedRegular, List.getElem_mapIdx]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr ⟨true, rfl⟩
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl rfl

/-- Format byte written by `embedExcessive` at index `H + 1 + j` (`j < 4`). -/
theorem embedExcessive_getElem_fmt {H : ℕ} {cover : List Byte} {fmt : Byte} {ct : List Byte}
    {j : ℕ} (hj : j < 4) (hcov : H + 1 + j < cover.length) :
    (embedExcessive H cover fmt ct)[H + 1 + j]'(by simp [hcov]) =
      setBit7 (setLsb cover[H + 1 + j] ((byteBitsBE fmt).getD j false))
        ((byteBitsBE fmt).getD (j + 4) false) := by
  simp only [embedExcessive, List.getElem_mapIdx]
  have h1 : ¬ (H + 1 + j < H) := by omega
  have h2 : H + 1 + j ≠ H := by omega
  have h3 : H + 1 + j < H + 5 := by omega
  simp only [h1, ↓reduceIte, h2, h3, Nat.add_sub_cancel_left]

/-- Size byte written by `embedExcessive` at index `H + 5 + j` (`j < 16`). -/
theorem embedExcessive_getElem_size {H : ℕ} {cover : List Byte} {fmt : Byte} {ct : List Byte}
    {j : ℕ} (hj : j < 16) (hcov : H + 5 + j < cover.length) :
    (embedExcessive H cover fmt ct)[H + 5 + j]'(by simp [hcov]) =
      setBit7 (setLsb cover[H + 5 + j] ((encodeSizeBits ct.length).getD j false))
        ((encodeSizeBits ct.length).getD (j + 16) false) := by
  simp only [embedExcessive, List.getElem_mapIdx]
  have h1 : ¬ (H + 5 + j < H) := by omega
  have h2 : H + 5 + j ≠ H := by omega
  have h3 : ¬ (H + 5 + j < H + 5) := by omega
  have h4 : H + 5 + j < H + 21 := by omega
  simp only [h1, ↓reduceIte, h2, h3, h4, Nat.add_sub_cancel_left]

/-- Payload byte written by `embedExcessive` at index `H + 21 + k` when both `m₁` and `m₂` cover
bit position `k` (`k < 8 * splitLen₂ ct.length`). -/
theorem embedExcessive_getElem_payload_both {H : ℕ} {cover : List Byte} {fmt : Byte}
    {ct : List Byte} {k : ℕ} (hk : k < 8 * splitLen₂ ct.length)
    (hcov : H + 21 + k < cover.length) :
    (embedExcessive H cover fmt ct)[H + 21 + k]'(by simp [hcov]) =
      setBit7 (setLsb cover[H + 21 + k] ((bytesToBitsBE (splitMessage ct).1).getD k false))
        ((bytesToBitsBE (splitMessage ct).2).getD k false) := by
  simp only [embedExcessive, List.getElem_mapIdx]
  have h1 : ¬ (H + 21 + k < H) := by omega
  have h2 : H + 21 + k ≠ H := by omega
  have h3 : ¬ (H + 21 + k < H + 5) := by omega
  have h4 : ¬ (H + 21 + k < H + 21) := by omega
  have hlen1 : (bytesToBitsBE (splitMessage ct).1).length = 8 * splitLen₁ ct.length := by simp
  have hlen2 : (bytesToBitsBE (splitMessage ct).2).length = 8 * splitLen₂ ct.length := by simp
  have hk1 : k < 8 * splitLen₁ ct.length := by
    simp only [splitLen₁, splitLen₂] at hk ⊢; omega
  simp only [h1, ↓reduceIte, h2, h3, h4, Nat.add_sub_cancel_left, hlen1, hlen2, hk1, hk]

/-- Payload byte written by `embedExcessive` at index `H + 21 + k` when `k` lies in the extra
odd-length tail of `m₁` (`8 * splitLen₂ ct.length ≤ k < 8 * splitLen₁ ct.length`): only the LSB is
modified and the 7th bit is untouched. -/
theorem embedExcessive_getElem_payload_m1_only {H : ℕ} {cover : List Byte} {fmt : Byte}
    {ct : List Byte} {k : ℕ} (hk1 : k < 8 * splitLen₁ ct.length)
    (hk2 : 8 * splitLen₂ ct.length ≤ k) (hcov : H + 21 + k < cover.length) :
    (embedExcessive H cover fmt ct)[H + 21 + k]'(by simp [hcov]) =
      setLsb cover[H + 21 + k] ((bytesToBitsBE (splitMessage ct).1).getD k false) := by
  simp only [embedExcessive, List.getElem_mapIdx]
  have h1 : ¬ (H + 21 + k < H) := by omega
  have h2 : H + 21 + k ≠ H := by omega
  have h3 : ¬ (H + 21 + k < H + 5) := by omega
  have h4 : ¬ (H + 21 + k < H + 21) := by omega
  have hlen1 : (bytesToBitsBE (splitMessage ct).1).length = 8 * splitLen₁ ct.length := by simp
  have hlen2 : (bytesToBitsBE (splitMessage ct).2).length = 8 * splitLen₂ ct.length := by simp
  have hnk2 : ¬ (k < 8 * splitLen₂ ct.length) := by omega
  simp only [h1, ↓reduceIte, h2, h3, h4, Nat.add_sub_cancel_left, hlen1, hlen2, hk1, hnk2]

/-- LSB of payload byte `H + 21 + k` written by `embedExcessive` (`k < 8 * splitLen₁ ct.length`). -/
theorem getLsb_embedExcessive_payload {H : ℕ} {cover : List Byte} {fmt : Byte} {ct : List Byte}
    {k : ℕ} (hk : k < 8 * splitLen₁ ct.length) (hcov : H + 21 + k < cover.length) :
    getLsb ((embedExcessive H cover fmt ct)[H + 21 + k]'(by simp [hcov])) =
      (bytesToBitsBE (splitMessage ct).1).getD k false := by
  by_cases hk2 : k < 8 * splitLen₂ ct.length
  · rw [embedExcessive_getElem_payload_both hk2 hcov, getLsb_setBit7, getLsb_setLsb]
  · rw [embedExcessive_getElem_payload_m1_only hk (by omega) hcov, getLsb_setLsb]

/-- 7th bit of payload byte `H + 21 + k` written by `embedExcessive`
(`k < 8 * splitLen₂ ct.length`). -/
theorem getBit7_embedExcessive_payload {H : ℕ} {cover : List Byte} {fmt : Byte} {ct : List Byte}
    {k : ℕ} (hk : k < 8 * splitLen₂ ct.length) (hcov : H + 21 + k < cover.length) :
    getBit7 ((embedExcessive H cover fmt ct)[H + 21 + k]'(by simp [hcov])) =
      (bytesToBitsBE (splitMessage ct).2).getD k false := by
  rw [embedExcessive_getElem_payload_both hk hcov, getBit7_setBit7]

/-- Every byte beyond the Excessive payload span (`i ≥ excessiveMinCarrierLen H ct.length`) is left
completely unchanged by `embedExcessive`. -/
theorem embedExcessive_getElem_of_ge {H : ℕ} {cover : List Byte} {fmt : Byte} {ct : List Byte}
    {i : ℕ} (hi : i < cover.length) (hge : excessiveMinCarrierLen H ct.length ≤ i) :
    (embedExcessive H cover fmt ct)[i]'(by simp [hi]) = cover[i] := by
  simp only [embedExcessive, List.getElem_mapIdx]
  simp only [excessiveMinCarrierLen, excessiveReserved, excessivePayloadSpan] at hge
  have h1 : ¬ (i < H) := by omega
  have h2 : i ≠ H := by omega
  have h3 : ¬ (i < H + 5) := by omega
  have h4 : ¬ (i < H + 21) := by omega
  have hlen1 : (bytesToBitsBE (splitMessage ct).1).length = 8 * splitLen₁ ct.length := by simp
  have hlen2 : (bytesToBitsBE (splitMessage ct).2).length = 8 * splitLen₂ ct.length := by simp
  have hn1 : ¬ (i - (H + 21) < 8 * splitLen₁ ct.length) := by omega
  have hn2 : ¬ (i - (H + 21) < 8 * splitLen₂ ct.length) := by
    simp only [splitLen₁, splitLen₂] at hge ⊢; omega
  simp only [h1, ↓reduceIte, h2, h3, h4, hlen1, hlen2, hn1, hn2]

/-! ### Extraction algorithms (Sections 4.2.1 and 4.2.2) -/

/-- Read the 32-bit big-endian encrypted message size from Regular-mode metadata bytes
`H + 9 .. H + 40`. -/
def readRegularSize (H : ℕ) (stego : List Byte) : ℕ :=
  binaryValue ((List.range 32).map fun j => getLsb (stego.getD (H + 9 + j) 0))

/-- Read the 32-bit big-endian encrypted message size from Excessive-mode metadata bytes
`H + 5 .. H + 20` (16 bits in LSB `c₁`, 16 bits in 7th bit `c₂`). -/
def readExcessiveSize (H : ℕ) (stego : List Byte) : ℕ :=
  let c1 := (List.range 16).map fun j => getLsb (stego.getD (H + 5 + j) 0)
  let c2 := (List.range 16).map fun j => getBit7 (stego.getD (H + 5 + j) 0)
  binaryValue (c1 ++ c2)

/-- Regular Type extraction (Section 4.2.1, using exact offset `R₁ = H + 41` and exact split bit
lengths `8 * splitLen₁ m` and `8 * splitLen₂ m`). -/
def extractRegular (H : ℕ) (stego : List Byte) : Option (Byte × List Byte) :=
  if regularReserved H ≤ stego.length then
    let fmtBits := (List.range 8).map fun j => getLsb (stego.getD (H + 1 + j) 0)
    let fmt := byteOfBitsBE fmtBits
    let m := readRegularSize H stego
    if regularMinCarrierLen H m ≤ stego.length then
      let len1 := splitLen₁ m
      let len2 := splitLen₂ m
      let a1Bits := (List.range (8 * len1)).map fun k => getLsb (stego.getD (H + 41 + 2 * k) 0)
      let a2Bits := (List.range (8 * len2)).map fun k =>
        getLsb (stego.getD (H + 41 + 2 * k + 1) 0)
      let a1 := (bitsToFixedBytesBE len1 a1Bits).toList
      let a2 := (bitsToFixedBytesBE len2 a2Bits).toList
      some (fmt, a1 ++ a2)
    else none
  else none

/-- Excessive Type extraction (Section 4.2.2, using exact offset `R₂ = H + 21` and exact split bit
lengths `8 * splitLen₁ m` and `8 * splitLen₂ m`). -/
def extractExcessive (H : ℕ) (stego : List Byte) : Option (Byte × List Byte) :=
  if excessiveReserved H ≤ stego.length then
    let fmtLo := (List.range 4).map fun j => getLsb (stego.getD (H + 1 + j) 0)
    let fmtHi := (List.range 4).map fun j => getBit7 (stego.getD (H + 1 + j) 0)
    let fmt := byteOfBitsBE (fmtLo ++ fmtHi)
    let m := readExcessiveSize H stego
    if excessiveMinCarrierLen H m ≤ stego.length then
      let len1 := splitLen₁ m
      let len2 := splitLen₂ m
      let a1Bits := (List.range (8 * len1)).map fun k => getLsb (stego.getD (H + 21 + k) 0)
      let a2Bits := (List.range (8 * len2)).map fun k => getBit7 (stego.getD (H + 21 + k) 0)
      let a1 := (bitsToFixedBytesBE len1 a1Bits).toList
      let a2 := (bitsToFixedBytesBE len2 a2Bits).toList
      some (fmt, a1 ++ a2)
    else none
  else none

/-- Mode-dispatched extraction (Section 4.2): reads byte `H` to determine the hiding mode and
invokes `extractRegular` or `extractExcessive`. -/
def extract (H : ℕ) (stego : List Byte) : Option (Byte × List Byte) :=
  if h : H < stego.length then
    match HideMode.ofBit (getLsb stego[H]) with
    | .regular => extractRegular H stego
    | .excessive => extractExcessive H stego
  else none

/-! ### Message removal / deletion procedures (Section 4.2, lines 159–164 and 238–245) -/

/-- Regular Type message removal (Section 4.2, with repaired payload range `regularPayloadSpan y`
so deletion never overflows `M`): clears LSB of the mode byte `H`, the 32 size bytes
`H + 9 .. H + 40`, and all `regularPayloadSpan y` payload bytes starting at `R₁ = H + 41`. -/
def removeRegular (H : ℕ) (stego : List Byte) : List Byte :=
  if regularReserved H ≤ stego.length then
    let y := readRegularSize H stego
    let span := regularPayloadSpan y
    stego.mapIdx fun i b =>
      if i = H then setLsb b false
      else if H + 9 ≤ i ∧ i < H + 41 then setLsb b false
      else if H + 41 ≤ i ∧ i < H + 41 + span then setLsb b false
      else b
  else stego

/-- Excessive Type message removal (Section 4.2, with repaired LSB payload range
`excessivePayloadSpan z` covering all of `m₁`): clears LSB of the mode byte `H`, the 16 size bytes
`H + 5 .. H + 20`, and the `excessivePayloadSpan z` payload bytes starting at `R₂ = H + 21`,
leaving all 7th bits untouched per Section 4.2. -/
def removeExcessive (H : ℕ) (stego : List Byte) : List Byte :=
  if excessiveReserved H ≤ stego.length then
    let z := readExcessiveSize H stego
    let span := excessivePayloadSpan z
    stego.mapIdx fun i b =>
      if i = H then setLsb b false
      else if H + 5 ≤ i ∧ i < H + 21 then setLsb b false
      else if H + 21 ≤ i ∧ i < H + 21 + span then setLsb b false
      else b
  else stego

/-- Excessive Type removal using the paper's literal summary range `R₂ + 1 .. R₂ + 2z`
(Section 4.2, line 244), retained to formalize the coverage discrepancy in `Mixing.lean`. -/
def removeExcessiveLiteral (H : ℕ) (stego : List Byte) : List Byte :=
  if excessiveReserved H ≤ stego.length then
    let z := readExcessiveSize H stego
    stego.mapIdx fun i b =>
      if i = H then setLsb b false
      else if H + 5 ≤ i ∧ i < H + 21 then setLsb b false
      else if H + 21 ≤ i ∧ i < H + 21 + 2 * z then setLsb b false
      else b
  else stego

/-- Mode-dispatched message removal (Section 4.2): inspects the LSB of byte `H` and delegates to
`removeRegular` or `removeExcessive`. -/
def remove (H : ℕ) (stego : List Byte) : List Byte :=
  if h : H < stego.length then
    match HideMode.ofBit (getLsb stego[H]) with
    | .regular => removeRegular H stego
    | .excessive => removeExcessive H stego
  else stego

/-- `removeRegular` preserves stream length. -/
@[simp] theorem length_removeRegular (H : ℕ) (stego : List Byte) :
    (removeRegular H stego).length = stego.length := by
  simp only [removeRegular]
  split_ifs <;> simp

/-- `removeExcessive` preserves stream length. -/
@[simp] theorem length_removeExcessive (H : ℕ) (stego : List Byte) :
    (removeExcessive H stego).length = stego.length := by
  simp only [removeExcessive]
  split_ifs <;> simp

/-- `removeExcessiveLiteral` preserves stream length. -/
@[simp] theorem length_removeExcessiveLiteral (H : ℕ) (stego : List Byte) :
    (removeExcessiveLiteral H stego).length = stego.length := by
  simp only [removeExcessiveLiteral]
  split_ifs <;> simp

/-- `remove` preserves stream length. -/
@[simp] theorem length_remove (H : ℕ) (stego : List Byte) :
    (remove H stego).length = stego.length := by
  simp only [remove]
  split_ifs with h
  · cases HideMode.ofBit (getLsb stego[H]) <;> simp
  · rfl

/-- `removeRegular` preserves every header byte (`i < H`). -/
theorem removeRegular_getElem_of_lt {H : ℕ} {stego : List Byte} {i : ℕ}
    (hi : i < stego.length) (hH : i < H) :
    (removeRegular H stego)[i]'(by simp [hi]) = stego[i] := by
  simp only [removeRegular]
  split_ifs with hlen
  · simp only [List.getElem_mapIdx]
    have h1 : i ≠ H := by omega
    have h2 : ¬ (H + 9 ≤ i ∧ i < H + 41) := by omega
    have h3 : ¬ (H + 41 ≤ i ∧ i < H + 41 + regularPayloadSpan (readRegularSize H stego)) := by
      omega
    simp only [h1, ↓reduceIte, h2, h3]
  · rfl

/-- `removeExcessive` preserves every header byte (`i < H`). -/
theorem removeExcessive_getElem_of_lt {H : ℕ} {stego : List Byte} {i : ℕ}
    (hi : i < stego.length) (hH : i < H) :
    (removeExcessive H stego)[i]'(by simp [hi]) = stego[i] := by
  simp only [removeExcessive]
  split_ifs with hlen
  · simp only [List.getElem_mapIdx]
    have h1 : i ≠ H := by omega
    have h2 : ¬ (H + 5 ≤ i ∧ i < H + 21) := by omega
    have h3 : ¬ (H + 21 ≤ i ∧ i < H + 21 + excessivePayloadSpan (readExcessiveSize H stego)) := by
      omega
    simp only [h1, ↓reduceIte, h2, h3]
  · rfl

/-- `remove` preserves the first `H` header bytes verbatim. -/
theorem remove_take_header (H : ℕ) (stego : List Byte) :
    (remove H stego).take H = stego.take H := by
  apply List.ext_getElem (by simp)
  intro i hi _
  have hiH : i < H := by simp at hi; omega
  have his : i < stego.length := by simp at hi; omega
  simp only [List.getElem_take]
  have hrm : (remove H stego)[i]'(by simp [his]) = stego[i] := by
    by_cases h : H < stego.length
    · cases hb : getLsb stego[H]
      · simpa only [remove, h, ↓reduceDIte, hb, HideMode.ofBit] using
          removeExcessive_getElem_of_lt his hiH
      · simpa only [remove, h, ↓reduceDIte, hb, HideMode.ofBit] using
          removeRegular_getElem_of_lt his hiH
    · simp [remove, h]
  exact hrm

/-- `removeExcessive` leaves every 7th bit in the stream untouched (Section 4.2, line 162). -/
theorem getBit7_removeExcessive (H : ℕ) (stego : List Byte) (i : ℕ) (hi : i < stego.length) :
    getBit7 ((removeExcessive H stego)[i]'(by simp [hi])) = getBit7 stego[i] := by
  simp only [removeExcessive]
  split_ifs with hlen
  · simp only [List.getElem_mapIdx]
    split_ifs <;> simp
  · rfl

/-- `removeExcessiveLiteral` also leaves every 7th bit untouched. -/
theorem getBit7_removeExcessiveLiteral (H : ℕ) (stego : List Byte) (i : ℕ)
    (hi : i < stego.length) :
    getBit7 ((removeExcessiveLiteral H stego)[i]'(by simp [hi])) = getBit7 stego[i] := by
  simp only [removeExcessiveLiteral]
  split_ifs with hlen
  · simp only [List.getElem_mapIdx]
    split_ifs <;> simp
  · rfl

/-- After `removeRegular`, the mode byte `H` has LSB `false`. -/
theorem getLsb_removeRegular_mode {H : ℕ} {stego : List Byte}
    (h : regularReserved H ≤ stego.length) :
    getLsb ((removeRegular H stego)[H]'(by
      simp only [length_removeRegular]; simp [regularReserved] at h; omega)) = false := by
  simp only [removeRegular, h, ↓reduceIte, List.getElem_mapIdx, getLsb_setLsb]

/-- After `removeRegular`, every size-field byte `H + 9 + j` (`j < 32`) has LSB `false`. -/
theorem getLsb_removeRegular_size {H : ℕ} {stego : List Byte}
    (h : regularReserved H ≤ stego.length) {j : ℕ} (hj : j < 32) :
    getLsb ((removeRegular H stego)[H + 9 + j]'(by
      simp only [length_removeRegular]; simp [regularReserved] at h; omega)) = false := by
  simp only [removeRegular, h, ↓reduceIte, List.getElem_mapIdx]
  have h1 : H + 9 + j ≠ H := by omega
  have h2a : H + 9 ≤ H + 9 + j := by omega
  have h2b : H + 9 + j < H + 41 := by omega
  simp only [h1, ↓reduceIte, h2a, h2b, and_self, getLsb_setLsb]

/-- After `removeRegular`, every payload byte within `regularPayloadSpan (readRegularSize H stego)`
has LSB `false`. -/
theorem getLsb_removeRegular_payload {H : ℕ} {stego : List Byte}
    (h : regularReserved H ≤ stego.length) {off : ℕ}
    (hoff : off < regularPayloadSpan (readRegularSize H stego))
    (hi : H + 41 + off < stego.length) :
    getLsb ((removeRegular H stego)[H + 41 + off]'(by simp [hi])) = false := by
  simp only [removeRegular, h, ↓reduceIte, List.getElem_mapIdx]
  have h1 : H + 41 + off ≠ H := by omega
  have h2 : ¬ (H + 9 ≤ H + 41 + off ∧ H + 41 + off < H + 41) := by omega
  have h3a : H + 41 ≤ H + 41 + off := by omega
  have h3b : H + 41 + off < H + 41 + regularPayloadSpan (readRegularSize H stego) := by omega
  simp only [h1, ↓reduceIte, h2, h3a, h3b, and_self, getLsb_setLsb]

/-- After `removeExcessive`, every size-field byte `H + 5 + j` (`j < 16`) has LSB `false`. -/
theorem getLsb_removeExcessive_size {H : ℕ} {stego : List Byte}
    (h : excessiveReserved H ≤ stego.length) {j : ℕ} (hj : j < 16) :
    getLsb ((removeExcessive H stego)[H + 5 + j]'(by
      simp only [length_removeExcessive]; simp [excessiveReserved] at h; omega)) = false := by
  simp only [removeExcessive, h, ↓reduceIte, List.getElem_mapIdx]
  have h1 : H + 5 + j ≠ H := by omega
  have h2a : H + 5 ≤ H + 5 + j := by omega
  have h2b : H + 5 + j < H + 21 := by omega
  simp only [h1, ↓reduceIte, h2a, h2b, and_self, getLsb_setLsb]

/-- After `removeExcessive`, every `m₁` payload byte within
`excessivePayloadSpan (readExcessiveSize H stego)` has LSB `false`. -/
theorem getLsb_removeExcessive_payload {H : ℕ} {stego : List Byte}
    (h : excessiveReserved H ≤ stego.length) {k : ℕ}
    (hk : k < excessivePayloadSpan (readExcessiveSize H stego))
    (hi : H + 21 + k < stego.length) :
    getLsb ((removeExcessive H stego)[H + 21 + k]'(by simp [hi])) = false := by
  simp only [removeExcessive, h, ↓reduceIte, List.getElem_mapIdx]
  have h1 : H + 21 + k ≠ H := by omega
  have h2 : ¬ (H + 5 ≤ H + 21 + k ∧ H + 21 + k < H + 21) := by omega
  have h3a : H + 21 ≤ H + 21 + k := by omega
  have h3b : H + 21 + k < H + 21 + excessivePayloadSpan (readExcessiveSize H stego) := by omega
  simp only [h1, ↓reduceIte, h2, h3a, h3b, and_self, getLsb_setLsb]

/-- In `removeExcessiveLiteral`, any byte at offset `k ≥ 2 * readExcessiveSize H stego` past `R₂`
is completely untouched (retaining both its LSB and 7th bit). -/
theorem removeExcessiveLiteral_getElem_of_ge {H : ℕ} {stego : List Byte}
    (h : excessiveReserved H ≤ stego.length) {k : ℕ}
    (hk : 2 * readExcessiveSize H stego ≤ k) (hi : H + 21 + k < stego.length) :
    (removeExcessiveLiteral H stego)[H + 21 + k]'(by simp [hi]) = stego[H + 21 + k] := by
  simp only [removeExcessiveLiteral, h, ↓reduceIte, List.getElem_mapIdx]
  have h1 : H + 21 + k ≠ H := by omega
  have h2 : ¬ (H + 5 ≤ H + 21 + k ∧ H + 21 + k < H + 21) := by omega
  have h3 : ¬ (H + 21 ≤ H + 21 + k ∧ H + 21 + k < H + 21 + 2 * readExcessiveSize H stego) := by
    omega
  simp only [h1, ↓reduceIte, h2, h3]

/-! ### Semantic API lemmas for downstream modules -/

/-- `embed` in Regular mode equals `embedRegular`. -/
@[simp] theorem embed_regular (H : ℕ) (cover : List Byte) (fmt : Byte) (ct : List Byte) :
    embed .regular H cover fmt ct = embedRegular H cover fmt ct := by rfl

/-- `embed` in Excessive mode equals `embedExcessive`. -/
@[simp] theorem embed_excessive (H : ℕ) (cover : List Byte) (fmt : Byte) (ct : List Byte) :
    embed .excessive H cover fmt ct = embedExcessive H cover fmt ct := by rfl

/-- `admissible` in Regular mode equals `regularAdmissible`. -/
@[simp] theorem admissible_regular (M H m : ℕ) :
    admissible .regular M H m = regularAdmissible M H m := by rfl

/-- `admissible` in Excessive mode equals `excessiveAdmissible`. -/
@[simp] theorem admissible_excessive (M H m : ℕ) :
    admissible .excessive M H m = excessiveAdmissible M H m := by rfl

/-- `HideMode.reserved` in Regular mode equals `regularReserved`. -/
@[simp] theorem HideMode.reserved_regular (H : ℕ) :
    HideMode.reserved .regular H = regularReserved H := by rfl

/-- `HideMode.reserved` in Excessive mode equals `excessiveReserved`. -/
@[simp] theorem HideMode.reserved_excessive (H : ℕ) :
    HideMode.reserved .excessive H = excessiveReserved H := by rfl

/-- `HideMode.minCarrierLen` in Regular mode equals `regularMinCarrierLen`. -/
@[simp] theorem HideMode.minCarrierLen_regular (H m : ℕ) :
    HideMode.minCarrierLen .regular H m = regularMinCarrierLen H m := by rfl

/-- `HideMode.minCarrierLen` in Excessive mode equals `excessiveMinCarrierLen`. -/
@[simp] theorem HideMode.minCarrierLen_excessive (H m : ℕ) :
    HideMode.minCarrierLen .excessive H m = excessiveMinCarrierLen H m := by rfl

/-- `regularReserved H` equals `H + 41`. -/
theorem regularReserved_eq_add (H : ℕ) : regularReserved H = H + 41 := by rfl

/-- `excessiveReserved H` equals `H + 21`. -/
theorem excessiveReserved_eq_add (H : ℕ) : excessiveReserved H = H + 21 := by rfl

/-- The two split lengths sum to `m`. -/
theorem splitLen₁_add_splitLen₂ (m : ℕ) : splitLen₁ m + splitLen₂ m = m := by
  simp only [splitLen₁, splitLen₂]; omega

/-- `splitLen₂ m ≤ splitLen₁ m`. -/
theorem splitLen₂_le_splitLen₁ (m : ℕ) : splitLen₂ m ≤ splitLen₁ m := by
  simp only [splitLen₁, splitLen₂]; omega

/-- `splitLen₁ m` equals `m / 2` for even `m`. -/
theorem splitLen₁_of_even {m : ℕ} (h : m % 2 = 0) : splitLen₁ m = m / 2 := by
  simp only [splitLen₁]; omega

/-- `splitLen₁ m` equals `m / 2 + 1` for odd `m`. -/
theorem splitLen₁_of_odd {m : ℕ} (h : m % 2 = 1) : splitLen₁ m = m / 2 + 1 := by
  simp only [splitLen₁]; omega

/-- `splitLen₂ m` equals `m / 2`. -/
theorem splitLen₂_eq_div_two (m : ℕ) : splitLen₂ m = m / 2 := by rfl

/-- `regularPayloadSpan` at `0` is `0`. -/
@[simp] theorem regularPayloadSpan_zero : regularPayloadSpan 0 = 0 := by rfl

/-- `regularPayloadSpan m = 8 * m` for even `m`. -/
theorem regularPayloadSpan_of_even {m : ℕ} (h : m % 2 = 0) : regularPayloadSpan m = 8 * m := by
  simp only [regularPayloadSpan]
  split_ifs <;> omega

/-- `regularPayloadSpan m = 8 * m + 7` for odd `m`. -/
theorem regularPayloadSpan_of_odd {m : ℕ} (h : m % 2 = 1) :
    regularPayloadSpan m = 8 * m + 7 := by
  simp only [regularPayloadSpan]
  split_ifs <;> omega

/-- `excessivePayloadSpan m = 4 * m` for even `m`. -/
theorem excessivePayloadSpan_of_even {m : ℕ} (h : m % 2 = 0) :
    excessivePayloadSpan m = 4 * m := by
  simp only [excessivePayloadSpan, splitLen₁]; omega

/-- `excessivePayloadSpan m = 4 * m + 4` for odd `m`. -/
theorem excessivePayloadSpan_of_odd {m : ℕ} (h : m % 2 = 1) :
    excessivePayloadSpan m = 4 * m + 4 := by
  simp only [excessivePayloadSpan, splitLen₁]; omega

/-- `excessivePayloadSpan m` equals `8 * splitLen₁ m`. -/
theorem excessivePayloadSpan_eq_eight_mul (m : ℕ) :
    excessivePayloadSpan m = 8 * splitLen₁ m := by rfl

/-- `regularMinCarrierLen H m` equals `H + 41 + regularPayloadSpan m`. -/
theorem regularMinCarrierLen_eq_add (H m : ℕ) :
    regularMinCarrierLen H m = H + 41 + regularPayloadSpan m := by rfl

/-- `excessiveMinCarrierLen H m` equals `H + 21 + excessivePayloadSpan m`. -/
theorem excessiveMinCarrierLen_eq_add (H m : ℕ) :
    excessiveMinCarrierLen H m = H + 21 + excessivePayloadSpan m := by rfl

/-- `regularReserved H ≤ regularMinCarrierLen H m`. -/
theorem regularReserved_le_minCarrierLen (H m : ℕ) :
    regularReserved H ≤ regularMinCarrierLen H m := by
  exact Nat.le_add_right _ _

/-- `excessiveReserved H ≤ excessiveMinCarrierLen H m`. -/
theorem excessiveReserved_le_minCarrierLen (H m : ℕ) :
    excessiveReserved H ≤ excessiveMinCarrierLen H m := by
  exact Nat.le_add_right _ _

/-- Reading the Regular-mode 32-bit size field from `embedRegular` recovers `ct.length` when
`regularReserved H ≤ cover.length` and `ct.length < 2 ^ 32`. -/
theorem readRegularSize_embedRegular {H : ℕ} {cover : List Byte} {fmt : Byte} {ct : List Byte}
    (hlen : regularReserved H ≤ cover.length) (hsize : ct.length < 2 ^ 32) :
    readRegularSize H (embedRegular H cover fmt ct) = ct.length := by
  simp only [readRegularSize]
  have hbits : ((List.range 32).map fun j =>
      getLsb ((embedRegular H cover fmt ct).getD (H + 9 + j) 0)) = encodeSizeBits ct.length := by
    apply List.ext_getElem (by simp)
    intro j hj _
    have hj32 : j < 32 := by simp only [List.length_map, List.length_range] at hj; exact hj
    have hcov : H + 9 + j < cover.length := by
      simp only [regularReserved] at hlen; omega
    have hemb : H + 9 + j < (embedRegular H cover fmt ct).length := by simp [hcov]
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hemb, Option.getD_some, embedRegular_getElem_size hj32 hcov,
      getLsb_setLsb]
    have hsj : j < (encodeSizeBits ct.length).length := by simp [hj32]
    simp [List.getElem?_eq_getElem hsj]
  rw [hbits, binaryValue_encodeSizeBits hsize]

/-- Reading the Excessive-mode 32-bit size field from `embedExcessive` recovers `ct.length` when
`excessiveReserved H ≤ cover.length` and `ct.length < 2 ^ 32`. -/
theorem readExcessiveSize_embedExcessive {H : ℕ} {cover : List Byte} {fmt : Byte} {ct : List Byte}
    (hlen : excessiveReserved H ≤ cover.length) (hsize : ct.length < 2 ^ 32) :
    readExcessiveSize H (embedExcessive H cover fmt ct) = ct.length := by
  simp only [readExcessiveSize]
  have hbits : (((List.range 16).map fun j =>
        getLsb ((embedExcessive H cover fmt ct).getD (H + 5 + j) 0)) ++
      ((List.range 16).map fun j =>
        getBit7 ((embedExcessive H cover fmt ct).getD (H + 5 + j) 0))) =
      encodeSizeBits ct.length := by
    apply List.ext_getElem (by simp)
    intro j hj _
    have hj32 : j < 32 := by simp at hj; omega
    have hsj : j < (encodeSizeBits ct.length).length := by simp [hj32]
    by_cases h16 : j < 16
    · have hcov : H + 5 + j < cover.length := by
        simp only [excessiveReserved] at hlen; omega
      have hemb : H + 5 + j < (embedExcessive H cover fmt ct).length := by simp [hcov]
      rw [List.getElem_append_left (by simp [h16])]
      simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hemb, Option.getD_some, embedExcessive_getElem_size h16 hcov,
        getLsb_setBit7, getLsb_setLsb, List.getElem?_eq_getElem hsj]
    · have hj' : j - 16 < 16 := by omega
      have hcov : H + 5 + (j - 16) < cover.length := by
        simp only [excessiveReserved] at hlen; omega
      have hemb : H + 5 + (j - 16) < (embedExcessive H cover fmt ct).length := by simp [hcov]
      rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hemb, Option.getD_some,
        embedExcessive_getElem_size hj' hcov, getBit7_setBit7]
      have heq : j - 16 + 16 = j := by omega
      rw [heq, List.getElem?_eq_getElem hsj, Option.getD_some]
  rw [hbits, binaryValue_encodeSizeBits hsize]

/-- Characterization of `extractRegular` when the stream meets the minimum carrier length. -/
theorem extractRegular_eq_some {H : ℕ} {stego : List Byte}
    (hres : regularReserved H ≤ stego.length)
    (hmin : regularMinCarrierLen H (readRegularSize H stego) ≤ stego.length) :
    extractRegular H stego =
      let m := readRegularSize H stego
      let fmt := byteOfBitsBE ((List.range 8).map fun j => getLsb (stego.getD (H + 1 + j) 0))
      let a1 := (bitsToFixedBytesBE (splitLen₁ m)
        ((List.range (8 * splitLen₁ m)).map fun k => getLsb (stego.getD (H + 41 + 2 * k) 0))).toList
      let a2 := (bitsToFixedBytesBE (splitLen₂ m)
        ((List.range (8 * splitLen₂ m)).map fun k =>
          getLsb (stego.getD (H + 41 + 2 * k + 1) 0))).toList
      some (fmt, a1 ++ a2) := by
  simp only [extractRegular, hres, ↓reduceIte, hmin]

/-- Characterization of `extractExcessive` when the stream meets the minimum carrier length. -/
theorem extractExcessive_eq_some {H : ℕ} {stego : List Byte}
    (hres : excessiveReserved H ≤ stego.length)
    (hmin : excessiveMinCarrierLen H (readExcessiveSize H stego) ≤ stego.length) :
    extractExcessive H stego =
      let m := readExcessiveSize H stego
      let fmtLo := (List.range 4).map fun j => getLsb (stego.getD (H + 1 + j) 0)
      let fmtHi := (List.range 4).map fun j => getBit7 (stego.getD (H + 1 + j) 0)
      let fmt := byteOfBitsBE (fmtLo ++ fmtHi)
      let a1 := (bitsToFixedBytesBE (splitLen₁ m)
        ((List.range (8 * splitLen₁ m)).map fun k => getLsb (stego.getD (H + 21 + k) 0))).toList
      let a2 := (bitsToFixedBytesBE (splitLen₂ m)
        ((List.range (8 * splitLen₂ m)).map fun k => getBit7 (stego.getD (H + 21 + k) 0))).toList
      some (fmt, a1 ++ a2) := by
  simp only [extractExcessive, hres, ↓reduceIte, hmin]

/-- When byte `H` has LSB `true`, `extract` dispatches to `extractRegular`. -/
theorem extract_of_getLsb_true {H : ℕ} {stego : List Byte} (hH : H < stego.length)
    (hbit : getLsb stego[H] = true) :
    extract H stego = extractRegular H stego := by
  simp only [extract, hH, ↓reduceDIte, hbit, HideMode.ofBit]

/-- When byte `H` has LSB `false`, `extract` dispatches to `extractExcessive`. -/
theorem extract_of_getLsb_false {H : ℕ} {stego : List Byte} (hH : H < stego.length)
    (hbit : getLsb stego[H] = false) :
    extract H stego = extractExcessive H stego := by
  simp only [extract, hH, ↓reduceDIte, hbit, HideMode.ofBit]

/-- When byte `H` has LSB `true`, `remove` dispatches to `removeRegular`. -/
theorem remove_of_getLsb_true {H : ℕ} {stego : List Byte} (hH : H < stego.length)
    (hbit : getLsb stego[H] = true) :
    remove H stego = removeRegular H stego := by
  simp only [remove, hH, ↓reduceDIte, hbit, HideMode.ofBit]

/-- When byte `H` has LSB `false`, `remove` dispatches to `removeExcessive`. -/
theorem remove_of_getLsb_false {H : ℕ} {stego : List Byte} (hH : H < stego.length)
    (hbit : getLsb stego[H] = false) :
    remove H stego = removeExcessive H stego := by
  simp only [remove, hH, ↓reduceDIte, hbit, HideMode.ofBit]

/-- After `removeRegular`, re-reading the Regular 32-bit size field produces `0`. -/
theorem readRegularSize_removeRegular {H : ℕ} {stego : List Byte}
    (hres : regularReserved H ≤ stego.length) :
    readRegularSize H (removeRegular H stego) = 0 := by
  simp only [readRegularSize]
  have hall : ((List.range 32).map fun j =>
      getLsb ((removeRegular H stego).getD (H + 9 + j) 0)) = List.replicate 32 false := by
    apply List.ext_getElem (by simp)
    intro j hj _
    have hj32 : j < 32 := by simp only [List.length_map, List.length_range] at hj; exact hj
    have hlt : H + 9 + j < (removeRegular H stego).length := by
      simp only [length_removeRegular]; simp only [regularReserved] at hres; omega
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt, Option.getD_some, getLsb_removeRegular_size hres hj32,
      List.getElem_replicate]
  rw [hall]
  simp [binaryValue]

/-- Case classification of every byte produced by `embedExcessive`: outside `[H, H + 21 + 8 * |m₁|)`
it is unchanged; at `H` or in the odd-length `m₁`-only tail only the LSB is modified; elsewhere in
`[H + 1, H + 21 + 8 * |m₂|)` both the LSB and 7th bit are modified. -/
theorem embedExcessive_getElem_cases (H : ℕ) (cover : List Byte) (fmt : Byte) (ct : List Byte)
    (i : ℕ) (hi : i < cover.length) :
    ((i < H ∨ excessiveMinCarrierLen H ct.length ≤ i) ∧
      (embedExcessive H cover fmt ct)[i]'(by simp [hi]) = cover[i]) ∨
    ((i = H ∨ (H + 21 + 8 * splitLen₂ ct.length ≤ i ∧ i < excessiveMinCarrierLen H ct.length)) ∧
      ∃ b8 : Bool, (embedExcessive H cover fmt ct)[i]'(by simp [hi]) = setLsb cover[i] b8) ∨
    ((H + 1 ≤ i ∧ i < H + 21 + 8 * splitLen₂ ct.length) ∧
      ∃ b8 b7 : Bool,
        (embedExcessive H cover fmt ct)[i]'(by simp [hi]) = setBit7 (setLsb cover[i] b8) b7) := by
  by_cases hlt : i < H
  · exact Or.inl ⟨Or.inl hlt, embedExcessive_getElem_of_lt hi hlt⟩
  · by_cases heq : i = H
    · subst heq
      exact Or.inr (Or.inl ⟨Or.inl rfl, false, embedExcessive_getElem_mode hi⟩)
    · by_cases h5 : i < H + 5
      · have hj : i - (H + 1) < 4 := by omega
        have hi' : H + 1 + (i - (H + 1)) = i := by omega
        refine Or.inr (Or.inr ⟨⟨by omega, by omega⟩,
          (byteBitsBE fmt).getD (i - (H + 1)) false,
          (byteBitsBE fmt).getD (i - (H + 1) + 4) false, ?_⟩)
        simpa only [hi'] using embedExcessive_getElem_fmt (H := H) (cover := cover) (fmt := fmt)
          (ct := ct) hj (by omega)
      · by_cases h21 : i < H + 21
        · have hj : i - (H + 5) < 16 := by omega
          have hi' : H + 5 + (i - (H + 5)) = i := by omega
          refine Or.inr (Or.inr ⟨⟨by omega, by omega⟩,
            (encodeSizeBits ct.length).getD (i - (H + 5)) false,
            (encodeSizeBits ct.length).getD (i - (H + 5) + 16) false, ?_⟩)
          simpa only [hi'] using embedExcessive_getElem_size (H := H) (cover := cover) (fmt := fmt)
            (ct := ct) hj (by omega)
        · by_cases h2 : i < H + 21 + 8 * splitLen₂ ct.length
          · have hk : i - (H + 21) < 8 * splitLen₂ ct.length := by omega
            have hi' : H + 21 + (i - (H + 21)) = i := by omega
            refine Or.inr (Or.inr ⟨⟨by omega, h2⟩,
              (bytesToBitsBE (splitMessage ct).1).getD (i - (H + 21)) false,
              (bytesToBitsBE (splitMessage ct).2).getD (i - (H + 21)) false, ?_⟩)
            simpa only [hi'] using embedExcessive_getElem_payload_both (H := H) (cover := cover)
              (fmt := fmt) (ct := ct) hk (by omega)
          · by_cases h1 : i < excessiveMinCarrierLen H ct.length
            · have hk1 : i - (H + 21) < 8 * splitLen₁ ct.length := by
                simp only [excessiveMinCarrierLen, excessiveReserved, excessivePayloadSpan] at h1
                omega
              have hk2 : 8 * splitLen₂ ct.length ≤ i - (H + 21) := by omega
              have hi' : H + 21 + (i - (H + 21)) = i := by omega
              refine Or.inr (Or.inl ⟨Or.inr ⟨by omega, h1⟩,
                (bytesToBitsBE (splitMessage ct).1).getD (i - (H + 21)) false, ?_⟩)
              simpa only [hi'] using embedExcessive_getElem_payload_m1_only (H := H)
                (cover := cover) (fmt := fmt) (ct := ct) hk1 hk2 (by omega)
            · exact Or.inl ⟨Or.inr (by omega), embedExcessive_getElem_of_ge hi (by omega)⟩

end Papers.arxiv_2502_12544
