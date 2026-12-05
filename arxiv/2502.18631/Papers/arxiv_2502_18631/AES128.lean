module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Brož, Vladimír Sedláček, "XTS mode
   revisited: high hopes for key scopes?", arXiv:2502.18631, https://arxiv.org/abs/2502.18631.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.BitVec
public import Papers.arxiv_2502_18631.GF128
public import Papers.arxiv_2502_18631.XTS

/-!
# FIPS 197 AES-128 Block Cipher and Verification of Example 1

Formalizes the complete FIPS 197 AES-128 block cipher (`aes128Encrypt`, `aes128Decrypt`,
`aes128Perm`), proves its exact round-trip invertibility on all `2^{128}` blocks, verifies every
value of Example 1 (`main.tex:143-172`) of Brož and Sedláček (`arXiv:2502.18631`), and proves
the compiling discrepancy witness for the intermediate print on `main.tex:162`.

## Main definitions

- `AESCol`, `AESState`: 4-byte column and 16-byte AES state structures.
- `aesSBox`, `aesInvSBox`: FIPS 197 SubBytes and InvSubBytes substitutions (also verified against
  the algebraic `𝔽_{2^8}` inverse + affine definition in `aesSBox_eq_algebraic`).
- `aesShiftRows`, `aesInvShiftRows`, `aesMixColumns`, `aesInvMixColumns`, `aesAddRoundKey`,
  `aesKeyExpand`: all four FIPS 197 round transformations and key schedule.
- `aes128Encrypt`, `aes128Decrypt`, `aes128Perm`: AES-128 encryption, decryption, and bundled
  permutation `BitString 128 → Equiv.Perm (BitString 128)`.
- `aes128IEEEPerm`: byte-swapped AES-128 permutation matching IEEE 1619 little-endian polynomial
  tweak convention used in Example 1 (`main.tex:155-170`).
- `example1N`, `example1K`, `example1KT`, `example1P0`, `example1P1`: the concrete inputs of
  Example 1 (`main.tex:146-150`).

## Main results

- `aes128Decrypt_aes128Encrypt`, `aes128Encrypt_aes128Decrypt`: exact two-sided invertibility
  of AES-128 on all 128-bit blocks.
- `example1_tweak0`, `example1_tweak1`, `example1_xor0`, `example1_enc0`, `example1_ct0`,
  `example1_xor1`, `example1_enc1`, `example1_ct1`, `example1_xtsEncryptBlock_eq`: complete
  kernel-verified evaluation of Example 1 (`main.tex:155-170`).
- `example1_line162_discrepancy`: formalization note witness showing that
  `P_{N,0} ⊕ T_{N,0} = 0x23168e1baf8e4b7b8c98d9b86ed526d1 ≠ T_{N,0}` and
  `AES-128(K, T_{N,0}) ≠ 0x13f084e65a7ca361f74957c9b11c7710`, confirming that line 162 of
  `main.tex` repeats `T_{N,0}` typographically while lines 163–164 use the true `P_{N,0} ⊕ T_{N,0}`.
-/

public section

namespace Papers.arxiv_2502_18631

open Cslib

/-! ### AES-128 state representation -/

/-- One 4-byte column of the AES state matrix (rows 0, 1, 2, 3). -/
@[ext] structure AESCol where
  /-- Row 0 byte. -/
  r0 : BitVec 8
  /-- Row 1 byte. -/
  r1 : BitVec 8
  /-- Row 2 byte. -/
  r2 : BitVec 8
  /-- Row 3 byte. -/
  r3 : BitVec 8
  deriving DecidableEq

/-- The 16-byte AES state matrix stored as four 4-byte columns (`c0`, `c1`, `c2`, `c3`). -/
@[ext] structure AESState where
  /-- Column 0 (bytes 0..3). -/
  c0 : AESCol
  /-- Column 1 (bytes 4..7). -/
  c1 : AESCol
  /-- Column 2 (bytes 8..11). -/
  c2 : AESCol
  /-- Column 3 (bytes 12..15). -/
  c3 : AESCol
  deriving DecidableEq

/-- Bitwise XOR of two AES columns. -/
def AESCol.xor (a b : AESCol) : AESCol :=
  ⟨a.r0 ^^^ b.r0, a.r1 ^^^ b.r1, a.r2 ^^^ b.r2, a.r3 ^^^ b.r3⟩

/-- Bitwise XOR of two AES states (FIPS 197 `AddRoundKey`). -/
def aesAddRoundKey (s k : AESState) : AESState :=
  ⟨s.c0.xor k.c0, s.c1.xor k.c1, s.c2.xor k.c2, s.c3.xor k.c3⟩

/-- `aesAddRoundKey` is self-inverse. -/
@[simp] theorem aesAddRoundKey_cancel (s k : AESState) :
    aesAddRoundKey (aesAddRoundKey s k) k = s := by
  rcases s with ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩, ⟨c0, c1, c2, c3⟩, ⟨d0, d1, d2, d3⟩⟩
  rcases k with ⟨⟨e0, e1, e2, e3⟩, ⟨f0, f1, f2, f3⟩, ⟨g0, g1, g2, g3⟩, ⟨h0, h1, h2, h3⟩⟩
  simp [aesAddRoundKey, AESCol.xor, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-! ### Packing and unpacking `BitVec 128` (big-endian byte order) -/

/-- Extract byte `i` (`0 ≤ i < 16`, big-endian order) from a 128-bit word. -/
def getByteBE (x : BitVec 128) (i : ℕ) : BitVec 8 :=
  BitVec.ofNat 8 (x.toNat / 2 ^ (8 * (15 - i)))

/-- Unpack a 128-bit word (in big-endian byte display order) into an `AESState`. -/
def bitVec128ToAESState (x : BitVec 128) : AESState :=
  ⟨⟨getByteBE x 0, getByteBE x 1, getByteBE x 2, getByteBE x 3⟩,
   ⟨getByteBE x 4, getByteBE x 5, getByteBE x 6, getByteBE x 7⟩,
   ⟨getByteBE x 8, getByteBE x 9, getByteBE x 10, getByteBE x 11⟩,
   ⟨getByteBE x 12, getByteBE x 13, getByteBE x 14, getByteBE x 15⟩⟩

private def packColNat (c : AESCol) : ℕ :=
  ((c.r0.toNat * 256 + c.r1.toNat) * 256 + c.r2.toNat) * 256 + c.r3.toNat

/-- Pack an `AESState` back into a 128-bit word in big-endian byte display order. -/
def aesStateToBitVec128 (s : AESState) : BitVec 128 :=
  BitVec.ofNat 128
    (((packColNat s.c0 * 2 ^ 32 + packColNat s.c1) * 2 ^ 32 + packColNat s.c2) * 2 ^ 32 +
      packColNat s.c3)

private lemma reconstruct_4bytes (n : ℕ) :
    (((n / 2 ^ 24 % 256 * 256 + n / 2 ^ 16 % 256) * 256 + n / 2 ^ 8 % 256) * 256 +
      n % 256) = n % 2 ^ 32 := by
  omega

/-- `aesStateToBitVec128` inverts `bitVec128ToAESState`. -/
theorem aesStateToBitVec128_bitVec128ToAESState (x : BitVec 128) :
    aesStateToBitVec128 (bitVec128ToAESState x) = x := by
  apply BitVec.eq_of_toNat_eq
  unfold aesStateToBitVec128 bitVec128ToAESState packColNat getByteBE
  simp only [BitVec.toNat_ofNat]
  have hx : x.toNat < 2 ^ 128 := x.isLt
  have h0 : (((x.toNat / 2 ^ 120 % 256 * 256 + x.toNat / 2 ^ 112 % 256) * 256 +
      x.toNat / 2 ^ 104 % 256) * 256 + x.toNat / 2 ^ 96 % 256) = x.toNat / 2 ^ 96 % 2 ^ 32 := by
    have := reconstruct_4bytes (x.toNat / 2 ^ 96)
    simpa [Nat.div_div_eq_div_mul] using this
  have h1 : (((x.toNat / 2 ^ 88 % 256 * 256 + x.toNat / 2 ^ 80 % 256) * 256 +
      x.toNat / 2 ^ 72 % 256) * 256 + x.toNat / 2 ^ 64 % 256) = x.toNat / 2 ^ 64 % 2 ^ 32 := by
    have := reconstruct_4bytes (x.toNat / 2 ^ 64)
    simpa [Nat.div_div_eq_div_mul] using this
  have h2 : (((x.toNat / 2 ^ 56 % 256 * 256 + x.toNat / 2 ^ 48 % 256) * 256 +
      x.toNat / 2 ^ 40 % 256) * 256 + x.toNat / 2 ^ 32 % 256) = x.toNat / 2 ^ 32 % 2 ^ 32 := by
    have := reconstruct_4bytes (x.toNat / 2 ^ 32)
    simpa [Nat.div_div_eq_div_mul] using this
  have h3 := reconstruct_4bytes x.toNat
  change ((((((x.toNat / 2 ^ 120 % 256 * 256 + x.toNat / 2 ^ 112 % 256) * 256 +
      x.toNat / 2 ^ 104 % 256) * 256 + x.toNat / 2 ^ 96 % 256) * 2 ^ 32 +
      (((x.toNat / 2 ^ 88 % 256 * 256 + x.toNat / 2 ^ 80 % 256) * 256 +
      x.toNat / 2 ^ 72 % 256) * 256 + x.toNat / 2 ^ 64 % 256)) * 2 ^ 32 +
      (((x.toNat / 2 ^ 56 % 256 * 256 + x.toNat / 2 ^ 48 % 256) * 256 +
      x.toNat / 2 ^ 40 % 256) * 256 + x.toNat / 2 ^ 32 % 256)) * 2 ^ 32 +
      (((x.toNat / 2 ^ 24 % 256 * 256 + x.toNat / 2 ^ 16 % 256) * 256 +
      x.toNat / 2 ^ 8 % 256) * 256 + x.toNat / 1 % 256)) % 2 ^ 128 = x.toNat
  rw [Nat.div_one, h0, h1, h2, h3]
  omega

/-- `bitVec128ToAESState` inverts `aesStateToBitVec128`. -/
theorem bitVec128ToAESState_aesStateToBitVec128 (s : AESState) :
    bitVec128ToAESState (aesStateToBitVec128 s) = s := by
  rcases s with ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩, ⟨c0, c1, c2, c3⟩, ⟨d0, d1, d2, d3⟩⟩
  have ha0 := a0.isLt; have ha1 := a1.isLt; have ha2 := a2.isLt; have ha3 := a3.isLt
  have hb0 := b0.isLt; have hb1 := b1.isLt; have hb2 := b2.isLt; have hb3 := b3.isLt
  have hc0 := c0.isLt; have hc1 := c1.isLt; have hc2 := c2.isLt; have hc3 := c3.isLt
  have hd0 := d0.isLt; have hd1 := d1.isLt; have hd2 := d2.isLt; have hd3 := d3.isLt
  unfold bitVec128ToAESState aesStateToBitVec128 getByteBE packColNat
  apply AESState.ext <;> apply AESCol.ext <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.toNat_ofNat] <;> omega

/-! ### FIPS 197 SubBytes and InvSubBytes -/

private def aesSBoxRow : ℕ → List (BitVec 8)
  | 0 => [0x63#8, 0x7c#8, 0x77#8, 0x7b#8, 0xf2#8, 0x6b#8, 0x6f#8, 0xc5#8,
          0x30#8, 0x01#8, 0x67#8, 0x2b#8, 0xfe#8, 0xd7#8, 0xab#8, 0x76#8]
  | 1 => [0xca#8, 0x82#8, 0xc9#8, 0x7d#8, 0xfa#8, 0x59#8, 0x47#8, 0xf0#8,
          0xad#8, 0xd4#8, 0xa2#8, 0xaf#8, 0x9c#8, 0xa4#8, 0x72#8, 0xc0#8]
  | 2 => [0xb7#8, 0xfd#8, 0x93#8, 0x26#8, 0x36#8, 0x3f#8, 0xf7#8, 0xcc#8,
          0x34#8, 0xa5#8, 0xe5#8, 0xf1#8, 0x71#8, 0xd8#8, 0x31#8, 0x15#8]
  | 3 => [0x04#8, 0xc7#8, 0x23#8, 0xc3#8, 0x18#8, 0x96#8, 0x05#8, 0x9a#8,
          0x07#8, 0x12#8, 0x80#8, 0xe2#8, 0xeb#8, 0x27#8, 0xb2#8, 0x75#8]
  | 4 => [0x09#8, 0x83#8, 0x2c#8, 0x1a#8, 0x1b#8, 0x6e#8, 0x5a#8, 0xa0#8,
          0x52#8, 0x3b#8, 0xd6#8, 0xb3#8, 0x29#8, 0xe3#8, 0x2f#8, 0x84#8]
  | 5 => [0x53#8, 0xd1#8, 0x00#8, 0xed#8, 0x20#8, 0xfc#8, 0xb1#8, 0x5b#8,
          0x6a#8, 0xcb#8, 0xbe#8, 0x39#8, 0x4a#8, 0x4c#8, 0x58#8, 0xcf#8]
  | 6 => [0xd0#8, 0xef#8, 0xaa#8, 0xfb#8, 0x43#8, 0x4d#8, 0x33#8, 0x85#8,
          0x45#8, 0xf9#8, 0x02#8, 0x7f#8, 0x50#8, 0x3c#8, 0x9f#8, 0xa8#8]
  | 7 => [0x51#8, 0xa3#8, 0x40#8, 0x8f#8, 0x92#8, 0x9d#8, 0x38#8, 0xf5#8,
          0xbc#8, 0xb6#8, 0xda#8, 0x21#8, 0x10#8, 0xff#8, 0xf3#8, 0xd2#8]
  | 8 => [0xcd#8, 0x0c#8, 0x13#8, 0xec#8, 0x5f#8, 0x97#8, 0x44#8, 0x17#8,
          0xc4#8, 0xa7#8, 0x7e#8, 0x3d#8, 0x64#8, 0x5d#8, 0x19#8, 0x73#8]
  | 9 => [0x60#8, 0x81#8, 0x4f#8, 0xdc#8, 0x22#8, 0x2a#8, 0x90#8, 0x88#8,
          0x46#8, 0xee#8, 0xb8#8, 0x14#8, 0xde#8, 0x5e#8, 0x0b#8, 0xdb#8]
  | 10 => [0xe0#8, 0x32#8, 0x3a#8, 0x0a#8, 0x49#8, 0x06#8, 0x24#8, 0x5c#8,
           0xc2#8, 0xd3#8, 0xac#8, 0x62#8, 0x91#8, 0x95#8, 0xe4#8, 0x79#8]
  | 11 => [0xe7#8, 0xc8#8, 0x37#8, 0x6d#8, 0x8d#8, 0xd5#8, 0x4e#8, 0xa9#8,
           0x6c#8, 0x56#8, 0xf4#8, 0xea#8, 0x65#8, 0x7a#8, 0xae#8, 0x08#8]
  | 12 => [0xba#8, 0x78#8, 0x25#8, 0x2e#8, 0x1c#8, 0xa6#8, 0xb4#8, 0xc6#8,
           0xe8#8, 0xdd#8, 0x74#8, 0x1f#8, 0x4b#8, 0xbd#8, 0x8b#8, 0x8a#8]
  | 13 => [0x70#8, 0x3e#8, 0xb5#8, 0x66#8, 0x48#8, 0x03#8, 0xf6#8, 0x0e#8,
           0x61#8, 0x35#8, 0x57#8, 0xb9#8, 0x86#8, 0xc1#8, 0x1d#8, 0x9e#8]
  | 14 => [0xe1#8, 0xf8#8, 0x98#8, 0x11#8, 0x69#8, 0xd9#8, 0x8e#8, 0x94#8,
           0x9b#8, 0x1e#8, 0x87#8, 0xe9#8, 0xce#8, 0x55#8, 0x28#8, 0xdf#8]
  | 15 => [0x8c#8, 0xa1#8, 0x89#8, 0x0d#8, 0xbf#8, 0xe6#8, 0x42#8, 0x68#8,
           0x41#8, 0x99#8, 0x2d#8, 0x0f#8, 0xb0#8, 0x54#8, 0xbb#8, 0x16#8]
  | _ => []

private def aesInvSBoxRow : ℕ → List (BitVec 8)
  | 0 => [0x52#8, 0x09#8, 0x6a#8, 0xd5#8, 0x30#8, 0x36#8, 0xa5#8, 0x38#8,
          0xbf#8, 0x40#8, 0xa3#8, 0x9e#8, 0x81#8, 0xf3#8, 0xd7#8, 0xfb#8]
  | 1 => [0x7c#8, 0xe3#8, 0x39#8, 0x82#8, 0x9b#8, 0x2f#8, 0xff#8, 0x87#8,
          0x34#8, 0x8e#8, 0x43#8, 0x44#8, 0xc4#8, 0xde#8, 0xe9#8, 0xcb#8]
  | 2 => [0x54#8, 0x7b#8, 0x94#8, 0x32#8, 0xa6#8, 0xc2#8, 0x23#8, 0x3d#8,
          0xee#8, 0x4c#8, 0x95#8, 0x0b#8, 0x42#8, 0xfa#8, 0xc3#8, 0x4e#8]
  | 3 => [0x08#8, 0x2e#8, 0xa1#8, 0x66#8, 0x28#8, 0xd9#8, 0x24#8, 0xb2#8,
          0x76#8, 0x5b#8, 0xa2#8, 0x49#8, 0x6d#8, 0x8b#8, 0xd1#8, 0x25#8]
  | 4 => [0x72#8, 0xf8#8, 0xf6#8, 0x64#8, 0x86#8, 0x68#8, 0x98#8, 0x16#8,
          0xd4#8, 0xa4#8, 0x5c#8, 0xcc#8, 0x5d#8, 0x65#8, 0xb6#8, 0x92#8]
  | 5 => [0x6c#8, 0x70#8, 0x48#8, 0x50#8, 0xfd#8, 0xed#8, 0xb9#8, 0xda#8,
          0x5e#8, 0x15#8, 0x46#8, 0x57#8, 0xa7#8, 0x8d#8, 0x9d#8, 0x84#8]
  | 6 => [0x90#8, 0xd8#8, 0xab#8, 0x00#8, 0x8c#8, 0xbc#8, 0xd3#8, 0x0a#8,
          0xf7#8, 0xe4#8, 0x58#8, 0x05#8, 0xb8#8, 0xb3#8, 0x45#8, 0x06#8]
  | 7 => [0xd0#8, 0x2c#8, 0x1e#8, 0x8f#8, 0xca#8, 0x3f#8, 0x0f#8, 0x02#8,
          0xc1#8, 0xaf#8, 0xbd#8, 0x03#8, 0x01#8, 0x13#8, 0x8a#8, 0x6b#8]
  | 8 => [0x3a#8, 0x91#8, 0x11#8, 0x41#8, 0x4f#8, 0x67#8, 0xdc#8, 0xea#8,
          0x97#8, 0xf2#8, 0xcf#8, 0xce#8, 0xf0#8, 0xb4#8, 0xe6#8, 0x73#8]
  | 9 => [0x96#8, 0xac#8, 0x74#8, 0x22#8, 0xe7#8, 0xad#8, 0x35#8, 0x85#8,
          0xe2#8, 0xf9#8, 0x37#8, 0xe8#8, 0x1c#8, 0x75#8, 0xdf#8, 0x6e#8]
  | 10 => [0x47#8, 0xf1#8, 0x1a#8, 0x71#8, 0x1d#8, 0x29#8, 0xc5#8, 0x89#8,
           0x6f#8, 0xb7#8, 0x62#8, 0x0e#8, 0xaa#8, 0x18#8, 0xbe#8, 0x1b#8]
  | 11 => [0xfc#8, 0x56#8, 0x3e#8, 0x4b#8, 0xc6#8, 0xd2#8, 0x79#8, 0x20#8,
           0x9a#8, 0xdb#8, 0xc0#8, 0xfe#8, 0x78#8, 0xcd#8, 0x5a#8, 0xf4#8]
  | 12 => [0x1f#8, 0xdd#8, 0xa8#8, 0x33#8, 0x88#8, 0x07#8, 0xc7#8, 0x31#8,
           0xb1#8, 0x12#8, 0x10#8, 0x59#8, 0x27#8, 0x80#8, 0xec#8, 0x5f#8]
  | 13 => [0x60#8, 0x51#8, 0x7f#8, 0xa9#8, 0x19#8, 0xb5#8, 0x4a#8, 0x0d#8,
           0x2d#8, 0xe5#8, 0x7a#8, 0x9f#8, 0x93#8, 0xc9#8, 0x9c#8, 0xef#8]
  | 14 => [0xa0#8, 0xe0#8, 0x3b#8, 0x4d#8, 0xae#8, 0x2a#8, 0xf5#8, 0xb0#8,
           0xc8#8, 0xeb#8, 0xbb#8, 0x3c#8, 0x83#8, 0x53#8, 0x99#8, 0x61#8]
  | 15 => [0x17#8, 0x2b#8, 0x04#8, 0x7e#8, 0xba#8, 0x77#8, 0xd6#8, 0x26#8,
           0xe1#8, 0x69#8, 0x14#8, 0x63#8, 0x55#8, 0x21#8, 0x0c#8, 0x7d#8]
  | _ => []

/-- The FIPS 197 AES S-box substitution on 8-bit bytes. -/
def aesSBox (b : BitVec 8) : BitVec 8 :=
  (aesSBoxRow (b.toNat / 16)).getD (b.toNat % 16) 0#8

/-- The FIPS 197 AES inverse S-box substitution on 8-bit bytes. -/
def aesInvSBox (b : BitVec 8) : BitVec 8 :=
  (aesInvSBoxRow (b.toNat / 16)).getD (b.toNat % 16) 0#8

/-- `aesInvSBox` is a left inverse of `aesSBox` on all 256 bytes. -/
@[simp] theorem aesInvSBox_aesSBox (b : BitVec 8) : aesInvSBox (aesSBox b) = b := by
  revert b; decide

/-- `aesSBox` is a left inverse of `aesInvSBox` on all 256 bytes. -/
@[simp] theorem aesSBox_aesInvSBox (b : BitVec 8) : aesSBox (aesInvSBox b) = b := by
  revert b; decide

/-- Multiplication by `x` in the AES byte field `𝔽_2[x] / (x^8 + x^4 + x^3 + x + 1)`. -/
def aesXtime (b : BitVec 8) : BitVec 8 :=
  if b.msb then (b <<< 1) ^^^ 0x1b#8 else b <<< 1

/-- Multiplication in the AES byte field `𝔽_2[x] / (x^8 + x^4 + x^3 + x + 1)`. -/
def aesGF256Mul (a b : BitVec 8) : BitVec 8 :=
  go 8 a b 0#8
where
  go : ℕ → BitVec 8 → BitVec 8 → BitVec 8 → BitVec 8
    | 0, _, _, acc => acc
    | k + 1, x, y, acc =>
      go k (aesXtime x) (y >>> 1) (if y.getLsbD 0 then acc ^^^ x else acc)

private def forceBV8 {α : Sort*} (b : BitVec 8) (f : BitVec 8 → α) : α :=
  match b.toNat with
  | 0 => f 0#8
  | n + 1 => f (BitVec.ofNat 8 (n + 1))

/-- `b ^ 254` in `𝔽_{2^8}` computes the multiplicative inverse (sending `0 ↦ 0`). -/
def aesGF256Inv (b : BitVec 8) : BitVec 8 :=
  forceBV8 (aesGF256Mul b b) fun b2 =>
  forceBV8 (aesGF256Mul b2 b) fun b3 =>
  forceBV8 (aesGF256Mul b3 b3) fun b6 =>
  forceBV8 (aesGF256Mul b6 b6) fun b12 =>
  forceBV8 (aesGF256Mul b12 b3) fun b15 =>
  forceBV8 (aesGF256Mul b15 b15) fun b30 =>
  forceBV8 (aesGF256Mul b30 b30) fun b60 =>
  forceBV8 (aesGF256Mul b60 b60) fun b120 =>
  forceBV8 (aesGF256Mul b120 b6) fun b126 =>
  forceBV8 (aesGF256Mul b126 b) fun b127 =>
  aesGF256Mul b127 b127

/-- The FIPS 197 affine transformation `y ↦ y ⊕ (y <<<_rot 1) ⊕ ... ⊕ (y <<<_rot 4) ⊕ 0x63`. -/
def aesSBoxAffine (y : BitVec 8) : BitVec 8 :=
  forceBV8 y fun z =>
    z ^^^ z.rotateLeft 1 ^^^ z.rotateLeft 2 ^^^ z.rotateLeft 3 ^^^ z.rotateLeft 4 ^^^ 0x63#8

/-- `aesSBox` agrees with the algebraic FIPS 197 definition (`𝔽_{2^8}` inverse followed by the
affine map) on all 256 bytes. -/
theorem aesSBox_eq_algebraic (b : BitVec 8) : aesSBox b = aesSBoxAffine (aesGF256Inv b) := by
  revert b; decide

private def AESCol.map (f : BitVec 8 → BitVec 8) (c : AESCol) : AESCol :=
  ⟨f c.r0, f c.r1, f c.r2, f c.r3⟩

/-- FIPS 197 `SubBytes` transformation. -/
def aesSubBytes (s : AESState) : AESState :=
  ⟨s.c0.map aesSBox, s.c1.map aesSBox, s.c2.map aesSBox, s.c3.map aesSBox⟩

/-- FIPS 197 `InvSubBytes` transformation. -/
def aesInvSubBytes (s : AESState) : AESState :=
  ⟨s.c0.map aesInvSBox, s.c1.map aesInvSBox, s.c2.map aesInvSBox, s.c3.map aesInvSBox⟩

@[simp] theorem aesInvSubBytes_aesSubBytes (s : AESState) :
    aesInvSubBytes (aesSubBytes s) = s := by
  rcases s with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩
  simp [aesInvSubBytes, aesSubBytes, AESCol.map]

@[simp] theorem aesSubBytes_aesInvSubBytes (s : AESState) :
    aesSubBytes (aesInvSubBytes s) = s := by
  rcases s with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩
  simp [aesInvSubBytes, aesSubBytes, AESCol.map]

/-! ### FIPS 197 ShiftRows and InvShiftRows -/

/-- FIPS 197 `ShiftRows` transformation. -/
def aesShiftRows (s : AESState) : AESState :=
  ⟨⟨s.c0.r0, s.c1.r1, s.c2.r2, s.c3.r3⟩,
   ⟨s.c1.r0, s.c2.r1, s.c3.r2, s.c0.r3⟩,
   ⟨s.c2.r0, s.c3.r1, s.c0.r2, s.c1.r3⟩,
   ⟨s.c3.r0, s.c0.r1, s.c1.r2, s.c2.r3⟩⟩

/-- FIPS 197 `InvShiftRows` transformation. -/
def aesInvShiftRows (s : AESState) : AESState :=
  ⟨⟨s.c0.r0, s.c3.r1, s.c2.r2, s.c1.r3⟩,
   ⟨s.c1.r0, s.c0.r1, s.c3.r2, s.c2.r3⟩,
   ⟨s.c2.r0, s.c1.r1, s.c0.r2, s.c3.r3⟩,
   ⟨s.c3.r0, s.c2.r1, s.c1.r2, s.c0.r3⟩⟩

@[simp] theorem aesInvShiftRows_aesShiftRows (s : AESState) :
    aesInvShiftRows (aesShiftRows s) = s := by
  rcases s with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩
  rfl

@[simp] theorem aesShiftRows_aesInvShiftRows (s : AESState) :
    aesShiftRows (aesInvShiftRows s) = s := by
  rcases s with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩
  rfl

/-! ### FIPS 197 MixColumns and InvMixColumns -/

private def mul2 (b : BitVec 8) : BitVec 8 := aesXtime b
private def mul3 (b : BitVec 8) : BitVec 8 := aesXtime b ^^^ b
private def mul4 (b : BitVec 8) : BitVec 8 := aesXtime (aesXtime b)
private def mul8 (b : BitVec 8) : BitVec 8 := aesXtime (mul4 b)
private def mul9 (b : BitVec 8) : BitVec 8 := mul8 b ^^^ b
private def mul11 (b : BitVec 8) : BitVec 8 := mul8 b ^^^ mul2 b ^^^ b
private def mul13 (b : BitVec 8) : BitVec 8 := mul8 b ^^^ mul4 b ^^^ b
private def mul14 (b : BitVec 8) : BitVec 8 := mul8 b ^^^ mul4 b ^^^ mul2 b

private lemma aesXtime_xor (a b : BitVec 8) :
    aesXtime (a ^^^ b) = aesXtime a ^^^ aesXtime b := by
  unfold aesXtime
  rw [BitVec.msb_xor, BitVec.shiftLeft_xor_distrib]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases a.msb <;> cases b.msb <;>
    simp [BitVec.getLsbD_xor, Bool.xor_comm, Bool.xor_left_comm]

private lemma mul2_xor (a b : BitVec 8) : mul2 (a ^^^ b) = mul2 a ^^^ mul2 b := aesXtime_xor a b

private lemma mul3_xor (a b : BitVec 8) : mul3 (a ^^^ b) = mul3 a ^^^ mul3 b := by
  unfold mul3; rw [aesXtime_xor]; ac_rfl

private lemma mul4_xor (a b : BitVec 8) : mul4 (a ^^^ b) = mul4 a ^^^ mul4 b := by
  unfold mul4; rw [aesXtime_xor, aesXtime_xor]

private lemma mul8_xor (a b : BitVec 8) : mul8 (a ^^^ b) = mul8 a ^^^ mul8 b := by
  unfold mul8; rw [mul4_xor, aesXtime_xor]

private lemma mul9_xor (a b : BitVec 8) : mul9 (a ^^^ b) = mul9 a ^^^ mul9 b := by
  unfold mul9; rw [mul8_xor]; ac_rfl

private lemma mul11_xor (a b : BitVec 8) : mul11 (a ^^^ b) = mul11 a ^^^ mul11 b := by
  unfold mul11; rw [mul8_xor, mul2_xor]; ac_rfl

private lemma mul13_xor (a b : BitVec 8) : mul13 (a ^^^ b) = mul13 a ^^^ mul13 b := by
  unfold mul13; rw [mul8_xor, mul4_xor]; ac_rfl

private lemma mul14_xor (a b : BitVec 8) : mul14 (a ^^^ b) = mul14 a ^^^ mul14 b := by
  unfold mul14; rw [mul8_xor, mul4_xor, mul2_xor]; ac_rfl

private lemma bv8_xor4_rearrange
    (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 d1 d2 d3 d4 : BitVec 8) :
    (a1 ^^^ b1 ^^^ c1 ^^^ d1) ^^^ (a2 ^^^ b2 ^^^ c2 ^^^ d2) ^^^
    (a3 ^^^ b3 ^^^ c3 ^^^ d3) ^^^ (a4 ^^^ b4 ^^^ c4 ^^^ d4) =
    (a1 ^^^ a2 ^^^ a3 ^^^ a4) ^^^ (b1 ^^^ b2 ^^^ b3 ^^^ b4) ^^^
    (c1 ^^^ c2 ^^^ c3 ^^^ c4) ^^^ (d1 ^^^ d2 ^^^ d3 ^^^ d4) := by
  ac_rfl

private def aesMixCol (c : AESCol) : AESCol :=
  ⟨mul2 c.r0 ^^^ mul3 c.r1 ^^^ c.r2 ^^^ c.r3,
   c.r0 ^^^ mul2 c.r1 ^^^ mul3 c.r2 ^^^ c.r3,
   c.r0 ^^^ c.r1 ^^^ mul2 c.r2 ^^^ mul3 c.r3,
   mul3 c.r0 ^^^ c.r1 ^^^ c.r2 ^^^ mul2 c.r3⟩

private def aesInvMixCol (c : AESCol) : AESCol :=
  ⟨mul14 c.r0 ^^^ mul11 c.r1 ^^^ mul13 c.r2 ^^^ mul9 c.r3,
   mul9 c.r0 ^^^ mul14 c.r1 ^^^ mul11 c.r2 ^^^ mul13 c.r3,
   mul13 c.r0 ^^^ mul9 c.r1 ^^^ mul14 c.r2 ^^^ mul11 c.r3,
   mul11 c.r0 ^^^ mul13 c.r1 ^^^ mul9 c.r2 ^^^ mul14 c.r3⟩

private lemma mix_inv_diag (b : BitVec 8) :
    mul14 (mul2 b) ^^^ mul11 b ^^^ mul13 b ^^^ mul9 (mul3 b) = b := by revert b; decide

private lemma mix_inv_off1 (b : BitVec 8) :
    mul14 (mul3 b) ^^^ mul11 (mul2 b) ^^^ mul13 b ^^^ mul9 b = 0#8 := by revert b; decide

private lemma mix_inv_off2 (b : BitVec 8) :
    mul14 b ^^^ mul11 (mul3 b) ^^^ mul13 (mul2 b) ^^^ mul9 b = 0#8 := by revert b; decide

private lemma mix_inv_off3 (b : BitVec 8) :
    mul14 b ^^^ mul11 b ^^^ mul13 (mul3 b) ^^^ mul9 (mul2 b) = 0#8 := by revert b; decide

private lemma inv_mix_diag (b : BitVec 8) :
    mul2 (mul14 b) ^^^ mul3 (mul9 b) ^^^ mul13 b ^^^ mul11 b = b := by revert b; decide

private lemma inv_mix_off1 (b : BitVec 8) :
    mul2 (mul11 b) ^^^ mul3 (mul14 b) ^^^ mul9 b ^^^ mul13 b = 0#8 := by revert b; decide

private lemma inv_mix_off2 (b : BitVec 8) :
    mul2 (mul13 b) ^^^ mul3 (mul11 b) ^^^ mul14 b ^^^ mul9 b = 0#8 := by revert b; decide

private lemma inv_mix_off3 (b : BitVec 8) :
    mul2 (mul9 b) ^^^ mul3 (mul13 b) ^^^ mul11 b ^^^ mul14 b = 0#8 := by revert b; decide

private lemma aesInvMixCol_aesMixCol (c : AESCol) : aesInvMixCol (aesMixCol c) = c := by
  rcases c with ⟨a, b, d, e⟩
  apply AESCol.ext
  · simp only [aesInvMixCol, aesMixCol, mul14_xor, mul11_xor, mul13_xor, mul9_xor]
    rw [bv8_xor4_rearrange, mix_inv_diag, mix_inv_off1, mix_inv_off2, mix_inv_off3]; simp
  · simp only [aesInvMixCol, aesMixCol, mul14_xor, mul11_xor, mul13_xor, mul9_xor]
    rw [bv8_xor4_rearrange]
    have ha : mul9 (mul2 a) ^^^ mul14 a ^^^ mul11 a ^^^ mul13 (mul3 a) = 0#8 := by
      rw [show mul9 (mul2 a) ^^^ mul14 a ^^^ mul11 a ^^^ mul13 (mul3 a) =
        mul14 a ^^^ mul11 a ^^^ mul13 (mul3 a) ^^^ mul9 (mul2 a) by ac_rfl, mix_inv_off3]
    have hb : mul9 (mul3 b) ^^^ mul14 (mul2 b) ^^^ mul11 b ^^^ mul13 b = b := by
      rw [show mul9 (mul3 b) ^^^ mul14 (mul2 b) ^^^ mul11 b ^^^ mul13 b =
        mul14 (mul2 b) ^^^ mul11 b ^^^ mul13 b ^^^ mul9 (mul3 b) by ac_rfl, mix_inv_diag]
    have hd : mul9 d ^^^ mul14 (mul3 d) ^^^ mul11 (mul2 d) ^^^ mul13 d = 0#8 := by
      rw [show mul9 d ^^^ mul14 (mul3 d) ^^^ mul11 (mul2 d) ^^^ mul13 d =
        mul14 (mul3 d) ^^^ mul11 (mul2 d) ^^^ mul13 d ^^^ mul9 d by ac_rfl, mix_inv_off1]
    have he : mul9 e ^^^ mul14 e ^^^ mul11 (mul3 e) ^^^ mul13 (mul2 e) = 0#8 := by
      rw [show mul9 e ^^^ mul14 e ^^^ mul11 (mul3 e) ^^^ mul13 (mul2 e) =
        mul14 e ^^^ mul11 (mul3 e) ^^^ mul13 (mul2 e) ^^^ mul9 e by ac_rfl, mix_inv_off2]
    rw [ha, hb, hd, he]; simp
  · simp only [aesInvMixCol, aesMixCol, mul14_xor, mul11_xor, mul13_xor, mul9_xor]
    rw [bv8_xor4_rearrange]
    have ha : mul13 (mul2 a) ^^^ mul9 a ^^^ mul14 a ^^^ mul11 (mul3 a) = 0#8 := by
      rw [show mul13 (mul2 a) ^^^ mul9 a ^^^ mul14 a ^^^ mul11 (mul3 a) =
        mul14 a ^^^ mul11 (mul3 a) ^^^ mul13 (mul2 a) ^^^ mul9 a by ac_rfl, mix_inv_off2]
    have hb : mul13 (mul3 b) ^^^ mul9 (mul2 b) ^^^ mul14 b ^^^ mul11 b = 0#8 := by
      rw [show mul13 (mul3 b) ^^^ mul9 (mul2 b) ^^^ mul14 b ^^^ mul11 b =
        mul14 b ^^^ mul11 b ^^^ mul13 (mul3 b) ^^^ mul9 (mul2 b) by ac_rfl, mix_inv_off3]
    have hd : mul13 d ^^^ mul9 (mul3 d) ^^^ mul14 (mul2 d) ^^^ mul11 d = d := by
      rw [show mul13 d ^^^ mul9 (mul3 d) ^^^ mul14 (mul2 d) ^^^ mul11 d =
        mul14 (mul2 d) ^^^ mul11 d ^^^ mul13 d ^^^ mul9 (mul3 d) by ac_rfl, mix_inv_diag]
    have he : mul13 e ^^^ mul9 e ^^^ mul14 (mul3 e) ^^^ mul11 (mul2 e) = 0#8 := by
      rw [show mul13 e ^^^ mul9 e ^^^ mul14 (mul3 e) ^^^ mul11 (mul2 e) =
        mul14 (mul3 e) ^^^ mul11 (mul2 e) ^^^ mul13 e ^^^ mul9 e by ac_rfl, mix_inv_off1]
    rw [ha, hb, hd, he]; simp
  · simp only [aesInvMixCol, aesMixCol, mul14_xor, mul11_xor, mul13_xor, mul9_xor]
    rw [bv8_xor4_rearrange]
    have ha : mul11 (mul2 a) ^^^ mul13 a ^^^ mul9 a ^^^ mul14 (mul3 a) = 0#8 := by
      rw [show mul11 (mul2 a) ^^^ mul13 a ^^^ mul9 a ^^^ mul14 (mul3 a) =
        mul14 (mul3 a) ^^^ mul11 (mul2 a) ^^^ mul13 a ^^^ mul9 a by ac_rfl, mix_inv_off1]
    have hb : mul11 (mul3 b) ^^^ mul13 (mul2 b) ^^^ mul9 b ^^^ mul14 b = 0#8 := by
      rw [show mul11 (mul3 b) ^^^ mul13 (mul2 b) ^^^ mul9 b ^^^ mul14 b =
        mul14 b ^^^ mul11 (mul3 b) ^^^ mul13 (mul2 b) ^^^ mul9 b by ac_rfl, mix_inv_off2]
    have hd : mul11 d ^^^ mul13 (mul3 d) ^^^ mul9 (mul2 d) ^^^ mul14 d = 0#8 := by
      rw [show mul11 d ^^^ mul13 (mul3 d) ^^^ mul9 (mul2 d) ^^^ mul14 d =
        mul14 d ^^^ mul11 d ^^^ mul13 (mul3 d) ^^^ mul9 (mul2 d) by ac_rfl, mix_inv_off3]
    have he : mul11 e ^^^ mul13 e ^^^ mul9 (mul3 e) ^^^ mul14 (mul2 e) = e := by
      rw [show mul11 e ^^^ mul13 e ^^^ mul9 (mul3 e) ^^^ mul14 (mul2 e) =
        mul14 (mul2 e) ^^^ mul11 e ^^^ mul13 e ^^^ mul9 (mul3 e) by ac_rfl, mix_inv_diag]
    rw [ha, hb, hd, he]; simp

private lemma aesMixCol_aesInvMixCol (c : AESCol) : aesMixCol (aesInvMixCol c) = c := by
  rcases c with ⟨a, b, d, e⟩
  apply AESCol.ext
  · simp only [aesInvMixCol, aesMixCol, mul2_xor, mul3_xor]
    rw [bv8_xor4_rearrange, inv_mix_diag, inv_mix_off1, inv_mix_off2, inv_mix_off3]; simp
  · simp only [aesInvMixCol, aesMixCol, mul2_xor, mul3_xor]
    rw [bv8_xor4_rearrange]
    have ha : mul14 a ^^^ mul2 (mul9 a) ^^^ mul3 (mul13 a) ^^^ mul11 a = 0#8 := by
      rw [show mul14 a ^^^ mul2 (mul9 a) ^^^ mul3 (mul13 a) ^^^ mul11 a =
        mul2 (mul9 a) ^^^ mul3 (mul13 a) ^^^ mul11 a ^^^ mul14 a by ac_rfl, inv_mix_off3]
    have hb : mul11 b ^^^ mul2 (mul14 b) ^^^ mul3 (mul9 b) ^^^ mul13 b = b := by
      rw [show mul11 b ^^^ mul2 (mul14 b) ^^^ mul3 (mul9 b) ^^^ mul13 b =
        mul2 (mul14 b) ^^^ mul3 (mul9 b) ^^^ mul13 b ^^^ mul11 b by ac_rfl, inv_mix_diag]
    have hd : mul13 d ^^^ mul2 (mul11 d) ^^^ mul3 (mul14 d) ^^^ mul9 d = 0#8 := by
      rw [show mul13 d ^^^ mul2 (mul11 d) ^^^ mul3 (mul14 d) ^^^ mul9 d =
        mul2 (mul11 d) ^^^ mul3 (mul14 d) ^^^ mul9 d ^^^ mul13 d by ac_rfl, inv_mix_off1]
    have he : mul9 e ^^^ mul2 (mul13 e) ^^^ mul3 (mul11 e) ^^^ mul14 e = 0#8 := by
      rw [show mul9 e ^^^ mul2 (mul13 e) ^^^ mul3 (mul11 e) ^^^ mul14 e =
        mul2 (mul13 e) ^^^ mul3 (mul11 e) ^^^ mul14 e ^^^ mul9 e by ac_rfl, inv_mix_off2]
    rw [ha, hb, hd, he]; simp
  · simp only [aesInvMixCol, aesMixCol, mul2_xor, mul3_xor]
    rw [bv8_xor4_rearrange]
    have ha : mul14 a ^^^ mul9 a ^^^ mul2 (mul13 a) ^^^ mul3 (mul11 a) = 0#8 := by
      rw [show mul14 a ^^^ mul9 a ^^^ mul2 (mul13 a) ^^^ mul3 (mul11 a) =
        mul2 (mul13 a) ^^^ mul3 (mul11 a) ^^^ mul14 a ^^^ mul9 a by ac_rfl, inv_mix_off2]
    have hb : mul11 b ^^^ mul14 b ^^^ mul2 (mul9 b) ^^^ mul3 (mul13 b) = 0#8 := by
      rw [show mul11 b ^^^ mul14 b ^^^ mul2 (mul9 b) ^^^ mul3 (mul13 b) =
        mul2 (mul9 b) ^^^ mul3 (mul13 b) ^^^ mul11 b ^^^ mul14 b by ac_rfl, inv_mix_off3]
    have hd : mul13 d ^^^ mul11 d ^^^ mul2 (mul14 d) ^^^ mul3 (mul9 d) = d := by
      rw [show mul13 d ^^^ mul11 d ^^^ mul2 (mul14 d) ^^^ mul3 (mul9 d) =
        mul2 (mul14 d) ^^^ mul3 (mul9 d) ^^^ mul13 d ^^^ mul11 d by ac_rfl, inv_mix_diag]
    have he : mul9 e ^^^ mul13 e ^^^ mul2 (mul11 e) ^^^ mul3 (mul14 e) = 0#8 := by
      rw [show mul9 e ^^^ mul13 e ^^^ mul2 (mul11 e) ^^^ mul3 (mul14 e) =
        mul2 (mul11 e) ^^^ mul3 (mul14 e) ^^^ mul9 e ^^^ mul13 e by ac_rfl, inv_mix_off1]
    rw [ha, hb, hd, he]; simp
  · simp only [aesInvMixCol, aesMixCol, mul2_xor, mul3_xor]
    rw [bv8_xor4_rearrange]
    have ha : mul3 (mul14 a) ^^^ mul9 a ^^^ mul13 a ^^^ mul2 (mul11 a) = 0#8 := by
      rw [show mul3 (mul14 a) ^^^ mul9 a ^^^ mul13 a ^^^ mul2 (mul11 a) =
        mul2 (mul11 a) ^^^ mul3 (mul14 a) ^^^ mul9 a ^^^ mul13 a by ac_rfl, inv_mix_off1]
    have hb : mul3 (mul11 b) ^^^ mul14 b ^^^ mul9 b ^^^ mul2 (mul13 b) = 0#8 := by
      rw [show mul3 (mul11 b) ^^^ mul14 b ^^^ mul9 b ^^^ mul2 (mul13 b) =
        mul2 (mul13 b) ^^^ mul3 (mul11 b) ^^^ mul14 b ^^^ mul9 b by ac_rfl, inv_mix_off2]
    have hd : mul3 (mul13 d) ^^^ mul11 d ^^^ mul14 d ^^^ mul2 (mul9 d) = 0#8 := by
      rw [show mul3 (mul13 d) ^^^ mul11 d ^^^ mul14 d ^^^ mul2 (mul9 d) =
        mul2 (mul9 d) ^^^ mul3 (mul13 d) ^^^ mul11 d ^^^ mul14 d by ac_rfl, inv_mix_off3]
    have he : mul3 (mul9 e) ^^^ mul13 e ^^^ mul11 e ^^^ mul2 (mul14 e) = e := by
      rw [show mul3 (mul9 e) ^^^ mul13 e ^^^ mul11 e ^^^ mul2 (mul14 e) =
        mul2 (mul14 e) ^^^ mul3 (mul9 e) ^^^ mul13 e ^^^ mul11 e by ac_rfl, inv_mix_diag]
    rw [ha, hb, hd, he]; simp

/-- FIPS 197 `MixColumns` transformation. -/
def aesMixColumns (s : AESState) : AESState :=
  ⟨aesMixCol s.c0, aesMixCol s.c1, aesMixCol s.c2, aesMixCol s.c3⟩

/-- FIPS 197 `InvMixColumns` transformation. -/
def aesInvMixColumns (s : AESState) : AESState :=
  ⟨aesInvMixCol s.c0, aesInvMixCol s.c1, aesInvMixCol s.c2, aesInvMixCol s.c3⟩

@[simp] theorem aesInvMixColumns_aesMixColumns (s : AESState) :
    aesInvMixColumns (aesMixColumns s) = s := by
  rcases s with ⟨c0, c1, c2, c3⟩
  simp [aesInvMixColumns, aesMixColumns, aesInvMixCol_aesMixCol]

@[simp] theorem aesMixColumns_aesInvMixColumns (s : AESState) :
    aesMixColumns (aesInvMixColumns s) = s := by
  rcases s with ⟨c0, c1, c2, c3⟩
  simp [aesInvMixColumns, aesMixColumns, aesMixCol_aesInvMixCol]

/-! ### FIPS 197 AES-128 Key Expansion and 10-Round Cipher -/

private def forceNat {α : Sort*} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | k + 1 => f (k + 1)

private lemma forceNat_eq {α : Sort*} (n : ℕ) (f : ℕ → α) : forceNat n f = f n := by
  cases n <;> rfl

private def forceCol32 {α : Sort*} (c : AESCol) (f : AESCol → α) : α :=
  forceNat (packColNat c) fun m =>
    f ⟨BitVec.ofNat 8 (m / 2 ^ 24), BitVec.ofNat 8 (m / 2 ^ 16),
       BitVec.ofNat 8 (m / 2 ^ 8), BitVec.ofNat 8 m⟩

private def forceState128 {α : Sort*} (s : AESState) (f : AESState → α) : α :=
  forceNat (aesStateToBitVec128 s).toNat fun m =>
    f (bitVec128ToAESState (BitVec.ofNat 128 m))

private lemma unpack_packColNat (c : AESCol) :
    (⟨BitVec.ofNat 8 (packColNat c / 2 ^ 24), BitVec.ofNat 8 (packColNat c / 2 ^ 16),
      BitVec.ofNat 8 (packColNat c / 2 ^ 8), BitVec.ofNat 8 (packColNat c)⟩ : AESCol) = c := by
  rcases c with ⟨r0, r1, r2, r3⟩
  have h0 := r0.isLt; have h1 := r1.isLt; have h2 := r2.isLt; have h3 := r3.isLt
  unfold packColNat
  apply AESCol.ext <;> apply BitVec.eq_of_toNat_eq <;> simp only [BitVec.toNat_ofNat] <;> omega

private lemma forceCol32_eq {α : Sort*} (c : AESCol) (f : AESCol → α) :
    forceCol32 c f = f c := by
  rw [forceCol32, forceNat_eq, unpack_packColNat]

private lemma forceState128_eq {α : Sort*} (s : AESState) (f : AESState → α) :
    forceState128 s f = f s := by
  rw [forceState128, forceNat_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq,
    bitVec128ToAESState_aesStateToBitVec128]

/-- One AES-128 key expansion step producing the next 16-byte round key using round constant
`rcon`. -/
def aesNextRoundKey (k : AESState) (rcon : BitVec 8) : AESState :=
  let t : AESCol := ⟨aesSBox k.c3.r1 ^^^ rcon, aesSBox k.c3.r2, aesSBox k.c3.r3, aesSBox k.c3.r0⟩
  forceCol32 (k.c0.xor t) fun w0 =>
  forceCol32 (k.c1.xor w0) fun w1 =>
  forceCol32 (k.c2.xor w1) fun w2 =>
  ⟨w0, w1, w2, k.c3.xor w2⟩

private def withAES128Keys {α : Sort*} (key : AESState)
    (f : AESState → AESState → AESState → AESState → AESState →
         AESState → AESState → AESState → AESState → AESState → α) : α :=
  forceState128 (aesNextRoundKey key 0x01#8) fun k1 =>
  forceState128 (aesNextRoundKey k1 0x02#8) fun k2 =>
  forceState128 (aesNextRoundKey k2 0x04#8) fun k3 =>
  forceState128 (aesNextRoundKey k3 0x08#8) fun k4 =>
  forceState128 (aesNextRoundKey k4 0x10#8) fun k5 =>
  forceState128 (aesNextRoundKey k5 0x20#8) fun k6 =>
  forceState128 (aesNextRoundKey k6 0x40#8) fun k7 =>
  forceState128 (aesNextRoundKey k7 0x80#8) fun k8 =>
  forceState128 (aesNextRoundKey k8 0x1b#8) fun k9 =>
  forceState128 (aesNextRoundKey k9 0x36#8) fun k10 =>
  f k1 k2 k3 k4 k5 k6 k7 k8 k9 k10

private def aes128EncryptWithKeys
    (k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 pt : AESState) : AESState :=
  let r (k s : AESState) : AESState :=
    aesAddRoundKey (aesMixColumns (aesShiftRows (aesSubBytes s))) k
  forceState128 (aesAddRoundKey pt k0) fun s0 =>
  forceState128 (r k1 s0) fun s1 =>
  forceState128 (r k2 s1) fun s2 =>
  forceState128 (r k3 s2) fun s3 =>
  forceState128 (r k4 s3) fun s4 =>
  forceState128 (r k5 s4) fun s5 =>
  forceState128 (r k6 s5) fun s6 =>
  forceState128 (r k7 s6) fun s7 =>
  forceState128 (r k8 s7) fun s8 =>
  forceState128 (r k9 s8) fun s9 =>
  aesAddRoundKey (aesShiftRows (aesSubBytes s9)) k10

private def aes128DecryptWithKeys
    (k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 ct : AESState) : AESState :=
  let invR (k s : AESState) : AESState :=
    aesInvSubBytes (aesInvShiftRows (aesInvMixColumns (aesAddRoundKey s k)))
  forceState128 (aesInvSubBytes (aesInvShiftRows (aesAddRoundKey ct k10))) fun s9 =>
  forceState128 (invR k9 s9) fun s8 =>
  forceState128 (invR k8 s8) fun s7 =>
  forceState128 (invR k7 s7) fun s6 =>
  forceState128 (invR k6 s6) fun s5 =>
  forceState128 (invR k5 s5) fun s4 =>
  forceState128 (invR k4 s4) fun s3 =>
  forceState128 (invR k3 s3) fun s2 =>
  forceState128 (invR k2 s2) fun s1 =>
  forceState128 (invR k1 s1) fun s0 =>
  aesAddRoundKey s0 k0

/-- Full 10-round FIPS 197 AES-128 encryption on `AESState`. -/
def aes128EncryptState (key pt : AESState) : AESState :=
  withAES128Keys key fun k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 =>
    aes128EncryptWithKeys key k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 pt

/-- Full 10-round FIPS 197 AES-128 decryption on `AESState`. -/
def aes128DecryptState (key ct : AESState) : AESState :=
  withAES128Keys key fun k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 =>
    aes128DecryptWithKeys key k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 ct

private lemma withAES128Keys_cancel {α : Sort*} (key : AESState)
    (f : AESState → AESState → AESState → AESState → AESState →
         AESState → AESState → AESState → AESState → AESState → α)
    (g : AESState → AESState → AESState → AESState → AESState →
         AESState → AESState → AESState → AESState → AESState → α → α)
    (out : α)
    (h : ∀ k1 k2 k3 k4 k5 k6 k7 k8 k9 k10,
      g k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 (f k1 k2 k3 k4 k5 k6 k7 k8 k9 k10) = out) :
    withAES128Keys key (fun k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 =>
      g k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 (withAES128Keys key f)) = out := by
  have hev : ∀ (h' : AESState → AESState → AESState → AESState → AESState →
      AESState → AESState → AESState → AESState → AESState → α),
      withAES128Keys key h' =
        let k1 := aesNextRoundKey key 0x01#8
        let k2 := aesNextRoundKey k1 0x02#8
        let k3 := aesNextRoundKey k2 0x04#8
        let k4 := aesNextRoundKey k3 0x08#8
        let k5 := aesNextRoundKey k4 0x10#8
        let k6 := aesNextRoundKey k5 0x20#8
        let k7 := aesNextRoundKey k6 0x40#8
        let k8 := aesNextRoundKey k7 0x80#8
        let k9 := aesNextRoundKey k8 0x1b#8
        let k10 := aesNextRoundKey k9 0x36#8
        h' k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 := by
    intro h'
    unfold withAES128Keys
    set k1 := aesNextRoundKey key 0x01#8
    rw [forceState128_eq]
    set k2 := aesNextRoundKey k1 0x02#8
    rw [forceState128_eq]
    set k3 := aesNextRoundKey k2 0x04#8
    rw [forceState128_eq]
    set k4 := aesNextRoundKey k3 0x08#8
    rw [forceState128_eq]
    set k5 := aesNextRoundKey k4 0x10#8
    rw [forceState128_eq]
    set k6 := aesNextRoundKey k5 0x20#8
    rw [forceState128_eq]
    set k7 := aesNextRoundKey k6 0x40#8
    rw [forceState128_eq]
    set k8 := aesNextRoundKey k7 0x80#8
    rw [forceState128_eq]
    set k9 := aesNextRoundKey k8 0x1b#8
    rw [forceState128_eq]
    set k10 := aesNextRoundKey k9 0x36#8
    rw [forceState128_eq]
  rw [hev, hev]
  exact h _ _ _ _ _ _ _ _ _ _

/-- AES-128 decryption inverts encryption on all states. -/
theorem aes128DecryptState_aes128EncryptState (key pt : AESState) :
    aes128DecryptState key (aes128EncryptState key pt) = pt := by
  unfold aes128DecryptState aes128EncryptState
  exact withAES128Keys_cancel key _ _ pt fun k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 => by
    simp only [aes128DecryptWithKeys, aes128EncryptWithKeys, forceState128_eq,
      aesAddRoundKey_cancel, aesInvShiftRows_aesShiftRows, aesInvSubBytes_aesSubBytes,
      aesInvMixColumns_aesMixColumns]

/-- AES-128 encryption inverts decryption on all states. -/
theorem aes128EncryptState_aes128DecryptState (key ct : AESState) :
    aes128EncryptState key (aes128DecryptState key ct) = ct := by
  unfold aes128DecryptState aes128EncryptState
  exact withAES128Keys_cancel key _ _ ct fun k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 => by
    simp only [aes128DecryptWithKeys, aes128EncryptWithKeys, forceState128_eq,
      aesAddRoundKey_cancel, aesShiftRows_aesInvShiftRows, aesSubBytes_aesInvSubBytes,
      aesMixColumns_aesInvMixColumns]

/-- AES-128 encryption on 128-bit words in big-endian byte display order. -/
def aes128Encrypt (key pt : BitVec 128) : BitVec 128 :=
  aesStateToBitVec128 (aes128EncryptState (bitVec128ToAESState key) (bitVec128ToAESState pt))

/-- AES-128 decryption on 128-bit words in big-endian byte display order. -/
def aes128Decrypt (key ct : BitVec 128) : BitVec 128 :=
  aesStateToBitVec128 (aes128DecryptState (bitVec128ToAESState key) (bitVec128ToAESState ct))

/-- `aes128Decrypt` is a left inverse of `aes128Encrypt` on all 128-bit blocks. -/
theorem aes128Decrypt_aes128Encrypt (key pt : BitVec 128) :
    aes128Decrypt key (aes128Encrypt key pt) = pt := by
  simp only [aes128Decrypt, aes128Encrypt, bitVec128ToAESState_aesStateToBitVec128,
    aes128DecryptState_aes128EncryptState, aesStateToBitVec128_bitVec128ToAESState]

/-- `aes128Encrypt` is a left inverse of `aes128Decrypt` on all 128-bit blocks. -/
theorem aes128Encrypt_aes128Decrypt (key ct : BitVec 128) :
    aes128Encrypt key (aes128Decrypt key ct) = ct := by
  simp only [aes128Decrypt, aes128Encrypt, bitVec128ToAESState_aesStateToBitVec128,
    aes128EncryptState_aes128DecryptState, aesStateToBitVec128_bitVec128ToAESState]

/-- AES-128 as a genuine `Equiv.Perm (BitString 128)` indexed by 128-bit keys. -/
def aes128Perm (key : BitString 128) : Equiv.Perm (BitString 128) where
  toFun pt := BitString.equivBitVec.symm
    (aes128Encrypt (BitString.equivBitVec key) (BitString.equivBitVec pt))
  invFun ct := BitString.equivBitVec.symm
    (aes128Decrypt (BitString.equivBitVec key) (BitString.equivBitVec ct))
  left_inv pt := by
    simp only [Equiv.apply_symm_apply, aes128Decrypt_aes128Encrypt, Equiv.symm_apply_apply]
  right_inv ct := by
    simp only [Equiv.apply_symm_apply, aes128Encrypt_aes128Decrypt, Equiv.symm_apply_apply]

/-- Forward action of `aes128Perm` viewed via `Cslib.BitString.equivBitVec`. -/
theorem equivBitVec_aes128Perm (key pt : BitString 128) :
    BitString.equivBitVec (aes128Perm key pt) =
      aes128Encrypt (BitString.equivBitVec key) (BitString.equivBitVec pt) := by
  simp [aes128Perm]

/-- IEEE 1619 byte-swapped AES-128 permutation on `BitString 128`, conjugating `aes128Encrypt` by
`byteSwap128` so that `BitString 128` polynomial bit order (`mulAlphaBitString`) coincides with
IEEE 1619 little-endian byte order (`mulAlphaBytes`) as used in Example 1 (`main.tex:155-170`). -/
def aes128IEEEPerm (key : BitVec 128) : Equiv.Perm (BitString 128) where
  toFun pt := BitString.equivBitVec.symm
    (byteSwap128 (aes128Encrypt key (byteSwap128 (BitString.equivBitVec pt))))
  invFun ct := BitString.equivBitVec.symm
    (byteSwap128 (aes128Decrypt key (byteSwap128 (BitString.equivBitVec ct))))
  left_inv pt := by
    simp only [Equiv.apply_symm_apply, byteSwap128_byteSwap128, aes128Decrypt_aes128Encrypt,
      Equiv.symm_apply_apply]
  right_inv ct := by
    simp only [Equiv.apply_symm_apply, byteSwap128_byteSwap128, aes128Encrypt_aes128Decrypt,
      Equiv.symm_apply_apply]

/-- Forward action of `aes128IEEEPerm` on a byte-swapped 128-bit word. -/
theorem aes128IEEEPerm_apply_symm (key x : BitVec 128) :
    aes128IEEEPerm key (BitString.equivBitVec.symm (byteSwap128 x)) =
      BitString.equivBitVec.symm (byteSwap128 (aes128Encrypt key x)) := by
  simp only [aes128IEEEPerm, Equiv.coe_fn_mk, Equiv.apply_symm_apply, byteSwap128_byteSwap128]

/-! ### Example 1 (`main.tex:143-172`): AES-XTS-128 encryption of one sector with two blocks -/

/-- Sector number `N` in Example 1 (`main.tex:146`). -/
@[expose] def example1N : BitVec 128 := 0x00000000000000000000000000000001#128

/-- Data encryption key `K` in Example 1 (`main.tex:147`). -/
@[expose] def example1K : BitVec 128 := 0x11111111111111111111111111111111#128

/-- Tweak encryption key `K_T` in Example 1 (`main.tex:148`). -/
@[expose] def example1KT : BitVec 128 := 0x22222222222222222222222222222222#128

/-- Plaintext block `P_{N,0}` in Example 1 (`main.tex:149`). -/
@[expose] def example1P0 : BitVec 128 := 0x44444444444444444444444444444444#128

/-- Plaintext block `P_{N,1}` in Example 1 (`main.tex:150`). -/
@[expose] def example1P1 : BitVec 128 := 0x88888888888888888888888888888888#128

/-- Tweak `T_{N,0} = E_{K_T}(N) = 0x6752ca5febca0f3fc8dc9dfc2a916295` (`main.tex:155`). -/
theorem example1_tweak0 :
    aes128Encrypt example1KT example1N = 0x6752ca5febca0f3fc8dc9dfc2a916295#128 := by
  decide

/-- Tweak `T_{N,1} = T_{N,0} · α^1 = 0x49a494bfd6951f7e90b93bf95522c52a` in IEEE 1619
little-endian byte order (`main.tex:156`). -/
theorem example1_tweak1 :
    mulAlphaBytes (aes128Encrypt example1KT example1N) =
      0x49a494bfd6951f7e90b93bf95522c52a#128 := by
  rw [example1_tweak0]
  decide

/-- True masked plaintext `P_{N,0} ⊕ T_{N,0} = 0x23168e1baf8e4b7b8c98d9b86ed526d1`. -/
theorem example1_xor0 :
    example1P0 ^^^ aes128Encrypt example1KT example1N =
      0x23168e1baf8e4b7b8c98d9b86ed526d1#128 := by
  rw [example1_tweak0]
  decide

/-- Formalization note witness (`main.tex:162`): `P_{N,0} ⊕ T_{N,0} ≠ T_{N,0}`, and applying
AES-128 directly to the printed string `T_{N,0}` does not yield the line-163 output
`0x13f084e65a7ca361f74957c9b11c7710`. -/
theorem example1_line162_discrepancy :
    example1P0 ^^^ aes128Encrypt example1KT example1N ≠ 0x6752ca5febca0f3fc8dc9dfc2a916295#128 ∧
      aes128Encrypt example1K 0x6752ca5febca0f3fc8dc9dfc2a916295#128 ≠
        0x13f084e65a7ca361f74957c9b11c7710#128 := by
  rw [example1_xor0]
  decide

/-- Intermediate AES encryption `E_K(P_{N,0} ⊕ T_{N,0}) = 0x13f084e65a7ca361f74957c9b11c7710`
(`main.tex:163`). -/
theorem example1_enc0 :
    aes128Encrypt example1K (example1P0 ^^^ aes128Encrypt example1KT example1N) =
      0x13f084e65a7ca361f74957c9b11c7710#128 := by
  rw [example1_xor0]
  decide

/-- Ciphertext block `C_{N,0} = 0x74a24eb9b1b6ac5e3f95ca359b8d1585` (`main.tex:164`). -/
theorem example1_ct0 :
    let t0 := aes128Encrypt example1KT example1N
    aes128Encrypt example1K (example1P0 ^^^ t0) ^^^ t0 =
      0x74a24eb9b1b6ac5e3f95ca359b8d1585#128 := by
  dsimp only
  rw [example1_enc0, example1_tweak0]
  decide

/-- Masked plaintext `P_{N,1} ⊕ T_{N,1} = 0xc12c1c375e1d97f61831b371ddaa4da2` (`main.tex:167`). -/
theorem example1_xor1 :
    example1P1 ^^^ mulAlphaBytes (aes128Encrypt example1KT example1N) =
      0xc12c1c375e1d97f61831b371ddaa4da2#128 := by
  rw [example1_tweak1]
  decide

/-- Intermediate AES encryption `E_K(P_{N,1} ⊕ T_{N,1}) = 0x2cada9d22ad34bf19a226c2c824f0364`
(`main.tex:168`). -/
theorem example1_enc1 :
    aes128Encrypt example1K
      (example1P1 ^^^ mulAlphaBytes (aes128Encrypt example1KT example1N)) =
      0x2cada9d22ad34bf19a226c2c824f0364#128 := by
  rw [example1_xor1]
  decide

/-- Ciphertext block `C_{N,1} = 0x65093d6dfc46548f0a9b57d5d76dc64e` (`main.tex:169`). -/
theorem example1_ct1 :
    let t1 := mulAlphaBytes (aes128Encrypt example1KT example1N)
    aes128Encrypt example1K (example1P1 ^^^ t1) ^^^ t1 =
      0x65093d6dfc46548f0a9b57d5d76dc64e#128 := by
  dsimp only
  rw [example1_enc1, example1_tweak1]
  decide

/-- End-to-end connection of Example 1 to the abstract `xtsEncryptBlock` definition via
`aes128IEEEPerm` (block 0 and block 1). -/
theorem example1_xtsEncryptBlock_eq :
    let encode (x : BitVec 128) : BitString 128 := BitString.equivBitVec.symm (byteSwap128 x)
    let decode (s : BitString 128) : BitVec 128 := byteSwap128 (BitString.equivBitVec s)
    decode (xtsEncryptBlock aes128IEEEPerm example1K example1KT (encode example1N) 0
      (encode example1P0)) = 0x74a24eb9b1b6ac5e3f95ca359b8d1585#128 ∧
    decode (xtsEncryptBlock aes128IEEEPerm example1K example1KT (encode example1N) 1
      (encode example1P1)) = 0x65093d6dfc46548f0a9b57d5d76dc64e#128 := by
  have hadd : ∀ a b : BitVec 128,
      BitString.equivBitVec.symm a + BitString.equivBitVec.symm b =
        BitString.equivBitVec.symm (a ^^^ b) := by
    intro a b
    funext i
    simp [BitString.equivBitVec_symm_apply, BitVec.getElem_xor]
    rfl
  constructor
  · dsimp only
    rw [xtsEncryptBlock_eq_cipher_add_tweak, xtsTweak_zero, aes128IEEEPerm_apply_symm, hadd,
      ← byteSwap128_xor, aes128IEEEPerm_apply_symm, hadd, ← byteSwap128_xor,
      Equiv.apply_symm_apply, byteSwap128_byteSwap128]
    exact example1_ct0
  · dsimp only
    rw [xtsEncryptBlock_eq_cipher_add_tweak, xtsTweak_succ, xtsTweak_zero,
      aes128IEEEPerm_apply_symm, mulAlphaBitString_equivBitVec_symm,
      ← byteSwap128_mulAlphaBytes, hadd, ← byteSwap128_xor, aes128IEEEPerm_apply_symm,
      hadd, ← byteSwap128_xor, Equiv.apply_symm_apply, byteSwap128_byteSwap128]
    exact example1_ct1

end Papers.arxiv_2502_18631
