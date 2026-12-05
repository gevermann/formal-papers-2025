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

public import CslibFrontier.Crypto.Computational.Encryption.Cipher
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2502_18631.GF128
import Papers.arxiv_2502_18631.GF128Order
import Mathlib.Tactic.NormNum

/-!
# XTS Encryption Mode, Storage Units, Tweak Recurrence, and Lack of Full Diffusion

Formalizes Sections 2.1–2.2, Definition 1 (`main.tex:113-122`), the shift-and-XOR tweak
recurrence (`main.tex:124-132`), the maximal sector size tweak-distinctness property
(`main.tex:209-212`), and the lack of full diffusion across blocks (`main.tex:245-247`) of
Brož and Sedláček (`arXiv:2502.18631`).

## Main definitions

- Storage unit constants (`byteBits`, `kibBytes`, `mibBytes`, `gibBytes`, `tibBytes`,
  `aesBlockBytes`, `aesBlockBits`, `maxSectorBlocks`).
- `concatBlocks`: bijective concatenation `(Fin m → BitString n) ≃ BitString (m * n)` (`‖`).
- `xtsTweak`, `xtsEncryptBlock`, `xtsDecryptBlock`, `xtsBlockPerm`: single-block XTS encryption
  and decryption (Definition 1, `main.tex:113-122`).
- `xtsEncryptSectorBlocks`, `xtsDecryptSectorBlocks`, `xtsEncryptSector`, `xtsDecryptSector`,
  `xtsSectorCipher`: sector-level XTS mode and `Cslib.Crypto.Cipher` bridge.
- `xtsEncryptDevice`, `xtsDecryptDevice`: full-device XTS encryption and decryption.
- `HasFullBitDiffusion`: full plaintext-to-ciphertext bit diffusion across multi-block sectors.

## Main results

- `kib_mul_1024_eq_mib`, `gib_mul_1024_eq_tib`, `mib_mul_1024_ne_tib`: IEC binary storage unit
  relations (including the witnessing note for `main.tex:78`).
- `tib_blocks_eq`, `tib256_blocks_eq`, `mib16_blocks_eq`, `kib4_blocks_eq`: 128-bit block counts
  for 1 TiB, 256 TiB, 16 MiB, and 4 KiB (`main.tex:203, 210-211`).
- `xtsDecryptBlock_xtsEncryptBlock`, `xtsEncryptBlock_xtsDecryptBlock`,
  `xtsDecryptSector_xtsEncryptSector`, `xtsDecryptDevice_xtsEncryptDevice`,
  `xtsSectorCipher_correct`: invertibility and correctness of XTS mode.
- `xtsTweak_zero`, `xtsTweak_succ`, `xtsTweak_eq_iter`: exact shift-and-XOR recurrence for
  `T_{N,j} = E_{K_T}(N) · α^j` (`main.tex:120, 125-129`).
- `xtsTweak_injective_of_ne_zero`, `xtsTweak_sector_injective`: pairwise distinctness of tweaks
  within any sector of up to `2^{128} - 1` blocks (including IEEE 1619's `J ≤ 2^{20}`).
- `not_hasFullBitDiffusion_xtsEncryptSectorBlocks`: XTS fails full bit diffusion for every
  sector with `J ≥ 2` blocks (`main.tex:246`).
-/

public section

namespace Papers.arxiv_2502_18631

open Cslib Cslib.Crypto

/-! ### Section 2.1: IEC binary storage units and sector block counts -/

/-- Number of bits in one byte (`main.tex:78`). -/
@[expose] def byteBits : ℕ := 8

/-- Number of bytes in one kibibyte (`1 KiB = 2^{10}` bytes, `main.tex:78`). -/
@[expose] def kibBytes : ℕ := 2 ^ 10

/-- Number of bytes in one mebibyte (`1 MiB = 2^{20}` bytes, `main.tex:78`). -/
@[expose] def mibBytes : ℕ := 2 ^ 20

/-- Number of bytes in one gibibyte (`1 GiB = 2^{30}` bytes). -/
@[expose] def gibBytes : ℕ := 2 ^ 30

/-- Number of bytes in one tebibyte (`1 TiB = 2^{40}` bytes, `main.tex:78`). -/
@[expose] def tibBytes : ℕ := 2 ^ 40

/-- AES block size in bytes (`16` bytes, `main.tex:84`). -/
@[expose] def aesBlockBytes : ℕ := 16

/-- AES block size in bits (`128` bits, `main.tex:114`). -/
@[expose] def aesBlockBits : ℕ := 128

/-- IEEE 1619 / NIST SP 800-38E maximal sector size in 128-bit blocks (`J ≤ 2^{20}`,
`main.tex:210`). -/
@[expose] def maxSectorBlocks : ℕ := 2 ^ 20

/-- `16` bytes equal `128` bits. -/
theorem aesBlockBytes_mul_byteBits : aesBlockBytes * byteBits = aesBlockBits := by
  norm_num [aesBlockBytes, byteBits, aesBlockBits]

/-- `1 MiB = 1024 KiB` (`main.tex:78`). -/
theorem kib_mul_1024_eq_mib : 1024 * kibBytes = mibBytes := by
  norm_num [kibBytes, mibBytes]

/-- `1 TiB = 1024 GiB = 2^{20} MiB`. -/
theorem gib_mul_1024_eq_tib : 1024 * gibBytes = tibBytes := by
  norm_num [gibBytes, tibBytes]

/-- Formalization note witness (`main.tex:78`): `1024 MiB` equals `1 GiB = 2^{30}` bytes rather
than `1 TiB = 2^{40}` bytes. -/
theorem mib_mul_1024_ne_tib : 1024 * mibBytes ≠ tibBytes := by
  norm_num [mibBytes, tibBytes]

/-- `1 TiB` contains exactly `2^{36}` 128-bit blocks (`main.tex:203`). -/
theorem tib_blocks_eq : tibBytes / aesBlockBytes = 2 ^ 36 := by
  norm_num [tibBytes, aesBlockBytes]

/-- `256 TiB` contain exactly `2^{44}` 128-bit blocks (`main.tex:203`). -/
theorem tib256_blocks_eq : (256 * tibBytes) / aesBlockBytes = 2 ^ 44 := by
  norm_num [tibBytes, aesBlockBytes]

/-- `16 MiB` contain exactly `2^{20}` 128-bit blocks (`main.tex:210`). -/
theorem mib16_blocks_eq : (16 * mibBytes) / aesBlockBytes = maxSectorBlocks := by
  norm_num [mibBytes, aesBlockBytes, maxSectorBlocks]

/-- A typical `4 KiB` sector contains `2^8 = 256` 128-bit blocks (`main.tex:211`). -/
theorem kib4_blocks_eq : (4 * kibBytes) / aesBlockBytes = 2 ^ 8 := by
  norm_num [kibBytes, aesBlockBytes]

/-- A `4 KiB` sector (`2^8` blocks) is well within the IEEE 1619 limit `2^{20}` (`main.tex:211`). -/
theorem kib4_blocks_le_maxSectorBlocks : (4 * kibBytes) / aesBlockBytes ≤ maxSectorBlocks := by
  norm_num [kibBytes, aesBlockBytes, maxSectorBlocks]

/-! ### Section 2.2: Multi-block concatenation (`‖`) -/

/-- Bijective concatenation `P_0 ‖ P_1 ‖ ... ‖ P_{m-1}` of `m` bit strings of length `n` into a
single bit string of length `m * n` (`main.tex:95, 97, 118-119`). -/
@[expose] def concatBlocks {m n : ℕ} : (Fin m → BitString n) ≃ BitString (m * n) where
  toFun blocks k :=
    let p := finProdFinEquiv.symm k
    blocks p.1 p.2
  invFun word i b := word (finProdFinEquiv (i, b))
  left_inv blocks := by
    funext i b
    change blocks (finProdFinEquiv.symm (finProdFinEquiv (i, b))).1
      (finProdFinEquiv.symm (finProdFinEquiv (i, b))).2 = blocks i b
    rw [Equiv.symm_apply_apply]
  right_inv word := by
    funext k
    exact congrArg word (finProdFinEquiv.apply_symm_apply k)

/-- Evaluating a concatenated block sequence at block `i` and bit `b` returns `blocks i b`. -/
@[simp] theorem concatBlocks_apply_finProdFinEquiv {m n : ℕ} (blocks : Fin m → BitString n)
    (i : Fin m) (b : Fin n) :
    concatBlocks blocks (finProdFinEquiv (i, b)) = blocks i b := by
  change blocks (finProdFinEquiv.symm (finProdFinEquiv (i, b))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i, b))).2 = blocks i b
  rw [Equiv.symm_apply_apply]

/-- Splitting concatenated blocks recovers the original indexed block family. -/
@[simp] theorem concatBlocks_symm_apply {m n : ℕ} (word : BitString (m * n)) (i : Fin m)
    (b : Fin n) :
    concatBlocks.symm word i b = word (finProdFinEquiv (i, b)) := rfl

/-! ### Section 3.1: Definition 1 (XTS encryption mode) -/

section XTSMode

variable {Key : Type*}

/-- The XTS tweak `T_{N,j} := E_{K_T}(N) · α^j` in `𝔽_{2^{128}}` (Definition 1,
`main.tex:120-121`). -/
noncomputable def xtsTweak (E : Key → Equiv.Perm (BitString 128)) (K_T : Key)
    (N : BitString 128) (j : ℕ) : BitString 128 :=
  bitStringEquivXTSField.symm (bitStringEquivXTSField (E K_T N) * xtsAlpha ^ j)

/-- Single-block XTS encryption `C_{N,j} := E_K(P_{N,j} ⊕ T_{N,j}) ⊕ T_{N,j}` (Definition 1,
`main.tex:115-117`). -/
noncomputable def xtsEncryptBlock (E : Key → Equiv.Perm (BitString 128)) (K K_T : Key)
    (N : BitString 128) (j : ℕ) (P : BitString 128) : BitString 128 :=
  E K (P + xtsTweak E K_T N j) + xtsTweak E K_T N j

/-- Single-block XTS decryption `P_{N,j} := E_K^{-1}(C_{N,j} ⊕ T_{N,j}) ⊕ T_{N,j}`. -/
noncomputable def xtsDecryptBlock (E : Key → Equiv.Perm (BitString 128)) (K K_T : Key)
    (N : BitString 128) (j : ℕ) (C : BitString 128) : BitString 128 :=
  (E K).symm (C + xtsTweak E K_T N j) + xtsTweak E K_T N j

/-- At block index `j = 0`, `T_{N,0} = E_{K_T}(N)` (`main.tex:120, 218`). -/
@[simp] theorem xtsTweak_zero (E : Key → Equiv.Perm (BitString 128)) (K_T : Key)
    (N : BitString 128) :
    xtsTweak E K_T N 0 = E K_T N := by
  simp [xtsTweak]

/-- Shift-and-XOR tweak recurrence `T_{N,j+1} = T_{N,j} · α` (`main.tex:120, 125-129`). -/
theorem xtsTweak_succ (E : Key → Equiv.Perm (BitString 128)) (K_T : Key)
    (N : BitString 128) (j : ℕ) :
    xtsTweak E K_T N (j + 1) = mulAlphaBitString (xtsTweak E K_T N j) := by
  apply bitStringEquivXTSField.injective
  rw [bitStringEquivXTSField_mulAlphaBitString]
  simp only [xtsTweak, AddEquiv.apply_symm_apply, pow_succ, mul_assoc]

/-- `T_{N,j}` equals `j`-fold iteration of shift-and-XOR multiplication by `α` on `E_{K_T}(N)`. -/
theorem xtsTweak_eq_iter (E : Key → Equiv.Perm (BitString 128)) (K_T : Key)
    (N : BitString 128) (j : ℕ) :
    xtsTweak E K_T N j = mulAlphaBitString^[j] (E K_T N) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [xtsTweak_succ, ih, Function.iterate_succ_apply']

/-- Exact `BitVec 128` shift-and-XOR step for `T_{N,j+1}` (`main.tex:125-129`). -/
theorem equivBitVec_xtsTweak_succ (E : Key → Equiv.Perm (BitString 128)) (K_T : Key)
    (N : BitString 128) (j : ℕ) :
    BitString.equivBitVec (xtsTweak E K_T N (j + 1)) =
      if (BitString.equivBitVec (xtsTweak E K_T N j)).msb then
        ((BitString.equivBitVec (xtsTweak E K_T N j)) <<< 1) ^^^ xtsFeedbackConst
      else
        (BitString.equivBitVec (xtsTweak E K_T N j)) <<< 1 := by
  rw [xtsTweak_succ, equivBitVec_mulAlphaBitString]

/-- Removing the outer tweak mask from `xtsEncryptBlock` leaves `E_K(P ⊕ T_{N,j})`. -/
theorem xtsEncryptBlock_add_tweak (E : Key → Equiv.Perm (BitString 128)) (K K_T : Key)
    (N : BitString 128) (j : ℕ) (P : BitString 128) :
    xtsEncryptBlock E K K_T N j P + xtsTweak E K_T N j =
      E K (P + xtsTweak E K_T N j) := by
  simp only [xtsEncryptBlock, BitString.add_cancel_right]

/-- Removing the outer tweak mask from `xtsDecryptBlock` leaves `E_K^{-1}(C ⊕ T_{N,j})`. -/
theorem xtsDecryptBlock_add_tweak (E : Key → Equiv.Perm (BitString 128)) (K K_T : Key)
    (N : BitString 128) (j : ℕ) (C : BitString 128) :
    xtsDecryptBlock E K K_T N j C + xtsTweak E K_T N j =
      (E K).symm (C + xtsTweak E K_T N j) := by
  simp only [xtsDecryptBlock, BitString.add_cancel_right]

/-- Shifting the tweak mask of `xtsEncryptBlock` to the right-hand side. -/
theorem xtsEncryptBlock_eq_cipher_add_tweak (E : Key → Equiv.Perm (BitString 128)) (K K_T : Key)
    (N : BitString 128) (j : ℕ) (P : BitString 128) :
    xtsEncryptBlock E K K_T N j P =
      E K (P + xtsTweak E K_T N j) + xtsTweak E K_T N j := by
  rw [← xtsEncryptBlock_add_tweak, BitString.add_cancel_right]

/-- Shifting the tweak mask of `xtsDecryptBlock` to the right-hand side. -/
theorem xtsDecryptBlock_eq_invCipher_add_tweak (E : Key → Equiv.Perm (BitString 128)) (K K_T : Key)
    (N : BitString 128) (j : ℕ) (C : BitString 128) :
    xtsDecryptBlock E K K_T N j C =
      (E K).symm (C + xtsTweak E K_T N j) + xtsTweak E K_T N j := by
  rw [← xtsDecryptBlock_add_tweak, BitString.add_cancel_right]

/-- Decrypting the all-zero ciphertext block `0` at `(N, j)` yields
`E_K^{-1}(T_{N,j}) ⊕ T_{N,j}`. -/
@[simp] theorem xtsDecryptBlock_zero (E : Key → Equiv.Perm (BitString 128)) (K K_T : Key)
    (N : BitString 128) (j : ℕ) :
    xtsDecryptBlock E K K_T N j 0 = (E K).symm (xtsTweak E K_T N j) + xtsTweak E K_T N j := by
  simp only [xtsDecryptBlock, zero_add]

/-- Single-block XTS decryption inverts encryption. -/
@[simp] theorem xtsDecryptBlock_xtsEncryptBlock (E : Key → Equiv.Perm (BitString 128))
    (K K_T : Key) (N : BitString 128) (j : ℕ) (P : BitString 128) :
    xtsDecryptBlock E K K_T N j (xtsEncryptBlock E K K_T N j P) = P := by
  simp only [xtsDecryptBlock, xtsEncryptBlock, BitString.add_cancel_right,
    Equiv.symm_apply_apply]

/-- Single-block XTS encryption inverts decryption. -/
@[simp] theorem xtsEncryptBlock_xtsDecryptBlock (E : Key → Equiv.Perm (BitString 128))
    (K K_T : Key) (N : BitString 128) (j : ℕ) (C : BitString 128) :
    xtsEncryptBlock E K K_T N j (xtsDecryptBlock E K K_T N j C) = C := by
  simp only [xtsEncryptBlock, xtsDecryptBlock, BitString.add_cancel_right,
    Equiv.apply_symm_apply]

/-- Single-block XTS encryption as a permutation on `BitString 128`. -/
noncomputable def xtsBlockPerm (E : Key → Equiv.Perm (BitString 128)) (K K_T : Key)
    (N : BitString 128) (j : ℕ) : Equiv.Perm (BitString 128) where
  toFun := xtsEncryptBlock E K K_T N j
  invFun := xtsDecryptBlock E K K_T N j
  left_inv := xtsDecryptBlock_xtsEncryptBlock E K K_T N j
  right_inv := xtsEncryptBlock_xtsDecryptBlock E K K_T N j

/-- Block-indexed XTS sector encryption (`j ↦ C_{N,j}`, Definition 1, `main.tex:118`). -/
noncomputable def xtsEncryptSectorBlocks (E : Key → Equiv.Perm (BitString 128)) (K K_T : Key)
    (N : BitString 128) {J : ℕ} (P : Fin J → BitString 128) : Fin J → BitString 128 :=
  fun j => xtsEncryptBlock E K K_T N j.val (P j)

/-- Block-indexed XTS sector decryption (`j ↦ P_{N,j}`). -/
noncomputable def xtsDecryptSectorBlocks (E : Key → Equiv.Perm (BitString 128)) (K K_T : Key)
    (N : BitString 128) {J : ℕ} (C : Fin J → BitString 128) : Fin J → BitString 128 :=
  fun j => xtsDecryptBlock E K K_T N j.val (C j)

/-- Concatenated XTS sector encryption `C_N := C_{N,0} ‖ C_{N,1} ‖ ... ‖ C_{N,J-1}`
(Definition 1, `main.tex:118`). -/
noncomputable def xtsEncryptSector (E : Key → Equiv.Perm (BitString 128)) (K K_T : Key)
    (N : BitString 128) {J : ℕ} (P : Fin J → BitString 128) : BitString (J * 128) :=
  concatBlocks (xtsEncryptSectorBlocks E K K_T N P)

/-- XTS sector decryption inverting `xtsEncryptSector`. -/
noncomputable def xtsDecryptSector (E : Key → Equiv.Perm (BitString 128)) (K K_T : Key)
    (N : BitString 128) {J : ℕ} (C : BitString (J * 128)) : Fin J → BitString 128 :=
  xtsDecryptSectorBlocks E K K_T N (concatBlocks.symm C)

/-- Sector-level XTS decryption inverts encryption (block-indexed). -/
@[simp] theorem xtsDecryptSectorBlocks_xtsEncryptSectorBlocks
    (E : Key → Equiv.Perm (BitString 128)) (K K_T : Key) (N : BitString 128)
    {J : ℕ} (P : Fin J → BitString 128) :
    xtsDecryptSectorBlocks E K K_T N (xtsEncryptSectorBlocks E K K_T N P) = P := by
  funext j
  exact xtsDecryptBlock_xtsEncryptBlock E K K_T N j.val (P j)

/-- Sector-level XTS encryption inverts decryption (block-indexed). -/
@[simp] theorem xtsEncryptSectorBlocks_xtsDecryptSectorBlocks
    (E : Key → Equiv.Perm (BitString 128)) (K K_T : Key) (N : BitString 128)
    {J : ℕ} (C : Fin J → BitString 128) :
    xtsEncryptSectorBlocks E K K_T N (xtsDecryptSectorBlocks E K K_T N C) = C := by
  funext j
  exact xtsEncryptBlock_xtsDecryptBlock E K K_T N j.val (C j)

/-- Concatenated sector-level XTS decryption inverts encryption. -/
@[simp] theorem xtsDecryptSector_xtsEncryptSector (E : Key → Equiv.Perm (BitString 128))
    (K K_T : Key) (N : BitString 128) {J : ℕ} (P : Fin J → BitString 128) :
    xtsDecryptSector E K K_T N (xtsEncryptSector E K K_T N P) = P := by
  simp only [xtsDecryptSector, xtsEncryptSector, Equiv.symm_apply_apply,
    xtsDecryptSectorBlocks_xtsEncryptSectorBlocks]

/-- Concatenated sector-level XTS encryption inverts decryption. -/
@[simp] theorem xtsEncryptSector_xtsDecryptSector (E : Key → Equiv.Perm (BitString 128))
    (K K_T : Key) (N : BitString 128) {J : ℕ} (C : BitString (J * 128)) :
    xtsEncryptSector E K K_T N (xtsDecryptSector E K K_T N C) = C := by
  simp only [xtsEncryptSector, xtsDecryptSector, xtsEncryptSectorBlocks_xtsDecryptSectorBlocks,
    Equiv.apply_symm_apply]

/-- Full-device XTS encryption `C := C_0 ‖ C_1 ‖ ... ‖ C_{S-1}` (Definition 1,
`main.tex:119`). -/
noncomputable def xtsEncryptDevice (E : Key → Equiv.Perm (BitString 128)) (K K_T : Key)
    {S J : ℕ} (sectorNum : Fin S → BitString 128) (P : Fin S → Fin J → BitString 128) :
    BitString (S * (J * 128)) :=
  concatBlocks (fun s => xtsEncryptSector E K K_T (sectorNum s) (P s))

/-- Full-device XTS decryption inverting `xtsEncryptDevice`. -/
noncomputable def xtsDecryptDevice (E : Key → Equiv.Perm (BitString 128)) (K K_T : Key)
    {S J : ℕ} (sectorNum : Fin S → BitString 128) (C : BitString (S * (J * 128))) :
    Fin S → Fin J → BitString 128 :=
  fun s => xtsDecryptSector E K K_T (sectorNum s) (concatBlocks.symm C s)

/-- Full-device XTS decryption inverts encryption. -/
@[simp] theorem xtsDecryptDevice_xtsEncryptDevice (E : Key → Equiv.Perm (BitString 128))
    (K K_T : Key) {S J : ℕ} (sectorNum : Fin S → BitString 128)
    (P : Fin S → Fin J → BitString 128) :
    xtsDecryptDevice E K K_T sectorNum (xtsEncryptDevice E K K_T sectorNum P) = P := by
  funext s
  simp only [xtsDecryptDevice, xtsEncryptDevice, Equiv.symm_apply_apply,
    xtsDecryptSector_xtsEncryptSector]

/-- Full-device XTS encryption inverts decryption. -/
@[simp] theorem xtsEncryptDevice_xtsDecryptDevice (E : Key → Equiv.Perm (BitString 128))
    (K K_T : Key) {S J : ℕ} (sectorNum : Fin S → BitString 128)
    (C : BitString (S * (J * 128))) :
    xtsEncryptDevice E K K_T sectorNum (xtsDecryptDevice E K K_T sectorNum C) = C := by
  simp only [xtsEncryptDevice, xtsDecryptDevice, xtsEncryptSector_xtsDecryptSector,
    Equiv.apply_symm_apply]

/-- XTS sector encryption packaged as a `Cslib.Crypto.Cipher` for a fixed sector `N` and block
count `J`. -/
noncomputable def xtsSectorCipher {Key : Type} (E : Key → Equiv.Perm (BitString 128)) (J : ℕ)
    (N : BitString 128) : Cipher (Key × Key) (Fin J → BitString 128) (BitString (J * 128)) where
  encrypt k P := pure (xtsEncryptSector E k.1 k.2 N P)
  decrypt k C := some (xtsDecryptSector E k.1 k.2 N C)

/-- `xtsSectorCipher` satisfies `Cslib.Crypto.Cipher.Correct`. -/
theorem xtsSectorCipher_correct {Key : Type} (E : Key → Equiv.Perm (BitString 128)) (J : ℕ)
    (N : BitString 128) : (xtsSectorCipher E J N).Correct := by
  intro k P c hc
  have hce : c = xtsEncryptSector E k.1 k.2 N P := by
    simpa [xtsSectorCipher] using hc
  subst hce
  simp [xtsSectorCipher]

/-! ### Pairwise distinctness of tweaks within a sector (`main.tex:209-212`) -/

/-- Whenever `E_{K_T}(N) ≠ 0`, all tweaks `T_{N,j}` for `0 ≤ j < 2^{128} - 1` are pairwise
distinct. -/
theorem xtsTweak_ne_of_lt (E : Key → Equiv.Perm (BitString 128)) (K_T : Key)
    (N : BitString 128) (hN : E K_T N ≠ 0) {i j : ℕ}
    (hi : i < 2 ^ 128 - 1) (hj : j < 2 ^ 128 - 1) (hij : i ≠ j) :
    xtsTweak E K_T N i ≠ xtsTweak E K_T N j := by
  have : Fact (Irreducible xtsPoly) := ⟨irreducible_xtsPoly⟩
  intro heq
  have h1 : bitStringEquivXTSField (E K_T N) * xtsAlpha ^ i =
      bitStringEquivXTSField (E K_T N) * xtsAlpha ^ j := by
    simpa [xtsTweak] using congrArg bitStringEquivXTSField heq
  have hne0 : bitStringEquivXTSField (E K_T N) ≠ 0 := by
    intro h0
    exact hN (bitStringEquivXTSField.injective (by simpa using h0))
  exact xtsAlpha_pow_ne_of_lt hi hj hij (mul_left_cancel₀ hne0 h1)

/-- In any sector obeying the IEEE 1619 maximal sector size `J ≤ 2^{20}` (`main.tex:210`) with
`E_{K_T}(N) ≠ 0`, all `J` tweaks in the sector are pairwise distinct. -/
theorem xtsTweak_sector_injective (E : Key → Equiv.Perm (BitString 128)) (K_T : Key)
    (N : BitString 128) (hN : E K_T N ≠ 0) {J : ℕ} (hJ : J ≤ maxSectorBlocks) :
    Function.Injective (fun j : Fin J => xtsTweak E K_T N j.val) := by
  intro i j hij
  by_contra hne
  have hbound : maxSectorBlocks < 2 ^ 128 - 1 := by norm_num [maxSectorBlocks]
  exact xtsTweak_ne_of_lt E K_T N hN (by omega) (by omega) (Fin.val_ne_of_ne hne) hij

/-! ### Section 5 ("Beyond XTS mode"): independence and lack of full diffusion -/

/-- Flip bit `b` of block `j` in a `J`-block sector plaintext. -/
@[expose] def flipSectorBit {J n : ℕ} (P : Fin J → BitString n) (j : Fin J) (b : Fin n) :
    Fin J → BitString n :=
  Function.update P j (Function.update (P j) b (!(P j b)))

/-- A length-preserving multi-block encryption map `F` has **full bit diffusion** (`main.tex:246`)
if every ciphertext bit `(j₂, b₂)` depends on every plaintext bit `(j₁, b₁)` — i.e., for each
pair of bit positions there is some plaintext where flipping `(j₁, b₁)` changes output bit
`(j₂, b₂)`. -/
def HasFullBitDiffusion {J n : ℕ}
    (F : (Fin J → BitString n) → (Fin J → BitString n)) : Prop :=
  ∀ (j₁ j₂ : Fin J) (b₁ b₂ : Fin n),
    ∃ P : Fin J → BitString n, F (flipSectorBit P j₁ b₁) j₂ b₂ ≠ F P j₂ b₂

/-- In XTS mode, ciphertext block `j` depends solely on plaintext block `j` (`main.tex:115-118`). -/
theorem xtsEncryptSectorBlocks_eq_of_block_eq (E : Key → Equiv.Perm (BitString 128))
    (K K_T : Key) (N : BitString 128) {J : ℕ} {P₁ P₂ : Fin J → BitString 128}
    {j : Fin J} (hj : P₁ j = P₂ j) :
    xtsEncryptSectorBlocks E K K_T N P₁ j = xtsEncryptSectorBlocks E K K_T N P₂ j := by
  simp only [xtsEncryptSectorBlocks, hj]

/-- Modifying any bit of plaintext block `j₁` leaves every other ciphertext block `j₂ ≠ j₁`
completely invariant under XTS. -/
theorem xtsEncryptSectorBlocks_flipSectorBit_of_ne (E : Key → Equiv.Perm (BitString 128))
    (K K_T : Key) (N : BitString 128) {J : ℕ} (P : Fin J → BitString 128)
    {j₁ j₂ : Fin J} (hne : j₂ ≠ j₁) (b₁ : Fin 128) :
    xtsEncryptSectorBlocks E K K_T N (flipSectorBit P j₁ b₁) j₂ =
      xtsEncryptSectorBlocks E K K_T N P j₂ := by
  apply xtsEncryptSectorBlocks_eq_of_block_eq
  simp [flipSectorBit, Function.update_of_ne hne]

/-- **Lack of full diffusion in XTS mode (`main.tex:246`)**: whenever a sector has at least two
blocks (`2 ≤ J`), XTS encryption fails to provide full bit diffusion. -/
theorem not_hasFullBitDiffusion_xtsEncryptSectorBlocks (E : Key → Equiv.Perm (BitString 128))
    (K K_T : Key) (N : BitString 128) {J : ℕ} (hJ : 2 ≤ J) :
    ¬ HasFullBitDiffusion (xtsEncryptSectorBlocks E K K_T N (J := J)) := by
  intro hdiff
  let j₁ : Fin J := ⟨0, by omega⟩
  let j₂ : Fin J := ⟨1, by omega⟩
  have hne : j₂ ≠ j₁ := by
    intro h
    have := congrArg Fin.val h
    simp [j₁, j₂] at this
  obtain ⟨P, hP⟩ := hdiff j₁ j₂ ⟨0, by omega⟩ ⟨0, by omega⟩
  have heq := congrFun (xtsEncryptSectorBlocks_flipSectorBit_of_ne E K K_T N P hne ⟨0, by omega⟩)
    ⟨0, by omega⟩
  exact hP heq

/-- Sector independence (`main.tex:82, 119`): in full-device XTS encryption, ciphertext sector `s`
depends solely on plaintext sector `s`. -/
theorem xtsEncryptDevice_sector_independent (E : Key → Equiv.Perm (BitString 128))
    (K K_T : Key) {S J : ℕ} (sectorNum : Fin S → BitString 128)
    {P₁ P₂ : Fin S → Fin J → BitString 128} {s : Fin S} (hs : P₁ s = P₂ s) :
    concatBlocks.symm (xtsEncryptDevice E K K_T sectorNum P₁) s =
      concatBlocks.symm (xtsEncryptDevice E K K_T sectorNum P₂) s := by
  simp only [xtsEncryptDevice, Equiv.symm_apply_apply, hs]

end XTSMode

end Papers.arxiv_2502_18631
