module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yash Makwana, Anupama Panigrahi, Saibal K.
   Pal, "Complete Key Recovery of a DNA-based Encryption and Developing a Novel Stream Cipher
   for Color Image Encryption: Bio-SNOW", arXiv:2503.06925, https://arxiv.org/abs/2503.06925.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_06925.BioSnow
public import Papers.arxiv_2503_06925.KeyRecovery

import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Degenerate Witnesses for `arXiv:2503.06925`

Unconditional concrete witnesses on intended-domain parameters (the paper's `N = 8` 24-bit key /
64-bit block configuration for the Al-Husainy et al. cipher and improved cipher, and the full
128-quad / 256-bit key configuration with `2 × 2` RGB images for Bio-SNOW), proved under standard
Lean axioms:

* `witness_key_recovery_and_discrepancy_8`: non-degenerate `N = 8` witness demonstrating 4-to-1
  key-complement indistinguishability, strict complement shift (`K' ≠ witnessOldKey8`), full
  3-block decryption recovery from blocks `0` and `1`, rank `7 ≠ 8` of the reduced off-diagonal
  system (`main.tex:222`), and sub-`7/32` mutator-bit avalanche effect (`main.tex:182–200`).
* `witness_improved_cipher_8`: concrete nontrivial bijective S-Box witness for Algorithm 3 on
  `8 × 8` blocks (`main.tex:285–324`), confirming invertibility and Block-0 diagonal sensitivity
  to `mv`.
* `witness_bioSnow_carry_and_roundtrip`: concrete non-degenerate Bio-SNOW witness verifying
  bijective S-Box, FSR round-trip, intra-lane base-4 carry propagation vs. zero cross-lane carry
  at the 16-quad boundary (`main.tex:489`), 16-bit string round-trip, and `2 × 2` RGB image
  round-trip (`main.tex:598`).
* `witness_metrics`: concrete positive NMAE/PSNR monotonicity and maximal 8-bit byte entropy
  witness (`main.tex:331–378`).
-/

public section

namespace Papers.arxiv_2503_06925

open Cslib InformationTheory.Coding

/-! ### 1. Non-degenerate `N = 8` Witness for OldCipher and KeyRecovery -/

/-- Concrete non-constant, non-zero `24`-bit secret key (`N = 8`) with `rv 0 = 1`. -/
def witnessOldKey8 : OldKey 8 where
  rv i := if i.val % 2 = 0 then 1 else 0
  cv i := if i.val < 3 then 1 else 0
  mv i := if i.val % 3 = 0 then 1 else 0

/-- Concrete non-zero 3-block `8 × 8` plaintext (`192` bits). -/
def witnessPlaintext8 : Fin 3 → SBlock 8 :=
  fun t ↦ Matrix.of fun i j ↦ ((t.val + 3 * i.val + j.val : ℕ) : ZMod 2)

/-- Joint non-vacuity and discrepancy witness on the paper's `N = 8` (24-bit key) configuration:
all four equivalent keys are distinct yet encrypt `witnessPlaintext8` identically; `recoverKey`
recovers a strictly shifted functionally equivalent key (`K' ≠ witnessOldKey8`) that decrypts
all 3 blocks identically; the off-diagonal linear system has rank `7 ≠ 8`; and flipping bit `0`
of `mv` produces avalanche strictly below `7 / 32`. -/
theorem witness_key_recovery_and_discrepancy_8 :
    let Q := encryptMulti witnessOldKey8 witnessPlaintext8
    let K' := recoverKey (witnessPlaintext8 0) (Q 0) (witnessPlaintext8 1) (Q 1)
    witnessOldKey8 ≠ complementRowCol witnessOldKey8 ∧
    witnessOldKey8 ≠ complementMutator witnessOldKey8 ∧
    encryptMulti (complementRowCol witnessOldKey8) witnessPlaintext8 = Q ∧
    encryptMulti (complementMutator witnessOldKey8) witnessPlaintext8 = Q ∧
    KeyEquiv witnessOldKey8 K' ∧
    K' ≠ witnessOldKey8 ∧
    decryptMulti K' Q = witnessPlaintext8 ∧
    Module.finrank (ZMod 2) (LinearMap.range (offDiagReducedMap 8)) = 7 ∧
    avalancheEffect (encryptMulti (flipMutatorBit 0 witnessOldKey8) witnessPlaintext8) Q <
      7 / 32 := by
  intro Q K'
  have hne1 : witnessOldKey8 ≠ complementRowCol witnessOldKey8 :=
    (complementRowCol_ne_self witnessOldKey8).symm
  have hne2 : witnessOldKey8 ≠ complementMutator witnessOldKey8 :=
    (complementMutator_ne_self witnessOldKey8).symm
  have hP2 : ∀ j : Fin 2,
      encryptMulti witnessOldKey8 (fun i : Fin 2 ↦ witnessPlaintext8 ⟨i.val, by omega⟩) j =
        Q ⟨j.val, by omega⟩ := by
    intro j
    simp [Q, encryptMulti_apply]
  have hrec := complete_key_recovery_from_two_blocks witnessOldKey8
    (fun i : Fin 2 ↦ witnessPlaintext8 ⟨i.val, by omega⟩)
  dsimp only at hrec
  have hK'eq : K' = recoverKey (witnessPlaintext8 0)
      (encryptMulti witnessOldKey8 (fun i : Fin 2 ↦ witnessPlaintext8 ⟨i.val, by omega⟩) 0)
      (witnessPlaintext8 1)
      (encryptMulti witnessOldKey8 (fun i : Fin 2 ↦ witnessPlaintext8 ⟨i.val, by omega⟩) 1) := by
    simp [K', hP2 0, hP2 1]
  have hK'ne : K' ≠ witnessOldKey8 := by
    intro h
    have hrc : recoverRowCol (witnessPlaintext8 0) (Q 0) =
        (fun i ↦ witnessOldKey8.rv i + witnessOldKey8.rv 0,
         fun j ↦ witnessOldKey8.cv j + witnessOldKey8.rv 0) := by
      simpa [Q, encryptMulti_apply] using
        recoverRowCol_encryptBlock witnessOldKey8.rv witnessOldKey8.cv (witnessPlaintext8 0)
    have h0 : K'.rv 0 = witnessOldKey8.rv 0 := congrFun (congrArg OldKey.rv h) 0
    have h0' : K'.rv 0 = witnessOldKey8.rv 0 + witnessOldKey8.rv 0 := by
      have hrv : K'.rv = (recoverRowCol (witnessPlaintext8 0) (Q 0)).1 :=
        recoverKey_rv _ _ _ _
      rw [hrv, hrc]
    rw [h0'] at h0
    have hw0 : witnessOldKey8.rv 0 = 1 := by decide
    rw [hw0] at h0
    exact absurd h0 (by decide)
  refine ⟨hne1, hne2, encryptMulti_complementRowCol _ _, encryptMulti_complementMutator _ _,
    ?_, hK'ne, ?_, finrank_range_offDiagReducedMap 8,
    avalancheEffect_flipMutatorBit_lt_eight (by omega) 0 witnessOldKey8 witnessPlaintext8⟩
  · rw [hK'eq]; exact hrec.1
  · rw [hK'eq]; exact hrec.2.2 3 witnessPlaintext8

/-! ### 2. Non-degenerate `N = 8` Witness for Improved Cipher (Algorithm 3) -/

/-- Nontrivial cyclic row-shift permutation on `8 × 8` binary blocks, serving as a concrete
bijective S-Box witness for Algorithm 3. -/
def witnessBlockSBox8 : Equiv.Perm (SBlock 8) where
  toFun M := Matrix.of fun i j ↦ M (i + 1) j
  invFun M := Matrix.of fun i j ↦ M (i - 1) j
  left_inv M := by ext i j; simp
  right_inv M := by ext i j; simp

/-- Non-degenerate witness for Algorithm 3 on `8 × 8` blocks: `witnessBlockSBox8` is nontrivial,
the improved cipher satisfies `Cslib.Crypto.Cipher.Correct`, and complementing `mv` flips every
diagonal entry of Block `0`. -/
theorem witness_improved_cipher_8 :
    witnessBlockSBox8 (witnessPlaintext8 0) ≠ witnessPlaintext8 0 ∧
    (improvedSymmetricCipher 8 3 witnessBlockSBox8).Correct ∧
    ∀ i : Fin 8,
      improvedEncryptBlock witnessBlockSBox8 witnessOldKey8.rv witnessOldKey8.cv
        (fun j ↦ witnessOldKey8.mv j + 1) (witnessPlaintext8 0) i i ≠
      improvedEncryptBlock witnessBlockSBox8 witnessOldKey8.rv witnessOldKey8.cv
        witnessOldKey8.mv (witnessPlaintext8 0) i i := by
  refine ⟨?_, improvedSymmetricCipher_correct 8 3 witnessBlockSBox8,
    improvedEncryptBlock_diag_complement_mv witnessBlockSBox8 _ _ _ _⟩
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp only [witnessBlockSBox8, Equiv.coe_fn_mk, witnessPlaintext8, Matrix.of_apply] at h00
  exact absurd h00 (by decide)

/-! ### 3. Non-degenerate Witness for Bio-SNOW Stream Cipher and RGB Image Encryption -/

/-- Concrete nontrivial bijective 4-quad S-Box (cyclic shift + Watson–Crick complement) for
instantiating Bio-SNOW's `Translation` step. -/
def witnessQuadSBox : DNAWord 4 → DNAWord 4 :=
  fun w i ↦ (w (i + 1)).compl

/-- `witnessQuadSBox` is bijective and nontrivial. -/
theorem witnessQuadSBox_bijective : Function.Bijective witnessQuadSBox := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun w i ↦ (w (i - 1)).compl, ?_, ?_⟩
  · intro w; funext i; simp [witnessQuadSBox]
  · intro w; funext i; simp [witnessQuadSBox]

/-- Concrete non-constant 128-quad Bio-SNOW key. -/
def witnessBioKey : DNAWord 128 :=
  fun i ↦ quadDigit.symm ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩

/-- Concrete non-constant 128-quad Bio-SNOW IV. -/
def witnessBioIV : DNAWord 128 :=
  fun i ↦ quadDigit.symm ⟨(i.val + 1) % 4, Nat.mod_lt _ (by decide)⟩

/-- Concrete non-zero initial Bio-SNOW FSM registers. -/
def witnessBioFSM : BioSnowFSM where
  r1 i := quadDigit.symm ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩
  r2 i := quadDigit.symm ⟨(i.val + 2) % 4, Nat.mod_lt _ (by decide)⟩
  r3 i := quadDigit.symm ⟨(i.val + 3) % 4, Nat.mod_lt _ (by decide)⟩

/-- Concrete non-zero `2 × 2` RGB color image with distinct channels. -/
def witnessRGBImage : RGBImage 2 2 where
  r x y q := quadDigit.symm ⟨(x.val + y.val + q.val) % 4, Nat.mod_lt _ (by decide)⟩
  g x y q := quadDigit.symm ⟨(2 * x.val + y.val + q.val + 1) % 4, Nat.mod_lt _ (by decide)⟩
  b x y q := quadDigit.symm ⟨(x.val + 2 * y.val + q.val + 2) % 4, Nat.mod_lt _ (by decide)⟩

/-- Concrete non-degenerate Bio-SNOW witness:
1. `witnessQuadSBox` is nontrivial (`witnessQuadSBox (fun _ ↦ .A) ≠ fun _ ↦ .A`) and induces
   bijective `bioRound` and `fsmUpdate`;
2. `bioSnowFSRStep bioMul` is inverted on `loadFSR witnessBioKey witnessBioIV`;
3. `parallelAdd` genuinely propagates carry inside lane `0` (`G + T` carries `1` into quad `1`)
   while overflowing lane `0` leaves quad `16` (start of lane `1`) untouched (`A`);
4. `bioSnowNonceCipher` and `bioSnowImageNonceCipher` round-trip concrete non-zero 16-bit and
   `2 × 2` RGB plaintexts. -/
theorem witness_bioSnow_carry_and_roundtrip :
    witnessQuadSBox (fun _ ↦ .A) ≠ (fun _ ↦ .A) ∧
    Function.Bijective (bioRound witnessQuadSBox) ∧
    Function.Bijective (fsmUpdate witnessQuadSBox (tapT2 (loadFSR witnessBioKey witnessBioIV))) ∧
    bioSnowFSRStepInv bioMul (bioSnowFSRStep bioMul (loadFSR witnessBioKey witnessBioIV)) =
      loadFSR witnessBioKey witnessBioIV ∧
    (let u : DNAWord 64 := fun i ↦ if i.val < 16 then .G else .A
     let v : DNAWord 64 := fun i ↦ if i.val = 0 then .T else .A
     parallelAdd u v ⟨0, by omega⟩ = .A ∧
     parallelAdd u v ⟨1, by omega⟩ = .A ∧
     parallelAdd u v ⟨16, by omega⟩ = .A) ∧
    (let m : BitString (2 * 8) := fun i ↦ decide (i.val % 2 = 0)
     bioSnowEncryptBits witnessQuadSBox witnessBioFSM witnessBioKey witnessBioIV
       (bioSnowEncryptBits witnessQuadSBox witnessBioFSM witnessBioKey witnessBioIV m) = m) ∧
    bioSnowEncryptImage witnessQuadSBox witnessBioFSM witnessBioKey witnessBioIV
      (bioSnowEncryptImage witnessQuadSBox witnessBioFSM witnessBioKey witnessBioIV
        witnessRGBImage) = witnessRGBImage := by
  have hsbox : witnessQuadSBox (fun _ ↦ .A) ≠ (fun _ ↦ .A) := by
    intro h
    have h0 := congrFun h 0
    simp [witnessQuadSBox] at h0
  exact ⟨hsbox, bioRound_bijective witnessQuadSBox_bijective,
    fsmUpdate_bijective witnessQuadSBox_bijective _,
    bioSnowFSRStepInv_left_inv bioMul _, parallelAdd_lane0_overflow,
    bioSnowEncryptBits_involutive _ _ _ _ _,
    bioSnowEncryptImage_involutive _ _ _ _ _⟩

/-! ### 4. Non-degenerate Witness for Section 3.5 Metrics -/

/-- Concrete positive NMAE/PSNR monotonicity and maximal 8-bit uniform byte entropy witness. -/
theorem witness_metrics :
    let S : Fin 4 → ℝ := ![10, 20, 30, 40]
    let E₁ : Fin 4 → ℝ := ![11, 21, 31, 41]
    let E₂ : Fin 4 → ℝ := ![12, 22, 32, 42]
    0 < nmae S E₁ ∧ nmae S E₁ ≤ nmae S E₂ ∧
    psnr 255 (nmae S E₂) ≤ psnr 255 (nmae S E₁) ∧
    shannonEntropy (Cslib.Probability.PMF.uniformOfFintype (Fin 256)) = 8 := by
  intro S E₁ E₂
  have h1 : nmae S E₁ = 100 := by
    rw [nmae_eq_sum, Fin.sum_univ_four]
    simp only [S, E₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have h2 : nmae S E₂ = 200 := by
    rw [nmae_eq_sum, Fin.sum_univ_four]
    simp only [S, E₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hpos : 0 < nmae S E₁ := by rw [h1]; norm_num
  have hle : nmae S E₁ ≤ nmae S E₂ := by rw [h1, h2]; norm_num
  exact ⟨hpos, hle, psnr_anti_of_pos (by norm_num) hpos hle, shannonEntropy_uniform_byte⟩

end Papers.arxiv_2503_06925
