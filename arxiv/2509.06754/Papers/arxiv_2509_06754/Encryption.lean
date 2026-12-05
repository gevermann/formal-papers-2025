module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiqi Tang, "Image Encryption Scheme Based
   on Hyper-Chaotic Map and Self-Adaptive Diffusion", arXiv:2509.06754,
   https://arxiv.org/abs/2509.06754. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.PerfectSecrecy.Encryption
public import Cslib.Probability.PMF
public import Papers.arxiv_2509_06754.ChaoticMap
public import Papers.arxiv_2509_06754.Diffusion

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Section 4 & Section 7: Key Generation, Confusion, Lossless Encryption/Decryption, and RGB

Formalization of Sections 4 and 7 of Yiqi Tang, *"Image Encryption Scheme Based on Hyper-Chaotic
Map and Self-Adaptive Diffusion"* (`arXiv:2509.06754`), proved under standard Lean axioms.

## Main results

- `deriveKeyParams_alpha_le`, `deriveKeyParams_beta_le`, `deriveKeyParams_xInit_mem_Ioc`,
  `deriveKeyParams_yInit_mem_Ioc`: sharp range bounds on the SHA-256 derived chaotic parameters
  `α, β ∈ [0, 2^32 - 1]` and `x_init, y_init ∈ [2^(-32), 1] ⊆ (0, 1]` (`main.tex`, Section 4.2).
- `deriveKeyParams_alpha_exceeds_paper_bound`, `deriveKeyParams_beta_exceeds_paper_bound`:
  explicit 256-bit keys witnessing `α = 4294967295 > 4278181887` and
  `β = 4294967295 > 4278181887`, repairing the upper bound `4278181887` stated in
  `main.tex:289` (`## Formalization Notes`).
- `rankingPerm_lt_of_lt`, `rankingPerm_tie_break`, `rankingPerm_unique`: unique characterization
  of the stable ranking matrix in Section 4.4 (`main.tex:304`).
- `unconfuse_confuse`, `confuse_unconfuse`, `imageHistogram_confuse`: two-sided invertibility
  and exact histogram invariance of the confusion stage (`main.tex`, Sections 4.4–4.5).
- `decryptWithKey_encryptWithKey`, `encryptWithKey_decryptWithKey`, `decryptImage_encryptImage`,
  `imageEncScheme`, `decryptRGBWithKey_encryptRGBWithKey`: lossless two-sided reversibility of the
  complete encryption scheme (including SHA-256 self-keyed mode, `Cslib` `EncScheme` packaging,
  and 3-channel RGB extension; `main.tex`, Sections 4.5 and 7).
- `encryptWithKey_constImage_uniform_of_dvd`, `encryptWithKey_chessboardImage`: end-to-end
  uniformity on constant images and extreme chessboard collapse under any 256-bit key.
- `nonvacuity_encScheme_16x16`: non-degenerate intended-domain witness on a `16 × 16` 8-bit image.
-/

public section

namespace Papers.arxiv_2509_06754

open Cslib.Crypto Cslib.Crypto.SHA2 Cslib.Crypto.Protocols.PerfectSecrecy

/-! ### 1. Key Parameter Ranges and Formalization Note Repair (Section 4.2) -/

/-- Sharp upper bound for `α`: every 32-bit XOR value lies in `[0, 2^32 - 1]` (`4294967295`),
repairing the narrower bound `4278181887` stated in `main.tex:289`. -/
theorem deriveKeyParams_alpha_le (k : FixedBytes 32) :
    (deriveKeyParams k).alpha ≤ 2 ^ 32 - 1 := by
  rw [deriveKeyParams_alpha]
  have hlt : (splitHashWords k 0 ^^^ splitHashWords k 1).toNat < 2 ^ 32 := BitVec.isLt _
  omega

/-- Sharp upper bound for `β`: every 32-bit XOR value lies in `[0, 2^32 - 1]` (`4294967295`),
repairing the narrower bound `4278181887` stated in `main.tex:289`. -/
theorem deriveKeyParams_beta_le (k : FixedBytes 32) :
    (deriveKeyParams k).beta ≤ 2 ^ 32 - 1 := by
  rw [deriveKeyParams_beta]
  have hlt : (splitHashWords k 2 ^^^ splitHashWords k 3).toNat < 2 ^ 32 := BitVec.isLt _
  omega

/-- Lower and upper bounds on `x_init`: `2^(-32) ≤ x_init ≤ 1`, hence `x_init ∈ (0, 1]`
(`main.tex`, Section 4.2). -/
theorem deriveKeyParams_xInit_bounds (k : FixedBytes 32) :
    (1 / (2 ^ 32 : ℝ)) ≤ (deriveKeyParams k).xInit ∧ (deriveKeyParams k).xInit ≤ 1 := by
  rw [deriveKeyParams_xInit]
  set n := (splitHashWords k 4 ^^^ splitHashWords k 5).toNat
  have hlt : n < 2 ^ 32 := BitVec.isLt _
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hle : (n : ℝ) + 1 ≤ (2 ^ 32 : ℝ) := by
    have hnat : n + 1 ≤ 2 ^ 32 := by omega
    exact_mod_cast hnat
  refine ⟨?_, ?_⟩
  · exact one_div_le_one_div_of_le (by linarith) hle
  · exact (div_le_one (by linarith)).mpr h1

/-- `x_init` lies strictly in `(0, 1]` (`main.tex`, Section 4.2). -/
theorem deriveKeyParams_xInit_mem_Ioc (k : FixedBytes 32) :
    (deriveKeyParams k).xInit ∈ Set.Ioc (0 : ℝ) 1 := by
  obtain ⟨hlo, hhi⟩ := deriveKeyParams_xInit_bounds k
  exact ⟨lt_of_lt_of_le (by norm_num) hlo, hhi⟩

/-- Lower and upper bounds on `y_init`: `2^(-32) ≤ y_init ≤ 1`, hence `y_init ∈ (0, 1]`
(`main.tex`, Section 4.2). -/
theorem deriveKeyParams_yInit_bounds (k : FixedBytes 32) :
    (1 / (2 ^ 32 : ℝ)) ≤ (deriveKeyParams k).yInit ∧ (deriveKeyParams k).yInit ≤ 1 := by
  rw [deriveKeyParams_yInit]
  set n := (splitHashWords k 6 ^^^ splitHashWords k 7).toNat
  have hlt : n < 2 ^ 32 := BitVec.isLt _
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hle : (n : ℝ) + 1 ≤ (2 ^ 32 : ℝ) := by
    have hnat : n + 1 ≤ 2 ^ 32 := by omega
    exact_mod_cast hnat
  refine ⟨?_, ?_⟩
  · exact one_div_le_one_div_of_le (by linarith) hle
  · exact (div_le_one (by linarith)).mpr h1

/-- `y_init` lies strictly in `(0, 1]` (`main.tex`, Section 4.2). -/
theorem deriveKeyParams_yInit_mem_Ioc (k : FixedBytes 32) :
    (deriveKeyParams k).yInit ∈ Set.Ioc (0 : ℝ) 1 := by
  obtain ⟨hlo, hhi⟩ := deriveKeyParams_yInit_bounds k
  exact ⟨lt_of_lt_of_le (by norm_num) hlo, hhi⟩

/-- Counterexample key attaining `α = 2^32 - 1 = 4294967295 > 4278181887` (`main.tex:289`):
bytes `0..3` equal `255` (`0xFF`) and bytes `4..31` equal `0`. -/
def maxAlphaKey : FixedBytes 32 :=
  fun i ↦ if i.val < 4 then ⟨255, by decide⟩ else ⟨0, by decide⟩

/-- Counterexample key attaining `β = 2^32 - 1 = 4294967295 > 4278181887` (`main.tex:289`):
bytes `8..11` equal `255` (`0xFF`) and all other bytes equal `0`. -/
def maxBetaKey : FixedBytes 32 :=
  fun i ↦ if 8 ≤ i.val ∧ i.val < 12 then ⟨255, by decide⟩ else ⟨0, by decide⟩

/-- Discrepancy witness for `main.tex:289`: the 32-bit XOR parameter `α` attains
`2^32 - 1 = 4294967295`, strictly exceeding the bound `4278181887` stated in Section 4.2. -/
theorem deriveKeyParams_alpha_exceeds_paper_bound :
    (deriveKeyParams maxAlphaKey).alpha = 2 ^ 32 - 1 ∧
      4278181887 < (deriveKeyParams maxAlphaKey).alpha := by
  have hw0 : splitHashWords maxAlphaKey 0 = BitVec.ofNat 32 (2 ^ 32 - 1) := by
    rw [splitHashWords_apply]
    apply BitVec.eq_of_toNat_eq
    rw [word32OfBytesBE_toNat]
    simp [maxAlphaKey]
  have hw1 : splitHashWords maxAlphaKey 1 = BitVec.ofNat 32 0 := by
    rw [splitHashWords_apply]
    apply BitVec.eq_of_toNat_eq
    rw [word32OfBytesBE_toNat]
    simp [maxAlphaKey]
  have hval : (deriveKeyParams maxAlphaKey).alpha = 2 ^ 32 - 1 := by
    rw [deriveKeyParams_alpha, hw0, hw1]
    decide
  exact ⟨hval, by omega⟩

/-- Discrepancy witness for `main.tex:289`: the 32-bit XOR parameter `β` attains
`2^32 - 1 = 4294967295`, strictly exceeding the bound `4278181887` stated in Section 4.2. -/
theorem deriveKeyParams_beta_exceeds_paper_bound :
    (deriveKeyParams maxBetaKey).beta = 2 ^ 32 - 1 ∧
      4278181887 < (deriveKeyParams maxBetaKey).beta := by
  have hw2 : splitHashWords maxBetaKey 2 = BitVec.ofNat 32 (2 ^ 32 - 1) := by
    rw [splitHashWords_apply]
    apply BitVec.eq_of_toNat_eq
    rw [word32OfBytesBE_toNat]
    simp [maxBetaKey]
  have hw3 : splitHashWords maxBetaKey 3 = BitVec.ofNat 32 0 := by
    rw [splitHashWords_apply]
    apply BitVec.eq_of_toNat_eq
    rw [word32OfBytesBE_toNat]
    simp [maxBetaKey]
  have hval : (deriveKeyParams maxBetaKey).beta = 2 ^ 32 - 1 := by
    rw [deriveKeyParams_beta, hw2, hw3]
    decide
  exact ⟨hval, by omega⟩

/-- Every entry of the key-derived chaotic sequence lies in `[0, 1)` (`main.tex`, Sections 3.2
and 4.2). -/
theorem keyChaoticSeq_mem_Ico (k : FixedBytes 32) (n : ℕ) :
    0 ≤ keyChaoticSeq k n ∧ keyChaoticSeq k n < 1 := by
  rw [keyChaoticSeq_apply]
  exact ⟨raSequence_nonneg _ _ _ _ _ n, raSequence_lt_one _ _ _ _ _ n⟩

/-- Every entry of the key-derived diffusion initialization sequence lies in `[0, 1)` (`main.tex`,
Section 3.2). -/
theorem diffusionInitSeq_mem_Ico (L : ℕ) (k : FixedBytes 32) (g : Fin L) :
    0 ≤ diffusionInitSeq L k g ∧ diffusionInitSeq L k g < 1 := by
  rw [diffusionInitSeq_apply]
  exact keyChaoticSeq_mem_Ico k g.val

/-! ### 2. Confusion Ranking Matrix and Histogram Invariance (Section 4.4) -/

/-- Smaller chaotic values strictly receive lower rank in `rankingPerm` (`main.tex`, Section 4.4).
-/
theorem rankingPerm_lt_of_lt {n : ℕ} (seq : Fin n → ℝ) {i j : Fin n} (hlt : seq i < seq j) :
    rankingPerm seq i < rankingPerm seq j := by
  rw [rankingPerm_eq]
  by_contra hnot
  have hle : (Tuple.sort seq).symm j ≤ (Tuple.sort seq).symm i := not_lt.mp hnot
  have hmono := Tuple.monotone_sort seq hle
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at hmono
  exact not_lt_of_ge hmono hlt

/-- Tie-breaking rule of the ranking matrix (`main.tex`, Section 4.4): when two positions share the
same chaotic value, the earlier position receives the lower rank. -/
theorem rankingPerm_tie_break {n : ℕ} (seq : Fin n → ℝ) {i j : Fin n} (heq : seq i = seq j) :
    i ≤ j ↔ rankingPerm seq i ≤ rankingPerm seq j := by
  rw [rankingPerm_eq]
  exact (Tuple.isStable_iff seq (Tuple.sort seq)).mp (Tuple.isStable_sort seq) heq

/-- Uniqueness of the ranking matrix (`main.tex`, Section 4.4): `rankingPerm seq` is the unique
permutation `r` of `Fin n` ordering strictly smaller chaotic values before larger ones and breaking
ties by position index. -/
theorem rankingPerm_unique {n : ℕ} (seq : Fin n → ℝ) (r : Equiv.Perm (Fin n))
    (hlt : ∀ i j : Fin n, seq i < seq j → r i < r j)
    (htie : ∀ i j : Fin n, seq i = seq j → i ≤ j → r i ≤ r j) :
    r = rankingPerm seq := by
  rw [rankingPerm_eq]
  suffices h : r.symm = Tuple.sort seq by
    rw [← h, Equiv.symm_symm]
  rw [Tuple.eq_sort_iff]
  refine ⟨?_, ?_⟩
  · intro a b hab
    by_contra hnot
    have hlt' : seq (r.symm b) < seq (r.symm a) := not_le.mp hnot
    have hrb := hlt (r.symm b) (r.symm a) hlt'
    simp only [Equiv.apply_symm_apply] at hrb
    exact not_lt_of_ge hab hrb
  · intro a b hab heq
    by_contra hnot
    have hba : r.symm b < r.symm a := not_le.mp hnot
    have hle := htie (r.symm b) (r.symm a) heq.symm hba.le
    simp only [Equiv.apply_symm_apply] at hle
    have hab_eq : a = b := le_antisymm hab hle
    exact ne_of_lt hba (congrArg r.symm hab_eq.symm)

/-- Inverse confusion cancels forward confusion (`main.tex`, Section 4.5). -/
theorem unconfuse_confuse {M N L : ℕ} (seq : Fin (M * N) → ℝ) (img : Image M N L) :
    unconfuse seq (confuse seq img) = img := by
  funext i j
  rw [unconfuse_apply, confuse_apply, Prod.mk.eta, Equiv.apply_symm_apply]

/-- Forward confusion cancels inverse confusion (`main.tex`, Section 4.5). -/
theorem confuse_unconfuse {M N L : ℕ} (seq : Fin (M * N) → ℝ) (img : Image M N L) :
    confuse seq (unconfuse seq img) = img := by
  funext i j
  rw [confuse_apply, unconfuse_apply, Prod.mk.eta, Equiv.symm_apply_apply]

/-- Confusion packaged as a bijection on `Image M N L`. -/
noncomputable def confuseEquiv {M N L : ℕ} (seq : Fin (M * N) → ℝ) :
    Equiv.Perm (Image M N L) where
  toFun := confuse seq
  invFun := unconfuse seq
  left_inv := unconfuse_confuse seq
  right_inv := confuse_unconfuse seq

/-- Confusion is a pure pixel-position permutation and therefore leaves the grayscale histogram
completely invariant (`main.tex`, Section 4.4). -/
theorem imageHistogram_confuse {M N L : ℕ} (seq : Fin (M * N) → ℝ) (img : Image M N L)
    (g : Fin L) :
    imageHistogram (confuse seq img) g = imageHistogram img g := by
  rw [imageHistogram_eq, imageHistogram_eq]
  refine Finset.card_bij (fun p _ ↦ confusionPerm seq p) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [confuse_apply] at hp
    exact hp.2
  · intro p₁ _ p₂ _ h
    exact (confusionPerm seq).injective h
  · intro q hq
    rw [Finset.mem_filter] at hq
    refine ⟨(confusionPerm seq).symm q, ?_, Equiv.apply_symm_apply _ q⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [confuse_apply, Prod.mk.eta, Equiv.apply_symm_apply]
    exact hq.2

/-! ### 3. Full Lossless Encryption, Decryption, `Cslib` `EncScheme`, and RGB (Sections 4.5 & 7) -/

/-- Lossless decryption theorem (`main.tex`, Section 4.5): decrypting an encrypted image with the
same 256-bit key exactly restores the original image. -/
theorem decryptWithKey_encryptWithKey {M N L : ℕ} (leftFirst : Bool) (k : FixedBytes 32)
    (img : Image M N L) :
    decryptWithKey leftFirst k (encryptWithKey leftFirst k img) = img := by
  rw [decryptWithKey_eq, encryptWithKey_eq, unconfuse_confuse, adaptiveUndiffuse_adaptiveDiffuse]

/-- Surjectivity / right-inverse theorem (`main.tex`, Section 4.5): encrypting a decrypted image
recovers the ciphertext identically. -/
theorem encryptWithKey_decryptWithKey {M N L : ℕ} (leftFirst : Bool) (k : FixedBytes 32)
    (cipher : Image M N L) :
    encryptWithKey leftFirst k (decryptWithKey leftFirst k cipher) = cipher := by
  rw [encryptWithKey_eq, decryptWithKey_eq, adaptiveDiffuse_adaptiveUndiffuse, confuse_unconfuse]

/-- Full key-parameterized encryption packaged as a bijection `Equiv.Perm (Image M N L)`. -/
noncomputable def encryptWithKeyEquiv {M N L : ℕ} (leftFirst : Bool) (k : FixedBytes 32) :
    Equiv.Perm (Image M N L) where
  toFun := encryptWithKey leftFirst k
  invFun := decryptWithKey leftFirst k
  left_inv := decryptWithKey_encryptWithKey leftFirst k
  right_inv := encryptWithKey_decryptWithKey leftFirst k

/-- Lossless restoration for the full SHA-256 self-keyed image encryption pipeline (`main.tex`,
Sections 4.1–4.5). -/
theorem decryptImage_encryptImage {M N : ℕ} (leftFirst : Bool) (img : GrayImage M N) :
    decryptWithKey leftFirst (encryptImage leftFirst img).1 (encryptImage leftFirst img).2 =
      img := by
  rw [encryptImage_fst, encryptImage_snd]
  exact decryptWithKey_encryptWithKey leftFirst (deriveImageKey img) img

/-- Upstream `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme` instantiation of the 2D-RA +
self-adaptive diffusion scheme for arbitrary key distribution `gen : PMF (FixedBytes 32)`. -/
noncomputable def imageEncScheme (M N : ℕ) (leftFirst : Bool) (gen : PMF (FixedBytes 32)) :
    EncScheme (GrayImage M N) (FixedBytes 32) (GrayImage M N) :=
  EncScheme.ofPure gen (encryptWithKey leftFirst) (decryptWithKey leftFirst)
    (decryptWithKey_encryptWithKey leftFirst)

/-- Upstream `Cslib` `EncScheme` instantiation with uniform 256-bit keys
(`Cslib.Probability.PMF.uniformOfFintype (FixedBytes 32)`). -/
noncomputable def uniformImageEncScheme (M N : ℕ) (leftFirst : Bool) :
    EncScheme (GrayImage M N) (FixedBytes 32) (GrayImage M N) :=
  imageEncScheme M N leftFirst (Cslib.Probability.PMF.uniformOfFintype (FixedBytes 32))

/-- Channel-wise RGB color image decryption losslessly restores the original RGB image (`main.tex`,
Section 7). -/
theorem decryptRGBWithKey_encryptRGBWithKey {M N L : ℕ} (leftFirst : Bool) (k : FixedBytes 32)
    (img : RGBImage M N L) :
    decryptRGBWithKey leftFirst k (encryptRGBWithKey leftFirst k img) = img := by
  funext c
  rw [decryptRGBWithKey_apply, encryptRGBWithKey_apply, decryptWithKey_encryptWithKey]

/-- Channel-wise RGB color image encryption is right-inverse to decryption (`main.tex`, Section 7).
-/
theorem encryptRGBWithKey_decryptRGBWithKey {M N L : ℕ} (leftFirst : Bool) (k : FixedBytes 32)
    (cipher : RGBImage M N L) :
    encryptRGBWithKey leftFirst k (decryptRGBWithKey leftFirst k cipher) = cipher := by
  funext c
  rw [encryptRGBWithKey_apply, decryptRGBWithKey_apply, encryptWithKey_decryptWithKey]

/-! ### 4. End-to-End Histogram Behavior Under Full Encryption -/

/-- The grayscale histogram of an encrypted image equals the histogram after self-adaptive
diffusion (confusion preserves the histogram). -/
theorem imageHistogram_encryptWithKey {M N L : ℕ} (leftFirst : Bool) (k : FixedBytes 32)
    (img : Image M N L) (g : Fin L) :
    imageHistogram (encryptWithKey leftFirst k img) g =
      imageHistogram (adaptiveDiffuse leftFirst (diffusionInitSeq L k) img) g := by
  rw [encryptWithKey_eq, imageHistogram_confuse]

/-- End-to-end exact histogram uniformity on constant images (`main.tex`, Sections 3 & 4):
when `L ∣ M * N`, encrypting any constant image under any 256-bit key produces an exactly uniform
grayscale histogram. -/
theorem encryptWithKey_constImage_uniform_of_dvd {M N L : ℕ} [NeZero L] (leftFirst : Bool)
    (k : FixedBytes 32) (c : Fin L) (hdvd : L ∣ M * N) (g : Fin L) :
    imageHistogram (encryptWithKey leftFirst k (constImage M N c)) g = (M * N) / L := by
  rw [imageHistogram_encryptWithKey]
  exact adaptiveDiffuse_constImage_uniform_of_dvd leftFirst (diffusionInitSeq_mem_Ico L k) c hdvd g

/-- End-to-end extreme chessboard collapse (`main.tex`, Section 6.2.2): encrypting the extreme
`(0, L - 1)` chessboard (`L ≥ 2`) under any 256-bit key yields the constant-`0` image. -/
theorem encryptWithKey_chessboardImage {M N L : ℕ} [NeZero L] (hL : 2 ≤ L) (leftFirst : Bool)
    (k : FixedBytes 32) :
    encryptWithKey leftFirst k (chessboardImage M N L) = constImage M N ⟨0, NeZero.pos L⟩ := by
  rw [encryptWithKey_eq,
    adaptiveDiffuse_chessboardImage hL leftFirst (diffusionInitSeq_mem_Ico L k)]
  funext i j
  rw [confuse_apply, constImage_apply, constImage_apply]

/-! ### 5. Non-Degenerate Intended-Domain Witness -/

/-- Concrete intended-domain witness on a `16 × 16` 8-bit grayscale image (`256 = 16 * 16` pixels)
with nontrivial 256-bit key `maxAlphaKey`: `uniformImageEncScheme` decrypts losslessly and maps
the constant grayscale image `42` to an exact uniform histogram (count `1` for every byte). -/
theorem nonvacuity_encScheme_16x16 :
    let S := uniformImageEncScheme 16 16 true
    let img : GrayImage 16 16 := constImage 16 16 ⟨42, by decide⟩
    let c := encryptWithKey true maxAlphaKey img
    S.dec maxAlphaKey c = img ∧
      ∀ g : Byte, imageHistogram c g = 1 := by
  intro S img c
  refine ⟨decryptWithKey_encryptWithKey true maxAlphaKey img, fun g ↦ ?_⟩
  have h := encryptWithKey_constImage_uniform_of_dvd (M := 16) (N := 16) (L := 2 ^ 8) true
    maxAlphaKey ⟨42, by decide⟩ (by decide : 2 ^ 8 ∣ 16 * 16) g
  dsimp only [c, img]
  exact h.trans (by decide)

end Papers.arxiv_2509_06754

end
