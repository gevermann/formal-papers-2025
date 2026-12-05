module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chandra Sekhar Sanaboina, "A Novel
   Chaos-Based Cryptographic Scrambling Technique to Secure Medical Images", arXiv:2503.22683,
   https://arxiv.org/abs/2503.22683. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.PerfectSecrecy.Defs
public import Cslib.Crypto.Protocols.PerfectSecrecy.Encryption
public import CslibFrontier.Crypto.Computational.Encryption.Cipher
public import Mathlib.Data.FinEnum
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2503_22683.Defs
import Cslib.Crypto.Protocols.PerfectSecrecy.Basic
import Cslib.Probability.PMF
import CslibFrontier.Languages.Probabilistic.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.LawfulXor.Equiv

/-!
# Cipher Correctness, Affine Normal Form, and Cryptanalysis (`arXiv:2503.22683`)

Formalizes the encryption and decryption algorithms (Section III, Algorithms 1 and 2,
Equations (3)–(8)) together with their integration into `Cslib` and
`CslibFrontier` cryptographic interfaces and exact structural cryptanalysis.

## Main definitions

- `Papers.arxiv_2503_22683.encryptEquiv`: bundled bijection `Equiv.Perm (GrayImage H W)`.
- `Papers.arxiv_2503_22683.scrambleEncScheme`: `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`
  instance for arbitrary key distributions.
- `Papers.arxiv_2503_22683.scrambleCipher`: `Cslib.Crypto.Cipher` instance.
- `Papers.arxiv_2503_22683.effectivePerm`, `Papers.arxiv_2503_22683.effectiveMask`:
  collapsed global pixel permutation and XOR mask equivalent to all rounds of Algorithm 1.
- `Papers.arxiv_2503_22683.cpaDecrypt`: explicit chosen-plaintext decryption algorithm using
  only the zero image and single-pixel unit probes.
- `Papers.arxiv_2503_22683.twoImageScheme`: two-image same-key reuse `EncScheme`.
- `Papers.arxiv_2503_22683.oneTimeUniformScheme`: one-time uniformly masked `EncScheme`.

## Main results

- `decrypt_encrypt`, `encrypt_decrypt`, `scrambleCipher_correct`: exact lossless invertibility.
- `encrypt_eq_perm_xor`, `encrypt_xor_encrypt`: exact affine collapse of Algorithm 1 for any
  number of re-permutation rounds `k`.
- `encrypt_hammingDist_eq`, `encrypt_single_pixel_change`, `encrypt_bitHammingDist_eq`:
  exact pixel- and bit-level Hamming-distance preservation, refuting the single-pixel avalanche
  claim in Section III (Permutation Process; Formalization Note 2).
- `chosen_plaintext_full_recovery`, `twoImageScheme_not_perfectlySecret`: complete chosen-plaintext
  decryption recovery and failure of `PerfectlySecret` under key reuse across two images,
  refuting the multi-image single-key security claim in Section V (Conclusion; Formalization
  Note 3).
- `oneTimeUniformScheme_ciphertextDist_eq_uniform`, `oneTimeUniformScheme_perfectlySecret`:
  positive information-theoretic `PerfectlySecret` theorem when fresh uniform second-stage masks
  are used once per image.
-/

public section

namespace Papers.arxiv_2503_22683

open Cslib.Crypto
open Cslib.Crypto.Protocols.PerfectSecrecy
open Cslib.Probability.PMF

/-! ### Quantization Range Bounds (Equation (3)) -/

/-- Every quantized byte from Equation (3) lies strictly below `256`. -/
theorem quantizeByte_toNat_lt (z : ℝ) : (quantizeByte z).toNat < 256 :=
  (quantizeByte z).isLt

/-- Every quantized byte from Equation (3) lies in `[0, 255]`. -/
theorem quantizeByte_toNat_le (z : ℝ) : (quantizeByte z).toNat ≤ 255 :=
  Nat.le_of_lt_succ (quantizeByte_toNat_lt z)

/-- Quantizing `0` yields the zero byte `0`. -/
@[simp]
theorem quantizeByte_zero : quantizeByte 0 = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [quantizeByte_toNat]
  simp

/-! ### Exact Lossless Invertibility (Algorithms 1 & 2, Equations (4)–(8)) -/

/-- Algorithm 2 (`decrypt`) is an exact left inverse of Algorithm 1 (`encrypt`) for all image
dimensions `H * W = 2 * m`, all re-permutation round counts `k`, all keys, and all plaintexts. -/
theorem decrypt_encrypt {H W m k : ℕ} (hHW : H * W = 2 * m) (key : ScrambleKey m k)
    (P : GrayImage H W) :
    decrypt hHW key (encrypt hHW key P) = P := by
  rw [decrypt_eq, encrypt_eq, splitHalf_joinHalf]
  simp only [invRepermuteVec_repermuteVec, diffuse_diffuse, invPermuteVec_permuteVec,
    Prod.mk.eta, joinHalf_splitHalf]

/-- Algorithm 1 (`encrypt`) is an exact left inverse of Algorithm 2 (`decrypt`). -/
theorem encrypt_decrypt {H W m k : ℕ} (hHW : H * W = 2 * m) (key : ScrambleKey m k)
    (C : GrayImage H W) :
    encrypt hHW key (decrypt hHW key C) = C := by
  rw [encrypt_eq, decrypt_eq, splitHalf_joinHalf]
  simp only [diffuse_diffuse, permuteVec_invPermuteVec, repermuteVec_invRepermuteVec,
    Prod.mk.eta, joinHalf_splitHalf]

/-- Exact lossless invertibility for the paper's 4-permutation specialization (`k = 3`). -/
theorem decrypt4_encrypt4 {H W m : ℕ} (hHW : H * W = 2 * m) (key : ScrambleKey m 3)
    (P : GrayImage H W) :
    decrypt4 hHW key (encrypt4 hHW key P) = P := by
  rw [decrypt4_eq, encrypt4_eq]
  exact decrypt_encrypt hHW key P

/-- Right-inverse property for the paper's 4-permutation specialization (`k = 3`). -/
theorem encrypt4_decrypt4 {H W m : ℕ} (hHW : H * W = 2 * m) (key : ScrambleKey m 3)
    (C : GrayImage H W) :
    encrypt4 hHW key (decrypt4 hHW key C) = C := by
  rw [encrypt4_eq, decrypt4_eq]
  exact encrypt_decrypt hHW key C

/-- Bundled bijection `Equiv.Perm (GrayImage H W)` formed by Algorithm 1 and Algorithm 2. -/
def encryptEquiv {H W m k : ℕ} (hHW : H * W = 2 * m) (key : ScrambleKey m k) :
    Equiv.Perm (GrayImage H W) where
  toFun := encrypt hHW key
  invFun := decrypt hHW key
  left_inv := decrypt_encrypt hHW key
  right_inv := encrypt_decrypt hHW key

/-- Forward action of `encryptEquiv`. -/
@[simp]
theorem encryptEquiv_apply {H W m k : ℕ} (hHW : H * W = 2 * m) (key : ScrambleKey m k)
    (P : GrayImage H W) :
    encryptEquiv hHW key P = encrypt hHW key P := by
  rfl

/-- Inverse action of `encryptEquiv`. -/
@[simp]
theorem encryptEquiv_symm_apply {H W m k : ℕ} (hHW : H * W = 2 * m) (key : ScrambleKey m k)
    (C : GrayImage H W) :
    (encryptEquiv hHW key).symm C = decrypt hHW key C := by
  rfl

/-- Encryption under any fixed key is injective. -/
theorem encrypt_injective {H W m k : ℕ} (hHW : H * W = 2 * m) (key : ScrambleKey m k) :
    Function.Injective (encrypt hHW key) :=
  (encryptEquiv hHW key).injective

/-! ### Integration with Upstream `Cslib` and `CslibFrontier` Crypto Interfaces -/

/-- Information-theoretic private-key encryption scheme (`Cslib.Crypto.Protocols.PerfectSecrecy`)
instantiated with Algorithm 1 / Algorithm 2 and an arbitrary key distribution `gen`. -/
noncomputable def scrambleEncScheme {H W m k : ℕ} (hHW : H * W = 2 * m)
    (gen : PMF (ScrambleKey m k)) :
    EncScheme (GrayImage H W) (ScrambleKey m k) (GrayImage H W) :=
  EncScheme.ofPure gen (encrypt hHW) (decrypt hHW) (decrypt_encrypt hHW)

/-- Symmetric cipher (`Cslib.Crypto.Cipher` from `CslibFrontier`) instantiated with Algorithm 1
and Algorithm 2. -/
def scrambleCipher {H W m k : ℕ} (hHW : H * W = 2 * m) :
    Cipher (ScrambleKey m k) (GrayImage H W) (GrayImage H W) where
  encrypt key P := pure (encrypt hHW key P)
  decrypt key C := some (decrypt hHW key C)

/-- `scrambleCipher` satisfies `Cslib.Crypto.Cipher.Correct`. -/
theorem scrambleCipher_correct {H W m k : ℕ} (hHW : H * W = 2 * m) :
    (scrambleCipher hHW (k := k)).Correct := by
  intro key P C hC
  simp only [scrambleCipher, Cslib.ProbComp.eval_pure, PMF.mem_support_pure_iff] at hC ⊢
  subst hC
  exact congrArg some (decrypt_encrypt hHW key P)

/-! ### Single-Round Affine Normal Form (Permutation + XOR Collapse) -/

/-- Collapsed permutation on split-half indices `Fin m ⊕ Fin m` induced by Algorithm 1:
output left-half index `i` reads from input right-half index `perm2₁ (composePerms reperm1 i)`,
and output right-half index `i` reads from input left-half index
`perm1₁ (composePerms reperm2 i)`. -/
def effectiveSplitPerm {m k : ℕ} (key : ScrambleKey m k) : Equiv.Perm (Fin m ⊕ Fin m) :=
  (Equiv.sumCongr ((composePerms key.reperm1).trans key.perm2₁)
    ((composePerms key.reperm2).trans key.perm1₁)).trans (Equiv.sumComm (Fin m) (Fin m))

/-- Collapsed global pixel permutation `Π_K : Equiv.Perm (Fin H × Fin W)` equivalent to all
permutation and swap stages of Algorithm 1. -/
def effectivePerm {H W m k : ℕ} (hHW : H * W = 2 * m) (key : ScrambleKey m k) :
    Equiv.Perm (Fin H × Fin W) :=
  ((flattenSplitEquiv hHW).trans (effectiveSplitPerm key)).trans (flattenSplitEquiv hHW).symm

/-- Collapsed effective XOR mask `M_K : GrayImage H W` combining both diffusion stages of
Algorithm 1. -/
def effectiveMask {H W m k : ℕ} (hHW : H * W = 2 * m) (key : ScrambleKey m k) :
    GrayImage H W :=
  let π₁ := (composePerms key.reperm1).trans key.perm2₁
  let π₂ := (composePerms key.reperm2).trans key.perm1₁
  joinHalf hHW
    (fun i ↦ key.mask2₁ (π₁ i) ^^^ key.mask1₂ (composePerms key.reperm1 i),
     fun i ↦ key.mask1₁ (π₂ i) ^^^ key.mask2₂ (composePerms key.reperm2 i))

/-- Exact Affine Normal Form Theorem: for any re-permutation round count `k`, the full 9-step
Algorithm 1 collapses identically to a single pixel permutation `effectivePerm` followed by a
single pointwise XOR mask `effectiveMask`. -/
theorem encrypt_eq_perm_xor {H W m k : ℕ} (hHW : H * W = 2 * m) (key : ScrambleKey m k)
    (P : GrayImage H W) (q : Fin H × Fin W) :
    encrypt hHW key P q = P (effectivePerm hHW key q) ^^^ effectiveMask hHW key q := by
  rw [encrypt_eq, joinHalf_apply, repermuteVec_eq_permuteVec, repermuteVec_eq_permuteVec]
  simp only [effectivePerm, effectiveMask, effectiveSplitPerm, joinHalf_apply, Equiv.trans_apply,
    Equiv.sumCongr_apply, Equiv.sumComm_apply]
  cases h : flattenSplitEquiv hHW q with
  | inl i =>
    simp only [Sum.elim_inl, Sum.map_inl, Sum.swap_inl,
      permuteVec_apply, diffuse_apply, splitHalf_snd_apply, Equiv.trans_apply]
    exact BitVec.xor_assoc _ _ _
  | inr i =>
    simp only [Sum.elim_inr, Sum.map_inr, Sum.swap_inr,
      permuteVec_apply, diffuse_apply, splitHalf_fst_apply, Equiv.trans_apply]
    exact BitVec.xor_assoc _ _ _

/-- Encrypting the all-zero image immediately reveals the exact effective XOR mask `M_K`. -/
theorem effectiveMask_eq_encrypt_zero {H W m k : ℕ} (hHW : H * W = 2 * m) (key : ScrambleKey m k) :
    effectiveMask hHW key = encrypt hHW key (fun _ ↦ 0) := by
  funext q
  rw [encrypt_eq_perm_xor]
  simp

/-- Two-Time-Pad Cancellation Identity: for any two plaintexts `P₁, P₂` encrypted under the same
key `key`, the XOR of their ciphertexts equals the permuted XOR of the plaintexts (all XOR
diffusion masks cancel identically). -/
theorem encrypt_xor_encrypt {H W m k : ℕ} (hHW : H * W = 2 * m) (key : ScrambleKey m k)
    (P₁ P₂ : GrayImage H W) (q : Fin H × Fin W) :
    encrypt hHW key P₁ q ^^^ encrypt hHW key P₂ q =
      P₁ (effectivePerm hHW key q) ^^^ P₂ (effectivePerm hHW key q) := by
  rw [encrypt_eq_perm_xor, encrypt_eq_perm_xor]
  set a := P₁ (effectivePerm hHW key q)
  set b := P₂ (effectivePerm hHW key q)
  set c := effectiveMask hHW key q
  calc
    (a ^^^ c) ^^^ (b ^^^ c) = a ^^^ (c ^^^ (b ^^^ c)) := BitVec.xor_assoc a c (b ^^^ c)
    _ = a ^^^ (c ^^^ (c ^^^ b)) := by rw [BitVec.xor_comm b c]
    _ = a ^^^ ((c ^^^ c) ^^^ b) := by rw [← BitVec.xor_assoc c c b]
    _ = a ^^^ b := by simp

/-! ### Differential / Avalanche Refutation (Section III, Permutation Process) -/

/-- Formalization Note 2 (Exact Pixel-Level Hamming-Distance Preservation): Algorithm 1 preserves
Mathlib's `hammingDist` identically for every key and every pair of plaintext images. -/
theorem encrypt_hammingDist_eq {H W m k : ℕ} (hHW : H * W = 2 * m) (key : ScrambleKey m k)
    (P₁ P₂ : GrayImage H W) :
    hammingDist (encrypt hHW key P₁) (encrypt hHW key P₂) = hammingDist P₁ P₂ := by
  unfold hammingDist
  refine Finset.card_bij (fun q _ ↦ effectivePerm hHW key q) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    intro heq
    apply hq
    rw [encrypt_eq_perm_xor, encrypt_eq_perm_xor, heq]
  · intro q₁ _ q₂ _ h
    exact (effectivePerm hHW key).injective h
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨(effectivePerm hHW key).symm p, ?_, Equiv.apply_symm_apply _ p⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro heq
    apply hp
    rw [encrypt_eq_perm_xor, encrypt_eq_perm_xor, Equiv.apply_symm_apply] at heq
    have hxor := congrArg (· ^^^ effectiveMask hHW key ((effectivePerm hHW key).symm p)) heq
    simpa [BitVec.xor_assoc] using hxor

/-- Formalization Note 2 (Single-Pixel Change Refutation of Avalanche Claim, Section III):
modifying a single pixel of `P₁` alters **exactly one** pixel of the ciphertext (at
`(effectivePerm hHW key).symm q₀`), leaving all other `H * W - 1` pixels unchanged. -/
theorem encrypt_single_pixel_change {H W m k : ℕ} (hHW : H * W = 2 * m) (key : ScrambleKey m k)
    (P : GrayImage H W) (q₀ : Fin H × Fin W) (v : BitVec 8) (hv : v ≠ P q₀) :
    hammingDist (encrypt hHW key (Function.update P q₀ v)) (encrypt hHW key P) = 1 ∧
      ∀ q : Fin H × Fin W, q ≠ (effectivePerm hHW key).symm q₀ →
        encrypt hHW key (Function.update P q₀ v) q = encrypt hHW key P q := by
  constructor
  · rw [encrypt_hammingDist_eq]
    unfold hammingDist
    have hfilt :
        Finset.univ.filter (fun q : Fin H × Fin W ↦ Function.update P q₀ v q ≠ P q) = {q₀} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      by_cases hq : q = q₀
      · subst hq
        simp [hv]
      · simp [hq]
    rw [hfilt, Finset.card_singleton]
  · intro q hq
    have hne : effectivePerm hHW key q ≠ q₀ := by
      intro heq
      apply hq
      exact (Equiv.eq_symm_apply _).mpr heq
    rw [encrypt_eq_perm_xor, encrypt_eq_perm_xor, Function.update_of_ne hne]

/-- Bit-level Hamming distance between two 8-bit grayscale images. -/
def bitHammingDist {H W : ℕ} (I₁ I₂ : GrayImage H W) : ℕ :=
  ∑ q : Fin H × Fin W, ∑ b : Fin 8, if (I₁ q).getLsbD b.val ≠ (I₂ q).getLsbD b.val then 1 else 0

/-- Formalization Note 2 (Exact Bit-Level Hamming-Distance Preservation): Algorithm 1 also
preserves the exact total number of differing bits across the entire image (zero bit avalanche). -/
theorem encrypt_bitHammingDist_eq {H W m k : ℕ} (hHW : H * W = 2 * m) (key : ScrambleKey m k)
    (P₁ P₂ : GrayImage H W) :
    bitHammingDist (encrypt hHW key P₁) (encrypt hHW key P₂) = bitHammingDist P₁ P₂ := by
  unfold bitHammingDist
  refine Fintype.sum_equiv (effectivePerm hHW key) _ _ (fun q ↦ ?_)
  refine Finset.sum_congr rfl (fun b _ ↦ ?_)
  rw [encrypt_eq_perm_xor, encrypt_eq_perm_xor]
  simp only [BitVec.getLsbD_xor]
  cases (P₁ (effectivePerm hHW key q)).getLsbD b.val <;>
    cases (P₂ (effectivePerm hHW key q)).getLsbD b.val <;>
    cases (effectiveMask hHW key q).getLsbD b.val <;>
    rfl

/-! ### Chosen-Plaintext Attack & Multi-Image Non-Secrecy (Section V, Conclusion) -/

/-- Single-pixel unit impulse image equal to `1` at coordinate `q₀` and `0` elsewhere. -/
def unitImage {H W : ℕ} (q₀ : Fin H × Fin W) : GrayImage H W :=
  fun q ↦ if q = q₀ then (1 : BitVec 8) else 0

/-- Explicit chosen-plaintext decryption algorithm requiring ONLY oracle access to `enc 0` and
`enc (unitImage q₀)` (zero knowledge of `key` or the chaotic parameters). -/
noncomputable def cpaDecrypt {H W : ℕ} (enc : GrayImage H W → GrayImage H W)
    (C : GrayImage H W) (q₀ : Fin H × Fin W) : BitVec 8 :=
  match
    (Finset.univ.filter
      (fun p : Fin H × Fin W ↦ enc (unitImage q₀) p ^^^ enc (fun _ ↦ 0) p ≠ 0)).toList
  with
  | p :: _ => C p ^^^ enc (fun _ ↦ 0) p
  | [] => 0

/-- Formalization Note 3 (Complete Chosen-Plaintext Decryption Recovery): given oracle access
to `encrypt hHW key` on `0` and the single-pixel probes `unitImage q₀`, `cpaDecrypt` recovers
every arbitrary plaintext `P` from `encrypt hHW key P` identically. -/
theorem chosen_plaintext_full_recovery {H W m k : ℕ} (hHW : H * W = 2 * m)
    (key : ScrambleKey m k) (P : GrayImage H W) :
    cpaDecrypt (encrypt hHW key) (encrypt hHW key P) = P := by
  funext q₀
  simp only [cpaDecrypt]
  set p₀ := (effectivePerm hHW key).symm q₀
  have hfilt :
      Finset.univ.filter
        (fun p : Fin H × Fin W ↦
          encrypt hHW key (unitImage q₀) p ^^^ encrypt hHW key (fun _ ↦ 0) p ≠ 0) = {p₀} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      encrypt_xor_encrypt, unitImage]
    by_cases hp : p = p₀
    · subst hp
      simp [p₀]
    · have hne : effectivePerm hHW key p ≠ q₀ := by
        intro heq
        apply hp
        exact (Equiv.eq_symm_apply _).mpr heq
      simp [hp, hne]
  rw [hfilt, Finset.toList_singleton]
  simp only [encrypt_xor_encrypt, p₀, Equiv.apply_symm_apply]
  simp

/-- Two-image same-key reuse encryption scheme (`Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`)
encrypting a pair of images `(P₁, P₂)` under a single key drawn from `gen`. -/
noncomputable def twoImageScheme {H W m k : ℕ} (hHW : H * W = 2 * m)
    (gen : PMF (ScrambleKey m k)) :
    EncScheme (GrayImage H W × GrayImage H W) (ScrambleKey m k)
      (GrayImage H W × GrayImage H W) :=
  EncScheme.ofPure gen
    (fun key P ↦ (encrypt hHW key P.1, encrypt hHW key P.2))
    (fun key C ↦ (decrypt hHW key C.1, decrypt hHW key C.2))
    (fun key P ↦ by
      rcases P with ⟨P₁, P₂⟩
      exact Prod.ext (decrypt_encrypt hHW key P₁) (decrypt_encrypt hHW key P₂))

/-- Formalization Note 3 (Refutation of Multi-Image Single-Key Security, Section V):
whenever `H > 0` and `W > 0`, reusing a single key across two images fails `PerfectlySecret`
for **every** key distribution `gen : PMF (ScrambleKey m k)` (distinct-plaintext vs equal-plaintext
ciphertexts have disjoint supports). -/
theorem twoImageScheme_not_perfectlySecret {H W m k : ℕ} (hH : 0 < H) (hW : 0 < W)
    (hHW : H * W = 2 * m) (gen : PMF (ScrambleKey m k)) :
    ¬ (twoImageScheme hHW gen).PerfectlySecret := by
  intro hsec
  have hind := (EncScheme.perfectlySecret_iff_ciphertextIndist _).mp hsec
  let q₀ : Fin H × Fin W := (⟨0, hH⟩, ⟨0, hW⟩)
  let P₀ : GrayImage H W := fun _ ↦ 0
  let P₁ : GrayImage H W := unitImage q₀
  have hPne : P₁ ≠ P₀ := by
    intro heq
    have hq := congrFun heq q₀
    simp [P₀, P₁, unitImage] at hq
  obtain ⟨c, hc⟩ := ((twoImageScheme hHW gen).ciphertextDist (P₀, P₀)).support_nonempty
  have hc1 : c ∈ ((twoImageScheme hHW gen).ciphertextDist (P₀, P₁)).support := by
    rw [← hind (P₀, P₀) (P₀, P₁)]
    exact hc
  have hc' : c ∈ (gen.bind fun key ↦
      PMF.pure (encrypt hHW key P₀, encrypt hHW key P₀)).support := hc
  have hc1' : c ∈ (gen.bind fun key ↦
      PMF.pure (encrypt hHW key P₀, encrypt hHW key P₁)).support := hc1
  rw [PMF.mem_support_bind_iff] at hc' hc1'
  obtain ⟨key₀, _, heq₀⟩ := hc'
  obtain ⟨key₁, _, heq₁⟩ := hc1'
  rw [PMF.mem_support_pure_iff] at heq₀ heq₁
  have hpair : (encrypt hHW key₁ P₀, encrypt hHW key₁ P₁) =
      (encrypt hHW key₀ P₀, encrypt hHW key₀ P₀) := by
    rw [← heq₁, heq₀]
  have hfst : encrypt hHW key₁ P₀ = encrypt hHW key₀ P₀ := congrArg Prod.fst hpair
  have hsnd : encrypt hHW key₁ P₁ = encrypt hHW key₀ P₀ := congrArg Prod.snd hpair
  have henc_eq : encrypt hHW key₁ P₁ = encrypt hHW key₁ P₀ := hsnd.trans hfst.symm
  exact hPne (encrypt_injective hHW key₁ henc_eq)

/-! ### Positive One-Time Perfect Secrecy Theorem (Cslib `PerfectSecrecy`) -/

/-- Replace the second-stage XOR masks `(mask1₂, mask2₂)` of a base `ScrambleKey m k` with a
fresh one-time mask pair `u`. -/
def withSecondMask {m k : ℕ} (base : ScrambleKey m k)
    (u : (Fin m → BitVec 8) × (Fin m → BitVec 8)) : ScrambleKey m k where
  mask1₁ := base.mask1₁
  mask2₁ := base.mask2₁
  perm1₁ := base.perm1₁
  perm2₁ := base.perm2₁
  mask1₂ := u.1
  mask2₂ := u.2
  reperm1 := base.reperm1
  reperm2 := base.reperm2

/-- For any fixed base key and plaintext `P`, varying the second-stage XOR masks `u` induces a
bijection `((Fin m → BitVec 8) × (Fin m → BitVec 8)) ≃ GrayImage H W`. -/
def secondMaskEncryptEquiv {H W m k : ℕ} (hHW : H * W = 2 * m) (base : ScrambleKey m k)
    (P : GrayImage H W) :
    ((Fin m → BitVec 8) × (Fin m → BitVec 8)) ≃ GrayImage H W where
  toFun u := encrypt hHW (withSecondMask base u) P
  invFun C :=
    let splits := splitHalf hHW C
    let s1 := invRepermuteVec base.reperm1 splits.1
    let s2 := invRepermuteVec base.reperm2 splits.2
    let q1 := permuteVec base.perm1₁ (diffuse base.mask1₁ (splitHalf hHW P).1)
    let q2 := permuteVec base.perm2₁ (diffuse base.mask2₁ (splitHalf hHW P).2)
    (diffuse q2 s1, diffuse q1 s2)
  left_inv u := by
    rcases u with ⟨u₁, u₂⟩
    apply Prod.ext <;> funext i
    · dsimp only
      rw [encrypt_eq, splitHalf_joinHalf]
      simp only [withSecondMask, invRepermuteVec_repermuteVec, diffuse_apply]
      set q := permuteVec base.perm2₁ (diffuse base.mask2₁ (splitHalf hHW P).2) i
      rw [BitVec.xor_comm q (u₁ i), BitVec.xor_assoc]
      simp
    · dsimp only
      rw [encrypt_eq, splitHalf_joinHalf]
      simp only [withSecondMask, invRepermuteVec_repermuteVec, diffuse_apply]
      set q := permuteVec base.perm1₁ (diffuse base.mask1₁ (splitHalf hHW P).1) i
      rw [BitVec.xor_comm q (u₂ i), BitVec.xor_assoc]
      simp
  right_inv C := by
    dsimp only
    rw [encrypt_eq]
    simp only [withSecondMask]
    have h1 : diffuse (diffuse (permuteVec base.perm2₁ (diffuse base.mask2₁ (splitHalf hHW P).2))
          (invRepermuteVec base.reperm1 (splitHalf hHW C).1))
        (permuteVec base.perm2₁ (diffuse base.mask2₁ (splitHalf hHW P).2)) =
        invRepermuteVec base.reperm1 (splitHalf hHW C).1 := by
      funext i
      simp only [diffuse_apply]
      rw [BitVec.xor_comm (invRepermuteVec base.reperm1 (splitHalf hHW C).1 i),
        ← BitVec.xor_assoc]
      simp
    have h2 : diffuse (diffuse (permuteVec base.perm1₁ (diffuse base.mask1₁ (splitHalf hHW P).1))
          (invRepermuteVec base.reperm2 (splitHalf hHW C).2))
        (permuteVec base.perm1₁ (diffuse base.mask1₁ (splitHalf hHW P).1)) =
        invRepermuteVec base.reperm2 (splitHalf hHW C).2 := by
      funext i
      simp only [diffuse_apply]
      rw [BitVec.xor_comm (invRepermuteVec base.reperm2 (splitHalf hHW C).2 i),
        ← BitVec.xor_assoc]
      simp
    rw [h1, h2, repermuteVec_invRepermuteVec, repermuteVec_invRepermuteVec, Prod.mk.eta,
      joinHalf_splitHalf]

/-- Forward action of `secondMaskEncryptEquiv`. -/
@[simp]
theorem secondMaskEncryptEquiv_apply {H W m k : ℕ} (hHW : H * W = 2 * m)
    (base : ScrambleKey m k) (P : GrayImage H W)
    (u : (Fin m → BitVec 8) × (Fin m → BitVec 8)) :
    secondMaskEncryptEquiv hHW base P u = encrypt hHW (withSecondMask base u) P := by
  rfl

/-- One-time randomized variant of Algorithm 1 where the second-stage XOR mask pair
`(mask1₂, mask2₂)` is sampled uniformly at random for each encryption. -/
noncomputable def oneTimeUniformScheme {H W m k : ℕ} (hHW : H * W = 2 * m)
    (base : ScrambleKey m k) :
    EncScheme (GrayImage H W) ((Fin m → BitVec 8) × (Fin m → BitVec 8)) (GrayImage H W) :=
  EncScheme.ofPure (uniformOfFintype _)
    (fun u P ↦ encrypt hHW (withSecondMask base u) P)
    (fun u C ↦ decrypt hHW (withSecondMask base u) C)
    (fun u P ↦ decrypt_encrypt hHW (withSecondMask base u) P)

/-- Under `oneTimeUniformScheme`, every plaintext produces the exact uniform distribution over
all `H × W` grayscale images. -/
theorem oneTimeUniformScheme_ciphertextDist_eq_uniform {H W m k : ℕ} (hHW : H * W = 2 * m)
    (base : ScrambleKey m k) (P : GrayImage H W) :
    (oneTimeUniformScheme hHW base).ciphertextDist P = uniformOfFintype (GrayImage H W) := by
  change (uniformOfFintype ((Fin m → BitVec 8) × (Fin m → BitVec 8))).bind
      (PMF.pure ∘ ⇑(secondMaskEncryptEquiv hHW base P)) =
    uniformOfFintype (GrayImage H W)
  rw [PMF.bind_pure_comp, uniformOfFintype_map_equiv]

/-- Positive Information-Theoretic Secrecy Theorem: when used as a one-time scheme with fresh
uniform second-stage masks, Algorithm 1 satisfies `Cslib.Crypto.Protocols.PerfectSecrecy`'s
`EncScheme.PerfectlySecret`. -/
theorem oneTimeUniformScheme_perfectlySecret {H W m k : ℕ} (hHW : H * W = 2 * m)
    (base : ScrambleKey m k) :
    (oneTimeUniformScheme hHW base).PerfectlySecret :=
  (EncScheme.perfectlySecret_iff_ciphertextIndist _).mpr fun P₀ P₁ ↦
    (oneTimeUniformScheme_ciphertextDist_eq_uniform hHW base P₀).trans
      (oneTimeUniformScheme_ciphertextDist_eq_uniform hHW base P₁).symm

end Papers.arxiv_2503_22683
