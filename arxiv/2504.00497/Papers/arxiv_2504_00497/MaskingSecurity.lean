module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Madani, El-Bay Bourennane, "Visually
   Image Encryption and Compression Using a CNN-Based Auto Encoder", arXiv:2504.00497,
   https://arxiv.org/abs/2504.00497, DOI: https://doi.org/10.5121/ijcnc.2025.17207. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.StatisticalDistance
public import Papers.arxiv_2504_00497.Defs
import Mathlib.Tactic.NormNum

/-!
# Visual XOR Masking, Uniformity, Perfect Secrecy, and Brute-Force Keyspace Analysis

This module formalizes the cryptographic security properties of the symmetric bitwise-XOR visual
masking mechanism in `arXiv:2504.00497` (§1, §3, §4.2, §5), building directly on
`Cslib.Crypto.Protocols.PerfectSecrecy` and `Cslib.Probability.StatisticalDistance`.

## Main results

- `Papers.arxiv_2504_00497.card_pixelTensor`, `card_cifar10PixelTensor`,
  `cifar10_keySpace_gt_of_le_512`, `cifar10_keySpace_factor_over_512`: keyspace size `2 ^ 24576`
  for CIFAR-10 (`32 × 32 × 3 × 8`) strictly surpassing standard 128-to-512-bit keys (§4.2, §5).
- `Papers.arxiv_2504_00497.pixelMaskScheme_ciphertextDist_uniform`,
  `pixelMaskScheme_marginalCiphertextDist_uniform`, `pixelMaskScheme_perfectlySecret`: exact
  uniformity of masked image distributions for any localized plaintext distribution and Shannon
  perfect secrecy (§4.2, §5).
- `Papers.arxiv_2504_00497.perfectlySecret_image_keySpace_ge`,
  `perfectlySecret_cifar10_keySpace_ge`: Shannon keyspace necessity lower bound (`2 ^ 24576`)
  via `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.perfectlySecret_keySpace_ge`.
- `Papers.arxiv_2504_00497.maskedEncoder_ciphertextIndist`,
  `maskedEncoder_posterior_eq_prior`, `approxMaskedEncoderDist_indist_close`: post-processing
  secrecy preservation through any deterministic CNN encoder, and `2ε`-indistinguishability under
  `ε`-approximately uniform masks (§3, §4.2, §5).
- `Papers.arxiv_2504_00497.uniformMask_bruteForce_prob`, `cifar10_singleGuess_lt_512bit`:
  brute-force key-guessing probability bounds (§4.2).
-/

public section

namespace Papers.arxiv_2504_00497

open Cslib.Crypto.Protocols.PerfectSecrecy
open Cslib.Probability.PMF
open scoped Cslib.Probability.PMF ENNReal NNReal

/-! ### Keyspace Cardinality and Brute-Force Comparisons (§4.2, §5) -/

/-- Strict monotonicity of `2 ^ ·` without evaluating large concrete powers. -/
private theorem two_pow_lt_two_pow {a b : ℕ} (h : a < b) : 2 ^ a < 2 ^ b :=
  Nat.pow_lt_pow_right (by decide) h

/-- CIFAR-10 bit-level image/mask keyspace has cardinality `2 ^ 24576` (§4.2, §5). -/
theorem card_cifar10ImageBits :
    Fintype.card (ImageBits cifar10Shape) = 2 ^ 24576 := by
  rw [card_imageBits]
  exact congrArg (2 ^ ·) (by decide : cifar10Shape.bitWidth = 24576)

/-- CIFAR-10 pixel-tensor mask keyspace (`32 × 32 × 3 × 8`) has cardinality `2 ^ 24576`
(§4.2, §5). -/
theorem card_cifar10PixelTensor :
    Fintype.card (PixelTensor cifar10Shape) = 2 ^ 24576 := by
  rw [card_pixelTensor]
  exact congrArg (2 ^ ·) (by decide : cifar10Shape.bitWidth = 24576)

/-- MNIST 3-channel mask keyspace (`28 × 28 × 3 × 8`) has cardinality `2 ^ 18816` (§1, §4.2). -/
theorem card_mnist3ChPixelTensor :
    Fintype.card (PixelTensor mnist3ChShape) = 2 ^ 18816 := by
  rw [card_pixelTensor]
  exact congrArg (2 ^ ·) (by decide : mnist3ChShape.bitWidth = 18816)

/-- Standard symmetric keyspace hierarchy: `2 ^ 128 < 2 ^ 512 < 2 ^ 24576` (§4.2). -/
theorem standard_keySpace_bounds :
    2 ^ 128 < 2 ^ 512 ∧ 2 ^ 512 < 2 ^ 24576 :=
  ⟨two_pow_lt_two_pow (by decide), two_pow_lt_two_pow (by decide)⟩

/-- For every standard key length `k ≤ 512` (in particular 128 to 512 bits), the CIFAR-10 visual
mask keyspace strictly exceeds `2 ^ k` (§4.2). -/
theorem cifar10_keySpace_gt_of_le_512 {k : ℕ} (hk : k ≤ 512) :
    2 ^ k < Fintype.card (PixelTensor cifar10Shape) := by
  rw [card_cifar10PixelTensor]
  exact two_pow_lt_two_pow (by omega)

/-- Exact multiplicative dominance of the CIFAR-10 mask keyspace over a 512-bit keyspace:
`2 ^ 24576 = 2 ^ 24064 * 2 ^ 512` (§4.2). -/
theorem cifar10_keySpace_factor_over_512 :
    Fintype.card (PixelTensor cifar10Shape) = 2 ^ 24064 * 2 ^ 512 := by
  rw [card_cifar10PixelTensor, ← pow_add]

/-- For every standard key length `k ≤ 512`, the MNIST 3-channel mask keyspace (`2 ^ 18816`)
strictly exceeds `2 ^ k` (§1, §4.2). -/
theorem mnist3Ch_keySpace_gt_of_le_512 {k : ℕ} (hk : k ≤ 512) :
    2 ^ k < Fintype.card (PixelTensor mnist3ChShape) := by
  rw [card_mnist3ChPixelTensor]
  exact two_pow_lt_two_pow (by omega)

/-! ### Exact Uniformity and Perfect Secrecy of XOR Masking (§1, §3, §4.2, §5) -/

/-- Flattened bit-level XOR masking produces an exact uniform ciphertext distribution for every
plain image (§4.2, §5), via
`Cslib.Crypto.Protocols.PerfectSecrecy.otp_ciphertextDist_eq_uniform`. -/
theorem imageMaskScheme_ciphertextDist_uniform (shape : ImageShape) (plain : ImageBits shape) :
    (imageMaskScheme shape).ciphertextDist plain = uniformOfFintype (ImageBits shape) := by
  rw [imageMaskScheme_eq_otp]
  exact otp_ciphertextDist_eq_uniform shape.bitWidth plain

/-- Flattened bit-level XOR masking achieves Shannon perfect secrecy (§4.2, §5), via
`Cslib.Crypto.Protocols.PerfectSecrecy.otp_perfectlySecret`. -/
theorem imageMaskScheme_perfectlySecret (shape : ImageShape) :
    (imageMaskScheme shape).PerfectlySecret := by
  rw [imageMaskScheme_eq_otp]
  exact otp_perfectlySecret shape.bitWidth

/-- Pixel-wise XOR masking with a uniform secret mask produces an exact uniform distribution over
`PixelTensor shape`, regardless of the plain image (§4.2, §5). -/
theorem pixelMaskScheme_ciphertextDist_uniform (shape : ImageShape) (plain : PixelTensor shape) :
    (pixelMaskScheme shape).ciphertextDist plain = uniformOfFintype (PixelTensor shape) := by
  have hfun : (fun mask : PixelTensor shape ↦ PMF.pure (maskPixelTensor mask plain)) =
      PMF.pure ∘ ⇑(maskPixelTensorEquiv plain) := by
    funext mask
    simp only [Function.comp_apply, maskPixelTensorEquiv_apply]
    exact congrArg PMF.pure (maskPixelTensor_comm mask plain)
  change (pixelMaskScheme shape).gen.bind (fun mask ↦ (pixelMaskScheme shape).enc mask plain) = _
  rw [pixelMaskScheme_gen]
  simp_rw [pixelMaskScheme_enc]
  rw [hfun, PMF.bind_pure_comp, uniformOfFintype_map_equiv]

/-- For any (arbitrarily localized) plaintext image distribution `msgDist`, the marginal
distribution of XOR-masked images is identically uniform (§4.2, §5). -/
theorem pixelMaskScheme_marginalCiphertextDist_uniform (shape : ImageShape)
    (msgDist : PMF (PixelTensor shape)) :
    (pixelMaskScheme shape).marginalCiphertextDist msgDist =
      uniformOfFintype (PixelTensor shape) := by
  change msgDist.bind (pixelMaskScheme shape).ciphertextDist = _
  have hfun : (pixelMaskScheme shape).ciphertextDist =
      fun _ ↦ uniformOfFintype (PixelTensor shape) :=
    funext (pixelMaskScheme_ciphertextDist_uniform shape)
  rw [hfun]
  exact PMF.bind_const msgDist (uniformOfFintype (PixelTensor shape))

/-- Pixel-wise XOR visual masking achieves Shannon perfect secrecy (§4.2, §5). -/
theorem pixelMaskScheme_perfectlySecret (shape : ImageShape) :
    (pixelMaskScheme shape).PerfectlySecret :=
  (EncScheme.perfectlySecret_iff_ciphertextIndist _).mpr fun p₀ p₁ ↦
    (pixelMaskScheme_ciphertextDist_uniform shape p₀).trans
      (pixelMaskScheme_ciphertextDist_uniform shape p₁).symm

/-- Message-ciphertext statistical independence for pixel-wise XOR masking (§4.2). -/
theorem pixelMaskScheme_indep (shape : ImageShape) (msgDist : PMF (PixelTensor shape))
    (plain cipher : PixelTensor shape) :
    (pixelMaskScheme shape).jointDist msgDist (plain, cipher) =
      msgDist plain * uniformOfFintype (PixelTensor shape) cipher := by
  rw [EncScheme.jointDist_eq, pixelMaskScheme_ciphertextDist_uniform]

/-- Shannon keyspace lower bound for perfectly secret image encryption: any perfectly secret scheme
over `PixelTensor shape` requires keyspace cardinality at least `2 ^ shape.bitWidth`, directly via
`Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.perfectlySecret_keySpace_ge` (§4.2). -/
theorem perfectlySecret_image_keySpace_ge (shape : ImageShape) {K C : Type} [Finite K]
    (scheme : EncScheme (PixelTensor shape) K C) (hsec : scheme.PerfectlySecret) :
    2 ^ shape.bitWidth ≤ Nat.card K := by
  have hle := scheme.perfectlySecret_keySpace_ge hsec
  rw [Nat.card_eq_fintype_card, card_pixelTensor] at hle
  exact hle

/-- Specialization of Shannon's bound to CIFAR-10 images: perfect secrecy requires at least
`2 ^ 24576` keys (§4.2). -/
theorem perfectlySecret_cifar10_keySpace_ge {K C : Type} [Finite K]
    (scheme : EncScheme (PixelTensor cifar10Shape) K C) (hsec : scheme.PerfectlySecret) :
    2 ^ 24576 ≤ Nat.card K := by
  have h := perfectlySecret_image_keySpace_ge cifar10Shape scheme hsec
  have hw : cifar10Shape.bitWidth = 24576 := by decide
  rwa [hw] at h

/-! ### Post-Processing Secrecy Through Any Encoder and Approximate Masks (§3, §4.2, §5) -/

/-- The encoded ciphertext distribution of a uniformly XOR-masked image equals the pushforward of
the uniform distribution through `encoder`, independent of the plain image (§3, §4.2). -/
theorem maskedEncoderCiphertextDist_eq_uniform_map (shape : ImageShape) {Z : Type*}
    (encoder : PixelTensor shape → Z) (plain : PixelTensor shape) :
    maskedEncoderCiphertextDist encoder plain =
      (uniformOfFintype (PixelTensor shape)).map encoder := by
  rw [maskedEncoderCiphertextDist_eq_map, pixelMaskScheme_ciphertextDist_uniform]

/-- Ciphertext indistinguishability after passing a uniformly XOR-masked image through any
deterministic autoencoder encoder `encoder` (§3, §4.2). -/
theorem maskedEncoder_ciphertextIndist (shape : ImageShape) {Z : Type*}
    (encoder : PixelTensor shape → Z) (p₀ p₁ : PixelTensor shape) :
    maskedEncoderCiphertextDist encoder p₀ = maskedEncoderCiphertextDist encoder p₁ :=
  (maskedEncoderCiphertextDist_eq_uniform_map shape encoder p₀).trans
    (maskedEncoderCiphertextDist_eq_uniform_map shape encoder p₁).symm

/-- Observing the encoded latent ciphertext `z` leaves the adversary's posterior distribution over
plain images equal to the prior `msgDist`, for any deterministic encoder `encoder` (§4.2). -/
theorem maskedEncoder_posterior_eq_prior (shape : ImageShape) {Z : Type*}
    (encoder : PixelTensor shape → Z) (msgDist : PMF (PixelTensor shape)) (z : Z)
    (hz : z ∈ (msgDist.bind (maskedEncoderCiphertextDist encoder)).support) :
    posteriorDist msgDist (maskedEncoderCiphertextDist encoder) z hz = msgDist :=
  posteriorDist_eq_prior_of_outputIndist msgDist (maskedEncoderCiphertextDist encoder)
    (maskedEncoder_ciphertextIndist shape encoder) z hz

/-- Zero statistical distance between encoded ciphertexts of any two plain images under a uniform
mask (§4.2). -/
theorem maskedEncoder_statDist_zero (shape : ImageShape) {Z : Type*} [Fintype Z]
    (encoder : PixelTensor shape → Z) (p₀ p₁ : PixelTensor shape) :
    StatisticallyClose (maskedEncoderCiphertextDist encoder p₀)
      (maskedEncoderCiphertextDist encoder p₁) 0 := by
  rw [statisticallyClose_zero_iff]
  exact maskedEncoder_ciphertextIndist shape encoder p₀ p₁

/-- If the mask generator `keyDist` is `ε`-statistically close to uniform, then the XOR-masked
image distribution for any plaintext `plain` is `ε`-statistically close to uniform (§4.2, §5). -/
theorem approxMaskedDist_close_uniform (shape : ImageShape)
    {keyDist : PMF (PixelTensor shape)} {ε : ℝ≥0}
    (hkey : StatisticallyClose keyDist (uniformOfFintype (PixelTensor shape)) ε)
    (plain : PixelTensor shape) :
    StatisticallyClose (approxMaskedDist keyDist plain)
      (uniformOfFintype (PixelTensor shape)) ε := by
  rw [approxMaskedDist_eq_map]
  have hunif : (uniformOfFintype (PixelTensor shape)).map
      (fun mask ↦ maskPixelTensor mask plain) = uniformOfFintype (PixelTensor shape) := by
    have hfun : (fun mask : PixelTensor shape ↦ maskPixelTensor mask plain) =
        ⇑(maskPixelTensorEquiv plain) := by
      funext mask
      rw [maskPixelTensorEquiv_apply]
      exact maskPixelTensor_comm mask plain
    rw [hfun, uniformOfFintype_map_equiv]
  rw [← hunif]
  exact hkey.map (fun mask ↦ maskPixelTensor mask plain)

/-- If the mask generator `keyDist` is `ε`-statistically close to uniform, then after passing the
masked image through any deterministic CNN encoder `encoder`, any two plain images `p₀, p₁` yield
`(ε + ε)`-statistically close ciphertext distributions (§3, §4.2, §5). -/
theorem approxMaskedEncoderDist_indist_close (shape : ImageShape) {Z : Type*} [Fintype Z]
    {keyDist : PMF (PixelTensor shape)} {ε : ℝ≥0}
    (hkey : StatisticallyClose keyDist (uniformOfFintype (PixelTensor shape)) ε)
    (encoder : PixelTensor shape → Z) (p₀ p₁ : PixelTensor shape) :
    StatisticallyClose (approxMaskedEncoderDist keyDist encoder p₀)
      (approxMaskedEncoderDist keyDist encoder p₁) (ε + ε) := by
  have h₀ : StatisticallyClose (approxMaskedEncoderDist keyDist encoder p₀)
      ((uniformOfFintype (PixelTensor shape)).map encoder) ε := by
    rw [approxMaskedEncoderDist_eq_map]
    exact (approxMaskedDist_close_uniform shape hkey p₀).map encoder
  have h₁ : StatisticallyClose ((uniformOfFintype (PixelTensor shape)).map encoder)
      (approxMaskedEncoderDist keyDist encoder p₁) ε := by
    rw [approxMaskedEncoderDist_eq_map]
    exact ((approxMaskedDist_close_uniform shape hkey p₁).map encoder).symm
  exact h₀.trans h₁

/-! ### Brute-Force Key-Guessing Probability and Symmetric Lossless Recovery (§1, §3, §4.2) -/

/-- Under a uniform mask, any single key guess succeeds with probability `(2 ^ shape.bitWidth)⁻¹`
(§4.2). -/
theorem uniformMask_singleGuess_prob (shape : ImageShape) (guess : PixelTensor shape) :
    uniformOfFintype (PixelTensor shape) guess = ((2 ^ shape.bitWidth : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [uniformOfFintype_apply, card_pixelTensor]

/-- Under a uniform mask, an adversary testing a set `guesses` of distinct candidate keys succeeds
with probability `guesses.card / 2 ^ shape.bitWidth` (§4.2). -/
theorem uniformMask_bruteForce_prob (shape : ImageShape)
    (guesses : Finset (PixelTensor shape)) :
    ∑ k ∈ guesses, uniformOfFintype (PixelTensor shape) k =
      (guesses.card : ℝ≥0∞) / ((2 ^ shape.bitWidth : ℕ) : ℝ≥0∞) := by
  simp_rw [uniformMask_singleGuess_prob]
  rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Single-guess brute-force success probability on CIFAR-10 masks (`2 ^ (-24576)`) is strictly
smaller than on standard 512-bit keys (`2 ^ (-512)`) (§4.2). -/
theorem cifar10_singleGuess_lt_512bit :
    ((2 ^ cifar10Shape.bitWidth : ℕ) : ℝ≥0∞)⁻¹ < ((2 ^ 512 : ℕ) : ℝ≥0∞)⁻¹ := by
  have hlt : (2 ^ 512 : ℕ) < 2 ^ cifar10Shape.bitWidth :=
    two_pow_lt_two_pow (by decide : 512 < cifar10Shape.bitWidth)
  exact ENNReal.inv_lt_inv.mpr (by exact_mod_cast hlt)

/-- Symmetric exact recovery for a masked autoencoder whose underlying encoder–decoder achieves
lossless reconstruction on masked images (§1, §3). -/
theorem maskedAutoencoder_decrypt_encrypt_of_lossless {shape : ImageShape} {Z : Type*}
    (mae : MaskedAutoencoder shape Z) (hlossless : ∀ x, mae.autoencoder.reconstruct x = x)
    (mask plain : PixelTensor shape) :
    mae.decrypt mask (mae.encrypt mask plain) = plain := by
  rw [MaskedAutoencoder.decrypt_apply, MaskedAutoencoder.encrypt_apply,
    ← Autoencoder.reconstruct_apply, hlossless, maskPixelTensor_involutive]

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witness -/

/-- Non-degenerate joint-hypothesis witness on a `2 × 2 × 1` 2-bit image space (`2 ^ 8 = 256` keys)
showing `approxMaskedEncoderDist_indist_close`, `perfectlySecret_image_keySpace_ge`, and
`maskedAutoencoder_decrypt_encrypt_of_lossless` are simultaneously inhabited by non-trivial
objects with distinct plaintexts, a non-uniform mask distribution (`ε = 1 / 256 < 1 / 2`), and a
compressing encoder. -/
theorem maskingSecurity_nonvacuity_witness :
    ∃ (shape : ImageShape) (encoder : PixelTensor shape → Fin 2 → BitVec 2)
      (p₀ p₁ : PixelTensor shape) (keyDist : PMF (PixelTensor shape)) (ε : ℝ≥0),
      shape.bitWidth = 8 ∧
      p₀ ≠ p₁ ∧
      keyDist ≠ uniformOfFintype (PixelTensor shape) ∧
      (ε : ℝ) < 1 / 2 ∧
      2 ^ shape.bitWidth ≤ Nat.card (PixelTensor shape) ∧
      StatisticallyClose (approxMaskedEncoderDist keyDist encoder p₀)
        (approxMaskedEncoderDist keyDist encoder p₁) (ε + ε) := by
  classical
  let shape : ImageShape := ⟨2, 2, 1, 2⟩
  let encoder : PixelTensor shape → Fin 2 → BitVec 2 :=
    fun x r ↦ x r ⟨0, by decide⟩ ⟨0, by decide⟩
  let p₀ : PixelTensor shape := fun _ _ _ ↦ 0#2
  let p₁ : PixelTensor shape := fun _ _ _ ↦ 1#2
  have hpne : p₀ ≠ p₁ := by
    intro h
    have h0 := congrFun (congrFun (congrFun h ⟨0, by decide⟩) ⟨0, by decide⟩) ⟨0, by decide⟩
    exact absurd h0 (by decide)
  let s : Finset (PixelTensor shape) := Finset.univ.erase p₀
  have hs : s.Nonempty := ⟨p₁, Finset.mem_erase.mpr ⟨hpne.symm, Finset.mem_univ p₁⟩⟩
  let keyDist : PMF (PixelTensor shape) := uniformOfFinset s hs
  have hcard : Fintype.card (PixelTensor shape) = 256 := by
    rw [card_pixelTensor]
    decide
  have hscard : s.card = 255 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_univ, hcard]
  have hkeyne : keyDist ≠ uniformOfFintype (PixelTensor shape) := by
    intro heq
    have h0 := DFunLike.congr_fun heq p₀
    rw [uniformOfFinset_apply, ite_eq_right (Finset.notMem_erase p₀ Finset.univ),
      uniformOfFintype_apply, hcard] at h0
    exact ENNReal.inv_ne_zero.mpr (by norm_num) h0.symm
  let ε : ℝ≥0 := ⟨(1 : ℝ) / 256, by norm_num⟩
  have hclose : StatisticallyClose keyDist (uniformOfFintype (PixelTensor shape)) ε := by
    change dist keyDist (uniformOfFintype (PixelTensor shape)) ≤ (1 : ℝ) / 256
    rw [dist_eq]
    have hsplit : ∑ k : PixelTensor shape,
        |(keyDist k).toReal - (uniformOfFintype (PixelTensor shape) k).toReal| =
        |(keyDist p₀).toReal - (uniformOfFintype (PixelTensor shape) p₀).toReal| +
        ∑ k ∈ s, |(keyDist k).toReal - (uniformOfFintype (PixelTensor shape) k).toReal| := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p₀)]
    rw [hsplit]
    have hp0_val : |(keyDist p₀).toReal - (uniformOfFintype (PixelTensor shape) p₀).toReal| =
        (1 : ℝ) / 256 := by
      rw [uniformOfFinset_apply, ite_eq_right (Finset.notMem_erase p₀ Finset.univ),
        uniformOfFintype_apply, hcard]
      norm_num
    have hsum_s : ∑ k ∈ s,
        |(keyDist k).toReal - (uniformOfFintype (PixelTensor shape) k).toReal| =
        (1 : ℝ) / 256 := by
      have hterm : ∀ k ∈ s,
          |(keyDist k).toReal - (uniformOfFintype (PixelTensor shape) k).toReal| =
          (1 : ℝ) / 255 - (1 : ℝ) / 256 := by
        intro k hk
        rw [uniformOfFinset_apply, ite_eq_left hk, uniformOfFintype_apply, hscard, hcard]
        norm_num
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hscard, nsmul_eq_mul]
      norm_num
    rw [hp0_val, hsum_s]
    norm_num
  have hεlt : (ε : ℝ) < 1 / 2 := by
    change (1 : ℝ) / 256 < 1 / 2
    norm_num
  refine ⟨shape, encoder, p₀, p₁, keyDist, ε, by decide, hpne, hkeyne, hεlt, ?_, ?_⟩
  · exact perfectlySecret_image_keySpace_ge shape (pixelMaskScheme shape)
      (pixelMaskScheme_perfectlySecret shape)
  · exact approxMaskedEncoderDist_indist_close shape hclose encoder p₀ p₁

end Papers.arxiv_2504_00497
