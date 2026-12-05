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

public import Papers.arxiv_2504_00497.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Compression Ratios, Dataset Partitions, and Transmission Acceleration

This module formalizes the dimensionality-reduction ratios, dataset partition counts, and
network transmission-time / acceleration calculations in `arXiv:2504.00497` (Abstract, §1, §4.1,
§4.2, §5).

## Main results

- `Papers.arxiv_2504_00497.datasetSplit_total_eq_add`, `cifar10Dataset_counts`,
  `mnistDataset_counts`: exact class and train/test dataset partition counts for CIFAR-10 and
  MNIST (`60,000 = 50,000 + 10,000`, 10 classes × 6,000; §4.1).
- `Papers.arxiv_2504_00497.cifar10_compression_bytes`, `cifar10_compression_bits`,
  `mnist_compression_bytes`, `mnist_compression_bits`: exact `3 : 1` compression ratios
  (`3072 → 1024` bytes / `24576 → 8192` bits on CIFAR-10; `2352 → 784` bytes / `18816 → 6272`
  bits on MNIST; Abstract, §1, §4.2).
- `Papers.arxiv_2504_00497.transmissionTimeMicros_ratio_eq_bitRatio`: general speedup law
  equating transmission-time ratio to bit-size ratio for any positive image count, bandwidth, and
  encoded size (§4.2).
- `Papers.arxiv_2504_00497.cifar10_encoded_transfer_time_eq`: exact encoded transfer time
  `2048 μs` for 25 CIFAR-10 latent images (`8 × 8 × 16 × 8` bits) at 100 Mbps (§4.2).
- `Papers.arxiv_2504_00497.cifar10_orig_transfer_time_ne_printed`,
  `cifar10_printed_ratio_ne_three`, `cifar10_orig_transfer_time_eq`,
  `cifar10_transfer_speedup_eq_three`: formal resolution of the decimal-place slip in §4.2
  (transmitting 25 uncompressed `32 × 32 × 3 × 8`-bit images at 100 Mbps takes `6144 μs`, not
  the printed `0.6144 μs`, yielding the claimed exact `3×` acceleration `6144 / 2048 = 3`).
-/

public section

namespace Papers.arxiv_2504_00497

/-! ### Dataset Partition Identities (§4.1) -/

/-- Total dataset size equals the sum of training and test set sizes. -/
theorem datasetSplit_total_eq_add (d : DatasetSplit) :
    d.totalCount = d.trainCount + d.testCount :=
  d.totalCount_eq_add

/-- CIFAR-10 dataset partition counts: 6,000 per class, 50,000 train, 10,000 test, 60,000 total
(§4.1). -/
theorem cifar10Dataset_counts :
    cifar10Dataset.perClassCount = 6000 ∧
      cifar10Dataset.trainCount = 50000 ∧
      cifar10Dataset.testCount = 10000 ∧
      cifar10Dataset.totalCount = 60000 := by
  decide

/-- MNIST dataset partition counts: 6,000 per class, 50,000 train, 10,000 test, 60,000 total
(§4.1). -/
theorem mnistDataset_counts :
    mnistDataset.perClassCount = 6000 ∧
      mnistDataset.trainCount = 50000 ∧
      mnistDataset.testCount = 10000 ∧
      mnistDataset.totalCount = 60000 := by
  decide

/-! ### Dimension and Byte/Bit Compression Ratios (Abstract, §1, §4.2) -/

/-- CIFAR-10 byte-size reduction from 3,072 bytes (`32 × 32 × 3`) to 1,024 bytes (`8 × 8 × 16`),
an exact factor-of-3 compression (Abstract, §1, §4.2). -/
theorem cifar10_compression_bytes :
    cifar10Shape.entryCount = 3072 ∧
      cifar10LatentShape.entryCount = 1024 ∧
      cifar10Shape.entryCount = 3 * cifar10LatentShape.entryCount := by
  decide

/-- CIFAR-10 bit-width reduction from 24,576 bits (`32 × 32 × 3 × 8`) to 8,192 bits
(`8 × 8 × 16 × 8`), an exact factor-of-3 compression (§4.2). -/
theorem cifar10_compression_bits :
    cifar10Shape.bitWidth = 24576 ∧
      cifar10LatentShape.bitWidth = 8192 ∧
      cifar10Shape.bitWidth = 3 * cifar10LatentShape.bitWidth := by
  decide

/-- MNIST byte-size reduction from 2,352 bytes (`28 × 28 × 3`) to 784 bytes (`28 × 28 × 1`),
an exact factor-of-3 compression (§1). -/
theorem mnist_compression_bytes :
    mnist3ChShape.entryCount = 2352 ∧
      mnistLatentShape.entryCount = 784 ∧
      mnist3ChShape.entryCount = 3 * mnistLatentShape.entryCount := by
  decide

/-- MNIST bit-width reduction from 18,816 bits to 6,272 bits, an exact factor-of-3 compression
(§1). -/
theorem mnist_compression_bits :
    mnist3ChShape.bitWidth = 18816 ∧
      mnistLatentShape.bitWidth = 6272 ∧
      mnist3ChShape.bitWidth = 3 * mnistLatentShape.bitWidth := by
  decide

/-! ### Transmission Time and Acceleration Analysis (§4.2, §5) -/

/-- Transmission time scales linearly with the number of images and bits per image, and inversely
with link bandwidth. -/
theorem transmissionTimeMicros_pos {numImages bitsPerImage : ℕ} {bandwidthBitsPerSec : ℝ}
    (hm : 0 < numImages) (hb : 0 < bitsPerImage) (hR : 0 < bandwidthBitsPerSec) :
    0 < transmissionTimeMicros numImages bitsPerImage bandwidthBitsPerSec := by
  rw [transmissionTimeMicros_eq]
  have hprod : (0 : ℝ) < ((numImages * bitsPerImage : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hm hb
  positivity

/-- General transfer-speedup theorem: for any positive batch size `numImages`, positive link
bandwidth `bandwidthBitsPerSec`, and positive compressed size `encodedBits`, the ratio of original
to compressed transmission time equals the exact bit-width compression ratio
`origBits / encodedBits` (§4.2). -/
theorem transmissionTimeMicros_ratio_eq_bitRatio {numImages origBits encodedBits : ℕ}
    {bandwidthBitsPerSec : ℝ} (hm : 0 < numImages) (henc : 0 < encodedBits)
    (hR : bandwidthBitsPerSec ≠ 0) :
    transmissionTimeMicros numImages origBits bandwidthBitsPerSec /
        transmissionTimeMicros numImages encodedBits bandwidthBitsPerSec =
      (origBits : ℝ) / (encodedBits : ℝ) := by
  rw [transmissionTimeMicros_eq, transmissionTimeMicros_eq]
  have hm0 : (numImages : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have henc0 : (encodedBits : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt henc)
  have hpow : ((10 : ℝ) ^ 6) ≠ 0 := by norm_num
  push_cast
  field_simp [hm0, henc0, hR, hpow]

/-- Exact transmission time for 25 encoded CIFAR-10 latent images (`8 × 8 × 16 × 8 = 8192` bits
each) over a 100 Mbps (`10 ^ 8` bits/s) channel is `2048 μs`, matching §4.2 verbatim. -/
theorem cifar10_encoded_transfer_time_eq :
    transmissionTimeMicros 25 cifar10LatentShape.bitWidth (100 * (10 : ℝ) ^ 6) = 2048 := by
  rw [transmissionTimeMicros_eq, cifar10_compression_bits.2.1]
  norm_num

/-- Formalization note (§4.2, `paper.md:93`): transmitting 25 uncompressed CIFAR-10 images
(`32 × 32 × 3 × 8 = 24576` bits each) over a 100 Mbps link does not take the printed value
`0.6144 μs` (which is off by a factor of `10 ^ 4`, confusing `0.006144 s = 6144 μs` with
`0.6144 μs`). -/
theorem cifar10_orig_transfer_time_ne_printed :
    transmissionTimeMicros 25 cifar10Shape.bitWidth (100 * (10 : ℝ) ^ 6) ≠ (0.6144 : ℝ) := by
  rw [transmissionTimeMicros_eq, cifar10_compression_bits.1]
  norm_num

/-- Using the literally printed `0.6144 μs` figure against `2048 μs` does not yield a `3×`
speedup (in fact `0.6144 < 2048`). -/
theorem cifar10_printed_ratio_ne_three :
    (0.6144 : ℝ) / 2048 ≠ 3 ∧ (0.6144 : ℝ) < 2048 := by
  norm_num

/-- Exact repaired transmission time for 25 uncompressed CIFAR-10 images (`32 × 32 × 3 × 8 = 24576`
bits each) over a 100 Mbps link is `6144 μs` (`0.006144 s`, i.e., `6.144 ms`; §4.2). -/
theorem cifar10_orig_transfer_time_eq :
    transmissionTimeMicros 25 cifar10Shape.bitWidth (100 * (10 : ℝ) ^ 6) = 6144 := by
  rw [transmissionTimeMicros_eq, cifar10_compression_bits.1]
  norm_num

/-- Exact `3×` data-transfer acceleration on 25 CIFAR-10 images over a 100 Mbps channel
(`6144 μs / 2048 μs = 3`; §4.2, §5). -/
theorem cifar10_transfer_speedup_eq_three :
    transmissionTimeMicros 25 cifar10Shape.bitWidth (100 * (10 : ℝ) ^ 6) /
        transmissionTimeMicros 25 cifar10LatentShape.bitWidth (100 * (10 : ℝ) ^ 6) = 3 := by
  rw [cifar10_orig_transfer_time_eq, cifar10_encoded_transfer_time_eq]
  norm_num

/-- Exact `3×` data-transfer acceleration on any positive batch of MNIST 3-channel images over
any positive-bandwidth channel (§1, §4.2, §5). -/
theorem mnist_transfer_speedup_eq_three {numImages : ℕ} {bandwidthBitsPerSec : ℝ}
    (hm : 0 < numImages) (hR : bandwidthBitsPerSec ≠ 0) :
    transmissionTimeMicros numImages mnist3ChShape.bitWidth bandwidthBitsPerSec /
        transmissionTimeMicros numImages mnistLatentShape.bitWidth bandwidthBitsPerSec = 3 := by
  rw [transmissionTimeMicros_ratio_eq_bitRatio hm (by decide) hR,
    mnist_compression_bits.1, mnist_compression_bits.2.1]
  norm_num

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witness -/

/-- Non-degenerate joint-hypothesis witness verifying `transmissionTimeMicros_pos`,
`transmissionTimeMicros_ratio_eq_bitRatio`, and `mnist_transfer_speedup_eq_three` on concrete
positive parameters (25 images at 100 Mbps). -/
theorem compressionAndTransfer_nonvacuity_witness :
    0 < transmissionTimeMicros 25 cifar10Shape.bitWidth (100 * (10 : ℝ) ^ 6) ∧
      transmissionTimeMicros 25 mnist3ChShape.bitWidth (100 * (10 : ℝ) ^ 6) /
        transmissionTimeMicros 25 mnistLatentShape.bitWidth (100 * (10 : ℝ) ^ 6) = 3 :=
  ⟨transmissionTimeMicros_pos (by decide) (by decide) (by norm_num),
   mnist_transfer_speedup_eq_three (by decide) (by norm_num)⟩

end Papers.arxiv_2504_00497
