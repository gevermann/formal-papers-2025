# Visually Image Encryption and Compression Using a CNN-Based Auto Encoder

Lean 4 (`v4.36.0`) formalization of `arXiv:2504.00497`, *Visually Image Encryption and Compression Using a CNN-Based Auto Encoder* by Mahdi Madani and El-Bay Bourennane (2025).

All declarations live in `namespace Papers.arxiv_2504_00497`, re-exported via `Papers/arxiv_2504_00497.lean`, and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `TauCeti`, `Cslib`, and `CslibFrontier` carriers.

## Source & Attribution

- **Title**: *Visually Image Encryption and Compression Using a CNN-Based Auto Encoder*
- **Author(s)**: Mahdi Madani, El-Bay Bourennane
- **Copyright**: Copyright © 2025 Mahdi Madani, El-Bay Bourennane (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.00497 (`arXiv:2504.00497`); DOI: https://doi.org/10.5121/ijcnc.2025.17207
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization captures the mathematical components, cryptographic security analysis, CNN autoencoder operator laws, compression bottleneck bounds, dataset partitions, and network transmission-time analysis of `arXiv:2504.00497`:

- **Cryptographic masking and keyspace analysis** (§1, §3, §4.2, §5): formalizes bitwise-XOR visual masking on flattened bit-vectors (`Cslib.Crypto.Protocols.PerfectSecrecy.otp`) and pixel-channel tensors (`pixelMaskScheme`), proves exact ciphertext uniformity for arbitrary localized plaintext distributions, Shannon perfect secrecy and message-ciphertext independence, Shannon's `2 ^ 24576` keyspace lower bound for CIFAR-10, post-processing secrecy preservation through any deterministic encoder, `2ε`-statistical indistinguishability for `ε`-approximately uniform mask generators (`Cslib.Probability.PMF.StatisticallyClose`), and brute-force key-guessing probability bounds against 128-to-512-bit keys.
- **CNN autoencoder operators, MSE loss, and lossy bottlenecks** (§3, Fig. 2, §4.2): formalizes multi-channel 2D convolution (with zero-bias linearity, `ℓ∞` stability, and 1D single-channel identity with `TauCeti.Neuromanifold.affineConvolution`), ReLU activation (`TauCeti.Neuromanifold.reluActivation`, proving idempotence, positive homogeneity, `1`-Lipschitzness, and MSE contraction), dense layers (`TauCeti.Neuromanifold.dense`), 2D max-pooling and 2D nearest-neighbor upsampling (`maxPool2D ∘ upsample2D = id`, commutation with ReLU, exact MSE preservation under upsampling, and non-injectivity of max-pooling for stride `s ≥ 2`), MSE empirical risk (`Cslib.MachineLearning.empiricalRisk`), and finite-pigeonhole / linear rank-nullity bottleneck theorems explaining unavoidable lossy reconstruction under `3 : 1` compression on CIFAR-10 and MNIST.
- **Dataset splits, compression ratios, and transmission acceleration** (Abstract, §1, §4.1, §4.2, §5): formalizes CIFAR-10 and MNIST dataset partitions (`60,000 = 50,000 + 10,000`), exact `3 : 1` byte and bit compression ratios (`3072 → 1024` bytes on CIFAR-10; `2352 → 784` bytes on MNIST), and the general transmission-speedup law along with the concrete 25-image, 100 Mbps calculation.

Empirical neural-network training runs and visual inspection of reconstructed MNIST/CIFAR-10 images (§4.2, Figures 4–5) are experimental observations and are outside the scope of formal proof.

## Formalization Notes

- **Section 4.2 transmission-time decimal slip (`paper.md:93`, `arXiv:2504.00497`)**: In §4.2, the paper evaluates the time required to transmit 25 uncompressed CIFAR-10 images of size `32 × 32 × 3 × 8 = 24,576` bits at `100 Mbps` (`10^8` bits/s), printing `0.6144 μs`, and compares this with `2,048 μs` for 25 encoded images of size `8 × 8 × 16 × 8 = 8,192` bits to conclude a `3×` acceleration. The encoded time `25 × 8,192 / 10^8 s = 0.002048 s = 2,048 μs` is exact (`Papers.arxiv_2504_00497.cifar10_encoded_transfer_time_eq`), whereas the uncompressed time is `25 × 24,576 / 10^8 s = 0.006144 s = 6,144 μs` (`6.144 ms`), so the printed `0.6144 μs` is off by a factor of `10^4` (and would invert the ratio below `1`). Both the discrepancy against the literal printed figure (`Papers.arxiv_2504_00497.cifar10_orig_transfer_time_ne_printed`, `Papers.arxiv_2504_00497.cifar10_printed_ratio_ne_three`) and the exact repaired value `6,144 μs` recovering the `3×` speedup (`Papers.arxiv_2504_00497.cifar10_orig_transfer_time_eq`, `Papers.arxiv_2504_00497.cifar10_transfer_speedup_eq_three`) are proved under standard Lean axioms.
- **Section 1 MNIST byte representation (`paper.md:28`, `arXiv:2504.00497`)**: Section 1 reports a reduction from `2,352` bytes to `784` bytes on MNIST, corresponding to `28 × 28 × 3 = 2,352` bytes (3-channel 8-bit representation) compressed by an exact factor of `3` to `28 × 28 × 1 = 784` bytes (`mnist3ChShape`, `mnistLatentShape`, `mnist_compression_bytes`).

## Module Layout

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2504_00497.lean` | Root re-export umbrella for `namespace Papers.arxiv_2504_00497` |
| `Papers/arxiv_2504_00497/Defs.lean` | Image shapes, dataset splits, XOR masking schemes, CNN operators, autoencoder structures, MSE empirical risk, and transmission time |
| `Papers/arxiv_2504_00497/MaskingSecurity.lean` | Keyspace cardinalities (`2 ^ 24576`, `2 ^ 18816`), uniformity, perfect secrecy, Shannon lower bound, encoder post-processing, approximate-mask closeness, and brute-force bounds |
| `Papers/arxiv_2504_00497/AutoencoderOps.lean` | 2D convolution linearity/stability and `TauCeti` 1D match, ReLU MSE contraction, max-pooling/upsampling laws, MSE definiteness, and finite/linear bottleneck impossibility theorems |
| `Papers/arxiv_2504_00497/CompressionAndTransfer.lean` | CIFAR-10 and MNIST partition counts, `3 : 1` compression ratios, general speedup law, and formalization note for §4.2 transfer time |

## Upstream Declarations Reused

- **`Cslib`**: `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`, `EncScheme.ofPure`, `EncScheme.PerfectlySecret`, `EncScheme.perfectlySecret_iff_ciphertextIndist`, `EncScheme.perfectlySecret_keySpace_ge`, `Cslib.Crypto.Protocols.PerfectSecrecy.otp`, `otp_ciphertextDist_eq_uniform`, `otp_perfectlySecret`, `Cslib.Probability.PMF.uniformOfFintype`, `uniformOfFintype_map_equiv`, `posteriorDist`, `posteriorDist_eq_prior_of_outputIndist`, `Cslib.Probability.PMF.StatisticallyClose`, `StatisticallyClose.map`, `StatisticallyClose.trans`, `statisticallyClose_zero_iff`.
- **`CslibFrontier`**: `Cslib.MachineLearning.empiricalRisk`, `Cslib.MachineLearning.empiricalRisk_eq_sum_div`.
- **`TauCeti`**: `TauCeti.Neuromanifold.reluActivation`, `TauCeti.Neuromanifold.dense`, `TauCeti.Neuromanifold.affineConvolution`.
