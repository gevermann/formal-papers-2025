# OptHQC: Optimize HQC for High-Performance Post-Quantum Cryptography (`arXiv:2512.12904`)

Lean 4 (`v4.36.0`) formalization of the mathematical structures, coding-theoretic parameters, cryptographic algorithms, and algorithmic optimization equivalences of *OptHQC: Optimize HQC for High-Performance Post-Quantum Cryptography* (`arXiv:2512.12904`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

**Scope:** Every mathematical definition, algebraic identity, coding-theoretic parameter set, algorithm, and optimization correctness property in Sections 2 and 3 of `main.tex` is formally verified. Hardware profiling measurements and Intel Core i7-7700 runtime speedup benchmarks (Sections 3.1 and 4) are empirical platform evaluations outside the scope of mathematical proof.

## Source & Attribution

- **Title**: *OptHQC: Optimize HQC for High-Performance Post-Quantum Cryptography*
- **Author(s)**: Ben Dong, Hui Feng, Qian Wang
- **Copyright**: Copyright © 2025 Ben Dong, Hui Feng, Qian Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.12904 (`arXiv:2512.12904`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live under `namespace Papers.arxiv_2512_12904` and are re-exported by `Papers/arxiv_2512_12904.lean`.

| Module | Source section (`main.tex`) | Contents |
| :--- | :--- | :--- |
| `Defs.lean` | §2.1, Table 1 (`L97–163`) | Binary cyclic ring `R_N = (ZMod 2)[X] ⧸ (X^N - 1)` via `TauCeti.cyclicQuotLinearEquiv`, Hamming weight, cyclic shift powers, and Table 1 HQC-1 / HQC-3 / HQC-5 parameter sets. |
| `PolyMul.lean` | §3.2, Eq. (1) (`L201–225`) | Sparse-by-dense polynomial multiplication (`eq_multiply`), Hamming-weight submultiplicativity, AVX-aligned coarse-word + fine-bit carry-propagating cyclic rotation with modulus-`N` tail masking, and threshold-aware hybrid scheduling equivalence. |
| `Keccak.lean` | §3.3 (`L227–237`) | FIPS 202 Keccak-f[1600] (`θ, ρ, π, χ, ι` and 24 round constants), vectorized 256-bit sponge absorb/squeeze equivalence (including SHAKE256 rate `17`), and `B`-way lane-interleaved multi-buffer batch equivalence and lane non-interference. |
| `ReedSolomon.lean` | §3.4, Fig. 3 (`L248–269`) | Systematic LFSR and precomputed lookup-table RS encoding, nibble-sliced `hi ⊕ lo` lookup-table syndrome equivalence, HQC-1 multiplication count (`1350`), and canonical MDS bridge to `TauCeti.grsCode` over `GaloisField 2 8`. |
| `HqcScheme.lean` | §2.1, Algs. 1–3 (`L97–163, 279`) | Inner duplicated `RM(1, 7)` codes (`[384, 8, 192]`, `[640, 8, 320]`), concatenated code distance and bounded-distance decoding, HQC KeyGen/Encrypt/Decrypt, Algorithm 2 counterexample, and end-to-end OptHQC functional equivalence. |

## Main Formalized Results

- **Table 1 HQC Parameter Sets (`\label{HQC_para}`, `main.tex:148–163`)**:
  - `hqc1Params_valid`, `hqc3Params_valid`, `hqc5Params_valid` verify code-length containment `n₁ · n₂ ≤ N`, MDS Singleton equality, shortened RS lengths `n₁ ≤ 255`, and duplicated `RM(1, 7)` dimensions.
  - `hqc1_rsCode_params`, `hqc3_rsCode_params`, `hqc5_rsCode_params` establish exact outer shortened Reed–Solomon parameters `[46, 16, 31]`, `[56, 24, 33]`, and `[90, 32, 59]` (and `TauCeti.IsMDS`) over `GaloisField 2 8`.
  - `hqc1_rmCode_params`, `hqc3_hqc5_rmCode_params` establish exact inner duplicated Reed–Muller parameters `[384, 8, 192]` and `[640, 8, 320]` via `binaryRM1` (`TauCeti.LinearCode`) and `TauCeti.periodicRepeat`.
  - `hammingMinDist_concatCode_ge` and `concatDecode_concatEncode_add` prove the concatenated minimum distance bound `d₁ · d₂` and blockwise-inner-then-outer bounded-distance decoding correctness for total bit errors `< (t₁ + 1) · (t₂ + 1)`.
- **Equation (1) & AVX Sparse-by-Dense Multiplication (`\label{sec:Mul}`, `main.tex:201–225`)**:
  - `eq_multiply` and `polyToVec_mul_eq_sparseDenseVecMul` prove `a₁(X) · a₂(X) mod (X^N - 1) = ⊕_{i ∈ Supp(a₁)} X^i · a₂(X)`.
  - `polyWeight_mul_le` proves `ω(a₁ · a₂) ≤ ω(a₁) · ω(a₂)`.
  - `unpackBits_cyclicWordRotate`, `cyclicWordRotate_wordAligned`, and `unpackBits_sparseWordMul` prove bit-for-bit correctness of coarse-word + fine-bit carry-propagating cyclic rotation with final `(X^N - 1)` tail masking on AVX-aligned word buffers.
  - `adaptiveWordMul_eq_mul` and `adaptiveWordMul_avx2_eq_mul` prove threshold-independent equivalence of the hybrid sparse/dense scheduler.
- **AVX-Accelerated SHAKE / Keccak (`\label{sec:shake}`, `main.tex:227–237`)**:
  - `vec256AbsorbBlock_eq_scalarAbsorbBlock`, `vec256SqueezeBlock_eq_scalarSqueezeBlock`, `vec256Sponge_eq_scalarSponge`, and `vec256Shake256_eq_scalarShake256` prove bit-for-bit equivalence of 256-bit burst I/O with scalar 64-bit sponge I/O.
  - `batchKeccakF_extractLane`, `batchSponge_extractLane`, and `batchSponge_lane_independent` prove per-instance equivalence and cross-lane non-interference for `B`-way lane-interleaved multi-buffer SHAKE batches (instantiated for 4-way AVX2 SHAKE256 in `avx2_batchShake256_witness`).
- **Table-Driven Reed–Solomon Encode & Nibble-Sliced Syndrome Decode (`\label{sec:enc}`, `main.tex:248–269`)**:
  - `codewordToPoly_rsLfsrParity`, `rsTableSystematicEncode_eq_rsSystematicEncode`, and `rsTableSystematicEncode_mem_cyclicCode` prove that OptHQC's precomputed lookup-table streaming encoder computes exact systematic Reed–Solomon codewords.
  - `rsEncodeTableBytes_hqc_sets` verifies table sizes `7680` B (HQC-1), `8192` B (HQC-3), and `14848` B (HQC-5).
  - `rsNibbleSyndrome_eq_rsSyndrome` and `rsNibbleSyndrome_rsTableSystematicEncode_eq_zero` prove bit-for-bit equality of nibble-sliced `hi ⊕ lo` lookup syndromes with exact algebraic RS syndromes and vanishing on encoded codewords (`hqc1_rsTableEncode_nibbleSyndrome_zero`).
  - `rsSyndromeMulCount_hqc1` proves that HQC-1 eliminates `30 × 45 = 1350` nontrivial `GF(2^8)` multiplications per codeword (`main.tex:268`).
- **HQC Algorithms 1–3 & End-to-End OptHQC Equivalence (`\label{alg:hqc_encrypt}`, `main.tex:103–145, 279`)**:
  - `hqcDecrypt_inner_eq`, `hqcDecrypt_noise_weight_le_params`, and `hqcDecrypt_hqcEncrypt_eq` prove algebraic cancellation, noise bound `2 ω ω_r + ω_e`, and decryption correctness.
  - `optHqcKeyGen_eq_hqcKeyGen`, `optHqcEncrypt_eq_hqcEncrypt`, `optHqcDecrypt_eq_hqcDecrypt`, `optHqcDecrypt_optHqcEncrypt_eq`, and `optHqc_endToEnd_nonvacuity_witness` prove bit-for-bit equivalence of OptHQC with standard HQC and joint non-vacuity across both sparse and dense scheduler branches.

## Formalization Notes

- **Clarification of Algorithm 2 decryption formula (`main.tex:103, 124`, `arXiv:2512.12904`)**:
  In Section 2.1 (`main.tex:103`) and Algorithm 2 (`\label{alg:hqc_decrypt}`, `main.tex:124`), the background exposition writes `C.Decode(v - u · s)` using the public-key polynomial `s = x + h · y`, whereas standard HQC decryption computes `C.Decode(v - u · y)` using the secret-key component `y` from `sk = (x, y, σ)`. With the literal expression `v - u · s`, the dense public polynomial `h` fails to cancel (`Papers.arxiv_2512_12904.hqcDecryptLiteral_inner_eq` gives residual error `(1 - h) · s · r₂ - r₁ · s + e`), and decryption does not use the secret key `sk`.
  - **Compiling counterexample**: `Papers.arxiv_2512_12904.hqcDecryptLiteral_counterexample` constructs an explicit HQC instance in `R_7 = F_2[X] / (X^7 - 1)` with the `[7, 1, 7]` repetition code (`δ = 3`), nonzero weights `ω = 1`, `ω_r = 1`, `ω_e = 0` (`2 ω ω_r + ω_e = 2 ≤ 3 = δ`), and `h = 1 + X + X^2 + X^3 + X^5`, proving unconditionally under standard Lean axioms that `hqcDecryptLiteral` (`v - u · s`) fails for every message `m : ZMod 2`, while the repaired `hqcDecrypt` (`v - u · y`) recovers every message `m` exactly.
  - **Repaired formalization**: All downstream HQC and OptHQC decryption correctness results (`hqcDecrypt_hqcEncrypt_eq`, `hqcDecrypt_hqcEncrypt_of_params`, `optHqcDecrypt_eq_hqcDecrypt`, `optHqcDecrypt_optHqcEncrypt_eq`) use the standard HQC formula `v - u · y`.
