# Mixing Algorithm for Extending the Tiers of the Unapparent Information Send through the Audio Streams (`arXiv:2502.12544`)

Lean 4 formalization of the mathematical and algorithmic results from Sachith Dassanayaka, *"Mixing Algorithm for Extending the Tiers of the Unapparent Information Send through the Audio Streams"* (`arXiv:2502.12544`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Mixing Algorithm for Extending the Tiers of the Unapparent Information Send through the Audio Streams*
- **Author(s)**: Sachith Dassanayaka
- **Copyright**: Copyright © 2025 Sachith Dassanayaka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.12544 (`arXiv:2502.12544`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Libraries

This formalization covers all mathematical definitions, equations, algorithmic correctness properties, capacity bounds, distortion/SNR bounds, and cryptographic security claims in Sections 3.1, 3.2, 3.3, 3.4, 4.1, 4.2, 6, and 7 of `arXiv:2502.12544`. Section 4.3 (Java LAN socket transmission and concurrent audio playback UI) and Section 5 (empirical evaluation using `xcorrSound`, `DiffImgtool`, `WinMerge`, and the IT-professional survey in Tables II–III) are software-engineering and empirical benchmark sections outside the scope of formal mathematical proof.

Canonical upstream carriers are reused directly:

- `CslibFrontier.Crypto.Primitives.ByteString`: `Cslib.Crypto.Byte`, `Cslib.Crypto.FixedBytes`, `byteBitsBE`, `bytesToBitsBE`, `byteOfBitsBE`, `bitsToFixedBytesBE`, `natToFixedBytesBE`, and `Cslib.BitString.binaryValue`.
- `CslibFrontier.Crypto.Computational.Encryption.Cipher` and `CslibFrontier.Crypto.Game.Experiment`: `Cslib.Crypto.Cipher`, `Cipher.Correct`, `Cipher.oneTimeExperiment`, `TwoStage`, `MessagePair`, and `Experiment.advantage`.
- `Cslib.Crypto.Protocols.PerfectSecrecy.Basic`: `EncScheme`, `EncScheme.ofPure`, `EncScheme.PerfectlySecret`, `EncScheme.CiphertextIndist`, and `EncScheme.perfectlySecret_iff_ciphertextIndist`.
- `Mathlib`: `Real.logb`, `MeasureTheory.integral`, `intervalIntegral`, `MeasureTheory.Integrable`, and `Complex.exp`.

## Module Structure & Main Results

All declarations live inside `namespace Papers.arxiv_2502_12544` and are re-exported by `Papers/arxiv_2502_12544.lean`.

| Module | Source Sections | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2502_12544/Defs.lean` | §§3.4, 4.1–4.2 | `getLsb`, `setLsb`, `getBit7`, `setBit7`, `byteBitsBE_getElem_seven`, `byteBitsBE_getElem_six`, `HideMode`, `regularReserved`, `excessiveReserved`, `regularAdmissible`, `excessiveAdmissible`, `splitMessage`, `embedRegular`, `embedExcessive`, `embed`, `extractRegular`, `extractExcessive`, `extract`, `removeRegular`, `removeExcessive`, `remove` |
| `Papers/arxiv_2502_12544/Mixing.lean` | §§4.1–4.2 | `extractRegular_embedRegular`, `extractExcessive_embedExcessive`, `extract_embed`, `extract_embed_of_admissible`, `excessiveAdmissible_of_regularAdmissible`, `excessive_capacity_tier_extension`, `mode_selection_trichotomy`, `exists_only_excessive_admissible`, `embedRegular_eq_self_of_bits_match`, `removeRegular_embedRegular_clears_metadata_and_payload`, `removeExcessive_embedExcessive_clears_m1_preserves_m2`, and Section 4 discrepancy counterexamples |
| `Papers/arxiv_2502_12544/SignalAnalysis.lean` | §§3.1–3.2, 4.1 | `signalEnergy`, `distortionEnergy`, `segmentalSNRdB`, `segmentalSNRdB_le_of_distortion_le`, `segmentalSNRdB_lt_of_distortion_lt`, `embedRegular_byte_dist_le`, `embedExcessive_byte_dist_le`, `embedRegular_distortion_le`, `embedExcessive_distortion_le_sharp`, `embedExcessive_distortion_le`, `embedRegular_segmentalSNRdB_ge`, `embedExcessive_segmentalSNRdB_ge`, `bandlimitedSignal`, `bandlimitedSignal_eq_intervalIntegral`, `bandlimitedSignal_sample`, `bandlimitedSignal_box_witness` |
| `Papers/arxiv_2502_12544/CryptoLayer.lean` | §§3.3, 4.1–4.2, 6–7 | `LengthPreserving`, `stegoCipher`, `stegoCipher_correct_on`, `stegoCipherFixed`, `stegoCipherFixed_correct`, `embedAdversary`, `stegoCipher_eval_oneTimeExperiment`, `stegoCipher_oneTimeAdvantage_eq`, `stegoCipherFixed_oneTimeAdvantage_eq`, `stegoEncScheme`, `stegoEncScheme_perfectlySecret`, `byteOtpCipher`, `byteOtpEncScheme`, `nonvacuity_wav_dual_layer` |

## Formalization Notes

During formalization of `arXiv:2502.12544` (`paper.md`), several index-bound and arithmetic discrepancies were identified between the Section 4 prose and the Section 4.2 summary pseudocode. Each discrepancy is documented by a compiling counterexample theorem in `Papers/arxiv_2502_12544/Mixing.lean` under standard Lean axioms, and the repaired algorithm is proved exact for all admissible parameters.

1. **Regular-mode capacity threshold uses `R₂` instead of `R₁` (`paper.md:183–184`)**: While Section 4.1 (`paper.md:128`) defines `K = M - reserved_bytes` (so `R₁ = H + 41` for Regular mode) and checks `K / 8 > m`, the Section 4.2 summary (`paper.md:183–184`) writes `(M - R₂) / 8 > m` with `R₂ = H + 21`. Theorem `Papers.arxiv_2502_12544.counterexample_regular_R2_capacity` shows that `(M = 86, H = 44, m = 1)` satisfies `(M - R₂) / 8 = 2 > 1` while `M = 86 < 100 = regularMinCarrierLen 44 1`. Using `(M - R₁) / 8 > m` (`regularAdmissible`) resolves this and guarantees `regularMinCarrierLen H m ≤ M` for all `H, m` (`regularMinCarrierLen_le_of_admissible`).

2. **Regular-mode payload endpoint bounds (`paper.md:146–148`, `188–197`, `222–227`)**:
   - In the summary (`paper.md:190–191`, `223`), for even `m = 2n`, the stride-2 interval `R₁ + 2, R₁ + 4, ..., R₁ + 16(n + 1)` for `m₂` spans `8(n + 1)` positions rather than `8n` bits and exceeds the admissible carrier length `M = R₁ + 8(2n + 1)` (`Papers.arxiv_2502_12544.counterexample_regular_even_m2_endpoint`).
   - For odd `m = 2n + 1` (`paper.md:194–197`, `226–227`), the endpoint `R₁ + 16(n + 2)` overflows `M = R₁ + 8(m + 1)` and the `m₂` interval spans `8(n + 1)` positions instead of `8n` (`Papers.arxiv_2502_12544.counterexample_regular_odd_endpoints`).
   - In the Section 4.2.1 prose (`paper.md:146–148`), the upper endpoints `8m` and `8(m + 1)` omit the reserved offset `R₁ = H + 41`, yielding an empty interval for e.g. `H = 44, m = 2` (`Papers.arxiv_2502_12544.counterexample_regular_prose_missing_offset`).
   - In `embedRegular` and `extractRegular`, `m₁` uses `8 * splitLen₁ m` even-offset bytes `R₁ + 2k` and `m₂` uses `8 * splitLen₂ m` odd-offset bytes `R₁ + 2k + 1`, giving exact round-trip recovery (`extractRegular_embedRegular`).

3. **Excessive-mode payload start offset (`paper.md:136`)**: Section 4.1.2 prose writes that the system has passed `H + 20` bytes and begins writing `m₁` at the `(H + 21)`-th byte, whereas `1 + 4 + 16 = 21` metadata bytes occupy 1-indexed positions `H + 1 .. H + 21` (as stated in `paper.md:155`, `177`, `180`, `207`, `231`). Starting at 1-indexed `H + 21` (0-indexed `H + 20`) overwrites the final byte of the 16-byte size field (`Papers.arxiv_2502_12544.counterexample_excessive_header_overlap`). Our `embedExcessive` starts the payload at 0-indexed `R₂ = H + 21` (1-indexed `H + 22`), matching `extractExcessive` (`extractExcessive_embedExcessive`).

4. **Excessive-mode odd-length `m₂` bit count (`paper.md:212–213`, `235`)**: For odd `m = 2n + 1`, `m₁` has `n + 1` bytes (`8(n + 1)` bits) and `m₂` has `n` bytes (`8n` bits). The summary writes and reads `m₂` over `R₂ + 1 .. R₂ + 8(n + 1)`, which yields `8(n + 1)` bits for `A₂` and `16(n + 1) = 8(m + 1) ≠ 8m` total bits (`Papers.arxiv_2502_12544.counterexample_excessive_odd_m2_length`). Restricting `m₂` to `8 * splitLen₂ m = 8n` bits restores exact round-trip recovery (`extractExcessive_embedExcessive`).

5. **Regular-mode deletion range (`paper.md:161`, `241`)**: Section 4.2 prose (`paper.md:161`) hardcodes the starting byte as `86` (corresponding to a 44-byte WAV header `44 + 42 = 86`), and the summary (`paper.md:241`) clears bytes up to `R₁ + 16y`, which can exceed `M` even when `regularAdmissible M H y` holds (`Papers.arxiv_2502_12544.counterexample_delete_regular_overflow`, witnessing `H = 44, y = 2, M = 110`). Clearing the exact payload span `regularPayloadSpan y` (`removeRegular`) stays in bounds and zeros the mode flag, decoded size field, and all payload LSBs (`removeRegular_embedRegular_clears_metadata_and_payload`).

6. **Excessive-mode deletion coverage and 7th-bit persistence (`paper.md:162`, `244`)**: The summary (`paper.md:244`) clears LSBs over `R₂ + 1 .. R₂ + 2z`, which is strictly shorter than `excessivePayloadSpan z = 8 * ((z + 1) / 2)` for every `z ≥ 1`, leaving trailing `m₁` LSBs untouched (`Papers.arxiv_2502_12544.counterexample_delete_excessive_literal_retains_m1`). Even after repairing the LSB range to `excessivePayloadSpan z` (`removeExcessive`), because Section 4.2 intentionally leaves all 7th bits untouched to avoid additional noise (`paper.md:162`), the entire second half `m₂` of the ciphertext remains recoverable verbatim from the 7th-bit plane (`removeExcessive_embedExcessive_clears_m1_preserves_m2`).

7. **Typography in Section 3 equations (`paper.md:80`, `95`, `99`, `102`)**: Standard OCR/typographical slips in `paper.md`—`||s_c[m, n) - s_s[m, n]|^2` in Eq. (1), `X(\omega)` on the left-hand side of Eq. (2) for `x(t)`, `ED` for `\omega` on line 99, and `n / 28` for `n / (2B)` in Eq. (3)—are formalized with their intended mathematical expressions in `Papers/arxiv_2502_12544/SignalAnalysis.lean`.
