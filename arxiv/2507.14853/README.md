# A Privacy-Centric Approach: Scalable and Secure Federated Learning Enabled by Hybrid Homomorphic Encryption (`arXiv:2507.14853`)

Lean 4 (`v4.36.0`) formalization of the cryptographic primitives, transciphering arithmetic,
federated aggregation model, semi-honest privacy properties, and communication scaling analysis of
`arXiv:2507.14853` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
built on `Mathlib`, `Cslib`, and `CslibFrontier`.

## Source & Attribution

- **Title**: *A Privacy-Centric Approach: Scalable and Secure Federated Learning Enabled by Hybrid Homomorphic Encryption*
- **Author(s)**: Khoa Nguyen, Tanveer Khan, Hossein Abdinasibfar, Antonis Michalas
- **Copyright**: Copyright © 2025 Khoa Nguyen, Tanveer Khan, Hossein Abdinasibfar, Antonis Michalas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.14853 (`arXiv:2507.14853`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

The source manuscript (`arXiv:2507.14853`, `main.tex`) is an applied cryptographic systems paper
integrating Hybrid Homomorphic Encryption (HHE) with Federated Learning (`FLHHE`). Its compiled
LaTeX source contains two formal `Definition` blocks (§3.2 Homomorphic Encryption and §3.3 Hybrid
Homomorphic Encryption), the Rubato/RtF transciphering equations (§3.4), a system and semi-honest
threat model (§4), the `SimpAvg` aggregation equation (§5), and empirical MNIST/PyTorch/Lattigo/Rubato
benchmarks (§6), without numbered theorem or proof environments.

Accordingly, this formalization:

1. **Directly formalizes every explicit definition and equation in `main.tex`** (`§3.2–§3.4`,
   `§4–§6`) using canonical `Mathlib`, `Cslib`, and `CslibFrontier` types.
2. **Proves the underlying mathematical correctness, quantization-error, semi-honest privacy, and
   communication-scaling theorems** corresponding to the protocol architecture and threat-model
   requirements in §3–§6, all unconditionally under standard Lean axioms.
3. **Leaves empirical experimental measurements out of theorem scope**: hardware timings on an
   Apple M4 Max, PyTorch training dynamics, and empirical MNIST accuracies (65.92% / 73.15% /
   54.35% / 58.43% in §6) are experimental observations rather than mathematical theorems; the
   communication-cost arithmetic of Table 4 and Figure 2 is verified directly in `Witnesses.lean`.

## Module Architecture

- `Papers/arxiv_2507_14853.lean` — root umbrella re-exporting all four submodules.
- `Papers/arxiv_2507_14853/HHE.lean` — `BitHEScheme`, `HEScheme`, `SKEScheme`, `HHEScheme`,
  transciphering and homomorphic evaluation correctness, and computational `WordINDCPA`,
  `WordINDCPAOracle`, and multi-query `WordLoRINDCPA` security on `CslibFrontier` primitives.
- `Papers/arxiv_2507_14853/Rubato.lean` — Rubato/RtF coordinatewise quantization `⌊Δ · m⌉`,
  centered modular lifting without wraparound, homomorphic FV keystream subtraction `X = C - Z`,
  quantization error bound `≤ 1 / (2 * Δ)`, and perfect secrecy of ideal uniform keystreams over
  `Fin n → ZMod q` via `Cslib.Crypto.Protocols.PerfectSecrecy.additiveOTP`.
- `Papers/arxiv_2507_14853/FLHHE.lean` — `SimpAvg` aggregation (`w_global = (1 / K) ∑ w_k`),
  range preservation (`[-B, B]`), `K`-independent quantization and CKKS approximation error bounds,
  exact HHE–plaintext equivalence, semi-honest client-view sharpness (`K = 2` exact recovery vs.
  `K ≥ 3` infinite peer fiber), `clients(λ) * rounds(λ)` multi-round `WordLoRINDCPA` server
  privacy, and general communication-cost scaling bounds.
- `Papers/arxiv_2507_14853/Witnesses.lean` — unconditional non-degenerate intended-domain
  witnesses inhabiting all custom structures (`demoHEScheme`, `demoSKEScheme`, `demoHHEScheme` on
  `Fin 4 → ℝ` with `K = 3`), Rubato `q = 257, Δ = 16` transciphering, `K = 3` client-view
  non-identifiability, and Table 4 communication totals.

## Upstream Declarations Reused

- `CslibFrontier.Crypto.Computational.Homomorphic.Basic`:
  `Cslib.Crypto.Homomorphic.Scheme`, `Cslib.Crypto.Homomorphic.Scheme.Correct`
- `CslibFrontier.Crypto.Computational.Encryption.{Basic,Bitwise,Hybrid,KEMFromPKE,LoRCPA.FromSingle,PublicKeyCPA}`:
  `WordINDCPA`, `WordINDCPAOracle`, `WordLoRINDCPA`, `DEMOneTimeKeyWordINDCPA`, `KEMINDCPA`,
  `encryptKeyEncaps`, `hybridEncrypt`, `bitwiseEncrypt`, `otpWordEncrypt`,
  `WordINDCPA.kemINDCPA_encryptKeyEncaps`, `KEMINDCPA.hybrid_indcpaOn`,
  `WordINDCPA.wordLoRINDCPA`, `WordINDCPA.wordINDCPAOracle`, `INDCPA.wordINDCPA_bitwiseEncrypt`,
  `demOneTimeWordINDCPA_otpWordEncrypt`
- `CslibFrontier.Crypto.Protocols.PerfectSecrecy.ShannonCiphers` and
  `Cslib.Crypto.Protocols.PerfectSecrecy.{Defs,Encryption}`:
  `EncScheme`, `EncScheme.PerfectlySecret`, `additiveOTP`, `additiveOTP_ciphertextDist_eq_uniform`,
  `additiveOTP_perfectlySecret`

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2507_14853.*`) | Role |
| :--- | :--- | :--- |
| §3.2 Def. (Homomorphic Encryption, L132–140) | `BitHEScheme`, `HEScheme`, `HEScheme.Correct`, `HEScheme.ofBitScheme_freshCorrect` | Direct formalization + upstream `CslibFrontier` bridge |
| §3.3 Def. (Hybrid Homomorphic Encryption, L146–168) | `SKEScheme`, `HHEScheme`, `HHEScheme.encrypt`, `HHEScheme.decomp_encrypt_decrypt_eq`, `HHEScheme.eval_correct` | Direct formalization + end-to-end correctness |
| §3.3 / §4.2 Word-level HHE security (L155–161, L221–237) | `hheWordEncrypt`, `hheWordEncrypt_wordINDCPA`, `hheWordEncrypt_wordINDCPAOracle`, `hheWordEncrypt_wordLoRINDCPA`, `hheWordEncrypt_of_bitHE_wordINDCPA`, `hheWordEncrypt_otp_wordLoRINDCPA` | Computational IND-CPA and multi-client LoR-IND-CPA security |
| §3.4 Rubato quantization & masking (L185–208) | `quantizeInt`, `quantizeMod`, `centeredLift`, `rubatoSymEnc`, `rubatoSymDec`, `quantize_dequantize_error_le`, `rubato_no_wraparound_of_abs_le`, `rubato_homomorphic_transcipher`, `rubato_end_to_end_error_le` | Exact modular cancellation, no-wraparound, and `≤ 1 / (2Δ)` bound |
| §3.4 Ideal keystream secrecy (L182, L188) | `rubatoIdealCipher`, `rubatoIdealCipher_ciphertextDist_eq_uniform`, `rubatoIdealCipher_perfectlySecret` | Perfect secrecy over `Fin n → ZMod q` via `additiveOTP` |
| §5 `SimpAvg` & exact/approx accuracy (L248–252, L287, L365) | `simpAvg`, `simpAvg_const`, `simpAvg_perm`, `simpAvg_abs_le`, `quantizedSimpAvg_error_le`, `approxFLHHE_error_le`, `rubato_flhhe_exact_transcipher_error_le`, `flhhe_exact_eq_simpAvg` | `K`-independent error bounds and exact HHE–plaintext equivalence |
| §4.2 Threat Model (i) client view (L236) | `clientView_two_clients_recovery`, `clientView_three_or_more_ambiguous`, `clientView_three_or_more_infinite` | Sharp threshold: `K = 2` recovery vs. `K ≥ 3` infinite fiber |
| §4.2 Threat Model (ii)–(iii) server view (L236) | `flhhe_server_privacy_wordLoRINDCPA` | Multi-client, multi-round `WordLoRINDCPA` privacy |
| §6 Communication cost model & Table 4 (L360, L481–571) | `CommProfile`, `totalCommCost`, `totalCommCost_lt_of_upload_lt`, `commCost_hhe_over_he_ratio_bounds`, `witness_commCost_table4` | Strict upload savings and factor-of-2 total-cost bound |
| Non-vacuity witnesses | `witness_flhhe_exact_eq_simpAvg`, `witness_rubato_flhhe_error`, `witness_clientView_three_clients_infinite`, `witness_commCost_table4` | Unconditional non-degenerate intended-domain witnesses |

## Formalization Notes

- **Scope clarification:** `arXiv:2507.14853` presents no numbered theorems or formal proofs; its
  mathematical content consists of the §3.2–3.3 `HE`/`HHE` definitions, the §3.4 Rubato/RtF
  transciphering formulas, the §4.2 semi-honest privacy requirements, the §5 `SimpAvg` aggregation
  formula, and the §6 communication scaling analysis. Every theorem proved here formalizes the
  corresponding mathematical property implied by those definitions and protocol specifications.
- **Client-count threshold for Requirement (i) (§4.2, `main.tex:236`):** Under `SimpAvg`
  (`w_global = (1 / K) ∑ w_k`), a semi-honest client holding `w 0` and `w_global` uniquely
  recovers the peer's exact weight vector `w 1 = 2 * w_global - w 0` whenever `K = 2`
  (`clientView_two_clients_recovery`). Non-identifiability of individual peer models from the
  aggregate requires `K ≥ 3`, which matches the 3-client experimental setup in §6 (`main.tex:278`)
  and yields an infinite affine fiber of consistent peer profiles (`clientView_three_or_more_infinite`).
- **Modular wraparound guard for Rubato quantization (§3.4, `main.tex:185`):** Exact recovery of
  `⌊Δ · m⌉` from its residue modulo `q` requires `2 * |⌊Δ · m⌉| < q`, ensured by the explicit
  hypothesis `2 * Δ * B + 1 < q` whenever `|m i| ≤ B` (`rubato_no_wraparound_of_abs_le`).
