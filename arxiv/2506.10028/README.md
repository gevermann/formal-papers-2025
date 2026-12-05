# Secure Data Access in Cloud Environments Using Quantum Cryptography (`arXiv:2506.10028`)

## Source & Attribution

- **Title**: *Secure Data Access in Cloud Environments Using Quantum Cryptography*
- **Author(s)**: S. Vasavi Venkata Lakshmi, Ziaul Haque Choudhury
- **Copyright**: Copyright © 2025 S. Vasavi Venkata Lakshmi, Ziaul Haque Choudhury (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.10028 (`arXiv:2506.10028`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes in Lean 4 (`v4.36.0`) the mathematical protocol definitions, equations, worked examples, and theoretical security, efficiency, and error-tolerance claims in S. Vasavi Venkata Lakshmi and Ziaul Haque Choudhury, *Secure Data Access in Cloud Environments Using Quantum Cryptography* (`arXiv:2506.10028`). All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2506_10028`, built on canonical carriers from `Mathlib`, `Cslib`, and `CslibFrontier`.

## Modules

| Module | Source sections | Contents |
| :--- | :--- | :--- |
| `Papers.arxiv_2506_10028.OneTimePad` | §3.2, §3.10–3.11, §4.4, §4.5 Table | XOR and modular-addition OTP (`cloudOTP`, `modularOTP`), Equation (3), 4-bit worked example, Shannon perfect secrecy, key-length and key-uniformity criteria, and Equations (1)–(2) two-time pad leakage (`twoTimePad`) |
| `Papers.arxiv_2506_10028.QuantumFoundations` | §3.1, §3.3–3.4, §3.8, §4.2 | BB84 bases and states in `EuclideanSpace ℂ Bool`, projective POVMs and Born-rule transition laws, Pauli `Z`/`X` uncertainty relation, Wootters–Zurek and BB84 apparatus no-cloning, and Bell/CHSH inequality violation |
| `Papers.arxiv_2506_10028.BB84Protocol` | §3.4, §3.8–3.9, §4.2–4.3, §4.5 Table | Public basis sifting, exact `50%` theoretical sifting efficiency, 8-photon Table 2 verification, intercept–resend eavesdropping (`25%` QBER, `1 - (3/4)^m → 1`), and rigorous `11%` Shor–Preskill QBER threshold (`11/100 < Q_crit < 1/9`) |
| `Papers.arxiv_2506_10028.CloudSecurity` | §3.5–3.11 | End-to-end composed BB84 + OTP cloud scheme (`cloudQKDOTP`), uniform pushforward of sifted keys into `BitVec l`, unconditional perfect secrecy, noiseless round-trip decryption, and Table 2 joint witness |
| `Papers.arxiv_2506_10028` | All | Re-export umbrella module |

## Main Results

- **One-Time Pad Correctness, Secrecy & Four Criteria (§3.2, §3.10–3.11, §4.4)**:
  - `Papers.arxiv_2506_10028.cloudOTP_decrypt_encrypt`, `cloudOTP_dec_enc`, `cloudOTP_worked_example`: Equation (3) encryption/decryption round-trip and exact check `1101 ⊕ 1010 = 0111`, `0111 ⊕ 1010 = 1101`.
  - `Papers.arxiv_2506_10028.cloudOTP_ciphertextDist_eq_uniform`, `cloudOTP_perfectlySecret`, `modularOTP_perfectlySecret`: unconditional Shannon perfect secrecy for bitwise XOR and modular-addition OTPs.
  - `Papers.arxiv_2506_10028.perfectlySecret_key_length_ge`: Criterion 1 (`m ≤ k` for any perfectly secret `EncScheme (BitVec m) (BitVec k) C`).
  - `Papers.arxiv_2506_10028.xorEncScheme_perfectlySecret_iff_uniform`: Criterion 2 (`xorEncScheme gen` is perfectly secret iff `gen = uniformOfFintype (BitVec l)`).
  - `Papers.arxiv_2506_10028.twoTimePad_xor_cancel`, `twoTimePad_ciphertextDist_apply`, `twoTimePad_support_xor_eq`, `not_perfectlySecret_twoTimePad`: Criterion 3 and Equations (1)–(2) (`c₁ ⊕ c₂ = p₁ ⊕ p₂` and failure of perfect secrecy for all `l ≥ 1`).
- **Quantum Mechanics of BB84 (§3.1, §3.3–3.4, §3.8)**:
  - `Papers.arxiv_2506_10028.bb84State_inner_norm_sq_diff`, `bb84POVM_measure_same`, `bb84POVM_measure_diff`: mutual unbiasedness of rectilinear and diagonal bases, deterministic matched-basis recovery (`PMF.pure x`), and uniform mismatched-basis outcomes (`uniformOfFintype Bool`).
  - `Papers.arxiv_2506_10028.pauliZ_sq_add_pauliX_sq_le_one`, `bb84_uncertainty_variance_sum`, `bb84_no_simultaneous_eigenstate`: Bloch-sphere bound `⟨Z⟩² + ⟨X⟩² ≤ 1` and variance uncertainty `Var(Z) + Var(X) ≥ 1`.
  - `Papers.arxiv_2506_10028.noCloning_linearMap`, `noCloning_matrix`, `noCloning_kraus`, `not_exists_unitary_clone_bb84_apparatus`: general Wootters–Zurek no-cloning recalls plus impossibility of cloning the four BB84 states even with an arbitrary finite-dimensional ancilla apparatus.
  - `Papers.arxiv_2506_10028.chsh_classical_value`, `chsh_quantum_value`, `chsh_bell_violation`: Bell/CHSH inequality separation (`3/4 < cos²(π/8)`).
- **BB84 Sifting, Table 2, Eavesdropping & 11% QBER Threshold (§3.8–3.9, §4.2–4.5)**:
  - `Papers.arxiv_2506_10028.expectedSiftedLength_eq`, `siftingEfficiency_eq_half`: exact expected sifted key length `N / 2` and `50%` theoretical efficiency for all `N > 0`.
  - `Papers.arxiv_2506_10028.table2_matched_count`, `table2_bob_outcomes_positive_prob`, `table2_sifted_key`: verification of the 8-photon Table 2 example (5 matched photons yielding `[1, 1, 0, 1, 0]`).
  - `Papers.arxiv_2506_10028.interceptResend_qber_eq_quarter`, `tendsto_eavesdropDetectProb`, `eavesdropDetectProb_ge_mitm_benchmark`, `eavesdropDetectProb_ge_eavesdrop_benchmark`: exact `25%` sifted QBER under intercept–resend and detection probability `1 - (3/4)^m → 1` (`≥ 98.7%` for `m ≥ 16`, `≥ 99.5%` for `m ≥ 19`).
  - `Papers.arxiv_2506_10028.shorPreskillKeyRate_pos_of_le_eleven_percent`, `shorPreskillKeyRate_at_quarter_neg`, `existsUnique_shorPreskill_threshold`: positive Shor–Preskill key rate `1 - 2 h₂(Q) > 0` for all `Q ∈ [0, 11/100]`, negative rate at `Q = 1/4`, and unique zero `Q_crit ∈ (11/100, 1/9)`.
- **End-to-End Composed Cloud Protocol (§3.5–3.11)**:
  - `Papers.arxiv_2506_10028.siftedKeyBitVec_distribution_uniform`, `cloudQKDOTP_eq_cloudOTP`, `cloudQKDOTP_perfectlySecret`, `cloudQKDOTP_noiseless_roundtrip`, `cloudQKDOTP_table2_end_to_end_witness`: exact uniformity of sifted `BitVec l` keys from uniform raw bits, perfect secrecy and round-trip decryption of the composed BB84 + OTP scheme, and an unconditional non-degenerate Table 2 witness.

## Upstream Reuse

This formalization builds directly on verified declarations from `Mathlib`, `Cslib`, and `CslibFrontier`:

- `Cslib.Crypto.Protocols.PerfectSecrecy.{otp, otp_ciphertextDist_eq_uniform, otp_perfectlySecret, EncScheme.perfectlySecret_keySpace_ge, EncScheme.perfectlySecret_iff_ciphertextIndist}` (`Cslib.Crypto.Protocols.PerfectSecrecy.OneTimePad`)
- `Cslib.Crypto.Protocols.PerfectSecrecy.{additiveOTP, additiveOTP_perfectlySecret}` (`CslibFrontier.Crypto.Protocols.PerfectSecrecy.ShannonCiphers`)
- `Cslib.Probability.PMF.{uniformOfFintype, uniformOfFintype_map_equiv, uniformOfFintype_map_apply, uniformOfFintype_map_comp}` (`Cslib.Probability.PMF`, `CslibFrontier.Probability.PMF.Map`, `CslibFrontier.Probability.Uniform`)
- `Cslib.Quantum.{ket, POVM, POVM.ofObservable, POVM.basis, pauliX, pauliZ, Gate.hadamardMatrix}` (`CslibFrontier.Foundations.Quantum.{POVM, Pauli}`, `CslibFrontier.Computability.Circuit.Quantum.Basic`)
- `Cslib.Quantum.{not_exists_linearMap_clone, not_exists_matrix_clone, inner_eq_zero_or_exists_smul_of_unitary_clone_apparatus, not_exists_kraus_clone}` (`CslibFrontier.Foundations.Quantum.NoCloning`, `CslibFrontier.Foundations.Quantum.DensityMatrix.NoCloning`)
- `Cslib.PCP.TwoProverGame.{chsh, value_chsh, quantumValue_chsh, value_chsh_lt_quantumValue_chsh}` (`CslibFrontier.Computability.PCP.TwoProverGame.Tsirelson`)
- `Cslib.BitString.equivBitVec` (`CslibFrontier.Foundations.Data.BitString.BitVec`)
- `Real.{binEntropy, binEntropy_continuous, binEntropy_strictMonoOn}` (`Mathlib.Analysis.SpecialFunctions.BinaryEntropy`)

## Formalization Notes

- **Scope of the source paper (`paper.md`, `arXiv:2506.10028`)**: The paper presents an applied cloud data-access architecture combining BB84 QKD with XOR one-time-pad encryption, pairing mathematical protocol definitions, equations (1)–(3), worked examples (Table 2 and §3.10–3.11), and theoretical security/efficiency/QBER metrics (§3.1–3.4, §3.8–3.11, §4.4–4.5) with empirical simulation measurements (millisecond encryption/decryption timings, user-count scalability benchmarks, and fiber/satellite distance ranges in §4.5–4.6). All mathematical specifications, equations, worked examples, and theoretical claims are formally proved here; empirical runtime and hardware-distance measurements are outside the scope of mathematical proof.
- **"Quantum One-Time Pad (QOTP)" terminology (§3.2, §3.10–3.11, `paper.md:53-83`, `paper.md:164-184`)**: Throughout the paper, "QOTP" denotes classical bitwise XOR encryption `C = M ⊕ K_final` (and modular addition, `paper.md:65`) using a classical key established via QKD, rather than Pauli-operator encryption `X^a Z^b ρ (X^a Z^b)†` of quantum states. Accordingly, `cloudOTP` and `modularOTP` formalize the paper's actual bitwise XOR and modular-addition schemes via `Cslib.Crypto.Protocols.PerfectSecrecy.{otp, additiveOTP}`.
- **BB84 basis/angle conventions (§3.3, §3.8, `paper.md:95`, `paper.md:136-156`)**: The formalization follows Table 2 and §3.8 (`paper.md:136-156`), assigning rectilinear (`+`) `0 ↦ |0⟩` (`0°`, horizontal), `1 ↦ |1⟩` (`90°`, vertical) and diagonal (`×`) `0 ↦ |+⟩` (`45°`), `1 ↦ |-⟩` (`135°`), resolving the omitted `45°` clause at `paper.md:95` and the swapped `|`/`-` ASCII glyphs at `paper.md:136`.
- **Bell/CHSH inequality phrasing (§3.1, `paper.md:86`)**: In entanglement-based QKD, undisturbed maximally entangled EPR states violate the classical CHSH bound (`3/4 < cos²(π/8)`, proved in `chsh_bell_violation`), whereas eavesdropping measurement disturbs entanglement and reduces observed correlations toward or below the classical bound; this clarifies the compressed prose wording at `paper.md:86`.
