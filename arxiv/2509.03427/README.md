# Federated Learning: An approach with Hybrid Homomorphic Encryption (`arXiv:2509.03427`)

Lean 4 formalization of the mathematical, algorithmic, and cryptographic foundations of
**Federated Learning: An approach with Hybrid Homomorphic Encryption** (`arXiv:2509.03427v1`),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Federated Learning: An approach with Hybrid Homomorphic Encryption*
- **Author(s)**: Pedro Correia, Ivan Silva, Ivone Amorim, Eva Maia, Isabel Praça
- **Copyright**: Copyright © 2025 Pedro Correia, Ivan Silva, Ivone Amorim, Eva Maia, Isabel Praça (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.03427 (`arXiv:2509.03427v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical formulas, algorithms, parameter constraints, and
cryptographic threat-model claims in `arXiv:2509.03427v1` (`main.tex`, Sections 2.1, 4.1–4.2, 5,
6.2, and 6.3). The empirical MNIST convolutional neural network experiments, Flower/TenSEAL/C++
runtime measurements, and Google Colab benchmark plots (Section 6.1 and empirical tables in
Section 6.3) are experimental measurements rather than mathematical theorems and are outside the
scope of formal proof.

## Modules

- [`Papers/arxiv_2509_03427.lean`](Papers/arxiv_2509_03427/): top-level umbrella re-exporting all
  modules below inside `namespace Papers.arxiv_2509_03427`.
- [`Papers/arxiv_2509_03427/Quantization.lean`](Papers/arxiv_2509_03427/Quantization.lean): FedAvg Eq. (1), deferred
  division, range preservation, perturbation stability, symmetric clipping and `int8` scale
  quantization/dequantization with error bounds, centered modular decoding in `ZMod q`, exact
  no-overflow bounds for `q = 2^16 + 1 = 65537` and Table 1 (`K = 4`, `n_k = 63`, `α = 5`), chunk
  splitting/reassembly, linear HESD chunk-runtime scaling, and HHE vs. FHE communication bounds.
- [`Papers/arxiv_2509_03427/Protocol.lean`](Papers/arxiv_2509_03427/Protocol.lean): `HHEFedAvgScheme` interface and
  canonical bridges to `Cslib.Crypto.{KEM, Cipher, PKE}` (`toServerKeyKEM`, `toKeyKEM`,
  `toChunkCipher`, `toHybridPKE := toServerKeyKEM.hybrid toChunkCipher`), Algorithms 1–3
  (`alg1ChunkBasedHESD`, `alg2EncryptWeights`, `alg3DecryptAndDequantize`), dropout-resilient
  server aggregation (`serverAggregate`, `activeSubset_round_correct`), and end-to-end quantized
  FedAvg correctness and error bounds (`endToEnd_hheFedAvg_exact_quantized`,
  `endToEnd_hheFedAvg_error_bound`, `endToEnd_chosenConfig_error_bound`).
- [`Papers/arxiv_2509_03427/Security.lean`](Papers/arxiv_2509_03427/Security.lean): Section 4.2 threat-model security
  reductions (`SP.1` single-client, asymptotic IND-CPA, and `K`-client hybrid-argument
  transmission confidentiality; `SP.2` honest-but-curious server aggregation confidentiality and
  simulation-based privacy; `SP.3` confidentiality of aggregated encrypted weights) together with
  constructive advantage-`1` confidentiality breaks when a single client is malicious
  (`maliciousClient_break_advantage_eq_one`) or the server obtains `HE_sk` via collusion or a
  malicious TPA (`colludingServer_break_advantage_eq_one`).
- [`Papers/arxiv_2509_03427/Instantiation.lean`](Papers/arxiv_2509_03427/Instantiation.lean): concrete cryptographic
  instantiation `paillierStreamHHE` pairing an `L`-slot additive stream cipher over `ZMod q`
  (proved unconditionally correct and perfectly one-time secret on chunks of length `≤ L`) with
  `Cslib.Crypto.paillierEncrypt` / `paillierDecrypt` over `ZMod q` (valid at the paper's exact
  Fermat prime modulus `q = 65537`), plus unconditional non-degenerate joint-hypothesis witnesses
  for the headline theorems (`nonvacuity_chosenConfig_endToEnd`, `nonvacuity_maliciousClient_break`,
  `nonvacuity_colludingServer_break`).

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2509_03427` |
| :--- | :--- |
| Section 2.1, Eq. (1) (`main.tex:119-123`) | `fedAvg`, `fedAvg_eq_div_sum`, `fedAvg_mem_Icc`, `abs_fedAvg_sub_le` |
| Section 4.1, 5-phase workflow & dropouts (`main.tex:193-228`) | `HHEFedAvgScheme`, `HHEFedAvgScheme.clientTrainUpload`, `HHEFedAvgScheme.activeSubset_round_correct` |
| Section 4.2, SP.1 transmission confidentiality (`main.tex:243, 246`) | `HHEFedAvgScheme.sp1_transmission_advantage_le`, `sp1_transmission_advantage_le_two_mul`, `sp1_external_eavesdropper_advantage_le`, `sp1_asymptotic_indcpa`, `sp1_multiClient_advantage_le` |
| Section 4.2, SP.2 aggregation confidentiality (`main.tex:243, 247`) | `HHEFedAvgScheme.sp2_singleClient_during_aggregation_le`, `sp2_server_aggregation_confidentiality_le`, `sp2_simulation_privacy_le` |
| Section 4.2, SP.3 aggregated-model confidentiality (`main.tex:243, 247`) | `HHEFedAvgScheme.sp3_aggregated_weights_confidentiality_le` |
| Section 4.2, malicious-client & collusion/TPA breaks (`main.tex:241, 247`) | `HHEFedAvgScheme.maliciousClient_recovers_exact_chunks`, `maliciousClient_break_advantage_eq_one`, `colludingServer_break_advantage_eq_one` |
| Section 5, Algorithm 1: Chunk-Based HESD (`main.tex:286-306`) | `HHEFedAvgScheme.alg1ChunkBasedHESD`, `HHEFedAvgScheme.alg1ChunkBasedHESD_correct` |
| Section 5, server weighted aggregation (`main.tex:282`) | `HHEFedAvgScheme.serverAggregate`, `HHEFedAvgScheme.serverAggregate_correct` |
| Section 5, quantization & Algorithm 2: Quantize and Encrypt Local Model Weights (`main.tex:311-351`) | `clip`, `scaleFactor`, `quantize`, `quantize_eight_mem_int8`, `splitChunks`, `HHEFedAvgScheme.alg2EncryptWeights` |
| Section 5–6, Algorithm 3: Decrypt and Dequantize Global Weights (`main.tex:363-404`) | `centeredDecode`, `centeredDecode_odd_intCast`, `dequantize`, `HHEFedAvgScheme.alg3DecryptAndDequantize`, `endToEnd_hheFedAvg_exact_quantized`, `endToEnd_hheFedAvg_error_bound` |
| Section 6.2 & Table 1 (`main.tex:419-447`) | `pastaModulus`, `pastaModulus_prime`, `centeredDecode_weightedSum_eq`, `signed_int8_aggregation_no_overflow`, `chosenConfig_no_overflow`, `HHEFedAvgScheme.endToEnd_chosenConfig_error_bound` |
| Section 6.3, communication & HESD scaling (`main.tex:473, 545-546`) | `length_splitChunks`, `hesdTotalTime`, `sum_chunk_hesdTime`, `hesdTotalTime_le_linear`, `hhe_upload_lt_fhe_upload`, `hhe_total_comm_gt_half_fhe` |

## Upstream Libraries Used

- `CslibFrontier.Crypto.Computational.Encryption.{Scheme, Cipher, KEM, KEMDEM, Hybrid}`:
  `Cslib.Crypto.PKE`, `Cslib.Crypto.Cipher`, `Cslib.Crypto.KEM`, `Cslib.Crypto.KEM.hybrid`,
  `Cslib.Crypto.KEM.hybrid_correct`, `Cslib.Crypto.KEM.advantage_hybrid_le`,
  `Cslib.Crypto.KEM.advantage_hybrid_le_two_mul`, and
  `Cslib.Crypto.Encryption.KEMINDCPA.hybrid_indcpa`.
- `CslibFrontier.Crypto.Game.{Experiment, Hybrid}`: `Cslib.Crypto.Experiment`,
  `Cslib.Crypto.Experiment.advantage`, `Cslib.Crypto.distAdvantage`, and
  `Cslib.Crypto.Game.advantage_hybrid_le_sum`.
- `CslibFrontier.Crypto.Computational.Paillier.{Algebra, Finite}`: `Cslib.Crypto.paillierEncrypt`,
  `Cslib.Crypto.paillierDecrypt`, `Cslib.Crypto.paillierDecrypt_of_mem_support`,
  `Cslib.Crypto.paillierDecrypt_oneAddPowHom_mul`, `Cslib.Crypto.Paillier.oneAddPowHom`,
  `Cslib.Crypto.Paillier.powSelfHom`, and `Cslib.Crypto.Paillier.bijective_coprod`.
- `CslibFrontier.Languages.Probabilistic.{Basic, Traverse}`: `Cslib.ProbComp`,
  `Cslib.ProbComp.mem_support_mapM_iff`, and `Cslib.ProbComp.eval_mapM_splice`.

## Formalization Notes

Two minor statement discrepancies in `main.tex` (`arXiv:2509.03427v1`) were observed and resolved
with explicit compiling counterexample and repair theorems under standard Lean axioms:

1. **Quantization scale factor in Section 5 prose vs. Algorithms 2–3 (`main.tex:316` vs.
   `main.tex:311, 337, 396`)**: The displayed prose formula at `main.tex:316` writes
   $\mathrm{quantized\_x} = \mathrm{round}(x \cdot 2^{b-1} / \alpha)$ for $b = 8$ while stating
   that quantized values lie in $[-2^{b-1}, 2^{b-1} - 1] = [-128, 127]$. At the upper clipping
   endpoint $x = \alpha > 0$, this evaluates to $2^{b-1} = 128 > 127$, exceeding the signed
   `int8` range (`Papers.arxiv_2509_03427.proseQuantize_overflows_int8` and
   `Papers.arxiv_2509_03427.proseQuantize_eight_five_eq_128`). Algorithms 2 and 3
   (`main.tex:337, 396`) use the repaired scale factor $(2^{8-1} - 1) / \alpha = 127 / \alpha$,
   which maps $[-\alpha, \alpha]$ into $[-127, 127] \subseteq [-128, 127]$
   (`Papers.arxiv_2509_03427.quantize_eight_mem_int8`) with worst-case error $\alpha / 254$
   (`Papers.arxiv_2509_03427.abs_dequantize_quantize_eight_sub_le`).
2. **Parameter-constraint exponent notation and signed half-modulus bound (`main.tex:420-421` vs.
   Algorithm 3 `main.tex:387-388` and Table 1 `main.tex:425-447`)**: Section 6.2 writes
   $2^8 \times 2^{x_1} \times 2^{x_2} < 2^{16} + 1$ and $2^{x_1 + x_2} \le 2^8$ while describing
   $x_1$ as the number of batches per client and $x_2$ as the number of training clients. Under
   that literal reading, Table 1's chosen configuration ($63$ batches, $4$ training clients) gives
   $2^{63+4} = 2^{67} > 2^8$
   (`Papers.arxiv_2509_03427.literal_exponent_constraint_fails_chosenConfig`); interpreting
   $x_1, x_2$ as bit-widths so that $B \cdot K \le 2^{x_1 + x_2} \le 2^8 = 256$ matches Table 1
   ($63 \times 4 = 252 \le 256$). Moreover, because Algorithm 3 uses centered decoding
   (`if x > q // 2 then x - q`) over $q = 65537$, unsigned sums above $\lfloor q/2 \rfloor = 32768$
   wrap to negative integers — e.g., $256 \times 255 = 65280 < 65537$ decodes to $-257$
   (`Papers.arxiv_2509_03427.unsigned_max_wraps_centeredDecode`). Because Algorithm 2 produces
   signed weights with $|\tilde{w}^k_j| \le 127 \le 2^7$, the true half-modulus bound
   $|\sum_k n_k \tilde{w}^k_j| \le 2^7 \cdot 2^8 = 32768 = \lfloor q / 2 \rfloor$ holds whenever
   $\sum_k n_k \le 2^8$ (`Papers.arxiv_2509_03427.signed_int8_aggregation_no_overflow`,
   `Papers.arxiv_2509_03427.chosenConfig_no_overflow`).
