# SONNI: Secure Oblivious Neural Network Inference (`arXiv:2504.18974`)

Lean 4 formalization of *SONNI: Secure Oblivious Neural Network Inference* by Luke Sperling and
Sandeep S. Kulkarni (`arXiv:2504.18974`). All definitions, algorithms, protocol properties,
security theorems, non-degenerate witnesses, and quantitative bounds are formalized and verified
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *SONNI: Secure Oblivious Neural Network Inference*
- **Author(s)**: Luke Sperling, Sandeep S. Kulkarni
- **Copyright**: Copyright © 2025 Luke Sperling, Sandeep S. Kulkarni (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.18974 (`arXiv:2504.18974`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalized Results

All declarations live in `namespace Papers.arxiv_2504_18974` and are exported through
`Papers/arxiv_2504_18974.lean`.

| Paper item (`main.tex`) | Module | Lean declaration(s) |
| :--- | :--- | :--- |
| Section 2 (`sec:background`, L165–190): batched FHE slot vectors, rotation, multikey FHE | `Defs.lean` | `padClientVector`, `rotateSlots`, `leftRotateSlots_example`, `MultikeyFHE`, `linearMultikeyFHE` |
| Section 3 (`sec:atk`, L193–233): baseline ONNI and Silver Platter attack | `Defs.lean` | `standardONNIDecrypt`, `silverPlatterCiphertext`, `silverPlatter_recovers_model`, `silverPlatter_mul_one_recovers_model` |
| Section 4.1 (`sec:problemstatement`, L281–287): Liveness, Secure with Abort, Oblivious Inference | `Protocol.lean` | `sonniExecute_liveness_exact`, `sonniExecuteApprox_liveness`, `sonniExecute_abort_of_hash_ne`, `multiplicativeMask_perfectlyHiding`, `obliviousInference_bound` |
| Algorithm 1 (`alg:overview`, L355–406): SONNI protocol & Section 4.3.2 uniform quantization (`L495`) | `Defs.lean`, `Protocol.lean` | `UniformQuantizer`, `UniformQuantizer.quantizeScalar_eq_of_noise_lt`, `sonniExecute`, `sonniExecuteApprox` |
| Algorithm 2 (`alg:shuffle`, L421–458): Ciphertext shuffle correctness & uniformity | `Shuffle.lean` | `shuffleStep`, `ciphertextShuffle`, `shufflePerm`, `strictMono_val_le_add`, `ciphertextShuffle_eq_permuteSlots`, `ciphertextShuffle_zero_on_indices`, `ciphertextShuffle_recovers_clientData`, `ciphertextShuffle_unsorted_clobbers`, `shuffleCheckSubset_uniform` |
| Theorem 1 combinatorial core (`theorem:silverplatter`, L521): single-round hypergeometric law & adaptive optimality | `Combinatorics.lean` | `oneRoundSuccessProb`, `prob_disjoint_uniformCheckSubset`, `oneRoundSuccessProb_eq_hypergeometricWeight`, `second_slot_ratio_lt`, `oneRoundSuccessProb_le_pow`, `oneRoundSuccessProb_lt_pow`, `multiRound_fixed_le_pow`, `adaptiveSmugglingGame_succProbability_le`, `singleSlotStrategy_succProbability_eq` |
| Theorem 1 (`theorem:silverplatter`, L516–522): Silver Platter upper bound `(d / (d + m)) ^ k + ε₁ + ε₂` | `Security.lean` | `silverPlatterGame`, `silverPlatterHashCollisionGame`, `silverPlatter_security_bound`, `silverPlatter_security_bound_of_perRound_closeTo`, `silverPlatter_witness_nondegenerate` |
| Theorem 2 (L525–534): Client privacy upper bound `ε₁ + ε₂` against colluding provider and server | `Security.lean` | `clientStealingGame`, `clientPrivacy_stealing_bound`, `clientPrivacy_stealing_of_closeTo`, `clientDistinguishGame`, `clientPrivacy_distinguish_bound`, `clientPrivacy_witness_nondegenerate` |
| Abstract (L80) & Section 4.4 (L537–576): Quantitative bounds (`N = 1024, m = 2, k = 16384, 32768`) & Table 1 (`tab:probs`) | `Quantitative.lean` | `batching_reduction_1024_2`, `silverPlatter_16384_bounds`, `silverPlatter_32768_bounds`, `table1_m4_k10_exact`, `table1_m4_k128_exact`, `table1_m4_k256_exact`, `table1_m4_k512_exact`, `table1_m4_k512_discrepancy` |

## Upstream Libraries Used

- **Cslib**: `Cslib.Probability.PMF.uniformOfFintype`, `Cslib.Probability.PMF.uniformOfFintype_map_equiv`.
- **CslibFrontier**: `Cslib.Crypto.Game`, `Cslib.Crypto.Game.succProbability`, `Cslib.Crypto.Game.advantage`, `Cslib.Crypto.Game.advantage_triangle`, `Cslib.Crypto.Game.advantage_bind_le`, `Cslib.Crypto.Game.coe_succProbability_le_add_of_advantage_le`, `Cslib.Crypto.Game.advantage_bind_le_of_closeTo`, `Cslib.Probability.CloseTo`, `Cslib.Probability.PMF.bind_apply_le_add_on_support`, `Cslib.Probability.PMF.bind_apply_le_on_support`, `Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal`, `Cslib.Probability.PMF.uniformOfFintype_map_add_left`.
- **TauCeti**: `TauCeti.Probability.hypergeometricWeight`, `TauCeti.Probability.hypergeometricWeight_of_le`.
- **Mathlib**: `Equiv.Perm`, `Fin.addCases`, `Finset.orderEmbOfFin`, `Finset.powersetCard`, `PMF`, `ZMod`, `round`, and binomial identities.

## Formalization Notes

- **Table 1 (`tab:probs`, `main.tex:541-565`, `arXiv:2504.18974`) single-round probability values**:
  Section 4.4 (`main.tex:572`) evaluates the probability of stealing `k` parameters in a single
  round from a 1024-slot ciphertext with `m` verification slots and `d = 1024 - m` client slots.
  Under uniform selection of `m` verification slots without replacement, the exact single-round
  undetected probability is
  `oneRoundSuccessProb (1024 - m) m k = C(1024 - k, m) / C(1024, m)`
  (`Papers.arxiv_2504_18974.prob_disjoint_uniformCheckSubset` and
  `Papers.arxiv_2504_18974.choose_sub_div_choose_eq`). For `m = 4`, the exact rational values
  are proved in `Papers.arxiv_2504_18974.table1_m4_k10_exact` (`≈ 0.9615` vs. `0.952`),
  `Papers.arxiv_2504_18974.table1_m4_k128_exact` (`≈ 0.5857` vs. `0.513`),
  `Papers.arxiv_2504_18974.table1_m4_k256_exact` (`≈ 0.3158` vs. `0.237`), and
  `Papers.arxiv_2504_18974.table1_m4_k512_exact` (`43265 / 696322 ≈ 0.06213` vs. `0.0311`,
  proved strictly distinct in `Papers.arxiv_2504_18974.table1_m4_k512_discrepancy`). The printed
  entries in Table 1 appear to include an extra factor of `(1024 - k) / 1024`. By contrast, the
  Abstract (`main.tex:80`) and Section 4.4 (`main.tex:574`) multi-round bounds for `N = 1024,
  m = 2` (`1.51 × 10⁻²⁸` for `k = 32768`, `1.23 × 10⁻¹⁴` for `k = 16384`, and `< 0.2%` batching
  reduction) match the exact values (`silverPlatter_32768_bounds`, `silverPlatter_16384_bounds`,
  `batching_reduction_1024_2`).
- **Algorithm 2 (`alg:shuffle`, `main.tex:438-453`, `arXiv:2504.18974`) indexing and sorting**:
  We formalize the sampling loop over `m` distinct indices in `Fin (d + m)` (the standard half-open
  interpretation of `0..m` and `random(0, d + m)` matching the `m` zero-padded trailing slots
  `d, ..., d + m - 1`) and use right cyclic shifts by `d + i - index` matching line 449 (while also
  verifying the Section 2.1 left-shift example `Rotate([1,2,3,4], 1) = [2,3,4,1]` in
  `Papers.arxiv_2504_18974.leftRotateSlots_example`). Moreover,
  `Papers.arxiv_2504_18974.ciphertextShuffle_unsorted_clobbers` confirms that `indices.sort()`
  (`main.tex:445`) is mathematically essential to prevent later iterations from overwriting
  previously cleared verification slots.
- **Theorem 1 (`theorem:silverplatter`, `main.tex:516-522`) and Theorem 2 (`main.tex:525-534`)**:
  Both theorems are stated with concrete game-based reductions in `Cslib.Crypto.Game` where `ε₁`
  bounds the FHE ciphertext indistinguishability advantage and `ε₂` bounds the hash-collision
  probability (Theorem 1) or hash-breaking probability (Theorem 2). In Theorem 1, the hypothesis
  `htamper` formalizes the paper's condition that tampering a checked verification slot changes its
  quantized masked check vector (so passing the hash check requires a genuine hash collision).
  Concrete non-degenerate witnesses over `ZMod 7` (`d = 4, m = 2`) and `ZMod 5` (`X = Fin 2 →
  ZMod 5`) are proved in `silverPlatter_witness_nondegenerate` and
  `clientPrivacy_witness_nondegenerate`.
