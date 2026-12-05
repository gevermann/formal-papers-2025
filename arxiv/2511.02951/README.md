# List Decoding and New Bicycle Code Constructions for Quantum LDPC Codes

Lean 4 formalization of Sheida Rabeti and Hessam Mahdavifar,
*List Decoding and New Bicycle Code Constructions for Quantum LDPC Codes*,
`arXiv:2511.02951v1` (2025).

## Source & Attribution

- **Title**: *List Decoding and New Bicycle Code Constructions for Quantum LDPC Codes*
- **Author(s)**: Sheida Rabeti, Hessam Mahdavifar
- **Copyright**: Copyright © 2025 Sheida Rabeti, Hessam Mahdavifar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.02951 (`arXiv:2511.02951v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, propositions, lemmas, structural algorithmic specifications, and
concrete Table I Univariate Bicycle (UB) code parameters in `arXiv:2511.02951v1` are formalized and
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Empirical Monte
Carlo frame-error-rate simulation curves in Section V (Figures 2–7) are numerical experiments rather
than mathematical theorems; the analytical quantities from Section V (the $1.4|V_c|$ row bound for
extended parity-check matrices in Section V.B and the depolarizing-to-$X$ noise probability relation
$p = 2q/3$ in Section V.C) are formalized and proved.

## Section-to-Module Mapping

| Paper Section / Result | Module | Main Lean Declarations |
|:--- |:--- |:--- |
| **Section II.A**: Quantum Stabilizer Subspace Eq. (1) & Pauli Strings | [`StabilizerCSS.lean`](Papers/arxiv_2511_02951/StabilizerCSS.lean) | `stabilizerSubspace`, `mem_stabilizerSubspace_iff`, `pauliXString`, `pauliZString`, `pauliXString_commute_pauliZString_iff` |
| **Section II.A**: CSS Parity-Check Matrix, Orthogonality, Dimension & Distance | [`StabilizerCSS.lean`](Papers/arxiv_2511_02951/StabilizerCSS.lean) | `cssParityCheckMatrix`, `IsCSSPair`, `isCSSPair_iff_generatedBy_right_le_checkedBy`, `isCSSPair_zmod2_iff_pauli_commute`, `cssDim`, `cssDim_eq_finrank_quotient_of_isCSSPair`, `cssDim_add_ranks_of_isCSSPair`, `cssMinDistanceX`, `cssMinDistanceZ`, `cssMinDistance` |
| **Section II.B**: Tanner Graphs & Belief Propagation Message Passing Eqs. (2)–(3) | [`TannerSubtree.lean`](Papers/arxiv_2511_02951/TannerSubtree.lean) | `tannerGraph`, `checkNeighbors`, `varNeighbors`, `IsCheckRegular`, `channelLLR`, `bpCheckToVar`, `bpVarToCheck`, `bpPosteriorLLR`, `bpHardDecision`, `SatisfiesSyndrome` |
| **Section II.C**: Circulant Polynomial Algebra, Generalized Bicycle Codes Eq. (4) & **Proposition 1** | [`StabilizerCSS.lean`](Papers/arxiv_2511_02951/StabilizerCSS.lean) | `cyclicPermMatrix`, `polyCirculant`, `rank_polyCirculant`, `gbHX`, `gbHZ`, `gbHX_mul_transpose_gbHZ`, `isCSSPair_gbHX_gbHZ_of_commute`, `isCSSPair_polyCirculant_gbHX_gbHZ`, `gbGcdPoly`, `rank_gbHX_polyCirculant`, `rank_gbHZ_polyCirculant`, `gbDim_eq_two_mul_natDegree_gcd`, `gbDim_circulant_eq_two_mul_natDegree_gcd` |
| **Section III.A**: Redundant Subtree Parity-Check Extension Eq. (5) & **Lemma 2** (`\label{lem:subtree-size}`, Eqs. (6)–(7)) | [`TannerSubtree.lean`](Papers/arxiv_2511_02951/TannerSubtree.lean) | `subtreeSubmatrix`, `extendedParityCheck`, `extendedSyndrome`, `satisfiesSyndrome_extendedParityCheck_iff`, `checkedBy_extendedParityCheck`, `generatedBy_extendedParityCheck`, `rank_extendedParityCheck`, `IsCheckSubtree`, `coveredVars`, `card_coveredVars_of_isCheckSubtree`, `subtree_size_bound_nat`, `subtree_size_bound_real`, `subtree_size_bound_gb_weight_six`, `extendedParityCheck_rows_bound_gb_weight_six`, `subtree_size_bound_of_acyclic_incidence`, `IsMaximalCheckSubtree` |
| **Section III.B & V.B**: **Algorithm 1**, **Algorithm 2**, Remarks 1–2 & Frequency-Weighted Scoring (FWS) | [`TannerSubtree.lean`](Papers/arxiv_2511_02951/TannerSubtree.lean) | `mbbpCandidateList`, `candidateFreq`, `fwsScore`, `fwsScore_pos_iff_mem`, `fwsScore_le_of_freq_le`, `fwsScore_lt_of_hammingNorm_lt`, `fwsDecision`, `fwsDecision_mem`, `fwsScore_le_fwsScore_fwsDecision`, `mbbpDecode`, `mbbpDecode_satisfiesSyndrome`, `ReachesStoppingThreshold` |
| **Section IV**: **Proposition 3** Frobenius Identity (`\label{lem:Frobenius}`, Eq. (8)) & Weight Preservation | [`UnivariateBicycle.lean`](Papers/arxiv_2511_02951/UnivariateBicycle.lean) | `frobenius_sum_pow_prime_pow`, `frobenius_fin_sum_pow`, `binary_poly_eq_sum_support_X_pow`, `frobenius_binary_poly_pow`, `polyHammingWeight`, `support_pow_two_pow_zmod2`, `polyHammingWeight_pow_two_pow`, `hammingNorm_row_circulant`, `hammingNorm_row_transpose_circulant`, `isCheckRegular_gbHX_circulant`, `isCheckRegular_gbHZ_circulant` |
| **Section IV**: Univariate Bicycle (UB) Codes, Dimension Theorem & **Algorithm 3** Search-Space Reduction | [`UnivariateBicycle.lean`](Papers/arxiv_2511_02951/UnivariateBicycle.lean) | `ubPolyB`, `ubPolyBMod`, `ubMatrixA`, `ubMatrixB`, `polyCirculant_ubPolyBMod`, `ubMatrixB_eq_pow`, `ubHX`, `ubHZ`, `isCSSPair_ubHX_ubHZ`, `natDegree_gbGcdPoly_ub`, `ubDim_eq_two_mul_natDegree_gcd`, `ubDim_indep_of_exponent`, `ubDim_of_monic_dvd_X_pow_sub_one`, `ubSearchFilter`, `ubSearchFilter_iff_one_lt_natDegree_gcd`, `ubSearchCandidateCount_eq_choose`, `gbSearchCandidateCount_eq_sq` |
| **Section IV (Table I `\label{tab:poly-params}`) & Section V.C**: Concrete UB Code Verifications & Depolarizing-to-$X$ Noise Probability | [`UnivariateBicycle.lean`](Papers/arxiv_2511_02951/UnivariateBicycle.lean) | `table1Poly132`, `ubDim_table1_132_8`, `table1Poly140`, `ubDim_table1_140_16`, `table1Poly180w8k12`, `ubDim_table1_180_12`, `table1Poly180w8k14`, `ubDim_table1_180_14`, `table1Poly180w6k16`, `ubDim_table1_180_16`, `depolarizingToXErrorProb`, `depolarizingToXErrorProb_mem_Ioo` |
