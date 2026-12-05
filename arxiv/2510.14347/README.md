# Decoding Balanced Linear Codes With Preprocessing

Lean 4 formalization of *Decoding Balanced Linear Codes With Preprocessing* (`arXiv:2510.14347v1`) by Andrej Bogdanov, Rohit Chatterjee, Yunqi Li, and Prashant Nalini Vasudevan, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Decoding Balanced Linear Codes With Preprocessing*
- **Author(s)**: Andrej Bogdanov, Rohit Chatterjee, Yunqi Li, Prashant Nalini Vasudevan
- **Copyright**: Copyright © 2025 Andrej Bogdanov, Rohit Chatterjee, Yunqi Li, Prashant Nalini Vasudevan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.14347v1 (`arXiv:2510.14347v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Module Map

All paper-specific definitions, constructions, intermediate lemmas, and main results are formalized in `namespace Papers.arxiv_2510_14347` and exported through `Papers/arxiv_2510_14347.lean`:

- **`Papers/arxiv_2510_14347/Defs.lean`** (`pre.tex`, `algo.tex`, `imposs.tex`):
  - Canonical binary linear codes (`codeOfMatrix`, `dualCodeOfMatrix`, `dualMinDist`) built on `TauCeti.InformationTheory.Coding.LinearCodes` and `TauCeti.InformationTheory.Coding.MinimumDistance.Basic`.
  - `β`-balanced vectors and codes (`IsBalancedVec`, `IsBalancedCode`), promise problems (`IsNCPInstance`, `IsBNCPInstance`, `IsDBNCPInstance`), unique close-codeword / nearest-message equivalence (`existsUnique_close_codeword`, `existsUnique_close_message`, `IsNearestMessage`, `isNearestMessage_iff_hammingNorm_le`), and random code balance bounds (`uniformVec_not_isBalanced_prob_le`, `bd_code_ineq`, `randomCode_not_isBalanced_prob_lt`).
  - Preprocessing algorithm interface (`PreprocessingAlgo`) and parity-correlation distinguishers (`ThresholdDistinguisher`, `IntervalDistinguisher`).
- **`Papers/arxiv_2510_14347/Distributions.lean`** (`algo.tex:246-260`):
  - `ℓ`-fold XOR distribution `distD m ℓ` on `𝔽₂^m`, dual-conditioned distribution `distDC C ℓ` (`D_C`), exact Fourier formulas (`fourierCoeff_distD`, `fourierCoeff_distDC_eq_div`), and the preprocessing algorithm instantiations (`decideAlgo`, `searchAlgo`).
- **`Papers/arxiv_2510_14347/Decision.lean`** (`algo.tex:9-12, 246-352`):
  - Fourier separation (`bound_exp_dec_close`, `bound_exp_dec_separated`), universal decision advice via Hoeffding concentration (`dec_adv_prob_ge`, `dec_advice_size_bound`, `exists_good_decide_advice`), and **Proposition 3.1** (`dec_alg_correct` and `dec_alg_correct_ge_seven`).
- **`Papers/arxiv_2510_14347/Search.lean`** (`algo.tex:514-567`):
  - Welch-type blocklength bound (`welch_blocklength_ge_of_isBalancedCode`, `blocklength_ge_64_of_n_ge_12`) and Fourier-gap bounds for single-bit flips under `D_C` (`bound_exp_sea_pos`, `bound_exp_sea_neg`, `bound_exp_sea_pos_of_sharp_tail`, `bound_exp_sea_neg_of_sharp_tail`, `ellSea_tail_dominance_of_range`, `ellAlg_sharp_tail_dominance`, `bound_exp_sea_pos_small_m`, `bound_exp_sea_neg_small_m`).
- **`Papers/arxiv_2510_14347/SearchAlgorithm.lean`** (`algo.tex:14-24, 570-641, 829-852`):
  - Empirical Fourier concentration (`con_sea`), universal search advice (`sea_adv_prob_of_gap`, `sea_adv_prob`, `ceil_search_samples_le`), **Theorem 3.2** (`sea_alg`, `sea_alg_nearestMessage`), **Corollary 3.3** (`polynomial_time_search_corollary`, polynomial-time search), and **Proposition 3.9** (`search_to_decision`, search-to-decision reduction via column puncturing).
- **`Papers/arxiv_2510_14347/LowerBounds.lean`** (`imposs.tex:8-178`):
  - **Theorem 4.1** (`thresholdDistinguisher_not_decidesCorrectly`, using `Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one` from `CslibFrontier.Probability.Chernoff`), **Corollary 4.2** (`randomCode_dualMinDist_le_prob_le`, `randomCode_thresholdDistinguisher_fail_prob_le`), **Corollary 4.3** (`intervalDistinguisher_not_decidesCorrectly`), and **Lemma 4.4** (`exists_thresholdDistinguisher_simulating_interval`, the `k`-interval simulation lemma).
- **`Papers/arxiv_2510_14347/DistributionOptimality.lean`** (`imposs.tex:216-299`):
  - **Lemma 4.5** (`exists_isBalancedVec_fourierHat_ge`), proving optimality of the dual test distribution via randomized `t`-tuple XORs with Poisson count `d ~ Po(r)` (`TauCeti.Probability.Distributions.Poisson.Basic`) and the sub-Gaussian Poisson lower-tail bound in `PaperLib.Probability.Concentration.PoissonTail`.
- **`Papers/arxiv_2510_14347/UpstreamBridges.lean`**:
  - Bridges `IsNearestMessage` to `Cslib.BitString.nearestMessages` (`isNearestMessage_iff_mem_cslib_nearestMessages`) and `IsFullRank C ∧ IsBalancedCode β (codeOfMatrix C)` to `Cslib.BitString.IsSmallBias` (`isSmallBias_rowSample_iff_isFullRank_and_isBalancedCode`).

Shared textbook Poisson concentration bounds (`PaperLib.ProbabilityTheory.poissonMeasure_real_sub_le_neg_le_exp_sq` and companions) are formalized in `PaperLib.Probability.Concentration.PoissonTail`.

## Formalization Notes

Three boundary conditions in intermediate lemmas of `arXiv:2510.14347v1` are clarified with explicit counterexamples on standard Lean axioms alongside full proofs of the intended results and all downstream theorems:

1. **Lemma 3.4 (`lem:bound_exp_dec`, `algo.tex:261-263`)**: In the `β`-separated case, setting `ℓ = 2⌈n / log₂(1/β)⌉` yields `(2^n - 1)β^ℓ / (1 + (2^n - 1)β^ℓ) < 1` and `2^n β^ℓ ≤ 2^{-n}`, so `E_{h ~ D_C}[(-1)^{⟨h, w⟩}] ≤ 2^{-n}` (`Papers.arxiv_2510_14347.bound_exp_dec_separated`), with strict `2^n β^ℓ < 2^{-n}` whenever `n / log₂(1/β) ∉ ℕ` (`Papers.arxiv_2510_14347.two_pow_mul_pow_ellDec_lt_of_not_int`). When `n / log₂(1/β)` is an integer and every `v ∈ C` makes `w + v` have positive bias `β`, equality `= 2^{-n}` can occur (`Papers.arxiv_2510_14347.bound_exp_dec_literal_strict_counterexample`, at `m = 64, n = 3, β = 1/8, η = 1/16, ℓ = 2`, paired with non-vacuity witness `Papers.arxiv_2510_14347.exists_nontrivial_dbncp_witness_ge_seven`). For `n ≥ 7`, `(1 - 2η)^ℓ ≥ (2/3)^ℓ ≥ 5 · 2^{-n}` still separates the expectations cleanly (`Papers.arxiv_2510_14347.dec_adv_prob_ge`), and Proposition 3.1 (`Papers.arxiv_2510_14347.dec_alg_correct`) holds unconditionally for all `n ∈ ℕ` by taking `max n 7` in the sample-size schedule.
2. **Lemma 3.6 (`lem:bound_exp_sea`, `algo.tex:514-524`)**: The proof of Lemma 3.6 (`algo.tex:542-546`) notes that the off-codeword sum `(2^n - 1)(β + 2η + 2/m)^ℓ` is dominated by `(ℓ / (2m))(1 - 4η)^ℓ` *"for all sufficiently large `n`"*, whereas the lemma statement omits this condition. At `n = 2, m = 96, β = η = 1/12` (`ℓ = 2`), `Papers.arxiv_2510_14347.bound_exp_sea_ell_two_counterexample` exhibits a valid `BNCP_{1/12, 1/12}` instance whose Fourier gap is `1/196 < (2/96)(1 - 4/12)^2 = 1/108` (paired with non-vacuity witness `Papers.arxiv_2510_14347.exists_nontrivial_bncp_search_witness`). Making the tail-dominance condition explicit gives `Papers.arxiv_2510_14347.bound_exp_sea_pos` and `Papers.arxiv_2510_14347.bound_exp_sea_neg` (discharged on `64 ≤ m ≤ 6n` by `Papers.arxiv_2510_14347.ellSea_tail_dominance_of_range`), while combining the sharp difference-of-powers estimate on `m ≥ 64` (`Papers.arxiv_2510_14347.ellAlg_sharp_tail_dominance`) with the Welch blocklength bound (`Papers.arxiv_2510_14347.blocklength_ge_64_of_n_ge_12`) and small-blocklength analysis (`Papers.arxiv_2510_14347.bound_exp_sea_pos_small_m`, `Papers.arxiv_2510_14347.bound_exp_sea_neg_small_m`) proves Theorem 3.2 (`Papers.arxiv_2510_14347.sea_alg`) unconditionally for all `0 < n` and `0 < m` with `1/m ≤ β, η < 1/8`.
3. **Lemma 4.5 (`lem:imp_mmt`, `imposs.tex:224-228`)**: When `m` is odd and `0 < β m < 1`, the interval `[(1 - β)m / 2, (1 + β)m / 2]` contains no integers so no `β`-balanced vector exists in `𝔽₂^m`, whereas `c ln(2/β) ln(1/γ) / (β^2 η) < m` holds for every constant `c > 0` as `γ → 1⁻` (`Papers.arxiv_2510_14347.lem_imp_mmt_without_beta_m_ge_one_counterexample`, at `m = 9, β = 1/18, η = 2/9`, paired with non-vacuity witness `Papers.arxiv_2510_14347.exists_lem_imp_mmt_witness`). Adding the natural non-emptiness condition `1 ≤ β m` (satisfied whenever a nonzero `β`-balanced codeword exists) and sign-symmetrizing `D` so odd Poisson moments vanish yields `Papers.arxiv_2510_14347.exists_isBalancedVec_fourierHat_ge` across the full regime `0 < γ ≤ 1`.
