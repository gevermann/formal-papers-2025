module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Bogdanov, Rohit Chatterjee, Yunqi
   Li, Prashant Nalini Vasudevan, "Decoding Balanced Linear Codes With Preprocessing",
   arXiv:2510.14347, https://arxiv.org/abs/2510.14347. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14347.Defs
public import Papers.arxiv_2510_14347.Distributions
public import Papers.arxiv_2510_14347.Decision
public import Papers.arxiv_2510_14347.Search
public import Papers.arxiv_2510_14347.SearchAlgorithm
public import Papers.arxiv_2510_14347.LowerBounds
public import Papers.arxiv_2510_14347.DistributionOptimality
public import Papers.arxiv_2510_14347.UpstreamBridges

/-!
# Decoding Balanced Linear Codes With Preprocessing

Lean 4 formalization of Bogdanov, Chatterjee, Li, and Vasudevan, *Decoding Balanced Linear Codes
With Preprocessing* (`arXiv:2510.14347`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Module overview

* `Papers.arxiv_2510_14347.Defs`: Section 2 (`pre.tex`) linear-code carriers (`codeOfMatrix`,
  `dualCodeOfMatrix`, `dualMinDist`), `β`-balanced codes (`IsBalancedCode`), promise problems
  (`IsNCPInstance`, `IsBNCPInstance`, `IsDBNCPInstance`), unique nearest-codeword decoding
  (`existsUnique_close_codeword`, `isNearestMessage_iff_hammingNorm_le`), random linear code
  balance bounds (`bd_code_ineq`, `randomCode_not_isBalanced_prob_lt`), and preprocessing /
  distinguisher models (`PreprocessingAlgo`, `ThresholdDistinguisher`, `IntervalDistinguisher`).
* `Papers.arxiv_2510_14347.Distributions`: Section 3.1 (`algo.tex`) dual-code sampling
  distributions `distD` and `distDC` and their Fourier expansions (`fourierCoeff_distD`,
  `fourierCoeff_distDC_eq_div`).
* `Papers.arxiv_2510_14347.Decision`: Section 3.1 (`algo.tex`) decision preprocessing algorithm
  (`bound_exp_dec_close`, `bound_exp_dec_separated`, `con_dec`, `dec_adv_prob_ge`, and
  Proposition 3.1 `dec_alg_correct`).
* `Papers.arxiv_2510_14347.Search`: Section 3.2 (`algo.tex`) Welch blocklength bounds
  (`welch_blocklength_ge_of_isBalancedCode`, `blocklength_ge_64_of_n_ge_12`) and Fourier-gap bounds
  for `D_C` (`bound_exp_sea_pos`, `bound_exp_sea_neg`, `bound_exp_sea_pos_of_sharp_tail`,
  `bound_exp_sea_neg_of_sharp_tail`, `ellAlg_sharp_tail_dominance`,
  `bound_exp_sea_pos_small_m`, `bound_exp_sea_neg_small_m`).
* `Papers.arxiv_2510_14347.SearchAlgorithm`: Section 3.2 (`algo.tex`) empirical Fourier
  concentration (`con_sea`), universal search advice (`sea_adv_prob`), Theorem 3.2 (`sea_alg`,
  `sea_alg_nearestMessage`), the polynomial-time search corollary
  (`polynomial_time_search_corollary`), and Proposition 3.9 (`search_to_decision`).
* `Papers.arxiv_2510_14347.LowerBounds`: Sections 4.1–4.2 (`imposs.tex`) lower bounds against
  threshold distinguishers (Theorem 4.1 `thresholdDistinguisher_not_decidesCorrectly`), random
  linear code impossibility (Corollary 4.2 `randomCode_dualMinDist_le_prob_le`,
  `randomCode_thresholdDistinguisher_fail_prob_le`), polynomial simulation of `k`-interval
  distinguishers (`exists_thresholdDistinguisher_simulating_interval`), and `k`-interval lower
  bounds (Theorem 4.3 `intervalDistinguisher_not_decidesCorrectly`).
* `Papers.arxiv_2510_14347.DistributionOptimality`: Section 4.3 (`imposs.tex`) Poisson-moment
  optimality of the dual test distribution (Lemma 4.4 `exists_isBalancedVec_fourierHat_ge`).
* `Papers.arxiv_2510_14347.UpstreamBridges`: 1-to-1 equivalences connecting `IsNearestMessage`
  and `IsBalancedCode` to `Cslib.BitString.nearestMessages` and `Cslib.BitString.IsSmallBias`.
-/

public section

namespace Papers.arxiv_2510_14347

end Papers.arxiv_2510_14347
