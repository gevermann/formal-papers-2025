# Cost-aware LLM-based Online Dataset Annotation (`arXiv:2505.15101v1`)

Lean 4 formalization of the mathematical definitions, lemmas, propositions, algorithms, and statistical invariants in *Cost-aware LLM-based Online Dataset Annotation* (`arXiv:2505.15101v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

**Paper**: Eray Can Elumar, Cem Tekin, and Osman Yagan, *"Cost-aware LLM-based Online Dataset Annotation"*, `arXiv:2505.15101v1` (NeurIPS 2025).

None.

## Source & Attribution

- **Title**: *Cost-aware LLM-based Online Dataset Annotation*
- **Author(s)**: Eray Can Elumar, Cem Tekin, Osman Yagan
- **Copyright**: Copyright © 2025 Eray Can Elumar, Cem Tekin, Osman Yagan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.15101 (`arXiv:2505.15101v1`); In The Thirty-ninth Annual Conference on Neural Information Processing Systems, 2025. URL https://openreview.net/forum?id=3AdTRYA2uJ
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized declarations live inside `namespace Papers.arxiv_2505_15101` and depend exclusively on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, megatheorems, or conditional conjecture hypotheses. Empirical benchmark evaluations and plots on external datasets and language models (Section 4 and Appendices D–H on MMLU, IMDB Movie Reviews, and AG News) are non-deductive experimental studies outside the scope of formal proof; all mathematical propositions, lemmas, and algorithmic/statistical formulations in the paper and appendices are formalized.

## Module Structure

- `Papers/arxiv_2505_15101/MajorityVoting.lean` — Section 2 (`prob_state`), Lemma 1 (`lemma:subset_conf`), and Appendix A (`proof:subset_conf`):
  - Weighted majority voting (`totalWeight`, `voteWeight`, `IsWeightedMajorityWinner`, `IsStrictWeightedMajorityWinner`, `weightedMajorityVote`), strict-half majority sufficiency (`isStrictWeightedMajorityWinner_of_gt_half`), and singleton (`weightedMajorityVote_singleton`) and asymmetric-pair (`weightedMajorityVote_pair`) voting behavior.
  - Subset joint correctness probabilities (`subsetJointProb`, `sum_subsetJointProb_eq_one`), subset confidence (`subsetConfidence`), and coordinatewise monotonicity (`subsetConfidence_mono`).
  - Exact Bernoulli weighted-sum identity (`prob_weightedCorrectSum_gt_half_eq_subsetConfidence`) and probabilistic lower bounds on weighted majority-vote accuracy (`subsetConfidence_le_prob_isStrictWeightedMajorityWinner`, `subsetConfidence_le_prob_weightedMajorityVote`).
  - Practical Beta cumulative distribution approximation (`betaCdfConfidenceApprox`, `betaCdfConfidenceApprox_eq_one_sub_cdf`, `betaCdfConfidenceApprox_eq_measureReal_Ioi`).

- `Papers/arxiv_2505_15101/BetaEstimation.lean` — Section 3 (`sec:alg`) and Appendix B (`append:beta_updates`, Proposition `app:prop_method_moments`):
  - Finite-sample Beta log-likelihood (`betaLogLikelihood`, `betaLogLikelihood_eq_sum_log_betaPDFReal`), partial derivatives of `log B(α, β)` via `Real.digamma` (`hasDerivAt_log_beta_left`, `hasDerivAt_log_beta_right`), and coupled maximum-likelihood score equations (`hasDerivAt_betaLogLikelihood_alpha`, `hasDerivAt_betaLogLikelihood_beta`, `betaLogLikelihood_score_eq_zero_of_isLocalMax`).
  - Method-of-moments Beta shape parameter estimation (`ProbabilityTheory.finsetSampleMean`, `sampleVariance`, `momPrecision`, `momAlpha`, `momBeta`), exact Beta expectation and variance (`beta_mean_eq`, `beta_variance_eq`), unique positive moment-matching solution (`prop_method_moments`), population parameter recovery (`prop_method_moments_population`), and finite-sample feasibility (`finsetSampleMean_mem_Ioo`, `sampleVariance_pos_and_lt`, `prop_method_moments_of_samples`).
  - Two-component Bayesian Beta-mixture posterior estimator (`betaMixturePosterior`, `betaMixtureDenom_pos`, `betaMixturePosterior_mem_Icc`) and its exact measure-theoretic Bayes / Radon–Nikodym set-integral identity (`integral_betaMixturePosterior_eq_joint`).

- `Papers/arxiv_2505_15101/OnlineBandit.lean` — Section 2, Section 3 (`sec:alg`, Algorithm `alg: CaMVo`), and Appendix C (`append:baseline`, Algorithm `alg:baseline`):
  - LinUCB ridge confidence estimator, radius, and clipped lower confidence bound (`linUCBInitMatrix`, `linUCBUpdateMatrix`, `linUCBUpdateVec`, `linUCBMean`, `linUCBRadius`, `linUCBRawLCB`, `linUCBClippedLCB`), positive-definiteness invariants (`posDef_linUCBInitMatrix`, `posDef_linUCBUpdateMatrix`, `posDef_inv_of_posDef`), and ridge normal equations (`linUCBMean_eq_inner_ridgeSolution`).
  - Logarithmic Laplace smoothing (`laplaceRegularizedLCB`), strict `(0, 1)` interiority (`laplaceRegularizedLCB_mem_Ioo`), zero-pull uniform prior mean (`laplaceRegularizedLCB_zero_pulls`), and shrinkage toward `1 / 2` (`abs_laplaceRegularizedLCB_sub_le`).
  - Cost-minimizing subset selection oracle (`subsetQueryCost`, `IsFeasibleSubset`, `selectOptimalSubset`), full-ensemble fallback (`selectOptimalSubset_eq_univ_of_empty`), optimality (`selectOptimalSubset_spec`), cost/cardinality bounds (`selectOptimalSubset_cost_le_univ`, `selectOptimalSubset_card_ge_kMin`), and end-to-end probabilistic accuracy guarantee (`selectOptimalSubset_prob_correct_ge_delta`).
  - Online transitions and invariants of the full-ensemble Baseline voter (`BaselineTracker`, `baselineStep`, `baselineRun_empAccuracy_mem_Icc`) and CaMVo (`CaMVoTracker`, `camvoSelectedSubset`, `camvoSelectedSubset_guarantees`, `camvoStep`, `camvoOnlineRound`, `camvoStep_singleton_unchanged`, `camvoRun_designMatrix_posDef`, `camvoRun_empAccuracy_mem_Icc`).

- `Papers/arxiv_2505_15101/CorrelatedExtension.lean` — Appendix G (`append:exp_correlation`, Algorithms `alg:append_corr_estimator` and `alg:append_sample_correlated`) and Appendix H (`append:exp_sensitivity`, Algorithm `alg:synthetic_generation`):
  - Univariate Welford online statistics (`WelfordAccumulator`, `welfordStep`, `welfordRun`) and exact sample mean and centered sum-of-squares / unbiased sample variance identities (`welfordRun_mean_eq`, `welfordRun_m2_eq`, `welfordRun_stdDev_sq`).
  - Multivariate online correlation estimator (`OnlineCorrelationEstimator`, `onlineCorrInit`, `onlineCorrUpdate`) and preservation of symmetry, unit diagonal, and `[-1, 1]` bounds (`onlineCorrUpdate_isSymm`, `onlineCorrUpdate_diag_one`, `onlineCorrUpdate_entries_mem_Icc`).
  - Spectral positive-semidefinite eigenvalue clamping (`spectralPSDProjection`, `posSemidef_spectralPSDProjection`, `spectralPSDProjection_eq_self_of_posSemidef`).
  - Gaussian copula binary thresholding (`stdNormalCDF`, `copulaBinaryOutcome`), probability integral transform marginal preservation (`prob_stdNormalCDF_lt_eq`, `multivariate_copula_marginal_prob`, `hasLaw_copulaBinaryOutcome`), and Monte Carlo subset confidence (`monteCarloSubsetConfidence`, `integral_monteCarloSampleIndicator_eq_subsetConfidence`).
  - Synthetic context-dependent correlated Gaussian latent scores and canonical equicorrelated matrices (`syntheticLatentScore`, `syntheticBinaryReward`, `prob_quantile_lt_stdNormal_eq`, `hasLaw_and_moments_syntheticLatentScore`, `Matrix.equicorr`, `posSemidef_equicorr_iff`, `posSemidef_equicorr_of_mem_Icc`, `posDef_equicorr_fin`).

- `Papers/arxiv_2505_15101.lean` — Umbrella module re-exporting all submodules.
