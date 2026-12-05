# Formalization of `arXiv:2509.04265`

Lean 4 formalization of *Reinforcement-Learning-Guided Data-Driven Estimation of Spectral Properties of Stochastic Koopman Semigroups* by Yuanchao Xu, Jing Liu, Weiping Ding, Zhongwei Shen, and Isao Ishikawa (`arXiv:2509.04265`).

## Formalization Notes

Formalization notes for *Reinforcement-Learning-Guided Data-Driven Estimation of Spectral Properties of Stochastic Koopman Semigroups* by Yuanchao Xu, Jing Liu, Weiping Ding, Zhongwei Shen, and Isao Ishikawa (`arXiv:2509.04265`).

### Note

None. All compiled definitions, lemmas, propositions, and theorems in `main.tex` and `supplementary.tex` hold as stated under the standing hypotheses of the paper.

## Source & Attribution

- **Title**: *Reinforcement-Learning-Guided Data-Driven Estimation of Spectral Properties of Stochastic Koopman Semigroups*
- **Author(s)**: Yuanchao Xu, Jing Liu, Weiping Ding, Zhongwei Shen, Isao Ishikawa
- **Copyright**: Copyright © 2026 Yuanchao Xu, Jing Liu, Weiping Ding, Zhongwei Shen, Isao Ishikawa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.04265 (`arXiv:2509.04265`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: All mathematical results in the main text and supplementary appendix (`main.tex` and `supplementary.tex`) are formalized:
  - Strongly continuous stochastic Koopman semigroups, generator domain density and closedness, spectral-mapping propagation of generator eigenfunctions (`\mathcal{A}\phi = \lambda\phi \implies \mathcal{K}^t\phi = e^{t\lambda}\phi`), the second-order Kolmogorov generator, and Stochastic Dynamic Mode Decomposition (SDMD) Gram, cross-generator, regularized Gram, and consistency-loss constructions (Section 2).
  - Reinforced SDMD state and reward constructions—grid-cell action indexing, sliding-window state updates, empirical spectral-consistency residual, complex bias-variance decomposition, kernel-density exploration reward, Bandit incremental sample averaging, DQN temporal-difference target, soft Polyak target update, and Huber loss properties, and PPO generalized advantage estimation and clipped surrogate bounds (Section 3 and Appendices A.1, A.3, A.4).
  - Analytical dynamical-system properties of the three Section 4 stochastic benchmark systems: the 2D double-well potential system, the damped stochastic Duffing oscillator (including Hamiltonian energy dissipation), and the stochastic FitzHugh–Nagumo model (cubic nullcline fold points, unique equilibrium localization, and diagonal Kolmogorov generator).
  - Error-propagation and regret analysis: Bandit-SDMD conditional `O(\log T)` and unconditional `+\delta T \Delta_{\max}` regret bounds, worst-case `\Theta(T)` regret under separation failure, Neumann-series resolvent invertibility, Bellman target estimation error, linear value-function estimation error, and asymptotic performance bounds for DQN-SDMD and PPO-SDMD (Section 5 and Appendices A.2, A.5, B.1–B.5).
- **Experimental plots**: The empirical GPU training curves, heatmaps, and wall-clock runtimes reported in Section 4 figures are numerical simulation outputs rather than mathematical statements; the underlying SDE models, parameters, equilibria, energy dissipation laws, and Kolmogorov generators are formalized in `BenchmarkSystems.lean`.

## Module Map

| Module | Paper Section(s) | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2509_04265.lean`](Papers/arxiv_2509_04265/) | All | Top-level umbrella importing all modules below |
| [`StochasticKoopman.lean`](Papers/arxiv_2509_04265/StochasticKoopman.lean) | Sec. 2.1–2.2 (`ass:str_cont_semigroup_K`, `rem:spectral_mapping_eigenfunctions`) | `StochasticKoopmanSemigroup`, `dense_generatorDomain`, `isClosed_generator`, `semigroup_apply_of_generator_eigenfunction`, `kolmogorovGenerator`, `sdmdGramMatrix`, `sdmdRegGramMatrix_posDef`, `sdmdKoopmanMatrix`, `koopmanConsistencyLoss` |
| [`ReinforcedSDMD.lean`](Papers/arxiv_2509_04265/ReinforcedSDMD.lean) | Sec. 3, Eq. (`eq:reward`), (`eq:clip_actor`), App. A.1, A.3, A.4 | `gridCellEquiv`, `slideWindow`, `spectralConsistencyResidual`, `complex_sq_error_eq_bias_sq_add_variance`, `kdeEstimate`, `reinforcedSDMDReward`, `banditSampleAvgIter_eq_mean`, `huberLoss`, `abs_huberLoss_sub_le`, `gaeAdvantage_one_eq`, `ppoSurrogateTerm` |
| [`BanditRegret.lean`](Papers/arxiv_2509_04265/BanditRegret.lean) | Sec. 5.1 (`ass:sdmd_precision`, `thm:sublinear_regret`), App. A.2, B.1 | `RewardEstimationPrecision`, `RewardSeparationCondition`, `greedy_suboptimalityGap_eq_zero`, `banditSDMD_conditional_regret_log_bound`, `tendsto_banditSDMD_regret_div_top`, `banditSDMD_unconditional_regret_bound`, `exists_linear_regret_when_separation_fails` |
| [`BenchmarkSystems.lean`](Papers/arxiv_2509_04265/BenchmarkSystems.lean) | Sec. 4.1–4.3 | `doubleWellPotential_eq_zero_iff`, `doubleWellDrift_eq_zero_iff`, `doubleWell_kolmogorovGenerator`, `duffingDrift_eq_zero_iff_default`, `duffingEnergy_dissipation`, `duffing_kolmogorovGenerator`, `fhnNullcline_fold_iff`, `existsUnique_fhn_equilibrium_default`, `fhn_equilibrium_default_bounds`, `fhn_kolmogorovGenerator` |
| [`ApproximateRLBounds.lean`](Papers/arxiv_2509_04265/ApproximateRLBounds.lean) | Sec. 5.2–5.3 (`ass:sdmd_error`, `ass:linear_q`, `thm:convergence_dqn`, `ass:linear_v`, `thm:convergence_ppo`), App. A.5, B.2–B.5 | `UniformSDMDError`, `invOneSubSmul`, `norm_invOneSubSmul_le`, `bellmanTarget_estimation_error`, `dqnSDMD_performance_bound`, `sdmd_value_estimation_error`, `approxPolicyIteration_limsup_bound`, `ppoSDMD_performance_bound`, `exists_nondegenerate_sdmd_mdp_witness` |
