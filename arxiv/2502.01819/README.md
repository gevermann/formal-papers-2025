# Score as Action: Fine-Tuning Diffusion Generative Models by Continuous-time Reinforcement Learning (`arXiv:2502.01819v1`)

Formalization in Lean 4 of Hanyang Zhao, Haoxian Chen, Ji Zhang, David D. Yao, and Wenpin Tang,
*Score as Action: Fine-Tuning Diffusion Generative Models by Continuous-time Reinforcement
Learning* (`arXiv:2502.01819v1`; source file `CRL4DM_arxiv.tex`).

## Formalization Notes

The notes below record a statement discrepancy identified in the compiled LaTeX source
`CRL4DM_arxiv.tex` (`arXiv:2502.01819v1`) during Lean 4
formalization, together with its compiling counterexample and amended statements.

### 1. Terminal-Marginal KL Divergence vs. Path-Space Girsanov Energy (Section 3.3, Theorem 3.1, and Appendix B.1)

- **Source location and statement (`CRL4DM_arxiv.tex`, lines 462–469 and 1018–1030, `arXiv:2502.01819v1`)**:
  In Section 3.3, Theorem 3.1 (lines 462–469) writes an exact
  equality between the terminal-marginal Kullback–Leibler divergence of the time-reversed processes
  at time $T$ and the expected path-space quadratic score-difference integral:
  $$\mathrm{KL}\left(p^\theta(T, \cdot, c) \,\|\, p^{\theta_{\mathrm{pre}}}(T, \cdot, c)\right)
  = \mathbb{E}\int_0^T \frac{g^2(T - t)}{2}
  \left\|\mu^\theta(t, X_t^\theta, c) - \mu^{\theta_{\mathrm{pre}}}(t, X_t^\theta, c)\right\|^2
  \mathrm{d}t.$$
  In the proof in Appendix B.1 (Proof of Theorem 3.1, lines 986–1030),
  lines 1018–1025 apply Girsanov's theorem to the Radon–Nikodym derivative
  $\mathcal{E}(\mathcal{L})_T$ between the path laws $P$ and $Q$ on $[0, T]$ (writing
  $p_\theta(\cdot) = P_T = \mathcal{E}(\mathcal{L})_T Q$ at line 1018), and the final display of
  Appendix B.1 (line 1029) states the upper bound:
  $$D_{\mathrm{KL}}\left(p_\theta \,\|\, p_{\theta_{\mathrm{pre}}}\right)
  \le \frac{1}{2}\int_0^T g^2(T - t)\,\epsilon_t^2\,\mathrm{d}t.$$
- **Note**:
  Under Girsanov's theorem, the stochastic exponential $\mathcal{E}(\mathcal{L})_T$ is the
  Radon–Nikodym derivative $\frac{\mathrm{d}P}{\mathrm{d}Q}$ of the *path measures* on trajectory
  space over $[0, T]$, so the expected path-space quadratic score-difference integral equals the
  path-space KL divergence $\mathrm{KL}(P \,\|\, Q)$. By the data-processing inequality for the
  terminal coordinate projection $X_T$, the terminal-marginal KL divergence
  $\mathrm{KL}(p^\theta(T, \cdot, c) \,\|\, p^{\theta_{\mathrm{pre}}}(T, \cdot, c))$ is bounded
  above by $\mathrm{KL}(P \,\|\, Q)$ (as written in the final display of Appendix B.1), and this
  inequality is strict whenever the conditional law of the trajectory $(X_t)_{0 \le t \le T}$ given
  the terminal state $X_T$ differs between $P$ and $Q$. In particular, under the paper's standing
  reverse-diffusion initialization $X_0 \sim p_{\mathrm{noise}} = \mathcal{N}(0, I_d)$ (Section 2.2,
  line 335; Appendix A.1, line 826), even for constant nonzero score differences the terminal
  marginal KL divergence is strictly smaller than the path-space Girsanov integral.
- **Compiling counterexample**:
  [`toReal_klDiv_terminalMarginal_lt_half_energy_of_gaussian_init`](Papers/arxiv_2502_01819/ScoreAsAction.lean) instantiates
  the reverse SDE on $\mathbb{R}^d$ with the standard Gaussian noise initialization
  $X_0 \sim p_{\mathrm{noise}} = \mathcal{N}(0, I_d)$, zero base drift $f = 0$, unit diffusion
  coefficient $g \equiv 1$, zero pretrained reference score $\mu^{\theta_{\mathrm{pre}}} = 0$, and
  any constant nonzero score action $\mu^\theta \equiv u \neq 0$ over $[0, T]$ with $T > 0$. The
  terminal marginal distributions are $p^\theta(T) = \mathcal{N}(T u, (1 + T) I_d)$ and
  $p^{\theta_{\mathrm{pre}}}(T) = \mathcal{N}(0, (1 + T) I_d)$, for which
  $$\mathrm{KL}\left(p^\theta(T) \,\|\, p^{\theta_{\mathrm{pre}}}(T)\right)
  = \frac{T^2 \|u\|^2}{2(1 + T)}
  < \frac{T \|u\|^2}{2}
  = \int_0^T \frac{1^2}{2}\|u - 0\|^2\,\mathrm{d}t.$$
- **Amended formalization**:
  - [`klDiv_girsanovPathMeasure_eq_half_energy`](Papers/arxiv_2502_01819/ScoreAsAction.lean) and
    [`toReal_klDiv_girsanovPathMeasure_eq_half_energy`](Papers/arxiv_2502_01819/ScoreAsAction.lean) prove the exact
    Girsanov path-space KL identity
    $\mathrm{KL}(P \,\|\, Q) = \mathbb{E}_P\left[\int_0^T \frac{g(T - t)^2}{2}
    \|\mu^\theta(t, X_t, c) - \mu^{\theta_{\mathrm{pre}}}(t, X_t, c)\|^2\,\mathrm{d}t\right]$,
    and [`ctrlPathObjective_eq_expectedReward_sub_klDiv_pathMeasure`](Papers/arxiv_2502_01819/ScoreAsAction.lean) proves
    that the path-integral objective $\eta^\theta$ equals the expected terminal reward minus
    $\beta\,\mathrm{KL}(P \,\|\, Q)$.
  - [`toReal_klDiv_terminalMarginal_le_half_energy`](Papers/arxiv_2502_01819/ScoreAsAction.lean) and
    [`ctrlPathObjective_le_terminalKLObjective`](Papers/arxiv_2502_01819/ScoreAsAction.lean) prove the terminal-marginal KL
    upper bound (the final display of Appendix B.1) via the data-processing inequality and deduce
    that for all $\beta \ge 0$, the tractable path-integral objective $\eta^\theta$ is a valid lower
    bound on the terminal-marginal KL-regularized objective (15).
  - [`toReal_klDiv_terminalMarginal_eq_of_const_drift_dirac_init`](Papers/arxiv_2502_01819/ScoreAsAction.lean) proves that
    under a deterministic initial state $X_0 = x_0$ with $f = 0$, $g \equiv 1$,
    $\mu^{\theta_{\mathrm{pre}}} = 0$, and constant score action $\mu^\theta \equiv u$, the
    terminal-marginal KL divergence $\mathrm{KL}(\mathcal{N}(x_0 + T u, T I_d) \,\|\,
    \mathcal{N}(x_0, T I_d))$ equals the path-space integral $\frac{T\|u\|^2}{2}$ with equality.

## Source & Attribution

- **Title**: *Score as Action: Fine-Tuning Diffusion Generative Models by Continuous-time Reinforcement Learning*
- **Author(s)**: Hanyang Zhao, Haoxian Chen, Ji Zhang, David D. Yao, Wenpin Tang
- **Copyright**: Copyright © 2025 Hanyang Zhao, Haoxian Chen, Ji Zhang, David D. Yao, Wenpin Tang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.01819 (`arXiv:2502.01819v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: `arXiv:2502.01819v1` (`CRL4DM_arxiv.tex`).
- **Compiled TeX coverage**: Formalizes all mathematical definitions, theorems, lemmas,
  propositions, and analytical derivations in Sections 2–4, Appendix A, Appendix B (including
  Theorem B.1 for general $L^2(Q)$ drifts in Appendix B.1, Lemma B.2 in Appendix B.2, and
  Theorem 4.4 in Appendix B.3), and Appendix C.2 up to `\end{document}` (line 1245). Empirical
  image-generation experiments on CIFAR-10 and Stable Diffusion v1.5 in Section 5 and Appendix C.1
  are outside the formal scope, while the value network architecture and trigonometric schedule
  parametrizations analyzed in Section 3.4, Table 1, and Section 5.2 are formalized in
  [`ScoreAsAction.lean`](Papers/arxiv_2502_01819/ScoreAsAction.lean).
  One statement discrepancy between the terminal-marginal KL equality stated in Section 3.3 and the
  path-space Girsanov KL identity and terminal-marginal KL upper bound derived in Appendix B.1 is
  documented with compiling witnesses in `## Formalization Notes`.

## Module Overview and Source Correspondence

Umbrella module: [`Papers/arxiv_2502_01819.lean`](Papers/arxiv_2502_01819/).

| Source section & theorem/equation | Content | Formal declarations & modules |
|:--- |:--- |:--- |
| Section 2.1 (lines 220–274) | Continuous-time RL state dynamics, policy-averaged drift and reward, trajectory returns, and performance metric $V^\pi$, $V^*$ | [`policyAvgDrift`](Papers/arxiv_2502_01819/Preliminaries.lean), [`policyAvgReward`](Papers/arxiv_2502_01819/Preliminaries.lean), [`trajectoryReturn`](Papers/arxiv_2502_01819/Preliminaries.lean), [`avgTrajectoryReturn`](Papers/arxiv_2502_01819/Preliminaries.lean), [`policyPerformance`](Papers/arxiv_2502_01819/Preliminaries.lean), [`optimalValue`](Papers/arxiv_2502_01819/Preliminaries.lean) |
| Section 2.1, equation (5) (lines 275–297) | Generalized Hamilton function $\mathcal{H}$, continuous-time $q$-value function, Feynman–Kac policy evaluation PDE, and action-perturbation rate | [`hamiltonFunction`](Papers/arxiv_2502_01819/Preliminaries.lean), [`hessianMatrix`](Papers/arxiv_2502_01819/Preliminaries.lean), [`qValue`](Papers/arxiv_2502_01819/Preliminaries.lean), [`SatisfiesPolicyEvaluationPDE`](Papers/arxiv_2502_01819/Preliminaries.lean), [`qValue_eq_of_satisfiesPolicyEvaluationPDE`](Papers/arxiv_2502_01819/Preliminaries.lean), [`integral_qValue_eq_zero_of_satisfiesPolicyEvaluationPDE`](Papers/arxiv_2502_01819/Preliminaries.lean), [`hasDerivAt_perturbedValue_eq_qValue`](Papers/arxiv_2502_01819/Preliminaries.lean) |
| Section 2.2 (lines 298–369) | Forward and backward SDEs, Stein's score function, denoising score matching (DSM) objective, and inference reverse drift | [`steinScore`](Papers/arxiv_2502_01819/Preliminaries.lean), [`steinScore_gaussianDensity`](Papers/arxiv_2502_01819/Preliminaries.lean), [`timeReversedDrift`](Papers/arxiv_2502_01819/Preliminaries.lean), [`dsmPointwiseLoss`](Papers/arxiv_2502_01819/Preliminaries.lean), [`dsmObjective`](Papers/arxiv_2502_01819/Preliminaries.lean), [`dsmObjective_eq_explicitScoreObjective_add_const`](Papers/arxiv_2502_01819/Preliminaries.lean), [`inferenceReverseDrift`](Papers/arxiv_2502_01819/Preliminaries.lean) |
| Section 3.1 & 3.2 (lines 380–437) | Score-as-action continuous-time RL drift and diffusion, Gaussian exploratory policy $\pi^\theta$, KL divergence, and variance decomposition | [`ctrlDiffusion`](Papers/arxiv_2502_01819/Preliminaries.lean), [`ctrlDrift`](Papers/arxiv_2502_01819/Preliminaries.lean), [`exploratoryGaussianPolicy`](Papers/arxiv_2502_01819/Preliminaries.lean), [`policyAvgDrift_ctrlDrift_exploratoryGaussianPolicy`](Papers/arxiv_2502_01819/Preliminaries.lean), [`toReal_klDiv_exploratoryGaussianPolicy`](Papers/arxiv_2502_01819/ScoreAsAction.lean), [`toReal_klDiv_exploratoryGaussianPolicy_isotropic`](Papers/arxiv_2502_01819/ScoreAsAction.lean), [`integral_norm_sub_sq_exploratoryGaussianPolicy`](Papers/arxiv_2502_01819/ScoreAsAction.lean) |
| Section 3.3 & Appendix B.1 (Theorem 3.1, Theorem B.1; lines 444–496, 986–1031) | Terminal KL-regularized objective, bounded and general $L^2(Q)$ Girsanov drift transformations, path-space KL identity, terminal-marginal KL upper bound, and path-integral objective and value function | [`ctrlRunningReward`](Papers/arxiv_2502_01819/Preliminaries.lean), [`terminalKLObjective`](Papers/arxiv_2502_01819/Preliminaries.lean), [`scoreGirsanovDriftIntegrand`](Papers/arxiv_2502_01819/ScoreAsAction.lean), [`girsanov_martingale_and_brownian_of_scoreDrift`](Papers/arxiv_2502_01819/ScoreAsAction.lean), [`girsanov_l2_martingale_and_brownian`](Papers/arxiv_2502_01819/ScoreAsAction.lean), [`girsanov_l2_scoreDrift_of_unit_exp`](Papers/arxiv_2502_01819/ScoreAsAction.lean), [`reverseDrift_add_girsanovShift_eq`](Papers/arxiv_2502_01819/ScoreAsAction.lean), [`ctrlPathObjective`](Papers/arxiv_2502_01819/ScoreAsAction.lean), [`ctrlValueFunction`](Papers/arxiv_2502_01819/ScoreAsAction.lean), [`ctrlValueFunction_terminal`](Papers/arxiv_2502_01819/ScoreAsAction.lean), [`toReal_klDiv_girsanovPathMeasure_eq_half_energy`](Papers/arxiv_2502_01819/ScoreAsAction.lean), [`toReal_klDiv_terminalMarginal_le_half_energy`](Papers/arxiv_2502_01819/ScoreAsAction.lean), [`ctrlPathObjective_le_terminalKLObjective`](Papers/arxiv_2502_01819/ScoreAsAction.lean), [`toReal_klDiv_terminalMarginal_eq_of_const_drift_dirac_init`](Papers/arxiv_2502_01819/ScoreAsAction.lean), [`toReal_klDiv_terminalMarginal_lt_half_energy_of_gaussian_init`](Papers/arxiv_2502_01819/ScoreAsAction.lean) |
| Section 3.4 & Table 1 (equations (19)–(21); lines 497–575) | Tweedie denoised sample prediction $\hat{x}_\theta$, reward mean predictor and residual corrector value network parametrization, trigonometric skip/output schedules, and terminal boundary verification | [`denoisedSamplePredict`](Papers/arxiv_2502_01819/ScoreAsAction.lean), [`tweedie_posterior_mean_eq_denoisedSamplePredict`](Papers/arxiv_2502_01819/ScoreAsAction.lean), [`denoisedSamplePredict_steinScore_gaussianDensity`](Papers/arxiv_2502_01819/ScoreAsAction.lean), [`rewardMeanPredictor`](Papers/arxiv_2502_01819/ScoreAsAction.lean), [`residualCorrector`](Papers/arxiv_2502_01819/ScoreAsAction.lean), [`valueNetworkApprox`](Papers/arxiv_2502_01819/ScoreAsAction.lean), [`valueNetworkApprox_terminal`](Papers/arxiv_2502_01819/ScoreAsAction.lean), [`trigSkipSchedule`](Papers/arxiv_2502_01819/ScoreAsAction.lean), [`trigOutSinSchedule`](Papers/arxiv_2502_01819/ScoreAsAction.lean), [`trigOutOneSubCosSchedule`](Papers/arxiv_2502_01819/ScoreAsAction.lean), [`valueNetworkApprox_trigSchedule_terminal`](Papers/arxiv_2502_01819/ScoreAsAction.lean) |
| Section 4.1 & Appendix B.2 (Theorem 4.1, Lemma 4.2, Lemma B.2; lines 577–635, 1032–1068) | Finite-difference advantage rate, isotropic SDE dynamics and $C^{1,2}$ Dynkin formula, Continuous-time PDL, Feynman–Kac evaluation identity, local approximation $L^\theta(\hat{\theta})$, dominated differentiation under triple integral, stochastic Itô substitution, discounted Jia–Zhou representation, Theorem 4.1 policy gradient formula, gradient matching, and baseline invariance | [`finiteDiffAdvantageRate`](Papers/arxiv_2502_01819/PerformanceDifference.lean), [`tendsto_finiteDiffAdvantageRate`](Papers/arxiv_2502_01819/PerformanceDifference.lean), [`IsIsotropicSDESolution`](Papers/arxiv_2502_01819/PerformanceDifference.lean), [`integral_ito_spacetime_eq`](Papers/arxiv_2502_01819/PerformanceDifference.lean), [`continuousTime_performance_difference_ito`](Papers/arxiv_2502_01819/PerformanceDifference.lean), [`continuousTime_performance_difference`](Papers/arxiv_2502_01819/PerformanceDifference.lean), [`policyPerformance_eq_initialValue_of_pde`](Papers/arxiv_2502_01819/PerformanceDifference.lean), [`qValue_ctrlDrift_eq_actionAdvantageRate_sub_of_pde`](Papers/arxiv_2502_01819/PerformanceDifference.lean), [`policyLikelihoodRatio`](Papers/arxiv_2502_01819/PerformanceDifference.lean), [`localApproxObjective`](Papers/arxiv_2502_01819/PerformanceDifference.lean), [`localApproxObjective_self`](Papers/arxiv_2502_01819/PerformanceDifference.lean), [`policyGradientFunctional`](Papers/arxiv_2502_01819/PerformanceDifference.lean), [`hasDerivAt_localApproxObjective_eq_policyGradient`](Papers/arxiv_2502_01819/PolicyGradient.lean), [`hasGradientAt_localApproxObjective_eq_policyGradient`](Papers/arxiv_2502_01819/PolicyGradient.lean), [`policyGradient_ito_substitution_eq`](Papers/arxiv_2502_01819/PolicyGradient.lean), [`jiaZhou_policy_gradient_representation`](Papers/arxiv_2502_01819/PolicyGradient.lean), [`hasDerivAt_policyPerformance_eq_policyGradient`](Papers/arxiv_2502_01819/PolicyGradient.lean), [`hasGradientAt_policyPerformance_eq_policyGradient`](Papers/arxiv_2502_01819/PolicyGradient.lean), [`hasDerivAt_localApproxObjective_eq_policyPerformance`](Papers/arxiv_2502_01819/PolicyGradient.lean), [`policyGradient_add_baseline_eq`](Papers/arxiv_2502_01819/PerformanceDifference.lean) |
| Section 4.2 & Appendix B.3 (Assumption 4.3, Theorem 4.4; lines 636–653, 1073–1185) | Bounded reward and $q$-value assumption, Pinsker-based reward, KL, and density-linked local approximation difference bounds, Girsanov terminal-to-policy KL bound, continuous-time TRPO/PPO performance-approximation gap bound, and non-degenerate intended-domain witnesses | [`HasBoundedRewardAndQ`](Papers/arxiv_2502_01819/PolicyOptimization.lean), [`abs_integral_reward_sub_le_mul_sqrt_klDiv`](Papers/arxiv_2502_01819/PolicyOptimization.lean), [`klDiv_toReal_sub_klDiv_toReal_eq`](Papers/arxiv_2502_01819/PolicyOptimization.lean), [`abs_klDiv_toReal_sub_le`](Papers/arxiv_2502_01819/PolicyOptimization.lean), [`abs_terminalKLObjective_sub_le_sqrt_klDiv`](Papers/arxiv_2502_01819/PolicyOptimization.lean), [`abs_integral_qValue_le_mul_sqrt_klDiv`](Papers/arxiv_2502_01819/PolicyOptimization.lean), [`abs_localApproxObjective_sub_le_mul_sqrt_klDiv`](Papers/arxiv_2502_01819/PolicyOptimization.lean), [`toReal_klDiv_terminalMarginal_le_mul_integral_policyKL`](Papers/arxiv_2502_01819/PolicyOptimization.lean), [`abs_terminalKLObjective_sub_le_sqrt_policyKL`](Papers/arxiv_2502_01819/PolicyOptimization.lean), [`abs_value_sub_localApprox_le_mul_sqrt_klDiv`](Papers/arxiv_2502_01819/PolicyOptimization.lean), [`localApprox_sub_mul_sqrt_klDiv_le_value`](Papers/arxiv_2502_01819/PolicyOptimization.lean), [`continuousTime_performance_difference_policyPerformance`](Papers/arxiv_2502_01819/PolicyOptimization.lean), [`exists_nondegenerate_policyOptimization_witness_dim2`](Papers/arxiv_2502_01819/PolicyOptimizationWitnesses.lean), [`exists_nondegenerate_policyGradient_witness`](Papers/arxiv_2502_01819/PolicyOptimizationWitnesses.lean) |
| Section 4.2 & Appendix C.2 (Algorithm 1; lines 654–664, 1201–1242) | Continuous-time clipped PPO surrogate objective, empirical minibatch PPO objective, and critic MSE regression loss | [`ppoClip`](Papers/arxiv_2502_01819/PolicyOptimization.lean), [`ppoPointwiseSurrogate`](Papers/arxiv_2502_01819/PolicyOptimization.lean), [`ppoSurrogateObjective`](Papers/arxiv_2502_01819/PolicyOptimization.lean), [`ppoBatchObjective`](Papers/arxiv_2502_01819/PolicyOptimization.lean), [`valueBatchMSELoss`](Papers/arxiv_2502_01819/PolicyOptimization.lean) |
| Appendix A.1 (lines 805–845) | DDPM forward and reverse Markov chains, marginal mean and variance recursions, and continuous-time Taylor limits to forward and reverse VP-SDE drifts | [`ddpmForwardStep`](Papers/arxiv_2502_01819/Samplers.lean), [`ddpmAlphaBar`](Papers/arxiv_2502_01819/Samplers.lean), [`ddpm_marginal_mean_recursion`](Papers/arxiv_2502_01819/Samplers.lean), [`ddpm_marginal_variance_step`](Papers/arxiv_2502_01819/Samplers.lean), [`vpForwardDrift`](Papers/arxiv_2502_01819/Samplers.lean), [`vpDiffusion`](Papers/arxiv_2502_01819/Samplers.lean), [`tendsto_ddpmForward_drift_vpForwardDrift`](Papers/arxiv_2502_01819/Samplers.lean), [`ddpmBackwardMean`](Papers/arxiv_2502_01819/Samplers.lean), [`ddpmBackwardStep`](Papers/arxiv_2502_01819/Samplers.lean), [`vpBackwardDrift`](Papers/arxiv_2502_01819/Samplers.lean), [`tendsto_ddpmBackwardMean_vpBackwardDrift`](Papers/arxiv_2502_01819/Samplers.lean) |
| Appendix A.2 (lines 847–984) | DDIM discrete and continuous update rules, log-SNR VP parameterization, first-order derivative match with the probability flow ODE, and both exact exponential-integrator derivations | [`ddimDiscreteUpdate`](Papers/arxiv_2502_01819/Samplers.lean), [`ddimContinuousUpdate`](Papers/arxiv_2502_01819/Samplers.lean), [`ddimDiscreteUpdate_eq_ddimContinuousUpdate`](Papers/arxiv_2502_01819/Samplers.lean), [`vpSigmoid`](Papers/arxiv_2502_01819/Samplers.lean), [`vpAlphaOfLambda`](Papers/arxiv_2502_01819/Samplers.lean), [`vpSigmaOfLambda`](Papers/arxiv_2502_01819/Samplers.lean), [`deriv_ddimContinuousUpdate_lambda_self`](Papers/arxiv_2502_01819/Samplers.lean), [`probFlowODEDrift_vp_scoreFromDenoised_eq`](Papers/arxiv_2502_01819/Samplers.lean), [`ddim_exponential_integrator_from_const_denoised`](Papers/arxiv_2502_01819/Samplers.lean), [`ddim_exponential_integrator_from_const_scaledScore`](Papers/arxiv_2502_01819/Samplers.lean) |
