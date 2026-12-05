# Decentralized Stochastic Nonconvex Optimization under the $(L_0,L_1)$-Smoothness

## Source & Attribution

- **Title**: *Decentralized Stochastic Nonconvex Optimization under the $(L_0,L_1)$-Smoothness*
- **Author(s)**: Luo Luo, Xue Cui, Tingkai Jia, Cheng Chen
- **Copyright**: Copyright (c) 2026 the author(s)
- **Source**: https://arxiv.org/abs/2509.08726 (`arXiv:2509.08726v1`, September 2025; KDD '26, August 2026, DOI: `10.1145/3770855.3817843`); arXiv math.OC / cs.LG; primary source `sample-sigconf.tex`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

All theoretical definitions, assumptions, propositions, algorithms, lemmas, and main convergence theorems in Sections 2--4 and Appendices A--G of `arXiv:2509.08726v1` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms:

- **Problem setting & $(L_0,L_1)$-smoothness** (`Section 2`, `Appendices A--B`): lower-bounded global objective (`Assumption 1`), local $(L_0, L_1)$-smoothness (`Assumption 2`), bounded gradient dissimilarity (`Assumption 3`), global $(L_f, L_1)$-smoothness with $L_f = L_0 + L_1 \zeta$ (`Proposition 1`), local quadratic upper bound (`Lemma 7`), non-closure separation example $f_1(x) = e^{Lx}, f_2(x) = e^{-Lx}$ (`Proposition 3`), and vector-mean and normalized-gradient consensus inequalities (`Lemmas 4--5`).
- **Network mixing & Chebyshev acceleration** (`Section 2`, `Section 3`, `Algorithm 1`, `Proposition 2`): symmetric doubly stochastic mixing matrices over connected graphs (`Assumption 5`), strict spectral gap $\gamma = 1 - \lambda_2(W) > 0$, and Chebyshev-accelerated multi-consensus (`AccGossip`) with contraction factor $\rho = \sqrt{14}(1 - (1 - 1/\sqrt{2})\sqrt{\gamma})^K$.
- **DNSGD algorithm & deterministic trajectory bounds** (`Section 3`, `Algorithm 2`, `Appendices A, C, E`): gradient-tracking mean conservation $\bar{v}^t = \bar{g}^t$ (`Lemma 6`), step-size displacement $\|\bar{x}^{t+1} - \bar{x}^t\|^2 \le \eta^2 \le 1/(4 L_1^2)$ (`Lemma 8`), one-step gradient growth (`Lemma 9`), primal consensus recursion $\|X^{t+1} - \mathbf{1}\bar{x}^{t+1}\| \le \rho(\|X^t - \mathbf{1}\bar{x}^t\| + m\eta)$ and uniform bound $\frac{\rho m \eta}{1 - \rho}$ (`Lemma 2`), and deterministic descent and gradient-tracker inequalities.
- **Stochastic first-order oracle & trajectory expectations** (`Section 2`, `Section 4`, `Appendices C, E`): unbiased stochastic gradients with bounded variance $\sigma^2$ (`Assumption 4`), mini-batch variance and bias bounds, causal prefix measurability, independence of fresh mini-batches from prior iterates, expected primal descent (`Lemma 1`), and expected gradient-tracker consensus recursion (`Lemma 3`).
- **Lyapunov convergence & complexity bounds** (`Section 4`, `Theorem 1`, `Corollary 1`, `Appendices F--G`): Lyapunov potential $\Phi^t = f(\bar{x}^t) + \frac{3\eta}{\sqrt{m}}(M_0 + M_1 \|\nabla f(\bar{x}^t)\|)\|X^t - \mathbf{1}\bar{x}^t\| + \frac{2\eta}{\sqrt{m}}\|V^t - \mathbf{1}\bar{v}^t\|$, one-step expected decrease, expected mean stationarity $\frac{1}{T}\sum_{t=0}^{T-1}\mathbb{E}[\|\nabla f(\bar{x}^t)\|] \le \epsilon/2$ (`Theorem 1`), initial communication control $\Delta_\Phi \le 2\Delta_f$, local agent stationarity $\frac{1}{T}\sum_{t=0}^{T-1}\mathbb{E}[\|\nabla f(x_i^t)\|] \le \epsilon$, explicit per-agent sample complexity $T b$ (`Corollary 1`), and a concrete nonconvex, non-Lipschitz, heterogeneous stochastic witness.

Section 5 (`Experiments`, MNIST, Fashion-MNIST, and nanoGPT empirical benchmarks) contains empirical evaluations rather than mathematical theorems and is outside formal theorem scope.

## Formalization Notes

- **Constants $M_2, M_3$ in Lemma 3 (`lem_recursion_V`) and `IsAdmissibleGossipContraction`**: In Section 4 of `arXiv:2509.08726v1`, the statement of Lemma 3 writes $M_2 = (\rho + 1) L_f + \rho L_f L_1 \eta$ and $M_3 = \rho L_1 (L_1 \eta + 1) + L_1$, whereas the proof in Appendix E (applying $(a + b + c)^2 \le 3(a^2 + b^2 + c^2)$) and the subsequent Lyapunov derivation in Appendix F include the factor of $3$, yielding $M_2 = 3(\rho + 1) L_f + 3\rho L_f L_1 \eta$ and $M_3 = 3\rho L_1 (L_1 \eta + 1) + 3 L_1$. The formalization uses these Appendix E constants in `lem_recursion_V` and `IsAdmissibleGossipContraction`; this choice is self-consistent with Appendix F and leaves Theorem 1 and Corollary 1 unchanged.
- **Explicit positivity hypotheses $0 < L_f$ and $0 < \sigma$**: The batch-size and complexity bounds in Theorem 1 and Corollary 1 divide by $L_f = L_0 + L_1 \zeta$ (e.g., $\frac{256(4L_f+1)^2\sigma^2}{m L_f^2 \epsilon^2}$, $\frac{1024 L_1^2 \sigma^2}{m L_f^2}$, and $\frac{L_1^3 \sigma^2 \Delta_f}{L_f^2 \epsilon}$), and Assumption 4 assumes $\sigma > 0$. The Lean statements make both positivity assumptions $0 < L_f$ and $0 < \sigma$ explicit so that all divisions and variance-bound scalings are well-defined without degenerate zero cases.

## Module Organization

| Paper Reference | Lean Module | Key Declarations |
| --- | --- | --- |
| General $(L_0, L_1)$-smoothness carrier & calculus | `PaperLib/Optimization/FirstOrder/RelaxedSmoothness.lean` | `Optimization.IsLocalL0L1Smooth`, `Optimization.isLocalL0L1Smooth_finiteMean`, `Optimization.IsLocalL0L1Smooth.apply_le_add_inner_add_div_norm_sq` |
| General gossip mixing & Chebyshev acceleration | `PaperLib/LinearAlgebra/Matrix/ChebyshevGossip.lean` | `Matrix.secondLargestEigenvalue`, `Matrix.hermitianSpectralGap`, `Matrix.IsGossipMixing`, `Matrix.accGossip`, `Matrix.norm_accGossip_sub_mean_le` |
| Section 2, Assumptions 1--3, Propositions 1 & 3, Lemmas 4, 5, 7 | `Papers/arxiv_2509_08726/Smoothness.lean` | `globalObj`, `IsLowerBounded`, `HasBoundedGradDissimilarity`, `prop_global_l0l1`, `lem_sym_smooth`, `prop_example_l0l1_separation`, `lem_vector_mean`, `lem_normalized_consensus_error` |
| Section 2--3, Assumption 5, Algorithm 1, Proposition 2 | `Papers/arxiv_2509_08726/AccGossip.lean` | `IsNetworkMixingMatrix`, `spectralGap_pos_of_networkMixing`, `gossipContractionFactor`, `accGossip_mean_and_contraction` |
| Section 3, Algorithm 2, Lemmas 2, 6, 8, 9 | `Papers/arxiv_2509_08726/Algorithm.lean` | `dnsgdTrajectory`, `dnsgdTrajectory_mean_tracker_eq_mean_grad`, `norm_dnsgdTrajectory_mean_x_sub_sq_le`, `norm_gradient_dnsgdTrajectory_mean_x_succ_le`, `norm_dnsgdTrajectory_x_consensus_le` |
| Section 2, Assumption 4, Mini-batch variance/bias | `Papers/arxiv_2509_08726/StochasticDescent.lean` | `IsStochasticGradOracle`, `IsIIDSampleProcess`, `integrable_and_integral_norm_batchGrad_sub_gradVec_sq_le`, `integral_norm_batchGrad_sub_gradVec_le`, `integral_norm_mean_batchGrad_sub_gradient_le` |
| Section 3--4, Causal prefix measurability & integrability | `Papers/arxiv_2509_08726/TrajectoryMeasurability.lean` | `trajOfPrefix`, `stateOfPrev`, `indepFun_prevSamples_currSample`, `integral_comp_indep_le`, `dnsgdTrajectory_integrable_terms` |
| Section 4, Lemmas 1 & 3 in expectation | `Papers/arxiv_2509_08726/TrajectoryExpectation.lean` | `integral_norm_dnsgdTrajectory_grad_noise_le`, `lem_descent_mean_2`, `lem_recursion_V` |
| Section 4, Theorem 1, Corollary 1, Appendices F--G | `Papers/arxiv_2509_08726/Convergence.lean` | `dnsgdStepSize`, `dnsgdLyapunov`, `IsAdmissibleGossipContraction`, `lyapunov_one_step_decrease`, `thm_main_mean_stationarity`, `cor_main_initial_lyapunov_bound`, `cor_main_local_agent_stationarity`, `cor_main_sample_and_communication_complexity` |
| Joint intended-domain non-vacuity witness | `Papers/arxiv_2509_08726/NonVacuity.lean` | `dnsgd_nonvacuity_witness` |
