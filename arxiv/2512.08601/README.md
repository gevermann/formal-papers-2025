# Heuristics for Combinatorial Optimization via Value-based Reinforcement Learning: A Unified Framework and Analysis (`arXiv:2512.08601v1`)

## Source & Attribution

- **Title**: *Heuristics for Combinatorial Optimization via Value-based Reinforcement Learning: A Unified Framework and Analysis*
- **Author(s)**: Orit Davidovich, Shimrit Shtern, Segev Wasserkrug, Nimrod Megiddo
- **Copyright**: Copyright © 2026 Orit Davidovich, Shimrit Shtern, Segev Wasserkrug, Nimrod Megiddo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.08601 (`arXiv:2512.08601v1`); arXiv stat.ML (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of `arXiv:2512.08601v1` inside `namespace Papers.arxiv_2512_08601`, re-exported via `Papers/arxiv_2512_08601.lean`.

- **Canonical shared carriers**: Built directly on `Mathlib`, `TauCeti`, and `PaperLib` carriers, including `Language` / `Language.NerodeCongruence` (`PaperLib.Computability.Automata.MyhillNerode`), `ProbabilityTheory.bellmanActionVal`, `optBellmanOp`, `IsGreedyPolicy`, `gibbsPMF` (`PaperLib.Probability.Decision.MarkovDecisionProcess.{Basic,SoftBellman}`), `ProbabilityTheory.WeightedSupFun`, `closedContractingFixedPoint`, `tendsto_norm_sub_fixedPoint_of_inexactVI` (`PaperLib.Probability.Control.{WeightedSupSpace,WeightedBellman}`), `Optimization.weightedProj`, `Optimization.metricProj`, `Matrix.covariancePseudoInverse`, `TauCeti.HasLipschitzGrad`, `TauCeti.proxGradIter`, `TauCeti.erealIndicator`, `ProbabilityTheory.HasSubgaussianMGF`, `ProbabilityTheory.cramerRatePos`, and `TauCeti.exists_finset_isCover_of_subset_closedBall`.
- **Statement discrepancies**: Minor statement discrepancies and boundary conditions identified during formalization of `arXiv:2512.08601v1` are documented in [Formalization Notes](#formalization-notes) and backed by explicit machine-checked counterexamples on genuine carriers in `Errata.lean` and `FVIConvergence.lean`.

## Module Inventory

| Module | Paper Section(s) | Key Formalized Definitions & Theorems |
| :--- | :--- | :--- |
| `DDPAndKarpHeld.lean` | §1.1.2, §3.1.1, §3.1.2, App. A.1 | `DDP`, `SDP`, `RelRefines`, `IsRightCongruence`, `HasFiniteRank`, `lem_recursive_additivity` (`lem:recursive_additivity`), `khSDP`, `khSDP_represents`, `thm_KH` (`thm:KH`) |
| `UndiscountedMDP.lean` | §3.1.3, §3.1.4, App. A.1 | `undiscBellman`, `qBellmanOp`, `IsAbsorbingState`, `LayeredStructure`, `IsValidWeightSeq`, `modulusTau`, `tauNorm`, `V0Space`, `prop_contraction` (`prop:contraction`), `undiscOptValue`, `tendsto_undiscVI` |
| `COToMDP.lean` | §3.2, App. A.1 | `detTrans`, `HasBoundedObjectiveExtension`, `PreservesStateInfty`, `thm_tseng_conditions` (`thm:tseng_conditions`), `modifiedReward`, `coOptValue`, `prop_VStar_functional_equations` (`prop:V^*_functional_equations`), `prop_VStar_co_problem` (`prop:V^*_co_problem`), `coOptValue_eq_undiscOptValue`, `tendsto_vi_coOptValue` (`coro:co_mdp_equiv`) |
| `EpsilonApproximation.lean` | §2, §3.3, App. A.1 | `softmaxDecoder`, `softmaxDecoder_le_iff`, `IsTauApprox`, `HasPartialToFeasible`, `thm_approximation` (`thm:approximation`), `thm_informal_beam_search_optimal` (`thm:informal`) |
| `ExampleCommon.lean` | §3.4, App. B | `ddp_isFinite_of_bounded`, `ddp_depth_eq`, `hasFiniteRank_of_bounded`, `exists_penalty_thm_approximation`, `validPrefixLen`, `sdp_represents_of_extension` |
| `KSPExample.lean` | §3.1 (`ex:ksp`), Fig. 2 | `kspDDP`, `kspRel`, `kspRel_isKHCompatible`, `kspSDP_represents`, `ksp_khSDP_approx`, `kspFig2_witness` |
| `TSPExample.lean` | §3.4.1 (`sec:TSP`), Fig. 3, App. B.1 | `tspDDP`, `tspRel`, `tspRel_isKHCompatible`, `tspSDP_represents`, `tsp_khSDP_approx`, `tspFig3_witness` |
| `SPPExample.lean` | §3.4.2 (`sec:SPP`), Fig. 4, App. B.2 | `sppDDP`, `sppRel`, `sppRel_isKHCompatible`, `spp_khStep_lt`, `sppSDP_represents`, `spp_khSDP_approx`, `sppFig4_witness` |
| `ValueBoundsAndNorms.lean` | §4.1, App. A.2 | `prop_VStar_equation` (`prop:V*_equation`), `maxAbsReward`, `layerGirth`, `prop_VStar_bound` (`prop:V^*_bound`), `sigmaNorm`, `cSigmaTau`, `lem_sigma_l2_tau_inf` (`lem:sigma_l2_tau_inf`) |
| `ProjectedValueIteration.lean` | §4.2–§4.5, App. A.2 | `ApproxScheme`, `sigmaProj`, `lem_projection_stationarity_condition` (`lem:projection_stationarity_condition`), `pviOp`, `IsContractivePVI`, `pviLimit`, `prop_pvi` (`prop:pvi`), `rem_weaker_assumption_6` (`rem:weaker_assumption_6`), `prop_estimation_convergence` (`prop:estimation_convergence`), `weightedPseudoInv`, `isMinOn_univ_affine_weightedPseudoInv`, `isMinOn_biasOne_affine_weightedPseudoInv` |
| `BiasVarianceAndFVI.lean` | §4.6 | `fqiStep`, `fqiIter`, `argmin_equality_q_function`, `lem_bias_var` (`lem:bias_var`), `argmin_equality_value_func`, `fviStep`, `fviIter`, `exists_max_expectation_strict_gap` |
| `SAAConditions.lean` | §4.7, App. A.2 | `IsStateLipschitz`, `fviLossSample`, `fviLossEmp`, `fviLossExp`, `fviOptSet`, `fviEpsOptSet`, `hasSubgaussianMGF_shapiroCenteredDiff` / `cramerRatePos_shapiroKappa_pos` (`lem:Shapiro_cond`), `lem_projection_angle` (`lem:projection_angle`), `lem_Vtheta_state_bound` (`lem:Vtheta_state_bound`), `omegaUniform`, `kappaUniformStar` |
| `SAACoveringBound.lean` | §4.7, App. A.2 | `exists_covering_net_paramSet`, `shapiro_saa_prob_le_net_add_cramer`, `shapiro_saa_prob_bound`, `shapiro_saa_prob_bound_canonical` |
| `FVIConvergence.lean` | §4.7, App. A.2 | `PGD.pgdStep`, `PGD.pgdIter`, `PGD.pgdIter_sub_le_half_eps`, `affineGradLip`, `hasLipschitzGrad_fviLossEmp`, `exists_covering_net_hyperrectBox`, `exists_linf_covering_net_hyperrectBox`, `not_exists_eucl_covering_net_hyperrectBox_two_div_sqrt`, `exists_covering_net_closedBall` |
| `FVIMainTheorems.lean` | §4.7 (`thm:fvi`), App. A.2 | `fviProdMeasure`, `fviTraj`, `fvi_oneStep_sample_integral_le`, `fvi_oneStep_integral_le`, `thm_fvi` (`thm:fvi`), `thm_fvi_affine_pgd` |
| `FVIComplexity.lean` | §4.7 (`rem:fvi_consts`, `coro:fvi`), App. A.2 | `fviGeomEps`, `fviSampleCount`, `fviPgdSteps`, `fviCoroHorizon`, `rem_fvi_consts_sample_bound` (`rem:fvi_consts`), `coro_fvi` (`coro:fvi`) |
| `FVIProbBridge.lean` | §4.7 (`L1305`, `L1370–1376`) | `fvi_markov_prob_tendsto`, `coro_fvi_high_prob_vStar_bound`, `coro_fvi_co_approx_bridge`, `co_fvi_bridge_joint_nonvacuity` |
| `Errata.lean` | Companion counterexamples | `erratum1_kh_and_coOptValue_counterexample`, `erratum2_spp_transition_guard_counterexample`, `erratum3a_prop_VStar_bound_raw_max_counterexample`, `erratum3b_op_two_norm_counterexample`, `erratum4_affine_pseudoinv_biasOne_counterexample`, `erratum5_Vtheta_state_bound_counterexample`, `erratum6a_pgd_stepsize_counterexample`, `erratum6b_init_error_bound_counterexample`, `erratum6c_coro_fvi_odd_T_counterexample` |

## Formalization Notes

This document records minor statement discrepancies, boundary-case conventions, and typographic slips identified while formalizing Orit Davidovich, Shimrit Shtern, Segev Wasserkrug, and Nimrod Megiddo, *"Heuristics for Combinatorial Optimization via Value-based Reinforcement Learning: A Unified Framework and Analysis"* (`arXiv:2512.08601v1`, `ArXiv/ArXivMain.tex`). All items below apply to `arXiv:2512.08601v1` and are accompanied by machine-checked counterexamples on genuine carriers satisfying the paper's standing assumptions (`Errata.lean` and `FVIConvergence.lean`) alongside the repaired statements in the main modules, proved under standard Lean axioms.

---

### 1. Empty-Word Objective Normalization in `thm:KH` and `prop:V^*_co_problem` (`arXiv:2512.08601v1`, `L231`, `L248–258`, `L274`, `L491`)

- **Paper statement**: In Section 3.1.2 (`L231`), an additive Sequential Decision Process fixes the initial cumulative cost to zero (`k^*(0, s_0, \epsilon, c) = 0`), while Theorem `thm:KH` (`L274`) characterizes additive SDP representability of a Discrete Decision Process `(A, \Pi, g)` solely via right congruence, finite rank, refinement of `\sim_\Pi`, and identical incremental objective differences on feasible continuations, without requiring `g(\epsilon, c) = 0` when the empty word `\epsilon` belongs to `\Pi`. The same implicit normalization is needed in `prop:V^*_co_problem` (`L491`).
- **Discrepancy**: Because `k^*(0, s_0, \epsilon, c) = 0` by definition (`L248`), any DDP with `[] \in \Pi` and `g([], c) \neq 0` satisfies conditions (i)–(ii) of `thm:KH` on `\sim_\Pi`, yet cannot be represented by any zero-initialized additive SDP, and its MDP optimal value at `s_0` is `0 \neq g([], c)`.
- **Machine-checked counterexample & repair**:
  - Counterexample: `erratum1_kh_and_coOptValue_counterexample` (`Errata.lean`) on `ddpNilOne` (`\Pi = \{[]\}`, `g([], ()) = 1`).
  - Repaired statements: `thm_KH` (`DDPAndKarpHeld.lean`) includes `([] \in P.feasible \to \forall c, P.obj [] c = 0)` inside the equivalence, and `prop_VStar_co_problem` (`COToMDP.lean`) / `thm_approximation` (`EpsilonApproximation.lean`) include this explicit boundary condition (automatically discharged for KSP, TSP, and SPP via `ksp_nil_obj`, `tsp_nil_obj`, `spp_nil_obj`).

---

### 2. Shortest Path Transition Guard `l < d - 1` vs `l < d` (`arXiv:2512.08601v1`, Section 3.4.2 `sec:SPP`, `L738`)

- **Paper statement**: For a graph with `|V| = d + 1` vertices (`d = |A| - 1`), the displayed transition table for `\lambda(s_{(l-1, a')}, a)` (`L738`) writes the non-terminal continuation guard as `a \neq v_{\mathrm{ter}} \text{ and } l < d - 1`, sending `l = d - 1` to `s_\infty`.
- **Discrepancy**: A path of length `l = d - 1` ending at `a' \neq v_{\mathrm{ter}}` can still reach `v_{\mathrm{ter}}` in one further step (total length `d`, which is feasible in `\Pi_{\mathrm{SPP}}`). For instance, in Figure 4 (`L767`, `|V| = 4`, `d = 3`), the transition from `s_{(1, 1)}` (`l - 1 = 1`, so `l = 2 = d - 1`) under action `1` goes to `s_{(2, 1)} \neq s_\infty`.
- **Machine-checked counterexample & repair**:
  - Counterexample: `erratum2_spp_transition_guard_counterexample` (`Errata.lean`) on `sppDDP (Fin 4) 0 3`.
  - Repaired statement: `spp_khStep_lt` (`SPPExample.lean`) uses the intended guard `x.length + 1 < Fintype.card A - 1` (`l < d`), matching the quotient transition `(khSDP P r hKH).step` and Figure 4 (`sppFig4_witness`).

---

### 3. Absolute Value on `R` and Non-Submultiplicative/Sup-1 Operator `\ell_2` Norm in `prop:V^*_bound` (`arXiv:2512.08601v1`, Section 4.1 `L826–834` & Appendix A.2 `L1731`)

- **Paper statement**: Proposition `prop:V^*_bound` (`L826–834`) defines `R = \max_{s \in S, a \in A} r(s, a)` without absolute values and bounds `\|V^*\|_{\tau, \infty} \le \frac{R \sqrt{W} \gamma^\tau}{1 - \gamma^\tau} (\frac{1}{\tau_{d+1}} - \frac{1}{\tau_0})`. In the proof (`L1731`), the paper writes `\|P_*^k\|_2 = \|P_*\|_2^k = 1` for the row-stochastic optimal transition matrix `P_*`.
- **Discrepancy**:
  1. **(3a)** In CO-derived MDPs (e.g., TSP/SPP where rewards are negative costs `-c_{ij}` and `-M`, while `r(s_\infty, a) = 0`), the un-absoluted maximum is `R_{\mathrm{raw}} = 0`, making the printed right-hand side `0` even when `\|V^*\|_{\tau, \infty} > 0`.
  2. **(3b)** A row-stochastic matrix `P_*` has `\|P_*\|_\infty = 1`, whereas its Euclidean operator norm `\|P_*\|_2` can exceed `1` (up to `\sqrt{|S|}`) and need not satisfy `\|P_*^k\|_2 = \|P_*\|_2^k`.
- **Machine-checked counterexamples & repair**:
  - Counterexamples: `erratum3a_prop_VStar_bound_raw_max_counterexample` and `erratum3b_op_two_norm_counterexample` (`Errata.lean`).
  - Repaired statement: `prop_VStar_bound` (`ValueBoundsAndNorms.lean`) uses `maxAbsReward r = \max_{s, a} |r(s, a)|` and proves both the sharper `W`-free bound `norm_undiscOptValue_le_tight` (via `\|P_*^k\|_\infty \le 1` and exact layer support) and the paper's `\sqrt{W}` bound `prop_VStar_bound`.

---

### 4. Affine Bias-`1` Constraint vs Unconstrained Weighted Pseudoinverse (`arXiv:2512.08601v1`, Section 4.4 `L1009–1013`)

- **Paper statement**: Section 4.4 (`L1009–1013`) defines affine parameterization via augmented parameters `\theta = (1, \bar{\theta}) \in \{1\} \times \mathbb{R}^N` with first feature column `(1, \dots, 1, 0)^\top`, and then states the closed-form `\sigma`-projection parameter as `\theta = \Phi_\sigma^\dagger V = (\Phi^\top \mathrm{diag}(\sigma) \Phi)^{-1} \Phi^\top \mathrm{diag}(\sigma) V`.
- **Discrepancy**: The unconstrained weighted least-squares formula `\Phi_\sigma^\dagger V` optimizes over all `\theta \in \mathbb{R}^{N+1}` rather than the affine slice `\theta_0 = 1`, so its 0-th coordinate generally differs from `1`.
- **Machine-checked counterexample & repair**:
  - Counterexample: `erratum4_affine_pseudoinv_biasOne_counterexample` (`Errata.lean`).
  - Repaired statements: `ProjectedValueIteration.lean` formalizes both the unconstrained full-space weighted pseudoinverse minimizer `isMinOn_univ_affine_weightedPseudoInv` and the affine slice (`\theta_0 = 1`) residual weighted pseudoinverse minimizer `isMinOn_biasOne_affine_weightedPseudoInv`.

---

### 5. Missing `+ 1` Term in `\frac{1}{1 - \gamma}` Bounds (`arXiv:2512.08601v1`, `lem:Vtheta_state_bound` `L1328`, `rem:fvi_consts` `L1333`, Appendix A.2 `L2121`)

- **Paper statement**: In the proof of Lemma `lem:Vtheta_state_bound` (`L2121`), the paper writes `\|\tilde{V}^* - V^*\|_{\tau, \infty} \le \frac{\gamma}{1 - \gamma} \|V^* - \Pi_\Theta^\sigma V^*\|_{\tau, \infty}`, propagating `\frac{\gamma}{1 - \gamma}` instead of `\frac{1}{1 - \gamma}` into `lem:Vtheta_state_bound` (`L1328`) and `\zeta_\kappa` in Remark `rem:fvi_consts` (`L1333`).
- **Discrepancy**: Proposition `prop:pvi` bounds `\|\tilde{V}^* - \Pi_\Theta^\sigma V^*\|_{\tau, \infty} \le \frac{\gamma}{1 - \gamma} \|V^* - \Pi_\Theta^\sigma V^*\|_{\tau, \infty}`. By the triangle inequality, bounding `\|\tilde{V}^* - V^*\|_{\tau, \infty}` adds `+ \|V^* - \Pi_\Theta^\sigma V^*\|_{\tau, \infty}`, yielding `\frac{\gamma}{1 - \gamma} + 1 = \frac{1}{1 - \gamma}`. When `\Theta = \{0\}` and `V^* \neq 0`, `\|\tilde{V}^* - V^*\|_{\tau, \infty} = \|V^*\|_{\tau, \infty} > \frac{\gamma}{1 - \gamma} \|V^*\|_{\tau, \infty}` for every `\gamma \in (0, 1/2)`.
- **Machine-checked counterexample & repair**:
  - Counterexample: `erratum5_Vtheta_state_bound_counterexample` (`Errata.lean`).
  - Repaired statements: `fviStateBoundConst`, `lem_Vtheta_state_bound`, and `zetaKappa` (`SAAConditions.lean`) use the exact `(1 / (1 - \gamma))` factor (`\tau_0 (1 + \gamma^\tau) / (1 - \gamma)`).

---

### 6. PGD Smoothness Constant, Initial Error Radius, Odd-`T` Horizon, and Hyperrectangle Covering Factor (`arXiv:2512.08601v1`, Section 4.7 `thm:fvi`, `L1295–1314`, `coro:fvi`, `L1349`)

- **Paper statements & discrepancies**:
  1. **(6a) PGD stepsize (`L1295`, `L2058–2061`)**: `thm:fvi` prescribes projected gradient descent stepsize `\eta_t \in (0, 1 / \kappa_t^*]`, where `\kappa_t^*` is the *function* Lipschitz constant of `f_t(\cdot, s)` (`lem:Shapiro_cond`). Standard `O(1/k)` PGD convergence (`Beck2023`, Theorem 9.16) requires stepsize `\eta_t \le 1 / L_{\nabla}`, where `L_{\nabla}` is the *gradient* Lipschitz smoothness constant. Even for a 1D linear value function on `[0, 1/10]`, `\eta = 1 / \kappa_t^*` can exceed `2 / L_{\nabla}` and cause PGD to oscillate permanently without converging.
  2. **(6b) Initial/truncation error radius `\rho` vs `\rho_{\mathrm{init}}` (`L1276`, `L1300`, `L2096–2101`)**: `thm:fvi` writes `\gamma^{T - t} \rho` in the finite-horizon bound assuming `\mathcal{V}_\Theta \subseteq B_\rho^\tau(0)`. However, the proof (`L2096`) bounds `\|V_{\tilde{\theta}_t} - \tilde{V}^*\|_{\tau, \infty}`, which for two elements of `B_\rho^\tau(0)` (or when `\tilde{V}^*` is outside `B_\rho^\tau(0)`) can be up to `2\rho` (or `\|L\|_{\tau, \infty} D_\Theta`), exceeding `\rho`.
  3. **(6c) Off-by-one parity in `coro:fvi` (`L1349`, `L2181–2185`)**: `coro:fvi` sets `T = \lceil a_0 \log_{1+\delta}((\rho + \rho') / \varepsilon) \rceil` and picks `t = \lfloor T / 2 \rfloor` (`L2181`). When `T` is odd (e.g. `T = 1`, `t = 0`), `t = (T - 1) / 2` has exponent `t = 0` on `\gamma'`, whereas the proof (`L2185`) requires both `T - t \ge (T - 1) / 2` and `t \ge (T - 1) / 2` with `T` large enough that `((T : \mathbb{R}) - 1) / 2 \ge \frac{1}{2} a_0 \log_{1+\delta}((\rho + \rho') / \varepsilon)` — adding `+ 1` to the ceiling (`fviCoroHorizon`) repairs odd `T` (`T = 1` becomes `T = 2`, `t = 1`).
  4. **(6d) Hyperrectangle covering-net constant `\nu = 2 / \sqrt{N}` vs `\nu = 2` (`L1311`)**: The remark on `L1311` states that an axis-aligned hyperrectangle `\Theta = \prod_{i=1}^N [a_i, b_i]` has Euclidean covering constant `\nu = 2 / \sqrt{N}` in `( \nu D_\Theta / \delta )^N`. Because `D_\Theta = \sqrt{N}(b - a)` in `\ell_2`, `( \frac{2}{\sqrt{N}} D_\Theta / \delta )^N = ( 2(b - a) / \delta )^N` counts coordinate grid cells of side `\delta`, whose `\ell_\infty` radius is `\delta / 2` (`\ell_\infty` cover) but whose Euclidean `\ell_2` radius is `\sqrt{N} \delta / 2`. Covering in Euclidean norm requires grid spacing `\delta / \sqrt{N}`, giving `\nu = 2`.
- **Machine-checked counterexamples & repairs**:
  - Counterexamples: `erratum6a_pgd_stepsize_counterexample`, `erratum6b_init_error_bound_counterexample`, `erratum6c_coro_fvi_odd_T_counterexample` (`Errata.lean`), and `not_exists_eucl_covering_net_hyperrectBox_two_div_sqrt` (`FVIConvergence.lean`, proving via Lebesgue volume comparison on `[0, 1]^{100}` at `\delta = 1/2` that no Euclidean cover of size `\le ((2/\sqrt{100}) D_\Theta / \delta)^{100} = 4^{100}` exists).
  - Repaired statements:
    - `PGD.pgdIter_sub_le_half_eps`, `affineGradLip`, and `thm_fvi_affine_pgd` (`FVIConvergence.lean`, `FVIMainTheorems.lean`) use explicit `TauCeti.HasLipschitzGrad` smoothness `0 < \eta \land \eta \cdot \mathrm{affineGradLip}\,\varphi \le 1`.
    - `thm_fvi` (`FVIMainTheorems.lean`) parameterizes the uniform bound `\forall \theta \in \Theta, \|V_\theta - \tilde{V}^*\|_{\tau, \infty} \le \rho_{\mathrm{init}}` (supplied generically by `tauNorm_sub_pviLimit_le_diam` as `\|L\|_{\tau, \infty} D_\Theta` or by `dist_val_le_two_rho` as `2\rho`).
    - `fviCoroHorizon` and `coro_fvi` (`FVIComplexity.lean`) use `\mathrm{Int.toNat}\,\lceil a_0 \log_{1+\delta}((\rho_{\mathrm{init}} + \rho')/\varepsilon)\rceil + 1` (and eliminate the unnecessary `\varepsilon_0 < 1/4` restriction via `1 / \sqrt{\varepsilon_t}`).
    - `exists_covering_net_hyperrectBox` and `exists_linf_covering_net_hyperrectBox` (`FVIConvergence.lean`) prove both the `\nu = 2` Euclidean covering bound and the `\nu = 2 / \sqrt{N}` `\ell_\infty` covering bound on `[a, b]^N`.
