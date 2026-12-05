# Dynamically Weighted ADMM Framework for Byzantine Resilience (`arXiv:2508.11572v1`)

Formalization in Lean 4 of the theoretical framework, supporting lemmas, error-free global convergence theorem, Byzantine-resilient boundedness theorem, and dynamic trust-weight rule from Vishnu Vijay, Kartik A. Pant, Minhyun Cho, and Inseok Hwang, *"A Dynamically Weighted ADMM Framework for Byzantine Resilience"* (`arXiv:2508.11572v1`).

## Formalization Notes

The notes below record minor statement discrepancies identified while formalizing Vishnu Vijay, Kartik A. Pant, Minhyun Cho, and Inseok Hwang, *"A Dynamically Weighted ADMM Framework for Byzantine Resilience"* (`arXiv:2508.11572v1`).

### 1. Positive Definiteness and Nullspace of the Laplacian Multiplier $M^k$

- **Source location**:
  - `sections/4_proposed_alg.tex`, line 54 (Equation (5)): *"Additionally, we define an update rule for the Laplacian matrices below for a positive definite matrix $M^k \in \mathbb{R}^{N \times N}$: $L_{+/-}^{k+1} = L_{+/-}^k M^k = L_{+/-}^0 M_0^k$ ... It is noted that $\text{null}(M^k) = \text{span}(\mathbf{1})$ so $L_-^{k+1}$ maintains the properties of the signed Laplacian matrix."*
  - `sections/5_boundedness_result.tex`, Theorem 1 (line 140) and Theorem 2 (line 225): *"$\alpha^k I \succeq M^k \succ 0$ for $\alpha^k \in \mathbb{R}$, and $\text{null}(M^k) = \text{span}(\mathbf{1})$ $\forall k \in \mathbb{Z}^+$"*.
- **Note**: On any nonempty vertex set $\mathcal{V}$ ($N \ge 1$), $\mathbf{1} \ne 0$. If $M^k \succ 0$ (positive definite), then $\mathbf{1}^\top M^k \mathbf{1} > 0$, so $M^k \mathbf{1} \ne 0$ and $\mathrm{null}(M^k) = \{0\} \ne \mathrm{span}(\mathbf{1})$. Conversely, if $\mathrm{null}(M^k) = \mathrm{span}(\mathbf{1})$, then $M^k \mathbf{1} = 0$, so $M^k$ is singular ($M^k \nsucc 0$), $(M_0^{k-1})^{-1}$ (used in the block metric $G^k = \mathrm{diag}((M_0^{k-1})^{-1}, L_+^k)$ in lines 168 and 241) does not exist for $k \ge 1$, and $L_+^k \mathbf{1} = L_+^0 M_0^{k-1} \mathbf{1} = 0$, preventing $L_+^k$ from being positive definite (line 199).
- **Counterexample**: Formalized in `Papers.arxiv_2508_11572.not_exists_posDef_and_mulVec_one_eq_zero` (`Papers/arxiv-2508.11572/Examples.lean`), proving that no matrix $M \in \mathbb{R}^{3 \times 3}$ on the triangle network $K_3$ can simultaneously satisfy `M.PosDef` and `M *ᵥ 1 = 0`.
- **Formalization resolution**: In Lemma 4 (`dualFactorSeq_succ_sub_star`) and Theorems 1–2 (`error_free_convergence_to_optimal`, `byzantine_honest_step_diff_tendsto_zero`), the condition $\mathrm{null}(M^k) = \mathrm{span}(\mathbf{1})$ is replaced by the invariant-eigenspace condition $M^k \mathbf{1} = c_k \mathbf{1}$ with $c_k \ne 0$ (e.g., $c_k = 1$), which preserves $\mathrm{null}(L_-^{k+1}) = \mathrm{null}(L_-^0 M_0^k) = \mathrm{span}(\mathbf{1})$ while keeping $M^k$ positive definite and invertible.

### 2. Shared Full-Graph Laplacian Multiplier vs. Byzantine Isolation in Theorem 2

- **Source location**:
  - `sections/5_boundedness_result.tex`, Theorem 2 (lines 225–258).
- **Note**: Theorem 2 simultaneously assumes that (i) $L_{\pm}^{k+1} = L_{\pm}^k M^k$ with a shared matrix $M^k$ across the full vertex set $\mathcal{V}$, (ii) $L_+^k \succeq \beta I$ on $\mathcal{V}$ for some $\beta > 0$, and (iii) all edges incident to Byzantine nodes $\mathcal{B}$ are zeroed out ($a^k_{ij} = 0$ whenever $i \in \mathcal{B}$ or $j \in \mathcal{B}$) from some iteration $k'$ onward. However, once a node $b \in \mathcal{B}$ is isolated at iteration $k'$, its weighted degree $d^{k'}_{bb}$ and incident edge weights vanish, so $(L_+^{k'})_{bb} = 0$ and column $b$ of both $L_-^{k'}$ and $L_+^{k'}$ is identically zero. Consequently, $L_+^{k'} - \beta I \nsucceq 0$ on the full vertex set $\mathcal{V}$ for any $\beta > 0$ (and on any connected graph with $|\mathcal{V}| \ge 2$, $L_-^0 v = L_+^0 v = 0$ forces $2 D^0 v = 0 \implies v = 0$ for column $b$ of $M_0^{k'-1}$, making $M_0^{k'-1}$ singular).
- **Counterexample**: Formalized in `Papers.arxiv_2508_11572.not_exists_shared_laplacian_multiplier_with_byzantine_isolation` (`Papers/arxiv-2508.11572/Examples.lean`), proving on the complete 4-vertex network $K_4$ with $\mathcal{B} = \{3\}$ that `IsByzantineIsolatedAt m w k'` makes `(signlessLaplacian w k' - beta • 1).PosSemidef` impossible for every `beta > 0`.
- **Formalization resolution**: In `honest_subgraph_dwadmm_from_isolation`, `byzantine_honest_sum_energy_step_diff_le`, and `byzantine_honest_step_diff_tendsto_zero` (`Papers/arxiv-2508.11572/ByzantineResilience.lean`), we prove that once $\mathcal{B}$ is isolated for $k \ge k'$, the honest nodes' iterates $(X_{\mathcal{H}}^{k'+t}, \Lambda_{\mathcal{H}}^{k'+t})$ evolve identically to error-free DW-ADMM on the induced honest subgraph $\mathcal{H} = G[\mathcal{V} \setminus \mathcal{B}]$, and state the Laplacian multiplier $M_{\mathcal{H}}^t$ and spectral lower bounds ($P_{\mathcal{H}}^t \succeq \alpha^{-1} I$, $L_{+,\mathcal{H}}^t \succeq \beta I$, with $\mathcal{H}$ connected and non-bipartite) on $\mathcal{H}$.

### 3. Symmetry, Commutativity, Monotonicity, and Limit Pass in Theorems 1–2

- **Source location**:
  - `sections/5_boundedness_result.tex`, Theorem 1 (lines 163–213) and Theorem 2 (lines 234–263).
- **Note**:
  1. Rewriting the cross term $\langle X^{k+1} - X^*, -(\Lambda^{k+1} - \Lambda^*) \rangle$ as $\langle Y^{k+1} - Y^*, (M_0^{k-1})^{-1}(Y^k - Y^{k+1}) \rangle$ and applying the three-point inner-product polarization identity to $G^k = \mathrm{diag}((M_0^{k-1})^{-1}, L_+^k)$ requires $(M_0^{k-1})^{-1}$ and $L_+^k = L_+^0 M_0^{k-1}$ to be symmetric and $M_0^{k-1}$ to commute with $N = (L_-^0)^{1/2}$.
  2. Summing $\|Q^k - Q^*\|_{G^k}^2 - \|Q^{k+1} - Q^*\|_{G^k}^2$ across $k \ge 0$ (lines 178–179 and 245–248) telescopes directly when $G^{k+1} \preceq G^k$ (so $\|Q^{k+1} - Q^*\|_{G^{k+1}}^2 \le \|Q^{k+1} - Q^*\|_{G^k}^2$), and passing to a stationary limit $(\hat{X}, \hat{Y})$ in lines 206–213 requires $(X^k, Y^k, M_0^{k-1})$ to converge to a stationary triple $(\hat{X}, \hat{Y}, \hat{M})$ with $\hat{M} \succ 0$ commuting with $N$.
- **Formalization resolution**: These structural compatibility, metric-monotonicity, uniform spectral-bound, and limit-point hypotheses are stated explicitly in `block_energy_descent_step`, `sum_block_energy_step_diff_le`, `tendsto_error_free_step_diff_zero`, `error_free_convergence_to_optimal`, `byzantine_honest_sum_energy_step_diff_le`, and `byzantine_honest_step_diff_tendsto_zero`.

### 4. Honest-Subgraph Dual Initialization and Optimal Solution Set in Theorem 2

- **Source location**: `sections/5_boundedness_result.tex`, Assumption 3 and Theorem 2 (lines 225–263).
- **Note**: Decoupling Theorem 2 to the induced honest subgraph $\mathcal{H} = G[\mathcal{V} \setminus \mathcal{B}]$ from the isolation iteration $k'$ onward introduces two additional adjustments in `byzantine_honest_step_diff_tendsto_zero` (`Papers/arxiv_2508_11572/ByzantineResilience.lean`):
  1. **Honest-subgraph dual range initialization (`hdual_init`)**: When isolation occurs at $k' = 0$, $\Lambda_{\mathcal{H}}^0 = 0 = N_{\mathcal{H}} Y_0$ holds trivially with $Y_0 = 0$. When isolation occurs at $k' > 0$, earlier iterations $k < k'$ use the full-graph Laplacian $L_-^k$ rather than $L_{-,\mathcal{H}}^0$, so $\Lambda_{\mathcal{H}}^{k'}$ is not automatically in $\mathrm{range}(N_{\mathcal{H}})$; the theorem therefore assumes `hdual_init : honestRows m (traj.dual k') = signedLapSqrt (honestSubgraph G m) * Y0`.
  2. **Honest-network optimal solution assumption (`HasBoundedOptimalSolution (honestObj f m)`)**: Assumption 3 in the paper (`HasBoundedOptimalSolution f`) posits a bounded consensual minimizer for the full-network objective $\sum_{i \in \mathcal{V}} f_i(x_i)$. Since Theorem 2 proves convergence on the honest subgraph $\mathcal{H}$, `byzantine_honest_step_diff_tendsto_zero` replaces `HasBoundedOptimalSolution f` with `HasBoundedOptimalSolution (honestObj f m)` for the honest-node objective $\sum_{i \in \mathcal{H}} f_i(x_i)$.

### 5. Trust-Weight Function Argument List in Section VI

- **Source location**: `sections/6_sim_results.tex`, lines 21–28.
- **Note**: Equation (15) writes $g(\alpha, \tau, \phi^k_{ij}) = \frac{\alpha}{\|\phi^k_{ij}\| + \alpha}$, listing $\tau$ as a formal argument of $g$ even though $\tau$ enters only in the thresholding comparison $g(\alpha, \phi^k_{ij}) > \tau$. In `Papers/arxiv-2508.11572/Defs.lean` (`trustWeight`), $g$ is parameterized cleanly by $(\alpha, \phi)$ and thresholded by $\tau$ in `dynamicEdgeWeight`.

## Source & Attribution

- **Title**: *A Dynamically Weighted ADMM Framework for Byzantine Resilience*
- **Author(s)**: Vishnu Vijay, Kartik A. Pant, Minhyun Cho, Inseok Hwang
- **Copyright**: Copyright © 2025 Vishnu Vijay, Kartik A. Pant, Minhyun Cho, Inseok Hwang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.11572 (`arXiv:2508.11572v1`); DOI: https://doi.org/10.1109/LCSYS.2025.3635522; arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: All definitions, standing assumptions, supporting lemmas, and main convergence/boundedness theorems from Sections III–V of `arXiv:2508.11572v1` are formalized, together with the Section VI dynamic trust-weight rule and concrete intended-domain instantiations on the non-bipartite triangle network $K_3$ (`error_free_convergence_nonvacuous_on_K3`) and the 4-vertex network $K_4$ with a Byzantine node (`byzantine_theorem2_nonvacuous_on_K4`). Numerical Monte Carlo experiments (Figures 1–2 in Section VI) are not simulated, while the exact mathematical properties of the Section VI trust function $g(\alpha, \phi) = \alpha / (\|\phi\|_2 + \alpha)$, thresholded edge weights, and cumulative constraint deviation recursion $\Phi^{k+1} = \Phi^k + L_-^k (Z^k)^{\circ 2}$ are proved.
- **Statement discrepancies**: Two hypotheses in Theorems 1–2 and Equation (5) have minor algebraic tensions in the preprint (requiring both $M^k \succ 0$ and $\mathrm{null}(M^k) = \mathrm{span}(\mathbf{1})$, and requiring a full-graph shared multiplier $M^k$ with $L_+^k \succeq \beta I$ after Byzantine nodes $\mathcal{B}$ are isolated). These discrepancies and machine-checked counterexamples (`not_exists_posDef_and_mulVec_one_eq_zero`, `not_exists_shared_laplacian_multiplier_with_byzantine_isolation`) are documented in `## Formalization Notes`.

## Module Overview

| Module | Contents |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2508_11572/Defs.lean) | Dynamic edge weights (`DynamicEdgeWeights`), time-varying signed/signless Laplacians (`L_-^k`, `L_+^k`), Frobenius matrix-weighted energy, Byzantine threat model, distributed consensus optimization (Equation (1)), standing Assumptions 1–4, node-level & matrix-level DW-ADMM updates (Equation (4)), and multiplicative Laplacian update rule (Equation (5)). |
| [`SupportingLemmas.lean`](Papers/arxiv_2508_11572/SupportingLemmas.lean) | Positive-semidefinite Laplacian square root `N = (L_-^0)^{1/2}`, positive definiteness of `L_+^0` on connected non-bipartite graphs, range characterization of `L_-^0`, and Supporting Lemmas 1–4 (Equations (6)–(7), (10)–(11)). |
| [`Convergence.lean`](Papers/arxiv_2508_11572/Convergence.lean) | Perturbed convexity inequality (Equation (14)), three-point block Lyapunov energy descent, telescoping partial-sum bounds, vanishing of consecutive step differences, Theorem 1 (error-free convergence to a global consensual optimal solution), and joint non-vacuity on `K_3`. |
| [`ByzantineResilience.lean`](Papers/arxiv_2508_11572/ByzantineResilience.lean) | Byzantine node isolation analysis, vanishing of the perturbation inner product `\mathcal{E}^{k+1}`, honest-subgraph decoupling, and Theorem 2 (boundedness and honest-node convergence under Byzantine threat). |
| [`Examples.lean`](Papers/arxiv_2508_11572/Examples.lean) | Section VI trust-weight bounds and constructor (`dynamicEdgeWeightsOfThreshold`), intended-domain joint non-vacuity on `K_3` and `K_4`, and the `## Formalization Notes` counterexamples (`not_exists_posDef_and_mulVec_one_eq_zero`, `not_exists_shared_laplacian_multiplier_with_byzantine_isolation`). |

## Source Correspondence

| Source Reference (`arXiv:2508.11572v1`) | Lean Declaration(s) (`Papers.arxiv_2508_11572`) |
|:--- |:--- |
| Section III-B, `A^k, D^k, L_-^k, L_+^k` | `DynamicEdgeWeights`, `weightedAdjMatrix`, `weightedDegMatrix`, `signedLaplacian`, `signlessLaplacian` |
| Section III-C–D, Equation (1), `Z^k = X^k + E^k` | `ByzantineModel`, `collectiveObj`, `IsConsensual`, `IsOptimalConsensual`, `IsValidByzantineTrajectory` |
| Section IV, Equation (4) | `IsNodeLevelDWADMM`, `IsMatrixLevelDWADMM`, `isNodeLevelDWADMM_iff_isMatrixLevelDWADMM` |
| Section IV, Equation (5) | `prevCumUpdate`, `cumUpdate`, `IsLaplacianUpdateRule` |
| Assumption 1 | `IsNonBipartiteGraph`, `posDef_signlessLapMatrix_of_connected_nonBipartite` |
| Assumption 2 | `IsHonestSubgraphConnected` |
| Assumption 3 | `HasBoundedOptimalSolution` |
| Assumption 4 | `IsConvexSmoothLocalObj`, `collectiveGrad_monotone` |
| Lemma 1 (Equations (6a)–(6b)) | `dualFactorSeq`, `dualFactorSeq_succ`, `dualFactorSeq_eq_sum`, `dual_eq_signedLapSqrt_mul_dualFactorSeq` |
| Lemma 2 (Equation (7)) | `signlessLaplacian_sub_received_eq` |
| Lemma 3 (Equations (10a)–(10b)) | `exists_dualFactorStar_first_order_opt`, `lapMatrix_mul_eq_zero_of_isConsensual`, `signedLaplacian_mul_eq_zero_of_isConsensual` |
| Lemma 4 (Equation (11)) | `dwadmm_shifted_grad_eq`, `dualFactorSeq_succ_sub_star` |
| Theorem 1 (Equation (14)) | `convexity_lyapunov_bound`, `block_energy_descent_step`, `tendsto_error_free_step_diff_zero`, `error_free_convergence_to_optimal`, `error_free_convergence_nonvacuous_on_K3` |
| Theorem 2 | `byzantinePerturbationTerm_eq_zero_of_isolated`, `honest_subgraph_dwadmm_from_isolation`, `byzantine_honest_sum_energy_step_diff_le`, `byzantine_honest_step_diff_tendsto_zero`, `byzantine_theorem2_nonvacuous_on_K4` |
| Section VI, trust rule & `\Phi^k` | `trustWeight`, `dynamicEdgeWeight`, `hadamardSq`, `IsCumDeviationSeq`, `dynamicEdgeWeightsOfThreshold` |
