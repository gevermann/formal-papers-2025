# Solving Large Multicommodity Network Flow Problems on GPUs (`arXiv:2501.17996`)

Lean 4 formalization of the mathematical model, existence and uniqueness results, variational and
projection optimality conditions, optimality residual, proximal operators, primal-dual
saddle-point formulation, over-relaxed PDHG convergence, adaptive step-size spectral bound, and
`PDMCF` algorithm from Fangzhao Zhang and Stephen Boyd, *Solving Large Multicommodity Network Flow
Problems on GPUs* (`arXiv:2501.17996v2`, dated 2025-04-03).

## Formalization Notes

Source: Fangzhao Zhang and Stephen Boyd, *Solving Large Multicommodity Network Flow Problems on GPUs*, `arXiv:2501.17996v2` (dated 2025-04-03).

### Section 1.1 (`flow_paper.tex`, lines 185–190): Inada Boundary Condition for Superlevel Compactness and Existence

- **Compiled Location**: Section 1.1 ("Multicommodity network flow problem"), paragraph *"Existence and uniqueness of solution"*, lines 185–190 of `flow_paper.tex` in `arXiv:2501.17996v2` (dated 2025-04-03).
- **Statement in Source**: Under the standing assumptions in Section 1.1 (that each edge utility $u_{ij} : (0, \infty) \to \mathbb{R}$ for $i \neq j$ is strictly concave, strictly increasing, and continuously differentiable on $(0, \infty)$), the paper adds the constraint $U(T) \ge U^{\mathrm{sp}}$ and states: *"With this addition, the feasible set is compact. It follows that the MCF problem (1) always has solution."*
- **Note**: Without a boundary condition preventing $U(T)$ from remaining bounded from below as one or more off-diagonal traffic entries $T_{ij} = (-F A^\top)_{ij}$ approach $0^+$ (such as the Inada condition $\lim_{s \to 0^+} u_{ij}(s) = -\infty$), the superlevel set
  $$\{F \in \mathcal{F} \mid -F A^\top \in \mathcal{T},\; U(-F A^\top) \ge U^{\mathrm{sp}}\}$$
  need not be closed in $\mathbb{R}^{n \times m}$ and the optimization problem need not attain its supremum over $\mathcal{T} = \{T \in \mathbb{R}^{n \times n} \mid T_{ii} = 0,\; T_{ij} > 0 \text{ for } i \neq j\}$.
- **Counterexample (`Papers.arxiv_2501_17996.McfExistence`)**:
  - Consider the strongly connected directed $3$-cycle on $V = \mathrm{Fin}\,3$ with edges $0 \to 1$, $1 \to 2$, $2 \to 0$ of unit capacity $c_e = 1$, and smooth strictly concave strictly increasing utilities $u_{ij}(s) = w_{ij} \log(s + 1)$ on $(0, \infty)$ with weights $w_{10} = w_{21} = w_{02} = 10$ on single-edge pairs and $w_{20} = w_{01} = w_{12} = 1$ on two-edge pairs.
  - For every $\varepsilon \in (0, 1/2)$, the feasible interior flow sending $1 - 2\varepsilon$ along each single-edge pair and $\varepsilon$ along each two-edge pair achieves $T_{10} = T_{21} = T_{02} = 1 - 2\varepsilon > 0$ (so $T_{10} + 1 = T_{21} + 1 = T_{02} + 1 = 2 - 2\varepsilon$) and $T_{20} = T_{01} = T_{12} = \varepsilon > 0$, with utility $30 \log(2 - 2\varepsilon) + 3 \log(1 + \varepsilon) \to 30 \log 2$ as $\varepsilon \to 0^+$.
  - However, every feasible flow $F \in \mathcal{F}$ with $-F A^\top \in \mathcal{T}$ has utility strictly less than $30 \log 2$, and the sequence of interior flows converges as $\varepsilon \to 0^+$ to a boundary flow whose traffic matrix has $T_{20} = T_{01} = T_{12} = 0 \notin \mathcal{T}$.
  - Formalized in `Papers.arxiv_2501_17996.McfExistence` by:
    - `cycleThree_not_isCompact_mcfSuperlevel_logOneAdd` (the superlevel set at the uniform interior threshold fails to be compact);
    - `cycleThree_not_exists_isMcfOptimal_logOneAdd` (no feasible flow satisfies `IsMcfOptimal`).
- **Repair (`Papers.arxiv_2501_17996.McfExistence`)**:
  - Adding the Inada boundary hypothesis `∀ i j, i ≠ j → Tendsto (u i j) (𝓝[>] 0) atBot` ($\lim_{s \to 0^+} u_{ij}(s) = -\infty$, satisfied by the paper's primary weighted logarithmic utility family $w_{ij} \log s$ in Section 2.3, though not by bounded-below utilities such as the weighted power utility $w_{ij} s^\gamma$ with $\gamma \in (0, 1)$) forces every superlevel set $\{F \in \mathcal{F} \mid -F A^\top \in \mathcal{T},\; r \le U(-F A^\top)\}$ to be closed and bounded in $\mathbb{R}^{n \times m}$, restoring superlevel compactness (`isCompact_mcfSuperlevel`) and existence of an optimal flow (`exists_isMcfOptimal`).

## Source & Attribution

- **Title**: *Solving Large Multicommodity Network Flow Problems on GPUs*
- **Author(s)**: Fangzhao Zhang, Stephen Boyd
- **Copyright**: Copyright © 2025 Fangzhao Zhang and Stephen Boyd (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.17996v2 (`arXiv:2501.17996v2`, dated 2025-04-03; arXiv math.OC)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

### Paper Modules (`namespace Papers.arxiv_2501_17996`)

- [`Papers/arxiv_2501_17996.lean`](Papers/arxiv_2501_17996/) (`Papers.arxiv_2501_17996`): Public re-export umbrella for all formalization modules.
- [`Papers/arxiv_2501_17996/NetworkMcf.lean`](Papers/arxiv_2501_17996/NetworkMcf.lean) (`Papers.arxiv_2501_17996.NetworkMcf`): Section 1 destination-aggregated all-pairs multicommodity network flow (MCF) formulation, matrix–vector space equivalences (`flowToMat`, `trafficToMat`), flow-conservation linear operator $K(F) = -F A^\top$ (`mcfFlowOp`) and its operator norm bound $\|K\|_2 \le \sqrt{2 d_{\max}}$, feasible flow set $\mathcal{F}$ (`mcfFeasibleFlows`), Euclidean feasible flow projection $\Pi$ (`mcfFlowProj`), utility objective $U$ (`mcfUtility`), and optimality predicates (`IsMcfOptimal`, `IsMcfPairOptimal`).
- [`Papers/arxiv_2501_17996/McfExistence.lean`](Papers/arxiv_2501_17996/McfExistence.lean) (`Papers.arxiv_2501_17996.McfExistence`): Section 1.1 shortest-path strictly interior feasible flow construction (`exists_uniform_interior_feasible_flow`, `exists_strictly_interior_feasible_flow`), utility superlevel compactness under the Inada boundary condition (`isCompact_mcfSuperlevel`), existence of optimal flows (`exists_isMcfOptimal`), uniqueness of the optimal traffic matrix (`unique_traffic_of_isMcfOptimal`), non-uniqueness of optimal flows on parallel-arc networks (`exists_two_distinct_isMcfOptimal_log`), and boundary counterexamples without the Inada condition (`cycleThree_not_isCompact_mcfSuperlevel_logOneAdd`, `cycleThree_not_exists_isMcfOptimal_logOneAdd`).
- [`Papers/arxiv_2501_17996/OptimalityResidual.lean`](Papers/arxiv_2501_17996/OptimalityResidual.lean) (`Papers.arxiv_2501_17996.OptimalityResidual`): Section 1.2 objective gradient $G = U' A$ (`mcfFlowGrad`), variational first-order optimality characterization on $\mathcal{F} \cap \{F \mid -F A^\top \in \mathrm{cl}(\mathcal{T})\}$ (`isMcfOptimal_iff_inner_grad_nonneg`), projection-based optimality characterization (`isMcfOptimal_of_mcfFlowProj_grad_eq_smul`, `exists_proj_grad_eq_smul_of_isMcfOptimal`), and closed-form optimality residual $r(Q)$ (`mcfOptResidual`, `isMcfOptimal_iff_exists_mcfOptResidual_eq_zero`).
- [`Papers/arxiv_2501_17996/UtilityProx.lean`](Papers/arxiv_2501_17996/UtilityProx.lean) (`Papers.arxiv_2501_17996.UtilityProx`): Sections 2.1 and 2.3 Fenchel conjugates and proximal operators for separable extended-real negative utilities $(-U)^*$ (`mcfExtNegUtility`, `proximalMap_fenchelConjugate_mcfExtNegUtility_self`, `proximalMap_fenchelConjugate_mcfExtNegUtility_ne`), weighted logarithmic utility $w_{ij} \log s$ (`weightedLogUtil`, `fenchelConjugate_uExtNeg_weightedLogUtil`, `proximalMap_fenchelConjugate_uExtNeg_weightedLogUtil`), and weighted $\alpha$-power utility $w_{ij} s^{1-\alpha}/(1-\alpha)$ (`weightedPowerUtil`, `proximalMap_fenchelConjugate_uExtNeg_weightedPowerUtil`).
- [`Papers/arxiv_2501_17996/PdmcfAlgorithm.lean`](Papers/arxiv_2501_17996/PdmcfAlgorithm.lean) (`Papers.arxiv_2501_17996.PdmcfAlgorithm`): Section 2 and Appendix A full and reduced Lagrangians $\mathcal{L}(T, F; Y)$ and $\hat{\mathcal{L}}(F; Y)$ (`mcfFullLagrangian`, `mcfReducedLagrangian`), saddle-point equivalence and existence (`isMcfPairOptimal_of_isMcfFullLagrangianSaddle`, `exists_isMcfFullLagrangianSaddle_of_isMcfOptimal`, `isMcfOptimal_of_isMcfReducedLagrangianSaddle`, `exists_isMcfReducedLagrangianSaddle`), fixed-parameter over-relaxed PDHG convergence (`tendsto_pdmcfFixedIter`) and optimality-residual convergence $r(F^{k-1/2} + \alpha Y^k A) \to 0$ (`tendsto_mcfOptResidual_pdmcfFixedIter`), adaptive step-size updates (`pdmcfStepSizes`, `pdmcfPrimalWeightUpdate`), Laplacian eigenvalue bound $\lambda_{\max}(A A^\top) \le 2 d_{\max}$ (`maxLapEigenvalue_le_two_mul_maxDegree`), `PDMCF` algorithm (`pdmcfAdaptiveIter`, `pdmcfStoppingTest`), and the Held–Wolfe–Crowder sorted-threshold simplex projection bridge (`flowCol_mcfFlowProj_apply_eq_sorted`).

### Supporting `PaperLib` Modules

- `PaperLib.Optimization.BoxProjection.BudgetSimplex` (`namespace BoxProjection`): Euclidean projection onto the nonnegative budget simplex $\{x \ge 0 \mid \sum_i x_i \le c\}$ and equivalence with the Held–Wolfe–Crowder descending-sort threshold formula.
- `PaperLib.Combinatorics.Network.DirectedLaplacian` (`namespace DirectedGraph`): Directed incidence matrix $A$, node degree $d_{\max}$, graph Laplacian $A A^\top$, spectral norm identity $\|A\|_2^2 = \lambda_{\max}(A A^\top)$, degree bound $\|A\|_2 \le \sqrt{2 d_{\max}}$, and unit directed-path flows.
- `PaperLib.Analysis.Optimization.OverrelaxedPdhg` (`namespace Optimization`): General operator-splitting primal-dual Lagrangian $\hat{\mathcal{L}}(x; y) = f(x) + \langle K x, y \rangle - g^*(y)$, saddle-point equivalences, Fejér-monotone Lyapunov energy decay, and convergence of over-relaxed primal-dual hybrid gradient (PDHG) iterates for $\tau \in (0, 2)$ and $\alpha \beta \|K\|^2 < 1$.

## Scope & Verification Notes

- **Axioms**: Every theorem and lemma is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.
- **Scope**: All mathematical definitions, constructions, optimality characterizations, proximal formulas, saddle-point theorems, spectral bounds, and algorithm convergence guarantees in Sections 1–2 and Appendix A of `arXiv:2501.17996v2` are formalized. Section 3 ("Numerical experiments") reports empirical GPU/CPU runtime benchmarks and plots without mathematical theorems and is outside the theorem formalization scope.
- **Formalization notes**: See `## Formalization Notes` for the Inada boundary condition $\lim_{s \to 0^+} u_{ij}(s) = -\infty$ needed for superlevel compactness and solution existence in Section 1.1.
