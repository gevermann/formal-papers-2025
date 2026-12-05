# Formalization of `arXiv:2508.01100`

## Source & Attribution

- **Title**: *Benders Decomposition using Graph Modeling and Multi-Parametric Programming*
- **Author(s)**: Parth Brahmbhatt, David L. Cole, Victor M. Zavala, Styliani Avraamidou
- **Copyright**: Copyright © 2025 Parth Brahmbhatt, David L. Cole, Victor M. Zavala, Styliani Avraamidou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.01100 (`arXiv:2508.01100`, 2025-08-01); arXiv `math.OC`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, bridges, theorems, and counterexamples in [Papers/arxiv_2508_01100.lean](Papers/arxiv_2508_01100/) are formalized in Lean 4 (`Papers.arxiv_2508_01100`) **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.

- **Formalized content (Sections 2.1–2.5 and 3.1–3.4)**:
  - Hypergraph `OptiGraph` modeling abstraction, hyperedge locality, and two-level star-graph reduction for structured block-separable LPs.
  - Copy-variable Benders subproblems, dual feasibility bridges, global Benders cut validity, multi-cut versus aggregated single-cut lower-bound dominance, and Algorithm 1 monotonicity and $\varepsilon$-optimality guarantees.
  - General multiparametric programming and mp-LPs, polyhedral parameter domains, KKT characterization, and piecewise-affine critical-region partitions.
  - Scenario-dependent Benders subproblem mp-LP embedding, active-set equality KKT sensitivity, the exact pointwise **Cut Equivalence Theorem** between classical Benders cuts and mp-surrogate cuts, value-function differentiability on critical-region interiors, and Algorithm 2 iteration equivalence.
  - Two-stage stochastic capacity-expansion planning MILP, temporal separability, relatively complete recourse, multi-cut dominance, shared single-period mp-LP surrogate equivalence, `OptiGraph` instantiation, Tables 1–3 numerical parameters, and a joint 4×4 invertible active-set non-vacuity witness.
  - Three formulation discrepancies in `main.tex` documented with compiling Lean counterexamples and repaired formulations in [Formalization Notes](#formalization-notes).
- **Outside formal scope**: Julia/Python software engineering implementations (`Plasmo.jl`, `PlasmoBenders.jl`, `PPOPT`, `HiGHS`, `Gurobi`) and empirical runtime plots/experiments (Section 2.4.2, Section 3.4 solver benchmarks, and Section 4).

## Module & Source Mapping

| Source Section / Element | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Sec. 2.1, Fig. 1 (`eq:optigraph`) | [`OptiGraphAndBenders.lean`](Papers/arxiv_2508_01100/OptiGraphAndBenders.lean) | `OptiGraph`, `OptiGraph.DependsOnlyOnEdgeNodes`, `OptiGraph.optVal` |
| Sec. 2.2, Fig. 2, Alg. 1 (`eq:BD`, `eq:BD_master`, `eq:BD_sub`) | [`OptiGraphAndBenders.lean`](Papers/arxiv_2508_01100/OptiGraphAndBenders.lean) | `StructuredBendersLP`, `StructuredBendersLP.toOptiGraph_optVal_eq`, `StructuredBendersLP.monolithic_optVal_eq_recourse_optVal`, `PolyhedralSubproblem.isBendersCut_classicalCut`, `singleCutMasterLowerBound_le_multiCutMasterLowerBound`, `BendersIterate` |
| Sec. 2.3 (`eq: mpproblem`, `eq: mpLPproblem`, `eq: mpSol`) | [`MultiparametricLP.lean`](Papers/arxiv_2508_01100/MultiparametricLP.lean) | `GeneralMPProblem`, `MPLPProblem`, `MPLPProblem.isConvexPolyhedron_paramSet`, `MPLPProblem.isPrimalOptimal_of_isKKTPoint`, `MPLPProblem.exists_isKKTPoint_of_isPrimalOptimal`, `CriticalRegionPiece`, `isPiecewiseAffineOn_of_criticalPartition` |
| Sec. 2.4–2.5, Alg. 2 (`eq:BD_sub_scen`, `eq:BD_sub_scen_mp`, `eq:Benders_cut_mp`, `eq: mpLPproblem_active_set`) | [`CutEquivalence.lean`](Papers/arxiv_2508_01100/CutEquivalence.lean) | `ScenarioSubproblem`, `ScenarioSubproblem.toMPLPProblem_optVal_eq`, `activeSet_isKKTPoint_and_optimal`, `activeSet_dual_eq_mpGradient`, `cutEquivalence_classical_eq_mpSurrogate`, `isBendersCut_mpSurrogate`, `hasFDerivAt_valueFun_of_eventually_activeSet`, `mpBendersStep_eq_classical`, `erratum_printedSubproblemBlocks_mismatch`, `erratum_activeSetPrintedDual_unbounded` |
| Sec. 3.1–3.2, 3.4, Fig. 4 (`eq:orig`, `eq:V_def`, `eq:master`, `eq:subproblem_kt`) | [`CapacityExpansion.lean`](Papers/arxiv_2508_01100/CapacityExpansion.lean) | `CapacityExpansionModel`, `CapacityExpansionModel.fullRecourseVal_eq_sum_periodRecourseVal`, `CapacityExpansionModel.hasRelativelyCompleteRecourse_period`, `CapacityExpansionModel.caseStudy_singleCut_le_multiCut_le_trueObj`, `CapacityExpansionModel.caseStudy_mpCut_equivalence`, `CapacityExpansionModel.toCaseStudyOptiGraph_optVal_eq` |
| Sec. 3.3, Tables 1–3, Fig. 3 | [`CapacityExpansionCaseStudy.lean`](Papers/arxiv_2508_01100/CapacityExpansionCaseStudy.lean) | `baseCapacityModel`, `erratum_caseStudy_signAndBoundsMismatch`, `nonVacuity_cutEquivalence_caseStudy` |

## Verification

From the repository root:

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2508_01100'
lake exe runLinter --no-build
```

## Formalization Notes

### Source Formulation Discrepancies (`arXiv:2508.01100`)

All items below refer to the compiled LaTeX source `main.tex` (`arXiv:2508.01100`, 2025-08-01).

### 1. Block Matrix Indexing in the Scenario mp-LP Reformulation (`main.tex:327-333`)

- **Location**: Section 2.4 (`main.tex:327-333`, definitions of `c` and `H` for `\eqref{eq:BD_sub_scen_mp}`).
- **Discrepancy**: With $x = [x_w; z_w]$ and $x_w = [x_{w,f}; x_{w,r}]$, and parameter vector $\theta = [\bar{x}_m^i; c_{w,k}; q_{w,k}]$, `main.tex:328-333` prints
  $$c = \begin{bmatrix} [\mathbf{0}\;\; c_{w,f}]^\top \\ \mathbf{0} \end{bmatrix}, \qquad H = \begin{bmatrix} \mathbf{0} & \mathbf{0} & \mathbf{0} \\ I & \mathbf{0} & \mathbf{0} \end{bmatrix}.$$
  Taken literally, the first block swaps $[c_{w,f}\;\; \mathbf{0}]^\top$ with $[\mathbf{0}\;\; c_{w,f}]^\top$, and the identity block $I$ in $H$ sits in row $z_w$ and column $\bar{x}_m^i$ rather than in row $x_{w,r}$ and column $c_{w,k}$, omitting $c_{w,k}$ and introducing a bilinear term $(\bar{x}_m^i)^\top z_w$ into the objective contrary to `\eqref{eq:BD_sub_scen}` (`main.tex:291-295`) and `\eqref{eq:BD_sub_scen_mp}` (`main.tex:310`).
- **Lean counterexample**: `Papers.arxiv_2508_01100.erratum_printedSubproblemBlocks_mismatch` in [`CutEquivalence.lean`](Papers/arxiv_2508_01100/CutEquivalence.lean) constructs concrete scenario blocks satisfying $z_w = \bar{x}_m^i$ where the literal objective differs from $c_{w,f}^\top x_{w,f} + c_{w,k}^\top x_{w,r}$ and depends strictly on $\bar{x}_m^i$.
- **Formalized form**: `ScenarioSubproblem.toMPLPProblem` sets $c = [[c_{w,f}, 0]^\top, 0]^\top$ and places $I$ in the $(x_{w,r}, c_{w,k})$ block of $H$, proved identical to the original subproblem objective in `ScenarioSubproblem.toMPLPProblem_obj_eq`.

### 2. Dual Formulation of the Equality-Constrained Active-Set mp-LP (`main.tex:436-451`)

- **Location**: Section 2.4.1 (`\eqref{eq: mpLPproblem_active_set_dual}`, `main.tex:444-451`, compared with `main.tex:436`).
- **Discrepancy**: For the equality-constrained active-set mp-LP `\eqref{eq: mpLPproblem_active_set}`,
  $$z_{AS}(\theta) = \min_x \ c^\top x + \theta^\top H^\top x \quad \text{s.t.} \quad A_{AS} x = b_{AS} + F_{AS}\theta,$$
  `\eqref{eq: mpLPproblem_active_set_dual}` writes the dual problem as
  $$\max_\lambda \ \lambda^\top (b_{AS} + F_{AS}\theta) \quad \text{s.t.} \quad A_{AS}^\top \lambda \ge c + H\theta, \quad \lambda \ge 0.$$
  Because the primal constraints are equalities, the dual multipliers of $A_{AS} x = b_{AS} + F_{AS}\theta$ are sign-unrestricted and satisfy the equality constraint $A_{AS}^\top \nu = c + H\theta$, where $\nu = -\lambda$ in the Lagrangian sign convention of `main.tex:420-436` ($H\theta + c + A_{AS}^\top \lambda = 0$). Enforcing $\lambda \ge 0$ and $A_{AS}^\top \lambda \ge c + H\theta$ both excludes optimal KKT multipliers with $\lambda_i < 0$ and can render the printed dual problem unbounded above even when the primal LP is bounded and optimal.
- **Lean counterexample**: `Papers.arxiv_2508_01100.erratum_activeSetPrintedDual_unbounded` in [`CutEquivalence.lean`](Papers/arxiv_2508_01100/CutEquivalence.lean) exhibits the 1×1 invertible equality LP $\min \{ x \mid x = 1 \}$, whose unique optimal primal solution gives optimal value $1$ and KKT multiplier $\lambda = -1 < 0$, whereas the printed dual feasible set is unbounded above and the corrected equality dual $\nu = -\lambda = 1$ attains the exact value $1$.
- **Formalized form**: `activeSet_stationarity`, `activeSet_dual_eq_mpGradient`, and `cutEquivalence_classical_eq_mpSurrogate` solve $A_{AS}^\top (-\lambda) = c + H\theta$ with sign-unrestricted equality duals $\lambda_{eq}$ and sign-constrained active inequality multipliers $\lambda_K \ge 0$.

### 3. Second-Stage Recourse Sign and Purchase/Sale Bounds in the Case Study (`main.tex:589-604, 662-682, 764-825`)

- **Location**: Sections 3.1–3.3 (`\eqref{eq:V_def}`, `\eqref{eq:subproblem_kt}`, Table `\ref{tab:mean_values_t4}`, Figure `\ref{fig:superstructure}`, Table `\ref{tab:stoichiometry}`).
- **Discrepancy**:
  1. `\eqref{eq:V_def_obj}` (`main.tex:589-595`) places an outer minus sign in front of the bracketed sum $-\sum_p \sigma_{pt} p_{pt} + \sum_j \gamma_{jt} b_{jt} - \sum_j \varphi_{jt} s_{jt}$, making it the exact negative of the single-period recourse objective in `\eqref{eq:subproblem_kt}` (`main.tex:664-666`) while reversing the $\gamma$/$\varphi$ objective signs relative to Table `\ref{tab:mean_values_t4}` and negative-profit minimization (and `\eqref{eq:subproblem_kt}` similarly writes $-\sum_p \sigma_{pt} p_p + \sum_j \gamma_{jt}^k b_j - \sum_j \varphi_{jt}^k s_j$).
  2. `\eqref{eq:V_def_c2}` (`main.tex:599`) and `\eqref{eq:sub_bounds}` (`main.tex:672-673`) write $s_{jt} \le A_{jt}^k$ (sales bounded by availability) and $b_{jt} \le D_{jt}^k$ (purchases bounded by demand), whereas Table `\ref{tab:mean_values_t4}`, Figure `\ref{fig:superstructure}`, and Table `\ref{tab:stoichiometry}` give positive availabilities $A_{jt}^k$ for raw-material/intermediate inputs $j \in \{1, 2\}$ (with demand $D_{jt}^k = 0$) and positive demand $D_{3,t}^k$ for final product $j = 3$ (with availability $A_{3,t}^k = 0$), and the Nomenclature (`main.tex:1178-1179`) describes $\gamma_{jt}^k$ as purchase price and $\varphi_{jt}^k$ as selling price opposite to Table `\ref{tab:mean_values_t4}` ($\gamma_{3,t}^k > 0$ for product $j=3$ and $\varphi_{1,t}^k, \varphi_{2,t}^k > 0$ for inputs $j=1,2$). Under the literal bounds $s_j \le A_{jt}^k$ and $b_j \le D_{jt}^k$ together with Tables 1 and 3, material balance forces every feasible recourse flow at $t = 1$ to $(p, b, s) = (0, 0, 0)$.
- **Lean counterexample**: `Papers.arxiv_2508_01100.erratum_caseStudy_signAndBoundsMismatch` in [`CapacityExpansionCaseStudy.lean`](Papers/arxiv_2508_01100/CapacityExpansionCaseStudy.lean) proves all three facts: (a) literal `printedRecourseFeasible` on `baseCapacityModel` collapses every feasible recourse decision at $t = 1$ to $(0, 0, 0)$ regardless of capacity $q_t$; (b) literal `printedVDefPeriodTerm` equals `-(printedSubproblemKtObj)`; and (c) under consistent bounds $b_{jt} \le A_{jt}^k$, $s_{jt} \le D_{jt}^k$ and objective $\sum \sigma_{pt} p_{pt} + \sum \varphi_{jt}^k b_{jt} - \sum \gamma_{jt}^k s_{jt}$, a master-feasible Table 1–3 plan achieves strictly negative recourse cost ($< -112$).
- **Formalized form**: `CapacityExpansionModel.IsFullRecourseFeasible`, `IsPeriodRecourseFeasible`, `fullRecourseObj`, and `periodRecourseObj` in [`CapacityExpansion.lean`](Papers/arxiv_2508_01100/CapacityExpansion.lean) adopt the consistent bounds $b_{jt} \le A_{jt}^k$, $s_{jt} \le D_{jt}^k$ and unified negative-profit minimization objective across both `\eqref{eq:V_def}` and `\eqref{eq:subproblem_kt}`, yielding exact temporal separability (`fullRecourseVal_eq_sum_periodRecourseVal`).
