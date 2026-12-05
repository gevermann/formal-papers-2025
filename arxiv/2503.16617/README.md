# Concurrent Optimization of Satellite Phasing and Tasking for Cislunar Space Situational Awareness (`arXiv:2503.16617v1`)

## Formalization Notes

All references below are to the compiled LaTeX source `AAStemplatev2_0_6.tex` (`arXiv:2503.16617v1`, Malav Patel, Kento Tomita, and Koki Ho, *Concurrent Optimization of Satellite Phasing and Tasking for Cislunar Space Situational Awareness*).

### 1. Section 3.2 (Lines 128, 137, 145): Closed vs. Half-Open Normalized Phase Domain

- **Source statement**: Display programs (3) (line 128) and (4) (line 145) impose the closed box constraint $0 \le \boldsymbol{x} \le 1$ (matching $[0, 1]$ on line 222), whereas the prose on line 137 states $\boldsymbol{x}[i] \in [0, 1)$ because phase $1$ repeats phase $0$ along a $T_i$-periodic observer orbit.
- **Formalization**: The upper-level optimization domain is formalized as the compact unit hypercube `unitPhaseCube M` ($[0, 1]^M$, `isCompact_unitPhaseCube` in `Constellation.lean`), while $1$-periodicity of the information coefficients in each normalized phase coordinate is proved in `CR3BPConstellation.IsCR3BPConstellation.singleInfoCoeff_periodic` (`Constellation.lean`).

### 2. Section 3.3 (Line 141): Entrywise vs. Positive-Semidefinite / Trace Nonnegativity of $I_{ij}(t_L, t_k)$

- **Source statement**: Line 141 states that *"the matrix $I_{ij}(t_L, t_k)$ has non-negative coefficients, $\boldsymbol{A}[i,j,k] \triangleq \mathrm{tr}\big(I_{ij}(t_L, t_k)\big) \geq 0$."*
- **Note**: For a positive definite measurement noise covariance matrix $R_{ij} \succ 0$, the propagated Fisher information matrix $I_{ij}(t_L, t_k) = \Phi_j(t_k, t_L)^\top H_{ijk}^\top R_{ij}^{-1} H_{ijk} \Phi_j(t_k, t_L)$ is symmetric positive semidefinite with nonnegative diagonal entries and nonnegative trace $\boldsymbol{A}[i,j,k] \ge 0$, but its off-diagonal matrix entries need not be nonnegative.
- **Witness & repair**: `exists_propagatedInfoMatrix_neg_offDiag` (`InformationTasking.lean`) exhibits an explicit $2 \times 2$ instance with $R = I_2 \succ 0$, $\det \Phi = 1 \ne 0$, and $\mathrm{tr}(I) = 2 > 0$ whose $(0, 1)$ entry equals $-1 < 0$. Positive semidefiniteness, diagonal nonnegativity, and trace nonnegativity $\boldsymbol{A}[i,j,k] \ge 0$ are proved in `posSemidef_propagatedInfoMatrix`, `diag_propagatedInfoMatrix_nonneg`, and `trace_propagatedInfoMatrix_nonneg` (`InformationTasking.lean`).

### 3. Section 3.3 (Line 142): One-Hot Necessity on Optimal Tasking Slices

- **Source statement**: Line 142 states that *"The constraint forces the array $\boldsymbol{u}^*[i, :, k]$ to be a one-hot vector $\forall \ \ i, k$."*
- **Note**: Because the lower-level constraint is the inequality $\sum_{j=1}^N u_{ijk} \le 1$ with $u_{ijk} \in \{0, 1\}$, a one-hot maximizer always exists when $N \ge 1$ (`greedyOneHotSchedule`, `isOneHotVec_greedyOneHotSchedule` in `InformationTasking.lean`), and *every* binary maximizer has a one-hot slice at $(i_0, k_0)$ whenever $\max_j \boldsymbol{A}[i_0, j, k_0] > 0$; however, if $\boldsymbol{A}[i_0, j, k_0] = 0$ for every target $j$, the all-zero slice $\boldsymbol{u}^*[i_0, :, k_0] = \mathbf{0}$ attains the exact same optimal objective.
- **Formalization**: `isOneHotVec_of_isMaxOn_feasibleTaskingSet` (`InformationTasking.lean`) proves that every binary maximizer has a one-hot slice supported on $\arg\max_j \boldsymbol{A}[i_0, j, k_0]$ under the exact sharp condition $\exists j,\, 0 < \boldsymbol{A}[i_0, j, k_0]$.

### 4. Section 4.4 (Equation 5, Line 324): Scalar Minimum Distance vs. Binary Indicator in Myopic Policy

- **Source statement**: Line 324, Equation (5), writes
  $$u_{ijk}^{\text{myop}} = \min_j \bigl\{ \| \boldsymbol{r}_i(t_k) - \boldsymbol{r}_j(t_k) \| \bigr\}$$
  for the myopic tasking schedule.
- **Note**: In Equations (1)–(4), $u_{ijk} \in \{0, 1\}$ is a binary assignment indicator, whereas Equation (5) equates $u_{ijk}^{\text{myop}}$ to the minimum Euclidean distance scalar itself rather than the nearest-target indicator $\mathbf{1}_{j = \arg\min_{j'} \| \boldsymbol{r}_i(t_k) - \boldsymbol{r}_{j'}(t_k) \|}$ used in lines 327–365 (*"Myopic control chooses to observe the close target by definition"*). Whenever $\min_{j'} \| \boldsymbol{r}_i(t_k) - \boldsymbol{r}_{j'}(t_k) \| > 1$, the literal scalar value violates both $u_{ijk} \in \{0, 1\}$ and $\sum_j u_{ijk} \le 1$.
- **Witness & repair**: `exists_literal_eq5_infeasible` (`MyopicAndDiversification.lean`) proves that the literal scalar assignment violates `IsFeasibleTasking` on `circularLagrangeConstellation` (where every observer-target distance is at least $3$), while `myopicSchedule` formalizes the binary nearest-target indicator and is proved binary-feasible in `isFeasibleTasking_myopicSchedule` (`MyopicAndDiversification.lean`).

## Source & Attribution

- **Title**: *Concurrent Optimization of Satellite Phasing and Tasking for Cislunar Space Situational Awareness*
- **Author(s)**: Malav Patel, Kento Tomita, Koki Ho
- **Copyright**: Copyright © 2025 Malav Patel, Kento Tomita, Koki Ho (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.16617 (`arXiv:2503.16617v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical model, bilevel optimization programs, decomposition theorems, myopic optimality gap analysis, and control diversification properties from Malav Patel, Kento Tomita, and Koki Ho, *Concurrent Optimization of Satellite Phasing and Tasking for Cislunar Space Situational Awareness* (`arXiv:2503.16617v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All paper-specific definitions and theorems live inside `namespace Papers.arxiv_2503_16617`, built on top of the reusable spatial Circular Restricted Three-Body Problem (CR3BP) dynamics library in `PaperLib.Dynamics.RestrictedThreeBody.Basic`.

## Module Map

- **`Papers/arxiv_2503_16617.lean`**: Root umbrella module importing and re-exporting all submodules below.
- **`Papers/arxiv_2503_16617/InformationTasking.lean`** (Sections 3.1, 3.3):
  - Propagated Fisher information matrix $I_{ij}(t_L, t_k) = \Phi_j(t_k, t_L)^\top H_{ijk}^\top R_{ij}^{-1} H_{ijk} \Phi_j(t_k, t_L)$, symmetry, positive semidefiniteness, diagonal nonnegativity, and trace nonnegativity/positivity (`propagatedInfoMatrix`, `posSemidef_propagatedInfoMatrix`, `trace_propagatedInfoMatrix_nonneg`, `trace_propagatedInfoMatrix_eq_zero_iff`).
  - Binary (`IsFeasibleTasking`) and LP-relaxed (`IsLPFeasibleTasking`) observer-target tasking schedules, cumulative (`cumulInfoObj`, Eq. 1) and minimum-target (`minTargetInfoObj`, Eq. 2) objectives.
  - Closed-form greedy one-hot schedule (`greedyOneHotSchedule`, `closedFormMaxTaskingVal`), zero LP–ILP integrality gap for the cumulative objective (`sSup_cumulInfoObj_lpFeasibleTaskingSet_eq_feasibleTaskingSet`), necessary one-hot structure of binary maximizers (`isOneHotVec_of_isMaxOn_feasibleTaskingSet`), and strict LP–ILP integrality gap for the minimum-target objective (`exists_maxMin_lp_strict_gap`).
- **`Papers/arxiv_2503_16617/Constellation.lean`** (Sections 2.1, 3.1–3.3, 4.3–4.4):
  - Compact unit phase hypercube `[0, 1]^M` (`unitPhaseCube`, `isCompact_unitPhaseCube`).
  - Range-scaled inverse-cube observation Jacobians $H \propto \|r_T - r_O\|^{-3}$ (`invCubeObsJacobian`), inverse-sixth-power Fisher-trace scaling (`trace_propagatedInfoMatrix_invCubeObsJacobian`), and close-approach divergence (`tendsto_trace_invCubeObsJacobian_atTop`).
  - Canonical CR3BP multi-observer / multi-target constellation carrier (`CR3BPConstellation`, `IsCR3BPConstellation`, `IsOrbitDisjoint`), observer-wise phase decoupling (`infoTensor_eq_singleInfoCoeff`), `1`-periodicity (`singleInfoCoeff_periodic`), phase continuity on orbit-disjoint constellations (`continuousOn_singleInfoCoeff`), and concrete non-degenerate Earth–Moon (`earthMoonLagrangeConstellation`) and rotating-Kepler (`circularLagrangeConstellation`) Lagrange constellations.
- **`Papers/arxiv_2503_16617/BilevelPhasing.lean`** (Sections 3.2–3.3, 4.1–4.3):
  - Bilevel concurrent phasing and tasking value functions and global optimality predicates for cumulative (`bilevelMaxVal`, `IsBilevelMaxOptimal`, Eq. 3) and minimum-target (`bilevelMaxMinVal`, `IsBilevelMaxMinOptimal`) objectives.
  - Continuity on `[0, 1]^M` and existence of globally optimal concurrent phasing and tasking solutions on orbit-disjoint CR3BP constellations (`exists_isBilevelMaxOptimal_infoTensor`, `exists_isBilevelMaxMinOptimal_infoTensor`).
  - Single-observer marginal decomposition (`bilevelMaxVal_eq_sum_singleObsMaxVal`, Eq. 4), coordinate slice argmax invariance (`isMaxOn_update_bilevelMaxVal_iff`), exact optimality of independent greedy search for the cumulative objective (`isBilevelMaxOptimal_of_coordwise_max`, `coordwise_max_of_isBilevelMaxOptimal`, `sSup_bilevelMaxVal_eq_sum_sSup_singleObsMaxVal`), factor-of-`M` reduction in lower-level binary variables (`singleObs_card_mul_eq_joint_card`), schedule non-uniqueness under tied target gains (`exists_distinct_max_schedules_of_tie`), and strict suboptimality of independent greedy phasing for the minimum-target objective (`exists_maxMin_greedy_strictly_suboptimal`).
- **`Papers/arxiv_2503_16617/MyopicAndDiversification.lean`** (Sections 4.4–4.5):
  - Binary nearest-target myopic policy (`myopicTarget`, `myopicSchedule`, `isFeasibleTasking_myopicSchedule`) and counterexample showing infeasibility of the literal scalar minimum-distance formula in Equation (5) (`exists_literal_eq5_infeasible`).
  - Universal upper bound (`cumulInfoObj_myopicSchedule_le_optimal`), exact optimality of myopic control under distance-antitone information gains (`cumulInfoObj_myopicSchedule_eq_optimal_of_antitone_dist`, `cumulInfoObj_myopicSchedule_eq_optimal_invCube`), and strict suboptimality under heterogeneous target observability (`exists_myopicSchedule_strictly_suboptimal`).
  - Relative Optimality Gap (`relativeOptimalityGap`, Eq. 6) bounds and asymptotic vanishing under close approaches (`tendsto_relativeOptimalityGap_close_approach`).
  - Per-target observation budgets (`targetObsCount`, `targetObsBudget`), target starvation under cumulative maximization (`targetObsBudget_eq_zero_of_strictly_dominated`), and guaranteed strictly positive target allocation under minimum-target maximization (`le_targetObsBudget_of_minTargetInfoObj_ge`).

## Scope & Verification Notes

- All theorems and definitions are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Numerical solver execution timings (Gurobi, PyGMO L-BFGS, Heyoka Taylor propagation) and empirical contour/trajectory figures in Section 4 are computational benchmarks rather than mathematical theorems; their underlying mathematical definitions and structural claims are formalized in full.
- Four minor statement discrepancies identified in `AAStemplatev2_0_6.tex` (`arXiv:2503.16617v1`) are recorded with compiling witnesses in `## Formalization Notes`.
