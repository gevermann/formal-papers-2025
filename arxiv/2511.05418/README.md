# Scenario-Spatial Decomposition Approach With a Performance Guarantee (`arXiv:2511.05418v1`)

Lean 4 formalization of the optimization model, scenario-spatial consensus decomposition,
dual lower bounds, and performance guarantee in Sections 2.1–2.4 of:

> Luca Santosuosso, Simon Camal, Arthur Lett, Guillaume Bontron, Jalal Kazempour, and
> Georges Kariniotakis, *A Scenario-Spatial Decomposition Approach With a Performance Guarantee
> for the Combined Bidding of Cascaded Hydropower and Renewables*, `arXiv:2511.05418v1` (2025).

## Source & Attribution

- **Title**: *A Scenario-Spatial Decomposition Approach With a Performance Guarantee for the Combined Bidding of Cascaded Hydropower and Renewables*
- **Author(s)**: Luca Santosuosso, Simon Camal, Arthur Lett, Guillaume Bontron, Jalal Kazempour, Georges Kariniotakis
- **Copyright**: Copyright © 2025 Luca Santosuosso, Simon Camal, Arthur Lett, Guillaume Bontron, Jalal Kazempour, Georges Kariniotakis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.05418 (`arXiv:2511.05418v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized**: All mathematical definitions, optimization formulations, structural properties,
  theorems, and guarantees in **Sections 2.1–2.4** of
  `bare_jrnl_new_sample4.tex` (`arXiv:2511.05418v1`), including
  compact mixed-binary finite-dimensional subproblem minimizer existence for ADMM Step I,
  recursive ADMM trajectory existence, and concrete non-degenerate 2×2×2 cascade witnesses.
- **Out of scope**: Section 3 empirical numerical simulations (out-of-sample validation, stylized
  1-plant example, and 12-plant Rhône cascade computational benchmarks).

## Formalization Notes

- **Proposition 1 (`\label{proposition}`, eqs. `(30)`–`(32)`, `bare_jrnl_new_sample4.tex:475–527`, `arXiv:2511.05418v1`)**:
  Proposition 1 assumes only the global probability-weighted sum conditions
  $$\sum_{n \in \boldsymbol{N}} \sum_{\omega \in \boldsymbol{\Omega}} P_\omega \left(\bar{\lambda}^p_{n,\omega} + \tilde{\lambda}^p_{n,\omega}\right) = 0$$
  (and analogously for $\lambda^{\mathrm{tr}}$ and $\lambda^{\mathrm{br}}$) and concludes $D(\boldsymbol{\lambda}) \le J^\star$. In eq. `(38)`, the inner product $\sum_{n,\omega} P_\omega (\bar{\lambda}^p_{n,\omega} + \tilde{\lambda}^p_{n,\omega})^\top p^{\mathrm{H}\star}_{n,\omega}$ weights each $(n,\omega)$ term by the primal optimum $p^{\mathrm{H}\star}_{n,\omega}$, so whenever $|\boldsymbol{N}| \cdot |\boldsymbol{\Omega}| \ge 2$ a vanishing global weighted sum does not force this inner product to vanish and $D(\boldsymbol{\lambda})$ can strictly exceed $J^\star$.
  - **Counterexample**: `Papers.arxiv_2511_05418.exists_counterexample_paper_prop1` (`Papers/arxiv_2511_05418/BoundsAndADMM.lean`) constructs a well-posed 1-plant, 1-step, 2-scenario model (`prop1CounterexampleModel`) with nonempty centralized feasible set and multipliers (`prop1CounterexampleDual`) satisfying `SatisfiesPaperDualSumCondition` with $J^\star \le -600 < 350 \le D(\boldsymbol{\lambda})$.
  - **Repaired theorems**:
    1. `CascadeVPP.dualLowerBound_le_centralizedOptVal` proves $D(\boldsymbol{\lambda}) \le J^\star$ under pointwise per-$(n,\omega)$ dual balance (`CascadeVPP.IsPointwiseDualBalanced`).
    2. `CascadeVPP.isPointwiseDualBalanced_admmStepIII`, `CascadeVPP.IsAdmmTrajectory.isPointwiseDualBalanced`, and `CascadeVPP.dualLowerBound_le_centralizedOptVal_of_admm` prove that consensus ADMM Steps II–III preserve `IsPointwiseDualBalanced` and yield valid dual lower bounds along ADMM trajectories.
    3. `CascadeVPP.dualLowerBound_le_centralizedOptVal_one_plant_one_scenario` proves that when $N = 1$, $\Omega = 1$, and $P_0 > 0$, the original weighted-sum condition suffices.

## Module Overview

| Section | Source Reference | Lean Module | Key Declarations |
| --- | --- | --- | --- |
| 2.1–2.2 | Eqs. `(1)`–`(19)` | `Papers/arxiv_2511_05418/Model.lean` | `CascadeVPP`, `CentralizedVar`, `IsCentralizedFeasible`, `IsCentralizedLPRelaxFeasible`, `satisfiesOperationalCurve_iff_exists_segment`, `qBr_eq_zero_of_lt_zFblMax`, `nonlinearHydroPower_satisfiesMcCormick`, `mccormick_abs_error_le`, `bddBelow_centralizedLPRelaxObj` |
| 2.3 | Eqs. `(20)`–`(25)` | `Papers/arxiv_2511_05418/Decomposition.lean` | `BalancingVar`, `HydroSubVar`, `GlobalCouplingVar`, `DualMultiplier`, `blockMaskMatrix`, `IsDecomposedFeasible`, `decomposedOptVal`, `centralizedOptVal_eq_decomposedOptVal` |
| 2.4 | Eqs. `(26)`–`(39)`, Prop. 1 | `Papers/arxiv_2511_05418/BoundsAndADMM.lean` | `IsAdmmStepI`, `admmStepII`, `admmStepIII`, `IsAdmmTrajectory`, `IsPointwiseDualBalanced`, `isPointwiseDualBalanced_admmStepIII`, `lpRelaxOptVal_le_centralizedOptVal`, `IsFixedBinaryLPFeasible`, `quasiProjection_admm_ge_centralizedOptVal`, `IsInitialUpperRestrictedFeasible`, `initialUpperRestrictedOptVal_ge_centralizedOptVal`, `dualLowerBound_le_centralizedOptVal`, `dualLowerBound_le_centralizedOptVal_one_plant_one_scenario`, `exists_counterexample_paper_prop1`, `cadmmbGap`, `cadmmb_suboptimality_guarantee`, `cadmmb_profit_suboptimality_guarantee` |
| 2.4 | Eqs. `(26)`–`(29)` | `Papers/arxiv_2511_05418/AdmmExistence.lean` | `exists_isMinOn_admmBalancingSubObj`, `SatisfiesOperationalCurveClosed`, `IsHydroSubClosureFeasible`, `HasStrictOperationalRecourse`, `exists_isMinOn_admmHydroSubObj_closure`, `exists_isMinOn_admmHydroSubObj`, `exists_isAdmmStepI`, `exists_isAdmmTrajectory`, `bddBelow_dualHydroSubObj_of_zero_up`, `exists_isAdmmTrajectory_with_valid_dualLowerBound`, `exists_isAdmmTrajectory_with_valid_dualLowerBound_single_plant` |
| Witness | Non-degenerate 2×2×2 cascades | `Papers/arxiv_2511_05418/Witness.lean` | `witnessModel`, `witnessSchedule`, `witnessDual`, `witnessUpperRestrictedModel`, `witnessUpperSchedule`, `witnessModel_isWellPosed`, `witnessSchedule_isCentralizedFeasible`, `witnessUpperSchedule_isInitialUpperRestrictedFeasible`, `witness_joint_guarantee_holds`, `witnessModel_hasStrictOperationalRecourse`, `witness_exists_isAdmmStepI_general`, `witness_exists_isAdmmStepI`, `witness_exists_isAdmmTrajectory` |
