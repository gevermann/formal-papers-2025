# Simulation-Based Optimization for Policy Incentives and Planning of Hybrid Microgrids (`arXiv:2502.11359`)

## Formalization Notes

Formalization notes for Nanrui Gong and James C. Spall, *"Simulation-Based Optimization for Policy Incentives and Planning of Hybrid Microgrids"* (`arXiv:2502.11359`, compiled source `raymondpaper.tex`).

### 1. Threshold Inequality Direction in the Carbon Emissions Reduction Subsidy (`Section II.E`, lines 130–140)

- **Source location**: `raymondpaper.tex`, Section II.E (*Low-emissions policy incentives*), displayed piecewise formula for $I_{\mathrm{er}}$ (lines 130–136) and accompanying prose (lines 137–140).
- **Note**: The displayed formula writes
  $$I_{\mathrm{er}} = \begin{cases} C_{\mathrm{tax}} \cdot T_{\mathrm{er}} & \text{if } T_{\mathrm{er}} \ge R_{\mathrm{er}}, \\ 0 & \text{if } T_{\mathrm{er}} < R_{\mathrm{er}}, \end{cases}$$
  whereas the immediately following specification states that $T_{\mathrm{er}}$ is *"the carbon emissions reduction requirement threshold that must be exceeded for the subsidy to apply"* and that *"This subsidy only applies if the emissions reduction rate is at least the level of the rate determined by the policy"* ($R_{\mathrm{er}} \ge T_{\mathrm{er}}$, matching the renewable penetration subsidy $I_{\mathrm{rp}}$ under $R_{\mathrm{rp}} \ge T_{\mathrm{rp}}$ in lines 120–127). Under the literal inequality $T_{\mathrm{er}} \ge R_{\mathrm{er}}$, a microgrid with zero emissions reduction ($R_{\mathrm{er}} = 0$) receives the full subsidy $C_{\mathrm{tax}} T_{\mathrm{er}}$ whenever $T_{\mathrm{er}} \ge 0$, while a microgrid exceeding the target ($R_{\mathrm{er}} > T_{\mathrm{er}}$) receives $0$.
- **Lean formalization and verification**: Both the literal displayed formula (`Papers.arxiv_2502_11359.emissionsReductionSubsidyPaper`) and the intended threshold-exceedance rule (`Papers.arxiv_2502_11359.emissionsReductionSubsidy`) are formalized in [`Papers/arxiv_2502_11359/MicrogridModel.lean`](Papers/arxiv_2502_11359/MicrogridModel.lean). The theorem `emissionsReductionSubsidyPaper_counterexample` proves that for $C_{\mathrm{tax}} = 10000$ and $T_{\mathrm{er}} = 0.2$, the literal formula evaluates to $2000$ at $R_{\mathrm{er}} = 0$ and $0$ at $R_{\mathrm{er}} = 0.5$, whereas `emissionsReductionSubsidy` evaluates to $0$ at $R_{\mathrm{er}} = 0$ and $2000$ at $R_{\mathrm{er}} = 0.5$.

### 2. Orientation of the Emissions Reduction Rate Ratio (`Section II.E`, line 140)

- **Source location**: `raymondpaper.tex`, Section II.E, final sentence (line 140).
- **Note**: The prose states that *"The emissions reduction rate is calculated as the ratio between the actual total carbon emissions and the hypothetical total carbon emissions if all load is served with the MT"* ($E_{\mathrm{actual}} / E_{\mathrm{MT}}$). That quotient measures the remaining-emissions fraction rather than the reduction fraction $R_{\mathrm{er}} = 1 - E_{\mathrm{actual}} / E_{\mathrm{MT}}$ (which equals $1$ when actual emissions vanish and $0$ when actual emissions equal the baseline $E_{\mathrm{MT}}$).
- **Lean formalization and verification**: Formalized as `Papers.arxiv_2502_11359.emissionsReductionRate` ($1 - E_{\mathrm{actual}} / E_{\mathrm{MT}}$) in [`Papers/arxiv_2502_11359/MicrogridModel.lean`](Papers/arxiv_2502_11359/MicrogridModel.lean), with boundary identities `emissionsReductionRate_eq_one_of_zero_emissions` and `emissionsReductionRate_eq_zero_of_baseline`, and concrete verification `emissionsReductionRate_discrepancy_example`.

## Source & Attribution

- **Title**: *Simulation-Based Optimization for Policy Incentives and Planning of Hybrid Microgrids*
- **Author(s)**: Nanrui Gong, James C. Spall
- **Copyright**: Copyright © 2025 Nanrui Gong, James C. Spall (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.11359 (`arXiv:2502.11359`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This Lean 4 formalization covers the mathematical models, objective and constraint equations, constrained mixed-variable simultaneous perturbation stochastic approximation (MSPSA) algorithm, and Popova Island case-study parameterizations from `arXiv:2502.11359` (`raymondpaper.tex`). All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Covered**:
  - Solar PV power output model (`PvSpec`, `pvPower`) with STC evaluation, nonnegativity, irradiance linearity/monotonicity, and temperature anti-monotonicity (Section II.A, Eq. (1)).
  - Piecewise-linear wind turbine power curve (`WindTurbineSpec`, `windPower`) across cut-in, rated, and cut-out wind speed regimes, including bounds, monotonicity, and continuity on $(-\infty, v_{\mathrm{co}}]$ (Section II.B).
  - Microturbine backup residual-load dispatch, fuel consumption, and carbon emissions (`MicroturbineSpec`, `microturbineDispatch`, `microturbineFuel`, `microturbineEmissions`, Section II.C).
  - Discrete-time battery state-of-charge (SOC) recurrence (`BatterySpec`, `batterySocStep`, `batterySocSeq`), closed-form geometric-series expansion, and $[0, 1]$ invariant preservation (Section II.D, Eq. (2)).
  - Renewable energy penetration and carbon emissions reduction policy subsidies (`renewablePenetrationSubsidy`, `emissionsReductionSubsidy`, `emissionsReductionSubsidyPaper`, `emissionsReductionRate`), together with a formal counterexample and repair for the threshold inequality discrepancy in Section II.E.
  - Two-state continuous-time Markov component availability model (`TwoStateRates`, `availProb`, `unavailProb`, `twoStateGenerator`, `twoStateTransitionMatrix`), stationary distribution proof, uniqueness, and first-order transition invariance (Section II.F).
  - Six-dimensional decision space (`MicrogridVars`, `microgridVarsEquivEuclidean`), Net Present Cost objective (`MicrogridCostTerms`, `netPresentCost`), coordinate-box and lost-load planning constraints (`MicrogridBounds`, `IsBoxFeasible`, `IsPlanningFeasible`), and equivalence with Euclidean hyperrectangle projection (Section II.G).
  - Constrained MSPSA algorithm (`MspsaParams`, `mspsaStepGain`, `mspsaPerturbGain`, `hadamardGradEst`, `boxProject`, `mspsaStep`, `mspsaProjectedStep`, `roundDiscreteCoords`, `quadraticPenaltyLoss`), including Robbins–Monro step-size divergence and square-summability of $a_k / c_k$, exact Rademacher expectation unbiasedness on symmetric quadratics, $1$-Lipschitz Euclidean projection, and exact feasibility characterization of the quadratic exterior penalty (Section III).
  - Popova Island case-study parameters (`popovaMspsaParams`, `popovaInitPoint`, `popovaInitVars`, `popovaWithoutIncentivesVars`, `popovaWithIncentivesVars`) and joint planning feasibility verification (Sections IV–V, Table 1).
- **Simulation experiments not formalized as theorems**: Empirical Monte Carlo PRAS/PSO simulation runs and convergence curves in Sections IV–V are numerical experiments rather than formal mathematical theorems; their exact parameterizations and Table 1 configurations are formalized and checked for feasibility.

## Module Structure

| Module | Paper Section(s) | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2502_11359.lean`](Papers/arxiv_2502_11359/) | Sections II–V | Public umbrella re-exporting all submodules |
| [`Papers/arxiv_2502_11359/MicrogridModel.lean`](Papers/arxiv_2502_11359/MicrogridModel.lean) | Section II.A–II.E, Section IV | `PvSpec`, `pvPower`, `WindTurbineSpec`, `windPower`, `continuousOn_windPower_Iic_cutOut`, `MicroturbineSpec`, `microturbineDispatch`, `BatterySpec`, `batterySocStep`, `batterySocSeq_closed_form`, `batterySocStep_mem_Icc_zero_one`, `renewablePenetrationSubsidy`, `emissionsReductionSubsidy`, `emissionsReductionSubsidyPaper_counterexample` |
| [`Papers/arxiv_2502_11359/ReliabilityAndObjective.lean`](Papers/arxiv_2502_11359/ReliabilityAndObjective.lean) | Section II.F–II.G, Section V (Table 1) | `TwoStateRates`, `availProb`, `unavailProb`, `twoStateGenerator`, `stationary_vecMul_twoStateGenerator`, `stationary_unique_twoStateGenerator`, `MicrogridVars`, `MicrogridCostTerms`, `netPresentCost`, `MicrogridBounds`, `IsBoxFeasible`, `IsPlanningFeasible`, `popova_all_configs_isPlanningFeasible` |
| [`Papers/arxiv_2502_11359/ConstrainedMspsa.lean`](Papers/arxiv_2502_11359/ConstrainedMspsa.lean) | Sections III–IV | `MspsaParams`, `mspsaStepGain`, `mspsaPerturbGain`, `not_summable_mspsaStepGain`, `summable_mspsaStepGain_div_perturbGain_sq`, `hadamardGradEst`, `rademacher_avg_hadamardGradEst_quadratic`, `boxProject`, `lipschitzWith_one_boxProject`, `mspsaProjectedStep`, `roundDiscreteCoords`, `quadraticPenaltyLoss`, `quadraticPenaltyLoss_eq_npc_iff`, `convexOn_quadraticPenaltyTerm`, `popovaMspsaParams` |
