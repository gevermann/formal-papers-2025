# Transient Stability-Constrained OPF: Neural Network Surrogate Models and Pricing Stability (`arXiv:2502.01844v1`)

Lean 4 formalization of the mathematical optimization formulations, neural network surrogate
representations, market-clearing pricing structures, incentive alignment theorems, input feature
characterizations, and active sampling invariants from Manuel Garcia, Nicole LoGiudice, Robert
Parker, and Russell Bent, *"Transient Stability-Constrained OPF: Neural Network Surrogate Models
and Pricing Stability"* (`arXiv:2502.01844v1`).

## Source & Attribution

- **Title**: *Transient Stability-Constrained OPF: Neural Network Surrogate Models and Pricing Stability*
- **Author(s)**: Manuel Garcia, Nicole LoGiudice, Robert Parker, Russell Bent
- **Copyright**: Copyright © 2025 Manuel Garcia, Nicole LoGiudice, Robert Parker, Russell Bent (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.01844 (`arXiv:2502.01844v1`, formalized version `arXiv:2502.01844v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized Version**: `arXiv:2502.01844v1` (`Main.tex`).
- **Scope**:
  - **Covered**: All mathematical optimization models, constraint sets, explicit multi-layer
    neural network representations, smooth nonlinear programming bridges, KKT optimality conditions
    (including Clarke generalized gradients on the non-smooth reserve headroom equality
    `h_j = min h̄_j (ḡ_j - g_j)`), locational and discriminatory pricing formulas, Proposition 1
    (global profit-maximization incentive alignment under nonnegative reserve prices `α ≥ 0`),
    Input A–D feature sufficiency and pricing/profit comparisons, Active Search OPF and Active
    Sampling Algorithm structural invariants, and constructive intended-domain witnesses and
    sharpness counterexamples on polar AC networks and 2-hidden-layer `tanh`–`softplus`–`sigmoid`
    neural classifiers.
  - **Outside Deductive Scope**: Empirical numerical experiments and runtime/stability statistics
    on the 37-bus Hawaii test case (Sections V–VI solver and dynamic simulation runs).

## Module & Section Mapping

| Paper Section / Reference | Mathematical Content | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Umbrella export | Re-exports all six formalization modules | [`Papers/arxiv_2502_01844.lean`](Papers/arxiv_2502_01844/) | `Papers.arxiv_2502_01844.*` |
| Section II-A (`TSCOPF`, `GenSet`, `TransmissionConstraint`, `ProfMax`) | TSC-OPF & AC-OPF problems, non-convex generator set `h_j = min h̄_j (ḡ_j - g_j)`, convex relaxation, polar AC power flow, threshold monotonicity, generator profit maximization | [`ProblemFormulation.lean`](Papers/arxiv_2502_01844/ProblemFormulation.lean) | `GeneratorUnit`, `GeneratorUnit.genFeasibleSet`, `convex_genRelaxedSet`, `not_convex_genFeasibleSet`, `PolarAcGrid`, `polarAcTransmissionSet`, `TscOpfProblem`, `IsTscOpfFeasible`, `IsProfitMaxOptimal` |
| Section II-B (`explicit2`, `explicit3`, `explicit1`) & Section V-C | Explicit multi-layer NN algebraic constraints, `MLPSpec` equivalence, `ContDiff ℝ ⊤` smoothness, 2-hidden-layer `tanh`–`softplus`–`sigmoid` classifier & parameter count | [`NeuralSurrogate.lean`](Papers/arxiv_2502_01844/NeuralSurrogate.lean) | `ExplicitMlpNetwork`, `IsExplicitNnFeasible`, `isExplicitTscOpfFeasible_iff_isTscOpfFeasible`, `contDiff_mlpSpec_realize`, `SectionVClassifier`, `le_eval_iff_logit`, `parameterCount_128` |
| Section III-A (`KKTdef`, `pprice`, `qprice`, `hprice`) & Section III-B (`Prop1` / `thm1`) | KKT conditions with Clarke subdifferential on reserve kink, market-clearing prices `(π, σ, α)`, Proposition 1 global profit-maximization incentive alignment | [`PricingAndIncentives.lean`](Papers/arxiv_2502_01844/PricingAndIncentives.lean) | `TscOpfKktMultipliers`, `IsTscOpfKktPoint`, `IsSmoothTscOpfKktPoint`, `tscOpfGeneratorPrices`, `prop1_incentiveAlignment`, `prop1_incentiveAlignment_reserveFree` |
| Section II-A & III-A | Bridge from smooth-transmission TSC-OPF to `Optimization.NonlinearProgram` and KKT equivalence away from kinks | [`SmoothNlpBridge.lean`](Papers/arxiv_2502_01844/SmoothNlpBridge.lean) | `SmoothTscOpfState`, `toNonlinearProgram`, `isFeasible_toNonlinearProgram_iff`, `isSmoothTscOpfKktPoint_iff_nlpIsKKTPoint` |
| Section III-C, Table I, Section IV (`ActiveSamplingAlg`, `ActiveSearch`), Section V-B/C, Section VI-D | Droop reserve formula, proportional load scaling, Input A state sufficiency, Input B–D pricing & outed/co-located generator profit comparison, Active Search OPF & Active Sampling invariants | [`InputFeaturesAndActiveSampling.lean`](Papers/arxiv_2502_01844/InputFeaturesAndActiveSampling.lean) | `maxDroopReserve`, `scaleLoad`, `reconstructFromInputA`, `IsInputBFeatureMap`, `IsInputCFeatureMap`, `IsInputDFeatureMap`, `inputC_busRealPrice_lt_inputD`, `inputD_profit_ge_inputC`, `activeSearchObj`, `ActiveSamplingTrace` |
| Sections III-A–B, IV, V-C, VI-D | Non-degenerate polar AC + `SectionVClassifier` witnesses for Proposition 1, `ActiveSamplingTrace`, NLP KKT equivalence, discriminatory Input A/B pricing, Input C vs. D profits, and `α < 0` counterexample | [`Witnesses.lean`](Papers/arxiv_2502_01844/Witnesses.lean) | `witnessTwoBusGrid`, `exists_intendedDomain_prop1_witness`, `exists_intendedDomain_activeSamplingTrace_witness`, `exists_discriminatory_pricing_witness`, `exists_outed_and_colocated_inputC_vs_inputD_witness`, `exists_prop1_counterexample_of_neg_reservePrice` |
