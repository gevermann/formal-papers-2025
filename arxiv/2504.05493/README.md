# Neural network-enhanced integrators for simulating ordinary differential equations (`arXiv:2504.05493v2`)

Lean 4 formalization of Amine Othmane and Kathrin Flaßkamp, *Neural network-enhanced integrators for simulating ordinary differential equations* (`arXiv:2504.05493v2`, 2025).

## Formalization Notes

All items below refer to the compiled manuscript `main.tex` (`arXiv:2504.05493v2`).

### 1. Exponent in Modified Differential Equation (Section 3.4, Proposition 2)

- **Source location**: `main.tex`, Proposition 2 (modified differential equation, lines 482–484 of `arXiv:2504.05493v2`).
- **Note**: For a consistent order-`p` one-step integrator `η` satisfying `\eta_h(x) = \nu_h(x) + h^{p+1}\delta(x) + \mathcal{O}(h^{p+2})` and an enhanced integrator `\Phi_h(x) = \eta_h(x) + h^{p+1}\mathcal{N}(x)`, Proposition 2 writes the modified differential equation as
  $$\dot{\tilde{x}} = f(\tilde{x}) + h^{p+1}\bigl(\delta(\tilde{x}) + \mathcal{N}(\tilde{x})\bigr) + h^{p+2} f_{p+2}(\tilde{x}) + \cdots.$$
  Because integrating a perturbation of size `h^{p+1}` over one time step `[0, h]` contributes only `h \cdot h^{p+1} = h^{p+2}` to the exact flow `\tilde{x}(h)`, matching `\Phi_h(x)` to `\mathcal{O}(h^{p+2})` requires the leading modified-vector-field perturbation to scale as `h^p(\delta + \mathcal{N})`, with the next term at order `h^{p+1} f_{p+2}`.
- **Lean counterexample**: `paperModifiedEquation_counterexample` in [ModifiedEquation.lean](Papers/arxiv_2504_05493/ModifiedEquation.lean) instantiates the linear scalar ODE `\dot{x} = x` with Forward Euler (`p = 1`, `\eta_h(x) = (1+h)x`, `\delta(x) = -x/2`) and `\mathcal{N} = 0`, solving the literal Proposition 2 ODE `\dot{\tilde{x}} = \tilde{x} + h^2(- \tilde{x}/2)` (`paperModifiedRHS`) explicitly as `\tilde{x}_h(t) = \exp((1 - h^2/2)t)` (`\tilde{x}_h(0) = 1`) and proving `|\Phi_h(1) - \tilde{x}_h(h)| \ge \tfrac{1}{4} h^2` for all `h \in (0, 1/3]`, ruling out `\mathcal{O}(h^3)` agreement.
- **Sharp repaired formalization**: `modifiedRHS` (`f(x) + h^p(\delta(x) + \mathcal{N}(x))`) and `secondOrderModifiedRHS` (`f(x) + h^p(\delta(x) + \mathcal{N}(x)) + h^{p+1} f_{p+2}(x)`) satisfy the `\mathcal{O}(h^{p+2})` and `\mathcal{O}(h^{p+3})` single-step agreement theorems `modifiedFlow_error_bound`, `secondOrderModifiedFlow_error_bound`, and `secondOrderModifiedFlow_order_p_add_three` under standard Lean axioms in [ModifiedEquation.lean](Papers/arxiv_2504_05493/ModifiedEquation.lean).

### 2. Omitted Step-Size Factor and Base Flow in Algorithm 1 (Section 3.5, Algorithm 1)

- **Source location**: `main.tex`, Algorithm 1, Steps 6 and 9 (lines 558 and 561 of `arXiv:2504.05493v2`).
- **Note**:
  1. Step 6 assigns `\boldsymbol{\delta}(k, \tilde{x}_k, p_0) \gets {}_p\boldsymbol{\epsilon}(\tilde{x}_k) - \mathcal{N}(\tilde{x}_k, p_0)`, omitting the `h^{p+1}` factor written in the surrounding text (`\boldsymbol{\delta}(x_k, p_0) = {}_p\boldsymbol{\epsilon}(x_k) - h^{p+1}\mathcal{N}(x_k, p_0)` at line 526).
  2. Step 9 updates `\tilde{x}_{k+1} \gets \tilde{x}_k + h^{p+1}\mathcal{N}(\tilde{x}_k, p_0)`, omitting the order-`p` discrete flow `{}_p\Phi_h(\tilde{x}_k)` present in the enhanced integrator definition (`{}_p\Phi_h(\tilde{x}_k) + h^{p+1}\mathcal{N}(\tilde{x}_k, p_0)` at line 312).
- **Lean counterexample**: `verbatimAlg1Step_counterexample` in [HybridSafetyNet.lean](Papers/arxiv_2504_05493/HybridSafetyNet.lean) shows that on `\dot{x} = 1` with Forward Euler (`p = 1`), Heun (`p + 1 = 2`), `\mathcal{N} = 0`, `h = 1/2`, `\delta_{\max} = 0`, `\mathrm{Atol} = 1`, and `\mathrm{Rtol} = 0` at `x_0 = 0`, the literal Algorithm 1 update `verbatimAlg1Step` evaluates to `0 \ne 1/2 = \nu_{1/2}(0)`.
- **Sharp repaired formalization**: `nnDiscrepancy` includes the `h^{p+1}` factor, and `hybridDiscreteFlow` uses `{}_p\Phi_h(x) + h^{p+1}\mathcal{N}(x, p_0)` when `\|\tilde{\delta}\| \le \delta_{\max}`, proving the single-step bound `hybridDiscreteFlow_localError_le` and order-`(p + 1)` global convergence `hybridTrajectory_globalError_le` in [HybridSafetyNet.lean](Papers/arxiv_2504_05493/HybridSafetyNet.lean).

## Source & Attribution

- **Title**: *Neural network-enhanced integrators for simulating ordinary differential equations*
- **Author(s)**: Amine Othmane, Kathrin Flaßkamp
- **Copyright**: Copyright © 2025 Amine Othmane, Kathrin Flaßkamp (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.05493v2 (`arXiv:2504.05493v2`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All formalizable definitions, examples, propositions, remarks, algorithms, and case-study structures in the compiled manuscript (`main.tex`, `arXiv:2504.05493`) are formalized `sorry`-free in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2504_05493`, with zero external axiomatized megatheorems.

Canonical upstream carriers reused verbatim:
- Exact ODE flows and Grönwall estimates: `TauCeti.flowOfLipschitz` (`TauCeti.Dynamics.Flow.OfLipschitz`) and `ODE.dist_globalSolution_le` (`TauCeti.Analysis.ODE.GlobalSolution`).
- Runge–Kutta tableaux and Heun's method: `ButcherTableau`, `forwardEulerTableau`, `heunTableau`, `shuOsherRK3Tableau`, `heunStep`, `norm_heunStep_local_error_le` (`PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun`).
- Feedforward neural networks: `NeuralNetwork.AffineLayer`, `NeuralNetwork.ANNChain`, `NeuralNetwork.ANN`, `NeuralNetwork.multidimAct`, `NeuralNetwork.relu`, `NeuralNetwork.ANN.comp₃` (`PaperLib.NumericalAnalysis.NeuralNetwork.Operations`).

Scope notes:
- In Section 3.4 (Proposition 2) and Section 3.5 (Algorithm 1), literal transcriptions of two source formulas (`paperModifiedRHS` with `h^(p+1)` perturbation, and `verbatimAlg1Step` omitting `h^(p+1)` in Step 6 and `{}_p Φ_h` in Step 9) admit explicit compiling counterexamples documented in `## Formalization Notes`; the corresponding analytical theorems are formalized on the repaired modified equations (`modifiedRHS`, `secondOrderModifiedRHS`) and repaired hybrid solver (`hybridDiscreteFlow`).
- Section 4 formalizes the second-order-to-first-order mechanical ODE formulation (`SecondOrderMechODE`), the min-max `[0, 1]` neural-network scaling architecture (`scaledFeedforwardANN`), and the performance metrics (`computationalEffort`, `globalRelativeSqError`) together with concrete non-degenerate instantiations (`coupledOscillatorODE`, `eightDofMechODE`, `windTurbineScaledANN`, `windTurbinePipeline_intendedDomain_witness`); numerical simulation benchmarks and third-party OpenFast/CADynTurb lookup tables are empirical and out of scope for theorem proving.

## File Inventory & Section Mapping

| Paper Section | Content | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Sec. 2, Ex. 1–2 | Autonomous IVP, exact flow, one-step schemes, local error, order, Forward Euler & Heun | [ProblemSetup.lean](Papers/arxiv_2504_05493/ProblemSetup.lean) | `paramFlow`, `IsIVPSolutionOn`, `discreteTrajectory`, `localError`, `HasIntegratorOrder`, `eulerDiscreteFlow`, `heunDiscreteFlow`, `norm_eulerDiscreteFlow_localError_le`, `norm_heunDiscreteFlow_localError_le` |
| Sec. 3.1 | Feedforward ANNs and Lipschitz bounds (supremum & Euclidean norms) | [ProblemSetup.lean](Papers/arxiv_2504_05493/ProblemSetup.lean) | `lipschitzWith_multidimAct`, `lipschitzWith_ann_realize`, `lipschitzWith_ann_realizeEuclidVec`, `lipschitzWith_append_left` |
| Sec. 3.2 | Pointwise and empirical local-error training loss | [EnhancedIntegrator.lean](Papers/arxiv_2504_05493/EnhancedIntegrator.lean) | `pointwiseLocalErrorLoss`, `empiricalLocalErrorLoss`, `norm_localError_sub_nn_le_of_loss_le` |
| Sec. 3.3 | Enhanced discrete flow and Richardson extrapolation | [EnhancedIntegrator.lean](Papers/arxiv_2504_05493/EnhancedIntegrator.lean) | `enhancedDiscreteFlow`, `enhancedTrajectory`, `richardsonExtrapolation`, `richardsonExtrapolation_error_bound` |
| Sec. 3.4, Prop. 1 | Piecewise global error bound for enhanced integrators | [EnhancedIntegrator.lean](Papers/arxiv_2504_05493/EnhancedIntegrator.lean) | `enhancedErrorBound`, `globalErrorBound_enhanced`, `globalErrorBound_enhanced_of_one_lt`, `globalErrorBound_enhanced_of_eq_one`, `globalErrorBound_enhanced_of_lt_one`, `globalErrorBound_enhanced_heunDiscreteFlow` |
| Sec. 3.4, Prop. 2 | Modified differential equations & backward error analysis | [ModifiedEquation.lean](Papers/arxiv_2504_05493/ModifiedEquation.lean) | `paperModifiedRHS`, `paperModifiedEquation_counterexample`, `modifiedRHS`, `secondOrderModifiedRHS`, `modifiedFlow_error_bound`, `secondOrderModifiedFlow_error_bound`, `secondOrderModifiedFlow_order_p_add_three` |
| Sec. 3.5, Rem. 1, Alg. 1, Ex. 3 | Embedded error estimate, tolerance scaling, max/`ℓ²` checks, hybrid solver, embedded RK3-Heun reuse | [HybridSafetyNet.lean](Papers/arxiv_2504_05493/HybridSafetyNet.lean) | `localErrorEstimate`, `toleranceScale`, `nnDiscrepancy`, `normalizedDiscrepancy`, `safetyThreshold`, `maxNorm_normalizedDiscrepancy_le_iff`, `avgL2Norm_normalizedDiscrepancy_le_iff`, `verbatimAlg1Step_counterexample`, `hybridDiscreteFlow`, `hybridTrajectory_globalError_le`, `embeddedHeunRK3Tableau`, `embeddedHeunRK3Step_eq_heunStep_add`, `norm_embeddedHeunRK3Step_localError_le` |
| Sec. 4 | Second-order mechanical ODE, `[0, 1]` min-max ANN layers, timing/error metrics, 8-DOF/ReLU pipeline witness | [WindTurbineCaseStudy.lean](Papers/arxiv_2504_05493/WindTurbineCaseStudy.lean) | `SecondOrderMechODE`, `SecondOrderMechODE.isFirstOrderSolution_iff`, `componentScale`, `componentUnscale`, `scaledFeedforwardANN`, `realize_scaledFeedforwardANN`, `computationalEffort`, `globalRelativeSqError`, `coupledOscillatorODE`, `eightDofMechODE`, `windTurbineBaseANN`, `windTurbineScaledANN`, `windTurbinePipeline_intendedDomain_witness` |
| Umbrella | Re-exports all modules for `arXiv:2504.05493` | [arxiv-2504.05493.lean](Papers/arxiv_2504_05493/) | All public declarations in `Papers.arxiv_2504_05493` |
