# High-order expansion of Neural Ordinary Differential Equations flows (`arXiv:2504.08769v1`)

Lean 4 (`v4.36.0`, `module` system) formalization of the mathematical theory from Dario Izzo, Sebastien Origer, Giacomo Acciarini, and Francesco Biscani, *High-order expansion of Neural Ordinary Differential Equations flows* (`arXiv:2504.08769v1`), in `namespace Papers.arxiv_2504_08769`.

## Formalization Notes

All citations below refer strictly to the compiled source `main.tex` (`arXiv:2504.08769v1`, 2025-04-02).

### 1. Closed-Form Event Transition Tensor (ETT) Component Count

- **Source location**: `main.tex`, lines 169–175 (`arXiv:2504.08769v1`).
- **Note**: In quantifying the total number of ETT components across orders $1 \le i \le k$ for state dimension $n$ and parameter dimension $|\theta|$, the displayed identity prints
  $$\sum_{i=1}^k \binom{n + |\theta| + i - 1}{i} = \frac{(n + |\theta| + i - 1)!}{k! \cdot (n + |\theta| - 1)!}.$$
  First, the dummy summation index $i$ appears unbound in the numerator on the right-hand side. Second, even with $i$ replaced by $k$, the expression $\frac{(n + |\theta| + k - 1)!}{k! \cdot (n + |\theta| - 1)!} = \binom{n + |\theta| + k - 1}{k}$ counts only homogeneous multi-indices of exact order $k$ (the $i = k$ term alone), omitting the cumulative hockey-stick shift and the $- 1$ adjustment for the excluded zeroth-order term. For $n + |\theta| \ge 1$ and $k \ge 1$, the exact total count is $\binom{n + |\theta| + k}{k} - 1 = \frac{(n + |\theta| + k)!}{k! \cdot (n + |\theta|)!} - 1$.
- **Lean counterexamples** (`Papers/arxiv_2504_08769/MultiIndexTaylor.lean`, `namespace Papers.arxiv_2504_08769`):
  - `ett_dim_discrepancy_bivariate`: for a minimal bivariate system ($n = 1$, $|\theta| = 1$, $k = 2$), the genuine ETT multi-index set `ettMultiIndexSet (1 + 1) 2` has cardinality $5$ (matching $\sum_{i=1}^2 \binom{1 + 1 + i - 1}{i} = 2 + 3 = 5$), whereas $(1 + 1 + 2 - 1)! / (2! \cdot (1 + 1 - 1)!) = 3 \ne 5$.
  - `ett_dim_discrepancy_lotkaVolterra`: for the Lotka–Volterra benchmark parameters in Table 1 ($n = 4$, $|\theta| = 18$, $k = 4$), `ettMultiIndexSet (4 + 18) 4` has cardinality $14949$, whereas $(4 + 18 + 4 - 1)! / (4! \cdot (4 + 18 - 1)!) = 12650 \ne 14949$.
- **Amended formalization**:
  - `card_ettMultiIndexSet_eq_sum`, `card_ettMultiIndexSet` (`(ettMultiIndexSet d k).card = (d + k).choose k - 1`), and `card_ettMultiIndexSet_eq_factorial` (`(ettMultiIndexSet (n + p) k).card = (n + p + k)! / (k! * (n + p)!) - 1`) in `Papers/arxiv_2504_08769/MultiIndexTaylor.lean`.
  - Exact benchmark counts for all four Table 1 problems (`14949`, `33866274974`, `1652484467204`, `2584930117769`) are verified in `table1_ett_dimensions` (`Papers/arxiv_2504_08769/NeuralFlowSynthesis.lean`).

### 2. Time Argument in the Time-Rescaled Augmented ODE

- **Source location**: `main.tex`, lines 334–345, specifically line 339 (`arXiv:2504.08769v1`).
- **Note**: When introducing the normalized time variable $\tau = t / T$ (so $t = T \tau$ and $\frac{d}{d\tau} = T \frac{d}{dt}$) to recast the variable-horizon event problem on $\tau \in [0, 1]$, line 339 prints the state ODE as
  $$\dot{\pmb x} = T \pmb f(\pmb x, \pmb \theta, \tau)$$
  with $\tau$ rather than $T\tau$ in the time slot of $\pmb f$ (and line 340 writes $\dot{\varepsilon} = T \frac{\partial e}{\partial t} + T \nabla_{\pmb x} e \cdot \pmb f$ without specifying the evaluation time $T\tau$). For autonomous vector fields, evaluating at $\tau$ or $T\tau$ coincides (`paperLiteralRescaledStateField_eq_of_autonomous`), whereas for time-dependent vector fields with $T \notin \{0, 1\}$, substituting $\tau$ instead of $T\tau$ integrates the wrong ODE and reaches a different state at $\tau = 1$.
- **Lean counterexample** (`Papers/arxiv_2504_08769/EventTransitionTensor.lean`, `namespace Papers.arxiv_2504_08769`):
  - `paperLiteralRescaled_counterexample`: for the smooth non-autonomous ODE $\dot{x} = f(x, \theta, t) = 2t$ on `TauCeti.CoordinateSpace 1` starting at $x(0) = 0$ with transversal fixed-time event $e(x, \theta, t) = t - 2$ ($T = 2$), the original trajectory at the event reaches `x_orig 2 0 = 4`, whereas the solution to the unscaled-time equation `paperLiteralRescaledStateField f θ 2 τ x = 4τ` from `x_lit 0 = 0` gives `x_lit 1 0 = 2 ≠ 4`.
- **Amended formalization**:
  - `rescaledEventField` (`(T • f x θ (T * τ), T * eventTotalDeriv f e x θ (T * τ))`), `rescaled_event_ode_of_orig`, and `rescaled_event_ode_iff` (the two-way equivalence under `T ≠ 0`) in `Papers/arxiv_2504_08769/EventTransitionTensor.lean`, proving that for any solution $x_{\mathrm{orig}}$ of $\dot{x} = f(x, \theta, t)$ and any $C^1$ event function $e$, the rescaled trajectory $x_{\mathrm{resc}}(\tau) = x_{\mathrm{orig}}(T\tau)$ and $\varepsilon_{\mathrm{resc}}(\tau) = \varepsilon_0 + e(x_{\mathrm{orig}}(T\tau), \theta, T\tau) - e(x_0, \theta, 0)$ solve `rescaledEventField` with terminal values $x_{\mathrm{resc}}(1) = x_{\mathrm{orig}}(T)$ and $\varepsilon_{\mathrm{resc}}(1) = e(x_{\mathrm{orig}}(T), \theta, T)$.

## Source & Attribution

- **Title**: *High-order expansion of Neural Ordinary Differential Equations flows*
- **Author(s)**: Dario Izzo, Sebastien Origer, Giacomo Acciarini, Francesco Biscani
- **Copyright**: Copyright © 2025 Dario Izzo, Sebastien Origer, Giacomo Acciarini, Francesco Biscani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.08769 (`arXiv:2504.08769v1`, compiled source `arXiv:2504.08769v1`, 2025-04-02); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

Every definition, lemma, and theorem across all seven modules is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

### Formalized Mathematical Content

- **Multi-index calculus and ETT combinatorics** (`MultiIndexTaylor.lean`): Euclidean state–parameter concatenation (`stateParamEquiv`), multi-index partial derivatives (`multiIndexPartial`), stars-and-bars and hockey-stick counts for Event Transition Tensor (ETT) multi-index sets (`card_ettMultiIndexSet`, `card_ettMultiIndexSet_eq_factorial`), multivariate Taylor polynomials (`mvTaylorPoly`, `mvTaylorPolyVec`), equivalence with Mathlib's `iteratedFDeriv`, explicit bivariate second-order expansion, quantitative `(k + 1)`-st order Lagrange remainder bounds, Peano `o(‖δz‖^k)` approximation, and coefficient uniqueness.
- **SIREN neural architectures and NeuralODE vector fields** (`SirenNetwork.lean`): `SirenLayer`, `SirenChain`, `SirenNet`, `SirenLayerSpec`, `SirenShape`, `SirenSpec`, smooth parameter unmarshaling (`evalWithParams`), affine min–max normalization to `[-1, 1]`, Sitzmann uniform initialization bounds (`ω₀ = 30`, `1/m`, `√(6/m)/ω₀`), `C^∞` / `C^ω` smoothness, boundedness, global Lipschitz regularity, global smooth flows for affine–neural ODEs (`affineNeural_global_smooth_flow`), Hamiltonian NeuralODE energy conservation (`neuralTotalHamiltonian_const_on_Icc`), Pontryagin time-optimal switching and bang–bang uniqueness (`pontryagin_bang_zero_unique_min`, `pontryagin_bang_max_unique_min`), closed-loop G&CNET fields (`gcnetClosedLoopVecField`), and scalar SIREN event surfaces (`sirenEventSurface`).
- **Continuous-time adjoint sensitivity** (`AdjointSensitivity.lean`): single-step and averaged dataset Euclidean prediction losses (`stepPredLoss`, `datasetPredLoss`), backward augmented adjoint ODE (`IsAdjointTrajectoryOn`), inner-product conservation laws pairing adjoints with forward state and parameter variational sensitivities (`TauCeti.timeDependentFlow` and `TauCeti.hasDerivAt_fderiv_timeDependentFlow`), backward existence and uniqueness, and exact state and parameter loss gradient identities (`adjoint_initial_eq_stepPredLoss_state_gradient`, `adjoint_lambda_eq_stepPredLoss_param_gradient`, `datasetPredLoss_param_gradient_eq_mean_adjoint`).
- **Event Transition Tensors and time-rescaled ODEs** (`EventTransitionTensor.lean`): State Transition Tensors (`stateTransitionTensor`), total event time derivative (`eventTotalDeriv`), transversality (`IsTransversalNominalEvent`), Implicit Function Theorem trigger times (`eventTriggerTime`) and event maps (`eventMap`), open-neighborhood `C^k` regularity, first-order saltation sensitivity (`hasFDerivAt_eventTriggerTime`, `hasFDerivAt_eventMap`), arbitrary-order ETT expansions and Lagrange remainders, fixed-time collapse (`eventTransitionTensor_fixedTime_eq_stt`), spherical and planar gate event manifolds (`sphericalEvent`, `planarGateEvent`), and the repaired non-autonomous rescaled augmented ODE (`rescaledEventField`, `rescaled_event_ode_of_orig`, `rescaled_event_ode_iff`).
- **Multivariate Taylor jet inversion** (`EventMapInversion.lean`): polynomial jet composition functoriality (`mvTaylorPoly_comp_eq`), exact truncated jet inversion (`eq_mvTaylorPoly_inv_of_comp`), the augmented event-input map and differential equivalence (`augmentedEventInputMap`, `augmentedEventInputEquiv`), polynomial substitution (`eventMapTaylorPoly_eq_subst_of_isLittleO`), identification of augmented-flow jet inversion with `eventMapTaylorPoly` (`augmented_jet_inversion_eq_eventMapTaylorPoly`), and concrete spherical and planar-gate nonvacuity witnesses.
- **Polynomial uncertainty propagation and multivariate MGFs** (`UncertaintyPropagation.lean`): joint raw moments (`jointMoment`), centered ETT variations (`ettPolyVariation`), Cauchy convolution power coefficients (`ettPolyPowCoeff`), exact raw and central second-moment formulas (`centralSecondMoment_ettPolyVariation_eq`), bivariate second-order specialization (`bivariate_ett_second_central_moment_eq`), bridge to `ProbabilityTheory.mgf`, real analyticity of the multivariate MGF (`analyticOnNhd_mvMgf`) under exponential integrability (including any a.e. box-bounded perturbation), and exact moment extraction via MGF partial derivatives at `0` (`multiIndexPartial_mvMgf_zero_eq_jointMoment`).
- **Synthesis, Table 1 benchmarks, and intended-domain witnesses** (`NeuralFlowSynthesis.lean`): exact ETT counts for all four Table 1 benchmarks (`table1_ett_dimensions`: `14949`, `33866274974`, `1652484467204`, `2584930117769`) and strict dimensionality reduction under subset selection (`stateOnlyEttDimension_lt_ettDimension`), continuous product uniform box probability measures (`productUniformBoxMeasure`), unified synthesis theorem (`trainedAffineNeural_adjoint_ett_mgf_synthesis`, `trainedAffineNeural_sirenEvent_synthesis`), and four concrete non-degenerate intended-domain witnesses covering nonlinear SIREN flows with SIREN event surfaces and box MGFs, 6D Hamiltonian NeuralODE energy conservation with spherical events, Pontryagin switching with bang–bang uniqueness, and 7D closed-loop G&CNET gate crossings with an 18-parameter `SirenSpec`.

### Outside Formal Scope

- **Empirical training, numerical simulations, and runtime benchmarks**: Training NeuralODEs and G&CNETs on empirical datasets (1900–1920 lynx–hare population data, Didymos–Dimorphos gravitational observations, comet 67P/Churyumov–Gerasimenko BGOE trajectories, quadcopter direct-optimization trajectories), Monte Carlo dispersion validations, empirical numerical estimates (such as the 72-day hunting shift, 10%/75%/90%/99.9% landing radii, 99.76% comet velocity compliance, and 98.1% gate-crossing accuracy), and runtime speedups comparing `heyoka`/LLVM Taylor integration against `torchdiffeq` (including external Supplementary Notes S1–S5 and Supplementary Table S1 referenced in prose) are empirical numerical artifacts rather than formal theorems, and are represented structurally via Table 1 benchmark specifications and concrete analytic witnesses.
- **Uncompiled auxiliary files**: In the source archive, only `main.tex` is compiled; `figures/siren.tex` and `figures/siren2.tex` are un-`\input`ed TikZ diagrams, and the `.png` figures (`figure1.png`, `lotka_volterra.png`, `image_cr3bp.png`, `67P.png`, `drone.png`, corresponding to Figures 1–5) are absent from the source archive, though the mathematical constructs described in their captions are formalized.

## Source-to-Module Correspondence

All source references refer to `main.tex` (`arXiv:2504.08769v1`).

| Source Section / Equation | Main Lean Module(s) | Key Exported Declarations |
|:--- |:--- |:--- |
| Results: Event Transition Tensors, Eq. (1) (`eq:dyn`), Eq. (2) STT expansion (lines 130–153) | `SirenNetwork.lean`, `EventTransitionTensor.lean`, `NeuralFlowSynthesis.lean` | `neuralOdeVecField`, `affineNeuralVecField`, `affineNeural_global_smooth_flow`, `stateTransitionTensor`, `flowTaylorPoly`, `abs_flow_sub_flowTaylorPoly_le`, `trainedAffineNeuralField` |
| Results: Event manifold, Eq. (3) (`eq:event_map`), Eq. (4) (`eq:ETT`) (lines 154–169) | `MultiIndexTaylor.lean`, `EventTransitionTensor.lean` | `stateParamEquiv`, `IsTransversalNominalEvent`, `eventTriggerTime`, `eventMap`, `exists_isOpen_contDiffOn_eventMap`, `hasFDerivAt_eventTriggerTime`, `hasFDerivAt_eventMap`, `eventTransitionTensor`, `eventMapTaylorPoly`, `abs_eventMap_sub_eventMapTaylorPoly_le` |
| Results: ETT dimensionality, Table 1 (`tab:problems`), subset selection (lines 169–195, 306) | `MultiIndexTaylor.lean`, `NeuralFlowSynthesis.lean` | `ettMultiIndexSet`, `card_ettMultiIndexSet`, `card_ettMultiIndexSet_eq_factorial`, `NeuralOdeBenchmarkSpec`, `ettDimension`, `stateOnlyEttDimension`, `table1_ett_dimensions`, `stateOnlyEttDimension_lt_ettDimension` |
| Results: Fixed-time collapse & Lotka–Volterra / Pontryagin switching (lines 205–237, Fig. 2 `fig:LV`) | `EventTransitionTensor.lean`, `SirenNetwork.lean`, `NeuralFlowSynthesis.lean` | `fixedTimeEvent`, `eventTransitionTensor_fixedTime_eq_stt`, `timeOptimalPontryaginH`, `switchingEventFun`, `pontryagin_bang_zero_unique_min`, `pontryagin_bang_max_unique_min`, `lotkaVolterraSirenSpec`, `witness_pontryagin_switching_bangBang` |
| Results: Binary asteroids / Hamiltonian NeuralODE & spherical event (lines 241–253, Fig. 3 `fig:image_cr3bp`) | `SirenNetwork.lean`, `EventTransitionTensor.lean`, `NeuralFlowSynthesis.lean` | `neuralTotalHamiltonian`, `hamiltonianNeuralField`, `neuralTotalHamiltonian_const_on_Icc`, `sphericalEvent`, `witness_hamiltonianNeural_sphericalEvent` |
| Results: Comet landing & Drone racing / G&CNET & neural/planar events (lines 256–302, Figs. 4–5 `fig:67P`, `fig:drone_racing`) | `SirenNetwork.lean`, `EventTransitionTensor.lean`, `NeuralFlowSynthesis.lean` | `gcnetClosedLoopVecField`, `sirenEventSurface`, `planarGateEvent`, `trainedAffineNeural_sirenEvent_synthesis`, `witness_nonlinearSiren_sirenEvent_boxSynthesis`, `witness_gcnet_planarGate_and_sirenSpec18` |
| Methods: Computing ETTs, rescaled ODE, map inversion (lines 318–364) | `EventTransitionTensor.lean`, `EventMapInversion.lean` | `rescaledEventField`, `rescaled_event_ode_of_orig`, `rescaled_event_ode_iff`, `mvTaylorPoly_comp_eq`, `eq_mvTaylorPoly_inv_of_comp`, `augmentedEventInputMap`, `augmentedEventInputEquiv`, `eventMapTaylorPoly_eq_subst_of_isLittleO`, `augmented_jet_inversion_eq_eventMapTaylorPoly` |
| Methods: Propagation of uncertainties & MGFs (lines 366–384) | `MultiIndexTaylor.lean`, `UncertaintyPropagation.lean`, `NeuralFlowSynthesis.lean` | `jointMoment`, `ettPolyVariation`, `ettPolyPowCoeff`, `centralSecondMoment_ettPolyVariation_eq`, `bivariate_ett_second_central_moment_eq`, `mvMgf`, `analyticOnNhd_mvMgf`, `multiIndexPartial_mvMgf_zero_eq_jointMoment`, `productUniformBoxMeasure`, `centralSecondMoment_eventMapTaylorPoly_eq_mvMgf` |
| Methods: Neural architectures, Eq. (5) (`eq:SIREN`) (lines 385–401) | `SirenNetwork.lean` | `SirenLayer`, `SirenChain`, `SirenNet`, `SirenSpec`, `sirenMinMaxNorm`, `sirenFirstInitBound`, `sirenHiddenInitBound`, `SirenNet.contDiff_eval`, `SirenNet.exists_lipschitzWith_eval` |
| Methods: Data-driven training, Eq. (6) (`eq:aug_adjoint`) (lines 403–432) | `AdjointSensitivity.lean`, `NeuralFlowSynthesis.lean` | `stepPredLoss`, `datasetPredLoss`, `IsAdjointTrajectoryOn`, `paramFlow`, `exists_isAdjointTrajectoryOn_paramFlow`, `adjoint_initial_eq_stepPredLoss_state_gradient`, `adjoint_lambda_eq_stepPredLoss_param_gradient`, `datasetPredLoss_param_gradient_eq_mean_adjoint` |

## Formalization Conventions and Notational Disambiguations

- **Euclidean spaces and flows**: All finite-dimensional Euclidean spaces are modeled canonically on `TauCeti.CoordinateSpace d` (`WithLp 2 (Fin d → ℝ)`), and parameterized ODE flows use `TauCeti.timeDependentFlow` and `TauCeti.flowOfLipschitz`.
- **Routine notational disambiguations in `main.tex` (`arXiv:2504.08769v1`)**:
  - Line 420 writes `\dot{\pmb x} = \pmb f(\pmb x, \pmb p, t)` in Eq. (6) (`eq:aug_adjoint`) while lines 413 and 422 take derivatives with respect to the full parameter vector `\pmb \theta`; `AdjointSensitivity.lean` parameterizes `f` uniformly by `θ : TauCeti.CoordinateSpace p`.
  - Line 372 prints the bivariate mixed partial as `\partial^2 x_e / (\partial x_e \partial \theta)` rather than `\partial^2 x_e / (\partial x_0 \partial \theta)`; `mvTaylorPoly_two_bivariate_sub` (`MultiIndexTaylor.lean`) and `bivariate_ett_expansion` (`UncertaintyPropagation.lean`) formalize the mathematically intended derivative with respect to `(x_0, θ)`.
  - Line 334 describes `\epsilon = de/dt` in prose whereas lines 340–342 evolve `\varepsilon` from `\varepsilon(0) = e(\pmb x(0), \pmb \theta, 0)` with `\dot{\varepsilon} = T \partial_t e + T \nabla_{\pmb x} e \cdot \pmb f`; `rescaled_event_ode_of_orig` and `rescaled_event_ode_iff` model `\varepsilon(\tau) = \varepsilon_0 + e(x(T\tau), \theta, T\tau) - e(x_0, \theta, 0)`.
  - Line 360 reuses the forward polynomial symbol `\mathcal{P}^k_{\varepsilon_f}` on the inverted map `\delta T^*`, and line 363 refers to an "order-$n$" representation where $k$ is the Taylor expansion order ($n$ being state dimension); `eq_mvTaylorPoly_inv_of_comp` and `augmented_jet_inversion_eq_eventMapTaylorPoly` track the exact degree-$k$ inverse polynomial.

## Building

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2504_08769'
```
