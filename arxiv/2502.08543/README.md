# Interacting Particle Systems Modeling Self-Propelled Motions (`arXiv:2502.08543v1`)

Lean 4 formalization of the mathematical models, continuum mean-value diffusion scaling limit, and discrete-time dynamical bifurcation analysis of Saori Morimoto, Makoto Katori, and Hiraku Nishimori, *"Interacting Particle Systems Modeling Self-Propelled Motions"* (`arXiv:2502.08543v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Interacting Particle Systems Modeling Self-Propelled Motions*
- **Author(s)**: Saori Morimoto, Makoto Katori, Hiraku Nishimori
- **Copyright**: Copyright © 2025 Saori Morimoto, Makoto Katori, Hiraku Nishimori (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.08543 (`arXiv:2502.08543v1`); arXiv cond-mat.stat-mech (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

The paper models self-propelled camphor floats on a water surface $z = 0$ by coupling the equations of motion of a camphor disk to random walkers representing camphor molecules diffusing in $z \le 0$ and sublimating at $z = 0$. All formalizable definitions, scaling derivations, and theoretical propositions in Sections 1, 2.1, and 3 (`arXiv:2502.08543v1`) are formalized under standard Lean axioms inside `namespace Papers.arxiv_2502_08543`:

1. **Stochastic Newtonian and Viscous-Motion Models (`StochasticModel.lean`)**:
   - Section 1 background functions (`surfaceTension` and `supplyRate` from the deterministic model of Nishimori et al., 2017) with positivity, upper/lower bounds, and strict antitonicity in $|u|$.
   - Section 2.1 three-dimensional stochastic Newtonian-motion model on `EuclideanSpace ℝ (Fin 3)`: directional sensing boxes (`regionXPos`, `regionXNeg`, `regionYPos`, `regionYNeg`, `sensingRegion`) with disjointness proofs, empirical point-mass measure `empiricalMeasure3D` constructed from `MeasureTheory.Measure.dirac` with exact surviving-walker evaluation `empiricalMeasure3D_apply`, asymmetry-induced driving force `drivingForce3D`, and discrete Newtonian trajectories `newtonianTraj` confined to the water surface $z = 0$.
   - Section 3.1 one-dimensional overdamped viscous-motion update `viscousVelUpdate` and exact single-generation walker-count difference `viscousVelUpdate_simple` under one-unit walker survival.

2. **Mean-Value Motion, Diffusion Scaling Limit, and 1D Dynamical System (`MeanValueLimit.lean`)**:
   - Section 3.1.2 one-dimensional standard Brownian motion transition probability density `bmTransitionDensity` defined directly via `ProbabilityTheory.gaussianPDFReal`, together with its closed-form formula, positivity, spatial symmetry, unit total integral, and spatial derivative.
   - Exponential (`expSublimation`) and one-step (`oneStepSublimation`) sublimation functions, mean-value velocity `meanValueVel`, rigorous second-order symmetric interval-integral derivative limit `tendsto_symmetric_intervalIntegral_div_sq`, and convergence `tendsto_meanValueVel` to the derivative-coupled Markov chain `markovChainVel` as $L_x \to 0^+$ with $N \beta L_x^2 / \mu \to \alpha \ell$.
   - Section 3.2 reduction under one-step sublimation to the autonomous one-dimensional discrete-time dynamical system `velUpdateMap`.

3. **Dimensionless Rescaling, Lambert $W$ Conjugation, and Three-Phase Bifurcation (`DynamicalBifurcation.lean`)**:
   - Section 3.2.1 rescaling $V = v / (2\sqrt{D})$ and $C = 4\sqrt{\pi} D^{3/2} / (\alpha \ell) > 0$, semiconjugating `physicalVelMap α ℓ D` to `dimlessMap C` (`x ↦ C⁻¹ x exp(-x²)`).
   - Remark 2 transformation $Y = -2V^2 \le 0$ satisfying $C^2 Y_{n+1} = Y_n e^{Y_n}$, inverted via the principal branch `Real.lambertW` ($W_0$) for $|V| \le 1/\sqrt{2}$ and lower real branch `Real.lambertWNeg` ($W_{-1}$) for $|V| \ge 1/\sqrt{2}$.
   - Exact fixed-point classification (`isFixedPt_dimlessMap_iff_of_one_le`, `isFixedPt_dimlessMap_iff_of_lt_one`) and complete three-phase stability and bifurcation theorem (`proposition_3_1_classification`, Proposition 3.1 of the paper) expressed on canonical discrete-time stability predicates (`Dynamics.IsDiscreteLyapunovStable`, `Dynamics.IsDiscreteLocallyAsymptoticallyStable`, `Dynamics.IsDiscreteGloballyAsymptoticallyStableIn`):
     - **Phase (i) Rest phase ($C \ge 1$)**: unique stationary point $v_* = 0$, globally asymptotically stable on $\mathbb{R}$ (including the marginal pitchfork point $C = 1$).
     - **Phase (ii) Steady-motion phase ($e^{-1} < C < 1$)**: three stationary points $v_* \in \{0, \pm 2\sqrt{-D \log C}\}$; $v_* = 0$ is Lyapunov unstable while $v_* = \pm 2\sqrt{-D \log C}$ are locally asymptotically stable.
     - **Phase (iii) Oscillatory phase ($0 < C < e^{-1}$)**: three stationary points $v_* \in \{0, \pm 2\sqrt{-D \log C}\}$, all three of which are Lyapunov unstable.
   - Section 3.3 parameter specializations `effectiveLength` and `benchmarkBifurcationParam`, verifying that $\ell = 0.01$, $\ell = 0.1$, and $\ell = 0.5$ (at $\alpha = 50$, $D = 1/2$) fall in phases (i), (ii), and (iii) respectively.

Numerical Monte Carlo trajectory plots in Sections 2.2 and 3.3 (Figures 1–4 and 6–8) are descriptive illustrations of discrete simulations and are outside the formal theorem scope.

## Section-to-Module Mapping

| Source Section (`arXiv:2502.08543v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (`\eqref{eq:gamma}`, `\eqref{eq:S}`) | `Papers/arxiv_2502_08543/StochasticModel.lean` | `surfaceTension`, `supplyRate`, `surfaceTension_strictAnti_abs` |
| Section 2.1 (`\eqref{eq:size}`–`\eqref{eq:eq_motion}`) | `Papers/arxiv_2502_08543/StochasticModel.lean` | `sensingRegion`, `empiricalMeasure3D`, `empiricalMeasure3D_apply`, `drivingForce3D`, `newtonianTraj`, `newtonianTraj_z_eq_zero` |
| Section 3.1 (`\eqref{eq:viscous1a}`–`\eqref{eq:simple_viscous}`) | `Papers/arxiv_2502_08543/StochasticModel.lean` | `empiricalMeasure1D`, `viscousForce1D`, `viscousVelUpdate`, `viscousVelUpdate_simple` |
| Section 3.1.2 (`\eqref{eq:tpd}`–`\eqref{eq:G2}`) | `Papers/arxiv_2502_08543/MeanValueLimit.lean` | `bmTransitionDensity`, `integral_bmTransitionDensity`, `meanValueVel`, `markovChainVel`, `tendsto_meanValueVel` |
| Section 3.2 (`\eqref{eq:dynamical1}`–`\eqref{eq:dynamics3}`) | `Papers/arxiv_2502_08543/MeanValueLimit.lean` | `velUpdateMap`, `markovChainVel_oneStepSublimation` |
| Section 3.2.1 (`\eqref{eq:V1}`–`\eqref{eq:stability1A}`, Prop. 3.1) | `Papers/arxiv_2502_08543/DynamicalBifurcation.lean` | `dimlessVel`, `bifurcationParam`, `dimlessMap`, `quadCoord`, `lambertW_quadCoord_eq_of_abs_le`, `lambertWNeg_quadCoord_eq_of_abs_ge`, `stabilityMultiplier`, `proposition_3_1_classification` |
| Section 3.3 (`\eqref{eq:parameter1}`–`\eqref{eq:C2}`) | `Papers/arxiv_2502_08543/DynamicalBifurcation.lean` | `effectiveLength`, `benchmarkBifurcationParam`, `bifurcationParam_benchmark_eq`, `benchmarkBifurcationParam_phase_i`, `benchmarkBifurcationParam_phase_ii`, `benchmarkBifurcationParam_phase_iii` |
