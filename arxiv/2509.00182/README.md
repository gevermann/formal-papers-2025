# Newton-Flow Particle Filters based on Generalized Cramér Distance

Formalization in Lean 4 of Uwe D. Hanebeck, *Newton-Flow Particle Filters based on Generalized Cramér Distance* (`arXiv:2509.00182v1`).

## Formalization Notes

The notes below record statements in the compiled source of Uwe D. Hanebeck, *Newton-Flow Particle Filters based on Generalized Cramér Distance* (`arXiv:2509.00182v1`) that require additional assumptions beyond those explicitly stated in the paper, together with machine-checked counterexamples and sharp positive conditions.

### 1. Positive Definiteness of the Cramér–von Mises Hessian (`Appendix.tex`, line 217)

- **Compiled claim**: `Appendix.tex`, Subsection A.3 (line 217) asserts unconditionally: *"The Hesse matrix is symmetric and positive definite"* (referring to `Eq_Hessian`, and carried over to the recursive Hessian in `DistanceMeasure.tex`, Eqs. (242) and (252)).
- **Status**: Symmetry (`Hᵀ = H`) holds unconditionally for both the general Hessian (`cramerHessMatrix_isSymm` in `Papers/arxiv-2509.00182/CramerCalculus.lean`) and the recursive Hessian (`recHessMatrix_isSymm` in `Papers/arxiv-2509.00182/HessianPositivity.lean`). Positive definiteness, however, does not hold unconditionally for arbitrary parameters `K`, `d_min`, weights, and particle locations:
  1. **Small penalty `K` with `d_min > 1`**: `not_cramerHessMatrix_posDef_counterexample` (`Papers/arxiv-2509.00182/CramerCalculus.lean`) exhibits unit-weight one-component Dirac mixtures (`N = L = M = 1`) at `0` with `d_min = 2` and `K = 1`, for which the unique diagonal entry of `cramerHessMatrix` is `2 - 4 log 4 < 0`.
  2. **Small penalty `K` even with `0 < d_min < 1` and distinct locations**: `not_cramerHessMatrix_posDef_small_d_min_counterexample` (`Papers/arxiv-2509.00182/HessianPositivity.lean`) exhibits `N = L = M = 1`, `d_min = 1 / 2`, `K = 1`, `x_ref 0 = 0`, and `x 0 = 10`, for which `log(d_min² + ‖x 0 - x_ref 0‖²) > 4` forces the diagonal entry of `cramerHessMatrix` to be strictly negative.
  3. **Coincident particles in the recursive Hessian**: `not_recHessMatrix_posDef_of_coincident` (`Papers/arxiv-2509.00182/HessianPositivity.lean`) proves that for every dimension `N ≥ 1`, particle count `L ≥ 2`, and arbitrary `K` and `d_min`, whenever two particles occupy the same location (`x i = x j`, `i ≠ j`) with `w i ≠ 0 ∨ w j ≠ 0` (which always holds for positive-weight Dirac mixtures), `recHessMatrix` has a nontrivial null vector, `det = 0`, and fails to be positive definite.
- **Sharp sufficient conditions**: Positive definiteness is proved under strict block diagonal dominance (`cramerHessMatrix_posDef_of_diagDom`), for a single approximating particle with sufficiently large `K` (`cramerHessMatrix_posDef_of_one_particle_large_K` and `recHessMatrix_posDef_of_one_particle`, needing `K > 2 log(d_min²)`), and for two uniformly weighted distinct particles with `d_min ≠ 0` and sufficiently large `K` (`recHessMatrix_posDef_of_two_uniform`).

### 2. Nonnegativity of `D` in `√D` (`Appendix.tex`, lines 51–59, Eq. `Eq_CvD`)

- **Compiled claim**: `Appendix.tex`, Subsection A.1 (line 51) defines the generalized Cramér–von Mises distance as `√D`, where `D = D_{x̃x̃} - 2 D_{xx̃} + D_{xx} + K D_E` (Eq. `Eq_CvD`) uses the regularized kernel `𝒟(d) = ‖d‖² log(d_min² + ‖d‖²)` (`Appendix.tex`, Eq. (86)).
- **Status**: As noted in `Appendix.tex` (line 111, fn. 1), the paper minimizes the smooth quadratic objective `D` directly rather than `√D`. As a real-valued function, `D` can take strictly negative values when `K` is not large enough relative to particle separation:
  - `not_generalizedCramerDist_nonneg_counterexample` (`Papers/arxiv-2509.00182/HessianPositivity.lean`) proves that for `N = L = M = 1`, unit weights, `d_min = 1 / 2`, `K = 1`, `x_ref 0 = 0`, and `x 0 = 2`, `generalizedCramerDist` evaluates to `4 * (1 - 2 * log(17 / 4)) < 0`.
- **Formalization note**: All gradient, Hessian, and particle-flow derivations in Sections 4–5 and Appendix A.2–A.3 depend only on the smooth quadratic function `D = generalizedCramerDist` and are unaffected.

## Source & Attribution

- **Title**: *Newton-Flow Particle Filters based on Generalized Cramér Distance*
- **Author(s)**: Uwe D. Hanebeck
- **Copyright**: Copyright © 2025 Uwe D. Hanebeck (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.00182 (`arXiv:2509.00182v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate calculations, and theorems are formalized **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) using `EuclideanSpace ℝ (Fin N)`, Mathlib measures (`Measure.dirac`, `Measure.withDensity`), Fréchet derivatives and gradients (`HasDerivAt`, `HasFDerivAt`, `HasGradientAt`), and finite-dimensional matrices (`Matrix`, `Matrix.IsSymm`, `Matrix.PosDef`).

- **Covered mathematical sections**:
  - **Section 2 (`ProbForm.tex`)**: Continuous Bayesian filter step (`normConst`, `posteriorDensity`, `integral_posteriorDensity_eq_one`), Dirac Mixture Densities (`DiracMixture` probability measures and expectation formulas), Radon–Nikodym `Measure.withDensity` update for Dirac mixtures (`withDensity_diracMixture_toMeasure`, `bayesPosteriorDM_toMeasure_eq_withDensity`), uniform-prior posterior simplification, and additive measurement noise likelihood (`additiveNoiseLikelihood`).
  - **Section 3 (`Homotopy.tex`)**: Progressive likelihood axioms (`IsProgressiveLikelihood`), power and nonlinear power schedules (`powerProgressiveLikelihood`, `generalizedPowerLikelihood`), additive zero-mean Gaussian progressive likelihood (`gaussianProgressiveLikelihood`, positivity, upper bound `≤ 1` for positive semidefinite precision matrices, and artificial-time derivatives), and `γ = 0, 1` boundary identities for continuous and Dirac-mixture posteriors.
  - **Section 4 (`NewtonFlow.tex`)**: Derivation of the implicit Newton flow ODE `H η'(γ) + J = 0` from local-minimum stationarity (`implicit_newton_flow_of_isLocalMin`, `implicit_newton_flow_matrix`), equivalence with the explicit inverted ODE `explicitNewtonFlowRHS` for nonsingular Hessians (`implicit_newton_flow_iff_explicit`), and two-stage Bayesian update composition via `effectiveLikelihood` (`posteriorDensity_effectiveLikelihood_comp`, `bayesPosteriorDM_effectiveLikelihood_comp`, `logDeriv_effectiveLikelihood`).
  - **Section 5 & Appendix A (`DistanceMeasure.tex`, `Appendix.tex`)**: Regularized Cramér–von Mises kernel `cramerKernel`, half-gradient `cramerKernelGrad`, kernel Hessian `cramerKernelHess`, full distance `generalizedCramerDist` (symmetry, self-vanishing, permutation invariance), exact Fréchet gradients and stacked `(η, γ)` Fréchet derivative (`hasGradientAt_generalizedCramerDist_packed`, `hasFDerivAt_cramerGrad_packed_prod`), end-to-end derivation of the iterative particle flow ODE (`iterativeParticleFlowODE_of_isLocalMin`), instantaneous effective-likelihood reset (`hasDerivAt_effectiveRefWeight_self`) and specializations (`recFlowWeightDeriv_generalizedPower`, `recFlowWeightDeriv_gaussian`), equivalence between `IsRecursiveParticleFlowODE` and `IsIterativeParticleFlowODE`, Hessian symmetry and positive-definiteness conditions (`recHessMatrix_isSymm`, `cramerHessMatrix_posDef_of_diagDom`, `recHessMatrix_posDef_of_one_particle`, `recHessMatrix_posDef_of_two_uniform`), joint non-vacuity witness (`nonvacuous_gaussian_recursive_flow_witness`), and counterexamples for `Appendix.tex` lines 51 and 217 (documented in `## Formalization Notes`).
- **Scope notes**: Sections 1 and 6 (`Intro.tex`, `Conclusions.tex`) are narrative overview and discussion without standalone mathematical statements; the uncompiled fragment after `\endinput` in `DistanceMeasure.tex` is outside the compiled paper. Two statements in `Appendix.tex` requiring stronger assumptions (`K` large and distinct particles) are documented with machine-checked counterexamples in `## Formalization Notes`.

## Module Map

- [Papers/arxiv-2509.00182.lean](Papers/arxiv_2509_00182/) — Umbrella module importing all six submodules.
- [Defs.lean](Papers/arxiv_2509_00182/Defs.lean) — Core definitions for continuous/Dirac-mixture Bayesian updates, progressive likelihoods, Cramér kernel, gradient blocks, and Hessian blocks.
- [HomotopyAndFlow.lean](Papers/arxiv_2509_00182/HomotopyAndFlow.lean) — Homotopy continuation schedules, derivatives, abstract/matrix Newton flow ODEs, and effective-likelihood calculus.
- [CramerCalculus.lean](Papers/arxiv_2509_00182/CramerCalculus.lean) — Kernel and distance symmetry/invariance, Fréchet gradients/Hessians, diagonal-dominance positivity, and Hessian counterexamples.
- [ParticleFlowODE.lean](Papers/arxiv_2509_00182/ParticleFlowODE.lean) — Iterative and recursive particle flow ODEs, effective-weight reset derivatives, and recursive–iterative equivalence.
- [FlowSynthesis.lean](Papers/arxiv_2509_00182/FlowSynthesis.lean) — Dirac integration, `withDensity` Bayes update, local-minimum derivation of Newton flow, two-stage effective-likelihood composition, and end-to-end iterative ODE derivation.
- [HessianPositivity.lean](Papers/arxiv_2509_00182/HessianPositivity.lean) — Recursive Hessian symmetry and positive definiteness, `N`-dimensional non-vacuity witness, and sharp counterexamples.
