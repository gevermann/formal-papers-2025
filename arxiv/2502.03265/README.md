# A time adaptive multirate Quasi-Newton waveform iteration for coupled problems

## Source & Attribution

- **Title**: *A time adaptive multirate Quasi-Newton waveform iteration for coupled problems*
- **Author(s)**: Niklas Kotarsky, Philipp Birken (Lund University, Centre for Mathematical Sciences)
- **Copyright**: Copyright © 2025 Niklas Kotarsky, Philipp Birken (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.03265 (`arXiv:2502.03265`, submitted 2025-02-05); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **all mathematical definitions, algorithms, lemmas, and theorems** in Sections 2 and 3 of `arXiv:2502.03265` (`waveformIterations.tex` and `QuasiNewton.tex`), together with the CFL-matched step-size formula, PI and dead-beat time-step controllers, and Lamé parameters in Sections 4 and 5 (`heatTestCase.tex` and `FSITestCase.tex`).

- **Computational experiments**: Sections 4 and 5 (`heatTestCase.tex` and `FSITestCase.tex`) report numerical simulations (preCICE / OpenFOAM / DUNE-FEM experiments and benchmark plots) containing no mathematical theorems; only their analytical controller and parameter formulas are formalized.

## Module & Section Mapping

| Source Location | Statement / Object | Lean Declaration | Module |
|:--- |:--- |:--- |:--- |
| `waveformIterations.tex:22-26` | Definition 1 (Strict time grid $\mathcal{T} \in \mathbb{R}^N$ on $[0, T_f]$) | `TimeGrid`, `TimeGrid.equidistant` | [`TimeGrid.lean`](Papers/arxiv_2502_03265/TimeGrid.lean) |
| `waveformIterations.tex:30-32` | Definition 2 (Continuous interpolation $\mathbf{I}_{\mathcal{T}}(x)$ & grid sampling $\mathbf{I}_{\mathcal{T}}(x)(\chi)$) | `gridInterp`, `continuous_gridInterp`, `gridInterp_node`, `gridSample` | [`TimeGrid.lean`](Papers/arxiv_2502_03265/TimeGrid.lean) |
| `QuasiNewton.tex:110, 179-199` | Interpolation matrices $\Phi, \Theta$, endpoint projection $G$, and right-endpoint invariance $G_{\mathrm{dst}}\Phi = G_{\mathrm{src}}$ | `interpMatrix`, `interpMatrix_mulVec`, `interpMatrix_self`, `lastStepExtract`, `lastStepExtract_mul_interpMatrix` | [`TimeGrid.lean`](Papers/arxiv_2502_03265/TimeGrid.lean) |
| `waveformIterations.tex:4-14` | Coupled ODEs and Gauss–Seidel waveform iteration fixed-point characterization | `CoupledODESystem`, `CoupledODESystem.IsSolution`, `CoupledODESystem.IsGaussSeidelStep`, `CoupledODESystem.isSolution_iff_gaussSeidel_fixedPoint` | [`WaveformIteration.lean`](Papers/arxiv_2502_03265/WaveformIteration.lean) |
| `waveformIterations.tex:57-89` | Poincaré–Steklov waveform operators and time-adaptive relaxation | `continuousPoincareSteklovStep`, `fixedGridWROperator`, `taRelaxationStep` | [`WaveformIteration.lean`](Papers/arxiv_2502_03265/WaveformIteration.lean) |
| `QuasiNewton.tex:5-80` | Fixed-grid QNWR, residual relation $r(x) = -\tilde{r}(H(x))$, time-adaptive QNWR on $\mathcal{T}_{QN}$, and reduction when $\mathcal{T}_{QN} = \mathcal{T}_2$ | `wrResidual`, `wrModifiedResidual`, `wrResidual_eq_neg_wrModifiedResidual`, `fixedGridQNWRStep`, `taQNWROperator`, `taQNWRStep`, `taQNWROperator_eq_fixedGrid_of_constant_grids`, `taQNWRStep_eq_fixedGrid_of_constant_grids` | [`WaveformIteration.lean`](Papers/arxiv_2502_03265/WaveformIteration.lean) |
| `heatTestCase.tex:49-61`, `FSITestCase.tex:30-36` | CFL-matched time steps, PI & dead-beat controllers, and Lamé parameters | `cflMatchedStepSize`, `piStepSizeController`, `deadBeatStepSizeController`, `lameFirstParam`, `lameShearModulus` | [`WaveformIteration.lean`](Papers/arxiv_2502_03265/WaveformIteration.lean) |
| `QuasiNewton.tex:130-156` | Lemma 1: Sherman–Morrison–Woodbury interpolation error formula and zero-error criterion | `isUnit_inv_sub_mul`, `woodbury_inv_coupled`, `woodbury_inv_sub_one`, `lemma_interpError`, `interpError_eq_zero_of_mul_eq_one`, `interpError_eq_zero_of_same_grid` | [`LinearAnalysis.lean`](Papers/arxiv_2502_03265/LinearAnalysis.lean) |
| `QuasiNewton.tex:164-166` | Theorem 1: Finite-step convergence of Quasi-Newton on linear coupled systems in $D + 1$ iterations | `AffineQNSequence`, `isUnit_transpose_mul_self_of_linearIndependent`, `theorem_finiteConvQN`, `theorem_finiteConvQN_timeAdaptive` | [`LinearAnalysis.lean`](Papers/arxiv_2502_03265/LinearAnalysis.lean) |
| `QuasiNewton.tex:177-213` | Theorem 2: Vanishing of the last-time-step residual $\hat{r}(\Phi x^*_{QN})(t_f) = 0$ | `finalTimeStepResidual`, `theorem_QNWRTATerm_matrix`, `theorem_QNWRTATerm` | [`LinearAnalysis.lean`](Papers/arxiv_2502_03265/LinearAnalysis.lean) |
| Section 3.3 | Joint non-vacuity witness on distinct 3-node and 2-node time grids | `exists_joint_nonvacuous_qnwr_witness` | [`LinearAnalysis.lean`](Papers/arxiv_2502_03265/LinearAnalysis.lean) |
