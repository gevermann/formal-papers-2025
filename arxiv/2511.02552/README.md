# Sparse Source Identification in Transient Advection-Diffusion Problems with a Primal-Dual-Active-Point Strategy (`arXiv:2511.02552v2`)

## Source & Attribution

- **Title**: *Sparse Source Identification in Transient Advection-Diffusion Problems with a Primal-Dual-Active-Point Strategy*
- **Author(s)**: Marco Mattuschka, Daniel Walter, Max von Danwitz, Alexander Popp
- **Copyright**: Copyright © 2026 Marco Mattuschka, Daniel Walter, Max von Danwitz, Alexander Popp (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.02552 (`arXiv:2511.02552v2`, `arXiv:2511.02552v2`); DOI: https://doi.org/10.1016/j.cma.2026.118854; *Computer Methods in Applied Mechanics and Engineering*, vol. 454, p. 118854, 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization verifies under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) all mathematical definitions, theorems, corollaries, algorithms, and discretization identities in Marco Mattuschka, Daniel Walter, Max von Danwitz, and Alexander Popp, *Sparse Source Identification in Transient Advection-Diffusion Problems with a Primal-Dual-Active-Point Strategy* (`arXiv:2511.02552v2`).

- **Included**:
  - Domain boundary partition ($\Gamma_+, \Gamma_0, \Gamma_-$), steady incompressible Navier–Stokes wind fields, classical and weak forward advection–diffusion equations $(\mathcal{P}_{\mathcal{K}})$, backward adjoint PDE $(\mathcal{P}_{\mathcal{Q}})$, exact time-reversal duality ($t = T - \bar{t}$), space–time sensor observation operators, moving-sensor trajectory confinement, and the drifted Gauss–Weierstrass fundamental solution (Sections 2.1, 4, and 5.1).
  - Contaminant release shape models $\mathcal{S}^1$ (radial basis kernel), $\mathcal{S}^2$ (elliptic Robin PDE and symmetric Green integral operator), and $\mathcal{S}^3$ (Dirac point source), together with quadratic source-space Tikhonov regularization $(\mathcal{P}_D)$ and the MAP normal equation (Sections 2.3, 2.4, and 5.3).
  - Lifted parameter-to-observable and pre-dual adjoint operators, sparse Tikhonov–Radon optimization $(\mathcal{P}_{\mathcal{M}})$, existence of sparse minimizers with $\bar{N}_{\mathrm{I}} + \bar{N}_{\mathrm{C}} \le N_{\mathrm{obs}}$ and dual support characterization (Theorem 1), non-uniqueness witness with simultaneous sparse and diffuse minimizers (Remark 1), and finite-dimensional active-set intensity optimality equivalence (Corollary 1) (Section 2.2).
  - Coupled Primal-Dual-Active-Point (PDAP) iteration (Algorithm 1), global $O(1/k)$ objective residual decay, positive-part dual violation convergence, finite-step stopping with a posteriori residual bound, asymptotic linear convergence under an active error bound, weak* cluster optimality, SUPG finite element matrices, exact discrete transpose adjoint duality, barycentric discrete Dirac evaluation, and the piecewise-linear nodal maximum principle (Sections 3, 4, and Remark 3).
- **Not included**: Empirical finite-element simulations, mesh generation workflows, and numerical benchmark tables in Section 5.
- **Statement discrepancies**: One notation discrepancy in Section 2.4 (line 377) is documented with a compiling counterexample and corrected statement in `README.md#formalization-notes`.

## Module Map

| Module | Source Coverage | Key Declarations (`Papers.arxiv_2511_02552.*`) |
| :--- | :--- | :--- |
| `Papers.arxiv_2511_02552.ForwardAdjoint` | Section 2.1 (`eq:forward_equation`, `eq:adjoint_equation`), Section 4 (`fig:convergence`), Section 5.1 (`eq:INS_strong`, `fig:example_baseline_moving_initial`) | `AdvectionDiffusion.IsClassicalForwardSolOn`, `AdvectionDiffusion.euclideanOpenBox_satisfiesWeakForwardForm_of_isClassicalForwardSolOn`, `AdvectionDiffusion.forwardResidual_neg_wind_timeReverse`, `AdvectionDiffusion.spaceTimeObsCLM`, `AdvectionDiffusion.forwardResidual_driftedHeatKernel_eq_zero`, `AdvectionDiffusion.inner_spaceTimeObsCLM_driftedInitialStateCLM_eq_integral_driftedAdjointZero` |
| `Papers.arxiv_2511_02552.SourceModels` | Section 2.3 (`sec:shapeFunctions`, `eq:gauss_blob`, `eq:elliptic_initial`, `eq:s3`), Section 2.4 (`subsec:Ltworeg`, `eq:regObjective`), Section 5.3.2 | `AdvectionDiffusion.rbfSource`, `AdvectionDiffusion.robinEllipticEquiv`, `AdvectionDiffusion.ellipticGreenInv`, `AdvectionDiffusion.diracSource`, `AdvectionDiffusion.isMinOn_quadSourceObjective_iff`, `AdvectionDiffusion.existsUnique_isMinOn_quadSourceObjective`, `AdvectionDiffusion.witness_quadSourceOptimality_ne_unstarred` |
| `Papers.arxiv_2511_02552.SparseInversion` | Section 2.2 (`sec:sparseReg`, `thm:optimality`, Remark 1, `coroll:finiteopt`, `fig:summary_measure`), Section 5.3.2–5.3.3 | `SparseInversion.inner_liftedPto_eq_integral`, `SparseInversion.radonForward_initialPredual_eq`, `SparseInversion.exists_sparse_minimizer_sparseContaminantObjective`, `SparseInversion.isMin_sparseContaminantObjective_iff_dual`, `SparseInversion.nonuniqueness_sparseContaminantObjective`, `SparseInversion.isMin_sparseContaminantObjective_iff_dual_of_isMinOn` |
| `Papers.arxiv_2511_02552.PDAPConvergence` | Section 3 (`sec:pdap`, `alg:pdap`, `eq:residual`), Section 4 (`sec:discretization`, `eq:weakAD`, `eq:dis_adj`, `eq:discret_dirac`, Remark 2), Remark 3 | `PDAPDiscretization.pdap_sublinear_residual_rate`, `PDAPDiscretization.pdap_dual_violation_tendsto_zero`, `PDAPDiscretization.pdap_finite_stopping_residual_bound`, `PDAPDiscretization.pdap_asymptotic_linear_convergence`, `PDAPDiscretization.pdap_weakStar_cluster_optimality`, `PDAPDiscretization.transpose_supgForwardStepMat`, `PDAPDiscretization.dotProduct_feMassMatrix_barycentricDiscreteDirac`, `PDAPDiscretization.affine_le_max_vertex_of_convex_comb` |
| `Papers.arxiv_2511_02552` | Top-level umbrella | Re-exports all modules above |

## Formalization Notes

### 1. Missing Hilbert Adjoint Symbol on $\mathcal{F}$ in the MAP Normal Equation (Section 2.4, line 377)

- **Compiled source location**: `main.tex` (`arXiv:2511.02552v2`), Section 2.4, line 377.
- **Discrepancy**: For the quadratic Tikhonov / MAP objective
  $$J_D(m) = \frac{1}{2\sigma^2}\|\mathcal{F} m - \bm{d}\|_{\mathbb{R}^{N_{\mathrm{obs}}}}^2 + \frac{1}{2}\|\mathcal{A}(m - m_{\mathrm{prior}})\|_{L^2(\Omega)^2}^2$$
  with $\mathcal{F} : D \to \mathbb{R}^{N_{\mathrm{obs}}}$ and $\bm{d} \in \mathbb{R}^{N_{\mathrm{obs}}}$, line 377 displays the closed-form first-order optimality equation as
  $$\bar{m} = \mathcal{H}^{-1}\!\left(\frac{1}{\sigma^2}\mathcal{F}\,\bm{d} + \mathcal{A}^2 m_{\mathrm{prior}}\right), \qquad \mathcal{H} = \frac{1}{\sigma^2}\mathcal{F}^*\mathcal{F} + \mathcal{A}^2.$$
  In general $D \neq \mathbb{R}^{N_{\mathrm{obs}}}$, so $\mathcal{F}\,\bm{d}$ is ill-typed unless $\mathcal{F}$ is replaced by its Hilbert adjoint $\mathcal{F}^* : \mathbb{R}^{N_{\mathrm{obs}}} \to D$. Even when $D = \mathbb{R}^{N_{\mathrm{obs}}}$ so that $\mathcal{F}\,\bm{d}$ is well-typed, omitting the adjoint symbol yields the wrong right-hand side whenever $\mathcal{F}$ is non-self-adjoint (and more generally $\mathcal{A}^2$ should be $\mathcal{A}^*\mathcal{A}$ when $\mathcal{A} : D \to H$ is not self-adjoint).
- **Compiling counterexample**: `Papers.arxiv_2511_02552.AdvectionDiffusion.witness_quadSourceOptimality_ne_unstarred` (`Papers/arxiv_2511_02552/SourceModels.lean`) constructs $D = \mathbb{R}^2$, $N_{\mathrm{obs}} = 2$, $\sigma = 1$, $\mathcal{A} = I$, $m_{\mathrm{prior}} = 0$, $\bm{d} = (1, 0)$, and the invertible linear map $\mathcal{F}(x_0, x_1) = (x_0 - x_1, x_0 + x_1)$, and proves that $\mathcal{H}^{-1}(\mathcal{F}\,\bm{d})$ does not minimize $J_D$.
- **Repaired formalization**: `Papers.arxiv_2511_02552.AdvectionDiffusion.quadSourceRhs` defines the right-hand side as $(1/\sigma^2)\mathcal{F}^*\bm{d} + \mathcal{A}^*\mathcal{A} m_{\mathrm{prior}}$, `isMinOn_quadSourceObjective_iff` proves equivalence with global minimization for any $\sigma > 0$, and `existsUnique_isMinOn_quadSourceObjective` establishes existence and uniqueness of $\bar{m} = \mathcal{H}^{-1}((1/\sigma^2)\mathcal{F}^*\bm{d} + \mathcal{A}^*\mathcal{A} m_{\mathrm{prior}})$ when $\mathcal{A}$ is bounded below.
