# Formalization of `arXiv:2503.19185`: Least Squares with Equality Constraints Extreme Learning Machines for the Resolution of PDEs

Formalization in Lean 4 of the mathematical theory, numerical linear algebra, method comparisons, and analytical PDE benchmark problems from *Least Squares with Equality constraints Extreme Learning Machines for the resolution of PDEs* (`arXiv:2503.19185`).

## Formalization Notes

The notes below record mathematical discrepancies identified during the Lean 4 formalization of *Least Squares with Equality constraints Extreme Learning Machines for the resolution of PDEs* by Davide Elia De Falco, Enrico Schiassi, and Francesco Calabrò (`arXiv:2503.19185`, June 2025).

### 1. Missing Interior Collocation Matrix $\bm{A}$ in Reduced Right-Hand Side

- **Source location**: `LSE.tex`, Section 2.4, line 75 (`arXiv:2503.19185`, June 2025).
- **Compiled source statement**: In Section 2.4 (`LSE.tex`, lines 66–77), substituting $\bm{\beta} = \bm{V} \begin{bmatrix} \bm{y} \\ \bm{z} \end{bmatrix} = \bm{V}_r \bm{y} + \bm{V}_\perp \bm{z}$ (where $\bm{V}_r \in \mathbb{R}^{L \times r}$ has orthonormal columns spanning $\ker(\bm{C})^\perp$ and $\bm{V}_\perp \in \mathbb{R}^{L \times (L - r)}$ has orthonormal columns spanning $\ker(\bm{C})$) into $\bm{A}\bm{\beta} - \bm{f}$ yields at line 75:
  $$\bm{A}\bm{V}_\perp\bm{z} - \left(\bm{f} - \bm{V}_r\bm{y}\right) = \bm{\tilde{A}}\bm{z} - \bm{\tilde{f}}.$$
- **Note**:
  1. *Dimensional conformity when $N_I \neq L$*: Here $\bm{A} \in \mathbb{R}^{N_I \times L}$, $\bm{f} \in \mathbb{R}^{N_I}$, $\bm{V}_r \in \mathbb{R}^{L \times r}$, and $\bm{y} \in \mathbb{R}^r$, so $\bm{V}_r \bm{y} \in \mathbb{R}^L$ whereas $\bm{f} \in \mathbb{R}^{N_I}$. Thus $\bm{f} - \bm{V}_r \bm{y}$ is only well-formed when $N_I = L$ (and is undefined in the paper's over-parameterized setting $L = 2(N_I + N_B) > N_I$).
  2. *Strict suboptimality even when $N_I = L$*: Expanding $\bm{A}(\bm{V}_r \bm{y} + \bm{V}_\perp \bm{z}) - \bm{f}$ yields $\bm{A}\bm{V}_\perp\bm{z} - (\bm{f} - \bm{A}\bm{V}_r\bm{y})$. Even when $N_I = L$ makes $\bm{f} - \bm{V}_r\bm{y}$ dimensionally conformant, omitting the matrix factor $\bm{A}$ yields a different reduced least-squares target whose minimizer $\bm{z}_{\mathrm{err}}$ reconstructs a feasible weight vector $\bm{\beta}_{\mathrm{err}} = \bm{V}_r\bm{y} + \bm{V}_\perp\bm{z}_{\mathrm{err}}$ satisfying $\bm{C}\bm{\beta}_{\mathrm{err}} = \bm{g}$ with strictly larger interior residual $\|\bm{A}\bm{\beta}_{\mathrm{err}} - \bm{f}\|_2 > \|\bm{A}\bm{\beta}^* - \bm{f}\|_2$.
- **Compiling Lean counterexample**:
  - Formalized in [LseElm.lean](Papers/arxiv_2503_19185/LseElm.lean) as `Papers.arxiv_2503_19185.erratum_lse_missing_matrix_counterexample` and `Papers.arxiv_2503_19185.exists_erratum_lse_missing_matrix_counterexample`.
  - Concrete $N_B = 1$, $N_I = L = 2$ instance:
    $$\bm{C} = \begin{bmatrix} 1 & 0 \end{bmatrix}, \qquad \bm{A} = \begin{bmatrix} 3 & 1 \\ 0 & 1 \end{bmatrix}, \qquad \bm{f} = \begin{bmatrix} 0 \\ 0 \end{bmatrix}, \qquad \bm{g} = \begin{bmatrix} 1 \end{bmatrix}.$$
    For every singular value decomposition `svd : MatrixSvd C`:
    - Using the exact reduced right-hand side $\bm{\tilde{f}} = \bm{f} - \bm{A}\bm{V}_r\bm{y}$ produces $\bm{\beta}^* = \begin{bmatrix} 1 \\ -3/2 \end{bmatrix}$ with $\bm{C}\bm{\beta}^* = \bm{g}$ and $\|\bm{A}\bm{\beta}^* - \bm{f}\|_2^2 = \frac{9}{2}$.
    - Using $\bm{f} - \bm{V}_r\bm{y}$ produces $\bm{\beta}_{\mathrm{err}} = \begin{bmatrix} 1 \\ -1/2 \end{bmatrix}$ with $\bm{C}\bm{\beta}_{\mathrm{err}} = \bm{g}$ and $\|\bm{A}\bm{\beta}_{\mathrm{err}} - \bm{f}\|_2^2 = \frac{13}{2} > \frac{9}{2}$.
- **Amended statement in formalization**:
  - `MatrixSvd.reducedRhs` in [Defs.lean](Papers/arxiv_2503_19185/Defs.lean) defines $\bm{\tilde{f}} := \bm{f} - \bm{A}\bm{V}_r\bm{y}$.
  - `MatrixSvd.interior_residual_reconstruct`, `MatrixSvd.isConstrainedMinimizer_iff`, `MatrixSvd.isTwoStageMinimizer_iff`, and `MatrixSvd.solveConstrained_isMin` in [LseElm.lean](Papers/arxiv_2503_19185/LseElm.lean) prove exact residual equality and equivalence with the equality-constrained least-squares problem.

### 2. Notational Note in Section 4.6 (`parabolic.tex`, line 7)

- **Source location**: `parabolic.tex`, Section 4.6, line 7 (`arXiv:2503.19185`, June 2025).
- **Note**: In the prose statement of the exact traveling-wave solution to the 1D Burgers–Fisher equation $\frac{\partial u}{\partial t} + u \frac{\partial u}{\partial x} = \frac{\partial^2 u}{\partial x^2} + u(1 - u)$, the left-hand side is written $u(t) = \frac{1}{2} + \frac{1}{2}\tanh\!\left(\frac{5}{8}t - \frac{x}{4}\right)$ while the right-hand side depends explicitly on both $x$ and $t$. In [SingularAndParabolicBenchmarks.lean](Papers/arxiv_2503_19185/SingularAndParabolicBenchmarks.lean), `burgersFisherExactSol` defines the two-variable space-time function $u(x, t) = \frac{1}{2} + \frac{1}{2}\tanh\!\left(\frac{5}{8}t - \frac{x}{4}\right)$ and proves `burgersFisherExactSol_isSolution`.

## Source & Attribution

- **Title**: *Least Squares with Equality constraints Extreme Learning Machines for the resolution of PDEs*
- **Author(s)**: Davide Elia De Falco, Enrico Schiassi, Francesco Calabrò
- **Copyright**: Copyright © 2025 Davide Elia De Falco, Enrico Schiassi, Francesco Calabrò (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.19185 (`arXiv:2503.19185`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Deductive scope vs. numerical experiments**: All mathematical formulations, operator linearity properties, hard/soft/equality-constrained ELM reductions, KKT conditions, projected feature bases, spectral singular-value and condition-number comparisons, asymptotic `λ → ∞` convergence, Gauss–Newton chain rules, RMSE metrics, point/parameter scaling laws, and exact analytical PDE solutions in Sections 1–4 are formalized and proved. Empirical numerical experiments—random sampling of hidden weights, biases, and collocation nodes on `[-3, 3]`, $\Omega$, and $\Gamma$, numerical rank observations beyond machine precision (`≈ 250` singular values), and plotted empirical convergence curves in Sections 3–4—are computational experiments outside the deductive scope of the formalization and are not executed in Lean.
- **Statement discrepancy in Section 2.4 (`LSE.tex`, line 75)**: In the reduced interior residual derivation (`LSE.tex`, line 75), the paper writes $\bm{A}\bm{V}_\perp\bm{z} - (\bm{f} - \bm{V}_r\bm{y})$, omitting the interior collocation matrix $\bm{A}$ from $\bm{A}\bm{V}_r\bm{y}$. The formalization uses the exact reduced right-hand side $\bm{f} - \bm{A}\bm{V}_r\bm{y}$ (`MatrixSvd.reducedRhs`), proves equivalence with the original constrained least-squares problem, and commits a compiling counterexample demonstrating strict suboptimality when $\bm{A}$ is omitted (`erratum_lse_missing_matrix_counterexample` and `exists_erratum_lse_missing_matrix_counterexample` in `Papers/arxiv_2503_19185/LseElm.lean`; see `## Formalization Notes`).

## Module Inventory & Source Correspondence

| Lean Module | Source Sections & Files | Main Formalized Results |
|:--- |:--- |:--- |
| [Papers/arxiv_2503_19185.lean](Papers/arxiv_2503_19185/) | All compiled sections | Public umbrella re-exporting all eight modules under `Papers.arxiv_2503_19185` |
| [Defs.lean](Papers/arxiv_2503_19185/Defs.lean) | Section 1 (`main.tex` Eq. (1)), Sections 2.1–2.2 (`teoria_condizioni_al_bordo.tex` Eqs. (2)–(9)), Section 2.4 (`LSE.tex`) | `PdeBvp`, `PdeBvp.IsSolution`, `ElmAnsatz`, `ElmAnsatz.toANN`, `elmHiddenMatrix`, `collocInteriorMatrix`, `collocBoundaryMatrix`, `nonlinearCollocResidual`, `MatrixSvd`, `exists_matrixSvd` |
| [Collocation.lean](Papers/arxiv_2503_19185/Collocation.lean) | Sections 2.1–2.2 (`teoria_condizioni_al_bordo.tex` Eqs. (2)–(9)) | `elmLeastSquares_isMin`, `elmLeastSquares_tfae`, `elmLeastSquares_existsUnique_minNorm`, `ElmAnsatz.contDiff_basisFn_tanh`, `ElmAnsatz.contDiff_eval_tanh`, `IsLinearDiffOpOn`, `isLinearDiffOpOn_partialDeriv`, `isLinearDiffOpOn_laplacian`, `collocInteriorMatrix_mulVec_eq`, `collocBoundaryMatrix_mulVec_eq` |
| [BoundaryMethods.lean](Papers/arxiv_2503_19185/BoundaryMethods.lean) | Section 2.3 (`teoria_condizioni_al_bordo.tex` Eqs. (10)–(15), XTFC & Coons' patches) | `XtfcAnsatz`, `XtfcAnsatz.modBasis`, `XtfcAnsatz.bc_eq_of_interp`, `XtfcAnsatz.interior_colloc_eq`, `XtfcAnsatz.isMinOn_collocResidual_pinv`, `coonsPatch2D`, `isLinearDiffOp_coonsPatch2D`, `contDiff_coonsPatch2D`, `coonsPatch2D_eq_on_boundary`, `xtfcRectangleDirichlet`, `xtfcRectangleDirichlet_poisson_isMinOn` |
| [Pielm.lean](Papers/arxiv_2503_19185/Pielm.lean) | Section 2.3 (`teoria_condizioni_al_bordo.tex` Eqs. (16)–(18), PIELM) & Section 2.4 (`LSE.tex`, $\lambda \to \infty$ limit) | `pielmLoss`, `pielmNonlinearLoss`, `pielmLoss_eq_scaled_pinnLoss`, `pielmLoss_eq_fromRows`, `isMinOn_pielmLoss_iff_normal_eq`, `pielmSol`, `existsUnique_isMinOn_pielmLoss_norm_eq`, `tendsto_pielmSol_atTop`, `tendsto_pielmSol_atTop_solveConstrained` |
| [LseElm.lean](Papers/arxiv_2503_19185/LseElm.lean) | Section 2.4 (`LSE.tex` `\label{Sect:Constrained}`, Eqs. (19)–(28) & Fig. 1 projected features) | Orthogonal splitting $\mathbb{R}^L = \ker C \oplus (\ker C)^\perp$, `MatrixSvd.isConstrainedMinimizer_iff`, `MatrixSvd.solveConstrained_isMin`, `MatrixSvd.solveConstrained_kkt`, `projectedBasisFn`, `particularBoundaryFn`, `reducedMatrix_eq_colloc_projectedBasisFn`, `MatrixSvd.cond_reducedMatrix_le`, `MatrixSvd.hasFDerivAt_reducedResidual`, `erratum_lse_missing_matrix_counterexample` |
| [Comparisons.lean](Papers/arxiv_2503_19185/Comparisons.lean) | Section 3 (`confronti.tex` `\label{sect:COMPARISON}`, Eq. (29), point & parameter scaling) | `MatrixSvd.solveConstrained_eq_of_svd`, `MatrixSvd.gaussNewtonReducedStep`, `MatrixSvd.gaussNewtonStep_preserves_constraint`, `pdeRmse`, `pdeRmse_triangle`, `pdeRmse_eq_interior_of_boundary_exact`, `PointScalingRegime`, `sqrt_density_law_iff`, `ParamRegime`, `lseInteriorSystem_underdetermined_of_overParametrized`, `exists_lseElm_2d_poisson_witness`, `exists_xtfc_2d_poisson_witness` |
| [EllipticBenchmarks.lean](Papers/arxiv_2503_19185/EllipticBenchmarks.lean) | Section 3 (`confronti.tex` Eq. (19)) & Sections 4.1–4.4 (`test_numerici_LSE.tex`, `collection_2D_problems.tex`, `collection_2D_problems_2.tex`) | `comparisonExactSol_isSolution`, `lShapeDomain`, `starShapeDomain`, `lShapeExactSol₁_isSolution_on`, `lShapeExactSol₂_isSolution_on`, `peakExactSol_isSolution`, `boundaryLayerDiffOp`, `isLinearDiffOpOn_boundaryLayerDiffOp`, `boundaryLayerExactSol_isSolution`, `anisotropicDiffOp`, `isLinearDiffOpOn_anisotropicDiffOp`, `anisotropicExactSol_isSolution` |
| [SingularAndParabolicBenchmarks.lean](Papers/arxiv_2503_19185/SingularAndParabolicBenchmarks.lean) | Sections 4.5–4.7 (`collection_2D_problems_2.tex` `\label{sect:corner}`, `parabolic.tex`) | `excisedCornerDomain`, `slitPlanarDomain`, `reentrantCornerSol`, `reentrantCornerSol_polar`, `laplacian_reentrantCornerSol_eq_zero`, `reentrantCornerSol_isSolution_lShape`, `reentrantCornerSol_isSolution_excised`, `not_differentiableAt_reentrantCornerSol_zero`, `burgersFisherExactSol_isSolution`, `nonlinearDiffusionExactSol_isSolution` |

## Verification

All declarations compile under Lean `v4.36.0` (`module` system) and pass scoped build, standard Mathlib linters, module-system checks, and axiom checks (`propext`, `Classical.choice`, `Quot.sound` only):

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2503_19185'
lake exe axioms --module 'Papers.arxiv_2503_19185'
```
