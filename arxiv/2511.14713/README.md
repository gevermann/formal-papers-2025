# *nlKrylov*: A Unified Framework for Nonlinear GCR-type Krylov Subspace Methods

Lean 4 formalization of Tom Werner, Ning Wan, and Agnieszka Międlar, *"nlKrylov: A Unified Framework for Nonlinear GCR-type Krylov Subspace Methods"* (`arXiv:2511.14713`).

## Formalization Notes

Read against `nlKrylov_arxiv.tex` (`arXiv:2511.14713`):

None.

## Source & Attribution

- **Title**: *nlKrylov: A Unified Framework for Nonlinear GCR-type Krylov Subspace Methods*
- **Author(s)**: Tom Werner, Ning Wan, Agnieszka Międlar
- **Copyright**: Copyright © 2026 Tom Werner, Ning Wan, Agnieszka Międlar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.14713 (`arXiv:2511.14713`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, algorithm, lemma, theorem, and analytical example in `nlKrylov_arxiv.tex` (`arXiv:2511.14713`) is formalized inside `namespace Papers.arxiv_2511_14713` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms. Empirical floating-point benchmark plots and wall-clock runtime tables in Section 7 and Appendix C are outside the scope of formal proof; the underlying mathematical problem formulations, Fréchet derivatives, and singularity/regularity properties are formally proved in `Examples.lean`.

## Module Overview

- [`Papers/arxiv_2511_14713.lean`](Papers/arxiv_2511_14713/): Top-level module re-exporting all eight submodules.
- [`Framework.lean`](Papers/arxiv_2511_14713/Framework.lean): Truncation window indices $j_k = \max\{j - k + 1, 0\}$ and $n_j = j - j_k + 1$ (`eq:defV`), linear `GCR(k)` (`alg:GCR`), nonlinear `nlGCR(k)` (`alg:nlGCR`), unified `nlKrylov(k)` template (`alg:nlKrylovSR`), Modified Gram--Schmidt windowed orthonormality invariant $V_j^T V_j = I_{n_j}$, Jacobian error matrix $W_j = J_f(x_j)P_j - V_j$ (`eq:errormatrix`), and exact-arithmetic reduction to linear `GCR(k)` on affine systems (`eq:gcrPalphap`).
- [`NestedMethods.lean`](Papers/arxiv_2511_14713/NestedMethods.lean): `nlGMRESR(m, k)` (`alg:nlGMRESR`, `eq:SRgmresr`), `nlGCRO(m, k)` (`alg:nlGCRO`, `eq:gcrosolve`, `eq:SRgcro`) and low-rank recovery of $(p_{j+1}, v_{j+1})$ (`eq:gcrov`–`eq:gcrop`), `AGMRES(m, k)` (`alg:AGMRES`) and `nlLGMRESO(m, k)` (`alg:nlLGMRESO`, `eq:augment`, `eq:SRlgmres`), and Table 1 operation counts (`tab:nlkrylov_update`).
- [`Connections.lean`](Papers/arxiv_2511_14713/Connections.lean): Rank-$n_j$ quasi-Newton representation $G_j = P_j V_j^T$ (`eq:nlKrylov_update`), normal-equation Gauss--Newton optimality (`eq:gcrnormal`, `eq:nlmin`), `nlOrthomin(k)` (`alg:nlorthomin`) $J$-orthogonality, and Preconditioned Projection Newton / Angle (`PPNM` / `PAA`, `alg:ppnm`, `eq:paa`, `eq:errormatrix2`) equivalence.
- [`NonsingularConvergence.lean`](Papers/arxiv_2511_14713/NonsingularConvergence.lean): Assumption 1 (`ass:upperbound`, $\mu_j + \eta_j \le c < 1$), inexact Newton residual decomposition $t_j = (I - V_j V_j^T - W_j V_j^T)f(x_j)$ (`eq:tj`, `eq:inexact`), local linear convergence of inexact Newton iterations, and Theorem 1 (`thm:nonsingular`).
- [`SingularJacobianInverse.lean`](Papers/arxiv_2511_14713/SingularJacobianInverse.lean): Assumption 2 (`ass:singular`) for roots with 1-dimensional Jacobian null space $\mathcal{N}$, starlike cone neighborhood $W(\rho, \gamma)$, block-projected Hessian operators $A_1, B_1, C_1, D_1, \bar{D}_1$ (`eq:defA`–`eq:hessiansum`), and Schur-complement inverse expansion Lemma 1 (`lem:Jinv`).
- [`SingularConvergence.lean`](Papers/arxiv_2511_14713/SingularConvergence.lean): Cubic Taylor remainder bounds (`eq:expandf`–`eq:fx0`), one-step cone invariance (`eq:singularupdate`–`eq:boundPn`), and Theorem 2 (`thm:singular`) with full inductive proof (Appendix B) establishing quadratic tangential decay (`eq:ConvQuadTerm`) and asymptotic null-space contraction factor $1/2$ (`eq:limitnull`).
- [`ImplementationGlobal.lean`](Papers/arxiv_2511_14713/ImplementationGlobal.lean): Adaptive linear/nonlinear residual switching (`eq:res`–`eq:adaptiveswitch`), automatic restart ill-conditioning recurrence and rounding-error induction (`eq:restart`), Armijo--Goldstein backtracking line search (`alg:linesearch`, `eq:armijogoldstein`), and global matrix-valued `GL-nlKrylov` methods (`alg:GLnlKrylov`–`alg:GLnlLGMRESO`, `eq:blockmatvec`) via Frobenius vectorization isometry.
- [`Examples.lean`](Papers/arxiv_2511_14713/Examples.lean): Non-vacuity witness for Assumption 2 and Theorem 2 on the 2D singular benchmark (`eq:smallsingular`), and exact Fréchet derivative and regularity theorems for the discrete Bratu equation (`eq:bratu`), non-symmetric algebraic Riccati equation (`eq:nare`), delay nonlinear eigenvalue problem (`eq:NEP`, `eq:neproot`), and nonlinear eigenvector problem (`eq:nepv`, `eq:nepvroot`, `eq:nepvrootnormal`).
