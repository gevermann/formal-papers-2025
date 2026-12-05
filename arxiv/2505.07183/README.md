# Trigonometric Interpolation Based Approach for Second Order ODE with Mixed Boundary Conditions (`arXiv:2505.07183v1`)

Lean 4 formalization of Xiaorong Zou, *Trigonometric Interpolation Based Approach for Second Order ODE with Mixed Boundary Conditions* (`arXiv:2505.07183v1`).

## Formalization Notes

Notes on Xiaorong Zou, *Trigonometric Interpolation Based Approach for Second Order ODE with Mixed Boundary Conditions* (`arXiv:2505.07183v1`, `tri_interpolation_and_application_tiba.tex`).

### 1. Section 3 Orthogonal Discrete Sine Normalization

- **Source location**: Section 3 (`tri_interpolation_and_application_tiba.tex`, line 176).
- **Note**: Given $S S = \frac{M}{2} E$ on $\mathbb{R}^{(M-1) \times (M-1)}$, line 176 writes $O := \sqrt{\frac{M}{2}}\, S$ and states that $O$ is a symmetric orthogonal matrix with $\Theta = O \operatorname{diag}(1/K^2) O$. Since $(\sqrt{M/2}\, S)^2 = \frac{M^2}{4} E$, the orthogonal normalization satisfying $O^2 = E$ and $\Theta = O \operatorname{diag}(1/K^2) O = \frac{2}{M} S \operatorname{diag}(1/K^2) S$ is $O = \sqrt{\frac{2}{M}}\, S$.
- **Amended formalization**: `orthoSineMatrix` and `orthoSineMatrix_mul_self` in `Papers/arxiv_2505_07183/NonlinearTIBA.lean`.

### 2. Section 4 Theorem 4.1 Augmented Matrix Notation and Collocation Scope

- **Source location**: Section 4 (`tri_interpolation_and_application_tiba.tex`, lines 301–305, Theorem 4.1).
- **Clarification & scope note**: In Theorem 4.1, $\operatorname{rank}(\Phi, g)$ denotes the rank of the augmented matrix $[\Phi \mid \Psi]$ formed with the right-hand side $\Psi$ of Eq. (31) ($\Phi V = \Psi$). For the $(M+1)$-dimensional discrete linear system $\Phi V = \Psi$ and its reconstructed trigonometric antiderivative functions $\tilde{v}_M$ (Algorithm 4.2), Rouché–Capelli gives exact equivalence: a unique solution when $\operatorname{rank}(\Phi) = M + 1$, no solution when $\operatorname{rank}(\Phi, \Psi) > \operatorname{rank}(\Phi)$, and infinitely many solutions when $\operatorname{rank}(\Phi, \Psi) = \operatorname{rank}(\Phi) < M + 1$. For general smooth solutions $y$ of the continuous BVP whose second derivative $y''$ is not a sine polynomial of degree $< M$, $\Phi V = \Psi$ holds up to the trigonometric interpolation truncation residual of $y''$; when $y''$ agrees on $[0, b]$ with a sine polynomial of degree $< M$, $\Phi V = \Psi$ holds identically.
- **Formalized results**: `existsUnique_linearTIBA_sol_of_rank_eq`, `not_exists_linearTIBA_sol_of_rank_lt`, `infinite_linearTIBA_sol_of_rank_lt`, and `linearTIBA_sol_of_trigAntideriv_bvp` in `Papers/arxiv_2505_07183/LinearTIBA.lean`.

### 3. Section 5.1 `Neumann` Coefficient Formula

- **Source location**: Section 5.1 (Test on existence and uniqueness; `tri_interpolation_and_application_tiba.tex`, lines 354 and 358).
- **Note**: Line 354 records $y'(s) = \frac{\pi}{2} c_2$ at $s = 1$ (and writes $y_1'(e) = -\frac{\pi}{2} e^{-2\pi} c_2$ for $y'(e)$). Imposing the `Neumann` condition $y'(1) = \beta$ yields $c_2 = \frac{2}{\pi} \beta$ rather than $c_2 = \frac{\pi}{2} \beta$ as written on line 358.
- **Lean counterexample**: `not_isLinearSecondOrderBVPSol_dampedBench_neumann_paper_coeff` in `Papers/arxiv_2505_07183/ContinuousBVP.lean` (at $\alpha = 0, \beta = 1$).
- **Amended formalization**: `exists_unique_dampedBench_neumann` in `Papers/arxiv_2505_07183/ContinuousBVP.lean`.

### 4. Section 5.1 `Dirichlet` Compatibility Ratio

- **Source location**: Section 5.1 (`tri_interpolation_and_application_tiba.tex`, line 359 and Table 3 caption, line 392).
- **Note**: Because $y(1) = c_1$ and $y(3) = -e^{-2\pi} c_1$ (line 354), the `Dirichlet` boundary conditions $y(1) = \alpha$ and $y(3) = \beta$ are solvable if and only if $\beta = -e^{-2\pi} \alpha$ (i.e., $\beta / \alpha = -e^{-2\pi}$ when $\alpha \ne 0$), rather than $\beta / \alpha = -e^{2\pi}$.
- **Lean counterexample**: `not_exists_dampedBench_dirichlet_of_paper_ratio` in `Papers/arxiv_2505_07183/ContinuousBVP.lean` (at $\alpha = 1, \beta = -e^{2\pi}$).
- **Amended formalization**: `dampedBench_dirichlet_iff`, `dampedBench_dirichlet_ratio_iff`, and `infinite_dampedBench_dirichlet_solutions` in `Papers/arxiv_2505_07183/ContinuousBVP.lean`.

### 5. Section 5.1 `Mix_2` Compatibility Ratio

- **Source location**: Section 5.1 (`tri_interpolation_and_application_tiba.tex`, line 361).
- **Note**: Since $y(3) + y'(3) = -e^{-2\pi}(y(1) + y'(1))$, the `Mix_2` boundary conditions $y(1) + y'(1) = \alpha$ and $y(3) + y'(3) = \beta$ are solvable if and only if $\beta = -e^{-2\pi} \alpha$ (i.e., $\beta / \alpha = -e^{-2\pi}$ when $\alpha \ne 0$), rather than $\beta / \alpha = -e^{2\pi}$.
- **Lean counterexample**: `not_exists_dampedBench_mix2_of_paper_ratio` in `Papers/arxiv_2505_07183/ContinuousBVP.lean` (at $\alpha = 1, \beta = -e^{2\pi}$).
- **Amended formalization**: `dampedBench_mix2_iff`, `dampedBench_mix2_ratio_iff`, and `infinite_dampedBench_mix2_solutions` in `Papers/arxiv_2505_07183/ContinuousBVP.lean`.

### 6. Section 5.3 Manufactured Non-Homogeneous Forcing Term

- **Source location**: Section 5.3 (`tri_interpolation_and_application_tiba.tex`, line 508).
- **Note**: For general coefficient functions $p(x)$ and $q(x)$, a twice-differentiable function $f(x)$ solves $y'' = p(x) y' + q(x) y + r(x)$ when $r(x) = f''(x) - p(x) f'(x) - q(x) f(x)$, rather than $f''(x) - f'(x) - f(x)$ (which corresponds only to $p = q = 1$).
- **Lean counterexample**: `not_isLinearSecondOrderBVPSol_manufactured_paper_rhs` in `Papers/arxiv_2505_07183/ContinuousBVP.lean` (at $f(x) = x \cos(\pi x)$, $p = 0.1$, $q = 1$).
- **Amended formalization**: `isLinearSecondOrderBVPSol_manufactured`, `isLinearSecondOrderBVPSol_manufactured_of_contDiff`, and `isLinearSecondOrderBVPSol_nonhomogTestFun` in `Papers/arxiv_2505_07183/ContinuousBVP.lean`.

## Source & Attribution

- **Title**: *Trigonometric Interpolation Based Approach for Second Order ODE with Mixed Boundary Conditions*
- **Author(s)**: Xiaorong Zou
- **Copyright**: Copyright © 2025 Xiaorong Zou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.07183 (`arXiv:2505.07183v1`); arXiv math.NA (2025), submitted 2025-05-12
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2505_07183.lean`, `Papers/arxiv_2505_07183/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from `tri_interpolation_and_application_tiba.tex`. No endorsement by or affiliation with the original author or copyright holders is implied.

## Scope & Foundational Assumptions

- **Axioms**: Every declaration is proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms or unproven conjectures.
- **Mathematical scope**: All mathematical definitions, algorithms, derivations, rank solvability theorems, and analytical benchmark problems in Sections 1–4, Sections 5.1 and 5.3, and Appendix A of `arXiv:2505.07183v1` are formalized.
- **Out of scope**: Empirical MATLAB floating-point error measurements reported in Tables 2–8 of Section 5 are numerical experiments rather than formal theorem statements and are omitted.
- **Formalization notes & statement discrepancies (`## Formalization Notes`)**: Six minor algebraic, sign, and scope discrepancies in Sections 3, 4, and 5 of `arXiv:2505.07183v1` are documented with counterexamples and repaired formal statements.

## Section-to-Module Mapping

| Source Section | `tri_interpolation_and_application_tiba.tex` | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Top-level export | Entire preprint | `Papers.arxiv_2505_07183` | Re-exports `ContinuousBVP`, `OddInterpolation`, `NonlinearTIBA`, `LinearTIBA` |
| §1 Introduction (mixed BVP formulation) | Lines 41–70 | `Papers.arxiv_2505_07183.ContinuousBVP` | `boundaryTraceVec`, `IsSecondOrderBVPSol`, `isSecondOrderBVPSol_of_contDiff` |
| §2 Trigonometric interpolation, IFFT & cut-off extension | Lines 72–120 | `Papers.arxiv_2505_07183.OddInterpolation` | `dyadicHalfCount`, `dyadicGridCount`, `dyadicGridNode`, `oddDyadicTrigPoly`, `oddDyadicCoeff`, `existsUnique_oddDyadicTrigPoly_interp`, `complexDFT`, `complexIDFT`, `complexIDFT_complexDFT`, `oddDyadicCoeff_mul_neg_one_pow_eq_two_mul_im_complexIDFT`, `IsIntervalCutoff`, `cutoffPeriodicExt`, `nonperiodicTrigInterp`, `nonperiodicTrigInterp_eq_of_mem_Icc` |
| §3 & Appendix A Nonlinear TIBA system, Algorithm 3.1 & Jacobian | Lines 121–249, 544–598 | `Papers.arxiv_2505_07183.ContinuousBVP`, `Papers.arxiv_2505_07183.NonlinearTIBA` | `cutoffRHS`, `isSecondOrderBVPSol_of_cutoff_sol`, `iteratedDeriv_cutoffRHS_eq_zero_endpoints`, `orthoSineMatrix`, `orthoSineMatrix_mul_self`, `tibaReconstruct`, `nonlinearTIBAResidual`, `nonlinearTIBAResidual_eq_zero_iff`, `nonlinearTIBAResidual_eq_zero_of_trigAntideriv_sol`, `nonlinearTIBAJacobian`, `hasFDerivAt_nonlinearTIBAResidual` |
| §4 Linear TIBA system, Theorem 4.1, Remark 1 & Algorithm 4.2 | Lines 250–316 | `Papers.arxiv_2505_07183.LinearTIBA` | `IsLinearSecondOrderBVPSol`, `linearTIBARHS`, `linearTIBAMatrix`, `linearTIBAAugmentedMatrix`, `nonlinearTIBAResidual_linear_eq_sub`, `existsUnique_linearTIBA_sol_of_rank_eq`, `not_exists_linearTIBA_sol_of_rank_lt`, `infinite_linearTIBA_sol_of_rank_lt`, `linearTIBA_boundary_of_sol`, `runLinearTIBA`, `runLinearTIBA_spec` |
| §5.1 & §5.3 Analytical boundary matrices, damped oscillator & manufactured BVP | Lines 318–470, 505–536 | `Papers.arxiv_2505_07183.ContinuousBVP` | `neumannBoundaryMatrix`, `dirichletBoundaryMatrix`, `mix1BoundaryMatrix`, `mix2BoundaryMatrix`, `dampedBenchCombo`, `exists_unique_dampedBench_neumann`, `dampedBench_dirichlet_iff`, `infinite_dampedBench_dirichlet_solutions`, `exists_unique_dampedBench_mix1`, `dampedBench_mix2_iff`, `infinite_dampedBench_mix2_solutions`, `isLinearSecondOrderBVPSol_manufactured`, `isLinearSecondOrderBVPSol_nonhomogTestFun` |
