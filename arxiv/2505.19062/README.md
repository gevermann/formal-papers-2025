# State-Based Nested Iteration Solution of Optimal Control Problems with PDE Constraints (`arXiv:2505.19062`)

This directory contains a complete Lean 4 formalization of the mathematical theory in:

> Ulrich Langer, Richard Löscher, Olaf Steinbach, and Huidong Yang,
> *State-based nested iteration solution of optimal control problems with PDE constraints*,
> `arXiv:2505.19062v1` (2025).

## Scope

All formalization results are proved under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero external axiomatized theorems:

- **Section 2 (Abstract Optimal Control Theory)**: Complete formalization of the abstract Gelfand
  triple setting, energy norms, reduced operator $S = B^* A^{-1} B$, regularization error estimates
  (Lemma 1), $\varrho \to 0^+$ strong convergence and blowup asymptotics (Corollary 1), variable
  regularization operators $D_\varrho$, Galerkin discretization and Céa's lemma, optimal parameter
  choice $\varrho = h^{2\alpha}$ (Lemma 2), target error estimates including real interpolation
  spaces $[H_Y, Y]_{|s}$ (Theorem 1), Petrov–Galerkin control recovery, Aubin–Nitsche duality
  estimates (Lemma 3), interpolation bounds (Theorem 2), two-sided control cost bounds (Lemma 4),
  $X^*$-norm control error bounds (Theorem 3), algebraic systems, spectral equivalence, exact
  Chebyshev PCG contraction rate, nested iteration stopping analysis (Algorithm 1, Remark 1),
  constrained variational inequalities, constrained regularization error estimates (Lemma 5), and
  Falk's a priori error estimate (Lemma 6).
- **Section 3 (Distributed Control of the Poisson Equation)**: Concrete instantiation on canonical
  Sobolev spaces `TauCeti.W1p0 volume Omega 2`, `TauCeti.W1p volume Omega 2`, and
  `MeasureTheory.Lp ℝ 2 (volume.restrict Omega)` covering constant and variable $H^{-1}(\Omega)$
  regularization (Sections 3.1–3.2), $L^2(\Omega)$ regularization via the BiLaplace graph space
  $H^1_0(\Omega; \Delta)$, coupled mixed system equivalence and discrete Schur complement
  (Sections 3.3–3.4), Laplacian control cost bounds and 1D/2D dual-mesh mass matrix spectral
  equivalence (Section 3.5, Remark 2), lumped-mass spectral equivalence and concrete 1D $P_1$
  instantiation (Section 3.6, Lemma 7, Remark 3), state and control box constraints $K_s$, $K_c$
  and nodal complementarity / primal-dual active-set equivalence (Section 3.7), and 1D benchmark
  targets, Green's function, and infinite-dimensional Sobolev non-vacuity witnesses (Sections 1 and
  3.8.1).
- **Section 4.1 (Dirichlet Boundary Control of the Laplace Equation)**: Formalization of the closed
  harmonic subspace $Y \subset H^1(\Omega)$, reduced Dirichlet energy form, unconstrained and
  constrained variational inequalities, and equivalence with the $H^1(\Omega) \times H^1_0(\Omega)$
  saddle-point mixed formulation.
- **Non-formalized descriptive material**: Empirical numerical tables and plots in Section 3.8
  (3D parallel benchmarks Peak, Pedestal, Inclusions) and the literature-overview subsections
  Sections 4.2–4.3 (parabolic and hyperbolic evolution equation citations to external papers,
  which state no new numbered theorems in this preprint) are outside the theorem scope.
- **Formalization notes**: Three printed statements requiring adjustment (each accompanied by a
  compiling counterexample and sharp amended theorem) together with minor notational and
  hypothesis clarifications (Theorem 2, Theorem 3, Remark 2) are documented in
  `## Formalization Notes`.

## Module Map

- [Papers/arxiv_2505_19062.lean](Papers/arxiv_2505_19062/): Root umbrella importing all modules below.
- [Defs.lean](Papers/arxiv_2505_19062/Defs.lean): Abstract Gelfand-triple setting, energy norms, reduced operator
  $S = B^* A^{-1} B$, regularized bilinear form, continuous and Galerkin solutions, adjoint inverse
  $B^{*-1}$, and real-interpolation compatible couple.
- [Regularization.lean](Papers/arxiv_2505_19062/Regularization.lean): Section 2.1 Lemma 1, Corollary 1 ($\varrho \to 0^+$
  convergence and blowup), and variable regularization operator $D_\varrho$.
- [GalerkinError.lean](Papers/arxiv_2505_19062/GalerkinError.lean): Section 2.2 Céa's lemma, Lemma 2, and Theorem 1
  (including real interpolation on `[H_Y, Y]_{|s}`).
- [ControlRecovery.lean](Papers/arxiv_2505_19062/ControlRecovery.lean): Section 2.3 Petrov–Galerkin control recovery,
  Lemma 3, Theorem 2, Lemma 4 (amended bound and counterexample), and Theorem 3.
- [Constraints.lean](Papers/arxiv_2505_19062/Constraints.lean): Section 2.5 variational inequalities, Lemma 5 (repaired
  bound and counterexample), Lemma 6 (Falk's estimate), and Section 3.7 nodal complementarity and
  primal-dual active-set equivalence (with counterexample to printed $\mathbf{F}_2$).
- [SolversAndPreconditioning.lean](Papers/arxiv_2505_19062/SolversAndPreconditioning.lean): Sections 2.4, 3.5, and 3.6
  algebraic systems, spectral equivalence, exact PCG contraction bound, Algorithm 1, Remark 1,
  Remark 2 (1D/2D dual-mesh mass matrices), Lemma 7, Remark 3, and 1D $P_1$ concrete instantiation.
- [PoissonApplication.lean](Papers/arxiv_2505_19062/PoissonApplication.lean): Sections 3.1–3.4 Poisson $H^{-1}$, variable
  $H^{-1}$, and $L^2$ regularization on `TauCeti.W1p0`, BiLaplace coupled mixed equivalence, and
  discrete Schur complement.
- [PoissonControlAndBoundary.lean](Papers/arxiv_2505_19062/PoissonControlAndBoundary.lean): Sections 1, 3.5, 3.7, 3.8.1,
  and 4.1 Laplacian control cost bounds (amended bound and counterexample), state/control box
  constraints $K_s$/$K_c$, Dirichlet boundary control on harmonic $H^1(\Omega)$ functions, 1D
  targets and Green's function, and Sobolev/FEM non-vacuity witnesses.

## Formalization Notes

Source preprint: Ulrich Langer, Richard Löscher, Olaf Steinbach, and Huidong Yang,
*State-based nested iteration solution of optimal control problems with PDE constraints*,
`arXiv:2505.19062v1` (`LLSY2024MCRF.tex`).

### Adjusted Statements with Counterexamples

The following three statements in `LLSY2024MCRF.tex` require minor corrections under the paper's
standing assumptions. Each item is accompanied by a compiling counterexample and its sharp amended
theorem in the formalization.

1. **Uninverted discrete inf-sup constant in Lemma 4 and Eq. (3.18)**
   - **Location**: `LLSY2024MCRF.tex`, Section 2.3, Lemma 4 (lines 1512–1513) and Section 3.5, Eq. (3.18) (line 2881).
   - **Printed claim**: Under the discrete inf-sup condition $\widetilde{c}_S \|y_h\|_D \le \sup_{0 \ne x_h \in X_h} \frac{\langle B y_h, x_h \rangle_{X^*, X}}{\|x_h\|_X}$, Lemma 4 prints
     $$\|y_{\varrho h}\|_D \le \widetilde{c}_S \|\widetilde{u}_{\varrho h}\|_{X^*},$$
     and Section 3.5, Eq. (3.18) prints
     $$\|\nabla y_{\varrho h}\|_{L^2(\Omega)} \le \|\widetilde{u}_{\varrho h}\|_{H^{-1}(\Omega)} \le c_S \|\nabla y_{\varrho h}\|_{L^2(\Omega)}.$$
   - **Note**: The proof at lines 1531–1536 correctly establishes $\widetilde{c}_S \|y_{\varrho h}\|_D \le \|\widetilde{u}_{\varrho h}\|_{X^*}$, which divides by $\widetilde{c}_S > 0$ to yield $\widetilde{c}_S^{-1}$ rather than $\widetilde{c}_S$ (and similarly $c_S^{-1}$ rather than $c_S$ in Eq. (3.18)). Whenever $0 < \widetilde{c}_S < 1$ (or $0 < c_S < 1$), the printed factor is inverted.
   - **Counterexamples**:
     - `Papers.arxiv_2505_19062.lemma_cost_bound_via_state_counterexample` (`ControlRecovery.lean`): on $X = Y = H_Y = \mathbb{R}$ with $D = \langle \cdot, \cdot \rangle$, $B = \tfrac{1}{2}\langle \cdot, \cdot \rangle$, $c_S = 1$, $\widetilde{c}_S = \tfrac{1}{2}$, $\varrho = 1$, and $\overline{y} = 1$, we obtain $y_{\varrho h} = \tfrac{1}{2} \ne 0$, $\|y_{\varrho h}\|_D = \tfrac{1}{2}$, and $\|\widetilde{u}_{\varrho h}\|_{X^*} = \tfrac{1}{4}$, so $\|y_{\varrho h}\|_D = \tfrac{1}{2} > \tfrac{1}{8} = \widetilde{c}_S \|\widetilde{u}_{\varrho h}\|_{X^*}$.
     - `Papers.arxiv_2505_19062.laplacian_cost_bound_uninverted_counterexample` (`PoissonControlAndBoundary.lean`): in $\mathbb{R}^2$ with $Y_h = \operatorname{span}\{(1,0)\}$ and $U_h = \operatorname{span}\{(\tfrac{3}{5}, \tfrac{4}{5})\}$, the exact discrete inf-sup constant is $c_S = \tfrac{3}{5} \in (0, 1)$, $y_h = (1, 0)$ satisfies $\|y_h\| = 1$, and the reconstructed control satisfies $\|\widetilde{u}_h\| = \tfrac{5}{3} = c_S^{-1} \|y_h\| > \tfrac{3}{5} = c_S \|y_h\|$.
   - **Amended theorems**: `Papers.arxiv_2505_19062.lemma_cost_bound_via_state` (`ControlRecovery.lean`) proves $\|y_{\varrho h}\|_D \le \widetilde{c}_S^{-1} \|\widetilde{u}_{\varrho h}\|_{X^*}$, and `Papers.arxiv_2505_19062.laplacian_control_cost_bounds` (`PoissonControlAndBoundary.lean`) proves $\|\nabla y_{\varrho h}\|_{L^2(\Omega)} \le \|\widetilde{u}_{\varrho h}\|_{H^{-1}(\Omega)} \le c_S^{-1} \|\nabla y_{\varrho h}\|_{L^2(\Omega)}$.

2. **Wrong energy norm (`S` vs. `D`) in Lemma 5**
   - **Location**: `LLSY2024MCRF.tex`, Section 2.5, Lemma 5 (line 1988).
   - **Printed claim**: For $\overline{y} \in K$, the statement prints $\|y_\varrho - \overline{y}\|_S \le \|\overline{y}\|_D$.
   - **Note**: The proof at line 2039 derives $\|y_\varrho - \overline{y}\|_D \le \|\overline{y}\|_D$. When $D$ is only spectrally equivalent to $S$ via $c_1^D \|y\|_S \le \|y\|_D \le c_2^D \|y\|_S$ with $c_1^D < 1$, the unscaled bound $\|y_\varrho - \overline{y}\|_S \le \|\overline{y}\|_D$ fails.
   - **Counterexample**: `Papers.arxiv_2505_19062.lemma_constrained_normS_counterexample` (`Constraints.lean`): on $X = Y = H_Y = \mathbb{R}$ with $A = \mathrm{id}$, $B = 10\,\mathrm{id}$ (so $S = B^* A^{-1} B = 100\,\mathrm{id}$), $D = \mathrm{id}$ (so $c_1^D = c_2^D = \tfrac{1}{10}$), $K = [0, 1]$, $\overline{y} = 1$, and $\varrho = \tfrac{1}{4}$, the unique VI solution is $y_\varrho = \tfrac{4}{5}$, giving $\|y_\varrho - \overline{y}\|_S = 2 > 1 = \|\overline{y}\|_D$.
   - **Amended theorems**: `Papers.arxiv_2505_19062.lemma_constrained_reg_error_K` (`Constraints.lean`) proves $\|y_\varrho - \overline{y}\|_D \le \|\overline{y}\|_D$, and `Papers.arxiv_2505_19062.lemma_constrained_reg_error_K_energyS` proves the corresponding $S$-norm bound $c_1^D \|y_\varrho - \overline{y}\|_S \le \|\overline{y}\|_D$.

3. **Sign discrepancy in the semi-smooth Newton complementarity residual $\mathbf{F}_2$**
   - **Location**: `LLSY2024MCRF.tex`, Section 3.7, lines 3197–3202.
   - **Printed claim**: Rewriting the complementarity equation at line 3183,
     $$\lambda_k = \min\{0, \lambda_k + c(g_{+,k} - y_k)\} + \max\{0, \lambda_k + c(g_{-,k} - y_k)\},$$
     as a root-finding system $\mathbf{F}_2(\mathbf{y}_{\varrho h}, \boldsymbol{\lambda}) = \mathbf{0}$, lines 3197–3202 print
     $$\mathbf{F}_2(\mathbf{y}_{\varrho h}, \boldsymbol{\lambda}) = \boldsymbol{\lambda} - \min\{0, \boldsymbol{\lambda} + c(\mathbf{g}_+ - \mathbf{y})\} + \max\{0, \boldsymbol{\lambda} + c(\mathbf{g}_- - \mathbf{y})\} = \mathbf{0}.$$
   - **Note**: Subtracting both terms of line 3183 from $\boldsymbol{\lambda}$ requires $- \max\{0, \boldsymbol{\lambda} + c(\mathbf{g}_- - \mathbf{y})\}$, not $+ \max\{0, \boldsymbol{\lambda} + c(\mathbf{g}_- - \mathbf{y})\}$. Whenever the lower bound is strictly active ($\lambda_k > 0$, $y_k = g_{-,k}$), the printed residual evaluates to $2 \lambda_k \ne 0$.
   - **Counterexample**: `Papers.arxiv_2505_19062.printed_F2_sign_counterexample` (`Constraints.lean`): for the 1D SPD discrete VI with $\mathbf{M}_h = \mathbf{K}_h = 1$, $\varrho = 1$, $c = 1$, $g_- = 0$, $g_+ = 1$, and $\overline{y}_h = -1$, the unique solution is $y = 0$, $\lambda = 1$, satisfying $\mathbf{F}_1 = 0$ and line 3183, while the printed $\mathbf{F}_2$ evaluates to $2 \ne 0$.
   - **Formalized statement**: `Papers.arxiv_2505_19062.discreteStateVi_iff_nonlinearSystem` (`Constraints.lean`) proves equivalence of the discrete box variational inequality with $\mathbf{F}_1 = \mathbf{0}$ and the corrected residual $\boldsymbol{\lambda} - \min\{0, \boldsymbol{\lambda} + c(\mathbf{g}_+ - \mathbf{y})\} - \max\{0, \boldsymbol{\lambda} + c(\mathbf{g}_- - \mathbf{y})\} = \mathbf{0}$.

### Clarifications and Explicit Hypotheses

4. **Typographical omission of the inverse in Theorem 2 (`B` vs. `B⁻¹`)**
   - **Location**: `LLSY2024MCRF.tex`, Section 2.3, Theorem 2 (line 1483).
   - **Note**: The statement of Theorem 2 prints "For the resulting state $\widetilde{y}_\varrho = B \widetilde{u}_{\varrho h} \in Y$", omitting the inverse exponent from $\widetilde{y}_\varrho = B^{-1} \widetilde{u}_{\varrho h} \in Y$ (as defined in Lemma 3 immediately above, since $B : Y \to X^*$ and $\widetilde{u}_{\varrho h} \in U_h \subset X^*$). The formalization (`Papers.arxiv_2505_19062.recoveredState_error_interpolation` and `Papers.arxiv_2505_19062.recoveredState_error_interpolation_Icc` in `ControlRecovery.lean`) uses $\widetilde{y}_\varrho = B^{-1} \widetilde{u}_{\varrho h}$.

5. **Explicit $X$-stability hypothesis (`hPi_stab`) and Assumption (ii)–(iii) clarifications in Theorem 3**
   - **Location**: `LLSY2024MCRF.tex`, Section 2.3, Assumptions (ii)–(iii) and Theorem 3 (line 1616).
   - **Note**: The proof of Theorem 3 tacitly uses uniform $X$-stability of the projection $\Pi_h : X \to X_h$ ($\|\Pi_h x\|_X \le c_\Pi \|x\|_X$ at line 1616). In `Papers.arxiv_2505_19062.theorem_control_error_Xdual` and `Papers.arxiv_2505_19062.theorem_control_error_Xdual_optimal` (`ControlRecovery.lean`), this hypothesis is stated explicitly as `hPi_stab`. In addition, Assumptions (ii)–(iii) in the preprint write $\|\cdot\|_D$ on $X$ (whereas $D$ acts on $Y$, and the natural norm on $X$ is $\|\cdot\|_X$) and print $h^{2\alpha}$ alongside $h^{-\alpha}$; the formalization uses the $\|\cdot\|_X$-norm with the matching $h^\alpha$ / $h^{-\alpha}$ scaling and tracks the exact $\varrho$-dependent factor $S_\varrho = \sqrt{c_4^2 + c_3^2 h^{2\alpha}/\varrho}$ for fixed $\varrho > 0$, yielding $\mathcal{O}(h^\alpha)$ when $\varrho = h^{2\alpha}$.

6. **Element-wise vs. global row-sum mass lumping in Remark 2**
   - **Location**: `LLSY2024MCRF.tex`, Section 3.5, Remark 2 (`SolversAndPreconditioning.lean`).
   - **Note**: When formalizing the spectral equivalence of lumped mass matrices and the 1D/2D dual-mesh mass matrices in `SolversAndPreconditioning.lean`, the formalization makes explicit the distinction between element-wise mass lumping (assembled from local element matrices) and global row-sum lumping, proving the exact spectral equivalence constants directly for both the element-assembled and global formulations.

## Source & Attribution

- **Title**: *State-based nested iteration solution of optimal control problems with PDE constraints*
- **Author(s)**: Ulrich Langer, Richard Löscher, Olaf Steinbach, Huidong Yang
- **Copyright**: Copyright © 2025 Ulrich Langer, Richard Löscher, Olaf Steinbach, Huidong Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.19062 (`arXiv:2505.19062v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
