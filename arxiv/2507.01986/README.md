# Inclined Flow of a Second-Gradient Incompressible Fluid with Pressure-Dependent Viscosity

Lean 4 formalization of C. Balitactac and C. Rodriguez, *"Inclined flow of a second-gradient incompressible fluid with pressure-dependent viscosity"* (`arXiv:2507.01986v1`).

## Formalization Notes

None.

All analytical derivations, closed-form limiting profiles, thin-layer limits ($\lambda \to 0$), and existence and uniqueness theorems in `main.tex` (`arXiv:2507.01986v1`) formalize directly under the paper's standing physical non-degeneracy assumptions ($h > 0$, $\ell > 0$, $\mu_0 > 0$, $\rho > 0$, $g > 0$, and $\cos\alpha \neq 0$ for the classical Barus profile $v_c$).

## Source & Attribution

- **Title**: *Inclined flow of a second-gradient incompressible fluid with pressure-dependent viscosity*
- **Author(s)**: C. Balitactac, C. Rodriguez
- **Copyright**: Copyright © 2025 C. Balitactac, C. Rodriguez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.01986 (`arXiv:2507.01986v1`); arXiv physics.flu-dyn (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

All declarations are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2507_01986`.

The formalization covers all analytical derivations, closed-form limiting solutions, asymptotic thin-layer limits, and existence and uniqueness theorems in Sections 1–3 of `arXiv:2507.01986v1`:

1. **Constitutive Equations and 3D Shear-Flow Reduction** (`Defs.lean`, `ShearReduction.lean`):
   - Barus' exponential viscosity law $\hat{\mu}(p) = \mu_0 \exp(\beta p)$, Cauchy stress $\mathbf{T} = -p\mathbf{I} + 2\hat{\mu}(p)\mathbf{D}$, and third-order hyperstress tensor $\mathbb{G}$ under the internal length-scale relation $\ell_1^2 = \frac{3}{4}\ell_2^2 + \frac{1}{2}\ell_3^2 + 2\ell_4^2$.
   - Reduction of the 3D second-gradient momentum balance, weak adherence boundary conditions ($\mathbf{v} = \mathbf{0}$, $\mathbf{m} = \mathbf{0}$, $\partial p/\partial\mathbf{n} = 0$ at $y = 0$), and ambient pressure free-surface traction conditions ($\mathbf{t} = -p_1\mathbf{e}_y$, $\mathbf{m} = \mathbf{0}$, $\partial p/\partial\mathbf{n} = 0$ at $y = h$) under the shear-flow ansatz $\mathbf{v} = v(y)\mathbf{e}_x$, $p = p(y)$ to the coupled 1D ODEs and vertical integrals on $[0, h]$.
2. **Closed-Form Solutions and Non-Dimensionalization** (`ExactSolutions.lean`):
   - Verification and energy-based uniqueness of the dimensional second-gradient pressure profile $p(y)$ solving $\ell^2 p''(y) - p(y) = -p_1 - (h - y)\rho g \cos\alpha$, $p'(0) = p'(h) = 0$.
   - Verification of the closed-form constant-viscosity second-gradient profile $v_{\beta = 0}(y)$ ($\beta = 0$), the classical pressure-dependent viscosity profile $v_c(y)$ ($\ell = 0$, $\beta \neq 0$), and the classical constant-viscosity Nusselt profile $v_{c, \beta = 0}(y)$ ($\ell = 0$, $\beta = 0$).
   - Non-dimensionalization scaling identities and equivalence between the dimensional velocity BVP on $[0, h]$ and the dimensionless velocity BVP on $[0, 1]$.
3. **Asymptotic Thin-Layer Limits and Qualitative Properties** (`Asymptotics.lean`):
   - Pointwise convergence as $\lambda = \ell / h \to 0$ of the dimensionless pressure $\pi(\sigma) \to \pi_c(\sigma)$ and constant-viscosity velocity $u_{\gamma = 0}(\sigma) \to u_{c, \gamma = 0}(\sigma)$ for all $\sigma \in [0, 1]$.
   - Sub-classical ordering $u_{\gamma = 0}(\sigma) < u_{c, \gamma = 0}(\sigma)$ for $\sigma \in (0, 1)$, $\lambda > 0$, and $\sin\alpha > 0$.
4. **Existence and Uniqueness of Solutions** (`WellPosedness.lean`):
   - Integration-by-parts energy identity $\int_0^1 (\lambda^2 [g'(\sigma)]^2 + \exp(\gamma\pi(\sigma))[g(\sigma)]^2)\,d\sigma = 0$ proving that the homogeneous Neumann problem has only the trivial solution $g = 0$.
   - Existence and uniqueness via variation of parameters for the second-order Neumann shear-rate BVP ($f = u'$) and the third-order velocity BVP on $[0, 1]$, stationarity ($u = 0$) when $\alpha = 0$, and rescaled existence and uniqueness for the dimensional BVP on $[0, h]$.

*Scope boundary*: Section 3 of `arXiv:2507.01986v1` also displays numerical profiles computed with MATLAB's `bvp4c` solver (Figures 2–11); numerical solver plots are outside the formal theorem scope.

## Module Map

| Module | Description |
|:--- |:--- |
| [`Papers/arxiv_2507_01986.lean`](Papers/arxiv_2507_01986/) | Root module importing and re-exporting all paper modules |
| [`Papers/arxiv_2507_01986/Defs.lean`](Papers/arxiv_2507_01986/Defs.lean) | Constitutive tensors, 3D shear fields, dimensional/dimensionless profiles, and BVP predicates |
| [`Papers/arxiv_2507_01986/ShearReduction.lean`](Papers/arxiv_2507_01986/ShearReduction.lean) | 3D-to-1D shear-flow PDE/boundary-condition reduction and vertical ODE integrations |
| [`Papers/arxiv_2507_01986/ExactSolutions.lean`](Papers/arxiv_2507_01986/ExactSolutions.lean) | Closed-form pressure and limiting velocity solutions, pressure uniqueness, and scaling equivalence |
| [`Papers/arxiv_2507_01986/Asymptotics.lean`](Papers/arxiv_2507_01986/Asymptotics.lean) | Thin-layer limits ($\lambda \to 0$) and constant-viscosity profile comparison |
| [`Papers/arxiv_2507_01986/WellPosedness.lean`](Papers/arxiv_2507_01986/WellPosedness.lean) | Homogeneous Neumann energy identity, variation-of-parameters existence/uniqueness, and $\alpha = 0$ stationarity |
