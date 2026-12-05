# Elastohydrodynamic Instabilities of a Soft Robotic Arm in a Viscous Fluid

Lean 4 formalization of Mohamed Warda and Ronojoy Adhikari, *Elastohydrodynamic instabilities of a soft robotic arm in a viscous fluid*, `arXiv:2510.18125v2` (`DOI: 10.1103/c914-x8r2`, *Phys. Rev. Research* **8**, 013229 (2026)).

## Module Map

- [`Papers/arxiv_2510_18125.lean`](Papers/arxiv_2510_18125/): Root module re-exporting all formalization components.
- [`PaperLib/Geometry/Euclidean/SpecialEuclidean2.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Euclidean/SpecialEuclidean2.lean): Paper-independent $SE(2)$ Lie group, $\mathfrak{se}(2)$ Lie algebra, adjoint/coadjoint representations, Maurer–Cartan compatibility, and covariant derivative Leibniz/integration-by-parts identities.
- [`Papers/arxiv_2510_18125/Kinematics.lean`](Papers/arxiv_2510_18125/Kinematics.lean): Planar Cosserat rod kinematics on $SE(2)$, constitutive laws, overdamped elastohydrodynamic balance, boundary conditions, and energy dissipation/injection under a tangential follower force (Sections II–IV, Eqs. (1)–(17); Appendix A, Eq. (54)).
- [`Papers/arxiv_2510_18125/Linearization.lean`](Papers/arxiv_2510_18125/Linearization.lean): Uniformly compressed steady-state solution, linearization of the elastohydrodynamic equations, primal and adjoint boundary conditions, formal adjoint $\mathcal{L}^\dagger$ with respect to the $\Gamma$-inner product, non-Hermiticity for $\mathcal{F} \neq 0$, and self-adjointness plus negative definiteness for $\mathcal{F} = 0$ (Sections V–VI, Eqs. (18)–(29); Appendix B, Eqs. (55)–(62)).
- [`Papers/arxiv_2510_18125/EulerBernoulliLimit.lean`](Papers/arxiv_2510_18125/EulerBernoulliLimit.lean): Unshearable/inextensible Euler–Bernoulli limit reducing the 6th-order Cosserat eigenvalue problem to the 4th-order beam equation, boundary conditions, and transcendental dispersion relation (Section VIII, Eqs. (38)–(44) and limits of Eqs. (30)–(34)).
- [`Papers/arxiv_2510_18125/SpectralAnalysis.lean`](Papers/arxiv_2510_18125/SpectralAnalysis.lean): Longitudinal/transverse block decoupling, longitudinal spectrum, non-dimensionalization, Table II parameter regimes, quartic spatial wavenumber dispersion relation (including the repair of Eq. (64)), $4 \times 4$ boundary determinant, transcendental characteristic equation, closed-form eigenmodes, and perturbed initial data for nonlinear simulations (Sections VI–VII, Eqs. (30)–(37), Tables I–II; Appendix C, Eqs. (63)–(71)).

## Scope and Verification

All definitions, identities, operator-theoretic results, asymptotic limits, and closed-form dispersion and eigenmode derivations in `arXiv:2510.18125v2` are formalized in Lean 4 and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Numerical root-finding trajectories and nonlinear simulation plots (Figs. 1–8) are illustrative numerical evaluations of the exact transcendental characteristic equation and PDE system formalized here.

## Formalization Notes

### 1. Missing $1/\tilde{\gamma}_3$ Scaling Factors in the Spatial Quartic Polynomial (Appendix C, Eq. (64))

- **Location in `arXiv:2510.18125v2`**: Appendix C, Eq. (64) (Eq. (55) in `v1`).
- **Statement in source**: Substituting the exponential ansatz $\Xi_\alpha \sim (0, A_1, A_2)^{\mathsf{T}} \exp(\omega t)\exp(qu)$ (Eq. (63)) into the non-dimensional transverse eigenvalue equations (Eqs. (31)–(34)) yields the $2 \times 2$ determinant condition
  $$(\tilde{k}_2 q^2 - \omega)(q^2 - \nu\mu - \tilde{\gamma}_3 \omega) + \mu^2 q^2 = 0,$$
  where $\mu = \tilde{k}_2 \nu + \tilde{\mathcal{F}}$. Expanding and using $\mu^2 - \tilde{k}_2 \nu \mu = \tilde{\mathcal{F}}\mu$ gives
  $$\tilde{k}_2 q^4 + \bigl(\tilde{\mathcal{F}}\mu - (\tilde{k}_2 \tilde{\gamma}_3 + 1)\omega\bigr) q^2 + \omega(\tilde{\gamma}_3 \omega + \nu\mu) = 0.$$
  Dividing through by $\tilde{\gamma}_3 > 0$ produces
  $$\frac{\tilde{k}_2}{\tilde{\gamma}_3} q^4 + \left(\frac{\tilde{\mathcal{F}}\mu}{\tilde{\gamma}_3} - \left(\tilde{k}_2 + \frac{1}{\tilde{\gamma}_3}\right)\omega\right) q^2 + \omega\left(\omega + \frac{\nu\mu}{\tilde{\gamma}_3}\right) = 0.$$
  In Eq. (64) of `arXiv:2510.18125v2` (Eq. (55) in `v1`), the $1/\tilde{\gamma}_3$ factors on $\tilde{\mathcal{F}}\mu$ and $\nu\mu$ were omitted, writing
  $$\frac{\tilde{k}_2}{\tilde{\gamma}_3} q^4 + \left(\tilde{\mathcal{F}}\mu - \left(\tilde{k}_2 + \frac{1}{\tilde{\gamma}_3}\right)\omega\right) q^2 + \omega(\omega + \nu\mu) = 0.$$
- **Counterexample**: When $\tilde{\gamma}_3 \neq 1$, the roots of the printed Eq. (64) do not satisfy the transverse characteristic determinant $(\tilde{k}_2 q^2 - \omega)(q^2 - \nu\mu - \tilde{\gamma}_3 \omega) + \mu^2 q^2 = 0$ required for the basis modes in Eq. (65) (with $g_1, g_2$ defined in Eq. (66)) to solve the transverse ODE system. For example, at $(\tilde{k}_2, \tilde{\gamma}_3, \tilde{\mathcal{F}}, \nu, \omega) = (1, 1/2, 1, 1, 1)$ (where $\mu = 2$, $\tilde{k}_2 > 0$, $\tilde{\gamma}_3 > 0$, $\tilde{\mathcal{F}} > 0$, $\nu > 0$), the printed polynomial $2q^4 - q^2 + 3$ shares no common complex root with the characteristic determinant $q^4 + \tfrac{1}{2}q^2 + \tfrac{5}{2}$ (any common root would satisfy $q^2 = -1$, where $2(-1)^2 - (-1) + 3 = 6 \neq 0$).
- **Formalization**:
  - `Papers.arxiv_2510_18125.paperLiteralSpatialQuarticPoly` in [`Papers/arxiv_2510_18125/SpectralAnalysis.lean`](Papers/arxiv_2510_18125/SpectralAnalysis.lean) defines the verbatim polynomial from Eq. (64) (Eq. (55) in `v1`).
  - `Papers.arxiv_2510_18125.erratum_appendixC_eq55_counterexample` proves that at $(\tilde{k}_2, \tilde{\gamma}_3, \tilde{\mathcal{F}}, \nu, \omega) = (1, 1/2, 1, 1, 1)$ no $q \in \mathbb{C}$ vanishes simultaneously on `paperLiteralSpatialQuarticPoly` and the transverse characteristic determinant.
  - `Papers.arxiv_2510_18125.spatialQuarticPoly` defines the repaired polynomial with the $1/\tilde{\gamma}_3$ factors restored, and `Papers.arxiv_2510_18125.spatialQuarticPoly_eq_det` proves that $\tilde{\gamma}_3 \cdot \text{spatialQuarticPoly}$ equals the exact $2 \times 2$ transverse characteristic determinant for all $\tilde{\gamma}_3 \neq 0$.

## Source & Attribution

- **Title**: *Elastohydrodynamic instabilities of a soft robotic arm in a viscous fluid*
- **Authors**: Mohamed Warda, Ronojoy Adhikari
- **Source**: `arXiv:2510.18125v2` (<https://arxiv.org/abs/2510.18125>), published in *Phys. Rev. Research* **8**, 013229 (2026), DOI: <https://doi.org/10.1103/c914-x8r2>
- **Copyright**: Copyright © 2026 the author(s)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — canonical license summary at <https://creativecommons.org/licenses/by/4.0/> and full legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>
- **Disclaimer of Warranties**: Provided without warranties of any kind, as set forth in Section 5 of the CC BY 4.0 legal code.
- **Adaptation Notice**: This directory contains an AI-generated Lean 4 formalization and accompanying documentation adapted from the original preprint (`arXiv:2510.18125v2`), translating its mathematical definitions, derivations, and proofs into formal Lean 4 code.
- **Non-Endorsement**: No endorsement of this formalization by the original authors or publisher is implied.
