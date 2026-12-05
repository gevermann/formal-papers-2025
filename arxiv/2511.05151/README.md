# The Geometry of Paraxial Vector Beams (`arXiv:2511.05151v1`)

Lean 4 formalization of Marco Ornigotti, *"The Geometry of Paraxial Vector Beams"*
(`arXiv:2511.05151v1`).

## Formalization Notes

The notes below record minor algebraic discrepancies identified between `main.tex` (`arXiv:2511.05151v1`) and the verified mathematical identities formalized in `Papers/arxiv_2511_05151/`.

1. **Sign and mixing-angle factor in the $\mathfrak{su}(2)$ Maurer--Cartan connection components (`main.tex`, lines 151--157)**
   - **Source statement**: With $U(\mathbf{r})$ defined in Eq. (lines 145--148) using mixing angle $\theta(r,z)$ and $M = U^\dagger dU = M_\mu^a T^a dx^\mu$ with $T^a = -i\sigma^a/2$, Eq. states:
     $$M_\mu^1 = \partial_\mu\theta\sin\Delta\phi^+ + \sin\theta\,\partial_\mu\Delta\phi^-\cos\Delta\phi^+,$$
     $$M_\mu^2 = 2\partial_\mu\theta\cos\Delta\phi^+ + \sin\theta\,\partial_\mu\Delta\phi^-\sin\Delta\phi^+,$$
     $$M_\mu^3 = -\left(\partial_\mu\Delta\phi^+ + \cos\theta\,\partial_\mu\Delta\phi^-\right).$$
   - **Note**: In Eq. (lines 133--140) the local spinors are parameterized by the half-angle $\theta/2$, whereas Eq. doubles the angle to $\theta$. Computing $U^\dagger \partial_\mu U = \sum_{a=1}^3 M_\mu^a T^a$ directly from Eq. yields:
     $$M_\mu^1 = -2\,\partial_\mu\theta\,\sin\Delta\phi^+ + \sin(2\theta)\,\partial_\mu\Delta\phi^-\,\cos\Delta\phi^+,$$
     $$M_\mu^2 = 2\,\partial_\mu\theta\,\cos\Delta\phi^+ + \sin(2\theta)\,\partial_\mu\Delta\phi^-\,\sin\Delta\phi^+,$$
     $$M_\mu^3 = -\left(\partial_\mu\Delta\phi^+ + \cos(2\theta)\,\partial_\mu\Delta\phi^-\right).$$
     Thus `\label{eqs5}` omits the factor $-2$ on $\partial_\mu\theta\sin\Delta\phi^+$ in $M_\mu^1$ (cf. $+2\partial_\mu\theta\cos\Delta\phi^+$ in $M_\mu^2$) and retains $\sin\theta, \cos\theta$ from the $\theta/2$ parameterization in place of $\sin(2\theta), \cos(2\theta)$. The induced Chern--Simons 3-form density $\mathcal{L}_{\mathrm{CS}} = 2\sin(2\theta)\det(\partial(\theta,\phi_\ell,\phi_m)/\partial x)$ and action $\mathcal{S}_V[M] = 2\pi k \deg(U)$ remain valid.
   - **Counterexample and formalization**: Formalized in `Papers/arxiv_2511_05151/ChernSimonsAction.lean` (`star_paraxialMatrix_mul_deriv_eq_su2Gen` and `errata_eqs5_discrepancy`): at $\theta = 0$, $\phi_\ell = \phi_m = \pi/4$ ($\Delta\phi^+ = \pi/2$), and $(\partial_\mu\theta, \partial_\mu\phi_\ell, \partial_\mu\phi_m) = (1, 0, 0)$, the exact component is $M_\mu^1 = -2$ whereas `\label{eqs5}` gives $+1$.

2. **Degenerate radial/azimuthal case $\ell = -m \neq 0$ in the OAM degree formula (`main.tex`, lines 178--183)**
   - **Source statement**: Line 179 states $\deg(U) = [m(|\ell|+1) - \ell(|m|+1)]/2$, while line 183 states that radially and azimuthally polarized beams ($\ell = -m$) have $\mathcal{S}_V[M] = 0$.
   - **Note**: Evaluating the algebraic expression $[m(|-m|+1) - (-m)(|m|+1)]/2$ at $\ell = -m \neq 0$ produces $m(|m|+1) \neq 0$, whereas the physical Chern--Simons action vanishes because equal radial envelopes $f_{|-m|}(r,z) = f_{|m|}(r,z)$ give $\tan\theta(r,z) = 1$, forcing $\theta(r,z) \equiv \pi/4$ ($\partial_\mu\theta = 0$) so the Jacobian $\mathcal{L}_{\mathrm{CS}} = 2\sin(2\theta)\det(\partial(\theta,\phi_\ell,\phi_m)/\partial x)$ vanishes identically. The algebraic degree formula applies to the non-degenerate regime $|\ell| \neq |m|$ where $\theta(r,z)$ sweeps $[0, \pi/2]$.
   - **Formalization**: Formalized in `Papers/arxiv_2511_05151/ChernSimonsAction.lean` (`chernSimonsFormCoeff_radial_azimuthal_eq_zero`, `chernSimonsFormCoeff_one_coord_eq_zero`, `two_mul_paraxialBeamDegree_of_even`, and concrete witness `errata_eq6_radial_azimuthal_discrepancy` at $(\ell, m) = (-1, 1)$ giving `paraxialBeamDegree (-1) 1 = 2`).

## Source & Attribution

- **Title**: *The Geometry of Paraxial Vector Beams*
- **Author(s)**: Marco Ornigotti
- **Copyright**: Copyright © 2025 Marco Ornigotti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.05151 (`arXiv:2511.05151v1`); arXiv physics.optics (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All formalized definitions, algebraic identities, integral evaluations, differential-equation
transport results, and topological classification theorems in `Papers/arxiv_2511_05151/` are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Paraxial $SU(2)$ Principal Bundle (`ParaxialBundle.lean`)**: orthogonal projector decomposition
  $\mathcal{H}_4 = \mathcal{H}_+ \oplus \mathcal{H}_-$, Laguerre--Gaussian modes $LG_0^\ell$,
  high-order Poincaré sphere (HOPS) spinor $\ket{E_+}$, Stokes vector $\mathbf{n}_+ \in S^2$,
  Abelian Berry connection $A^+_\phi = \sin^2(\theta/2)$ and curvature $\frac{1}{2}\sin\theta$,
  topological homeomorphisms for the hypersphere ($S^3$), Rayleigh-range ($S^2 \times S^1$), and
  vortex ($S^2 \times S^1$) compactifications of $\mathbb{R}^{2+1}$, `TauCeti.PrincipalBundle`
  structure on $\mathcal{P}(\mathbb{R}^{2+1}, SU(2), \pi)$, right and left $SU(2)$ gauge
  transformation laws, Maurer--Cartan zero-curvature identity, orthonormal spinor frame
  $\{\ket{\Psi}, \ket{\Phi}\}$, and local $SU(2)$ matrix section $U(\mathbf{r})$.
- **Chern--Simons Action & OAM Degree (`ChernSimonsAction.lean`)**: anti-Hermitian
  $\mathfrak{su}(2)$ generators $T^a = -i\sigma^a/2$, exact Maurer--Cartan connection components
  $M_\mu^a$ of $U^\dagger \partial_\mu U$, pure-gauge Chern--Simons 3-form reduction
  $\mathcal{L}_{\mathrm{CS}} = \frac{1}{2}\det(M_\mu^a) = 2\sin(2\theta)
  \det(\partial(\theta,\phi_\ell,\phi_m)/\partial x)$, fundamental-domain interval integral
  $\mathcal{S}_V[M] = 2\pi k d$, explicit OAM degree formula
  $\deg(U) = [m(|\ell|+1) - \ell(|m|+1)]/2$, parity criterion $\ell \equiv m \pmod 2$, and
  vanishing of $\mathcal{S}_V$ for uniform ($\ell = m$) and radial/azimuthal ($\ell = -m$) beams.
- **Wilson Holonomy & Four-Tier Classification (`WilsonHolonomy.lean`)**: parallel-transport ODE
  characterization of $W(\gamma) = \mathcal{P}\exp(\oint_\gamma M)$, uniqueness of $SU(2)$
  parallel transport, triviality for flat and single-valued pure-gauge connections, projected
  holonomy $W_P(\gamma) = P W(\gamma) P$, 2D skyrmion charge $Q_{2D}$ and axisymmetric evaluation
  $Q_{2D} = \frac{p}{2}(\cos\Theta(0) - \cos\Theta(R))$ (giving $Q_{2D} = 1$ at $(\ell,m)=(0,1)$),
  skyrmion $SU(2)$ exponential $\exp(i\alpha\,\mathbf{n}\cdot\boldsymbol{\sigma}) \in SU(2)$, 1D
  winding charge $2\pi Q_{1D} = \ell - m$, non-commutativity $[W(\gamma_1), W(\gamma_2)] \neq 0$,
  and the complete four-class topological classification with explicit witnesses in every sector.

Differential-form wedge products, exterior derivatives, and path-ordered Wilson holonomies are
represented in local coordinate components, Jacobian determinants, interval integrals, and
$SU(2)$-valued parallel-transport differential equations. Two minor algebraic discrepancies in the
source preprint are documented with formal counterexamples in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2511_05151.lean`](Papers/arxiv_2511_05151/) — Root umbrella importing all
  modules of the formalization.
- [`Papers/arxiv_2511_05151/ParaxialBundle.lean`](Papers/arxiv_2511_05151/ParaxialBundle.lean) — Bipartite Hilbert space,
  HOPS Berry geometry, $\mathbb{R}^{2+1}$ compactifications, paraxial $SU(2)$ principal bundle,
  gauge transformations, orthonormal spinor frame, and local $SU(2)$ section.
- [`Papers/arxiv_2511_05151/ChernSimonsAction.lean`](Papers/arxiv_2511_05151/ChernSimonsAction.lean) — Anti-Hermitian
  $\mathfrak{su}(2)$ generators, exact Maurer--Cartan connection components, Chern--Simons action
  $\mathcal{S}_V[M] = 2\pi k \deg(U)$, OAM degree formula, and parity classification.
- [`Papers/arxiv_2511_05151/WilsonHolonomy.lean`](Papers/arxiv_2511_05151/WilsonHolonomy.lean) — Parallel-transport
  Wilson holonomy, reduced holonomy, 2D skyrmion and 1D winding charges, non-Abelian
  non-commutativity, and four-tier topological classification.
