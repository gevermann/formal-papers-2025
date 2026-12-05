# Dynamical Spreading and Memory Retention of Particle Suspensions under Power Law Potential

Lean 4 formalization of the analytical theory in Ido Fanto, Yuval Rosenblum, Ori Harel, Matan Yah Ben Zion, and Naomi Oppenheimer, *Dynamical Spreading and Memory Retention of Particle Suspensions under Power Law Potential* (`arXiv:2502.06256v3`, published in *Physical Review Letters* **136**, 248202, 2026).

## Formalization Notes

1. **Normalization constant $B^{k-d+2}$ in the short-range expansion (End Matter, *Density for short-range interactions*)**:
   - **Compiled statement**: In the short-range ($k > d$) gradient expansion (End Matter, *Density for short-range interactions*), combining $\Gamma = B^{k+2-d} A (k+2)$ (following Eq. (3)), the spherical second-moment integral $\int_{S^{d-1}} \hat{s}\hat{s}\,d\Omega_d = \mathbf{I}\Omega_d/d$, and the radial exclusion integral $\int_{r_{\mathrm{exc}}}^\infty s^{d-1-k}\,ds = \frac{\alpha^{d-k}}{k-d} f^{k/d-1}$ yields the gradient prefactor
     $$\Gamma \frac{\Omega_d}{d} \frac{\alpha^{d-k}}{k-d} = B^{k+2-d} A(k+2) \frac{\Omega_d}{d} \frac{\alpha^{d-k}}{k-d}.$$
     The End Matter (*Density for short-range interactions*) prints $B^{k-d+2} = \frac{k(k-d)}{2 d (k+2) \Omega_d A \alpha^{d-k}}$, which contains an extra factor of $1/d$ in the denominator and therefore yields $\frac{k}{2d^2}$ rather than $\frac{k}{2d}$ in the porous-medium ODE $\eta = -\frac{k}{2d} f^{k/d-1} \frac{df}{d\eta}$ whenever $d \ge 2$.
   - **Formalization & counterexample**: In `Papers/arxiv_2502_06256/DensityProfiles.lean`, `shortRangePrefactor_printed_eq` proves that the printed expression evaluates to $\frac{k}{2d^2}$ (which differs from $\frac{k}{2d}$ for every $d \ge 2$ and $k > d$), while `shortRangePrefactor_eq` proves that omitting the extra factor of $d$ in the denominator — i.e., $B^{k+2-d} = \frac{k(k-d)}{2(k+2)\Omega_d A \alpha^{d-k}}$ — yields the exact prefactor $\frac{k}{2d}$ of the porous-medium ODE and the compacton solution $f(\eta) = (1 - \eta^2)^{d/k}$ of Eq. (4).

2. **Density time-decay exponent sign (Discussion & Continuum model)**:
   - **Compiled statement**: In `arXiv:2502.06256v3`, Eq. (1), the Continuum model section, and the Discussion section all consistently give the negative time-decay exponent $\gamma = -\beta d = -d/(k+2)$ (correcting a $+d/(k+2)$ sign typo in the Discussion of the earlier `v1` preprint).
   - **Formalization**: In `Papers/arxiv_2502_06256/SelfSimilarScaling.lean`, `gamma_eq_neg_beta_mul_dim_of_mass_conservation` proves that particle-number conservation forces $\gamma = -\beta d = -d/(k+2)$, while `radialMassIntegral_pos_exponent_nonconstant` confirms that for any $d \ge 1$, $\beta > 0$, $A, B, \Omega_d > 0$, and positive profile integral $\int_0^\infty f(\eta)\eta^{d-1}\,d\eta > 0$, a positive exponent $\gamma = +\beta d$ would cause the total particle mass integral $\Omega_d \int_0^\infty \rho(r,t) r^{d-1}\,dr$ to grow strictly as $t^{2\beta d}$ for $0 < t_1 < t_2$ rather than remain constant.

## Source & Attribution

- **Title**: *Dynamical Spreading and Memory Retention of Particle Suspensions under Power Law Potential*
- **Author(s)**: Ido Fanto, Yuval Rosenblum, Ori Harel, Matan Yah Ben Zion, Naomi Oppenheimer
- **Copyright**: Copyright © 2026 Ido Fanto, Yuval Rosenblum, Ori Harel, Matan Yah Ben Zion, Naomi Oppenheimer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.06256 (`arXiv:2502.06256v3`); DOI: https://doi.org/10.1103/v1nk-pfzj; I. Fanto, Y. Rosenblum, O. Harel, M. Y. Ben Zion, and N. Oppenheimer, "Dynamical Spreading and Memory Retention of Particle Suspensions under Power Law Potential," Physical Review Letters, vol. 136, 248202 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions and theorems are formalized under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`) with zero `sorry`s and no custom axioms.

- **Formalized mathematical theory**:
  - Discrete overdamped $N$-particle power-law dynamics (Eq. (2)), center-of-mass conservation, exact two-particle spreading trajectory $r(t) = (r_0^{k+2} + c(k+2)t)^{1/(k+2)}$ and asymptotic $t^{1/(k+2)}$ scaling independent of spatial dimension $d$ (Continuum model), perpendicular magnetic dipole-dipole $1/r^3$ interaction (Experiments), six-fold bond-orientational order parameter $\Psi_6$ (Numerical simulations), Péclet number (Experiments and End Matter), and 1D Voronoi density (End Matter, *1D simulation results*).
  - Continuum radial continuity equation (End Matter, *Derivation of Eq. (3)*), particle-number conservation (Continuum model) forcing $\gamma = -\beta d$ in the self-similar ansatz $\rho(r,t) = A t^\gamma f(B r / t^\beta)$ (Eq. (1)), equivalence with the linear radial velocity field $v(r,t) = \beta r / t$, continuum power-law velocity scaling (End Matter, *Derivation of Eq. (3)*) forcing $\beta = 1/(k+2)$ ($k > -2$) and the dimensionless integral equation $\eta = \Gamma \int \dots$ (Eq. (3)), and the transport-regime classification (`subdiffusive`, `diffusive`, `superdiffusive`, `ballistic`).
  - Short-range ($k > d$) spherical second-moment tensor identity $\int_{S^{d-1}} \hat{s}_i \hat{s}_j\,d\sigma = \frac{\Omega_d}{d}\delta_{ij}$, short-distance exclusion cutoff integral, porous-medium ODE $-\frac{k}{2d} f^{k/d - 1} f'(\eta) = \eta$ (End Matter, *Density for short-range interactions*), and compacton solution $f(\eta) = (1 - \eta^2)^{d/k}$ (Eq. (4), short-range branch $k > d$).
  - Long-range ($k < d$) and critical ($k = d - 2$) scaling condition for linear radial velocity under spatially constant density (End Matter, *Density for long-range interactions*), exact linear velocity proofs in 1D ($k = -1$) and 2D ($k = 0$ logarithmic gas via the 2D shell integral), and the three morphological regimes of $f(\eta) = (1 - \eta^2)^{(k+2-d)/2}$ (Eq. (4), long-range branch $-2 < k < d$): origin-centered ($k > d - 2$), spatially constant ($k = d - 2$), and boundary-centered with perimeter accumulation ($k < d - 2$).
- **Empirical and numerical boundary**: Super-paramagnetic colloid experiments (PS $10\,\mu\mathrm{m}$ and $\mathrm{SiO}_2$ $5\,\mu\mathrm{m}$ trajectories, Voronoi measurements, clustering, and drift) and Runge–Kutta molecular-dynamics / multi-drop collision simulations in `arXiv:2502.06256v3` are empirical/numerical observations rather than formal mathematical theorems.

## Module Map

- [`Papers/arxiv_2502_06256.lean`](Papers/arxiv_2502_06256/): umbrella module exporting all three submodules.
- [`Papers/arxiv_2502_06256/DiscreteDynamics.lean`](Papers/arxiv_2502_06256/DiscreteDynamics.lean): discrete overdamped dynamics, two-particle spreading, dipole-dipole reduction, $\Psi_6$, Péclet number, and 1D Voronoi density.
- [`Papers/arxiv_2502_06256/SelfSimilarScaling.lean`](Papers/arxiv_2502_06256/SelfSimilarScaling.lean): continuum continuity equation, mass conservation exponent $\gamma = -\beta d$, velocity scaling exponent $\beta = 1/(k+2)$, integral equation, and diffusion regimes.
- [`Papers/arxiv_2502_06256/DensityProfiles.lean`](Papers/arxiv_2502_06256/DensityProfiles.lean): short-range compacton ODE and solution, critical constant-density shell linearity at $k = d - 2$, and three-regime density profiles.
- `## Formalization Notes`: formalization notes on `arXiv:2502.06256v3`.
