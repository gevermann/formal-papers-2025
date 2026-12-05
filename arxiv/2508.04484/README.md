# Formalization of `arXiv:2508.04484v1`

Lean 4 formalization of Pia Stammer, Niklas Wahl, Jonas Kusch, and Danny Lathouwers, *A high-order deterministic dynamical low-rank method for proton transport in heterogeneous media* (`arXiv:2508.04484v1`, submitted 2025-08-06).

## Formalization Notes

The following four typographical discrepancies in the compiled source `main_arXiv.tex` (`arXiv:2508.04484v1`, submitted 2025-08-06) were identified during formalization, verified with compiling counterexamples under all standing assumptions, and repaired in the corresponding Lean definitions:

1. **Stopping-power placement in the transformed straggling term** (Section 2.1, Eq. (7), `eq:finalContinuous`, `main_arXiv.tex:356`):
   - **Printed statement**: Under the rescaling $\widetilde{\psi}(E, \mathbf{r}, \Omega) := \mathcal{S}(E, \mathbf{r})\psi(E, \mathbf{r}, \Omega)$, the transformed equation is printed with $\mathcal{S}(E, \mathbf{r})$ outside the second energy derivative (and with argument $t$ instead of $E$ in the streaming denominator):
     $$-\frac{\partial \widetilde{\psi}}{\partial E} = -\Omega \cdot \nabla_{\mathbf{r}}\frac{\widetilde{\psi}}{\mathcal{S}} + \frac{1}{2}\frac{\partial^2 (T \widetilde{\psi})}{\partial E^2 \mathcal{S}} + \sum_{i \in \mathbb{A}} w_i \Gamma_i \frac{\widetilde{\psi}}{\mathcal{S}}.$$
   - **Mathematical discrepancy & repair**: Substituting $\psi = \widetilde{\psi}/\mathcal{S}$ into the original CSDA transport equation requires differentiating $T(E,\mathbf{r})\psi(E,\mathbf{r},\Omega) = T(E,\mathbf{r})\widetilde{\psi}(E,\mathbf{r},\Omega)/\mathcal{S}(E,\mathbf{r})$ twice with respect to $E$, placing $\mathcal{S}(E,\mathbf{r})$ inside $\partial^2 / \partial E^2$. When $\mathcal{S}$ varies with $E$, the printed placement differs by the extra derivatives of $\mathcal{S}^{-1}$.
   - **Formalization**: Disproved by `Papers.arxiv_2508_04484.exists_printedTransformedCSDA_ne_continuous` and repaired in `Papers.arxiv_2508_04484.IsTransformedCSDABoltzmannSol` (with equivalence `isContinuousCSDABoltzmannSol_iff_transformed` in `Papers/arxiv-2508.04484/TransportModel.lean`).

2. **Center-of-mass to laboratory mass ratio** (Section 2.1.1, `main_arXiv.tex:382`):
   - **Printed statement**: In the center-of-mass to laboratory frame conversion factor
     $$\tau_{i;\mathrm{lab}}(\mu_0) = \frac{\left(1 + 2\mu_0 \frac{m_p}{m_i} + \left(\frac{m_p}{m_i}\right)^2\right)^{3/2}}{1 + \mu_0 \frac{m_p}{m_i}},$$
     the source writes $\frac{m_p}{m_i} = A_i$, where $m_p$ is the proton rest mass, $m_i$ is the target nuclear rest mass, and $A_i$ is the atomic mass number.
   - **Mathematical discrepancy & repair**: Because the target nucleus has mass $m_i \approx A_i m_p$, the mass ratio is $m_p / m_i \approx A_i^{-1}$ rather than $A_i$. Setting $m_p / m_i = A_i$ introduces a zero of the denominator $1 + \mu_0 A_i$ at $\mu_0 = -1/A_i \in (-1, 1)$ and makes $\tau_{i;\mathrm{lab}}(\mu_0) < 0$ on $(-1, -1/A_i)$ for every non-hydrogen element $i \neq \mathrm{H}$.
   - **Formalization**: Disproved by `Papers.arxiv_2508_04484.comToLabFactor_paperMassRatio_singularity_and_negativity` (and `comToLabFactor_paperMassRatio_C_neg_at_neg_half`) and repaired using `(massNumber i : ℝ)⁻¹` in `Papers.arxiv_2508_04484.moliereScatteringXS` (`Papers/arxiv-2508.04484/TransportModel.lean`).

3. **Outscattering sign in the coupled uncollided CSDA equation** (Section 3.1, Eq. (17a), `eq:final_uncollided`, `main_arXiv.tex:439`):
   - **Printed statement**: The uncollided equation in the coupled split is printed as
     $$\Omega \cdot \nabla \psi_u = \frac{\partial(\mathcal{S}\psi_u)}{\partial E} + \frac{1}{2}\frac{\partial^2(T\psi_u)}{\partial E^2} + \sum_{i \in \mathbb{A}} w_i \Gamma_{\mathrm{out};i}\psi_u.$$
   - **Mathematical discrepancy & repair**: Because $\Gamma_i = \Gamma_{\mathrm{in};i} - \Gamma_{\mathrm{out};i}$ removes outscattered particles from the uncollided beam, the uncollided equation carries $-\sum_{i \in \mathbb{A}} w_i \Gamma_{\mathrm{out};i}\psi_u$ on the right-hand side (consistent with Section 3.2, `main_arXiv.tex:462`, where $+\sum_{i \in \mathbb{A}} w_i \Gamma_{\mathrm{out};i}\psi_u$ appears on the left-hand side). With a plus sign on the right-hand side, summing the uncollided and collided equations leaves an unphysical residual $+2\sum_{i \in \mathbb{A}} w_i \Gamma_{\mathrm{out};i}\psi_u$.
   - **Formalization**: Disproved by `Papers.arxiv_2508_04484.exists_printedUncollidedCSDA_recombination_fails` and repaired in `Papers.arxiv_2508_04484.IsUncollidedCSDASol` (with recombination theorem `isContinuousCSDABoltzmannSol_add_of_split` in `Papers/arxiv-2508.04484/CollidedSplitAndRayTracer.lean`).

4. **Total-cross-section sign in the semi-discrete scattering operator** (Section 3.3.2, `main_arXiv.tex:541`):
   - **Printed statement**: The semi-discrete scattering and source operator $\mathbf{G}(t, \mathbf{u}(t))$ is printed with a plus sign on the total cross-section term:
     $$+\sum_{i \in \mathbb{A}} \mathbf{w}_i \boldsymbol{\mathcal{S}}^{-1}(t)\mathbf{u}(t)\boldsymbol{\Sigma}_{t;i}.$$
   - **Mathematical discrepancy & repair**: Outscattering damps the angular flux, requiring $-\sum_{i \in \mathbb{A}} \mathbf{w}_i \boldsymbol{\mathcal{S}}^{-1}(t)\mathbf{u}(t)(\Sigma_{t;i}(t) \cdot \mathbf{I})$ (consistent with Eq. (24), `eq:discAngle`, on `main_arXiv.tex:513` and the collided $L$-step on `main_arXiv.tex:558`).
   - **Formalization**: Disproved by `Papers.arxiv_2508_04484.exists_printedSemiDiscreteScattering_sign_mismatch` and repaired in `Papers.arxiv_2508_04484.semiDiscreteScatteringOp` (`Papers/arxiv-2508.04484/PhaseSpaceDiscretization.lean`).

Additionally, two notational cleanups were applied in `Papers/arxiv-2508.04484/PhaseSpaceDiscretization.lean`:

- **Matrix multiplication order in the semi-discrete streaming operator** (Section 3.3.2, `main_arXiv.tex:537–540`): In the expression for $\mathbf{F}_S(\mathbf{u}(t))$, the source prints $\mathbf{V}_c \boldsymbol{\mathcal{S}}^{-1}(t) \mathbf{u}(t)$, which is dimensionally incompatible since $\mathbf{V}_c \in \mathbb{R}^{m \times m}$ and $\boldsymbol{\mathcal{S}}^{-1}(t)\mathbf{u}(t) \in \mathbb{R}^{n \times m}$ (with $n \neq m$ in general). `semiDiscreteStreamingOp` repairs this to `Sinv t * u * V` ($\boldsymbol{\mathcal{S}}^{-1}(t)\mathbf{u}(t)\mathbf{V}_c$), matching the right-hand spectral splitting $\mathbf{A}_c = \mathbf{V}_c \mathbf{\Lambda}_c \mathbf{V}_c^\top$.
- **Degree/order index convention in modal $P_N$ scattering matrices** (Section 3.3.1, `main_arXiv.tex:516–519`): The source prose defining $G_{i;pp}$ swaps the degree and order symbols $\ell$ and $k$ ($P_k(\mu_0)$, $-\frac{\xi_{1;i}}{2} k(k+1)$, and $p = l^2 + l + k$ with $0 \le k \le N$, $|l| \le k$), whereas the spherical harmonics definition earlier in Section 3.3.1 (`main_arXiv.tex:494–506`) uses degree $\ell \in \{0, \dots, N\}$ and order $k \in \{-\ell, \dots, \ell\}$. `SphericalHarmonicIndex`, `sphericalHarmonicIndexEquiv`, `boltzmannScatteringDiag`, and `fpScatteringDiag` consistently use degree $\ell$ and order $k$ with flat index $\ell^2 + \ell + k$.

## Source & Attribution

- **Title**: *A high-order deterministic dynamical low-rank method for proton transport in heterogeneous media*
- **Author(s)**: Pia Stammer, Niklas Wahl, Jonas Kusch, Danny Lathouwers
- **Copyright**: Copyright © 2025 Pia Stammer, Niklas Wahl, Jonas Kusch, Danny Lathouwers (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.04484 (`arXiv:2508.04484v1`, 2025-08-06); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, operators, discretizations, structural identities, stability bounds, complexity theorems, and counterexamples in `Papers/arxiv-2508.04484/` are proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.

- **Formalized mathematical content**:
  - Continuous CSDA linear Boltzmann and Fokker–Planck transport equations on $[E_{\min}, E_{\max}] \times \mathbb{R}^3 \times \mathbb{S}^2$, Bragg additivity mixtures over the 12 biological tissue elements $\mathbb{A} = \{\mathrm{H}, \mathrm{C}, \mathrm{N}, \mathrm{O}, \mathrm{Na}, \mathrm{Mg}, \mathrm{P}, \mathrm{S}, \mathrm{Cl}, \mathrm{Ar}, \mathrm{K}, \mathrm{Ca}\}$, stopping-power flux rescaling $\widetilde{\psi} = \mathcal{S}\psi$, Williams modified straggling, and Molière screened differential elastic scattering cross sections (Sections 2.1 and 2.1.1).
  - Rank-$r$ matrix manifold factorizations $\mathbf{U}\mathbf{S}\mathbf{V}^\top$, tangent-space projector $\mathbf{P}(\mathbf{Z})\mathbf{G}$ with Frobenius best-approximation optimality, rank-adaptive augmented Basis-Update & Galerkin (BUG) integrator, augmented QR subspace containment, and thresholded SVD truncation (Section 2.2).
  - Collided–uncollided first-collision source split $\psi = \psi_u + \psi_c$, recombination theorem, one-dimensional ray-tracing PDE with modified stopping power $\mathcal{S}^* = \mathcal{S} + \frac{1}{2}\partial_E T$, conservative-to-diffusion straggling equivalence, energy discontinuous Galerkin parameters, and Crank–Nicolson $\mathbf{M}_E$-energy dissipation (Sections 3.1 and 3.2).
  - Pseudo-time transformation $t(E) = E_{\max} - E$, modal $P_N$ real spherical harmonics discretization, structured 3D grid indexing, second-order upwind stencils with quadratic polynomial exactness, eigenvalue flux splitting, semi-discrete matrix ODE, and first-order Lie-split scattering update (Section 3.3).
  - Three-dimensional benchmark phantom domains, beam centerline interface membership, spatial/angular degree-of-freedom counts, theoretical DLRA memory and runtime complexity guarantees, discrete Jensen inequality, break-even rank thresholds, and Table 1 exact arithmetic checks (Sections 4 and 5).
- **Experimental boundary**: Measured GPU/CPU wall-clock runtimes, allocated memory footprints, and TOPAS Monte Carlo dose plots in Section 4 and Table 1 are formalized as benchmark specifications and ratio verifications rather than re-executed PDE or Monte Carlo simulations.

## Module Map

- `Papers/arxiv-2508.04484.lean`: Top-level umbrella re-exporting all formalization modules.
- `Papers/arxiv-2508.04484/TransportModel.lean`: Continuous CSDA transport model, Boltzmann and Fokker–Planck collision operators, Bragg mixtures, Williams straggling, Molière cross sections, and Formalization notes 1–2.
- `Papers/arxiv-2508.04484/DynamicalLowRank.lean`: Rank-$r$ factorizations, tangent projector optimality, augmented BUG integrator, and SVD truncation.
- `Papers/arxiv-2508.04484/CollidedSplitAndRayTracer.lean`: Collided–uncollided first-collision split, recombination theorem, 1D ray-tracing PDE, Crank–Nicolson dissipativity, and Note 3.
- `Papers/arxiv-2508.04484/PhaseSpaceDiscretization.lean`: Pseudo-time transform, modal $P_N$ angular discretization, 3D structured grid and second-order upwind stencils, semi-discrete matrix ODE, Lie-split scattering update, and Note 4.
- `Papers/arxiv-2508.04484/NumericalExperiments.lean`: Benchmark 3D phantom geometries, degree-of-freedom counts, DLRA complexity theorems, Jensen bound, break-even thresholds, and Table 1 verifications.
- `## Formalization Notes`: Formalization notes and compiling counterexamples for typographical sign and placement discrepancies in `arXiv:2508.04484v1`.
