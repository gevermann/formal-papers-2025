# Resonances in Reflective Hamiltonian Monte Carlo (`arXiv:2504.12374v1`)

Lean 4 formalization of the analytical constructions, invariants, and theorems from Namu Kroupa, Gábor Csányi, and Will Handley, *Resonances in reflective Hamiltonian Monte Carlo*, Phys. Rev. E 111, 045308 (2025), `arXiv:2504.12374v1` (including the compiled Supplemental Material `si/si.pdf`).

## Source & Attribution

- **Title**: *Resonances in reflective Hamiltonian Monte Carlo*
- **Author(s)**: Namu Kroupa, Gábor Csányi, Will Handley
- **Copyright**: Copyright © 2025 Namu Kroupa, Gábor Csányi, Will Handley (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.12374 (`arXiv:2504.12374v1`); DOI: https://doi.org/10.1103/PhysRevE.111.045308; Phys. Rev. E 111, 045308 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions and theorems are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms. The formalization covers all mathematical definitions, invariants, dimensional reductions, density derivations, and dynamical theorems in the main text (`gmc_problems.tex`) and compiled Supplemental Material (`si/si.pdf`). Numerical Monte Carlo / GPU Sinkhorn-divergence simulations and empirical power-law fits from simulation plots (e.g. the numerical exponent estimates in Figures 2, 5, and 9) are outside the scope of deductive theorem proving.

## Module Overview

- [`Papers/arxiv_2504_12374.lean`](Papers/arxiv_2504_12374/): Root umbrella module re-exporting all six submodules.
- [`Papers/arxiv_2504_12374/Defs.lean`](Papers/arxiv_2504_12374/Defs.lean): Phase space `PhaseState`, momentum reversal `momentumFlip`, specular reflection `reflectMomentum`, single-step and $L$-step Galilean Monte Carlo dynamics (`gmcStep`, `gmcTrajectory`, `gmcFlow`), effective displacement `effectiveMomentum`, Euclidean and position-dependent kinetic energies (`kineticEnergy`, `generalizedKineticEnergy`, `generalizedReflection`), unit ball and unit cube domains (`unitBallDomain`, `sphereNormalField`, `unitCubeDomain`, `cubeNormalField`), trajectory-wise acceptance rate (`stepAcceptanceFrac`, `trajectoryAcceptanceRate`), coordinate-wise $\ell_1$ optimal transport cost `l1Cost` (used with `TauCeti.sinkhornDivergence`), and diagonal and supersonic frequencies (`diagFrequency`, `supersonicFrequency`).
- [`Papers/arxiv_2504_12374/Stationarity.lean`](Papers/arxiv_2504_12374/Stationarity.lean):
  - Reflection involution, norm preservation, sign invariance, and generalised kinetic energy invariance (Supplemental Material Eq. (14)).
  - Scale reduction $(\tau, m) \mapsto (1, 1)$, domain invariance, kinetic energy conservation, and effective momentum norms across forward, reflection, and rejection branches (Section II.A).
  - Self-inverse (time-reversibility) property of the single-step and $L$-step GMC flow $\Phi_L = R \circ \varphi^{\circ L}$ (Supplemental Material Eqs. (15)–(18)).
  - Volume preservation of `gmcStep` and `gmcFlow`, detailed balance, and stationarity of the target distribution under the reflective transition kernel (Supplemental Material Eqs. (1)–(13)).
  - General $[1/3, 1]$ bounds on the trajectory-wise acceptance rate (Section VI).
- [`Papers/arxiv_2504_12374/Sinkhorn.lean`](Papers/arxiv_2504_12374/Sinkhorn.lean):
  - Debiasing ($\mathrm{SD}_\varepsilon(\alpha, \alpha) = 0$), symmetry ($\mathrm{SD}_\varepsilon(\alpha, \beta) = \mathrm{SD}_\varepsilon(\beta, \alpha)$), non-negativity ($\mathrm{SD}_\varepsilon(\mu, \nu) \ge 0$), and definiteness ($\mathrm{SD}_\varepsilon(\mu, \nu) = 0 \iff \mu = \nu$) of `TauCeti.sinkhornDivergence` under the coordinate-wise $\ell_1$ cost on compact domains (Section II.B, Eqs. (1)–(2)).
- [`Papers/arxiv_2504_12374/SphereDynamics.lean`](Papers/arxiv_2504_12374/SphereDynamics.lean):
  - Unit-ball radius preservation and rejection-free property (`sphere_reflect_norm_eq`, `sphere_gmcStep_rejection_free`), and $[1/2, 1]$ trajectory-wise acceptance rate bounds (Sections III.B and VI).
  - Confinement of trajectories to $\mathrm{span}\{\mathbf{q}(0), \mathbf{p}(0)\}$ (Section III.B).
  - Explicit Gram–Schmidt rotation map $\mathbf{R}$ and two-dimensional disc projection $\mathbf{P}\mathbf{R}$ (Section III.B Eq. (4) and Appendix A Eqs. (A1)–(A7)), including equivariance with unit-ball GMC.
  - One-step tangential reflection angle $\Delta\theta$ and supersonic frequency $f_{\mathrm{super}} = \frac{2}{\pi}\arctan(\sigma_p\sqrt{n}/R)$ (Section III.C Eqs. (7)–(8) and Appendix C Eqs. (C1)–(C3)), and the strict inequality $f_{\mathrm{diag}} < f_{\mathrm{super}}$ for $0 < \sigma_p\sqrt{n} < R$.
- [`Papers/arxiv_2504_12374/CircleDensity.lean`](Papers/arxiv_2504_12374/CircleDensity.lean):
  - Induced probability density $p(\theta) = \frac{1}{2}\frac{|S^{n-2}|}{|S^{n-1}|}|\sin\theta|^{n-2}$ on $[-\pi, \pi]$, exact normalisation $\int_{-\pi}^{\pi} p(\theta)\,\mathrm{d}\theta = 1$, pushforward of the uniform spherical measure on $S^{n-1}$ ($n \ge 3$) under $\theta(\mathbf{x}) = \mathrm{sgn}(x_2)\arccos(x_1)$, and second cosine moment $\int_{-\pi}^{\pi} \cos^2\theta\,p(\theta)\,\mathrm{d}\theta = 1/n$ (Section III.B and Appendix B Eqs. (B1)–(B10)).
- [`Papers/arxiv_2504_12374/CubeAndNoisy.lean`](Papers/arxiv_2504_12374/CubeAndNoisy.lean):
  - Unit-cube coordinate-wise reflection and discrete lattice trajectory confinement (Section IV.B) and $1/3$ acceptance rate in the fully rejective regime (Section VI).
  - One-dimensional GMC scale invariance, spatial order preservation, wave-packet focusing collision time, and exact period-$4$ resonant orbit at frequency $1/4\,\mathrm{MCS}^{-1}$ (Section IV.C and Figure 7).
  - Non-existence of a continuous-time Hamiltonian extension on $[-\ell, \ell]$ (Section II.A).
  - Hypercube chord length formula and one-dimensional mean chord length $\langle\ell\rangle_{1\mathrm{d}} = 2$ (Sections IV.B–C and Appendix E).
  - Quadratic kinetic energy growth of momentum-noised GMC under orthogonal perturbations (Section V).
