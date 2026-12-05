# Exercises on the Kepler Ellipses Through a Fixed Point in Space, After Otto Laporte

Lean 4 formalization of Gert Heckman, *Exercises on the Kepler ellipses through a fixed point in
space, after Otto Laporte* (`arXiv:2502.21222v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) on the canonical Euclidean carrier `EuclideanSpace ℝ (Fin 3)`.

## Source & Attribution

- **Title**: *Exercises on the Kepler ellipses through a fixed point in space, after Otto Laporte*
- **Author(s)**: Gert Heckman
- **Copyright**: Copyright © 2025 Gert Heckman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.21222 (`arXiv:2502.21222v1`); arXiv math.SG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, intermediate derivations, theorems, corollaries, and remarks in
Sections 2–4 of `arXiv:2502.21222v1` (lines 140–437 of
`THK_80_Kepler_laws_-_revised.tex`) are formalized in Lean 4 under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Sections 1 and 5 are
historical and biographical narrative.

## Module Overview

- [`Papers/arxiv_2502_21222.lean`](Papers/arxiv_2502_21222/): top-level umbrella module re-exporting all six components.
- [`ConservationLaws.lean`](Papers/arxiv_2502_21222/ConservationLaws.lean) (Section 2, lines 140–187):
  - Three-dimensional Euclidean cross product `EuclideanSpace.cross3` on `EuclideanSpace ℝ (Fin 3)` (algebraic, metric, continuity, and Leibniz differentiation identities).
  - Central, spherically symmetric, and Newtonian inverse-square force fields (`Dynamics.centralForceField`, `Dynamics.sphericalForceField`, `Dynamics.keplerForceField`) and Newton's equations (`Dynamics.IsNewtonSolution`, `Dynamics.IsKeplerSolution`).
  - Conservation of angular momentum `Dynamics.angularMomentumVec_conserved`, planarity in `Dynamics.orbitalPlane`, Kepler's second law of equal areas in equal times `Dynamics.integral_arealVelocity_eq`, radial potential chain rule `Dynamics.hasDerivAt_potential_comp_norm`, and conservation of total energy `Dynamics.centralForceHamiltonian_conserved` and `Dynamics.keplerEnergy_conserved`.
- [`LenzFocus.lean`](Papers/arxiv_2502_21222/LenzFocus.lean) (Section 3, lines 188–306):
  - Fall circle $\mathcal{C}$ of radius $-k / H$ (`Dynamics.norm_le_neg_div_keplerEnergy`, `Dynamics.norm_eq_neg_div_keplerEnergy_iff`), radial fall from standstill (`Dynamics.radial_unit_conserved_of_deriv_eq_zero`), and radial projection $\mathbf{s} = -k\mathbf{r}/(rH)$ (`Dynamics.fallCircleProj`).
  - Instantaneous tangent line $\mathcal{L}$ (`Dynamics.orbitTangentLine`), normal $\mathbf{n} = \mathbf{p} \times \mathbf{L}$ (`Dynamics.orbitNormalVec`), orthogonal reflection $\mathbf{t}$ of $\mathbf{s}$ in $\mathcal{L}$ (`Dynamics.reflectedFocus`), Lenz vector identity $\mathbf{t} = \mathbf{K} / (\mu H)$ (`Dynamics.reflectedFocus_eq_lenzVec_div`), and conservation of $\mathbf{K}$ and $\mathbf{t}$ (`Dynamics.lenzVec_conserved`, `Dynamics.reflectedFocus_conserved`).
  - Constant focal distance sum $\lvert\mathbf{t} - \mathbf{r}\rvert + \lvert\mathbf{r}\rvert = -k/H$ (`Dynamics.norm_reflectedFocus_sub_add_norm`, `Dynamics.norm_sub_reflectedFocus_init_add_norm_eq`), Lenz squared norm `Dynamics.norm_lenzVec_sq`, semi-axes $a, b, c$ with $a^2 = b^2 + c^2$, and eccentricity $e = c / a = K / (k\mu) \in [0, 1]$.
- [`ConicGeometry.lean`](Papers/arxiv_2502_21222/ConicGeometry.lean) (Sections 3 & 4):
  - Bifocal ellipses, closed disks, and open interiors (`EuclideanGeometry.bifocalEllipse`, `EuclideanGeometry.bifocalDisk`, `EuclideanGeometry.bifocalInterior`), circle ($e = 0$) and segment ($e = 1$) degenerations, perihelion/aphelion vertices, and polar-ray intersections.
  - Affine alignment isometries (`EuclideanGeometry.bifocalAlignmentIsometry`) and exact planar Lebesgue area $\pi a b$ (`EuclideanGeometry.measureReal_bifocalDisk_fin_two`, `EuclideanGeometry.measureReal_subtype_bifocalDisk`).
  - Director-circle perpendicular-bisector tangency (`EuclideanGeometry.isPlanarTangentLine_perpBisector_inf_of_mem_sphere`), hyperplane reflection bridge, converse uniqueness, unswept complement and frontier theorems (`EuclideanGeometry.compl_biUnion_perpBisector_eq_bifocalInterior`, `EuclideanGeometry.frontier_subtype_bifocalInterior`), and focus-directrix characterizations.
- [`HarmonicLaw.lean`](Papers/arxiv_2502_21222/HarmonicLaw.lean) (Section 3, lines 260–320, and Section 4, lines 344–348):
  - Kepler's ellipse law (`Dynamics.mem_planarBifocalEllipse_of_isKeplerSolution`, `Dynamics.range_eq_planarBifocalEllipse`), inversion of Kepler's mean-anomaly equation $M = E - e \sin E$ (`Dynamics.eccentricAnomaly`), explicit elliptical orbits (`Dynamics.keplerEllipticOrbit`), global periodicity (`Dynamics.periodic_of_isKeplerSolution`), and $[s, s + T)$ injectivity.
  - Planar area–period law $\pi a b = L T / (2\mu)$ (`Dynamics.pi_mul_semiMajor_mul_semiMinor_eq`, `Dynamics.measureReal_orbitalBifocalDisk_eq_sweptArea`), Kepler's harmonic law $a^3 / T^2 = k / (4\pi^2\mu) = G(m + M)/(4\pi^2)$ (`Dynamics.kepler_harmonic_law`, `Dynamics.kepler_harmonic_law_twoBody`), negligible-planet-mass limit (`Dynamics.tendsto_harmonic_ratio_small_mass`), and simultaneous return at a fixed point (`Dynamics.simultaneous_return_of_same_energy`).
- [`FixedPointFamily.lean`](Papers/arxiv_2502_21222/FixedPointFamily.lean) (Section 4, lines 334–365):
  - Locus $\mathcal{T}$ of second foci $\mathbf{t}$ on the sphere of center $\mathbf{r}$ and radius $2a - \lVert\mathbf{r}\rVert$ (`Dynamics.reflectedFocus_mem_sphere`, `Dynamics.exists_keplerOrbit_reflectedFocus_eq`).
  - Minimal eccentricity $1 + 2Hr/k$ at perihelion $\mathbf{r}$ and aphelion $\mathbf{r} - \mathbf{s}$ (`Dynamics.keplerEccentricity_ge_one_add_of_norm_le`, `Dynamics.keplerEccentricity_eq_one_add_iff`), and half-period radial fall from standstill at $e = 1$ (`Dynamics.radialFallOrbit`, `Dynamics.isKeplerSolution_radialFallOrbit`).
  - Swept-region bifocal disk and outer boundary ellipse $\mathcal{B}$ with foci $\mathbf{0}, \mathbf{r}$ and major axis $4a - \lVert\mathbf{r}\rVert$ (`Dynamics.mem_bifocalDisk_sweptEnvelope`, `Dynamics.mem_bifocalEllipse_sweptEnvelope_iff`, `Dynamics.iUnion_bifocalEllipse_eq_sweptDisk`).
- [`DirectrixEnvelope.lean`](Papers/arxiv_2502_21222/DirectrixEnvelope.lean) (Section 4, lines 366–437):
  - Directrices $\mathcal{D} = \mathbf{d} + \mathbf{K}^\perp$ (`Dynamics.keplerDirectrix`, `Dynamics.infDist_pos_keplerDirectrix`), reflection of $\mathbf{u} = \frac{a}{a - \lVert\mathbf{r}\rVert}\mathbf{r}$ onto the director circle $\mathbf{C}$ (`Dynamics.reflection_keplerDirectrix_dualFocus`, `Dynamics.norm_reflection_keplerDirectrix_dualFocus_sub_self`), tangency to the dual envelope ellipse $\mathbf{E}$ of eccentricity $\frac{\lVert\mathbf{r}\rVert}{2a - \lVert\mathbf{r}\rVert}$ (`Dynamics.isPlanarTangentLine_keplerDirectrix_dualEllipse`, `Dynamics.compl_biUnion_keplerDirectrix_eq_dualInterior`), directrix $\mathbf{D}$ of $\mathbf{E}$ (`Dynamics.dualEllipse_directrix_eq`), and parabolic ($r = a$) and hyperbolic ($a < r < 2a$) transitions (`Dynamics.dualCurve_parabola_and_hyperbola`).
