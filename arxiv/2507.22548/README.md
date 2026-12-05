# Formalization of `arXiv:2507.22548v1`

Lean 4 formalization of Gavin R. Putland, *"The cycloid as brachistochrone: A one-page proof, from first principles, without calculus"* (`arXiv:2507.22548v1`; title page notes version 2, November 4, 2025).

## Source & Attribution

- **Title**: *The cycloid as brachistochrone: A one-page proof, from first principles, without calculus*
- **Author(s)**: Gavin R. Putland
- **Copyright**: Copyright © 2025 Gavin R. Putland (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.22548 (`arXiv:2507.22548v1`); arXiv physics.class-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [`Papers/arxiv_2507_22548.lean`](Papers/arxiv_2507_22548/): Root umbrella module exporting the entire formalization inside `namespace Papers.arxiv_2507_22548`.
- [`Papers/arxiv_2507_22548/CycloidGeometry.lean`](Papers/arxiv_2507_22548/CycloidGeometry.lean): Parametrization of the top-rolling inverted cycloid $OPB$ along $y = 0$, instantaneous center of rotation $D(\theta) = (a\theta, 0)$, rigid-body rolling velocity field, Thales' semicircle orthogonality $\angle DPG = \pi/2$, bottom-rolling normal cycloids $HPF$ along $y = -2a$ and their 3D $z$-extruded cycloidal cylinders, orthogonal intersections, and existence and uniqueness of the inverted cycloid arch from $O = (0, 0)$ through $Z = (x_Z, y_Z)$ ($x_Z > 0, y_Z \le 0$).
- [`Papers/arxiv_2507_22548/WavefrontKinematics.lean`](Papers/arxiv_2507_22548/WavefrontKinematics.lean): Kinematic Equations (1)–(5) ($v/u = \cos\phi$, $y = -2a\cos^2\phi$, $\frac{1}{2}v^2 + \frac{u^2}{4a}y = 0$, $\frac{1}{2}v^2 + gy = 0$, $u = \sqrt{4ga}$), wavefront crossing-time potentials $t_\pm(x, y)$ with eikonal gradient bounds $\|\nabla t_\pm\| \le 1/\sqrt{-2gy}$, and Snell's law $v/\sin\alpha = u$ in a horizontally stratified medium.
- [`Papers/arxiv_2507_22548/WavefrontScaling.lean`](Papers/arxiv_2507_22548/WavefrontScaling.lean): Radius-scaling comparison (`scaledWavefrontTime_ge_descending` and `scaledWavefrontTime_ge_ascending`) proving that the cycloid's own generating radius $a$ uniquely minimizes the two-branch wavefront time across all enclosing radii $a'$ covering an arbitrary curve's vertical excursion.
- [`Papers/arxiv_2507_22548/Brachistochrone.lean`](Papers/arxiv_2507_22548/Brachistochrone.lean): Time-parametrized cycloid motion $\gamma_{\mathrm{cyc}}(t) = P(t\sqrt{g/a})$, exact synchronization with the horizontally translating cycloidal wavefront $HPF$, admissible gravitational paths `IsGravitationalPath`, and unconditional weak least-time optimality across the full inverted cycloid arch $\theta_Z \in (0, 2\pi]$.
- [`Papers/arxiv_2507_22548/BrachistochroneDescent.lean`](Papers/arxiv_2507_22548/BrachistochroneDescent.lean): Proof that any least-time gravitational path stays strictly below $y = 0$ on $(0, T)$ (`interior_height_neg_of_least_time`) and coincides with the cycloid trajectory on the descending segment (`descending_eq_cycloid`).
- [`Papers/arxiv_2507_22548/BrachistochroneUniqueness.lean`](Papers/arxiv_2507_22548/BrachistochroneUniqueness.lean): Ascending-branch and full-arch trajectory uniqueness (`brachistochrone_eq_cycloid_of_least_time`), strict brachistochrone inequality (`brachistochrone_strict_least_time`), and the unconditional combined existence, uniqueness, and least-time theorem across all $x_Z > 0, y_Z \le 0$ (`brachistochrone_least_time`).
- `## Formalization Notes`: Formalization notes (`None.`).

## Scope

All definitions and theorems are formalized completely with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with unconditional weak optimality, strict optimality, and trajectory uniqueness proved across the entire inverted cycloid arch $\theta_Z \in (0, 2\pi]$ ($x_Z > 0, y_Z \le 0$) without extra strip or half-arch restrictions.
