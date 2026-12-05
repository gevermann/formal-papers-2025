# Physics-Informed Sensor Coverage Through Structure Preserving Machine Learning (`arXiv:2509.10363v1`)

Formalization in Lean 4 (`namespace Papers.arxiv_2509_10363`) of the mathematical framework and convergence theorems of *Physics-informed sensor coverage through structure preserving machine learning* (`arXiv:2509.10363v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Physics-informed sensor coverage through structure preserving machine learning*
- **Author(s)**: Benjamin David Shaffer, Brooks Kinch, Joseph Klobusicky, M. Ani Hsieh, Nathaniel Trask
- **Copyright**: Copyright © 2025 Benjamin David Shaffer, Brooks Kinch, Joseph Klobusicky, M. Ani Hsieh, Nathaniel Trask (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.10363 (`arXiv:2509.10363v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

- **Formalized results**:
  - **Problem formulation & structure-preserving discretization** (`StructurePreservingModel.lean`): generic nondecreasing-degradation coverage cost and Voronoi decomposition for quadratic sensing degradation (`§3`, `§5.5`), column-stochastic coarsened partition-of-unity 0-forms, Nédélec 1-forms, exact FEEC coboundary gradient identity, and global discrete conservation (`§5.2`), normalized source densities (`§5.4`), permutation-invariant attention pooling (`Appendix A`), intrinsic $C^1$ domain geodesic distance and Euclidean convex reduction, and Euclidean centroid optimality (`§5.5`).
  - **Intrinsic geodesic coverage & discrete Lloyd** (`GeodesicLloyd.lean`): geodesic Voronoi cells, finite-dimensional Haar-null bisector equivalence, intrinsic geodesic coverage cost (`§5.5`), intrinsic Fréchet mean reduction to `euclideanCentroid` and positive-mass convex cell containment, metric cell projections, constant-speed shortest admissible geodesic paths and convex uniqueness, and relational `Algorithm 5.1` (`IsDiscreteLloydStep` / `IsDiscreteLloydIter`).
  - **Coverage descent & two-scale placement loop** (`CoverageDescent.lean`): convex-domain invariance, relational `Algorithm 5.1` equivalence, and strict energy descent (`§5.5`, `Algorithm 5.1`), model-relative coverage strict decrease (`Theorem 5.1`, `Remarks 1–2`), true coverage strict decrease (`Theorem 5.2`), prediction error-bound monotonicity (`Theorem 5.3`), two-scale `adaptivePlacementOuterLoop` (`§5.9`, `Algorithm 5.2`), and a joint two-dimensional closed-loop witness.
  - **Local exponential source convergence** (`SourceConvergence.lean`): planar law-of-sines identities, radial derivative contraction inequality, and exponential convergence `m(t) ≤ exp(α(r - 1)t) m(0)` (`Theorem 5.4` with the initial bound `m(0) < m_c`, a two-sensor sharpness counterexample when `m(0) < m_c` is omitted, and a non-stationary two-sensor witness).
  - **Global convergence via sector bump densities** (`SectorBumpConvergence.lean`): $C^\infty$ unit-disk sector bump functions, Voronoi sector area bounds (`Lemma 10.1`), uniform background centroid contraction (`Lemma 10.2`), global exponential convergence from arbitrary initial configurations, and a two-sensor planar disk witness.
- **Empirical / computational sections**: Sections 6–7 and Appendices B–C report numerical FEM advection–diffusion simulations, PyTorch model training, and mesh fast-marching/MMP runtime benchmarks rather than formal theorem statements.

## Formalization Notes

1. **Initial-distance hypothesis $m(0) < m_c$ in Theorem 5.4** (`methods.tex:447-466`, `arXiv:2509.10363v1`):
   Theorem 5.4 states Condition 2 locally for configurations satisfying $m_1, m_2 < m_c$ (`methods.tex:456-460`) without explicitly listing $m(0) < m_c$ in the main-text theorem statement, although the compiled Appendix D proof assumes $m_0 < m_c$ at `sensor_convergence.tex:39`. Without $m(0) < m_c$, a trajectory initialized outside the critical ball need not enter the contractive neighborhood and can remain stationary away from $x^*$. `Papers.arxiv_2509_10363.counterexample_thm_conv_without_initial_bound` constructs an explicit counterexample on $\Omega = (-2, 2) \times (-1, 1) \subset \mathbb{R}^2$ with $x^* = (0, 0)$, $N = 2$ sensors at $(-1, 0)$ and $(1, 0)$, $\alpha = 1$, $m_c = 1/2$, $r = 1/2$, and uniform density outside $\{m < 1/2\}$, where Conditions 1 and 2 hold on $\{m < 1/2\}$ and the sensors form a stationary solution of the continuous Lloyd ODE with $m(t) = 1 > e^{-t/2} m(0)$ for all $t > 0$. `Papers.arxiv_2509_10363.source_convergence_of_contractive_centroids` formalizes the repaired theorem with the explicit hypothesis `minSensorDist x_star (x 0) < m_c`.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2509_10363.lean` | Root module re-exporting all paper formalization files |
| `Papers/arxiv_2509_10363/StructurePreservingModel.lean` | Generic coverage, FEEC Whitney forms, discrete conservation, density normalization, attention pooling, $C^1$ geodesics, Euclidean centroids |
| `Papers/arxiv_2509_10363/GeodesicLloyd.lean` | Geodesic Voronoi cells, intrinsic coverage cost, intrinsic Fréchet means, metric projections, constant-speed shortest paths, relational Algorithm 5.1 |
| `Papers/arxiv_2509_10363/CoverageDescent.lean` | Convex discrete Lloyd descent and Algorithm 5.1 bridge, Theorems 5.1–5.3, Remarks 1–2, outer adaptive loop, 2D witness |
| `Papers/arxiv_2509_10363/SourceConvergence.lean` | Law of sines, radial ODE bound, Theorem 5.4, `m(0) < m_c` counterexample, 2-sensor witness |
| `Papers/arxiv_2509_10363/SectorBumpConvergence.lean` | Sector bumps, Lemmas 10.1–10.2 (`Appendix D`), global convergence, planar disk witness |
