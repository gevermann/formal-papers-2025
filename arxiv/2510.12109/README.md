# Stochastic Finite Volume Approximation with Clustering in the Parameter Space (`arXiv:2510.12109`)

Lean 4 formalization of the mathematical definitions, numerical schemes, moment estimators, and $L_\infty$ and $L_1$ error analysis from:

> Zhao Zhang, Mengyao Xia, and Na Ou, *"Stochastic Finite Volume Approximation with Clustering in the Parameter Space for the Forward Uncertainty Quantification of Differential Equations with Random Parameters"*, `arXiv:2510.12109` (https://arxiv.org/abs/2510.12109).

## Formalization Notes

- **Paper**: Zhao Zhang, Mengyao Xia, and Na Ou, *"Stochastic Finite Volume Approximation with Clustering in the Parameter Space for the Forward Uncertainty Quantification of Differential Equations with Random Parameters"*, `arXiv:2510.12109`.

## Source & Attribution

- **Title**: *Stochastic Finite Volume Approximation with Clustering in the Parameter Space for the Forward Uncertainty Quantification of Differential Equations with Random Parameters*
- **Author(s)**: Zhao Zhang, Mengyao Xia, Na Ou
- **Copyright**: Copyright © 2026 Zhao Zhang, Mengyao Xia, Na Ou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.12109 (`arXiv:2510.12109`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All declarations in `Papers/arxiv_2510_12109/` reside in `namespace Papers.arxiv_2510_12109` and are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Section 2 — The Stochastic Finite Volume Scheme (`Papers/arxiv_2510_12109/Schemes.lean`)**:
   - **Section 2.1**: Parameter-space partitions (`IsParameterPartition`), conditional expectation on parameter cells (`sfvCondExp`, Eq. (2)) via Mathlib's `MeasureTheory.average`, and total expectation decomposition across parameter cells (`integral_eq_sum_mul_sfvCondExp`).
   - **Section 2.2**: The Kraichnan–Orszag three-mode ODE system (`koRhs`, Eqs. (3) and (6)), exact quadratic and bilinear conservation laws along differentiable trajectories (`deriv_koEnergy_eq_zero`, `deriv_koCross_eq_zero`), space-time-parameter finite volume integral balance (`ko_cell_time_integral_balance`, Eq. (5)), forward Euler and quadrature approximations (`quadCellProb`, `koQuadRhs`, Eqs. (7)–(9)), and the piecewise-constant SFV cell-mean evolution equation (`koSfvCellBalance`, `koSfvCellBalance_const_cell`, Eq. (10)).
   - **Section 2.3**: The hyperbolic Buckley–Leverett conservation law and fractional-flow flux (`buckleyLeverettFlux`, Eqs. (11)–(12)), denominator positivity, $[0, 1]$ bounds, derivative and monotonicity on $[0, 1]$ (`buckleyLeverettDenom_pos`, `buckleyLeverettFlux_nonneg`, `buckleyLeverettFlux_le_one`, `hasDerivAt_buckleyLeverettFlux`, `buckleyLeverettFlux_monoOn_Icc`), Riemann initial data (`riemannInitialData`, Eq. (13)), cell flux integral balance (`bl_spatial_cell_flux_integral`, Eq. (14)), continuous-parameter forward Euler and RK4 SFV schemes (`sfvContinuousSpatialOp`, `sfvContinuousEulerBalance`, `sfvContinuousRk4Step`, Eqs. (15)–(16)), quadrature numerical fluxes (`sfvQuadFlux`, Eqs. (17)–(18)), discrete forward Euler scheme and telescoping mass conservation (`sfvDiscreteSpatialOp`, `sfvDiscreteEulerBalance`, `sfvDiscreteEuler_mass_conservation`, Eq. (19)), and discrete four-stage RK4 update (`sfvDiscreteRk4Step`, `sfvDiscreteRk4Step_eq_stages`, Eqs. (20)–(21)) built on `PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour`.
2. **Section 3 — SFV with Clustering in the Parameter Space (`Papers/arxiv_2510_12109/Schemes.lean`)**:
   - Monte Carlo cluster probability and discrete evolution reductions for the Kraichnan–Orszag and Buckley–Leverett schemes (`quadCellProb_mcCluster`, `koSfvCellBalance_mcCluster_iff`, `sfvQuadFlux_mcCluster`, Eqs. (22)–(23)).
   - Parameter-space $K$-means clustering objective (`sfvKMeansObjective`), nearest-centroid Voronoi assignment (`sfvKMeans_voronoi_le`), empirical centroid update (`sfvKMeans_centroid_le`), and one-step Lloyd WCSS descent (`sfvKMeans_lloydStep_le`) built on `PaperLib.Statistics.Clustering.KMeans`.
3. **Sections 4 & 4.1 — Moment Estimators and $L_\infty$-Norm Error Analysis (`Papers/arxiv_2510_12109/ErrorAnalysis.lean`)**:
   - Exact expectation and variance (`exactMean`, `exactVar`), exact and empirical cluster probability weights (`exactClusterWeight`, `empiricalClusterWeight`, `empiricalClusterWeight_eq_indicator_avg`), cluster-piecewise approximations (`piecewiseClusterFn`, `exactMean_piecewiseClusterFn`, `exactSecondMoment_piecewiseClusterFn`), semi-discrete expectation and variance (`semiDiscreteMean`, `semiDiscreteVar`), and SFV-Cluster empirical expectation and variance (`sfvClusterMean`, `sfvClusterVar`).
   - Cluster indicator zero-order moment estimator (`indicatorSampleMean`) and second-order sample variance estimator (`indicatorSampleVar`), indicator sample-sum identity (`indicatorSampleVar_eq_sum_sq`), closed-form identity $s_k^2 = \frac{(N - m_k) m_k}{N(N - 1)}$ (`indicatorSampleVar_eq`), exact $\mathrm{Binomial}(N, \alpha_k)$ unbiasedness (`indicatorSampleVar_unbiased`, `indicatorSampleVar_binomial_expectation`), strict monotonicity for $m_k < N / 2$ (`indicatorSampleVar_strictMono_below_half`), and the pigeonhole cluster sample-size lower bound (`exists_cluster_card_ge_div`).
   - Pointwise and uniform $L^\infty(D)$ expectation and variance error decompositions and **Theorem 4.1** (`sfvCluster_linfty_error_estimates`, `sfvCluster_linfty_error_iSup`, `manuscript.tex:405-415`) with $\sigma = \max_{k \in C} \sigma_k$, together with a non-constant, positive-variance intended-domain non-vacuity witness (`exists_sfvCluster_linfty_error_witness`).
4. **Section 4.2 — $L_1$-Norm Error Analysis (`Papers/arxiv_2510_12109/L1ErrorAnalysis.lean`)**:
   - Three-term $L^1(D)$ expectation and variance error decompositions (`l1_exactMean_sub_sfvClusterMean_decomp`, `l1_exactVar_sub_sfvClusterVar_decomp`), parameter-discretization estimate (`l1_exactMean_sub_paramDiscretized_le`), Fubini/Tonelli physical-discretization estimate (`l1_paramDiscretized_sub_semiDiscrete_le`), empirical cluster-weight $L^1$ estimates (`l1_semiDiscrete_sub_sfvClusterMean_le`, `l1_semiDiscreteSecondMoment_sub_sfvCluster_le`), Fubini/Tonelli second-moment estimate (`l1_exactSecondMoment_sub_semiDiscrete_le`), and squared-expectation estimate (`l1_sq_exactMean_sub_sq_sfvClusterMean_le`).
   - **Theorem 4.2** (`sfvCluster_l1_error_estimates`, `manuscript.tex:485-494`) proved end-to-end from the paper's $L^1$ discretization and Monte Carlo cluster-weight assumptions, together with a non-constant, positive-variance intended-domain non-vacuity witness (`exists_sfvCluster_l1_error_witness`).
5. **Section 5 — Benchmark Test Cases (`Papers/arxiv_2510_12109/Schemes.lean`)**:
   - Analytical definitions of the 1D Kraichnan–Orszag initial data (`ko1DInit`, Eq. (24)), the 2D Kraichnan–Orszag discontinuous density (`ko2DPdf`, Eq. (25)) with nonnegativity (`ko2DPdf_nonneg`), jump discontinuity $10 / 11$ at $y_1 = 0$ (`ko2DPdf_jump_right_sub_left`), and exact unit normalization on $[-1, 1]$ with $M = 11$ (`intervalIntegral_ko2DPdf_eq_one`, `intervalIntegral_ko2DPdf_full_eq_one`), the 2D initial data (`ko2DInit`, Eq. (26)), and the 5D piecewise Buckley–Leverett random parameter (`MemBl5DSupport`, `bl5DAlpha`, `bl5DAlpha_nonneg`, `bl5DAlpha_pos`). Empirical convergence plots (Figures 1–9) and Table 1 report numerical simulation outputs.

## Module Layout

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2510_12109.lean` | Top-level umbrella module re-exporting all formalization modules |
| `Papers/arxiv_2510_12109/Schemes.lean` | Sections 2, 3, and 5: SFV and SFV-cluster schemes, parameter-space $K$-means clustering, and benchmark test cases |
| `Papers/arxiv_2510_12109/ErrorAnalysis.lean` | Sections 4 and 4.1: Moment estimators, cluster-piecewise bridges, $L_\infty$-norm error estimates (Theorem 4.1), and non-vacuity witness |
| `Papers/arxiv_2510_12109/L1ErrorAnalysis.lean` | Section 4.2: Fubini-based $L_1$-norm error estimates (Theorem 4.2) and non-vacuity witness |
| `## Formalization Notes` | Formalization notes log (`None.`) |
