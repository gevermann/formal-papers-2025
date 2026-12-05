# Formalization of *The mean value property (corrected version)* (`arXiv:2502.17471v1`)

## Source & Attribution

- **Title**: *The mean value property (corrected version)*
- **Author(s)**: Vilmos Totik
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2502.17471 (`arXiv:2502.17471v1`); arXiv math.HO (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of Vilmos Totik's paper *The mean value property (corrected version)* (`arXiv:2502.17471v1`, `meanvalue_c.tex`). All definitions, intermediate constructions, lemmas, propositions, and theorems are formalized inside `namespace Papers.arxiv_2502_17471` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization covers all mathematical problems and theorems in the paper:

1. **Discrete mean value property and maximum principles (Sections 1–2)**:
   - Global and finite-region discrete mean value properties on `ℤ × ℤ` (`HasDiscreteMeanValueAt`, `HasDiscreteMeanValueOn`, `HasDiscreteMeanValue`) and the `2 d`-neighbor discrete mean value property on `Fin d → ℤ` (`HasLatticeMeanValue`).
   - Unbounded non-constant discrete harmonic counterexample `coordProjFst` ($f(i,j) = i$).
   - Global discrete maximum and minimum principles (`discrete_max_principle`, `discrete_min_principle`; Theorem 1) and the cofinite-limit corollary (`constant_of_discreteMeanValue_tendsto_cofinite`).
   - Lattice regions and exterior 4-neighbor boundaries (`GridAdj`, `IsGridRegion`, `gridBoundary`), finite-region maximum and minimum principles (`finite_region_discrete_max_principle`, `finite_region_discrete_min_principle`; Theorem 2), boundary extrema bounds, and uniqueness for the discrete Dirichlet problem (`discrete_dirichlet_unique`).

2. **Random walks, iterative averaging, and Gambler's ruin (Sections 3–4)**:
   - The discrete Dirichlet iterative averaging operator `dirichletIterOp`, fixed-point characterization (`dirichletIterOp_eq_self_iff`), geometric convergence (`tendsto_iterate_dirichletIterOp`), and existence/uniqueness of solutions to the discrete Dirichlet problem (`exists_discrete_dirichlet_solution`).
   - Finite-horizon simple symmetric random walk exit expectations (`walkBoundaryExpectation`), equivalence with iterates of `dirichletIterOp`, and convergence to the unique discrete Dirichlet solution (`tendsto_walkBoundaryExpectation`).
   - One-dimensional discrete Dirichlet uniqueness and the gambler's ruin formula (`gamblers_ruin_general`, `gamblers_ruin_30_100`; Problem 5).

3. **Discrete Liouville theorems (Sections 1, 5, and 6)**:
   - Totik's extremal-difference proof of Problem 1: every bounded discrete harmonic function on `ℤ × ℤ` is constant (`problem1_bounded_discrete_harmonic_const`, `bdd_discrete_harmonic_const`).
   - Totik's extremal-ratio proof of Problem 2: Harnack growth bound `pos_discrete_harmonic_le_four_pow`, diagonal subsequence extraction `exists_extremal_pos_discrete_harmonic`, separation of variables `extremal_separation_of_vars`, constancy of positive concave integer sequences `const_of_pos_concave_int`, and global constancy of nonnegative discrete harmonic functions (`problem2_nonneg_discrete_harmonic_const`).
   - Higher-dimensional generalization on `Fin d → ℤ` (`1 ≤ d`): `nonneg_lattice_harmonic_const`.

4. **Continuous harmonic functions, Dirichlet problem, minimal surfaces, and Krein–Milman (Sections 7, 8, 9, and 11)**:
   - Continuous circle mean value property (`HasCircleMeanValueOn`, `HasUnitCircleMeanValue`), compatibility with `InnerProductSpace.HarmonicOnNhd` and real/imaginary parts of analytic functions.
   - Continuous maximum and minimum principles (`continuous_harmonic_max_principle`, `continuous_harmonic_min_principle`; Theorem 3) and the unit-circle minimum principle (`unit_circle_min_principle`).
   - Area-mean value property (`area_mean_value_of_circle_mean_value`), Paul Halmos's symmetric-difference proof of Liouville's theorem (`halmos_liouville_theorem`), and the Fundamental Theorem of Algebra (`fundamental_theorem_of_algebra_via_liouville`).
   - Uniqueness for the continuous Dirichlet problem on bounded open sets (`continuous_dirichlet_unique`), the punctured-disk non-extendability counterexample (`punctured_disk_dirichlet_no_extension`), and the harmonicity criterion for isothermal minimal surface parametrizations in `ℝ³` (`isothermal_minimal_iff_harmonic`, `isothermal_minimal_iff_harmonicOnNhd`).
   - Uniform convergence on the closure from uniform convergence on the boundary for harmonic functions (`uniform_dirichlet_limit_of_boundary_approx`).
   - Extreme point characterization via convex hulls (`mem_extremePoints_iff_of_convex`) and Krein–Milman invariance for shift-averaging compact convex function families (`const_of_shift_invariant_meanValue_compact_convex`).

5. **Unit-circle mean value property for positive and bounded functions (Section 10, Problems 3 and 4)**:
   - Disk-average smoothing `diskAverage`, preservation of `HasUnitCircleMeanValue`, and convergence as `δ → 0⁺` (`tendsto_diskAverage_nhdsWithin_zero`).
   - The iterated unit-circle convolution kernel `iteratedCircleKernel`, exact integral representation `eq_integral_ball_two_mul_iteratedCircleKernel`, and uniform Harnack and Lipschitz bounds (`harnack_diskAverage`, `lipschitz_diskAverage_on_closedBall`).
   - Compactness and symmetries of `normalizedDoubleSmoothedClosure` (`isCompact_normalizedDoubleSmoothedClosure`), extremal functional equations `h'(z + 1) = β h'(z)` and `h'(z + i) = γ h'(z)`, the symmetrization contradiction `extremalUnitGrowth_eq_one`, and solutions to Problems 4 and 3 (`problem4_pos_unit_circle_mean_value_const`, `problem4_nonneg_unit_circle_mean_value_const`, `problem3_bounded_unit_circle_mean_value_const`).

Expository historical remarks and heuristic motivation in the paper (such as Delsarte's two-radii remark in Section 7, the informal scaling heuristic from lattice random walks to Brownian motion in Section 9, and the general Choquet–Deny remark in Section 11) are treated as background commentary rather than standalone theorems.

## Module Map

| Module | Sections / Problems | Main Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2502.17471.lean` | Umbrella | Re-exports all modules below |
| `Papers/arxiv-2502.17471/DiscreteMeanValue.lean` | Sections 1–2, Theorems 1–2 | `HasDiscreteMeanValueAt`, `HasDiscreteMeanValueOn`, `HasDiscreteMeanValue`, `HasLatticeMeanValue`, `coordProjFst`, `GridAdj`, `IsGridRegion`, `gridBoundary`, `discrete_max_principle`, `discrete_min_principle`, `constant_of_discreteMeanValue_tendsto_cofinite`, `finite_region_discrete_max_principle`, `finite_region_discrete_min_principle`, `discrete_dirichlet_unique` |
| `Papers/arxiv-2502.17471/RandomWalkDirichlet.lean` | Sections 3–4, Problem 5 | `dirichletIterOp`, `initialFill`, `dirichletIterOp_eq_self_iff`, `tendsto_iterate_dirichletIterOp`, `exists_discrete_dirichlet_solution`, `walkBoundaryExpectation`, `walkBoundaryExpectation_eq_iterate`, `tendsto_walkBoundaryExpectation`, `HasDiscreteMeanValue1D`, `gamblers_ruin_general`, `gamblers_ruin_30_100` |
| `Papers/arxiv-2502.17471/DiscreteLiouville.lean` | Sections 1, 5–6, Problems 1–2 | `IsBoundedDiscreteHarmonic`, `exists_extremal_bounded_discrete_harmonic`, `problem1_bounded_discrete_harmonic_const`, `bdd_discrete_harmonic_const`, `IsNormalizedPosDiscreteHarmonic`, `pos_discrete_harmonic_le_four_pow`, `exists_extremal_pos_discrete_harmonic`, `const_of_pos_concave_int`, `problem2_nonneg_discrete_harmonic_const`, `nonneg_lattice_harmonic_const` |
| `Papers/arxiv-2502.17471/ContinuousHarmonic.lean` | Sections 7–9, 11, Theorem 3 | `HasCircleMeanValueOn`, `HasUnitCircleMeanValue`, `continuous_harmonic_max_principle`, `continuous_harmonic_min_principle`, `unit_circle_min_principle`, `area_mean_value_of_circle_mean_value`, `halmos_liouville_theorem`, `fundamental_theorem_of_algebra_via_liouville`, `continuous_dirichlet_unique`, `punctured_disk_dirichlet_no_extension`, `IsIsothermalOn`, `isothermal_minimal_iff_harmonic`, `isothermal_minimal_iff_harmonicOnNhd`, `uniform_dirichlet_limit_of_boundary_approx`, `mem_extremePoints_iff_of_convex`, `const_of_shift_invariant_meanValue_compact_convex` |
| `Papers/arxiv-2502.17471/DiskSmoothing.lean` | Section 10 (smoothing & Harnack) | `diskAverage`, `HasUnitCircleMeanValue.diskAverage`, `tendsto_diskAverage_nhdsWithin_zero`, `iteratedCircleKernel`, `eq_integral_ball_two_mul_iteratedCircleKernel`, `exists_pos_le_iteratedCircleKernel_annulus`, `diskAverage_shift_unit_le`, `harnack_diskAverage`, `lipschitz_diskAverage_on_closedBall` |
| `Papers/arxiv-2502.17471/PositiveCircleMeanValue.lean` | Section 10, Problems 3–4 | `doubleSmoothedFamily`, `normalizedDoubleSmoothedClosure`, `isCompact_normalizedDoubleSmoothedClosure`, `extremalUnitGrowth`, `extremalUnitGrowth_eq_one`, `problem4_pos_unit_circle_mean_value_const`, `problem4_nonneg_unit_circle_mean_value_const`, `problem3_bounded_unit_circle_mean_value_const` |
