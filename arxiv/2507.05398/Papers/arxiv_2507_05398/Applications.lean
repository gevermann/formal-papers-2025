module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: M. H. M. Rashid, "Certain Upper Bounds on
the A-Numerical Radius of Operators in Semi-Hilbertian Spaces and Their Applications",
arXiv:2507.05398 (v1), https://arxiv.org/abs/2507.05398v1. Original paper copyright (c) 2025
M. H. M. Rashid, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See Papers/arxiv_2507_05398/README.md.
-/

public import Papers.arxiv_2507_05398.QuantumApplications
public import Papers.arxiv_2507_05398.ReactionDiffusion
public import Papers.arxiv_2507_05398.SturmLiouville

/-!
# Applications of Semi-Hilbertian $A$-Numerical Radius Bounds (Section 5)

Umbrella module for Section 5 of M. H. M. Rashid, *Certain Upper Bounds on the $A$-Numerical
Radius of Operators in Semi-Hilbertian Spaces and Their Applications* (`arXiv:2507.05398v1`,
`MOHD-2.tex`, lines 816–995), re-exporting all definitions, theorems, and concrete witnesses from:

* `Papers.arxiv_2507_05398.SturmLiouville` (Subsection 5.1: discretized Sturm–Liouville
  operators, diagonal weights, orthonormal sine eigenbasis, exact `A`-numerical radius of the
  discrete Dirichlet Laplacian, and `k = 1` vs. `k = N` maximum-eigenvalue verification),
* `Papers.arxiv_2507_05398.ReactionDiffusion` (Subsection 5.2: exponential weight and
  linearized reaction multiplication operators on `MeasureTheory.Lp ℂ 2 μ`, bounded and
  unbounded `LinearPMap` stability bounds, exact `sSup` numerical radius on open-positive Borel
  spaces, and cubic witness on `Set.Ioo (0 : ℝ) 1`),
* `Papers.arxiv_2507_05398.QuantumApplications` (Subsection 5.3: Fock space creation,
  annihilation, number, and quadrature operators `a + a†`, zero Fock-state expectation values,
  and unbounded `N`-numerical radius superpositions; Subsection 5.4: two-qubit `σ_x ⊗ I` spin
  observable, XXZ+Zeeman Hamiltonian, positive-scalar scaling invariance, and exact high-temperature
  `ρ = (1 / 4) I` evaluation).

## Main declarations

All declarations live in `namespace Papers.arxiv_2507_05398`:
* Subsection 5.1: `gridStep`, `diagWeightCLM`, `discreteSturmLiouville`,
  `discreteDirichletLaplacian`, `discreteLaplacianEigenvalue`, `discreteSineMode`,
  `discreteSineOrthonormalBasis`, `semiNumericalRadius_discreteDirichletLaplacian`,
  `semiNumericalRadius_discreteDirichletLaplacian_eq_add_cos`,
  `semiNumericalRadius_discreteDirichletLaplacian_two`,
  `semiNumericalRadius_discreteDirichletLaplacian_gt_paper_formula`,
  `semiNumericalRadius_pow_four_discreteSturmLiouville_le`.
* Subsection 5.2: `expNegWeightSymbol`, `expNegWeightCLM`, `reactionDerivSymbol`,
  `reactionDerivCLM`, `enormSemiNumericalRadius`, `enormSemiNumericalRadius_add_le`,
  `semiNumericalRadius_reactionDerivCLM_le_sSup`, `semiNumericalRadius_reactionDerivCLM_eq_sSup`,
  `semiNumericalRadius_linearizedReactionDiffusion_le`,
  `enormSemiNumericalRadius_linearizedReactionDiffusion_le`,
  `semiNumericalRadius_reactionDerivCLM_cubic_Ioo`,
  `exists_witness_linearizedReactionDiffusion_cubic_Ioo`.
* Subsection 5.3: `fockKet`, `fockDomain`, `fockBasis`, `annihilationOp`, `creationOp`,
  `numberOp`, `oscillatorPositionOp`, `numberOp_eq_creation_comp_annihilation`,
  `commutator_annihilation_creation`, `oscillator_fockKet_expectation_zero`,
  `oscillator_first_excited_ne_two`, `oscillatorTestState`,
  `oscillatorTestState_unit_numberNorm`, `oscillator_superposition_unbounded`,
  `oscillator_superposition_gt_two`.
* Subsection 5.4: `spinXFirstCLM`, `twoQubitHamiltonian`, `maxMixedDensity`,
  `semiNumericalRadius_pow_four_spinXFirst_le`, `deformedOpSeminorm_pos_smul_one`,
  `semiNumericalRadius_pos_smul_one`, `semiAdjoint_pos_smul_one`,
  `deformedOpSeminorm_maxMixedDensity_spinXFirst_gram`,
  `semiNumericalRadius_maxMixedDensity_spinXFirst_sq`,
  `semiNumericalRadius_maxMixedDensity_spinXFirst`,
  `not_semiNumericalRadius_maxMixedDensity_spinXFirst_le_paper`.
-/

public section
