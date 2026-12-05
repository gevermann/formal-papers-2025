# Formalization of *On Quantum Perceptron Learning via Quantum Search* (`arXiv:2503.17308`)

## Source & Attribution

- **Title**: *On Quantum Perceptron Learning via Quantum Search*
- **Author(s)**: Xiaoyu Sun, Mathieu Roget, Giuseppe Di Molfetta, Hachem Kadri
- **Copyright**: Copyright © 2025 Xiaoyu Sun, Mathieu Roget, Giuseppe Di Molfetta, Hachem Kadri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.17308 (`arXiv:2503.17308`); DOI: https://doi.org/10.1007/s42484-026-00406-4
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all mathematical definitions, lemmas, theorems, equations, hard-dataset constructions, and algorithmic correctness/termination bounds from Xiaoyu Sun, Mathieu Roget, Giuseppe Di Molfetta, and Hachem Kadri, *On Quantum Perceptron Learning via Quantum Search* (`arXiv:2503.17308`).

All declarations live in `namespace Papers.arxiv_2503_17308`, exported through `Papers/arxiv_2503_17308.lean`, and reuse canonical upstream libraries directly:
- **`Mathlib`**: `EuclideanSpace`, `InnerProductGeometry.angle`, `ProbabilityTheory.stdGaussian`, `ProbabilityTheory.beta`, `EuclideanSpace.volume_closedBall`, and Bochner/interval integration.
- **`TauCeti`**: `TauCeti.regularizedIncompleteBeta`, `TauCeti.pi_withDensity`, and beta-integrability lemmas.
- **`CslibFrontier`**: `Cslib.Quantum.{phaseOracle, run, regProb, measureProb, ket, grover, grover_success, run_grover_of_weight}`, `Cslib.MachineLearning.OnlineLearning.MistakeBound.{perceptron, mistakes_perceptron_le}`, and `Matrix.{ellipsoid, centralCutDir, centralCutCenter, centralCutShape, ellipsoid_inter_halfspace_subset, det_centralCutShape, volume_ellipsoid}`.

## Modules

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2503_17308/Defs.lean` | Normalized datasets (`PerceptronDataset`), `sgn`, Boolean misclassification queries (Eqn. (1)), `versionSpace`, `boundedVersionSpace`, `IsMarginSeparator`, `angularCone`, `hypersphericalSector`, `IsPositiveCone`. |
| `Papers/arxiv_2503_17308/SphericalSector.lean` | Spherical triangle inequality, Gaussian cone-measure isotropy (`stdGaussian_cone_eq_volume_ratio`), and Lemma 2 (`lemma_2`, `lemma_2_volume`, boundary checks at $\gamma \in \{0, 1\}$). |
| `Papers/arxiv_2503_17308/IncompleteBetaBounds.lean` | Non-asymptotic and asymptotic bounds for $\frac{1}{2} I_{\gamma^2}((D - 1)/2, 1/2)$ and $B((D - 1)/2, 1/2)$ (Eqns. (4)–(5)). |
| `Papers/arxiv_2503_17308/VersionSpace.lean` | Lemma 1 (`lemma_1`, `hypersphericalSector_subset_boundedVersionSpace`), Kapoor et al. critique (`margin_point_inner_lt_two_mul_gamma`, `exists_notMem_versionSpace_of_margin_strip`), Theorem 1 (`theorem_1`, fixed- and high-dimensional asymptotics), Monte-Carlo failure bound (`monte_carlo_failure_le`), and Figure 1 hard dataset (`mohriHardDataset`, `mohriHardDataset_separable`, `mohriHardDataset_margin_le`). |
| `Papers/arxiv_2503_17308/WeakOnline.lean` | Quantum misclassification and version-space oracles (Eqns. (2)–(3)), Grover search guarantees (single and unknown-count), Novikoff mistake bound bridge, weak online union bound, sharper central-cut volume contraction `< exp(-1/(2D))`, Algorithm 1 termination (`algorithm_1_ellipsoid_termination`), Eqn. (6) cutting-plane membership oracle, and Algorithm 2 termination (`algorithm_2_cutting_plane_termination`). |
| `Papers/arxiv_2503_17308/QuantumWalk.lean` | Finite reversible Markov chains, quantum update unitaries (Eqn. (7)) and existence, Szegedy quantum walk stationary state & discriminant spectral lift with quadratic phase-gap bound `Δ(P) ≥ 2√δ(P)`, discretized uniform sample overlap, Grover $\pi/3$ fixed-point amplitude amplification, explicit Wocjan–Abeyesinghe chaining (`wocjanChainingState`, `wocjan_abeyesinghe_chaining`), exact $R_{t+1}$ and approximate $\tilde R_t$ error bound, total variation distance bound, and swap-test acceptance probability (Section 5, Algorithm 3). |
| `Papers/arxiv_2503_17308/Witnesses.lean` | Concrete, unconditional, non-degenerate intended-domain joint-hypothesis witnesses for Sections 3, 4, and 5. |

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2503_17308.*`) | Module | Status | Fidelity / Notes | Axioms |
| --- | --- | --- | --- | --- | --- |
| Sec. 2.1, `sgn`, `PerceptronDataset`, $\mathcal{VS}$, margin $\gamma$ (`L65–70`) | `sgn`, `PerceptronDataset`, `versionSpace`, `boundedVersionSpace`, `IsMarginSeparator`, `IsMaximalMarginSeparator` | `Defs.lean` | Proved | Exact 1:1 on `EuclideanSpace ℝ (Fin D)` | Standard Lean axioms |
| Eqn. (1), Boolean query $f_{\mathbf{w}}(\mathbf{x}_i, y_i)$ (`L76–79`) | `misclassified`, `misclassified_eq_true_iff`, `misclassified_eq_false_iff` | `Defs.lean` | Proved | Exact 1:1 | Standard Lean axioms |
| Eqn. (2), Online quantum oracle $F_{\mathbf{w}}$ (`L81–87`) | `misclassificationOracle`, `misclassificationOracle_ket`, `misclassificationBitOracle`, `misclassificationBitOracle_phase_kickback` | `WeakOnline.lean` | Proved | Built on `Cslib.Quantum.phaseOracle` + phase-kickback equivalence | Standard Lean axioms |
| Eqn. (3), Version-space oracle $G_{\mathcal{S}}$ (`L90–92`) | `versionSpaceIndicator`, `versionSpaceIndicator_eq_not_any`, `versionSpaceOracle`, `versionSpaceOracle_ket_mem` | `WeakOnline.lean` | Proved | Built on `Cslib.Quantum.phaseOracle` | Standard Lean axioms |
| Sec. 2.2 / 4.1, Grover search & Novikoff online perceptron (`L73, 204, 220`) | `grover_unique_misclassified`, `grover_multi_misclassified_prob`, `grover_multi_misclassified_avg_ge_quarter`, `classical_online_perceptron_mistake_bound` | `WeakOnline.lean` | Proved | Reuses `Cslib.Quantum.{grover_success, run_grover_of_weight}` and `Cslib...mistakes_perceptron_le`; proves unknown-count average `≥ 1/4` | Standard Lean axioms |
| Sec. 3.1, Kapoor et al. critique (`L99–103`) | `margin_point_inner_lt_two_mul_gamma`, `exists_notMem_versionSpace_of_margin_strip` | `VersionSpace.lean` | Proved | Exact bound `< 2γ` for `γ ∈ (0, 1)`, intermediate `< cos(π/2 - 2 arcsin γ)` for `γ ≤ 1/√2`, and non-degenerate converse counterexample in every `D ≥ 2` | Standard Lean axioms |
| **Lemma 1** (`\label{lemma_1}`, `L105–117`) | `lemma_1`, `hypersphericalSector_subset_boundedVersionSpace` | `VersionSpace.lean` | Proved | Exact 1:1 (`angularCone u γ ⊆ versionSpace ds`) | Standard Lean axioms |
| **Lemma 2** (`\label{lemma_2}`, `L118–130`) | `lemma_2`, `lemma_2_volume`, `lemma_2_zero`, `lemma_2_one`, `stdGaussian_cone_eq_volume_ratio` | `SphericalSector.lean` | Proved | Exact 1:1 via Fubini slicing & `TauCeti.regularizedIncompleteBeta` | Standard Lean axioms |
| Eqns. (4)–(5), incomplete beta & Stirling asymptotics (`L132–152`) | `half_regularizedIncompleteBeta_ge_div_pi`, `half_regularizedIncompleteBeta_isEquivalent_zero`, `beta_half_isEquivalent_atTop`, `half_regularizedIncompleteBeta_ge_div_two_sqrt_pi`, `half_regularizedIncompleteBeta_isEquivalent_joint` | `IncompleteBetaBounds.lean` | Proved | Both exact non-asymptotic bounds and exact `~` asymptotics | Standard Lean axioms |
| **Theorem 1** (`\label{theorem_1}`, `L154–169`) | `theorem_1`, `theorem_1_volume_eq`, `theorem_1_ge_incompleteBeta`, `theorem_1_isBigO_fixed_dim`, `theorem_1_isBigO_joint_dim` | `VersionSpace.lean` | Proved | Exact volume identity, sharp `γ^(D-1)` & paper `γ^D` bounds, and `=O` formulations | Standard Lean axioms |
| Sec. 3, Monte-Carlo failure bound (`L172–175`) | `one_sub_pow_le_exp_neg_mul`, `monte_carlo_failure_le` | `VersionSpace.lean` | Proved | Exact `(1 - p)^K ≤ exp(-p K) ≤ δ` for `K ≥ ⌈(1/p) ln(1/δ)⌉` | Standard Lean axioms |
| **Figure 1** hard dataset (`\label{fig1}`, `L182`) | `mohriHardDataset`, `mohriHardDataset_separable`, `mohriHardDataset_margin_le` | `VersionSpace.lean` | Proved | Exact normalized Mohri construction with `γ ≤ 1/2^(D-1) ≤ √(1/2^(D-1))` | Standard Lean axioms |
| Sec. 4.1, Weak online repetition & union bound (`L204, 218, 259, 343`) | `weakOnline_trial_failure_le`, `weakOnline_union_bound` | `WeakOnline.lean` | Proved | Exact `(3/4)^m ≤ δ` and `r * (3/4)^m ≤ ε` | Standard Lean axioms |
| **Algorithm 1**, Online Quantum Ellipsoid (`\label{Algo1}`, `L206–229`) | `ellipsoidStep`, `ellipsoidStep_eq_centralCut`, `volume_ellipsoid_centralCut_lt_exp_neg_inv_two_D`, `ellipsoidTrace_invariant`, `ellipsoid_stop_exp_lt`, `algorithm_1_ellipsoid_termination` | `WeakOnline.lean` | Proved | Reuses `CslibFrontier` `Matrix.ellipsoid`, proves sharper `< exp(-1/(2D))` contraction and exact stopping bound `r = ⌈2 D² ln(D/γ)⌉` | Standard Lean axioms |
| Eqn. (6) & **Algorithm 2**, Online Quantum Cutting Plane (`\label{Algo2}`, `L231–273`) | `cuttingPlaneBody`, `cuttingPlaneOracle`, `cuttingPlaneOracle_eq_false_iff`, `boundedVersionSpace_subset_cuttingPlaneBody`, `cuttingPlane_stop_pow_lt`, `algorithm_2_cutting_plane_termination` | `WeakOnline.lean` | Proved | Exact Eqn. (6) equivalence and stopping bound `r = ⌈D log_{3/2}(D/γ)⌉` | Standard Lean axioms |
| Sec. 5.1 & Eqn. (7), Szegedy quantum walk & phase gap (`L279–288`) | `ReversibleMarkovChain`, `IsQuantumUpdate`, `exists_quantumUpdate`, `szegedyWalk`, `szegedyWalk_stationaryState`, `szegedyWalk_eigenvector_of_discriminant`, `szegedy_phase_gap_ge` | `QuantumWalk.lean` | Proved | Eigenvalue `1` on `|π⟩`, discriminant lift `e^{±2i arccos λ}`, and `Δ(P) ≥ 2√(2δ) ≥ 2√δ` | Standard Lean axioms |
| Sec. 5.2 & **Algorithm 3**, uniform overlap, Grover $\pi/3$, Wocjan–Abeyesinghe chaining, $R_{t+1}$, $\tilde R_t$, TV distance, swap test (`L290–395`) | `uniformQuantumSample_overlap`, `groverPiThird_step_overlap`, `groverPiThirdIter_overlap`, `groverPiThirdQueryCount_eq`, `wocjanChainingState`, `wocjan_abeyesinghe_chaining`, `exactPhaseShiftFromOracle_apply`, `approxPhaseShift_error_le`, `tvDist_le_norm_sub`, `swapTest_prob_zero` | `QuantumWalk.lean` | Proved | Exact `1 - (1 - p)^{3^k}` with `3^k - 1` calls, explicit chained Grover $\pi/3$ circuit error `≤ ε₁`, exact `R_{t+1}`, `√ε₂` error bound for `R̃_t`, `D(φ, ψ) ≤ ‖φ - ψ‖`, and `(1 + |⟨φ|ψ⟩|²)/2` swap test | Standard Lean axioms |
| Non-degenerate joint-hypothesis witnesses | `witness_section3_nondegenerate`, `witness_weakOnline_nondegenerate`, `witness_quantumWalk_nondegenerate` | `Witnesses.lean` | Proved | Concrete non-trivial witnesses across Sections 3, 4, and 5 | Standard Lean axioms |

## Build & Verification

```bash
lake build
```
