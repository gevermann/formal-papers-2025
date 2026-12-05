# Learning and Leveraging Anisotropy Parameters in ANOVA Approximation (`arXiv:2511.00251`)

Lean 4 formalization of Felix Bartel and Pascal Schröter, *Learning and Leveraging Anisotropy Parameters in ANOVA Approximation*, `arXiv:2511.00251v1` (2025; published in *Journal of Fourier Analysis and Applications*, 2026, DOI `10.1007/s00041-026-10256-0`).

## Source & Attribution

- **Title**: *Learning and Leveraging Anisotropy Parameters in ANOVA Approximation*
- **Author(s)**: Felix Bartel, Pascal Schröter
- **Copyright**: Copyright © 2025–2026 Felix Bartel, Pascal Schröter (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.00251 (`arXiv:2511.00251v1`, 2025 preprint formalized here); published version: DOI https://doi.org/10.1007/s00041-026-10256-0 (*Journal of Fourier Analysis and Applications*, 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, lemma, definition, and algorithm in Sections 2–5 of `arXiv:2511.00251v1` is formalized and proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) in the namespace `Papers.arxiv_2511_00251`:

- **Section 2 (Preliminaries)**: Integral coordinate projections `integralProj`, recursive ANOVA components `anovaTerm`, `L²(𝕋ᵈ)` ANOVA orthogonality and completeness (`sum_anovaTermL2`, `inner_anovaTermL2_eq_zero`, `anovaTerm_mFourier`), least-squares normal-equation optimality (`lsqrResidualSq_le_of_isUnit`), ANOVA approximation error splitting (`anova_error_splitting`, Lemma 2.1), Fourier characterization of anisotropic Sobolev spaces (`mem_anisotropicSobolevWeak_iff_fourier`, Lemma 2.2), mixed weak derivative regularity (`exists_mixed_weak_deriv_of_anisotropicSobolevWeak`), worst-case frequency-box projection error (`box_projection_sup_error`, Lemma 2.3), leave-one-out cross-validation `cvScore`, and fast cross-validation `fcvScore`.
- **Section 3 (Learning Anisotropy)**: Orthogonal subspace projection error bounds (`hilbert_orthogonal_split_error_bounds`, `torus_fourier_split_error_bounds`, Lemma 3.1), complex Fourier design matrix Loewner conditioning via realification and Matrix Chernoff (`fourier_gram_matrix_loewner_high_prob`) together with high-probability noise Fourier coefficient variance bounds (`noise_fourier_coeff_expected_sq_high_prob`, Lemma 3.2, proving the `2σ²/(3n)` to `2σ²/n` variance sandwich on an event of probability at least `1 - 2 exp(-t)`), weighted log-log linear least-squares smoothness estimation (`weighted_log_log_fit_error_bounds`, Theorem 3.3), and the smoothness-learning algorithm `algoLearnSmoothness`.
- **Section 4 (Using Anisotropy)**: Existence, uniqueness, and strict monotonicity of the Lagrange multiplier budget equation (`existsUnique_optBandwidthLambda`), and global convexity-based optimality of the anisotropic bandwidth formula (`optimalBandwidth_feasible_and_global_min`, Lemma 4.1).
- **Section 5 (Analytical Benchmark Models)**: The `d = 2`, `(s₁, s₂) = (1, 3)` convergence rate comparison (`anisotropic_box_vs_cube_d2_example`), the decibel signal-to-noise ratio `snrDb`, exact `L²([0, 1])` moments and normalization of the Bernoulli polynomial benchmark (`bernoulliPoly_integrals`), strict positivity and algebraic inverse identity `a(x) f(x) = 1` (`algInvCoeff_pos_and_mul_eq_one`), and a concrete non-degenerate joint domain instantiation (`joint_pipeline_nonvacuity_witness`).

## Formalization Notes

- **Orthogonality in Lemma 3.1 (`hilbert_orthogonal_split_error_bounds`)**: The abstract Hilbert-space version generalizes Lemma 3.1 to any complex inner product space with closed subspaces admitting orthogonal projections, making explicit the orthogonality hypothesis `V₁ ⊥ V₂` that is implicit in the paper's `L²` orthogonal direct sum notation `V₁ ⊕ V₂`. The specialization to nested torus Fourier subspaces (`torus_fourier_split_error_bounds_of_mem`) discharges orthogonality automatically with no additional hypotheses.
- **Boundary non-degeneracy in Lemma 4.1 (`existsUnique_optBandwidthLambda`, `optimalBandwidth_feasible_and_global_min`)**: To ensure the budget constraint and fixed-bandwidth factor `B_u` are well-defined and non-degenerate, the formalization makes explicit the hypotheses `1 < m`, `U.Nonempty`, `(J u).Nonempty`, `J u ⊆ u`, and `1 < mFixed u j` (tightening the paper's literal `m_{u,j} > 0` to `m_{u,j} > 1`, which avoids `m_{u,j} - 1 ≤ 0` and division by zero in `B_u`). Global optimality of the closed-form bandwidth allocation is established via tangent-line convexity rather than KKT stationarity alone.

## Module Map

- [`Papers/arxiv_2511_00251.lean`](Papers/arxiv_2511_00251/): Root umbrella importing all submodules.
- [`Papers/arxiv_2511_00251/Defs.lean`](Papers/arxiv_2511_00251/Defs.lean): Torus `Torus d = UnitAddTorus (Fin d)`, `L2Torus d`, frequency boxes (`boxFreqSet`, `anovaBoxFreqSet`, `anovaFreqUnion`, `maskedFreqSet`), orthogonal Fourier projections `fourierProj`, integral projections `integralProj`, recursive `anovaTerm`, least-squares estimator `lsqrAnovaApprox`, `cvScore`, `fcvScore`, anisotropic Sobolev spaces `InAnisotropicSobolevFourier` and `InAnisotropicSobolevWeak`, `weightedLogLogFit`, `algoLearnSmoothness`, and optimal bandwidth objectives/constraints.
- [`Papers/arxiv_2511_00251/AnovaSobolev.lean`](Papers/arxiv_2511_00251/AnovaSobolev.lean): Section 2 proofs (`anova_error_splitting`, `mem_anisotropicSobolevWeak_iff_fourier`, `exists_mixed_weak_deriv_of_anisotropicSobolevWeak`, `box_projection_sup_error`, `anova_truncation_error_le`).
- [`Papers/arxiv_2511_00251/NoiseConcentration.lean`](Papers/arxiv_2511_00251/NoiseConcentration.lean): Section 3 (Part 1) proofs (`hilbert_orthogonal_split_error_bounds`, `torus_fourier_split_error_bounds`, `gram_inv_diag_bounds`, `noise_fourier_coeff_expected_sq_eq`, `fourier_gram_matrix_loewner_high_prob`, `noise_fourier_coeff_expected_sq_high_prob`).
- [`Papers/arxiv_2511_00251/RateLearning.lean`](Papers/arxiv_2511_00251/RateLearning.lean): Section 3 (Part 2) proofs (`sum_harmonicWeight_eq_one`, `harmonicLogVar_pos`, `weightedLogLogFit_minimizes`, `sum_log_div_le_integral_bound`, `integral_bound_le_sum_log_sq_div`, `weighted_log_log_fit_error_bounds`).
- [`Papers/arxiv_2511_00251/BandwidthOpt.lean`](Papers/arxiv_2511_00251/BandwidthOpt.lean): Section 4 and Section 5 proofs (`existsUnique_optBandwidthLambda`, `optimalBandwidth_feasible_and_global_min`, `anisotropic_box_vs_cube_d2_example`, `bernoulliPoly_integrals`, `algInvCoeff_pos_and_mul_eq_one`, `joint_pipeline_nonvacuity_witness`).
