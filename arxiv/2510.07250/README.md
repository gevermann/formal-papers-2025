# Efficient Reductions from a Gaussian Source (`arXiv:2510.07250`)

Lean 4 (`module` system) formalization of Mengqi Lou, Guy Bresler, and Ashwin Pananjady, *"Efficient reductions from a Gaussian source with applications to statistical-computational tradeoffs"*, `arXiv:2510.07250`.

## Source & Attribution

- **Title**: *Efficient reductions from a Gaussian source with applications to statistical-computational tradeoffs*
- **Author(s)**: Mengqi Lou, Guy Bresler, Ashwin Pananjady
- **Copyright**: Copyright © 2025 Mengqi Lou, Guy Bresler, Ashwin Pananjady (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.07250 (`arXiv:2510.07250`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **What is formalized under standard Lean axioms**:
  - Core Gaussian-source and target statistical models, Hermite orthonormal bridge to `TauCeti.hermiteFunction`, Faà di Bruno identities via `ordBellPoly`, optimal infinite-order signed kernel (`prop_optimal_signed_kernel`), Jordan normalization TV decomposition (`markov_deficiency_le`, `lemma_tv_deficiency_decompose`), and finite-horizon rejection-sampling Markov kernel bounds (`probTvDist_bind_rejKernel_le_exp`).
  - General non-Gaussian location target reduction (Theorem 1(a)–(b): `thm_non_gaussian_part1`, `thm_non_gaussian_part2`), globally analytic log-densities (`cor_bounded_psi`, Student's $t$ with $\nu \ge 1$, hyperbolic secant, and logistic distributions in `ex_nongaussian`), and even generalized normal targets (`cor_generalized_normal`).
  - Nonlinear-mean Gaussian target reduction (Theorem 2(a)–(b): `thm_gaussian_mean_nonlinear_part1`, `thm_gaussian_mean_nonlinear_part2`), the quadratic plug-in TV lower bound (Appendix B: `lem_plugin_bad`, `pluginQuad_tau_sq_ge`), monomial and globally analytic link corollaries (`cor_monomial`, `cor_analytical`, `ex_nonlinear_links`), and linear combinations of links (`lemma_linear_combination`, `lemma_linear_combination_of_one_le`).
  - High-dimensional applications: BB20 discrete-spike asymmetric to continuous-spike symmetric Tensor PCA mode symmetrization and Haar orthogonal rotation (`lemma_reduction_tensor_BB20`), non-Gaussian Tensor PCA TV reduction and correlation-probability transfers (`thm_tensor_pca_gaussian_nongaussian`, `joint_tensor_pca_gaussian_nongaussian`, `thm_test_hardness_pca_gaussian_transfer`, `thm_test_hardness_pca_nongaussian_transfer`); even-link MSLR-to-GLM and sparse phase retrieval reductions and estimation-probability transfers (`thm_reduction_mslr_glm`, `remark_mslr_glm_high_prob`, `thm_hardness_glm_tv`, `thm_hardness_glm_transfer`, `cor_spr`); and the $\mathsf{SubMat}$-to-$\mathsf{PlantSubMat}$ matrix reduction (`thm_reduction_ros_bc`, `thm_reduction_ros_bc_pointwise`).
  - Constructive real-RAM straight-line randomized circuit model (`RealRAM.lean`: `RealOp`, `RealCircuit`, `RealCircuit.comp`, `RealCircuit.toKernel_comp`), exact Markov-kernel realizations and explicit polynomial real-RAM cost bounds for `piKernelFin` (`RealCircuit.replicate`), `rejKernel` (`rejCircuit`), `nonlinearReductionKernel` (`nonlinearReductionCircuit` via $O(N^3)$ Hermite + Bell-polynomial dynamic programming), the zero-oracle quadratic link and Section 3.3 submatrix reduction (`submatrixReductionCircuit`), the Section 3.2 MSLR-to-GLM and sparse phase retrieval reductions (`mslrToGlmReductionCircuit`, `sprReductionCircuit`, `cor_spr_realRAM`), and the Section 3.1 BB20 symmetrization and Haar $O(n)$ mode rotation (`tensorSymmRotateCircuit`), alongside 1-to-1 recalls of the Appendix A planted clique conjectures (`kBPCConjecture`, `kHPCConjecture` from `PaperLib.Computability.Complexity.PlantedClique`).
  - Compiling counterexamples on genuine carriers for all source statement and proof notes recorded below in `## Formalization Notes` (`Counterexamples.lean`).
- **Scope note on external complexity-theoretic bridges**:
  - The external Brennan–Bresler (COLT 2020) discrete multi-tape Turing-machine reductions from `PaperLib.Computability.kHPCConjecture` and `PaperLib.Computability.kBPCConjecture` to continuous Tensor PCA and MSLR (Propositions 3 and 4, restated from Brennan and Bresler 2020) are not axiomatized; all theorems in this package compile strictly under standard Lean axioms.

## Formalization Notes

During formalization of `arXiv:2510.07250`, the following compiled source statements required small adjustments or explicit hypotheses; every item below is witnessed by a compiling public counterexample theorem under standard Lean axioms in [`Counterexamples.lean`](Papers/arxiv_2510_07250/Counterexamples.lean) and paired with the corresponding sharpened theorem:

1. **Globally analytic location log-densities (`concrete-reduction.tex:254–257`, `proof-thm-1.tex:391`, `example:bounded-psi`)**:
   - The compiled text states the envelope constant as an equality $M(\psi, n, R) = 2 M$ rather than an upper bound $M(\psi, n, R) \le 2 M$, and leaves density integrability/normalization ($\int e^{-\psi} = 1$, $\int e^{-2\psi} < \infty$) implicit.
   - `erratum1_example_bounded_psi` proves on the logistic log-density `psiLogistic` at `n = 1, R = 2πe` that `M = 1` while `envBound psiLogistic 1 R ≤ 13/12 < 2 * M`. `erratum1b_example_bounded_psi_normalization` proves on `ψ ≡ 0 ∈ globallyAnalyticClass 1` that `M = 1` yet `e^{-ψ}` is not integrable. `cor_bounded_psi` states the upper bound `≤ 2 * M` with explicit density integrability and normalization hypotheses.
2. **Nonlinear Gaussian Faà di Bruno scaling (`proof-thm-2.tex:10, 18`, `lemma:aux-derivative-bound-nonlinear`)**:
   - Equation `(eq:derivative-gaussian-nonlinear)` writes `(f(x/τ) - y)/2` and `h_j(x)/2` instead of `1 / √2`, which matches the standard Gaussian exponent `-u^2 / 2` via `u = (f(x/τ) - y) / √2`.
   - `erratum2_aux_derivative_bound_nonlinear` evaluates `f = id` at `n = 1, τ = 1, x = 0, y = 2`, showing the `1/2` expression gives `(√(2π))⁻¹ e^{-1}` whereas the actual derivative is `2(√(2π))⁻¹ e^{-2}`. `linkDerivs_gaussian_eq` and `aux_derivative_bound_nonlinear` use the exact `1 / √2` scaling.
3. **Nonlinear positivity threshold (`proof-thm-2.tex:150`, `appendix.tex:280`, `lemma:positivity-nonlinear` (a))**:
   - The compiled proof states a threshold linear in `L_f(2N) ∨ 1`, whereas the derivative bound scales quadratically in `L_f(2N) ∨ 1` (and needs `τ ≥ 1`).
   - `erratum3_positivity_nonlinear` constructs `f θ = 5000 * θ` (`LinkAssumptions f 5000 1`) at `N = 1, x = 0, y = √τ` satisfying the linear threshold while `truncSignedKernel N 1 (nonlinearTargetDensity f τ) y x < 0`. `positivity_nonlinear_a` and `positivity_nonlinear_a_scaled` prove positivity under the quadratic threshold `(linkL f cTildeLink (2 * N) ⊔ 1) ^ 2`.
4. **Rejection-sampling envelope normalization (`proof-thm-2.tex:298, 310`, `parameters-rk-nonlinear`)**:
   - Setting `M = 2 √(2π)` and writing `2 √(2π) ∑_{k=0}^N 2^{-k} = M` understates the geometric sum by a factor of `2` for every `N ≥ 1`.
   - `erratum4_parameters_rk_nonlinear` verifies strict inequality for all `N ≥ 1`. `nonlinearTarget_envelope_bound` and `thm_gaussian_mean_nonlinear_part2` use the valid envelope `M = 4 √(2π)` (which preserves the exact `ε / 4` rejection error bound for `T = ⌈4 √(2π) log(4 / ε)⌉`).
5. **Linear combinations of links (`concrete-reduction.tex:442`, `appendix.tex:137`, `lemma:linear-combination`)**:
   - Setting `cTildeLink = (∑ |c_l|) * max_k cTilde_k` requires `1 ≤ ∑ |c_l|` (otherwise shrinking `|c_k|` shrinks `cTildeLink` and inflates `|f^{(j)}| / cTildeLink^j`), and the Jensen step in `appendix.tex:137` writes `(|c_k| / S)^n` in place of `|c_k| / S`.
   - `erratum5a_lemma_linear_combination` disproves the unguarded formula on `K = 1, g 0 = sin, c 0 = 1/10000`, and `erratum5b_appendix_jensen_step` disproves the intermediate step at `K = 2, n = 2, c = ![1, 1], a = ![1, 1]`. `lemma_linear_combination` uses `(max 1 (∑ |c_k|)) * max_k cTilde_k` and `lemma_linear_combination_of_one_le` covers `1 ≤ ∑ |c_k|`.
6. **Submatrix reduction uniform supremum (`applications.tex:286`, `thm:reduction-ROS-BC`)**:
   - Equation `(thm:reduction-ROS-BC)` writes an unconstrained `\sup_{μ ∈ ℝ}` for fixed `τ`, whereas condition `(condition-tau-ROS-BC)` (`applications.tex:282`) bounds `μ^2 / k^2` in terms of `τ^2`.
   - `erratum6_thm_reduction_ros_bc` shows that for every `1 ≤ k ≤ n`, `0 < δ < 1`, `0 < τ`, and `(N, T)`, sufficiently large `μ > 0` forces TV error strictly above `δ`. `thm_reduction_ros_bc` states the uniform supremum over `|μ| ≤ Mμ` with `Mμ^2 / k^2` in the `τ^2` condition, and `thm_reduction_ros_bc_pointwise` provides the pointwise bound.
7. **Monomial link boundary and domain constant (`concrete-reduction.tex:422`, `proof-thm-2.tex:451–454`, `example:monomial`)**:
   - At `B = 0`, `cTildeLink = 4e * B = 0` violates positivity `0 < cTildeLink`; also `4 * sup θ^2 ≤ τ^2` does not imply the `2√2 max 1 |θ| ≤ τ` (`8 θ^2 ≤ τ^2`) requirement of `assump:link` or the domain constant in `thm_gaussian_mean_nonlinear_part2`.
   - `erratum7_monomial_zero_and_four_sup` witnesses both points explicitly; `cor_monomial` assumes `1 ≤ B` and uses `constCThm2 = 60000` (with explicit logarithmic scale constants `C ≥ 1` where the source absorbs constants existentially).
8. **Globally analytic link threshold (`concrete-reduction.tex:462`, `proof-thm-2.tex:489–491`, `example:analytical`)**:
   - Writing `C R^2 log^2(C/ε) + 4 sup θ^2 ≤ τ^2` allows `τ → 0` as `R → 0+`, whereas the kernel truncation band `|x| ≤ τ` requires `τ` bounded below uniformly in `R`.
   - `erratum8_example_analytical` verifies on `f ≡ 0 ∈ globallyAnalyticClass R, Θ = {0}, ε = 1/2` that for every `C > 0`, sufficiently small `R > 0` lets `τ = 1/100` satisfy the `R^2 log^2` bound while incurring TV error `> 1/2` for all `N, T`. `cor_analytical` uses `C * (max R 1)^4 * log^4(C/ε) + constCThm2 * sup θ^2 ≤ τ^2`.

## Module Architecture

| Module | Paper Section | Key Declarations |
| :--- | :--- | :--- |
| [`Papers/arxiv_2510_07250.lean`](Papers/arxiv_2510_07250/) | All sections | Root export importing all 32 modules |
| [`Defs.lean`](Papers/arxiv_2510_07250/Defs.lean) | Sec. 1.3, Sec. 2.1–2.3 | `probTvDist`, `probTvDist_bind_le`, `physHermite`, `normHermite`, `gaussianSourceMeasure`, `locationTargetMeasure`, `nonlinearTargetMeasure`, `optimalSignedKernel`, `truncSignedKernel`, `truncMarkovKernel`, `rejKernel`, `LogDensityAssumptions`, `LinkAssumptions` |
| [`FaaDiBruno.lean`](Papers/arxiv_2510_07250/FaaDiBruno.lean) | Sec. 2.2–2.3, Sec. 5–6 | `ordBellPoly`, `partitionTuples`, `card_partitionTuples_le`, `ordBellPoly_le_sum_Icc_pow`, `iteratedDeriv_comp_eq_sum_bell` |
| [`OptimalKernel.lean`](Papers/arxiv_2510_07250/OptimalKernel.lean) | Sec. 2.1, Sec. 4 | `prop_optimal_signed_kernel`, `lemma_tv_deficiency_decompose`, `markov_deficiency_le`, `probTvDist_bind_rejKernel_le_exp` |
| [`AppendixPlugin.lean`](Papers/arxiv_2510_07250/AppendixPlugin.lean) | Appendix B | `pluginQuadKernel`, `lem_plugin_bad_at_zero`, `lem_plugin_bad`, `pluginQuad_tau_sq_ge` |
| [`LocationBounds.lean`](Papers/arxiv_2510_07250/LocationBounds.lean) | Sec. 2.2, Sec. 5, App. C.1 | `constCB`, `goodSet`, `truncErr`, `envBound`, `aux_px_qx_nongaussian`, `targetRegularity_locationTarget` |
| [`LocationHermite.lean`](Papers/arxiv_2510_07250/LocationHermite.lean) | Sec. 2.2, Sec. 5.1 | `integral_ibp_normHermite_rec`, `hermite_proj_locationTarget_le` |
| [`LocationTailBounds.lean`](Papers/arxiv_2510_07250/LocationTailBounds.lean) | Sec. 2.2, Sec. 5.1 | `ineq_numerical_nongaussian`, `hermite_series_locationTarget_prop`, `aux_pf_thm1_part1_a` |
| [`NonGaussianLocation.lean`](Papers/arxiv_2510_07250/NonGaussianLocation.lean) | Sec. 2.2, Sec. 5 | `jordanMass_locationTarget_bound`, `aux_pf_thm1_part1`, `thm_non_gaussian_part1`, `locationTarget_envelope_bound`, `thm_non_gaussian_part2` |
| [`GeneralizedNormalExample.lean`](Papers/arxiv_2510_07250/GeneralizedNormalExample.lean) | Sec. 2.2 (`example:generalized-normal`) | `psiGenNormal`, `logDensityAssumptions_genNormal`, `truncErr_genNormal_le`, `envBound_genNormal_le`, `cor_generalized_normal` |
| [`LocationExamples.lean`](Papers/arxiv_2510_07250/LocationExamples.lean) | Sec. 2.2 (`example:bounded-psi`, `examples:nongaussian`) | `cor_bounded_psi`, `psiStudentT`, `psiSech`, `psiLogistic`, `ex_nongaussian` |
| [`NonlinearDerivs.lean`](Papers/arxiv_2510_07250/NonlinearDerivs.lean) | Sec. 2.3, Sec. 6.1, App. C.3 | `constCLinkB`, `linkL`, `linkLTilde`, `linkDerivs_gaussian_eq`, `aux_derivative_bound_nonlinear` |
| [`NonlinearBounds.lean`](Papers/arxiv_2510_07250/NonlinearBounds.lean) | Sec. 6.1.2, App. C.4 | `positivity_nonlinear_a`, `positivity_nonlinear_a_scaled`, `positivity_nonlinear_b`, `positivity_nonlinear_c`, `targetRegularity_nonlinearTarget` |
| [`NonlinearHermite.lean`](Papers/arxiv_2510_07250/NonlinearHermite.lean) | Sec. 6.1.1 | `abs_physHermite_mul_exp_div_le`, `ibp_normHermite_rec`, `claim1_integrable` |
| [`NonlinearYoung.lean`](Papers/arxiv_2510_07250/NonlinearYoung.lean) | Sec. 6.1.1 | `abs_hermiteFunc_mul_integral_le_one`, `young_holder_link_integral` |
| [`NonlinearClaim2.lean`](Papers/arxiv_2510_07250/NonlinearClaim2.lean) | Sec. 6.1.1 | `hermite_proj_abs_integral_le` |
| [`NonlinearTailBounds.lean`](Papers/arxiv_2510_07250/NonlinearTailBounds.lean) | Sec. 6.1.2 | `jordanMass_nonlinearTarget_int_and_one`, `jordanMass_nonlinearTarget_case1`, `jordanMass_nonlinearTarget_case2` |
| [`NonlinearDeficiency.lean`](Papers/arxiv_2510_07250/NonlinearDeficiency.lean) | Sec. 6.1 | `aux_pf_thm2_part1_a`, `aux_pf_thm2_part1_b`, `aux_pf_thm2_part1_b_scaled` |
| [`NonlinearProposal.lean`](Papers/arxiv_2510_07250/NonlinearProposal.lean) | Sec. 6.2 | `constCThm2`, `nonlinearProposalKernel`, `nonlinearReductionKernel`, `nonlinearTarget_envelope_bound` |
| [`NonlinearMean.lean`](Papers/arxiv_2510_07250/NonlinearMean.lean) | Sec. 2.3, Sec. 6 | `thm_gaussian_mean_nonlinear_part1`, `probTvDist_nonlinearReductionKernel_le`, `thm_gaussian_mean_nonlinear_part2` |
| [`AnalyticLinkExamples.lean`](Papers/arxiv_2510_07250/AnalyticLinkExamples.lean) | Sec. 2.3 (`example:analytical`, `examples`) | `linkAssumptions_of_mem_globallyAnalyticClass`, `cor_analytical`, `ex_nonlinear_links` |
| [`NonlinearExamples.lean`](Papers/arxiv_2510_07250/NonlinearExamples.lean) | Sec. 2.3 (`example:monomial`, `lemma:linear-combination`) | `linkAssumptions_monomial`, `cor_monomial`, `lemma_linear_combination`, `lemma_linear_combination_of_one_le` |
| [`TensorOrbits.lean`](Papers/arxiv_2510_07250/TensorOrbits.lean) | Sec. 3.1 | `TensorOrbit`, `orbitVariance`, `asymmGaussianTensorMeasure`, `symmGaussianTensorMeasure`, `iIndepFun_symmGaussian_orbitReps`, `tensorPCAGaussianMeasure` |
| [`TensorSymm.lean`](Papers/arxiv_2510_07250/TensorSymm.lean) | Sec. 3.1, Sec. 7.1, App. C.5 | `orthogonalGroupProbMeasure`, `tensorModeAction`, `rotateSphere`, `bb20JointTensorPCAMeasure`, `contSymmJointTensorPCAMeasure`, `tensorBB20ReductionKernel`, `lemma_reduction_tensor_BB20_joint`, `lemma_reduction_tensor_BB20` |
| [`TensorPCA.lean`](Papers/arxiv_2510_07250/TensorPCA.lean) | Sec. 3.1, Sec. 7.1–7.3 | `nonGaussianSymmTensorNoiseMeasure`, `NoiseTensorPCAAssumptions`, `thm_tensor_pca_gaussian_nongaussian`, `joint_tensor_pca_gaussian_nongaussian`, `thm_test_hardness_pca_gaussian_transfer`, `thm_test_hardness_pca_nongaussian_transfer` |
| [`SubmatrixReduction.lean`](Papers/arxiv_2510_07250/SubmatrixReduction.lean) | Sec. 3.3, Sec. 7.6 | `sparseUnitVectors`, `sparseNonnegUnitVectors`, `submatrixModelMeasure`, `submatrixReductionKernel`, `thm_reduction_ros_bc`, `thm_reduction_ros_bc_pointwise` |
| [`SparseGLMLinks.lean`](Papers/arxiv_2510_07250/SparseGLMLinks.lean) | Sec. 3.2 | `EvenLinkAssumptions`, `probTvDist_nonlinearReductionKernel_of_evenLinkAssumptions`, `evenLinkAssumptions_monomial`, `evenLinkAssumptions_of_mem_globallyAnalyticClass`, `map_inner_stdGaussian`, `gaussianReal_abs_ge_le` |
| [`SparseGLM.lean`](Papers/arxiv_2510_07250/SparseGLM.lean) | Sec. 3.2, Sec. 7.4–7.5 | `mslrJointMeasure`, `mslrRademacherJointMeasure`, `sparseGLMJointMeasure`, `sparsePhaseRetrievalJointMeasure`, `mslrToGlmReductionKernel`, `thm_reduction_mslr_glm`, `remark_mslr_glm_high_prob`, `thm_hardness_glm_high_prob_log2`, `thm_hardness_glm_tv`, `thm_hardness_glm_transfer`, `cor_spr` |
| [`RealRAM.lean`](Papers/arxiv_2510_07250/RealRAM.lean) | Sec. 1.3, Sec. 2–3 | `RealOp`, `runOps`, `HaarTape`, `RealCircuit`, `RealCircuit.toKernel`, `RealCircuit.toScalarKernel`, `RealCircuit.comp`, `RealCircuit.cost_comp`, `RealCircuit.toKernel_comp` |
| [`KernelComplexity.lean`](Papers/arxiv_2510_07250/KernelComplexity.lean) | Sec. 2.1, Sec. 3 | `RealCircuit.const`, `RealCircuit.id`, `RealCircuit.fanOut`, `RealCircuit.absLePiecewise`, `RealCircuit.consParallel`, `RealCircuit.replicate`, `rejStepCircuit`, `rejCircuit`, `toScalarKernel_rejCircuit` |
| [`NonlinearCircuits.lean`](Papers/arxiv_2510_07250/NonlinearCircuits.lean) | Sec. 2.3, Sec. 3.3 | `nonlinearProposalCircuit`, `nonlinearProposalDensityCircuit`, `emitHermite`, `emitOrdBell`, `nonlinearTruncKernelCircuit`, `nonlinearReductionCircuit`, `quadDerivsCircuit`, `quadNonlinearReductionCircuit`, `submatrixReductionCircuit`, `toKernel_submatrixReductionCircuit` |
| [`Section3Reductions.lean`](Papers/arxiv_2510_07250/Section3Reductions.lean) | Sec. 3, App. A | `kBPCConjecture`, `kHPCConjecture`, `RealCircuit.replicateBlock`, `mslrPairCircuit`, `mslrToGlmReductionCircuit`, `sprReductionCircuit`, `cor_spr_realRAM`, `tensorSymmRotateCircuit`, `toKernel_tensorSymmRotateCircuit`, `realRAM_reductions_nonvacuous` |
| [`Counterexamples.lean`](Papers/arxiv_2510_07250/Counterexamples.lean) | Formalization Notes | `erratum1_example_bounded_psi`, `erratum1b_example_bounded_psi_normalization`, `erratum2_aux_derivative_bound_nonlinear`, `erratum3_positivity_nonlinear`, `erratum4_parameters_rk_nonlinear`, `erratum5a_lemma_linear_combination`, `erratum5b_appendix_jensen_step`, `erratum6_thm_reduction_ros_bc`, `erratum7_monomial_zero_and_four_sup`, `erratum8_example_analytical` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2510_07250'
lake exe axioms --module 'Papers.arxiv_2510_07250'
```
