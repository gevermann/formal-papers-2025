# Exploiting Over-Approximation Errors as Preview Information for Nonlinear Control

Lean 4 formalization of Antoine Aspeel, Antoine Girard, and Thiago Alves Lima, *"Exploiting Over-Approximation Errors as Preview Information for Nonlinear Control"* (`arXiv:2511.03577`).

## Source & Attribution

- **Title**: *Exploiting Over-Approximation Errors as Preview Information for Nonlinear Control*
- **Author(s)**: Antoine Aspeel, Antoine Girard, Thiago Alves Lima
- **Copyright**: Copyright © 2025 Antoine Aspeel, Antoine Girard, Thiago Alves Lima (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.03577 (`arXiv:2511.03577`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

- **Namespace & Root Module**: All declarations live inside `namespace Papers.arxiv_2511_03577` and are exported via [`Papers/arxiv-2511.03577.lean`](Papers/arxiv_2511_03577/).
- **Coverage**: Formalizes all mathematical definitions, problems, lemmas, theorems, remarks, structural identities, dispersion and induced-operator-norm Lipschitz bounds, System Level Synthesis (SLS) parameterizations (on canonical `PaperLib.Optimization.Control.SystemLevelSynthesis` carriers), Section VI benchmark dynamical models, polyhedral/polytope constraint sets, end-to-end concretization guarantees, and unconditional non-degenerate joint-hypothesis witnesses for `arXiv:2511.03577`. Numerical trajectory plots (`Fig. 2` and `Fig. 3`, reporting terminal values from external Julia optimization scripts) are empirical illustrations outside the formal theorem statements.
- **Formalization Notes**: A minor repairable precision issue in the "only if" direction of `Theorem 6` (`main.tex:395-406`) under the $\mathcal{D}$-restricted disturbance response is documented with a counterexample and sharp repairs in [Formalization Notes](#formalization-notes).

## Module Architecture & Source Correspondence

| Module | Source Reference | Key Lean Declarations (`Papers.arxiv_2511_03577.*`) |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2511_03577/Defs.lean) | Sec. II–III, Eqs. `(1)`–`(11)`, `Problem 1`, `Fig. 1` | `errorFn`, `IsOverApproxErrorSet`, `overApproxDynamics`, `mem_overApprox_range`, `IsInformedPolicy`, `IsConcretizationSolution`, `uninformed_isConcretizationSolution`, `concretizationMap`, `isConcretizationSolution_iff_isFixedPt`, `mapsTo_concretizationMap`, `errorFixedPointMap`, `mapsTo_errorFixedPointMap`, `isConcretizationSolution_of_errorFixedPt`, `HasSharedInputDependency`, `IsInputAffineDynamics`, `IsErrorAffinePolicy`, `affineConcretizationEq` |
| [`Concretization.lean`](Papers/arxiv_2511_03577/Concretization.lean) | Sec. III, `Theorem 1`, `Lemma 1`, `Theorem 2`, `Remark 1`, `Theorem 3`, `Theorem 4`, Steps 1–4 | `thm_overapproximation`, `brouwer_fixedPoint`, `brouwer_fixedPoint_of_homeomorph`, `thm_existence`, `thm_existence_dual_error_set`, `thm_existence_homeomorph`, `thm_existence_dual_homeomorph`, `thm_constant`, `thm_constant_eq`, `thm_constant_explicit`, `affine_concretization_iff`, `affineConcretizationEq_iff_linearEq`, `convex_affineConcretizationSet`, `isCompact_affineConcretizationSet`, `thm_affine_concretization`, `thm_affine_concretization_polyhedron`, `thm_affine_concretization_polytope`, `concretized_trajectory_in_overApprox`, `concretized_trajectory_spec` |
| [`NonlinearConcretization.lean`](Papers/arxiv_2511_03577/NonlinearConcretization.lean) | Sec. III-D, `Lemma 2`, `Theorem 5`, Eq. `(13)`, `Remark 2`, `Remark 3` | `banach_fixedPoint`, `thm_concretization_nonlinear`, `contractingWith_concretizationMap_of_diff_lipschitz`, `contractingWith_concretizationMap_of_sum_lipschitz`, `contractingWith_concretizationMap_of_lt_inv_diff`, `contractingWith_concretizationMap_of_lt_inv_sum`, `uninformed_small_gain`, `freezeMemoryfulPolicy`, `memoryful_concretization_iff`, `memoryful_concretized_step`, `nondeterministic_error_eq`, `nondeterministic_overapproximation` |
| [`OverApproximation.lean`](Papers/arxiv_2511_03577/OverApproximation.lean) | Sec. IV, Sec. VI Eq. `(24)` | `axisAlignedBox`, `axisAlignedBox_convex`, `axisAlignedBox_isCompact`, `axisAlignedBox_nonempty_iff`, `IsDispersionBound`, `inflatedErrorBox`, `inflatedErrorBox_convex`, `inflatedErrorBox_isCompact`, `inflatedErrorBox_isOverApproxErrorSet`, `abs_mulVec_sub_le`, `horizRow`, `horizRow_linfty_opNorm_eq`, `linearError_component_lipschitz`, `linearError_component_lipschitz_opNorm`, `eulerError_component_lipschitz`, `eulerError_component_lipschitz_opNorm` |
| [`SystemLevelSynthesis.lean`](Papers/arxiv_2511_03577/SystemLevelSynthesis.lean) | Sec. V, Eqs. `(16)`–`(22)`, `Theorem 6`, `Theorem 7` | `augmentedDynamics`, `augmented_closedLoop_iff`, `slsAugA`, `slsAugB`, `slsAugD`, `sls_augmented_step`, `horizonBlock`, `stateGainColumns`, `errorGainColumns`, `causalFeedback_eq_sum`, `IsSlsResponsePair`, `thm_sls_synthesis`, `thm_sls_analysis`, `thm_sls_full_disturbance_iff`, `thm_sls_converse_counterexample`, `sls_restricted_converse_on_range_D`, `horizonBlock_sls_controller_diag`, `thm_sls_contractivity`, `thm_sls_contractivity_norm_lt_iff_any`, `thm_sls_contractivity_norm_lt_iff`, `lipschitzWith_stage_errorFeedback` |
| [`Examples.lean`](Papers/arxiv_2511_03577/Examples.lean) | Sec. VI, Eqs. `(24)`–`(27)` | `inputAffineContDynamics`, `inputAffineStateSet`, `inputAffineInputSet`, `inputAffineInputSet_isPolytope`, `inputAffineInputSet_eq_halfspacePolyhedron`, `inputAffineEuler_isInputAffineDynamics`, `inputAffineCont_component0_lipschitz`, `inputAffineCont_component1_lipschitz`, `inputAffine_example_concretization`, `nonlinearContDynamics`, `nonlinearStateSet`, `nonlinearInputSet`, `nonlinearCont_component0_lipschitz`, `nonlinearCont_component1_lipschitz`, `nonlinearEuler_input_lipschitz`, `nonlinear_example_sls_concretization` |
| [`Witnesses.lean`](Papers/arxiv_2511_03577/Witnesses.lean) | Sec. III–VI joint-hypothesis witnesses | `inputAffine_example_nontrivial_witness`, `sharedInput_nontrivial_witness`, `inflatedErrorBox_nontrivial_witness`, `nonlinear_example_sls_nontrivial_witness` |

## Building

```bash
lake build
```

## Formalization Notes

Formalization target: Antoine Aspeel, Antoine Girard, and Thiago Alves Lima, *"Exploiting Over-Approximation Errors as Preview Information for Nonlinear Control"* (`arXiv:2511.03577`, compiled source `main.tex`).

### Discrepancies in Compiled Source

1. **Restricted-Disturbance Converse in Theorem 6 (`main.tex:395-406`, `arXiv:2511.03577`) — Minor Precision Note**:
   - **Statement in source**: Theorem 6 asserts that for arbitrary response matrices $(\Phi^{\mathrm{z}}, \Phi^{\mathrm{u}})$, there exists a causal controller $K^{\mathrm{z}}$ for which the augmented system `(19)` yields the $\mathcal{D}$-restricted system response `(20)`, namely $\mathbf{z} = \Phi^{\mathrm{z}} \mathcal{D} \tilde{\mathbf{e}}$ and $\mathbf{u} = \Phi^{\mathrm{u}} \mathcal{D} \tilde{\mathbf{e}}$, *if and only if* $\Phi^{\mathrm{z}}$ and $\Phi^{\mathrm{u}}$ are block-lower-triangular and satisfy the affine achievability equation `(21)`, $(I - \mathcal{Z}\mathcal{A})\Phi^{\mathrm{z}} - \mathcal{Z}\mathcal{B}\Phi^{\mathrm{u}} = I$.
   - **Why the literal "only if" direction fails for `(20)`**: Because $\tilde{D} = \begin{bmatrix} 0 \\ I_{n_x} \end{bmatrix}$ has zero top block, the stacked disturbance matrix $\mathcal{D} = \mathrm{blkdiag}(I_{2n_x}, I_T \otimes \tilde{D}) \in \mathbb{R}^{(T+1)2n_x \times (2n_x + T n_x)}$ is strictly tall whenever $T \ge 1$ and $n_x \ge 1$; its image omits all state coordinates $(t, x_i)$ for $t \ge 1$. Consequently, perturbing $\Phi^{\mathrm{z}}$ on columns outside $\mathrm{im}(\mathcal{D})$ leaves $\Phi^{\mathrm{z}} \mathcal{D} \tilde{\mathbf{e}}$ unchanged for every $\tilde{\mathbf{e}}$ while breaking both block-lower-triangularity and `(21)`.
   - **Formalized counterexample**: `Papers.arxiv_2511_03577.thm_sls_converse_counterexample` in [`SystemLevelSynthesis.lean`](Papers/arxiv_2511_03577/SystemLevelSynthesis.lean) constructs an explicit horizon-$1$ ($T = 1, n_x = 1, n_u = 1, A = 0, B = 0$) response pair $(\Phi^{\mathrm{z}}, \Phi^{\mathrm{u}})$ realized by the causal controller $K^{\mathrm{z}} = 0$ for all $\tilde{\mathbf{e}}$ that violates both block-lower-triangularity and `(21)`, proved under standard Lean axioms.
   - **Sharp repairs & downstream impact**:
     - The exact equivalence holds verbatim for full-dimensional disturbances $\mathbf{w} \in \mathbb{R}^{(T+1)2n_x}$ (`Papers.arxiv_2511_03577.thm_sls_full_disturbance_iff`, matching Anderson et al. 2019, Theorem 2.1).
     - For the $\mathcal{D}$-restricted response `(20)`, the synthesis ("if") direction holds unconditionally for every SLS-achievable pair (`Papers.arxiv_2511_03577.thm_sls_synthesis`), every causal controller $K^{\mathrm{z}}$ admits an SLS-achievable response pair realizing `(20)` (`Papers.arxiv_2511_03577.thm_sls_analysis`), and any pair realizing `(20)` satisfies `(21)` on $\mathrm{im}(\mathcal{D})$ (`Papers.arxiv_2511_03577.sls_restricted_converse_on_range_D`).
     - All downstream results in the paper (Theorem 7 and Section VI) depend only on the synthesis/achievability direction and hold unchanged.
