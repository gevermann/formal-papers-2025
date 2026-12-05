# Non-Haar Random Circuits Form Unitary Designs as Fast as Haar Random Circuits

Lean 4 (`v4.36.0`) formalization of *Non-Haar random circuits form unitary designs as fast as Haar random circuits* (`arXiv:2504.07390`, DOI `10.1103/q172-8cmt`) by Toshihiro Yada, Ryotaro Suzuki, Yosuke Mitsuhashi, and Nobuyuki Yoshioka.

All definitions, spectral-gap bounds, circuit-depth inequalities, the operator-norm-to-relative-error bridge (Brandão–Harrow–Horodecki Lemma 4), CP-order patchwork error transfers, exact `t = 1` Haar patchwork gluing, and concrete non-degenerate qubit witnesses are proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). For general moment orders `t ≥ 2`, the external Haar patchwork gluing theorem cited as Lemma 2 (`lem:patchwork_essence`, labeled "[Informal version of Theorem 1 in Ref. [schuster2024random]]", `arXiv:2407.07754`) is passed as an explicit relative-error design hypothesis on `patchworkHaarEnsemble m ξ d` in the non-Haar patchwork transfer theorems (and proved unconditionally at `t = 1`).

## Source & Attribution

- **Title**: *Non-Haar random circuits form unitary designs as fast as Haar random circuits*
- **Author(s)**: Toshihiro Yada, Ryotaro Suzuki, Yosuke Mitsuhashi, Nobuyuki Yoshioka
- **Copyright**: Copyright © 2025 Toshihiro Yada, Ryotaro Suzuki, Yosuke Mitsuhashi, Nobuyuki Yoshioka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.07390 (`arXiv:2504.07390`); DOI: https://doi.org/10.1103/q172-8cmt
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2504_07390.MomentOperator` | `L^2` operator norm `opNormMat`, `t`-th moment operators `momentOp`, Haar projector `haarMomentOp`, spectral gap `spectralGap`, **Definition 1** (`IsApproxUnitaryDesign`), and **Lemma 1** (`momentOp_listMconv_sub_haar_norm_le`). |
| `Papers.arxiv_2504_07390.SubsystemEmbedding` | Multi-qudit subsystem unitary embeddings `embedUnitary` / `embedMeasure`, parallel pairwise-disjoint layers `layerMeasure` / `layerHaarMeasure`, and Appendix B tensor-factorized layer inequalities. |
| `Papers.arxiv_2504_07390.SingleLayerCircuit` | Single-layer-connected mixture `singleLayerMixture`, **Eq. (3)** (`singleLayer_spectralGap_ge`), **Eq. (2)** (`singleLayerHaarDepth`), **Theorem 1** (`single_layer_connected_depth`), and **Appendix A** (**Eqs. (7)–(8)**, **Proposition 1** `local1D_spectralGap_ge`, `local1D_depth`). |
| `Papers.arxiv_2504_07390.MultilayerCircuit` | **Appendix B** two-layer spectral-gap comparison (`twoLayer_spectralGap_ge`), **Proposition 2** (**Eq. (4)**, `brickwork_spectralGap_ge`), generic `l`-layer convex-peeling comparison **Eq. (5)** (`multilayer_spectralGap_ge`), **Eq. (6)** (`multilayerHaarDepth`), and **Theorem 2** (`multilayer_connected_depth`, `brickwork_depth`). |
| `Papers.arxiv_2504_07390.RelativeDesign` | `t`-fold twirling channel `twirlChannel`, Choi–Jamiołkowski matrix `choiMatrix`, CP-order equivalence (`choiMatrix_smul_le_iff_cp`), `IsRelativeApproxUnitaryDesign`, and CP-order monotonicity under convolution and subsystem embedding. |
| `Papers.arxiv_2504_07390.BHHBridge` | Unconditional proof of Brandão–Harrow–Horodecki (2016) Lemma 4 (`IsApproxUnitaryDesign.isRelativeApproxUnitaryDesign`) via Peter–Weyl / Schur orthogonality on `U(q)`. |
| `Papers.arxiv_2504_07390.PatchworkCircuit` | 1D patchwork geometry (`patchworkEnsemble`, `patchworkHaarEnsemble`), exact CP-order transfer (`patchwork_choi_bounds`, `patchwork_relativeApproxDesign_of_haar`, `patchwork_relativeApproxDesign_of_small_patch_error`), non-Haar depth-scaling transfers (`patchwork_brickwork_depth`, `patchwork_singleLayer_depth`, `patchwork_multilayer_depth`), and exact `t = 1` gluing (`patchworkHaarEnsemble_exact_one_design`, `patchwork_one_design_unconditional`). |
| `Papers.arxiv_2504_07390.Witnesses` | Non-degenerate qubit witnesses (`d = 2`, `t = 1`, `N = 2, 3, 4, 6`) jointly inhabiting every headline theorem. |

## Paper-to-Lean Correspondence

| Paper reference (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2504_07390` |
| :--- | :--- |
| Preliminary (`M_\nu^{(t)}`, `M_{\mathrm{Haar}}^{(t)} = P^{(t)}`, `R_\nu^{(t)}`, `\Delta_\nu^{(t)}`, L141–148) | `momentOp`, `haarMomentOp`, `haarMomentOp_eq_starProjection_invariants`, `residualOp`, `spectralGap` |
| Definition 1 (`def:approx_design`, Eq. (1), L151–158) | `IsApproxUnitaryDesign` |
| Operator-norm implies relative-error design (BHH 2016 Lemma 4, L161 & L288–289) | `IsApproxUnitaryDesign.isRelativeApproxUnitaryDesign` |
| Lemma 1 (`lem:basic_tool_design_formation`, L167–172) | `momentOp_listMconv_sub_haar_norm_le`, `momentOp_powMconv_sub_haar_norm_le`, `isApproxUnitaryDesign_powMconv_of_gap_le` |
| Eq. (2) (`eq:depth_single_layer_connected_Haar`, L202–205) | `singleLayerHaarDepth` |
| Eq. (3) (`eq:spectral_gap_single_layer`, L209–212) | `singleLayer_spectralGap_ge` |
| Theorem 1 (`thm:single_layer_connected_depth`, L220–226) | `single_layer_connected_depth`, `local1D_depth` |
| Eq. (4) (`eq:spectral_gap_1Dbw`, L238–241) & Proposition 2 (`prop:brickwork_gap`, Appendix B L407–482) | `brickwork_spectralGap_ge`, `twoLayer_spectralGap_ge` |
| Eq. (5) (`eq:spectral_gap_multi`, L246–249) | `multilayer_spectralGap_ge`, `multilayer_spectralGap_ge_haar` |
| Eq. (6) (`eq:depth_multi_layer_connected_Haar`, L252–255) | `multilayerHaarDepth` |
| Theorem 2 (`thm:multilayer_connected_depth`, L260–266) | `multilayer_connected_depth`, `multilayer_connected_depth_haar`, `brickwork_depth` |
| Patchwork architecture & non-Haar depth transfer (L271–290, Fig. 1(c)) | `patchworkEnsemble`, `patchworkHaarEnsemble`, `patchwork_choi_bounds`, `patchwork_relativeApproxDesign_of_haar`, `patchwork_relativeApproxDesign_of_small_patch_error`, `patchwork_brickwork_depth`, `patchwork_singleLayer_depth`, `patchwork_multilayer_depth` |
| Exact `t = 1` Haar patchwork gluing (unconditional `t = 1` case of Lemma 2) | `patchworkHaarEnsemble_exact_one_design`, `patchwork_one_design_unconditional` |
| Appendix A (`app:1D_local`, Eqs. (7)–(8), Proposition 1 `prop:local_gap`, L338–382) | `local1DEnsemble`, `local1DHaarEnsemble`, `local1D_momentOp_mul_conjTranspose_le`, `local1D_one_sub_spectralGap_sq_le`, `local1D_spectralGap_ge` |
| Appendix B (`app:1D_bw`, Eqs. (9)–(15), L384–482) | `layerResidual_mul_conjTranspose_le`, `layerResidual_conjTranspose_mul_le`, `twoLayer_spectralGap_ge`, `brickwork_spectralGap_ge` |
| Joint non-vacuity witnesses (`d = 2`, `t = 1`, `N = 2, 3, 4, 6`) | `nonHaarTwoQubitMix`, `spectralGap_nonHaarTwoQubitMix_one`, `nonHaarTwoQubitMix_ne_haar`, `spectralGap_local1DHaarEnsemble_three_two_one`, `spectralGap_brickworkHaarEnsemble_two_two_one`, `witness_lemma1_powMconv`, `witness_prop1_and_thm1_local1D`, `witness_prop2_and_thm2_brickwork`, `witness_thm2_generic_multilayer`, `witness_bhh_and_patchwork_brickwork` |

## Upstream Dependencies

This formalization builds directly on canonical `Mathlib` and `TauCeti` carriers and theorems:

- **`TauCeti`**: `TauCeti.haarProb` (`TauCeti.RepresentationTheory.Compact.Haar`), compact-group topology on `Matrix.unitaryGroup` (`TauCeti.Topology.Algebra.UnitaryGroup`), Gram-matrix factorization (`TauCeti.Analysis.Matrix.GramFactorization`), Schur orthogonality (`TauCeti.RepresentationTheory.Compact.SchurOrthogonality`), and orthogonal decomposition of continuous unitary representations (`TauCeti.RepresentationTheory.Continuous.OrthogonalDecomposition`).
- **`Mathlib`**: `Matrix.unitaryGroup`, `Matrix.toEuclideanCLM`, `Matrix.PosSemidef`, `Matrix.Norms.L2Operator`, `Matrix.kroneckerMap`, `MeasureTheory.Measure.mconv`, `Submodule.starProjection`, and `IsStarProjection`.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** For general moment orders `t ≥ 2`, the external Haar patchwork gluing result cited as Lemma 2 (`lem:patchwork_essence`, labeled "[Informal version of Theorem 1 in Ref. [schuster2024random]]", `arXiv:2407.07754`) is passed explicitly as the hypothesis `IsRelativeApproxUnitaryDesign (patchworkHaarEnsemble m ξ d) t ε₀` to `patchwork_relativeApproxDesign_of_haar`, `patchwork_relativeApproxDesign_of_small_patch_error`, `patchwork_brickwork_depth`, `patchwork_singleLayer_depth`, and `patchwork_multilayer_depth`. For `t = 1`, exact Haar patchwork gluing is proved unconditionally (`patchworkHaarEnsemble_exact_one_design` and `patchwork_one_design_unconditional`).
