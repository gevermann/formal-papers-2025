# Bayesian Rao Test for Distributed Target Detection in Interference and Noise (`arXiv:2504.13235v1`)

## Formalization Notes

All discrepancies refer to compiled equations in `SCIS.tex` (`arXiv:2504.13235v1`).

1. **Missing $\mathbf{\Upsilon}^H$ factor in Eq. (19)** (`SCIS.tex:569`, `arXiv:2504.13235v1`):
   - **Printed formula**:
     $$\mathbf{\Delta} = \mathbf{\Phi}^H \mathbf{R}^{-1}\left[\mathbf{Z} - \mathbf{\Upsilon}(\mathbf{\Upsilon}^H \mathbf{R}^{-1}\mathbf{\Upsilon})^{-1}\mathbf{R}^{-1}\mathbf{Z}\right].$$
   - **Note**: Substituting $\hat{\mathbf{W}} = (\mathbf{\Upsilon}^H \mathbf{R}^{-1}\mathbf{\Upsilon})^{-1}\mathbf{\Upsilon}^H \mathbf{R}^{-1}\mathbf{Z}$ from Eq. (16) (`SCIS.tex:560`) into $\mathbf{\Phi}^H \mathbf{R}^{-1}(\mathbf{Z} - \mathbf{\Upsilon}\hat{\mathbf{W}})$ requires a factor $\mathbf{\Upsilon}^H \in \mathbb{C}^{q \times N}$ between $(\mathbf{\Upsilon}^H \mathbf{R}^{-1}\mathbf{\Upsilon})^{-1} \in \mathbb{C}^{q \times q}$ and $\mathbf{R}^{-1}\mathbf{Z} \in \mathbb{C}^{N \times K}$. Without $\mathbf{\Upsilon}^H$, the matrix product is dimensionally undefined whenever $q \ne N$, and even when $q = N = 1$ (e.g., $\mathbf{R} = [2], \mathbf{\Phi} = [1], \mathbf{\Upsilon} = [2], \mathbf{Z} = [1]$) the printed expression evaluates to $1/4$ while the true $\mathbf{\Delta}(\mathbf{R})$ equals $0$ (verified in Lean by `Papers.arxiv_2504_13235.exists_eq19_literal_counterexample` in `Papers/arxiv_2504_13235/Witnesses.lean`).
   - **Formalized statement**:
     $$\mathbf{\Delta}(\mathbf{R}) = \mathbf{\Phi}^H \mathbf{R}^{-1}\left[\mathbf{Z} - \mathbf{\Upsilon}(\mathbf{\Upsilon}^H \mathbf{R}^{-1}\mathbf{\Upsilon})^{-1}\mathbf{\Upsilon}^H\mathbf{R}^{-1}\mathbf{Z}\right] = \bar{\mathbf{\Phi}}^H \mathbf{P}_{\bar{\mathbf{\Upsilon}}}^{\bot}\bar{\mathbf{Z}},$$
     formalized as `deltaMat` and `deltaMat_eq_whitened` in `Papers/arxiv_2504_13235/BayesianRao.lean`.

2. **Reciprocal scalar prefactor $\alpha^{-1}$ vs. $\alpha$ in Eqs. (29) and (29x)** (`SCIS.tex:620–663`, `arXiv:2504.13235v1`):
   - **Printed formula**: Eqs. (29) and (29x) print scalar prefactor $\alpha = \eta + N + L + K$ in front of the outer matrix inverse in $\mathbf{\Lambda}(\hat{\mathbf{R}}_0) = [\dots]^{-1}$.
   - **Note**: Because $\hat{\mathbf{R}}_0^{-1}$ carries a factor $\alpha$ in Eq. (26) (`SCIS.tex:603`), the matrix inside the inverse of $\mathbf{\Lambda}(\hat{\mathbf{R}}_0)$ carries factor $\alpha$, so inverting it yields scalar prefactor $\alpha^{-1}$ rather than $\alpha$. For instance, with $N = 2, p = q = K = L = 1, \eta = 2$ ($\alpha = 6$), $\mathbf{S} = 0$, $\mathbf{\Sigma} = \mathbf{I}_2$, $\mathbf{\Phi} = \mathbf{e}_1$, $\mathbf{\Upsilon} = \mathbf{e}_2$, $\mathbf{Z} = \mathbf{e}_1$, we have $\mathbf{\Lambda}(\hat{\mathbf{R}}_0) = [\frac{1}{2}] \ne [18]$ (verified in Lean by `Papers.arxiv_2504_13235.exists_eq29_prefactor_counterexample` in `Papers/arxiv_2504_13235/Witnesses.lean`). Combining $\alpha$ from $\mathbf{\Delta}(\hat{\mathbf{R}}_0)$ (Eq. (28)) with $\alpha^{-1}$ from $\mathbf{\Lambda}(\hat{\mathbf{R}}_0)$ gives $\mathrm{tr}(\mathbf{\Delta}(\hat{\mathbf{R}}_0)^H \mathbf{\Lambda}(\hat{\mathbf{R}}_0)\mathbf{\Delta}(\hat{\mathbf{R}}_0)) = \alpha \, t_{\text{B-Rao-I}}$ (`trace_delta_lambda_covMapH0_eq`), leaving the final normalized `B-Rao-I` statistic in Eqs. (30)–(33) unchanged.
   - **Formalized statement**: Formalized in `lambdaMat_covMapH0` and `lambdaMat_covMapH0_woodbury` (`Papers/arxiv_2504_13235/BayesianRao.lean`) with prefactor $\alpha^{-1}$.

## Source & Attribution

- **Title**: *Bayesian Rao test for distributed target detection in interference and noise with limited training data*
- **Author(s)**: Daipeng Xiao, Weijian Liu, Jun Liu, Yuntao Wu, Qinglei Du, Xiaoqiang Hua
- **Copyright**: Copyright © 2025 Daipeng Xiao, Weijian Liu, Jun Liu, Yuntao Wu, Qinglei Du, Xiaoqiang Hua (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.13235 (`arXiv:2504.13235v1`); DOI: https://doi.org/10.1007/s11432-024-4422-3; arXiv stat.ME (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization establishes the algebraic, estimation, detector-derivation, and test-equivalence results of `arXiv:2504.13235v1` (`SCIS.tex`) **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axioms, and zero megatheorems.

Specifically, the formalization covers all analytical and matrix-algebraic equations and derivations in Sections 2–4 and the Appendix of `SCIS.tex`:

- Whitening and orthogonal projection calculus (`Projectors.lean`), including the partitioned subspace identity $\mathbf{P}_{[\mathbf{\Phi}, \mathbf{\Upsilon}]}^{\bot} = \mathbf{P}_{\mathbf{\Upsilon}}^{\bot} - \mathbf{P}_{\mathbf{P}_{\mathbf{\Upsilon}}^{\bot}\mathbf{\Phi}}$.
- Section 3 derivation of the conditional Rao test (`condRaoGivenRW`, `condRaoGivenR`, Eqs. (4)–(20)), the $H_0$ marginal posterior determinant factorization and MAP estimators $\hat{\mathbf{W}}, \hat{\mathbf{R}}_0$ (Eqs. (21)–(25)), the Sherman–Morrison–Woodbury inverse $\hat{\mathbf{R}}_0^{-1}$ (Eqs. (26)–(27)), and the compact `B-Rao-I` statistic together with its real nonnegativity (Eqs. (28)–(33)).
- Section 4 comparative detectors (`GLRT-I`, `2S-GLRT-I`, `B-GLRT-I`, `B-2S-GLRT-I`, `SNR`, `INR`, and Toeplitz covariance model, Eqs. (34)–(39)).
- Appendix equivalence proof showing that the Bayesian Wald test (`bayesianWaldTest`) equals $(\eta + N + L + K) \, t_{\text{B-2S-GLRT-I}}$ (`bayesianWaldTest_eq_smul_bTwoStepGlrtI`, Eqs. (40)–(52)).
- Jointly satisfied sample-starved ($L < N$, singular sample covariance $\mathbf{S}$) intended-domain non-vacuity witness and compiling counterexamples for two algebraic typos in `SCIS.tex` (detailed in `## Formalization Notes`).

Note on empirical and integral components: the complex Gaussian / inverse-Wishart score equations and prior integration steps (Eqs. (7)–(12), (15), (22)) and the Monte Carlo / IPIX experimental simulations plotted in Section 4 (Figs. 1–9) are outside the deterministic matrix-algebraic results; the corresponding algebraic identities (Schur complements, residual quadratic forms, determinant factorizations, MAP optimality inequalities, Woodbury inversions, and test-statistic equivalences) are proved directly from `Mathlib` and `PaperLib.LinearAlgebra.Matrix.Woodbury` under standard Lean axioms.

## Section-to-Module Mapping

| Source section / equations (`SCIS.tex`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Whitening & projectors (lines 540, 600, 647, 704, 878) | `Papers/arxiv_2504_13235/Projectors.lean` | `posDefSqrt`, `posDefInvSqrt`, `orthoProj`, `orthoProjPerp`, `conjTranspose_mul_sub_mul_self_eq`, `orthoProjPerp_fromCols_eq_sub` |
| Section 3: FIM, conditional Rao, $H_0$ MAP, Woodbury, `B-Rao-I` (Eqs. (4)–(6), (13)–(33)) | `Papers/arxiv_2504_13235/BayesianRao.lean` | `fromBlocks_inv_topLeft_eq_schurComplement_inv`, `fimSignalBlockInv_eq_kronecker`, `condRaoGivenRW`, `condInterferenceMLE`, `condRaoGivenR`, `deltaMat`, `lambdaMat`, `priorScaleMat`, `det_marginal_h0_eq`, `interferenceMap_optimality`, `covMapH0`, `covMapH0_inv_eq`, `covMapH0_inv_mul_interference`, `deltaMat_covMapH0`, `lambdaMat_covMapH0`, `lambdaMat_covMapH0_woodbury`, `bRaoI`, `bRaoI_eq_compact`, `trace_delta_lambda_covMapH0_eq`, `bRaoI_im_eq_zero_and_re_nonneg` |
| Section 4 benchmarks & Appendix Wald $\equiv$ B-2S-GLRT-I (Eqs. (34)–(52)) | `Papers/arxiv_2504_13235/WaldEquivalence.lean` | `glrtI`, `twoStepGlrtI`, `bGlrtI`, `bTwoStepGlrtI`, `snrValue`, `inrValue`, `toeplitzScaleMat`, `jointCoordMLE`, `signalCoordMLE`, `jointCoordMLE_firstBlock_eq`, `condWaldGivenR`, `condWaldGivenR_eq_condRaoGivenR`, `det_marginal_h1_eq`, `jointCoordMap`, `jointCoordMap_optimality`, `covMapH1`, `covMapH1_inv_eq`, `covMapH1_inv_mul_signal`, `covMapH1_inv_mul_interference`, `bayesianWaldTest`, `bayesianWaldTest_eq_smul_bTwoStepGlrtI`, `bayesianWaldTest_ge_iff` |
| Sample-starved ($L < N$) witness & formalization notes disproofs | `Papers/arxiv_2504_13235/Witnesses.lean` | `exists_sampleStarved_intended_domain_witness`, `exists_eq19_literal_counterexample`, `exists_eq29_prefactor_counterexample` |
