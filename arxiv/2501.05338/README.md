# Comparing Latent Inequality with Ordinal Data (`arXiv:2501.05338v1`)

Lean 4 formalization of David M. Kaplan and Wei Zhao, *"Comparing latent inequality with ordinal data"*, `arXiv:2501.05338v1`, *The Econometrics Journal* 26 (2023) 189–214.

## Source & Attribution

- **Title**: *Comparing latent inequality with ordinal data*
- **Author(s)**: David M. Kaplan, Wei Zhao
- **Copyright**: Copyright © 2025 David M. Kaplan, Wei Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.05338 (`arXiv:2501.05338v1`); DOI: https://doi.org/10.1093/ectj/utac030; The Econometrics Journal 26 (2023) 189-214
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2501_05338` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms:

- **Section 2 & Appendix A (Identification)**: Full formalization of the ordered-choice threshold framework (Assumptions 2.1–2.3, Figure 1), within-group interquantile range comparisons (Theorem 2.1, Corollary 2.1, and the Allison–Foster median-preserving spread specialization), between-group quantile comparisons (Theorem 2.2), and invariance of latent quantile comparisons under strictly increasing transformations.
- **Section 3 & Appendix A (Inner Confidence Sets & Asymptotic Coverage)**: Full formalization of inner confidence sets for between-group quantiles (Method 3.1), fixed-pair within-group interquantile ranges (Method 3.2), and uniform within-group interquantile ranges (Method 3.3), together with i.i.d. plug-in empirical CDF multivariate normality and covariance consistency (Proposition 3.1, proved from Mathlib's CLT and Cramér–Wold theorem) and asymptotic coverage validity (Theorems 3.1, 3.2, and 3.3, including boundary cases with zero asymptotic variance).
- **Section 4 (Empirical Illustrations — Theoretical Checks)**: Explicit instantiation of the threshold model on continuous Gaussian and discrete spread examples, and verification of the sample ordinal single-crossing and between-group quantile patterns for the NHIS general health comparisons reported in Table 1; external IPUMS NHIS microdata loading, R `quadprog` numerical optimization, and Monte Carlo simulation routines are outside the scope of this formalization.
- **Section 5 (Statistical Inference on Ordinal Relationships)**: Full formalization of ordinal first-order stochastic dominance ($\mathrm{SD}_1$), non-$\mathrm{SD}_1$, single crossing ($\mathrm{SC}$), and non-$\mathrm{SC}$ in terms of $\boldsymbol{\theta} = F_X - F_Y$, joint asymptotic normality $\sqrt{n_X}(\hat{\boldsymbol{\theta}} - \boldsymbol{\theta}) \xrightarrow{d} \mathrm{N}(\mathbf{0}, \mathbf{\Sigma}_X + \delta \mathbf{\Sigma}_Y)$, Casella–Berger intersection–union test size control for $H_0 : X \not\preceq_{\mathrm{SD}_1} Y$ and $H_0 : X \ \mathrm{SC}\ Y$ via diagonal sign-flip transformations, and parameter-space convexity / non-convexity geometry.

## Section-to-Module Mapping

| Source Section / Result | Lean Module | Key Declarations |
| --- | --- | --- |
| Sec. 1 & 2.3 (Scale invariance) | `Papers/arxiv_2501_05338/Setting.lean` | `quantile_map_of_strictMono` |
| Sec. 2.1, Assump. 2.1–2.3, Fig. 1 | `Papers/arxiv_2501_05338/Setting.lean` | `OrdinalThresholdModel`, `ordinalOfLatent`, `ordinalOfLatent_le_iff`, `IsConstantThresholdShift`, `IsNonposThresholdShift` |
| Sec. 2.2, Thm. 2.1, Cor. 2.1 | `Papers/arxiv_2501_05338/Identification.lean` | `within_group_iqr_lt`, `within_group_iqr_gt`, `IsOrdinalSingleCrossing`, `within_group_single_crossing`, `IsMedianPreservingSpread`, `medianPreservingSpread_singleCrossing_iqr` |
| Sec. 2.3, Thm. 2.2 | `Papers/arxiv_2501_05338/Identification.lean` | `betweenTargetCell`, `betweenTargetSetX`, `betweenTargetSetY`, `between_group_quantile_gt`, `between_group_quantile_lt`, `quantile_utility_preference_iff` |
| Sec. 4, Table 1 | `Papers/arxiv_2501_05338/Identification.lean` | `gaussianOrdinalModel`, `discreteSpreadOrdinalModel`, `nhis_generalHealth_2006_2008_singleCrossing`, `nhis_generalHealth_education_between` |
| Sec. 3.1–3.4, Methods 3.1–3.3 | `Papers/arxiv_2501_05338/ConfidenceSets.lean` | `innerCSBetween`, `innerCSBetween_subset`, `innerCSWithinFixed`, `innerCSWithinFixed_subset`, `innerCSWithinAll`, `innerCSWithinAll_subset` |
| Sec. 3.2, Prop. 3.1 | `Papers/arxiv_2501_05338/ConfidenceSets.lean` | `ordinalCovMatrix`, `empiricalOrdinalCdf`, `empiricalOrdinalCov`, `empiricalOrdinalCov_tendstoInMeasure`, `empiricalOrdinalCdf_tendstoInDistribution` |
| Sec. 3.1–3.2, Assump. 3.1–3.2, Thm. 3.1 | `Papers/arxiv_2501_05338/AsymptoticCS.lean` | `OrdinalAsymptoticModel`, `iidOrdinalAsymptoticModel`, `phiMinRegStudentX_tendstoInDistribution`, `phiMaxRegStudentY_tendstoInDistribution`, `asymptotic_coverage_innerCSBetween`, `liminf_innerCSBetween_subset`, `liminf_innerCSBetween_target_subset`, `zero_variance_upper_limit_covers` |
| Sec. 3.3–3.4, Thms. 3.2 & 3.3 | `Papers/arxiv_2501_05338/WithinAsymptoticCS.lean` | `phiPairMaxRegStudentX_tendstoInDistribution`, `phiAbsMaxRegStudentX_tendstoInDistribution`, `asymptotic_coverage_innerCSWithinFixed`, `liminf_innerCSWithinFixed_subset`, `asymptotic_coverage_innerCSWithinAll`, `liminf_innerCSWithinAll_subset` |
| Sec. 5.1–5.3 | `Papers/arxiv_2501_05338/Inference.lean` | `OrdinalSD1`, `OrdinalNonSD1`, `OrdinalSCAt`, `OrdinalSC`, `OrdinalNonSC`, `thetaHat_tendstoInDistribution`, `iut_size_control`, `nonSD1_iut_size`, `scSignFlipMatrix`, `scSignFlip_thetaHat_tendstoInDistribution`, `sc_iut_size`, `convex_ordinalSD1Set`, `not_convex_ordinalNonSD1Set`, `ordinalSCSet_subset_halfspace`, `not_convex_ordinalSCSet` |

## Formalization Notes

- **Real-valued quantile convention**: Because `MeasureTheory.Measure.quantile` is `ℝ`-valued (`sInf {z | τ ≤ cdf μ z}`), the general statements `within_group_iqr_lt`, `within_group_iqr_gt`, `within_group_single_crossing`, `between_group_quantile_gt`, and `between_group_quantile_lt` record the upper level-set nonemptiness condition `{z | τ ≤ cdf μ z}.Nonempty` so that the endpoint `τ = 1` behaves properly; the interior corollaries `within_group_iqr_lt_of_lt_one` and `between_group_quantile_gt_of_lt_one` discharge this condition automatically whenever `τ < 1`.
- **Index alignment with Appendix A proofs**: In Theorem 2.1 (`within_group_iqr_lt`), the upper quantile interval is formalized as `(F_Y(k), F_X(k)]`, matching the proof in Appendix A, and in Method 3.2 (`innerCSWithinFixed`), the upper-endpoint confidence limit for `X` uses category `k` (`cLXk`), matching the proof of Theorem 3.2.
- **Utility equivariance**: `quantile_map_of_strictMono` and `quantile_utility_preference_iff` assume `Function.Surjective u` alongside `StrictMono u` for the strictly increasing transformation `u : ℝ → ℝ`.
