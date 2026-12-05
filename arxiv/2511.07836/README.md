# Formalization of `arxiv-2511.07836`

Lean 4 (`v4.36.0`, `module` system) formalization of the mathematical foundations, sampling
transformations, clustering/PCA pipeline, optimization operators, and discrepancy bounds of
*Hyperellipsoid Density Sampling: Exploitative Sequences to Accelerate High-Dimensional Numerical
Optimization* (`HDS.tex`).

## Formalization Notes

Routine domain-regime characterizations — such as the exact positivity window
$1 \le D < 2^{55}$ of the empirical scaling constant $C_D = 0.55 - 0.01 \log_2(D)$
(`hdsDimConstant_pos_iff`) and the apportionment bound $|\sum_{k=1}^K N_k - N| \le K / 2$ for
per-cluster rounding (`abs_sum_allocatedClusterSamples_sub_le`) — are proved directly as sharp
theorems in `HyperellipsoidSampling.lean` and `SpaceAndQMC.lean`.

## Source & Attribution

- **Title**: *Hyperellipsoid Density Sampling: Exploitative Sequences to Accelerate High-Dimensional
  Numerical Optimization*
- **Author / Creator**: Julian G. Soltes (Regis University, Denver, Colorado, USA)
- **Source**: <https://arxiv.org/abs/2511.07836> (`arXiv:2511.07836`, `2026-08-11` revision,
  `HDS.tex`)
- **Copyright**: Copyright © 2026 Julian G. Soltes, retained under the Creative Commons Attribution
  4.0 International license (`SOURCE_LICENSE.txt`).
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (legal code including Section 5 Disclaimer of
  Warranties: <https://creativecommons.org/licenses/by/4.0/legalcode>). The source material is
  provided without warranties of any kind.
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv-2511.07836.lean`,
  `Papers/arxiv-2511.07836/*.lean`, `Papers/arxiv-2511.07836/README.md`, and
  `## Formalization Notes`) is an AI-generated mathematical formalization adapted from
  the source preprint.
- **Non-Endorsement Notice**: Neither the original author nor Regis University endorses this
  formalization or any modified version.

## Scope

- **Formalization boundary**: The source preprint contains no numbered `theorem` or `lemma`
  environments; it presents the HDS algorithm, geometric intuition, discrepancy comparisons, and
  empirical `scipy`/CEC2017 benchmarks. All mathematical structures, formulas, measure-theoretic
  distribution laws, spectral PCA factorizations, discrepancy dichotomies, and deterministic DE
  selection properties in Sections 1–3 are formalized completely. Empirical benchmark timings,
  statistical $p$-values from external Python runs, and stochastic experimental outcomes in
  Sections 2.1, 3.1–3.3, and 4 are outside the scope of theorem proving.

## Build and Verification

Run from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module 'Papers.arxiv_2511_07836'
```

## Module Inventory and Source Correspondence

All declarations live in `namespace Papers.arxiv_2511_07836` and are re-exported by
[`Papers/arxiv-2511.07836.lean`](Papers/arxiv_2511_07836/).

| Module | Source correspondence (`HDS.tex`) | Key formalizations |
|:--- |:--- |:--- |
| [`SpaceAndQMC.lean`](Papers/arxiv_2511_07836/SpaceAndQMC.lean) | Sec. 1 (ll. 37–41), Sec. 2.1.1 (l. 61), Sec. 2.2.1–2.2.3 (ll. 77–93), Sec. 2.2.8 (ll. 124–129), Sec. 2.2.14 Eq. (1) (ll. 178–183) | `unitClosedCube`, `interiorSubcube`, `tendsto_volume_real_cornerShell_one`, `denormalizeSample`, `normalizeSample`, `denormalizeBatch`, `denormalizeHomeomorph`, `volume_real_image_denormalizeSample`, `cec2017Min`, `cec2017Max`, `initQmcCount`, `gaussianPriorWeight`, `norm_gaussianPairBarycenter_sub_lt_norm_midpoint_sub`, `allocatedClusterSamples`, `abs_sum_allocatedClusterSamples_sub_le`. |
| [`HyperellipsoidSampling.lean`](Papers/arxiv_2511_07836/HyperellipsoidSampling.lean) | Sec. 2.2.9–2.2.13 (ll. 130–177) | `unitDirection`, `stdGaussian_map_unitDirection`, `indepFun_unitDirection_norm_stdGaussian`, `hdsDimConstant`, `chiSqCritical`, `hdsRadialScale`, `stdGaussian_real_norm_sq_le_chiSqCritical`, `radialBallSample`, `map_radialBallSample_eq_uniformBallMeasure`, `map_linearRadialSample_ne_uniformBallMeasure`, `hyperellipsoidBatch`, `hyperellipsoidMap`, `openHyperellipsoid`, `closedHyperellipsoid`, `isEllipsoid_closedHyperellipsoid`, `map_hdsClusterSample_eq_cond_volume`, `map_hdsGaussianSample_eq_cond_volume`, `voidDeficit`, `voidFillMeasure`, `isProbabilityMeasure_voidFillMeasure`, `ae_mem_unitCube_voidFillMeasure`. |
| [`ClusterPCA.lean`](Papers/arxiv_2511_07836/ClusterPCA.lean) | Sec. 2.2.4–2.2.7 (ll. 95–123) | `defaultInitCentroidCount`, `scaledInitCentroidCount`, `dendrogramCutoffMidpoint`, `exists_max_dendrogramGap_cutoff`, `clusterSampleCount`, `clusterOrigin`, `clusterWCSS_clusterOrigin_le`, `clusterCovMatrix`, `posSemidef_clusterCovMatrix`, `pcaRotationMatrix`, `pcaVariances`, `clusterCovMatrix_eq_pca`, `semiAxisLength`, `clusterSemiAxes`, `posDef_clusterCovMatrix_add_smul_one`, `pcaOpenHyperellipsoid`, `map_hdsGaussianSample_pca_eq_cond_volume`, `anisotropicBenchmarkSamples`. |
| [`DiscrepancyAndMetrics.lean`](Papers/arxiv_2511_07836/DiscrepancyAndMetrics.lean) | Sec. 2.1.1–2.1.2 (ll. 56–70), Sec. 3.1 (ll. 193–222), Sec. 3.3 & Table 4 (ll. 277–300) | `deFuncEvals`, `deBest1Donor`, `deBinomialCrossover`, `deBest1BinTrial`, `deGreedySelect`, `antitone_bestPopFitness_deGreedyRun`, `antitone_bestPopFitness_deBest1BinRun`, `geomMean`, `improvementFactor`, `improvementFactor_eq_div_geomMean`, `geomMean_le_arithMean`, `normL2StarDiscrepancySq`, `normL2CenteredDiscrepancySq`, `d100_table4_discrepancy_dichotomy`, `exists_hyperellipsoid_radius_d100_dichotomy`, `hds_d100_intended_domain_witness`. |

## Reusable Infrastructure Developed

- `PaperLib.NumberTheory.Discrepancy.Centered`: Hickernell's centered $L_2$ discrepancy
  (`centeredIco`, `centeredProjBox`, `l2CenteredDiscrepancySq`, `l2CenteredDiscrepancySq_eq_hickernell`,
  coordinate-reflection symmetry, center formulas, and i.i.d. uniform cube expectations).
- `PaperLib.Statistics.Clustering.SingleLinkage`: Single-linkage agglomerative clustering
  (`singleLinkCluster`, `singleLinkPartition`, `singleLinkCount`, `isClusterPartition_singleLinkPartition`,
  `singleLinkCount_anti`, minimax-path `ultrametricDist`, `dendrogramGap`, and Euclidean benchmarks).
