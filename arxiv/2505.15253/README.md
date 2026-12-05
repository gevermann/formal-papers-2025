# Exponential Moments for Hawkes Processes under Minimal Assumptions

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of Théo Leblanc's paper *Exponential moments for Hawkes processes
under minimal assumptions* (`arXiv:2505.15253v1`), proving all definitions, lemmas, proposition, and
main theorems unconditionally inside `namespace Papers.arxiv_2505_15253`.

## Formalization Notes

1. **Remark 1 final sentence — finite blow-up threshold $\xi_{\bm{H}}$ under $\mathrm{SpR}(\bm{H}) < 1$** (`moment_exp_ECP_post_print.tex`, Section 1.3, Remark 1, lines 170–172; `arXiv:2505.15253v1`, DOI `10.1214/24-ECP625`):
   - **Compiled source claim**: After analyzing the univariate $\mathrm{Pois}(\alpha)$ Galton–Watson fixed-point equation $x = \xi + \alpha(e^x - 1)$ for $0 \le \alpha < 1$, Remark 1 concludes that *"for each matrix $\bm{H}$ such that $\mathrm{SpR}(\bm{H}) < 1$, there exists a $\xi_{\bm{H}} > 0$ satisfying $\mathbb{E}[e^{\xi_{\bm{H}} N(B)}] < \infty$ for all $B$ bounded and $\mathbb{E}[e^{\xi N(B)}] = \infty$ for any $\xi > \xi_{\bm{H}}$ and $B$ non-zero interval."*
   - **Note**: Without an additional non-degeneracy hypothesis (requiring nonzero excitation / non-nilpotent interaction and positive arrival activity reaching it), no finite blow-up threshold $\xi_{\bm{H}} > 0$ exists in general. Specifically, in the zero-interaction case $\bm{h} = 0$ (so $\bm{H} = 0$ and $\mathrm{SpR}(\bm{H}) = 0 < 1$), as noted immediately above Remark 1 (lines 163–165), the stationary Hawkes process consists of independent homogeneous Poisson processes (`homogeneousPoissonHawkesMeasure μ`), for which
     $$\mathbb{E}[e^{\xi N(B)}] = \exp\!\left((e^\xi - 1)\,|B|\sum_{m \in M} \mu_m\right) < \infty$$
     holds for **every** $\xi \in \mathbb{R}$ and every bounded measurable $B \subset \mathbb{R}$. Correspondingly, in the univariate fixed-point characterization at $\alpha = 0$, the equation $x = \xi + 0\cdot(e^x - 1) = \xi$ has the positive solution $x = \xi$ for every $\xi > 0$. (Degeneracy also occurs when $\bm{\mu} = 0$, or for nilpotent acyclic interaction matrices whose cluster trees have uniformly bounded depth.)
   - **Formalization**:
     - The univariate Poisson Galton–Watson fixed-point characterization (`g(ξ) < ∞` iff `∃ x > 0, x = ξ + α(e^x - 1)`, and equality with the smallest positive solution) holds unconditionally for all $0 \le \alpha < 1$ and is formalized in [`BranchingTreeMoments.lean`](Papers/arxiv_2505_15253/BranchingTreeMoments.lean) (`integrable_exp_mul_ncard_iff_exists_fixedPoint`, `log_integral_exp_mul_ncard_eq_sInf_fixedPoint`).
     - The zero-interaction counterexample to the final assertion of Remark 1 is formalized in [`PoissonHawkes.lean`](Papers/arxiv_2505_15253/PoissonHawkes.lean): `integrable_exp_mul_hawkesCount_of_isBounded_homogeneousPoissonHawkesMeasure`, `integral_exp_mul_hawkesCount_of_isBounded_homogeneousPoissonHawkesMeasure`, `lintegral_ofReal_exp_mul_hawkesCount_lt_top_homogeneousPoissonHawkesMeasure`, `not_exists_threshold_hawkesCount_zero`, and the concrete unit-rate non-degenerate witness `not_exists_threshold_hawkesCount_zero_unit` ($M = \mathrm{Fin}\ 1$, $\mu \equiv 1$, $h = 0$, $B = [0, 1)$).

## Source & Attribution

- **Title**: *Exponential moments for Hawkes processes under minimal assumptions*
- **Author(s)**: Théo Leblanc
- **Copyright**: Copyright © 2025 Théo Leblanc (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.15253 (`arXiv:2505.15253v1`); DOI:
  https://doi.org/10.1214/24-ECP625 (*Electronic Communications in Probability*)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Complete formalization of all definitions, lemmas, Proposition 1, Remark 1 (the
  univariate Galton–Watson fixed-point criterion in `BranchingTreeMoments.lean`, plus a
  zero-interaction counterexample to its final finite-threshold claim in `PoissonHawkes.lean`),
  Theorem 1 (including the univariate `[Subsingleton M]` and zero-interaction `h = 0`
  specializations), and Theorem 2 from
  `moment_exp_ECP_post_print.tex`.
- **Canonical carriers**: Built directly over `Mathlib`, `TauCeti`, and `PaperLib` carriers
  including `Matrix.perronRoot`, `Matrix.linftyOpNorm`, `TauCeti.nnvolume`, `PointConfig ℝ`,
  `poissonConfigMeasure`, `TauCeti.Probability.IsPoissonRandomMeasure`,
  `MeasureTheory.Measure.poissonLaw`, `MeasureTheory.Measure.shift`, and
  `ProbabilityTheory.IsStationaryMeasureLaw`.
- **Formalization notes**: One statement note on the final sentence of Remark 1 (`h = 0` counterexample proved
  in [`PoissonHawkes.lean`](Papers/arxiv_2505_15253/PoissonHawkes.lean); see `## Formalization Notes`). Stationarity
  (`IsStationaryPointProcess P N`) is an explicit standing assumption throughout the paper and is
  carried explicitly on the main theorems.

## Section-to-Module Correspondence

| Source location (`moment_exp_ECP_post_print.tex`) | Mathematical content | Lean module(s) & key declarations |
|:--- |:--- |:--- |
| §1.2 Definition 1, Eq. (1) (L95–116) | Whole-line predictable `σ`-algebra, `IsHawkesProcess`, `hawkesIntensityENN`, `hawkesCount` | [`PredictableIntensity.lean`](Papers/arxiv_2505_15253/PredictableIntensity.lean): `fullPredictableSigma`, `measurable_hawkesIntensityENN`, `IsHawkesProcess`, `IsStationaryPointProcess` |
| §1.2–1.3 Assumption 1, Definition 2 (L117–141, 167–169) | `ℓ^∞` operator norm, `Ge(r, K)` class, Perron root ↔ Gelfand radius, `ξ_{r,K}`, `C_{r,K}` | [`GelfandMatrix.lean`](Papers/arxiv_2505_15253/GelfandMatrix.lean): `InGelfandClass`, `hawkesMatrix`, `SatisfiesAssumptionOne`, `HawkesMatrixInGe`, `hawkesC`, `hawkesXi` |
| §1.3 Theorem 1, Eqs. (2)–(3) (L143–166) | Theorem 1 (qualitative `ξ > 0` integrability and quantitative `rpow` / `exp` bounds), univariate & `h = 0` cases | [`ExponentialMoments.lean`](Papers/arxiv_2505_15253/ExponentialMoments.lean), [`PoissonHawkes.lean`](Papers/arxiv_2505_15253/PoissonHawkes.lean): `exists_hawkesXi_integrable_exp_mul_hawkesCount`, `integral_exp_mul_hawkesCount_le_rpow_of_hawkesMatrixInGe`, `integral_exp_mul_hawkesCount_le_exp_of_hawkesMatrixInGe`, `integral_exp_mul_hawkesCount_le_of_subsingleton`, `integral_exp_mul_hawkesCount_zero_le`, `homogeneousPoissonHawkesMeasure` |
| §1.3 Remark 1 (L170–172) | Univariate Poisson Galton–Watson fixed-point criterion `x = ξ + α(e^x - 1)`; `h = 0` counterexample to the finite blow-up threshold claim | [`BranchingTreeMoments.lean`](Papers/arxiv_2505_15253/BranchingTreeMoments.lean), [`PoissonHawkes.lean`](Papers/arxiv_2505_15253/PoissonHawkes.lean): `integrable_exp_mul_ncard_iff_exists_fixedPoint`, `log_integral_exp_mul_ncard_eq_sInf_fixedPoint`, `not_exists_threshold_hawkesCount_zero`, `not_exists_threshold_hawkesCount_zero_unit` |
| §1.4 & §3.2 Theorem 2 (L175–194, 501–523) | Theorem 2 (functional exponential moment bound via periodic `L¹` norm) | [`ExponentialMoments.lean`](Papers/arxiv_2505_15253/ExponentialMoments.lean): `lintegral_erealExp_hawkesFunctionalENN_le`, `integrable_exp_mul_hawkesFunctional`, `integral_exp_mul_hawkesFunctional_le`, `integral_exp_mul_hawkesFunctional_le_of_div` |
| §2 & §3 Proposition 1 (L196–269) | Hawkes–Oakes cluster construction, backward Volterra exponential martingale, cluster representation | [`ClusterTree.lean`](Papers/arxiv_2505_15253/ClusterTree.lean), [`ClusterLaplace.lean`](Papers/arxiv_2505_15253/ClusterLaplace.lean), [`ClusterSuperposition.lean`](Papers/arxiv_2505_15253/ClusterSuperposition.lean), [`VolterraProcess.lean`](Papers/arxiv_2505_15253/VolterraProcess.lean), [`VolterraMartingale.lean`](Papers/arxiv_2505_15253/VolterraMartingale.lean), [`ClusterRepresentation.lean`](Papers/arxiv_2505_15253/ClusterRepresentation.lean): `ClusterSample`, `poissonClusterMeasure`, `hawkesClusterProcessLaw`, `hawkesClusterPointConfig`, `hawkesClusterPointSet`, `volterraRightM`, `integral_volterraRightM_b_eq_t₀`, `identDistrib_hawkesClusterPointConfig_of_isHawkesProcess` |
| §3 Lemma 1 (L388–405) | Shifted-interval partition inequality for cluster exponential moments | [`ClusterPartition.lean`](Papers/arxiv_2505_15253/ClusterPartition.lean): `IsPoissonCluster`, `tsum_lintegral_exp_clusterCount_sub_one_le`, `tsum_integral_exp_clusterCount_sub_one_le`, `tsum_int_lintegral_exp_clusterFunctionalENN_sub_one_le` |
| §3.1 Lemma 2 (L425–499) | Multitype `Pois(H)`-Galton–Watson finite-depth MGF recursion and Gelfand exponential moment bound | [`BranchingTree.lean`](Papers/arxiv_2505_15253/BranchingTree.lean), [`BranchingTreeMGF.lean`](Papers/arxiv_2505_15253/BranchingTreeMGF.lean), [`BranchingTreeMoments.lean`](Papers/arxiv_2505_15253/BranchingTreeMoments.lean): `IsPoissonGWTree`, `gwLogMGF`, `integral_exp_mul_ulamHarrisClippedCard_eq`, `integral_exp_mul_ncard_le_of_isPoissonGWTree`, `log_integral_exp_mul_ncard_le_div_hawkesXi` |
| Intended-domain witness | Interacting stationary bivariate Hawkes witness (`μ ≡ 1`, `h 1 0 = 2 · 1_{[0,1)}`, `‖H‖_∞ = 2 > 1`, `H ∈ Ge(1/2, 4)`) | [`InteractingWitnessSpace.lean`](Papers/arxiv_2505_15253/InteractingWitnessSpace.lean), [`InteractingWitnessHawkes.lean`](Papers/arxiv_2505_15253/InteractingWitnessHawkes.lean), [`InteractingWitness.lean`](Papers/arxiv_2505_15253/InteractingWitness.lean): `witnessProb`, `witnessProcess`, `isHawkesProcess_witnessProcess`, `isStationaryPointProcess_witnessProcess`, `identDistrib_hawkesClusterPointConfig_witnessProcess`, `integral_exp_mul_hawkesCount_le_rpow_witnessProcess`, `integral_exp_mul_hawkesFunctional_le_witnessProcess` |
