# 1.64-Approximation for Chromatic Correlation Clustering via Chromatic Cluster LP

Lean 4 (`v4.36.0`) formalization of Dahoon Lee, Chenglin Fan, and Euiwoong Lee, *1.64-Approximation for Chromatic Correlation Clustering via Chromatic Cluster LP* (`arXiv:2507.15417v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, zero `admit`, and zero custom axioms or megatheorems.

## Source & Attribution

- **Title**: *1.64-Approximation for Chromatic Correlation Clustering via Chromatic Cluster LP*
- **Author(s)**: Dahoon Lee, Chenglin Fan, Euiwoong Lee
- **Copyright**: Copyright © 2025 Dahoon Lee, Chenglin Fan, Euiwoong Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.15417 (`arXiv:2507.15417v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all definitions, algorithms (as finite `PMF` distributions and explicit combinatorial constructions), propositions, lemmas, claims, and theorems in `arXiv:2507.15417v1` (`main.tex`) inside `namespace Papers.arxiv_2507_15417`, exported through `Papers/arxiv_2507_15417.lean`.

The formalization establishes:

1. **Binary-function representation & Hamming identities** (`Defs.lean`): `CCCLabel`, `CCCInstance`, `ChromaticClustering`, `NonSingletonColoredPartition` bijection (Proposition 1), row Hamming distances `d0` and `d0K`, and Propositions 2, 3, and 4.
2. **Chromatic Cluster LP & rounding algorithms** (`ClusterLP.lean`, `ClusterRounding.lean`, `PivotRounding.lean`, `TriangleAnalysis.lean`):
   - Standard LP and Chromatic Cluster LP (`ClusterLPSol.Feasible`), strong triangle inequality (Equation (17)), integral embeddings, and LP optimality.
   - Algorithm 1 (`clusterBasedRounding`) with exact per-edge violation probabilities and `2`-approximation relative to the Cluster LP (`clusterBasedRounding_expect_obj_le`).
   - Algorithm 2 (`pivotBasedRounding`), Algorithm 3 (`clusterPivotMix`), a self-contained `3`-approximation (`exists_three_approx_clustering`), the general triangle-charging reduction (Lemma 1, `clusterPivotMix_expect_obj_le_of_tri`), and the full `18 / 11` greedy triangle analysis (Lemma 2 and Claim 1, `greedy_triangle_eighteen_elevenths`, `clusterPivotMix_expect_obj_le_eighteen_elevenths`).
3. **Construction of a `(1 + ε)`-approximate Chromatic Cluster LP solution** (`Atoms.lean`, `Preclustering.lean`, `LocalPseudoDist.lean`, `RaghavendraTan.lean`, `BSCLP.lean`, `ClusterSampling.lean`, `ClusterLPSolution.lean`):
   - Algorithm 4 (`constructAtoms`) and Lemmas 3, 4, and 5 (`β = 1 / 10`; chromatic extensions of Lemmas 66, 67, and 68 of Cao et al.).
   - Algorithm 5 (`conceptualSplit1`), repaired color-blind admissible edges (`posWeight`, `posDeg`, `admissibleEdges`), repaired Lemmas 6, 7, and 8 (chromatic extensions of Lemmas 70, 72, and 74 of Cao et al.), and Theorem 4 (`exists_preclustering`).
   - Local pseudo-distributions (`LocalPseudoDist`), Möbius inversion, and a self-contained proof of the Raghavendra–Tan (2012) / Lemma 9 correlated-rounding theorem (`raghavendraTan_exists`) built on `CslibFrontier.Probability` mutual information and Pinsker bounds.
   - Algorithm 6 (`conceptualSplit2`), bounded chromatic sub-cluster LP (`BSCLPFeasible`), and compactness existence of an optimal solution (`exists_optimal_bsclp`).
   - Algorithm 7 (`sampleSingleCluster`), Proposition 5, Lemma 10, Lemma 11, and Lemma 12 (including the color-summed total error bound `emptyTotal_mul_sum_pairErrTotal_le` with no `|L|` factor).
   - Algorithm 8 (`clusterLPSolOfSamples`), Claim 21 of Cao et al. (`prefixTrunc_sdiff_inter_le`), Lemma 13 (`chernoff_good_sample_pool`, built on `CslibFrontier.Probability.Chernoff`), and Theorem 2 (`exists_near_optimal_clusterLP`).
4. **Headline guarantees & joint non-vacuity** (`Main.lean`):
   - Theorem 1 (`main_approximation_theorem`: `(18 / 11 + ε)`-approximation in expectation; `main_approximation_1_64`: literal `1.64`-approximation; `exists_clustering_obj_le_eighteen_elevenths_add`: deterministic existence corollary).
   - Theorem 3 (`clusterBasedRounding_two_add_eps_approx`: `(2 + ε)`-approximation in expectation).
   - Concrete frustrated 3-vertex, 2-color joint non-vacuity witness (`main_theorems_nonvacuous`).
5. **Counterexamples for source discrepancies** (`PreclusteringCounterexamples.lean`, `Lemma72Counterexample.lean`): compiling `0`-`sorry` witnesses under standard Lean axioms for all four discrepancies documented in `## Formalization Notes`.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2507_15417.lean` | Thin root module exporting all 15 submodules |
| `Papers/arxiv_2507_15417/Defs.lean` | `CCCLabel`, `CCCInstance`, `ChromaticClustering`, `nonSingletonColoredPartitionEquiv`, `d0`, `d0K`, `obj`, `opt`, Propositions 1–4 |
| `Papers/arxiv_2507_15417/ClusterLP.lean` | `StandardLPSol`, `StandardLPFeasible`, `ClusterLPSol`, `ClusterLPSol.Feasible`, strong triangle inequality, integral embeddings |
| `Papers/arxiv_2507_15417/ClusterRounding.lean` | `pmfExpect`, Algorithm 1 (`clusterBasedRounding`), exact violation probabilities, `clusterBasedRounding_expect_obj_le` |
| `Papers/arxiv_2507_15417/PivotRounding.lean` | `RoundingFuncs`, `greedyRoundingFuncs`, Algorithm 2 (`pivotBasedRounding`), Algorithm 3 (`clusterPivotMix`), `exists_three_approx_clustering` |
| `Papers/arxiv_2507_15417/TriangleAnalysis.lean` | `chargeG`, `chargeH`, `triALG`, `triLP`, `clusterPivotMix_expect_obj_le_of_tri`, `greedy_triangle_eighteen_elevenths`, `clusterPivotMix_expect_obj_le_eighteen_elevenths` |
| `Papers/arxiv_2507_15417/Atoms.lean` | Algorithm 4 (`constructAtoms`), `obj_constructAtoms_le`, `d0_lt_beta_mul_card_of_atom`, `isOptimal_le_constructAtoms` |
| `Papers/arxiv_2507_15417/Preclustering.lean` | Algorithm 5 (`conceptualSplit1`), `colorWeight`/`colorDeg`, repaired `posWeight`/`posDeg`/`admissibleEdges`, `repaired_lemma70`, `repaired_lemma72`, `card_admissibleN2_sdiff_le`, `exists_preclustering` |
| `Papers/arxiv_2507_15417/LocalPseudoDist.lean` | `LocalPseudoDist`, Möbius inversion `sum_localMass_of_subset`, `localDistSet`, `localDistTuple`, atom constancy |
| `Papers/arxiv_2507_15417/RaghavendraTan.lean` | Pinsker covariance bound, chain rule for conditional mutual information, seeded rounding, `raghavendraTan_exists` |
| `Papers/arxiv_2507_15417/BSCLP.lean` | Algorithm 6 (`conceptualSplit2`), `BSCLPSol`, `BSCLPFeasible`, `bsclpOfClustering`, compactness existence `exists_optimal_bsclp` |
| `Papers/arxiv_2507_15417/ClusterSampling.lean` | Proposition 5 (`bsclp_sum_div_size_eq_emptyTotal`), Algorithm 7 (`sampleSingleCluster`), Lemmas 10, 11, and 12 (`emptyTotal_mul_sum_pairErrTotal_le`) |
| `Papers/arxiv_2507_15417/ClusterLPSolution.lean` | Algorithm 8 (`clusterLPSolOfSamples`), Claim 21 of Cao et al. (`prefixTrunc_sdiff_inter_le`), Lemma 13 (`chernoff_good_sample_pool`), Theorem 2 (`exists_near_optimal_clusterLP`) |
| `Papers/arxiv_2507_15417/PreclusteringCounterexamples.lean` | Counterexamples to raw-partition bijection (Proposition 1), Lemma 6 & Equation (28), and `s ≤ r` BSCLP |
| `Papers/arxiv_2507_15417/Lemma72Counterexample.lean` | Counterexample to color-specific Lemma 7 |
| `Papers/arxiv_2507_15417/Main.lean` | Theorem 1 (`main_approximation_theorem`, `main_approximation_1_64`), Theorem 3 (`clusterBasedRounding_two_add_eps_approx`), `main_theorems_nonvacuous` |

## Mapping from Source Paper to Lean Declarations

| Source item (`arXiv:2507.15417v1`) | Lean declaration (`Papers.arxiv_2507_15417.*`) |
| :--- | :--- |
| Theorem 1 (Main result) | `main_approximation_theorem`, `main_approximation_1_64`, `exists_clustering_obj_le_eighteen_elevenths_add` |
| Theorem 2 (Near-optimal Chromatic Cluster LP solution) | `exists_near_optimal_clusterLP` |
| Algorithm 1 (Cluster-Based Rounding) | `clusterBasedRounding` |
| Theorem 3 (`(2 + ε)`-approximation via Algorithm 1) | `clusterBasedRounding_expect_obj_le`, `clusterBasedRounding_two_add_eps_approx` |
| Algorithm 2 (Pivot-Based Rounding) | `pivotBasedRounding` |
| Algorithm 3 (Cluster/Pivot-based Rounding) | `clusterPivotMix` |
| Proposition 1 (Chromatic Clustering as a Binary Function) | `nonSingletonColoredPartitionEquiv` (counterexample to raw colored partitions: `binaryFunction_not_injective_on_coloredPartitions`) |
| Definitions `Φ_v`, `d₀`, `d₀^K`, `C ∈ Φ`, `Φ(S)` (Section 2.3) | `ChromaticClustering.row`, `d0`, `d0K`, `ChromaticClustering.clusters`, `ChromaticClustering.clusterLabel` |
| Propositions 2, 3, and 4 (Hamming objective identities) | `obj_eq_half_sum_d0`, `obj_sub_obj_of_diff_subset`, `d0_sub_d0` |
| Lemma 1 (Triangle reduction for Algorithm 3) | `clusterPivotMix_expect_obj_le_of_tri` |
| Definition `ALG(uvw)`, `LP(uvw)` (Section 3) | `triALG`, `triLP` |
| Lemma 2 & Claim 1 (`18 / 11` greedy triangle analysis) | `greedy_triangle_eighteen_elevenths`, `clusterPivotMix_expect_obj_le_eighteen_elevenths`, `triALG_le_triLP_of_eq_zero`, `triLP_nonneg` |
| Theorem 4 (Chromatic preclustering) | `exists_preclustering` |
| Algorithm 4 (Constructing atoms) | `constructAtoms` |
| Lemmas 3, 4, and 5 (Chromatic extensions of Lemmas 66–68 of Cao et al.) | `obj_constructAtoms_le`, `d0_lt_beta_mul_card_of_atom`, `isOptimal_le_constructAtoms` |
| Algorithm 5 (Conceptual Construction - 1) | `conceptualSplit1`, `conceptualSplit1_properties` |
| Lemma 6 & Equation (28) (Chromatic extension of Lemma 70 of Cao et al.) | `repaired_lemma70` (counterexample to color-specific statement: `lemma70_colorSpecific_counterexample`) |
| Lemma 7 (Chromatic extension of Lemma 72 of Cao et al.) | `repaired_lemma72` (counterexample to color-specific statement: `lemma72_colorSpecific_counterexample`) |
| Lemma 8 (Chromatic extension of Lemma 74 of Cao et al.) | `card_admissibleN2_sdiff_le`, `card_admissibleEdges_le` |
| Algorithm 6 (Conceptual Construction - 2) & BSCLP (Section 4.2) | `conceptualSplit2`, `BSCLPFeasible`, `exists_optimal_bsclp` (counterexample to `s ≤ r`: `bsclp_size_le_r_infeasible_counterexample`) |
| Algorithm 7 (Sampling Single Cluster) | `seedTriplePMF`, `sampleSingleCluster` |
| Lemma 9 (Raghavendra–Tan / extension of Lemma 16 of Cao et al.) | `raghavendraTan_exists`, `sampleCondCluster_spec` |
| Proposition 5 (`∑ y_u^{s,c} / s = y_∅`) | `bsclp_sum_div_size_eq_emptyTotal` |
| Lemma 10 (Chromatic extension of Lemma 17 of Cao et al.) | `sampleSingleCluster_prob_mem` |
| Lemma 11 (Chromatic extension of Lemma 18 of Cao et al.) | `sampleSingleCluster_prob_pair_color_abs_sub`, `sampleSingleCluster_prob_pair_color_le`, `sampleSingleCluster_prob_pair_le`, `sampleSingleCluster_prob_sep_color_le` |
| Lemma 12 (Chromatic extension of Lemma 19 of Cao et al.) | `sum_pairErrColorWeighted_le`, `emptyTotal_mul_sum_pairErrTotal_le` |
| Algorithm 8 (Constructing Chromatic Cluster LP solution) | `clusterLPSolOfSamples`, `clusterLPSolOfSamples_feasible` |
| Lemma 13 (Chernoff concentration for sample pool) | `chernoff_good_sample_pool` |
| Prefix truncation (Section 4.4 / Claim 21 of Cao et al.) | `prefixTrunc_sdiff_inter_le`, `clusterLPSolOfSamples_xe_le`, `clusterLPSolOfSamples_sum_one_sub_xe_le` |

## Upstream Dependencies Reused

In addition to `Mathlib`, the formalization directly imports upstream probability and information-theory modules from `CslibFrontier`:

- `CslibFrontier.Probability.MutualInformation` (`mutualInfo`, `condMutualInfo`, `mutualInfo_map`, `condMutualInfo_map`, `condMutualInfo_pair_eq_add`)
- `CslibFrontier.Probability.Divergence` (`klDiv`, `klDiv_nonneg`, `toMeasure_bind_pair`)
- `CslibFrontier.Probability.Entropy` (`entropy`, `entropy_le_log_card`)
- `CslibFrontier.Probability.Conditioning` (`cond`, `cond_apply`)
- `CslibFrontier.Probability.Product` (`pi`, `pi_apply`)
- `CslibFrontier.Probability.StatisticalDistance` (`pinsker_tvDist`)
- `CslibFrontier.Probability.Chernoff` (`pi_sum_le_one_sub_mul`, `pi_sum_ge_one_add_mul_of_le_one`)
- `CslibFrontier.Probability.PMF.Event` (`toOuterMeasure_toReal_add_compl`, `toOuterMeasure_toReal_pos_iff`, `toOuterMeasure_ne_top`)

## Formalization Notes

### Source Discrepancies and Mathematical Refinements

During formalization of `arXiv:2507.15417v1`, four local statements in the source preprint (`main.tex`) required small, faithful mathematical refinements so that the main theorems (Theorems 1, 2, and 4) hold unconditionally for all finite instances. Each literal statement is witnessed by a public `0`-`sorry` counterexample under standard Lean axioms satisfying all standing hypotheses of the paper:

1. **Singleton colors in the binary-function bijection (Proposition 1, Section 2.3)**: Proposition 1 (*Chromatic Clustering as a Binary Function*) states a one-to-one correspondence between raw colored partitions `(𝒞, Φ : 𝒞 → L)` (where every cluster carries a color in `L`) and symmetric functions `Φ : V × V → L ∪ {0, γ}`. When `|L| ≥ 2`, two distinct colored partitions differing only on the color of a singleton cluster induce the same binary function, witnessed by `Papers.arxiv_2507_15417.binaryFunction_not_injective_on_coloredPartitions` on `V = Fin 1`, `L = Fin 2`. Restricting colors to non-singleton clusters (`|C| ≥ 2`, consistent with the paper's own convention `Φ(S) = max Φ(C²)` in Section 2.3) restores an exact equivalence, formalized as `Papers.arxiv_2507_15417.nonSingletonColoredPartitionEquiv`.
2. **Color-specific normalized degrees in Equation (28) and Lemma 6 (Section 4.1)**: Equation (28) treats edges of colors `c' ≠ c` as contributing `-1` to `d₀^{K_u}(φ_x, c · χ_{K_u}) - d₀^{K_u}(φ_x, c · χ_C)`, whereas such edges disagree with both `c · χ_{K_u}` (since `c' ≠ γ`) and `c · χ_C` (since `c' ≠ c`), contributing `0`. Under all standing hypotheses of Section 4.1 (`IsOptimal φ Φ*`, `obj φ Φ3 ≤ 3 * opt φ`, `Φ^p = constructAtoms φ Φ3 (1 / 10)`, `Φ₁* = conceptualSplit1 φ Φ^p (1 / 10) Φ*`), `Papers.arxiv_2507_15417.lemma70_colorSpecific_counterexample` constructs a 35-vertex, 2-color instance where `Φ₁*(u, v) = color 0` and `v ∉ K_u`, yet Equation (28) evaluates to `4 ≤ -8` (false) and Lemma 6 evaluates to `w_u^0 = 3 > 3.4 = (1 / 10) w_v^0` (false). Replacing `w_{uv}^c` with color-blind normalized positive weights `posWeight` (counting all positive edges `φ(x, y) ≠ γ`) restores the exact proof and bounds in `Papers.arxiv_2507_15417.repaired_lemma70`.
3. **Color-specific common-neighbor sum in Lemma 7 (Section 4.1)**: For the same reason, two vertices `u, v` co-clustered with color `0` in `Φ₁*` can have disjoint color-`0` neighborhoods in `W` while both being kept in the cluster by edges of color `1`. Under all standing hypotheses (`IsOptimal φ Φ*`, `obj φ Φ3 ≤ 3 * opt φ`, `Φ^p = constructAtoms φ Φ3 (1 / 10)`, `Φ₁* = conceptualSplit1 φ Φ^p (1 / 20) Φ*`), `Papers.arxiv_2507_15417.lemma72_colorSpecific_counterexample` constructs an 8-vertex, 2-color instance where `Φ₁*(u, v) = color 0` and `v ∉ K_u`, yet `∑_p w_{up}^0 w_{vp}^0 = 0`, refuting `> ε (w_u^0 + w_v^0)` for every `ε > 0`. Using the color-blind weights `posWeight` and `posDeg` repairs Lemma 7 (`Papers.arxiv_2507_15417.repaired_lemma72`), Lemma 8 (`Papers.arxiv_2507_15417.card_admissibleN2_sdiff_le`), and Theorem 4 (`Papers.arxiv_2507_15417.exists_preclustering`), yielding a single color-blind admissible edge set `admissibleEdges` (`Ẽ²`) of size `≤ (3606 / ε²) * opt(φ)` and eliminating any `|L|` factor in Lemma 12 (`Papers.arxiv_2507_15417.emptyTotal_mul_sum_pairErrTotal_le`).
4. **Cluster-size upper bound `s ≤ r` in the Bounded Chromatic Sub-Cluster LP (Section 4.2)**: Restricting the cluster-size index `s` in the BSCLP to `s ≤ r` renders the LP infeasible whenever a cluster or atom has size exceeding `r`. For every `r ≥ 1`, `Papers.arxiv_2507_15417.bsclp_size_le_r_infeasible_counterexample` exhibits the monochromatic clique of size `r + 1`, whose unique optimal clustering `Φ^p` satisfies `constructAtoms φ Φ^p (1 / 10) = Φ^p` while admitting no nonnegative solution `y` supported on `1 ≤ s ≤ r` satisfying `vertex_one`, Constraint (33), and `atom_preserve`. Allowing cluster sizes `1 ≤ s ≤ |V|` while keeping subset sizes bounded by `|S| ≤ r` preserves the polynomial LP dimension (`≤ |V| · |L| · ∑_{j ≤ r} C(|V|, j)`) and makes `bsclpOfClustering` feasible for every `Φ₂` from Algorithm 6 (`Papers.arxiv_2507_15417.bsclpOfClustering_feasible`).

### Modeling Notes

- **Probability & approximation guarantees**: Randomized Algorithms 1, 2, 3, and 7 are formalized as exact finite `PMF` distributions (`Mathlib.Probability.ProbabilityMassFunction.Basic`), and expected disagreement cost is formalized via finite expectation `pmfExpect`. Runtime complexity bounds (such as polynomial/PTAS time in `n` and `|L|`) are outside the logical scope of the Lean statements, which establish the exact probabilistic, feasibility, concentration, and approximation-ratio guarantees for every finite instance `φ : CCCInstance V L`.
- **Self-contained 3-approximation**: Algorithm 4 takes as input an `O(1)`-approximation to CCC. Rather than axiomatizing an external constant-factor algorithm, `PivotRounding.lean` proves a self-contained `3`-approximation (`Papers.arxiv_2507_15417.exists_three_approx_clustering`) by rounding an optimal solution of the standard CCC LP (`exists_optimal_standardLPSol`), keeping the entire formalization strictly under standard Lean axioms.
