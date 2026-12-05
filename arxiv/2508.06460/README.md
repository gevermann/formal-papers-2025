# A Simple PTAS for Weighted $k$-means and Sensor Coverage

Lean 4 (`v4.36.0`) formalization of **Akash Pareek and Supratim Shit**, *"A Simple PTAS for Weighted $k$-means and Sensor Coverage"* (`arXiv:2508.06460v1`).

## Source & Attribution

- **Title**: *A Simple PTAS for Weighted $k$-means and Sensor Coverage*
- **Author(s)**: Akash Pareek, Supratim Shit
- **Copyright**: Copyright © 2025 Akash Pareek, Supratim Shit (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.06460v1 (`arXiv:2508.06460v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all definitions, foundational lemmas, and headline $k$-means PTAS theorems of `arXiv:2508.06460v1` unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with sharp repairs and compiling counterexamples/disproofs where the preprint's intermediate sampling claims, weighted-centroid candidate rule, or fixed-grid sensor coverage reduction do not hold as written:

- **Proved as stated**: Weighted $D^2$-sampling, weighted irreducibility, Lemma 1 (`lem:differentcenter`), Lemma 2 (`lem:indepSampling`, Inaba et al. 1994), Lemma 3 (`lem:distanceoptimalcenter`), Corollary 1 (`cor:atleastpr1` for `ε ≤ 9 / 10`), Lemma 5 (`lem:prlemma`), and all four headline $k$-means PTAS theorems (Theorem 1, Theorem 3, Theorem 4, and Theorem 5) with explicit `O(n d · 2^{\tilde{O}(k² / ε)})` operation counts via a virtual-multiset weighted $D^2$-sampling algorithm using unweighted candidate means.
- **Repaired with compiling counterexamples**: Lemma 4 (`lem:cost`, sharp bound `ε ≤ 9 / 10` plus universal bound `19 ε / (20 (1 + ε))`, counterexample at `ε = 99 / 100`) and Theorem 6 (`thm:deshpande`, upper bound `H(C) ≤ Δ^w(X, C) + ∑_i J_{G_i|x_i}`, exact cell-aligned identity, converse bound for `η > 0`, and strict-inequality counterexample on `[0, 1]²`).
- **Refuted as stated (with public `0`-`sorry` disproofs)**: Observation 1 (`obs:atleastpr2`), Lemma 6 (`lem:main`), Algorithm 1's weighted-centroid rule (`alg:PTASkmeans`), and the fixed `ε × ε` grid / Algorithm-1 sensor coverage theorems (Theorem 2 and Theorem 7), paired with repaired cell-aligned and fine-grid continuous sensor coverage PTAS theorems.

## Refuted Key Results

The following compiled statements in `arXiv:2508.06460v1` are refuted unconditionally under all standing and local hypotheses via public, `0`-`sorry` Lean 4 theorems on standard Lean axioms:

- **Observation 1 (`obs:atleastpr2`, `main.tex:912-914`, `arXiv:2508.06460v1`)**: Disproved for every `ε ∈ (0, 1)` by `Papers.arxiv_2508_06460.refutation_obs_atLeastPr2` on the 3-point weighted instance `{0, 6, 10} ⊂ ℝ¹` with weights `10⁶, 1, 1000` and `C = (0)`, where the conditional weighted $D^2$-sampling probability of `p = 6` in `O₁` is `36 / 100036 < 1 / 1001 = 1 / W₁`.
- **Lemma 6 (`lem:main`, `main.tex:949-953`, `arXiv:2508.06460v1`)**: Disproved for every `ε ∈ (0, 9 / 10]` and every subset size `M ≥ 1` by `Papers.arxiv_2508_06460.refutation_lemma_main`, showing that no `M`-element sample (tuple or subset) has weighted centroid `G(T)` within factor `1 + ε / 20` of `Δ₁^w(O₁)` (exact success probability `0 < 3 / 4`).
- **Algorithm 1 (`alg:PTASkmeans`, `main.tex:768-786`, `arXiv:2508.06460v1`)**: Disproved for every `ε ∈ (0, 1)` and every sample size `M ≥ 1` by `Papers.arxiv_2508_06460.refutation_algorithm1_weighted_centroid`, showing that every pair of candidate centers formed as weighted centroids of `M`-element samples incurs cost strictly exceeding `(1 + ε) Δ₂^w(P)`.
- **Theorem 2 (`thm:ptassensor`, `main.tex:653-656`, `arXiv:2508.06460v1`) and Theorem 7 (`thm:mainptassensor`, `main.tex:1039-1042`, `arXiv:2508.06460v1`)**: Disproved for every `ε ∈ (0, 1)` and every `M ≥ 1` by `Papers.arxiv_2508_06460.refutation_thm_ptassensor` on the convex square `Z = [0, ε / 2]² ⊆ [0, ε]²` with uniform normalized density `φ ≡ 4 / ε²`, single `ε × ε` grid cell `G₀ = Z`, and `k = 4` sensors, where every Algorithm-1 candidate tuple (and exact discrete minimizer of `Δ^w(X, ·)`) yields `H(C) = ε² / 24 > (1 + ε) · (ε² / 96) ≥ (1 + ε) H(C^o)`.

Downstream results not formalized verbatim as stated (depend on refuted Algorithm 1 / Theorem 2 / Theorem 7): the verbatim Algorithm-1-specific wording of Theorem 2 (`main.tex:653-656`) and Theorem 7 (`main.tex:1039-1042`). The paper's headline weighted $k$-means PTAS statements (Theorems 1, 3, 4, and 5) are mathematically true as stated and are proved unconditionally in `WeightedKMeansPTAS.lean`; repaired cell-aligned and fine-grid continuous sensor coverage PTAS theorems are proved in `SensorCoverage.lean`.

## Formalization Notes

1. **Lemma 4 (`lem:cost`, `main.tex:888-895`, Appendix A `main.tex:1245-1258`, `arXiv:2508.06460v1`)**: The proof in Appendix A relies on `(1 + ε / 20) / (1 - ε / 2) ≤ 1 + ε`, which holds if and only if `ε ≤ 9 / 10`. For `ε = 99 / 100 ∈ (0, 1)`, `Papers.arxiv_2508_06460.counterexample_lemma_cost` exhibits a 4-point weighted instance in `ℝ¹` satisfying all standing and local hypotheses whose uncovered cost share is strictly less than `ε / 2`. `Papers.arxiv_2508_06460.lemma_cost_universal` proves the exact universal lower bound `19 ε / (20 (1 + ε))` for all `ε ≥ 0`, and `Papers.arxiv_2508_06460.lemma_cost_repaired` recovers the stated `ε / 2` bound sharply for all `0 ≤ ε ≤ 9 / 10` (sufficient for `ε' = min (ε / ((1 + ε / 2) k)) (1 / 2) ≤ 1 / 2` in the PTAS reduction).
2. **Observation 1 (`obs:atleastpr2`, `main.tex:912-914`, `arXiv:2508.06460v1`)**: Conditional weighted $D^2$-sampling within a cluster `O_l` weights each point `p ∈ O_l` by `w_p · d(p, C)²`, so a unit-weight point closer to `C` than a heavily weighted point in the same cluster can have conditional probability strictly smaller than `1 / W_l`. `Papers.arxiv_2508_06460.refutation_obs_atLeastPr2` verifies this for every `ε ∈ (0, 1)`.
3. **Weighted centroids in Algorithm 1 (`alg:PTASkmeans`, `main.tex:768-786`) and Lemma 6 (`lem:main`, `main.tex:949-953`, `arXiv:2508.06460v1`)**: Algorithm 1 selects candidate centers as the *weighted* centroid `G(T)` of size-`M` samples `T` drawn via weighted $D^2$-sampling. On a cluster `O₁` combining one heavy point `q` of weight `R` with `R` unit-weight points at distance `1`, any fixed-size sample `T` containing `q` places `G(T)` within `O(M / R)` of `q`, while any sample omitting `q` places `G(T)` among the unit-weight points, preventing `G(T)` from approaching the true cluster centroid (`Papers.arxiv_2508_06460.refutation_lemma_main`, `Papers.arxiv_2508_06460.refutation_algorithm1_weighted_centroid`). In `VirtualMultiset.lean` and `WeightedKMeansPTAS.lean`, replacing the weighted centroid of `T` by the *unweighted* arithmetic mean of a size-`M` multiset from the sampled points together with copies of previously selected centers (following Jaiswal, Kumar, and Sen 2014's virtual-multiset analysis adapted to arbitrary positive weights) yields an unconditional weighted $D^2$-sampling PTAS proving Theorems 1, 3, 4, and 5.
4. **Theorem 6 (`thm:deshpande`, `main.tex:1027-1029`, `arXiv:2508.06460v1`)**: The parallel-axis decomposition gives exact equality `H(C) = Δ^w(X, C) + ∑_i J_{G_i|x_i}` for the cell-aligned objective (`deshpande_cellAligned_eq`) or whenever every grid cell `G_i` lies inside a single Voronoi region (`deshpande_eq_of_cell_aligned`). For the continuous Voronoi objective `H(C)` in general, only the upper bound `H(C) ≤ Δ^w(X, C) + ∑_i J_{G_i|x_i}` holds unconditionally (`deshpande_upper_bound`), with strict inequality `5 / 48 < 11 / 48` whenever a cell straddles a Voronoi bisector (`counterexample_deshpande_strict_ineq`). We also prove the converse inequality `Δ^w(X, C) ≤ (1 + η) H(C) + (1 + 1 / η) ∑_i J_{G_i|x_i}` for all `η > 0` (`deshpande_lower_bound`).
5. **Sensor Coverage PTAS (Theorem 2, `main.tex:653-656`; Theorem 7, `main.tex:1039-1042`, `arXiv:2508.06460v1`)**: A fixed `ε × ε` grid independent of `H(C^o)` can cover the entire region `Z = [0, ε / 2]²` with a single cell whose moment of inertia `ε² / 24` dominates `H(C^o) ≤ ε² / 96`, causing even an exact weighted $k$-means minimizer on `X` to incur a constant-factor error `4 > 1 + ε` (`refutation_thm_ptassensor`). Under the fine-grid condition `∑_i J_{G_i|x_i} ≤ (ε² / 36) H(C^o)` (`0 < ε ≤ 1`), running `weightedKMeansPTASPMF` at accuracy `ε / 4` yields a genuine `(1 + ε)`-approximation to continuous sensor coverage with probability at least `1 - exp (-1)` (`sensorCoverage_ptas_repaired`), and for cell-aligned coverage cost no inertia bound is required (`sensorCoverage_cellAligned_ptas`).
6. **Non-vacuity witnesses**: `standingHypotheses_nonvacuous`, `weightedKMeansPTAS_nonvacuous`, and `sensorCoverage_ptas_repaired_nonvacuous` certify that the standing hypotheses of the irreducible analysis, headline weighted $k$-means PTAS, and fine-grid sensor coverage PTAS are jointly satisfiable on non-degenerate Euclidean instances.

## Formalization Coverage

| Paper item | Source (`main.tex`) | Status | Lean declaration(s) |
| :--- | :--- | :--- | :--- |
| Weighted $k$-means objective & centroid | `677–684` | Formalized | `weightedWeight`, `weightedCentroid`, `weightedCostOne`, `weightedCost`, `optWeightedCost` |
| Weighted $D^2$-sampling | `685–696` | Formalized | `weightedInitPMF`, `weightedD2PMF`, `weightedD2StepPMF`, `weightedD2SeqPMF` |
| Weighted irreducibility | `701–704` | Formalized | `IsWeightedIrreducible`, `isWeightedIrreducible_iff` |
| Lemma 1 (`lem:differentcenter`) | `712–716` | Formalized | `weightedCostOne_eq_centroid_add`, `unweightedCostOne_eq_centroid_add` |
| Lemma 2 (`lem:indepSampling`) | `735–738` | Formalized | `lemma_indepSampling`, `inaba_weighted_sampling` |
| Algorithm 1 (`alg:PTASkmeans`) | `768–786` | Refuted / Replaced | `Alg1CandidateCenter`, `refutation_algorithm1_weighted_centroid`, `jksBranchPMF`, `weightedKMeansPTASPMF` |
| Lemma 3 (`lem:distanceoptimalcenter`) | `857–859` | Formalized | `lemma_distanceOptimalCenter` |
| Lemma 4 (`lem:cost`) | `888–895` | Repaired + CEx | `lemma_cost_universal`, `lemma_cost_repaired`, `counterexample_lemma_cost` |
| Corollary 1 (`cor:atleastpr1`) | `901–907` | Formalized | `corollary_atLeastPr1`, `exists_uncovered_cluster_ge_eps_div_two_k` |
| Observation 1 (`obs:atleastpr2`) | `912–914` | Refuted | `refutation_obs_atLeastPr2` |
| Lemma 5 (`lem:prlemma`) | `920–929` | Formalized | `nullMixPMF`, `pmf_nullMix_good_subtuple`, `lemma_prlemma` |
| Lemma 6 (`lem:main`) | `949–953` | Refuted / Replaced | `refutation_lemma_main`, `jks_step_progress` |
| Theorem 3 (Theorem 1 of JKS12) | `966–968` | Formalized | `theorem_thm1`, `theorem_thm1_weighted` |
| Theorem 4 (Theorem 2 of JKS12) | `970–972` | Formalized | `theorem_thm2` |
| Theorem 5 (`thm:mainptaskmeans`) | `976–978` | Formalized | `theorem_mainptaskmeans`, `weightedKMeansPTASOps_le_bound` |
| Theorem 1 (`thm:ptaskmeans`) | `642–646` | Formalized | `theorem_ptaskmeans` |
| Theorem 6 (Theorem 2 of Deshpande 2014) | `1027–1029` | Repaired + CEx | `deshpande_cellAligned_eq`, `deshpande_upper_bound`, `deshpande_eq_of_cell_aligned`, `deshpande_lower_bound`, `counterexample_deshpande_strict_ineq` |
| Theorems 2 and 7 (`thm:ptassensor`, `thm:mainptassensor`) | `653–656`, `1039–1042` | Refuted + Repaired | `refutation_thm_ptassensor`, `sensorCoverage_cellAligned_ptas`, `sensorCoverage_ptas_repaired` |

## Module Structure

- `Papers/arxiv_2508_06460.lean` — Top-level umbrella importing all six submodules.
- `Papers/arxiv_2508_06460/Defs.lean` — Core clustering objectives, optimal clusterings, Lemma 1, irreducibility, weighted $D^2$-sampling `PMF`s, and Algorithm 1 candidate predicates.
- `Papers/arxiv_2508_06460/Sampling.lean` — Finite-`PMF` Markov/variance bounds, Lemma 2 (Inaba et al. 1994), null-mixed sampling, and Lemma 5.
- `Papers/arxiv_2508_06460/IrreducibleAnalysis.lean` — Lemma 3, Lemma 4 (universal bound, sharp repair, counterexample), Corollary 1, and refutations of Observation 1, Lemma 6, and Algorithm 1.
- `Papers/arxiv_2508_06460/VirtualMultiset.lean` — Nearest-center virtual shift bounds, rejection coupling kernel, and single-step weighted $D^2$-sampling progress.
- `Papers/arxiv_2508_06460/WeightedKMeansPTAS.lean` — Branching-tree PTAS, amplification, irreducibility reduction, explicit operation-count bounds, and headline Theorems 1, 3, 4, and 5.
- `Papers/arxiv_2508_06460/SensorCoverage.lean` — Continuous Voronoi coverage cost, Deshpande's reduction (exact cell-aligned identity, upper/converse bounds, strict-inequality counterexample), refutation of Theorems 2 and 7, and repaired sensor coverage PTAS theorems.

## Upstream Reuse

- **`Mathlib`**: `EuclideanSpace`, `Finset.centerMass`, `Finset.centroid`, `PMF`, `MeasureTheory` Lebesgue/Bochner/interval integrals, `Real.exp`, `Real.log`, `Real.rpow`.
- **`Cslib`**: `Cslib.Probability.PMF.uniformOfFintype` (`Cslib.Probability.PMF`).
- **`CslibFrontier`**: Product `PMF`s (`CslibFrontier.Probability.Product`: `pi`, `pi_bind`, `pi_map_eval`, `pi_uniformOfFintype`), lower-tail Chernoff bound (`CslibFrontier.Probability.Chernoff`: `pi_sum_le_one_sub_mul`), `PMF` event/expectation helpers (`CslibFrontier.Probability.PMF.{Event,Expect,ToReal}`), and elementary log bound (`CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds`: `Real.le_log_one_add_of_nonneg`).
