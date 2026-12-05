# MOMENTI: Scalable Motif Mining in Multidimensional Time Series

Lean 4 (`v4.36.0`) formalization of Matteo Ceccarello, Francesco Pio Monaco, and Francesco
Silvestri, *MOMENTI: Scalable Motif Mining in Multidimensional Time Series* (`arXiv:2502.14446`).

All definitions, algorithms, lemmas, theorems, corollaries, counterexamples, and sharp repairs are
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Three literal
statements in `arXiv:2502.14446` (Lemmas 5.3–5.4 for `d ≥ 2`, the `d ≥ 2` and small-`r` steps in
Theorem 5.5, and the literal bound in Lemma 6.1) admit concrete counterexamples under the paper's
stated hypotheses; each is documented with compiling counterexample theorems and sharp repairs in
[Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *MOMENTI: Scalable Motif Mining in Multidimensional Time Series*
- **Author(s)**: Matteo Ceccarello, Francesco Pio Monaco, Francesco Silvestri
- **Copyright**: Copyright © 2025 Matteo Ceccarello, Francesco Pio Monaco, Francesco Silvestri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.14446 (`arXiv:2502.14446`); DOI: https://doi.org/10.14778/3748191.3748208
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

The formalization builds directly on `Mathlib` and upstream `Cslib` / `CslibFrontier` libraries:

- **LSH & Discretized Random Projections (`Cslib.Probability`, `Cslib.DataStructure.NearNeighbor`)**:
  `Cslib.Probability.IsLocalitySensitive`, `andHash`, `sCurve`, `measureCollisionProb`,
  `measureOrCollisionProb`, `uniformInterval`, `p2StableHash`, `p2StableProb`,
  `p2StableProb_eq_sub`, `p2StableProb_eq_integral`, `measureCollisionProb_p2StableHash`,
  `isLocalitySensitive_p2StableHash`, and `Cslib.DataStructure.NearNeighbor.rho`.
- **FFT Cyclic Convolution & Verified Query Cost (`Cslib.Algorithm.FFT`, `Cslib.Query.FFT`,
  `Cslib.Computation.FreeM`)**: `Cslib.cyclicConv`, `Cslib.Query.fftMul`,
  `Cslib.Query.eval_fftMul`, `Cslib.Query.countQueries_fftMul_le`, `Cslib.FreeM.eval_mOfFn`, and
  `Cslib.FreeM.cost_mOfFn`.

## Module Overview

All declarations live under `namespace Papers.arxiv_2502_14446` and are re-exported by
`Papers/arxiv_2502_14446.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2502_14446/Defs.lean` | Section 3.1 time-series/motif definitions (`zNormDist`, `distD`, `dimsD`, `distDMax`, `topKSet`, `nonOverlappingTopK`) and Section 3.2 DRP LSH (`drpHash`, `drpCollisionProb`, `drpCollisionProb_eq_paper_formula`, `exists_r_lshRho_p2Stable_lt_inv`, `exists_r_lshRho_p2Stable_gt_inv`). |
| `Papers/arxiv_2502_14446/Algorithm.lean` | Section 4 executable Algorithms 1 & 2 (`momentiRun`, `stopBound`, `stopCond`), Lemma 5.1 (`lemma_collision_probability`), and Lemma 5.2 (`lemma_stop`). |
| `Papers/arxiv_2502_14446/Correctness.lean` | Section 5.1 Lemmas 5.3 & 5.4 (unconditional for `d = 1`, conditional on `distDMax`-monotonicity, repaired for all `1 ≤ d ≤ D`), concrete `d = 2` counterexample (`counterexample_literal_lemma_topk`), and joint non-vacuity (`nonvacuity_momenti_correctness`). |
| `Papers/arxiv_2502_14446/Complexity.lean` | Section 5.2 contrast (`contrast`) & Theorem 5.5 (`theorem_expected_dist_comps_*`), Section 6.2 duplicate-skipping telescoping (`dedupPairEvaluations_eq_indicator`, `integral_actualDistCompsUpTo_eq_lt`), `d = 2` `p_{ab}` counterexample (`counterexample_pab_lt_true_prob`), Section 5.3 FFT hash construction Lemma 5.6 (`lemma_line3_hash_construction_time`), Theorem 5.7 (`theorem_space_complexity`), and non-vacuity (`nonvacuity_complexity_bounds`). |
| `Papers/arxiv_2502_14446/TensoringFormulas.lean` | Section 6.1 interleaved prefix lengths (`leftPrefixLen`, `rightPrefixLen`), literal Lemma 6.1 bound (`paperTensorBound`), and sharp inclusion-exclusion repair (`tensorMissBound`) with monotonicity proofs (`tensorMissBound_anti_prob`, `tensorMissBound_anti_iter`). |
| `Papers/arxiv_2502_14446/Tensoring.lean` | Tensored product probability space (`TensorSeeds`, `tensorMeasure`), exact `D = d = 1` closed form (`prob_tensorMissedUpTo_dim_one`), and sharp repaired Lemma 6.1 (`lemma_stop_tensoring_repaired`). |
| `Papers/arxiv_2502_14446/TensoringCorrectness.lean` | Three concrete counterexamples disproving literal Lemma 6.1 (`counterexample_lemma_stop_tensoring_*`), preservation of Lemmas 5.3 & 5.4 under tensoring (`lemma_topk_tensor_*`, `lemma_topkdip_tensor_*`), Corollary 5.6.1 (`corollary_line3_tensoring_time`), tensored space complexity (`TensoredHashIndex.entryCount_le`), and non-vacuity (`nonvacuity_tensoring`). |

## Source-to-Lean Correspondence

All line numbers refer to `main.tex` (`arXiv:2502.14446`). Every Lean identifier below is in
`namespace Papers.arxiv_2502_14446`.

| Source item (`main.tex`) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| §3.1 Time series & subsequence (`L296–302`) | `TimeSeries`, `subseq` | Faithful |
| §3.1 z-normalized Euclidean distance (`L303–315`, `eq:zned`) | `subseqMean`, `subseqStd`, `zNormalize`, `zNormDist`, `zNormDist_eq_sqrt_sum`, `zNormalize_affine`, `zNormDist_sq_eq` | Faithful |
| §3.1 Univariate motif & trivial match (`L316–326`) | `IsTrivialMatch`, `IsNonTrivialMatch`, `SubseqPair`, `validPairs`, `card_validPairs_le_choose`, `IsUniMotif` | Faithful |
| §3.1 Multidimensional time series & subsequence (`L330–337`) | `MultiTimeSeries`, `multiSubseq`, `subseqDimDist` | Faithful |
| §3.1 `d`-dimensional distance, `dims_d`, `dist_d^max` (`L347–375`, `def:distdims`) | `dimSubsets`, `distD`, `IsMinDimSubset`, `dimsD`, `distDMax`, `distDMax_eq_of_isMin`, `distDMax_le_distD`, `distDMax_eq_distD_of_one` | Faithful |
| §3.1 `d`-dimensional top-`k` motifs (`L376–392`, `def:dist`) | `IsMultiMotif`, `pairLE`, `topKList`, `topKSet`, `topKMax`, `PairsOverlap`, `nonOverlappingTopK` | Faithful |
| §3.2 Locality Sensitive Hashing & DRP (`L399–458`, `def:lsh`, `eq:lsh`) | `IsLSH`, `lshRho`, `drpHash`, `drpSeedLaw`, `drpCollisionProb`, `drpCollisionProb_eq_paper_formula`, `drp_isLocalitySensitive`, `drp_and_isLocalitySensitive`, `drp_or_and_collisionProb` | Faithful (reuses `Cslib.Probability`) |
| §4 Algorithm 1 (`alg:emitaggr`, `L482–526`) & Algorithm 2 (`alg:stopping-condition`, `L527–543`) | `HashSeeds`, `momentiMeasure`, `collisionWeight`, `IterLE`, `iterSchedule`, `stopBound`, `stopCond`, `seenUpTo`, `stopsAt`, `momentiRun`, `momentiRunLiteral`, `momentiRunRepaired` | Faithful |
| §5 Lemma 5.1 (`lem:collision-probability`, `L640–664`) | `lemma_collision_probability`, `prob_collisionWeight_ge_one_dim_one` | Faithful |
| §5.1 Lemma 5.2 (`lemma:stop`, `L674–700`) | `missedUpTo`, `lemma_stop` | Faithful |
| §5.1 Lemma 5.3 (`lemma:topk`, `L705–714`) | `lemma_topk_literal_dim_one`, `lemma_topk_literal_of_mono`, `lemma_topk_distDMax_ranked`, `lemma_topk_repaired`, `counterexample_literal_lemma_topk` | Faithful for `d = 1`; repaired for `d ≥ 2` (see Formalization Notes §1) |
| §5.1 Lemma 5.4 (`lemma:topkdip`, `L716–723`) | `lemma_topkdip_literal_dim_one`, `lemma_topkdip_literal_of_mono`, `lemma_topkdip_distDMax_ranked`, `lemma_topkdip_repaired` | Faithful for `d = 1`; repaired for `d ≥ 2` (see Formalization Notes §1) |
| §5.2 Contrast definition (`sec:contrast`, `L728–743`) | `kthMotif`, `fartherPairsGt`, `contrast` | Faithful |
| §5.2 Theorem 5.5 (`L750–879`) | `pairProb`, `expectedDistComps`, `optPrefixReal`, `theorem_expected_dist_comps_rho`, `theorem_expected_dist_comps_contrast`, `theorem_expected_dist_comps_dim_one_exists_r`, `dedupPairEvaluations_eq_indicator`, `integral_actualDistCompsUpTo_eq_lt`, `counterexample_pab_lt_true_prob`, `exists_r_lshRho_p2Stable_lt_inv`, `exists_r_lshRho_p2Stable_gt_inv` | Faithful with explicit `r` & `distDMax` conditions (see Formalization Notes §2) |
| §5.3 Lemma 5.6 (`lemma:line3`, `L884–890`) | `slidingDotProduct`, `inner_zNormalize_eq_slidingDotProduct`, `slidingDotProductsFFT`, `eval_slidingDotProductsFFT`, `buildHashIndexDotProducts`, `eval_buildHashIndexDotProducts`, `lemma_line3_hash_construction_time` | Faithful (reuses `Cslib.Query.fftMul`) |
| §5.3 Theorem 5.7 (`L893–895`) | `HashIndex`, `buildHashIndex`, `HashIndex.entryCount_eq`, `theorem_space_complexity` | Faithful |
| §6.1 Lemma 6.1 (`lemma:stop-tensoring`, `L941–952`) | `paperTensorBound`, `tensorMissBound`, `prob_tensorMissedUpTo_dim_one`, `lemma_stop_tensoring_repaired`, `counterexample_lemma_stop_tensoring_full`, `counterexample_lemma_stop_tensoring_j_one`, `counterexample_lemma_stop_tensoring_lt_K_zero` | Repaired with sharp inclusion-exclusion bound (see Formalization Notes §3) |
| §6.1 Preservation of Lemmas 5.3 & 5.4 under tensoring (`L953`) | `momentiRunTensor_mem_prob_ge`, `momentiRunTensor_eq_prob_ge`, `lemma_topk_tensor_repaired`, `lemma_topkdip_tensor_repaired`, `lemma_topk_tensor_literal_dim_one` | Faithful (using repaired `tensorMissBound`) |
| §6.1 Corollary 5.6.1 (`L956–958`) & tensored space (`L1242`) | `buildTensoredHashIndexDotProducts`, `eval_buildTensoredHashIndexDotProducts`, `corollary_line3_tensoring_time`, `TensoredHashIndex`, `TensoredHashIndex.entryCount_eq`, `TensoredHashIndex.entryCount_le` | Faithful |
| §6.2 Duplicate collisions within the same repetition (`L967–968`) | `dedupPairEvaluations`, `dedupPairEvaluations_eq_indicator`, `actualDistCompsUpTo`, `integral_actualDistCompsUpTo_eq_lt` | Faithful |

## Formalization Notes

Three statements in `arXiv:2502.14446` require refinements to hold unconditionally across all
stated parameter ranges. In each case, we prove a concrete counterexample under the paper's
standing hypotheses and formalize the sharp repaired theorem (together with all downstream
results).

### 1. Monotonicity between `dist_d` and `dist_d^max` in Lemmas 5.3 and 5.4 (`main.tex:705–723`)

In Algorithm 1 (`main.tex:482–526`) and Algorithm 2 (`main.tex:527–543`), the priority queue `TOP`
ranks candidate pairs by `dist_d`, while `STOP` evaluates the collision-probability lower bound
using `dist_d^max`. The proof of Lemma 5.3 (`main.tex:709–714`) assumes that if a true top-`k`
motif `m*` has smaller `dist_d` than the `k`-th pair `q` currently in `TOP`, then `m*` also has
collision probability at least that of `q` as computed by `STOP`.

- **Counterexample (`d = 2`)**: For `d ≥ 2`, `dist_d(m*) < dist_d(q)` does not imply
  `dist_d^max(m*) ≤ dist_d^max(q)`. In `Papers.arxiv_2502_14446.counterexample_literal_lemma_topk`
  (on the concrete 8-point 2D series `ceTimeSeries` with `w = 4, ε = 2, D = d = 2, k = 1, K = 1,
  L = 25, r = 15`, and `δ = (1 - P(dist_2^max(cePair04))^2)^25`), the true top-1 motif `cePair03`
  has `dist_2` and `dist_2^max` in `(3.452, 3.453)`, while the distractor `cePair04` has
  `dist_2 ≈ 3.455` and `dist_2^max` in `(1.741, 1.742)`. Early stopping triggered by `cePair04`
  causes `momentiRunLiteral` to miss `cePair03` with probability strictly greater than `δ`, so
  `Pr[cePair03 ∈ momentiRunLiteral ...] < 1 - δ`.
- **Sharp repairs**:
  1. For `d = 1` (any `D ≥ 1`), `dist_1^max = dist_1` holds identically (`distDMax_eq_distD_of_one`),
     so literal Lemmas 5.3 and 5.4 hold unconditionally (`lemma_topk_literal_dim_one`,
     `lemma_topkdip_literal_dim_one`).
  2. For general `1 ≤ d ≤ D`, literal Lemmas 5.3 and 5.4 hold whenever `dist_d^max` respects the
     top-`k` `dist_d` ordering (`lemma_topk_literal_of_mono`, `lemma_topkdip_literal_of_mono`), or
     when `TOP` ranks by `dist_d^max` (`lemma_topk_distDMax_ranked`,
     `lemma_topkdip_distDMax_ranked`).
  3. Passing `dist_d` (which satisfies `dist_d^max ≤ dist_d`, hence `P(dist_d)^d ≤ P(dist_d^max)^d`)
     to `STOP` (`momentiRunRepaired`) restores Lemmas 5.3 and 5.4 unconditionally for every
     `1 ≤ d ≤ D` (`lemma_topk_repaired`, `lemma_topkdip_repaired`).

### 2. Distance-computation bound in Theorem 5.5 (`main.tex:750–879`)

Two steps in the proof of Theorem 5.5 (`main.tex:762–879`) require explicit side conditions:

- **Exact expectation vs. `p_{ab}` (`d = 1` vs. `d ≥ 2`)**: The proof defines
  `p_{ab} = P(dist_d^max(T_a, T_b))^d` (`main.tex:776`) and treats `1 - (1 - p_{ab}^i)^j` as the
  probability that pair `(a, b)` triggers a distance computation by iteration `(i, j)`. For
  `D = d = 1` with Section 6.2 duplicate skipping, this matches the true Bochner expectation of
  actual distance computations exactly (`dedupPairEvaluations_eq_indicator`,
  `integral_actualDistCompsUpTo_eq_lt`). For `D = d = 2`, Lemma 5.1 gives `p_{ab}` only as a lower
  bound on `Pr[W_{1,0} ≥ d]`, and `p_{ab}` can be strictly smaller than the true collision
  probability (`counterexample_pab_lt_true_prob` on `pabCeTimeSeries`), so `ED(i, j)` in Theorem 5.5
  is formalized directly as the paper's `p_{ab}`-based quantity `expectedDistComps` alongside the
  exact `D = d = 1` expectation bridge.
- **Quantization width `r` and `dist_d^max` ordering**: For Gaussian DRP, the inequality
  `ρ(c) ≤ 1/c` (`main.tex:824`) holds for sufficiently large quantization width `r`
  (`exists_r_lshRho_p2Stable_lt_inv`, instantiated in `theorem_expected_dist_comps_dim_one_exists_r`)
  but fails when `r` is small (`exists_r_lshRho_p2Stable_gt_inv`, e.g., `c = 2`, `r ≤ 1/2`).
  Likewise, relating `T_{>k}` and `T_{>n}` to `p_{ab}` for `d ≥ 2` requires `dist_d^max` to be
  bounded below by the `k`-th and `n`-th motif thresholds (automatic for `d = 1`). Both the
  general `ρ`-form (`theorem_expected_dist_comps_rho`) and contrast-form
  (`theorem_expected_dist_comps_contrast`) bounds are proved with these explicit hypotheses.

### 3. Inclusion-exclusion miss probability under tensoring in Lemma 6.1 (`main.tex:941–952`)

Under tensoring (`m = √L`, `K = 2 * KHalf`), the `m^2` repetitions `(l, r) ∈ Fin m × Fin m` share
left and right half-hash tables, so failures across distinct repetitions are positively correlated
rather than independent. The literal formula `paperTensorBound` from `main.tex:945–951`,
`P_t(i', j') = (1 - p^{⌈i'⌉})^{j' ÷ m} (1 - p^{⌊i'⌋})^{j' mod m}`, strictly underestimates the
true tensored miss probability in three distinct regimes:

- **Top level, full sweep (`i = K = 2, j = m^2 = 4`)**: `paperTensorBound` gives `(1 - p)^2`,
  whereas the true miss probability on 1D `tensorCeSeries` is `2(1 - p)^2 - (1 - p)^4`
  (`counterexample_lemma_stop_tensoring_full`).
- **Top level, single repetition (`i = K = 2, j = 1`)**: `paperTensorBound` gives `1 - p`, whereas
  a single repetition requires both halves to match and misses with probability `1 - p^2`
  (`counterexample_lemma_stop_tensoring_j_one`).
- **Lower prefix (`i = 1 < K = 2, j = 1`)**: `⌊1 / 2⌋ = 0` gives `1 - p^0 = 0`, so
  `paperTensorBound = 0`, whereas the true miss probability is strictly positive
  (`counterexample_lemma_stop_tensoring_lt_K_zero`).

**Sharp repair**: `tensorMissBound` gives the exact inclusion-exclusion failure probability of
interleaved tensored hashing across all prefix lengths `1 ≤ i ≤ 2 * KHalf` and repetition counts
`0 ≤ j ≤ m^2`. It is exact for `D = d = 1` (`prob_tensorMissedUpTo_dim_one`), provides a valid
upper bound for all `1 ≤ d ≤ D` (`lemma_stop_tensoring_repaired`), is antitone in collision
probability (`tensorMissBound_anti_prob`) and along `IterLE` (`tensorMissBound_anti_iter`), and
preserves Lemmas 5.3 and 5.4 under tensoring (`lemma_topk_tensor_repaired`,
`lemma_topkdip_tensor_repaired`, `lemma_topk_tensor_literal_dim_one`).
