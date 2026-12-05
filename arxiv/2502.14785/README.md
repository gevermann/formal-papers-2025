# Real-Time Device Reach Forecasting Using HLL and MinHash Data Sketches (`arXiv:2502.14785`)

Lean 4 (`v4.36.0`) formalization of the mathematical foundations, sketch algorithms, algebraic
identities, and probabilistic accuracy guarantees for *Real-Time Device Reach Forecasting Using
HLL and MinHash Data Sketches* (`arXiv:2502.14785`).

All declarations live in `namespace Papers.arxiv_2502_14785`, compile without `sorry` or custom
axioms, and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Real-Time Device Reach Forecasting Using HLL and MinHash Data Sketches*
- **Author(s)**: Chandrashekar Muniyappa, Kendall Willets, Sriraman Krishnamoorthy
- **Copyright**: Copyright © 2025 Chandrashekar Muniyappa, Kendall Willets, Sriraman Krishnamoorthy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.14785 (`arXiv:2502.14785`); DOI: https://doi.org/10.1109/ISCMI51676.2020.9311573
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

`arXiv:2502.14785` is an applied database and data-sketching paper (without numbered LaTeX theorem
environments) describing a real-time device reach forecasting system combining HyperLogLog (HLL)
cardinality sketches with multilevel SIMD-accelerated MinHash intersection signatures. This package
formalizes the paper's underlying mathematical definitions, identities, algorithms, and error
guarantees:

1. **Targeting & Hypercube Algebra** (`Papers/arxiv_2502_14785/Targeting.lean`):
   - Include/exclude targeting criteria (`CriterionKind`, `evalCriterion`) relative to a device
     universe `U`, partition and complement-duality laws, and De Morgan laws for hypercube
     `GROUP BY` base-cuboid unions and complements (`cuboidUnion`, `cuboidExclude`).
   - Multilevel placement-and-creative campaign query semantics (`CampaignQuery`, `placementReach`,
     `creativesReach`, `campaignReach`), distributivity of placement targeting over creative union,
     and constraint/creative monotonicity.
   - 2-set Jaccard similarity (directly referencing `Cslib.Probability.jaccard`), exact Device Reach
     identity `|A ∩ B| = J(A, B) * |A ∪ B| = J(A, B) * (|A| + |B| - |A ∩ B|)` (repaired
     Equation (2)), characterization and counterexample for the literal printed denominator typo in
     Equation (2), and multi-set Jaccard similarity (`multiJaccard`) with its exact `m`-way Device
     Reach identity.
2. **HyperLogLog Sketches & Error Composition** (`Papers/arxiv_2502_14785/HyperLogLog.lean`):
   - HyperLogLog register sketches (`HllConfig`, `hllSketch`), exact pointwise-maximum union
     aggregation (`hllAgg`, corresponding to `hllagg`), sequential stream-order and duplicate
     invariance (`hllFold_eq_hllSketch`), and positivity, monotonicity, and uniform-register bounds
     for the Flajolet–Fusy–Gandouet–Meunier raw harmonic-mean estimator (`hllRawEst`, corresponding
     to `hllest`).
   - Percentage relative error (`relativeError`, Section IV) and deterministic absolute and
     relative error composition bounds for `DeviceReach = JaccardRatio * HLLCardinality`.
3. **Multilevel MinHash & SIMD Equivalence** (`Papers/arxiv_2502_14785/MinHashMultilevel.lean`):
   - Upstream recall of Broder's theorem, locality sensitivity, and banding S-curves from
     `CslibFrontier.Probability.LocalitySensitiveHash.MinHash`.
   - Multi-bin MinHash signatures (`minHashSig`) and exact union homomorphism (`mhAgg`, `mhagg`).
   - Sentinel-guarded intermediate intersection signatures (`mhInterBin`, `mhInterSig`,
     `mhInterFamilyBin`, `mhInterFamilySig`) faithfully modeling the Appendix `mh_jaccard`
     algorithm (`paper.tex`), proving associativity, commutativity, idempotence, the
     bitmask-signature invariant (`mhBitmask_mhInterSig`), and invariance across arbitrary
     multilevel intersection trees (`InterTree.evalBin_eq_mhInterFamilyBin`).
   - Bit-for-bit SIMD vector equivalence (`blocksEquiv_symm_mhInterSimd`,
     `blocksEquiv_symm_mhAggSimd`, `jaccardRatio_simd`) via `Cslib.BitString.blocksEquiv` for any
     SIMD lane width `w` (including 4-lane SSE2, 8-lane AVX2, and 16-lane AVX-512).
   - Multilevel Broder theorem (`prob_mhInterFamilyBin_ne_top`, `prob_evalInterTree_ne_top`,
     `prob_cnf_multilevel_ne_top`): exact collision probability equals `multiJaccard` on arbitrary
     nested intersections and CNF (intersection-of-unions) queries.
   - Structural bias characterization when unioning intermediate intersection signatures via
     pointwise `min` (`mhAgg_mhInterBin_ne_minHash_union_inter`,
     `union_of_inter_intermediate_prob_eq_three_fourths`).
4. **Unbiasedness & Concentration** (`Papers/arxiv_2502_14785/Concentration.lean`):
   - Exact unbiasedness of `k`-bin `jaccardRatio` (`expect_jaccardRatio_eq_multiJaccard`) and of
     the multilevel Device Reach estimator (`expect_deviceReachEst_eq_card_inf'`).
   - Exponential Hoeffding tail bounds (`prob_abs_jaccardRatio_sub_multiJaccard_ge_le`,
     `prob_deviceReachEst_abs_error_ge_le`, `prob_relativeError_deviceReachEst_ge_le`,
     `prob_relativeError_gt_five_le`, `prob_hllMinHash_deviceReach_relativeError_ge_le`,
     `prob_cnf_deviceReachEst_abs_error_ge_le`) built on
     `Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul`.
   - Unconditional non-degenerate intended-domain witness (`nonvacuity_deviceReach_system`) on
     `Fin 6`.

Empirical measurements, database/ETL operational descriptions, runtime benchmarks (Tables I–VI),
and application screenshots (Figures 2–5) are system-engineering illustrations outside formal
mathematical theorem scope.

## Upstream Declarations Reused

- `CslibFrontier.Probability.LocalitySensitiveHash.MinHash`: `Cslib.Probability.jaccard`,
  `Cslib.Probability.minHash`, `Cslib.Probability.collisionProb_minHash`,
  `Cslib.Probability.isLocalitySensitive_minHash`,
  `Cslib.Probability.orCollisionProb_andHash_minHash`, `Cslib.Probability.jaccard_triangle`.
- `CslibFrontier.Foundations.Data.BitString.Block`: `Cslib.BitString.blocksEquiv`.
- `CslibFrontier.Probability.IID`: `Cslib.Probability.PMF.iid`, `Cslib.Probability.PMF.iid_eq_pi`,
  `Cslib.Probability.PMF.piFin_map_eval`.
- `CslibFrontier.Probability.Concentration`:
  `Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul`.
- `CslibFrontier.Probability.PMF.Expect` and `CslibFrontier.Probability.PMF.Uniform`:
  `Cslib.Probability.PMF.sum_map_mul`,
  `Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal`.

## Source-to-Lean Correspondence

| Source item (`paper.tex`) | Lean declaration(s) in `Papers.arxiv_2502_14785` |
| :--- | :--- |
| Section I & III.A include/exclude criteria | `CriterionKind`, `evalCriterion`, `evalCriterion_union_exclude`, `evalCriterion_exclude_union`, `evalCriterion_exclude_inter` |
| Section III.A hypercube base cuboids | `cuboidUnion`, `cuboidExclude`, `cuboidExclude_eq_inf'`, `card_cuboidUnion_of_pairwiseDisjoint`, `card_cuboidExclude_of_pairwiseDisjoint` |
| Section III.B placement/creative query | `CampaignQuery`, `placementReach`, `creativesReach`, `campaignReach`, `campaignReach_eq_union_inter` |
| Section II & III.B HLL `hllagg` and `hllest` | `HllConfig`, `hllSketch`, `hllAgg`, `hllSketch_union`, `hllSketch_biUnion`, `hllFold_eq_hllSketch`, `hllRawEst`, `hllRawEst_hllSketch_mono` |
| Section II & III.B MinHash `mhagg` | `minHash`, `minHashSig`, `mhAgg`, `minHashSig_union`, `minHashSig_biUnion`, `collisionProb_minHash` |
| Section III.B & Appendix `mh_jaccard` | `mhInterBin`, `mhInterSig`, `mhInterFamilyBin`, `InterTree`, `InterTree.evalBin_eq_mhInterFamilyBin`, `mhBitmask_mhInterSig`, `jaccardRatio` |
| Section III.A & Appendix SIMD vectorization | `mhInterSimd`, `mhAggSimd`, `blocksEquiv_symm_mhInterSimd`, `blocksEquiv_symm_mhAggSimd`, `jaccardRatio_simd` |
| Section III.B Equation (2) Device Reach | `card_inter_eq_jaccard_mul_card_union`, `card_inter_eq_jaccard_mul_incl_excl`, `printed_eq2_holds_iff`, `printed_eq2_counterexample`, `card_inf'_eq_multiJaccard_mul_card_biUnion` |
| Section III.B multilevel Jaccard & CNF accuracy | `prob_mhInterFamilyBin_ne_top`, `prob_evalInterTree_ne_top`, `prob_cnf_multilevel_ne_top`, `expect_jaccardRatio_eq_multiJaccard`, `expect_deviceReachEst_eq_card_inf'` |
| Section IV relative error & 5% threshold | `relativeError`, `abs_deviceReachEst_sub_le`, `relativeError_deviceReachEst_le`, `prob_abs_jaccardRatio_sub_multiJaccard_ge_le`, `prob_relativeError_deviceReachEst_ge_le`, `prob_relativeError_gt_five_le` |

## Formalization Notes

1. **Equation (2) printed denominator (Section III.B, `paper.tex`, `arXiv:2502.14785`):**
   Section III.B writes
   `JaccardRatio = |A ∩ B| / (|A| + |B| - |A ∪ B|)` and
   `|A ∩ B| = JaccardRatio * (|A| + |B| - |A ∪ B|)`.
   By inclusion-exclusion (`|A ∪ B| + |A ∩ B| = |A| + |B|`), the printed expression
   `|A| + |B| - |A ∪ B|` equals `|A ∩ B|` rather than `|A ∪ B|` (`card_add_card_sub_card_union`),
   so the literal printed display identity holds if and only if `A ∩ B = ∅ ∨ A = B`
   (`printed_eq2_holds_iff`), failing e.g. on `A = {0, 1}`, `B = {1, 2}` where `J(A, B) = 1 / 3`
   (`printed_eq2_counterexample`). The intended inclusion-exclusion denominator is
   `|A ∪ B| = |A| + |B| - |A ∩ B|`, which yields the unconditional Device Reach identities proved
   in `card_inter_eq_jaccard_mul_card_union`, `card_inter_eq_jaccard_mul_incl_excl`, and the
   `m`-way generalization `card_inf'_eq_multiJaccard_mul_card_biUnion`.
2. **Appendix `mh_jaccard` sentinel guard and union-over-intersection behavior
   (Section III.B & Appendix, `paper.tex`, `arXiv:2502.14785`):**
   The C pseudocode in the Appendix guards against false matches between prior mismatched bins
   encoded as `0` (`if (pb[j] == 0) { ubins[j] = 0; }`). Modeling each bin in `WithTop α` with
   `⊤` as the unmatched sentinel captures this invariant (`mhInterBin_ne_top_iff`) and yields exact
   tree-order invariance and unbiasedness for arbitrary nested intersections and CNF queries
   (`prob_evalInterTree_ne_top`, `prob_cnf_multilevel_ne_top`). By contrast, applying pointwise
   minimum (`mhAgg`) to intermediate intersection signatures does not commute with set union in
   general: on `Fin 4` with `A₁ = {0, 1}`, `A₂ = {1, 2}`, `B₁ = B₂ = P = {3}`, unioning
   intermediate intersection signatures yields a match probability of `3 / 4`, distinct from both
   the pairwise Jaccard similarity `1 / 2` and the universe-normalized ratio `1 / 4`
   (`mhAgg_mhInterBin_ne_minHash_union_inter`, `union_of_inter_intermediate_prob_eq_three_fourths`).
   The source paper evaluates creative-union queries empirically rather than claiming an exact
   unbiasedness theorem for unioned intermediate signatures.
3. **Deterministic HyperLogLog error model (Sections II, III.B, & IV, `paper.tex`,
   `arXiv:2502.14785`):**
   `HllConfig` models HyperLogLog sketches deterministically for a fixed bucket assignment and rank
   function, capturing exact pointwise-maximum union mergeability (`hllSketch_union`,
   `hllSketch_biUnion`), stream-order and duplicate invariance (`hllFold_eq_hllSketch`), and
   monotonicity of the raw harmonic-mean estimator (`hllRawEst`). In the end-to-end Device Reach
   error composition and Hoeffding concentration results (`abs_deviceReachEst_sub_le`,
   `relativeError_deviceReachEst_le`, `prob_deviceReachEst_abs_error_ge_le`,
   `prob_relativeError_deviceReachEst_ge_le`, `prob_hllMinHash_deviceReach_relativeError_ge_le`),
   the HLL relative error `η` is parameterized as a deterministic hypothesis on the union
   cardinality estimate rather than derived probabilistically from random HLL hash functions.
