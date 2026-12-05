# On Minimizing Wiggle in Stacked Area Charts (`arXiv:2506.21175`)

Lean 4 (`v4.36.0`) formalization of **Alexander Dobler** and **Martin Nöllenburg**, *"On Minimizing Wiggle in Stacked Area Charts"* (`arXiv:2506.21175`).

## Source & Attribution

- **Title**: *On Minimizing Wiggle in Stacked Area Charts*
- **Author(s)**: Alexander Dobler, Martin Nöllenburg
- **Copyright**: Copyright (c) 2025 the author(s) (Alexander Dobler, Martin Nöllenburg)
- **Source**: https://arxiv.org/abs/2506.21175 (`arXiv:2506.21175`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all core definitions, structural lemmas, complexity reductions, algorithms, heuristic lower bounds, and the MILP exactness result of `arXiv:2506.21175` unconditionally under standard Lean axioms, including self-contained proofs of the intermediate `NP`-completeness foundations used by the paper (`3-Dimensional Matching`, `Numerical 3-Dimensional Matching`, `1-in-2 Partition`, and `Minimum Linear Arrangement`) built on `CslibFrontier` Turing-machine complexity theory.

For **Theorems 4.3 and 4.4** (`main.tex:834-840`), the paper deduces inapproximability of `p-WiggleMin` and `Weighted-p-WiggleMin` by applying its Section 4.1 reduction from `Minimum Linear Arrangement` (`MLA`) to two external literature theorems on `MLA` inapproximability (Ambühl–Mastrolilli–Svensson 2011; Raghavendra–Steurer–Tulsiani 2012). Because those external `MLA` inapproximability theorems are not present in upstream libraries and no custom axioms are introduced, this formalization proves the exact polynomial-time `LReduction`s (`mlaToPWiggleLReduction`, `mlaToWeightedPWiggleLReduction`), the `PTAS` transfers (`theorem_mla_ptas_of_pWiggleMin_ptas`, `theorem_mla_ptas_of_weightedPWiggleMin_ptas`), and exact-factor `c`-approximation transfers (`theorem_mla_constApprox_of_pWiggleMin_constApprox`, `theorem_mla_constApprox_of_weightedPWiggleMin_constApprox`) unconditionally under standard Lean axioms.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2506_21175.Defs` | `p-WiggleMin`, `Weighted-p-WiggleMin`, `Min-Σ\|Prefixsum\|`, **Lemma 2.1**, **Lemma 2.2** |
| `Papers.arxiv_2506_21175.PrefixSumStructure` | **Lemmas 3.1–3.4**, **Corollary 3.5**, **Lemma 3.6**, non-vacuity witness |
| `Papers.arxiv_2506_21175.DecisionProblems` | Unary/binary encodings, discrete cost evaluators, `NP` membership verifiers |
| `Papers.arxiv_2506_21175.ThreeDimMatching` | `ThreeDimMatching` and `NP`-hardness from `ExactThreeCover` |
| `Papers.arxiv_2506_21175.Numerical3DMDefs` | `Numerical3DM` definitions, `NP` membership, 5-digit radix packing |
| `Papers.arxiv_2506_21175.Numerical3DM` | Strong `NP`-completeness of `Numerical3DM` from `ThreeDimMatching` |
| `Papers.arxiv_2506_21175.StrongNPHardness` | **Theorem 3.7** and **Corollary 3.8** |
| `Papers.arxiv_2506_21175.RestrictedPrefixSumPoly` | Algorithm 1 repair, **Theorem 3.9**, odd-`n` witness `algorithm1_odd_n_collision` |
| `Papers.arxiv_2506_21175.OneInTwoPartition` | `OneInTwoPartition` (`NP`-hard from `Partition`) and one-negative/positive `NP` membership |
| `Papers.arxiv_2506_21175.OneNegPrefixSumHelpers` | Rearrangement bound and general one-negative prefix-sum decomposition |
| `Papers.arxiv_2506_21175.RestrictedPrefixSumNPDefs` | Theorem 3.10 reduction construction, polytime proof, forward direction |
| `Papers.arxiv_2506_21175.RestrictedPrefixSumNP` | Theorem 3.10 backward direction and **Theorem 3.10** (one-negative & one-positive) |
| `Papers.arxiv_2506_21175.MinLinearArrangement` | `MinLinearArrangement` (`NP`-complete from `SimpleMaxCut`) & `mlaOptProblem` |
| `Papers.arxiv_2506_21175.PWiggleMinReduction` | Section 4.1 graph reduction, **Lemma 4.1**, Lemma 2.2 weighted scaling (`M = 1`) |
| `Papers.arxiv_2506_21175.PWiggleMin` | **Theorem 4.2**, Section 4.2 `LReduction`s, `PTAS` & `c`-approximation transfers |
| `Papers.arxiv_2506_21175.BestFirst` | **Theorem 4.5** (`BestFirst` `Ω(n^(1/3))` lower bound for all three problems) |
| `Papers.arxiv_2506_21175.MILP` | Section 5.1 MILP formulation, `milp_exactness`, and non-vacuity witness |

## Correspondence to Source Paper

All declarations live in `namespace Papers.arxiv_2506_21175`.

| Source Item (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Section 2 (`main.tex:287-330`) | `IsTimeSeriesFamily`, `IsBalanced`, `wiggle`, `pWiggleCost`, `borderWeight`, `weightedPWiggleCost`, `prefixSum`, `minPrefixSumCost` |
| Lemma 2.1 (`main.tex:332-348`) | `lemma_prefsumsum_to_wigglemin`, `lemma_wigglemin_to_prefsumsum` |
| Lemma 2.2 (`main.tex:351-376`) | `unweightedToWeighted`, `weightedPWiggleCost_unweightedToWeighted`, `lemma_wigglemin_to_weighted_wigglemin` |
| Lemma 3.1 (`main.tex:384-398`) | `lemma_lowerbound` |
| Lemma 3.2 (`main.tex:400-417`) | `lemma_abovelowerbound` |
| Lemma 3.3 (`main.tex:419-427`) | `lemma_nobothpositive` |
| Lemma 3.4 (`main.tex:429-440`) | `lemma_two_consecutive_prefix_zero` |
| Corollary 3.5 (`main.tex:442-444`) | `corollary_no_three_consecutive` |
| Lemma 3.6 (`main.tex:446-464`) | `lemma_sign_properties` |
| Theorem 3.7 (`main.tex:466-501`) | `theorem_minAbsPrefixSum_strongly_npComplete` |
| Corollary 3.8 (`main.tex:503-505`) | `corollary_oneWiggleMin_constTime_strongly_npComplete`, `corollary_weightedOneWiggleMin_constTime_strongly_npComplete` |
| Theorem 3.9 (`main.tex:509-510, 532-565`) | `easyAlgOneNeg`, `easyAlgOnePos`, `theorem_prefsumsum_poly_oneNeg`, `theorem_prefsumsum_poly_onePos` |
| Theorem 3.10 (`main.tex:512-513, 571-767`) | `theorem_minAbsPrefixSum_oneNeg_npComplete`, `theorem_minAbsPrefixSum_onePos_npComplete` |
| Lemma 4.1 (`main.tex:807-823`) | `mlaToWiggleRows`, `mlaToWiggleRows_isBalanced`, `lemma_linarr_reduction` |
| Theorem 4.2 (`main.tex:827-829`) | `theorem_pWiggleMin_strongly_npComplete`, `theorem_weightedPWiggleMin_strongly_npComplete` |
| Section 4.2 / Theorems 4.3–4.4 (`main.tex:832-841`) | `mlaToPWiggleLReduction`, `mlaToWeightedPWiggleLReduction`, `theorem_mla_ptas_of_pWiggleMin_ptas`, `theorem_mla_ptas_of_weightedPWiggleMin_ptas`, `theorem_mla_constApprox_of_pWiggleMin_constApprox`, `theorem_mla_constApprox_of_weightedPWiggleMin_constApprox` |
| Theorem 4.5 (`main.tex:845-881`) | `IsBestFirstPrefSum`, `IsBestFirstOneWiggle`, `IsBestFirstWeightedOneWiggle`, `theorem_bestFirst_prefSum_lower_bound`, `theorem_bestFirst_oneWiggle_lower_bound`, `theorem_bestFirst_weightedOneWiggle_lower_bound` |
| Section 5.1 MILP (`main.tex:889-910`) | `WiggleMILPSolution`, `IsFeasibleMILP`, `milpObj`, `milp_exactness`, `wiggleMILP_nonvacuity` |

## Formalization Notes

- **Odd-`n` index placement in Algorithm 1 (`main.tex:532-549`, `arXiv:2506.21175`)**: In the pseudocode of Algorithm 1 for Theorem 3.9 (`main.tex:536-546`), line 1 assigns the unique negative element to 1-indexed slot `π(⌊n/2⌋) ← min S`, and the loop over the `n - 1` remaining elements indexed by `i = 0, ..., n - 2` assigns odd `i` to `π((i + 1) / 2)` and even `i` to `π(n - i / 2)`. For every odd `n = 2m + 1 ≥ 3`, iteration `i = 2m - 1` writes to `(i + 1) / 2 = m = ⌊n/2⌋`, overwriting `min S`, while position `m + 1 = ⌈n/2⌉` is never assigned by any loop iteration. This is witnessed formally by `Papers.arxiv_2506_21175.algorithm1_odd_n_collision`. Placing `min S` at 1-indexed position `⌈n/2⌉` (0-indexed `(n - 1) / 2`, matching the proof's intended centered placement in `main.tex:551-557`) yields a valid permutation for all `n ≥ 1` and achieves the optimal `O(n log n)` algorithm formalized in `Papers.arxiv_2506_21175.easyAlgOneNeg` / `theorem_prefsumsum_poly_oneNeg` (and symmetrically `easyAlgOnePos` / `theorem_prefsumsum_poly_onePos`).
