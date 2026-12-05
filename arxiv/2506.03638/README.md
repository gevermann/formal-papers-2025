# Stability Notions for Hospital Residents with Sizes (`arXiv:2506.03638`)

Lean 4 formalization of Haricharan Balasundaram, J B Krishnashree, Girija Limaye, and Meghana Nasre, *"Stability Notions for Hospital Residents with Sizes"* (`arXiv:2506.03638`), covering all definitions, figures, Algorithm 1, Propositions 1–3, Lemmas 1–10, Corollaries 1–2, and Theorems 1–5 unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Stability Notions for Hospital Residents with Sizes*
- **Author(s)**: Haricharan Balasundaram, J B Krishnashree, Girija Limaye, Meghana Nasre
- **Copyright**: Copyright © 2025 Haricharan Balasundaram, J B Krishnashree, Girija Limaye, Meghana Nasre (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.03638 (`arXiv:2506.03638`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live inside `namespace Papers.arxiv_2506_03638` and are exported via `Papers/arxiv_2506_03638.lean`. The formalization directly reuses upstream stable-matching and complexity definitions from `Cslib` (`Cslib.Algorithms.Lean.StableMatching.ManyToOneMatching`, `ManyToOneInstance`, `Cslib.Complexity.NPHard`, `Cslib.Complexity.PositiveOneInExactThreeSATThree_npHard`), `CslibFrontier` (`ComputableInPolyTime` and polynomial-time encodings), and `Mathlib`.

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2506_03638.lean` | Root umbrella importing all submodules. |
| `Papers/arxiv_2506_03638/Defs.lean` | HRS model (`HRSInstance`, `HRSMatching`), stability, occupancy-stability, generalized master lists, Figures 1–2. |
| `Papers/arxiv_2506_03638/Algorithm.lean` | Deferred acceptance, Algorithm 1, Propositions 1–3, Theorems 1, 3, and 5, and Theorem 1 special cases. |
| `Papers/arxiv_2506_03638/Encoding.lean` | `RawHRS` encoding, `encRawHRS`, polynomial-time helpers, and decision languages for Theorems 2 and 4. |
| `Papers/arxiv_2506_03638/CSMTI.lean` | `(3,3)-COM-SMTI` problem (`RawCSMTI`, `encRawCSMTI`, `CSMTILanguage`) and NO-instance. |
| `Papers/arxiv_2506_03638/CSMTIHardness.lean` | Unconditional proof of `(3,3)-COM-SMTI` NP-hardness from `PositiveOneInExactThreeSATThree_npHard`. |
| `Papers/arxiv_2506_03638/CSMTICheck.lean` | Polynomial-time syntax validator for `RawCSMTI` and block-offset indexing lemmas. |
| `Papers/arxiv_2506_03638/OccStableReduction.lean` | Section 3 polynomial-time reduction `csmtiToOccHRS` (Figure 3) and boundedness verification. |
| `Papers/arxiv_2506_03638/OccStableLemmas.lean` | Section 3 structural lemmas (`lem:aj3,4`, `lem:aj1,2:1`, `lem:aj1,2:2`). |
| `Papers/arxiv_2506_03638/OccStableHardness.lean` | Section 3 bidirectional lemmas (`lem:wsm:ItoG`, `lem:wsm:GtoI`) and **Theorem 4**. |
| `Papers/arxiv_2506_03638/StableReduction.lean` | Section 4 polynomial-time reduction `csmtiToStableHRS` (Figure 4) and degree-1 non-unit verification. |
| `Papers/arxiv_2506_03638/StableLemmas.lean` | Section 4 structural lemmas (`lem:reducXpq`, `lem:j->s`, `lem:reducXTj`) and both corollaries. |
| `Papers/arxiv_2506_03638/StableHardness.lean` | Section 4 bidirectional lemmas (`lem:reducXtoG`, `lem:reducXtoI`) and **Theorem 2**. |
| `Papers/arxiv_2506_03638/Witnesses.lean` | Non-degenerate joint non-vacuity and language non-triviality witnesses. |

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2506_03638.*`) |
| :--- | :--- |
| Definition 1 (`def:bp`, L116) | `HRSInstance.IsBlockingPair` |
| Definition 2 (Stable matching, L123) | `HRSInstance.IsStable`, `HRSInstance.isStable_iff_manyToOne` |
| Figure 1 (`fig:ex1`, L130) | `fig1Instance`, `fig1_not_exists_isStable`, `fig1_not_isGeneralizedMasterList`, `fig1OccStableMatching`, `fig1_occStable` |
| Figure 2 (`fig:ex2`, L148) | `fig2Instance`, `fig2Partition`, `fig2_isGeneralizedMasterList` |
| Definition 3 (`deF:stronger_bp`, L164) | `HRSInstance.IsOccupancyBlockingPair`, `HRSInstance.IsOccupancyBlockingPair.isBlockingPair` |
| Definition 4 (`def:weak_stable`, L171) | `HRSInstance.IsOccupancyStable`, `HRSInstance.IsStable.isOccupancyStable` |
| Generalized master list (L178) | `OrderedUniformPartition`, `HRSInstance.IsGeneralizedMasterList` |
| **Theorem 1** (`thm:gen_master_list`, L186) | `theorem_gen_master_list`, `theorem_gen_master_list_upstream` |
| Theorem 1 special cases (L190–203) | `theorem_master_list_on_agents`, `theorem_larger_size_preferred`, `theorem_smaller_size_preferred` |
| **Theorem 2** (`thm:nonunit_Reduction`, L207) | `theorem_nonunit_reduction` |
| **Theorem 3** (`thm:occ_stable_existence`, L221) | `theorem_occ_stable_existence`, `theorem_occ_stable_existence_upstream` |
| **Theorem 4** (`thm:occ_stable_hardness`, L226) | `theorem_occ_stable_hardness`, `boundedAgentPerfectOccStableHRS_npHard` |
| **Theorem 5** (`thm:occ_stable_approx`, L232) | `theorem_occ_stable_approx` |
| Algorithm 1 (`algo:gener_ML`, L251) | `algo1`, `algo1Upstream`, `algo1TotalRejections_le` |
| Proposition 1 (`prop:disjoint`, L290) | `prop_disjoint`, `sum_hrTotalLength_algo1Subgraph` |
| Proposition 2 (`prop:match_a_h`, L294) | `prop_match_a_h` |
| Proposition 3 (`prop:O_h_mono_incr`, L298) | `prop_O_h_mono_incr` |
| `(3,3)-COM-SMTI` NP-hardness (L314) | `csmti_npHard` |
| Figure 3 (`fig:mssm_reduction`, L338) | `csmtiToOccHRSCore`, `csmtiToOccHRS`, `computableInPolyTime_csmtiToOccHRS` |
| Lemma 1 (`lem:aj3,4`, L405) | `lem_aj3_aj4` |
| Lemma 2 (`lem:aj1,2:1`, L413) | `lem_aj1_aj2_firstChoice` |
| Lemma 3 (`lem:aj1,2:2`, L422) | `lem_aj1_aj2_notLastChoice` |
| Lemma 4 (`lem:wsm:ItoG`, L437) | `lem_wsm_ItoG` |
| Lemma 5 (`lem:wsm:GtoI`, L460) | `lem_wsm_GtoI` |
| Figure 4 (`fig:nonunit_reduction`, L530) | `csmtiToStableHRSCore`, `csmtiToStableHRS`, `computableInPolyTime_csmtiToStableHRS` |
| Lemma 6 (`lem:reducXpq`, L614) | `lem_reducXpq` |
| Lemma 7 (`lem:j->s`, L625) | `lem_j_to_s` |
| Corollary 1 (L632) | `cor_proxy_edges` |
| Lemma 8 (`lem:reducXTj`, L637) | `lem_reducXTj` |
| Corollary 2 (`cor:reducXTj`, L658) | `cor_reducXTj` |
| Lemma 9 (`lem:reducXtoG`, L663) | `lem_reducXtoG` |
| Lemma 10 (`lem:reducXtoI`, L687) | `lem_reducXtoI` |

## Formalization Notes

- **Algorithmic work bound**: The $O(m)$ running-time guarantee of Algorithm 1 in Theorems 1, 3, and 5 (proved in `main.tex:302` by summing the edge-disjoint subgraph sizes from Proposition 1 across calls to Gale–Shapley) is formalized via the exact proposal/rejection step bound `algo1TotalRejections G P ≤ G.numEdges` (`occStableTotalRejections G ≤ G.numEdges`), matching the Gale–Shapley step accounting in `hrDeferredAcceptance`. Both `algo1` (using our step-counted deferred acceptance) and `algo1Upstream` (directly invoking `Cslib.Algorithms.Lean.StableMatching.ManyToOneInstance.deferredAcceptance`) are proved correct.
- **Unconditional `(3,3)-COM-SMTI` NP-hardness**: Rather than assuming the cited NP-hardness of `(3,3)-COM-SMTI` (McDermid & Manlove, 2010; `main.tex:314`), `CSMTIHardness.lean` proves `csmti_npHard` unconditionally via a polynomial-time reduction from `Cslib.Complexity.PositiveOneInExactThreeSATThree_npHard`.
- **Non-vacuity witnesses**: `Witnesses.lean` verifies non-triviality (concrete valid YES- and NO-instances) for `CSMTILanguage`, `BoundedAgentPerfectOccStableHRS`, `BoundedMaxOccStableHRS`, and `NonUnitDegOneStableHRS`, as well as joint non-vacuity of Theorems 1, 3, and 5 on Figures 1 and 2.
