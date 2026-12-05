# Binary Jumbled Indexing: Suffix Tree Histogram (`arXiv:2501.00111`)

## Source & Attribution

- **Title**: *Binary Jumbled Indexing: Suffix tree histogram*
- **Author(s)**: Luís Cunha, Mário Medina
- **Copyright**: Copyright © 2025 Luís Cunha, Mário Medina (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.00111 (`arXiv:2501.00111v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the mathematical definitions, algorithms, correctness proofs, average-case analysis, and run-comparison lower bound of Luís Cunha and Mário Medina, *Binary Jumbled Indexing: Suffix tree histogram* (`arXiv:2501.00111`), unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

Section 5 of the paper (`main.tex:955-1093`) reports empirical Python runtime and memory experiments; those empirical measurements are outside the scope of formal proof. Every mathematical definition, algorithm, lemma, theorem, average-case complexity claim, and worked example in Sections 1–4 (`main.tex:460-954`) is formalized inside `namespace Papers.arxiv_2501_00111`.

## Modules

- [`Papers/arxiv_2501_00111.lean`](Papers/arxiv_2501_00111/) — top-level re-export umbrella for the package.
- [`Papers/arxiv_2501_00111/Defs.lean`](Papers/arxiv_2501_00111/Defs.lean) — Parikh vectors and sets (`parikhVectorOn`, `parikhSetOn`, `parikhVector`, `parikhSet`), extreme-count tables (`maxOnes`, `minOnes`, `maxZeros`, `minZeros`), the Interval Property (`interval_property`, `mem_parikhSet_iff`), Prefix Normal Words and Prefix Normal Forms (`IsPrefixNormal`, `prefixNormalForm`, `isPrefixNormal_prefixNormalForm`), run-length encoding (`rle`, `decodeRle`, `numOneRuns`), and maximal run-enclosing factors (`IsMaximalRunFactor`).
- [`Papers/arxiv_2501_00111/WindowizeJBM.lean`](Papers/arxiv_2501_00111/WindowizeJBM.lean) — the two-pass `windowize` operator (`windowize`, `windowize_eq_maxCount`), prefix-sum arithmetic over `rle w` (`rlePrefixLen`, `rlePrefixCount`), and the `JBM2017` baseline algorithm (`jbm2017Pairs`, `jbm2017Table`, `jbm2017Table_eq_maxCount`, `length_jbm2017Pairs`).
- [`Papers/arxiv_2501_00111/SuffixTreeAlgorithm.lean`](Papers/arxiv_2501_00111/SuffixTreeAlgorithm.lean) — compacted suffix trees (`SuffixTree`, `IsCompacted`, `buildSuffixTree`, `buildSuffixTree_spec`), Algorithm 1 (`sfTreeAlgorithm`, `sfTreeAlgorithm_correct`, `sfTreeAlgorithm_answers_bjip`), deduplication comparison against `JBM2017` (`sfTreeIndexedCount_le_jbm2017`, `alternatingWord_jbm2017_vs_sfTree`, `distinct_run_lengths_length_ge`, `sortedDistinctRunsWord`), and all worked examples from the paper.
- [`Papers/arxiv_2501_00111/AverageRuns.lean`](Papers/arxiv_2501_00111/AverageRuns.lean) — exact run-count distribution `#{w ∈ {0, 1}^n | numOneRuns w = r} = C(n + 1, 2r)` (`card_words_with_numOneRuns`), stars-and-bars identity (`stars_and_bars_eq_choose`), exact maximum runs `⌊(n + 1) / 2⌋` (`numOneRuns_le_half_succ`, `exists_numOneRuns_eq_half_succ`, `counterexample_max_runs_odd`), Theorem 1's exact average `(n + 1) / 4` and asymptotics (`averageOneRuns_eq`, `averageOneRuns_eq_pmf_expectation`, `averageOneRuns_ne_div_four`, `averageOneRuns_witness_one_four`, `tendsto_averageOneRuns_div`, `averageOneRuns_isTheta`), and exact second moments for `JBM2017` (`averageOneRunsSq_eq`, `averageOneRunsSq_isTheta`, `averageJbm2017Pairs_eq`).
- [`Papers/arxiv_2501_00111/AverageComplexity.lean`](Papers/arxiv_2501_00111/AverageComplexity.lean) — exact factor-collision count `2^(n - L)` (`card_collision_eq`), deterministic deduplication bound (`jbm2017Pairs_le_sfTreeIndexedCount_add_collisions`), and `Θ(n^2)` average-case complexity of `SFTree` (`averageSfTreeIndexedCount_bounds`, `averageSfTreeIndexedCount_isTheta`, `exists_word_quad_sfTreeIndexedCount`).
- [`Papers/arxiv_2501_00111/LowerBound.lean`](Papers/arxiv_2501_00111/LowerBound.lean) — Lemma 1 (`maxOnes_eq_pred_or_succ`, `max_factor_starts_ends_one_of_step`, `max_factor_isMaximalRunFactor_of_peak`, `maxOnes_eq_neighbor_of_not_peak`, `lemma_runs`), bit-query and comparison decision-tree lower bounds (`bitQueryTree_depth_ge_of_maxOnes`, `comparisonMaxTree_depth_ge`), equal-length `k`-run block realizability (`exists_equal_length_k_run_word`), and Theorem 2 (`RunComparisonIndexer`, `runComparisonIndexer_nonvacuous`, `theorem_lowerlimit_exact`, `theorem_lowerlimit_omega`, `no_simultaneous_const_len_two_three`).

## Upstream Declarations Reused

- `CslibFrontier.Foundations.Data.List.Extract`: `List.extract_isInfix`, `List.extract_append_extract`, `List.take_eq_take_append_extract`, `List.getElem?_extract`, `List.mem_extract_iff_getElem?`, `List.extract_eq_singleton`.
- `CslibFrontier.Probability.BitString`: `Cslib.BitString.uniformList`, `Cslib.BitString.uniformList_map_apply`.
- `Mathlib`: finite sets, binomial identities (`Nat.add_one_mul_choose_eq`, `Nat.sum_range_choose`), asymptotics (`Asymptotics.IsTheta`, `Asymptotics.IsBigO`), metric limits (`Filter.Tendsto`), and reflexive-transitive closure (`Relation.ReflTransGen`).

## Formalization Map

| Paper Item (`arXiv:2501.00111`, `main.tex`) | Lean Declaration (`Papers.arxiv_2501_00111.*`) | Notes |
|---|---|---|
| Parikh vector & Parikh set (§2.1, `main.tex:534-550`) | `parikhVectorOn`, `parikhSetOn`, `parikhVector`, `parikhSet`, `parikhSet_reverse` | Exact match |
| Interval Property & BJIP table equivalence (§2.1, `main.tex:552-569`) | `interval_property`, `mem_parikhSet_iff`, `mem_parikhSet_iff_maxTables` | Proved via discrete IVT |
| Prefix Normal Words & PNF (§2.1, `main.tex:571-599`) | `IsPrefixNormal`, `prefixNormalForm`, `isPrefixNormal_prefixNormalForm`, `eq_prefixNormalForm_of_isPrefixNormal` | Unique PNF proved |
| `JBM2017` algorithm & `windowize` (§2.2, `main.tex:601-618`) | `windowize_eq_maxCount`, `jbm2017Table_eq_maxCount`, `length_jbm2017Pairs` | Exact `ρ(ρ + 1)/2` pairs |
| Algorithm 1 (`alg:suffix_tree`, §3, `main.tex:702-805`) | `buildSuffixTree_spec`, `sfTreeAlgorithm_correct`, `sfTreeAlgorithm_answers_bjip`, `sfTreeIndexedCount_le_jbm2017` | See Formalization Notes |
| Special cases & worked examples (§3, `main.tex:650-873`) | `alternatingWord_jbm2017_vs_sfTree`, `distinct_run_lengths_length_ge`, `example_11011001`, `example_pnw_1101001`, `example_010101110101`, `example_special_pattern_encode`, `example_s1_vs_s2` | All verified by kernel |
| Stars-and-bars count (§4, `main.tex:888`) | `card_words_with_numOneRuns`, `stars_and_bars_eq_choose` | Exact `C(n + 1, 2r)` |
| Theorem 1 (`thm:averageruns`, §4, `main.tex:878-899`) | `averageOneRuns_eq`, `averageOneRuns_ne_div_four`, `averageOneRuns_witness_one_four`, `counterexample_max_runs_odd`, `tendsto_averageOneRuns_div`, `averageOneRuns_isTheta` | Sharp repair `(n + 1)/4`; see Formalization Notes |
| Average-case `Θ(n^2)` complexity (`JBM2017` & `SFTree`, §4, `main.tex:901-910`) | `averageOneRunsSq_eq`, `averageJbm2017Pairs_eq`, `card_collision_eq`, `averageSfTreeIndexedCount_bounds`, `averageSfTreeIndexedCount_isTheta`, `exists_word_quad_sfTreeIndexedCount` | Unconditional `Θ(n^2)` |
| Lemma 1 (`lm:runs`, §4, `main.tex:923-941`) | `maxOnes_eq_pred_or_succ`, `max_factor_starts_ends_one_of_step`, `max_factor_isMaximalRunFactor_of_peak`, `maxOnes_eq_neighbor_of_not_peak`, `lemma_runs` | Exact match |
| Theorem 2 (`thm:lowerlimit`, §4, `main.tex:943-949`) | `bitQueryTree_depth_ge_of_maxOnes`, `comparisonMaxTree_depth_ge`, `exists_equal_length_k_run_word`, `runComparisonIndexer_nonvacuous`, `theorem_lowerlimit_exact`, `theorem_lowerlimit_omega` | Run-comparison model; see Formalization Notes |

## Formalization Notes

1. **Theorem 1 (`thm:averageruns`, `main.tex:878-899`, `arXiv:2501.00111`) — Exact Average `(n + 1) / 4` vs. `n / 4` and Odd-Length Maximum Runs**:
   - The paper states that the average number of runs of `1`s in a binary string of length `n` is `n / 4` (`main.tex:878-880`), and in the proof (`main.tex:893`) takes the maximum number of runs to be `n / 2`.
   - Evaluating the proof's own stars-and-bars count (`main.tex:888`, formalized in `Papers.arxiv_2501_00111.stars_and_bars_eq_choose` and matched bijectively in `Papers.arxiv_2501_00111.card_words_with_numOneRuns`) gives exactly `C(n + 1, 2r)` length-`n` binary strings with `r` runs of `1`s. Consequently:
     - The exact maximum number of `1`-runs is `⌊(n + 1) / 2⌋` (`Papers.arxiv_2501_00111.numOneRuns_le_half_succ` and `Papers.arxiv_2501_00111.exists_numOneRuns_eq_half_succ`). For odd `n`, this strictly exceeds `n / 2`, as witnessed by `101` (`n = 3`, `ρ = 2 > 3/2`) in `Papers.arxiv_2501_00111.counterexample_max_runs_odd`.
     - For every `n ≥ 1`, the exact average is `(n + 1) / 4` (`Papers.arxiv_2501_00111.averageOneRuns_eq`), which differs from `n / 4` by `+1 / 4` (`Papers.arxiv_2501_00111.averageOneRuns_ne_div_four`; concrete ground witnesses `1 / 2` at `n = 1` and `5 / 4` at `n = 4` in `Papers.arxiv_2501_00111.averageOneRuns_witness_one_four`).
   - All asymptotic conclusions of the paper hold unconditionally under this exact formula: `averageOneRuns n / n → 1 / 4` (`Papers.arxiv_2501_00111.tendsto_averageOneRuns_div`), `averageOneRuns =Θ(n)` (`Papers.arxiv_2501_00111.averageOneRuns_isTheta`), `𝔼[ρ^2] = (n + 1)(n + 2) / 16 = Θ(n^2)` (`Papers.arxiv_2501_00111.averageOneRunsSq_eq`, `Papers.arxiv_2501_00111.averageOneRunsSq_isTheta`), and `averageSfTreeIndexedCount =Θ(n^2)` (`Papers.arxiv_2501_00111.averageSfTreeIndexedCount_isTheta`).

2. **Algorithm 1 (`alg:suffix_tree`, `main.tex:702-785`, `arXiv:2501.00111`) — Pseudocode Clarifications Matching Section 3 Prose**:
   - The pseudocode at `main.tex:716` writes `if (end - start) % 2 != 0`, whereas the accompanying text at `main.tex:797` explains that every odd-length prefix along an edge is indexed even when the edge itself ends at an even run-length offset.
   - Line `main.tex:721` writes `count -= window` for the complement `0`-count where `count = window - count` is intended, and `main.tex:731-732` indexes `table[l + 1]` at 1-indexed `i = l` under the convention `table[l + 1] = 0`.
   - Line `main.tex:770` passes `counted` to `Suffix_Tree`, while `main.tex:654` notes that the starting digit is recorded so that identical run-length sequences starting with `1` versus `0` are distinguished. Our formalization represents run-length tokens as `Bool × ℕ` (`rle w`), faithfully capturing the intended semantics and verifying Algorithm 1 completely (`Papers.arxiv_2501_00111.sfTreeAlgorithm_correct`).

3. **Theorem 2 (`thm:lowerlimit`, `main.tex:943-949`, `arXiv:2501.00111`) — Explicit Run-Comparison Model**:
   - Because subquadratic RAM algorithms for Binary Jumbled Indexing exist (as noted in Section 1, `main.tex:484`), Theorem 2's `Ω(n + ρ^2)` lower bound applies specifically to run-comparison indexing algorithms that read the `n` bits and maximize over unordered `k`-run blocks via pairwise comparisons (`Papers.arxiv_2501_00111.RunComparisonIndexer`).
   - For each individual span `k ∈ {2, ..., ρ}` and arbitrary positive `1`-run lengths `A : Fin ρ → ℕ`, genuine binary words realizing equal-length `k`-run blocks exist (`Papers.arxiv_2501_00111.exists_equal_length_k_run_word`). By contrast, a single fixed word cannot simultaneously make all `2`-run blocks constant-length and all `3`-run blocks constant-length without forcing every interior `1`-run length `A_i` to be equal (`Papers.arxiv_2501_00111.no_simultaneous_const_len_two_three`).
