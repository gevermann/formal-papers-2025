# Adaptive Hybrid Sort (`arXiv:2506.20677`)

Lean 4 (`v4.36.0`) formalization of the algorithms, correctness proofs, and complexity analysis in
*Adaptive Hybrid Sort: Dynamic Strategy Selection for Optimal Sorting Across Diverse Data
Distributions* (`arXiv:2506.20677v1`). All theorems are proved with zero `sorry` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Adaptive Hybrid Sort: Dynamic Strategy Selection for Optimal Sorting Across Diverse Data Distributions*
- **Author(s)**: Shrinivass Arunachalam Balasubramanian
- **Copyright**: Copyright © 2025 Shrinivass Arunachalam Balasubramanian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.20677 (`arXiv:2506.20677v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Modules

The formalization covers all mathematical definitions, sorting algorithms, correctness arguments,
and theoretical complexity claims of Section III of `arXiv:2506.20677v1`. Experimental timing plots,
hardware microbenchmarks, and empirical XGBoost training metrics (Section IV, Tables III–IV and
VI–IX) are empirical measurements rather than mathematical theorems and are out of scope.

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2506_20677/Defs.lean` | Strategy space `Strategy`, thresholds `AHSThresholds`, value range `valueRange`, empirical distribution `empiricalPMF` and Shannon entropy `empiricalEntropy`, state vector `StateVector`, decision FSMs (`selectStrategy`, `selectStrategyRangeOnly`), and Equations (1)–(2). |
| `Papers/arxiv_2506_20677/Components.lean` | Insertion Sort (Listing 1, worst-case/presorted/random-permutation analysis), Counting Sort (Listing 2, histogram, prefix sums, stable scatter equivalence), unsigned base-`b` and signed two-bucket Radix Sort (Listings 3 and 7), and median-of-three Quicksort (Listing 4 counterexample + repaired 3-way partition). |
| `Papers/arxiv_2506_20677/Algorithm.lean` | Full AHS pipelines (`adaptiveHybridSortWith`, `adaptiveHybridSort`, `adaptiveHybridSortListing6`, `adaptiveHybridSortML`), empty/uniform early exits (Section III.K), Section III.A.1 universal sorting correctness, uniqueness of sorted output, and reachability of all four strategy branches. |
| `Papers/arxiv_2506_20677/Complexity.lean` | Equation (4) digit-count analysis, Lemma 3.1 space efficiency (bounded word width and bucket reuse), Lemma 3.2 adaptive selection criterion, Section III.G.1 balanced Quicksort recurrence, Theorem 3.1 `O(n log n)` average-case time bound via Equation (3), concrete cost instantiation, non-vacuity witness, counterexamples, and Section III.J parallel speedup inequality. |
| `Papers/arxiv_2506_20677.lean` | Top-level re-export module for `Papers.arxiv_2506_20677`. |

## Main Results & Source Correspondence

All declarations live in `namespace Papers.arxiv_2506_20677`.

| Source item (`arXiv:2506.20677v1`) | Lean declaration(s) | Summary |
| :--- | :--- | :--- |
| Section III.A (state vector & entropy) | `extractStateVector`, `empiricalEntropy_eq_sum`, `empiricalEntropy_nonneg`, `empiricalEntropy_le_log_range`, `empiricalEntropy_uniform_eq_log_range` | Exact empirical entropy `H = -∑ p_i log₂ p_i ∈ [0, log₂ k]`, attaining `log₂ k` on uniform distributions. |
| Section III.A & Listing 6 (decision FSM) | `selectStrategy`, `selectStrategyRangeOnly`, `all_four_strategies_reachable` | State-vector and range-only decision engines; all four strategies are reachable on unsorted integer arrays. |
| Section III.A.1 (Formal Verification) | `adaptiveHybridSortWith_perm`, `adaptiveHybridSortWith_sortedLE`, `adaptiveHybridSort_perm`, `adaptiveHybridSort_sortedLE`, `adaptiveHybridSortListing6_perm`, `adaptiveHybridSortML_perm`, `adaptiveHybridSortWith_eq_insertionSort` | Universal sorting correctness (permutation + nondecreasing order) for the FSM, Listing 6, and arbitrary ML classifiers. |
| Section III.C, Equations (1)–(2) | `calibrationObjective_mem_Icc`, `four_mul_threadCount_mul_hardwareKMax_le`, `hardwareKMax_mono_cache`, `hardwareKMax_anti_threads` | Convexity bounds for the time–memory objective and cache-budget monotonicity for `k_max`. |
| Section III.E & Listing 1 (Insertion Sort) | `insertionSort_perm`, `insertionSort_sortedLE`, `insertionSort_comparisons_le_worst`, `insertionSort_comparisons_sorted`, `insertionSort_comparisons_sandwich`, `avg_permInversions_eq` | Correctness, worst-case `n(n - 1) / 2` queries, sorted `n - 1` queries, and exact average-case `n(n - 1) / 4` inversions over `Equiv.Perm (Fin n)`. |
| Section III.F & Listing 2 (Counting Sort) | `countingPrefix_eq_count_lt`, `countingSort_perm`, `countingSort_sortedLE`, `countingSort_getElem_position` | Prefix-sum count identity, sorting correctness, and exact index equivalence to `Cslib.Algorithms.CountingSort.position` (stability). |
| Sections III.G & III.K, Listings 3 & 7 (Radix Sort) | `radixPasses_base_two_eq`, `radixSortNat_perm`, `radixSortNat_sortedLE`, `radixSortSigned_perm`, `radixSortSigned_sortedLE` | General base-`b` (`b ≥ 2`) unsigned LSD Radix Sort and two-bucket signed integer Radix Sort correctness. |
| Section III.G.1 & Listing 4 (Quicksort) | `medianOfThreeVal_eq_sort_mid`, `quicksortListing4_not_perm_counterexample`, `quicksortListing4_correct_of_nodup`, `quicksort_perm`, `quicksort_sortedLE`, `quicksort_balanced_recurrence_isBigO`, `medianOfThree_not_three_quarter_balanced` | Median-of-three correctness, duplicate-omission counterexample and 3-way repair, balanced `3/4 : 1/4` recurrence `O(n log n)` proof, and partition-balance counterexample. |
| Section III.I, Theorem 3.1 & Equation (3) | `theorem_3_1_average_case_complexity`, `theorem_3_1_concrete_costs`, `theorem_3_1_nonvacuity_witness`, `theorem_3_1_counterexample_superpolynomial_range`, `counting_cost_not_isBigO_div_range` | Average-case `O(n log n)` bound via law of total expectation, concrete cost instantiation, non-vacuity witness, and sharpness counterexamples. |
| Section III.I, Lemma 3.1 & Equation (4) | `radixDigitCount_eq_clog`, `radixDigitCount_256_eq_three`, `radixDigitCount_256_eq_four`, `eq4_counterexample_below_cube`, `eq4_counterexample_genomic_kmers`, `lemma_3_1_space_efficiency_bounded`, `lemma_3_1_space_efficiency_uint32`, `lemma_3_1_space_efficiency_bucket_reuse`, `lemma_3_1_counterexample_unbounded_range` | Exact `⌈log_{256} k⌉` analysis on 32-bit ranges, Equation (4) counterexamples, `O(n)` space under bounded word width or bucket reuse, and unbounded-range counterexample. |
| Section III.I, Lemma 3.2 | `lemma_3_2_adaptive_selection`, `lemma_3_2_adaptive_selection_nat`, `lemma_3_2_radix_beats_counting_uint32`, `lemma_3_2_high_density_converse` | Exact equivalence `n d < n + k ↔ d < 1 + k / n` for `n > 0`, 32-bit sufficient density regime, and high-density converse matching Table V. |
| Sections III.J & III.K | `parallelRadixTime_lt_seq`, `valueRange_eq_one_iff`, `sortedLE_of_valueRange_eq_one`, `adaptiveHybridSortWith_of_valueRange_eq_one` | Parallel Radix Sort speedup inequality and `k = 1` uniform-array early exit. |

## Upstream Library Reuse

- **Mathlib**: `List.insertionSort`, `List.perm_insertionSort`, `List.sortedLE_insertionSort`, `Asymptotics.IsBigO`, `Real.logb`, `Nat.clog`, `PMF.ofFintype`, `Equiv.Perm`.
- **Cslib**: `Cslib.Query.insertionSort`, `Cslib.Query.eval_insertionSort`, `Cslib.Query.insertionSort_countQueries_le`, `Cslib.Probability.PMF.uniformOfFintype`.
- **CslibFrontier**: `Cslib.Probability.PMF.entropy` (and `entropy_nonneg`, `entropy_le_log_card`, `entropy_uniform`), `Cslib.Algorithms.CountingSort.position` (and `sum_count_eq_count_lt`), `Cslib.Algorithms.WordRAM.RadixSort.partition`, and `Cslib.Algorithms.WordRAM.RadixSort.passes`.

## Formalization Notes

During formalization of `arXiv:2506.20677v1`, several statement and implementation discrepancies in
the source manuscript were identified and resolved with compiling counterexamples and sharp repairs
under standard Lean axioms:

1. **Section III.G.1 & Listing 4 (Quicksort duplicate omission)**: The literal recursive step
   `return [...quicksort(left), pivot, ...quicksort(right)]` with strict filters `x < pivot` and
   `x > pivot` retains only a single copy of `pivot`, dropping any additional duplicates equal to
   `pivot`. On `[1, 1]`, it returns `[1]`, violating permutation preservation
   (`quicksortListing4_not_perm_counterexample`). Literal Listing 4 is valid on duplicate-free
   arrays (`quicksortListing4_correct_of_nodup`); the repaired 3-way partition `quicksort`
   retains all elements equal to `pivot` and restores unconditional sorting correctness for all
   `List ℤ` (`quicksort_perm`, `quicksort_sortedLE`).
2. **Section III.I, Equation (4) (piecewise digit-count formula)**: The source writes
   `d = ⌈log_{256} k⌉ = 3` for `k ≤ 16.7 × 10^6` and `4` otherwise. Since `256^3 = 16,777,216`
   and `256^4 = 2^{32}`, the literal formula disagrees with `⌈log_{256} k⌉` both in the interval
   `(16.7 × 10^6, 256^3]` (e.g., `k = 16,750,000` has `⌈log_{256} k⌉ = 3 ≠ 4`,
   `eq4_counterexample_below_cube`) and above `2^{32}` (e.g., the paper's own genomic `k`-mer
   range `k = 4^{30}` in Section III.B has `⌈log_{256}(4^{30})⌉ = 8 ≠ 4`,
   `eq4_counterexample_genomic_kmers`). The sharp characterization for 32-bit keys (`Uint32Array`,
   Section III.J) is proved in `radixDigitCount_256_eq_three` (`256^2 < k ≤ 256^3`),
   `radixDigitCount_256_eq_four` (`256^3 < k ≤ 256^4`), and `radixDigitCount_256_le_four_of_uint32`.
3. **Section III.I, Lemma 3.1 (space complexity under unbounded `k`)**: Under the proof's
   explicit space formula `M_Radix = n · ⌈log_{256} k⌉`, `O(n)` space requires bounded word width
   (or bounded digit count `d`), as shown by `lemma_3_1_counterexample_unbounded_range` where
   `k(n) = 256^n` yields `M_Radix = n^2 ≠ O(n)`. We prove both the bounded-word-width repair
   (`lemma_3_1_space_efficiency_bounded`, `lemma_3_1_space_efficiency_uint32`) and the
   unconditional `O(n)` bound `lemma_3_1_space_efficiency_bucket_reuse` for a bucket-reusing
   base-256 Radix Sort (`n + 256` peak space).
4. **Section III.I, Theorem 3.1 & Equation (3) (proof details)**: The proof prose writes that
   Counting Sort offers `O(n / k)` performance, a typographical slip for the `O(n + k)` bound
   stated elsewhere in the paper (Section III.F, Table V, Section IV.B.2);
   `counting_cost_not_isBigO_div_range` verifies that `n + k` is not `O(n / k)` in general.
   Similarly, the proof relies on bounded digit count `d = ⌈log_{256} k⌉` for Radix Sort; if
   `k(n) = 256^{n^2}` grows super-polynomially while Radix Sort is selected, expected time is
   `n^3 ≠ O(n log n)` (`theorem_3_1_counterexample_superpolynomial_range`). Under bounded word
   width (or any `O(n log n)` Radix bound) together with `P(n, insertion) = 0` for `n > n_t`,
   Theorem 3.1 holds as proved in `theorem_3_1_average_case_complexity` and
   `theorem_3_1_concrete_costs`.
5. **Section III.G.1 (median-of-three partition balance)**: The recurrence
   `T(n) ≤ T(⌊3n/4⌋) + T(⌊n/4⌋) + c n` indeed implies `T(n) = O(n log n)`
   (`quicksort_balanced_recurrence_isBigO`), but median-of-three pivot selection does not
   guarantee a `3/4 : 1/4` split on every input: on `[0, 3, 4, 5, 1, 6, 7, 8, 2]` (length `9`),
   the pivot is `1` and the right partition has `7 > ⌊3 · 9 / 4⌋` elements
   (`medianOfThree_not_three_quarter_balanced`).
6. **Section III.I, Lemma 3.2 (positive-length guard and high-density converse)**: The
   equivalence `n d < n + k ↔ d < 1 + k / n` requires `n > 0` (`lemma_3_2_adaptive_selection`).
   For large-range high-density inputs (`k = 2 × 10^6 > 10^6`, `n = 10^7`), `d = 3 ≮ 1 + k / n`
   and Counting Sort uses less model space than Radix Sort (`lemma_3_2_high_density_converse`),
   consistent with Table V.
7. **Section III.G & Listing 3 (`maxVal = 0` edge case) and Section III.J (parallel inequality)**:
   Computing digit counts via `Nat.log b maxVal + 1` (`numDigits`) handles all-zero and empty
   arrays cleanly without evaluating `log₁₀(0)`. In the fixed-coefficient parallel time formula
   `t_parallel = t_seq / 1.79 + 0.12 · t_seq`, `t_parallel < t_seq` holds for every `t_seq > 0`
   (`parallelRadixTime_lt_seq`).
