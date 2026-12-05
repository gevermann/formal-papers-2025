# Counting Distinct (Non-)Crossing Substrings in Optimal Time

Lean 4 (`v4.36.0`) formalization of **Umezaki, Shibata, Köppl, Nakashima, Inenaga, and Bannai**,
*Counting Distinct (Non-)Crossing Substrings in Optimal Time* (`arXiv:2506.22728v2`).

All declarations live in `namespace Papers.arxiv_2506_22728`, are exported through
[`Papers/arxiv_2506_22728.lean`](Papers/arxiv_2506_22728/), and are verified with zero `sorry`,
zero `admit`, and zero `native_decide` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Counting Distinct (Non-)Crossing Substrings in Optimal Time*
- **Author(s)**: Haruki Umezaki, Hiroki Shibata, Dominik Köppl, Yuto Nakashima, Shunsuke Inenaga, Hideo Bannai
- **Copyright**: Copyright © 2025 Haruki Umezaki, Hiroki Shibata, Dominik Köppl, Yuto Nakashima, Shunsuke Inenaga, Hideo Bannai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.22728 (`arXiv:2506.22728v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Parameterization

Every original definition, observation, lemma, theorem, corollary, algorithm, and lower bound of
Sections 2–6 and Appendix A of `arXiv:2506.22728v2`—as well as the cited Fine–Wilf periodicity lemma
(Lemma 8) and the Runs Theorem $|\mathsf{Runs}(w)| < |w|$ (Theorem 2, proved from scratch via Lyndon
roots)—is formalized and proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

Following the paper's own modular parameterization (`main.tex:339-343, 372-392, 713, 948-955`),
the three cited alphabet-model-dependent preprocessing algorithms from the literature—run reporting
($T_{\mathsf{runs}}(n)$, Theorem 3), suffix-tree construction ($T_{\mathsf{ST}}(n)$, Fact 4), and
LPnF/LNF + $\mathcal{N}(w, 1)$ preprocessing ($T_{\mathsf{LPnF}}(n)$, Lemma 5)—are formalized via
explicit, verified algorithm specifications (`IsValidRunsAlg`, `IsValidSuffixTreeAlg`,
`IsValidNonCrossingPreproc`). Every specification is also unconditionally instantiated on genuine
objects in `Witnesses.lean` and `NonCrossingCount.lean` (`mlRunsListM_valid` via Algorithm 2 in
$O(n \log n)$ time, `suffixTreeBuildM_valid` via `SuffixTree.build`, and `quadraticPreprocM_valid`
in $O(n^2)$ time).

## Module Overview

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | 1-based slices, `occ`/`cocc`/`ncocc`, `crossingCount` ($\mathcal{C}$), `nonCrossingCount` ($\mathcal{N}$), `dupCount` ($\mathcal{D}$), `HasPeriod`, `IsSmallestPeriod`, `IsSquareFree`, `Run`, `IsRun`, `runs`, `lpnf`, `lnf`, and alphabet-renaming invariances. |
| `QueryModels.lean` | Deterministic equality-testing (`EqQuery`) and comparison (`CmpQuery`) decision-tree models plus RAM-step equality model (`EqStepOp`) on `Cslib.FreeM` and `Cslib.Algorithms.Lean.TimeM`, and linear-time equality-only Z-scan `zScanEqM`. |
| `PeriodicityRuns.lean` | `fine_wilf`, `weak_periodicity_lemma`, Observation 7 (`exists_run_of_two_le_card_cocc`), `equidistant_occurrences`, and Lyndon-root proof of `card_runs_lt` (Theorem 2). |
| `SuffixTree.lean` | Compacted suffix tree structure `SuffixTree w`, LCA-depth / `lcpLen` correspondence, unconditional `SuffixTree.build`, and `nonCrossingCount_one_eq_sub_sum_lcpArray` via `CslibFrontier` `suffixArray`/`lcpArray`. |
| `SuffixTreeLNF.lean` | Bottom-up leaf-deletion algorithm `computeLnfFromSuffixTreeM` (`≤ 3n + 1` steps) and `lem_LNF_linear`. |
| `CrossingCount.lean` | 3-case `dup` formulas, `dupCount_eq_sum_runsCrossing`, `numSeq_diff_eq`, `dupCount_recurrence`, Algorithm 1 (`computeCrossingFromRunsM`, `≤ 5n + 1` steps), and `theo_C_from_runs`. |
| `MainLorentzCrossing.lean` | `IsPGood`, `IsMaxPGoodBlock`, `IsLocalMaxCrossing`, two-anchor theorem `isLocalMaxCrossing_iff_exists_anchor_block`, Appendix A `mlCrossingCandidatesM`, and `lem_ml_crossing_representation` (`≤ 15|I| + 25` steps). |
| `MainLorentzRuns.lean` | `removeNonShortestPeriodsM` (amortized `≤ 5(P+1)` steps), Algorithm 2 (`mlRunsM`), `lem_ml_filter_sound`, `lem_ml_filter_complete`, `lem_ml_no_duplicates`, `theo_ml_runs_unordered` (`≤ 37 n (⌈log₂ n⌉ + 1)`), and `theo_C_general_unordered`. |
| `NonCrossingCount.lean` | `rho`/`lambda` difference identities, `nonCrossingCount_recurrence`, Algorithm 3 (`computeNonCrossingFromTablesM`), `theo_N_from_LPnF`, `theo_N_linearly_sortable`, `theo_N_general_ordered`, `renameUnorderedM`, `quadraticPreprocM`, and `coro_N_general_unordered_upper`. |
| `LowerBounds.lean` | `padString`/`padStringM`, `isSquareFree_iff_crossingCount_padString`, `decideSquareFreeOfCrossingAlg_spec`, `nodup_iff_nonCrossingCount_eq`, `nodup_formula_fails_at_two`, `elementDistinctness_eqQuery_lower_bound`, `nonCrossing_eqQuery_lower_bound`, `elementDistinctness_cmpQuery_lower_bound`, and `nonCrossing_cmpQuery_lower_bound`. |
| `Witnesses.lean` | Unconditional instances `mlRunsListM_valid` and `suffixTreeBuildM_valid`, plus concrete non-degenerate ground witnesses on `[0, 1, 0, 1, 0]` and `[0, 1, 2, 0]`. |

## Source-to-Lean Mapping

| Paper Item | Source Location | Lean Declaration (`Papers.arxiv_2506_22728.*`) |
| :--- | :--- | :--- |
| Problem 1 ($\mathcal{C}(w, k)$, $\mathcal{N}(w, k)$) | `main.tex:305-308` | `crossingCount`, `nonCrossingCount`, `allCrossingCounts`, `allNonCrossingCounts` |
| Theorem 2 ($|\mathsf{Runs}(w)| < n$) | `main.tex:334-336` | `card_runs_lt` (with explicit non-empty hypothesis `0 < w.length`), `card_runs_le` (totalized `≤ w.length` for all `w`) |
| Theorem 3 (cited) | `main.tex:339-343` | Parameterized via `IsValidRunsAlg` (witnessed by `mlRunsListM_valid`) |
| Fact 4 (cited) | `main.tex:374-378` | `SuffixTree`, `SuffixTree.build`, `IsValidSuffixTreeAlg`, `suffixTreeBuildM_valid` |
| Lemma 5 (cited) | `main.tex:389-392` | Parameterized via `IsValidNonCrossingPreproc` (witnessed by `quadraticPreprocM_valid`) |
| Lemma 6 | `main.tex:394-408` | `computeLnfFromSuffixTreeM`, `computeLnfFromSuffixTreeM_ret`, `computeLnfFromSuffixTreeM_time_le`, `lem_LNF_linear` |
| Observation 7 | `main.tex:432-436` | `exists_run_of_two_le_card_cocc` |
| Lemma 8 | `main.tex:439-442` | `fine_wilf`, `weak_periodicity_lemma` |
| Lemma 9 | `main.tex:444-461` | `equidistant_occurrences` |
| Lemma 10 ($\mathcal{D} = \sum \mathsf{dup}$) | `main.tex:499-539` | `dup`, `dup_eq_zero_left`, `dup_eq_mul_mid`, `dup_eq_zero_right`, `dupCount_eq_sum_runsCrossing` |
| Lemma 11 | `main.tex:554-588` | `numSeq`, `numSeq_eq`, `numSeq_diff_eq`, `numSeq_diff_arithmetic_progression` |
| Algorithm 1 & Theorem 12 | `main.tex:600-718` | `dupCount_recurrence`, `computeCrossingFromRunsM`, `computeCrossingFromRunsM_ret`, `computeCrossingFromRunsM_time_le`, `theo_C_from_runs` |
| Lemma 13 & Appendix A | `main.tex:738-791`, `1195-1281` | `isLocalMaxCrossing_iff_exists_anchor_block`, `mlCrossingCandidatesM`, `lem_ml_crossing_representation` |
| `RemoveNonShortestPeriods` | `main.tex:822-880` | `removeNonShortestPeriodsM`, `removeNonShortestPeriodsM_time_le`, `removeNonShortestPeriodsM_ret` |
| Lemma 14 | `main.tex:882-898` | `lem_ml_filter_sound` |
| Lemma 15 | `main.tex:900-911` | `lem_ml_filter_complete` |
| Lemma 16 | `main.tex:913-922` | `lem_ml_no_duplicates` |
| Algorithm 2 & Theorem 17 | `main.tex:798-842`, `924-935` | `mlRunsM`, `theo_ml_runs_unordered` |
| Unordered $O(n \log n)$ algorithm for $\mathcal{C}$ | `main.tex:938` | `computeCrossingUnorderedM`, `theo_C_general_unordered` |
| Algorithm 3 & Theorem 18 | `main.tex:952-1028` | `nonCrossingCount_recurrence`, `computeNonCrossingFromTablesM`, `computeNonCrossingFromTablesM_ret`, `computeNonCrossingFromTablesM_time_le`, `theo_N_from_LPnF`, `nonCrossingCount_one_eq_sub_sum_lcpArray` |
| Corollary 19 | `main.tex:1033-1041` | `theo_N_linearly_sortable` (formalizes the conditional bound $T_{\mathsf{LPnF}}(n) = O(n) \Rightarrow O(n)$; the linearly-sortable-alphabet specialization remains parameterized on cited external Fact 4 and Lemma 5) |
| Corollary 20 | `main.tex:1043-1050` | `theo_N_general_ordered` |
| Corollary 21 | `main.tex:1061-1071` | `renameUnorderedM`, `computeNonCrossingUnorderedM`, `coro_N_general_unordered_upper`, `coro_N_general_unordered_from_linear` |
| Lemma 22 & reduction | `main.tex:1096-1120` | `padString`, `padStringM_spec`, `isSquareFree_iff_crossingCount_padString`, `decideSquareFreeOfCrossingAlg_spec` |
| Element distinctness reduction & $\Omega(n \log n)$ comparison lower bound for $\mathcal{N}$ | `main.tex:1128-1141` | `nodup_iff_nonCrossingCount_eq`, `nodup_formula_fails_at_two`, `elementDistinctness_cmpQuery_lower_bound`, `nonCrossing_cmpQuery_lower_bound` |
| Lemma 23 & $\Omega(n^2)$ equality lower bound for $\mathcal{N}$ | `main.tex:1145-1159` | `elementDistinctness_eqQuery_lower_bound`, `nonCrossing_eqQuery_lower_bound` |

## Formalization Notes

- **Non-empty string convention in Theorem 2 (`card_runs_lt`)**: For the empty string $w = \varepsilon$, $|\mathsf{Runs}(\varepsilon)| = 0$ is equal to $|w|$ rather than strictly less than $|w|$. Accordingly, `card_runs_lt` makes the standard non-empty hypothesis `0 < w.length` explicit, while `card_runs_le` provides the totalized bound $|\mathsf{Runs}(w)| \le |w|$ for all strings.
- **Conditional scope of Corollary 19 (`theo_N_linearly_sortable`)**: `theo_N_linearly_sortable` formalizes the conditional implication of Corollary 19—namely, if $T_{\mathsf{LPnF}}(n) = O(n)$ then all $\mathcal{N}(w, k)$ are computed in $O(n)$ time—while leaving the linearly-sortable-alphabet specialization parameterized on the cited external preprocessing bounds (Fact 4 and Lemma 5) via `IsValidNonCrossingPreproc` rather than introducing external axioms.

## Upstream Declarations Reused

- **`Cslib`**:
  - `Cslib.Algorithms.Lean.TimeM` (`TimeM`, `TimeM.tick`, `TimeM.ret_*`, `TimeM.time_*`)
  - `Cslib.Algorithms.Lean.Query.FreeM` (`FreeM`, `FreeM.lift`, `FreeM.eval`, `FreeM.countQueries`, `FreeM.countQueriesWeighted`)
  - `Cslib.Algorithms.Lean.Query.Bounds` (`FreeM.exists_countQueries_ge_clog`)
- **`CslibFrontier`**:
  - `CslibFrontier.Algorithms.Lean.KMP.Basic` (`List.IsPeriod`)
  - `CslibFrontier.Algorithms.Lean.ZFunction.Basic` (`zArray`, `zArray_size`, `zArray_getElem_eq_lcpLen_drop`)
  - `CslibFrontier.Algorithms.Lean.SuffixArray.Basic` (`suffixArray`, `lcpArray`, `suffixArray_perm`, `suffixArray_sorted`, `lcpArray_getElem_eq_lcpLen`)
  - `CslibFrontier.Foundations.Data.List.CommonPrefix` (`List.lcpLen`, `List.le_lcpLen_iff`)
- **`Mathlib`**:
  - `Finset`, `Fintype`, `Equiv.Perm`, `Nat.clog`, `Nat.gcd`, `Nat.choose`, `Nat.factorial`, `Relation.ReflTransGen`, `List.Nodup`, `List.Perm`, `List.Sublist`.
