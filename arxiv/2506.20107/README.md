# Formalization of `arXiv:2506.20107`

## Source & Attribution

- **Title**: *LZBE: an LZ-style compressor supporting $O(\log n)$-time random access*
- **Author(s)**: Hiroki Shibata, Yuto Nakashima, Yutaro Yamaguchi, Shunsuke Inenaga
- **Copyright**: Copyright © 2025 Hiroki Shibata, Yuto Nakashima, Yutaro Yamaguchi, Shunsuke Inenaga (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.20107 (`arXiv:2506.20107`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all mathematical definitions, lemmas, theorems, and algorithms of *LZBE: an LZ-style compressor supporting $O(\log n)$-time random access* (`arXiv:2506.20107`) in Lean 4 (`v4.36.0`) inside `namespace Papers.arxiv_2506_20107`, re-exported through [Papers/arxiv_2506_20107.lean](Papers/arxiv_2506_20107/).

All theorems in this formalization are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero megatheorem or conjecture axioms.

## Upstream Reuse (`Mathlib` and `CslibFrontier`)

- **`Mathlib`**: `ContextFreeGrammar`, `ContextFreeRule`, and `Symbol` (bridged directly to `SingleStringCFG` via `SingleStringCFG.toContextFreeGrammar` and `toContextFreeGrammar_language`), `Finset`, `Filter.Tendsto`, and `Nat.log`.
- **`CslibFrontier`**:
  - `CslibFrontier.Foundations.Data.List.CommonPrefix.List.lcpLen` (used in `LinearGreedy.lean` for LCP queries).
  - `CslibFrontier.Algorithms.Lean.SuffixArray.Basic` and `CslibFrontier.Algorithms.Lean.SuffixArray.Kasai` (`IsSuffixArray`, `lcpArray`, `kasai`, used in `LinearGreedy.lean` for `lcpLen_eq_finset_inf'_lcpArray` and `lcpLen_eq_finset_inf'_kasai`).
  - `CslibFrontier.Foundations.Data.Nat.InverseAckermann` (`Nat.ackermann`, `Nat.inverseAckermann`, used in `ORSPLowerBound.lean` for the Chazelle–Rosenberg lower bound and CFG/LZSE separation).

## Theorem-to-Source Correspondence

All source line references refer to `main.tex` (`arXiv:2506.20107`). Every Lean declaration below lives in `namespace Papers.arxiv_2506_20107`.

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| §2 CFG, SLP, size `g` (`L173-178`) | `SingleStringCFG`, `SingleStringCFG.toContextFreeGrammar_language`, `SLP`, `minCFGSize`, `cfgToSLP_expand`, `cfgToSLP_size_le` | `Defs.lean`, `GrammarRelation.lean` |
| §2 LZ coordinates, `jump`, derivation DAG (`L180-200`) | `LZSEFactor`, `LZSEFactorization`, `posL`, `posR`, `srcL`, `srcR`, `abs`, `rel`, `jump`, `restore`, `derivationEdge` | `Defs.lean` |
| §3 LZSE & greedy LZSE (`L207-213`) | `LZSEValid`, `minLZSESize`, `IsGreedyLZSE`, `IsLeftmostGreedyLZSE`, `greedyLZSE`, `greedyLZSESize` | `Defs.lean`, `Greedy.lean` |
| §3 LZSE → CFG (`O(z_se^2)`) (`L214-219`) | `LZSEFactorization.toSingleStringCFG`, `LZSEFactorization.toSingleStringCFG_expand`, `LZSEFactorization.toSingleStringCFG_size_le`, `minCFGSize_le_sq_add_minLZSESize` | `GrammarRelation.lean` |
| §3 Theorem 1: `z_se^OPT ≤ g` (`L238-248`) | `cfgToLZSE_expand`, `cfgToLZSE_size_le`, `minLZSESize_le_minCFGSize` | `GrammarRelation.lean` |
| §3 Theorem `thm:LZSE_grammar_differ` (`L274-276, 336-344`) | `lzse_grammar_separation` | `ORSPLowerBound.lean` |
| §3 Definition ORSP (`L279-287`) | `ORSPInstance`, `rangeProd`, `SemigroupCircuit`, `SemigroupCircuit.SolvesUniv`, `minSemigroupOps` | `ORSP.lean` |
| §3 Theorem `lem:ORSP_lowerbound` (`L289-291`) | `orsp_lower_bound` | `ORSPLowerBound.lean` |
| §3 ORSP string `T` (`z_se^g = 3m + 1`) (`L292-299`) | `orspString`, `greedyLZSESize_orspString` | `ORSP.lean` |
| §3 Lemma `lem:grammar_ORSP` (`L301-334`) | `cfgToORSPCircuit`, `minSemigroupOps_le_five_mul_minCFGSize` | `GrammarORSP.lean` |
| §3 `a^n` size remark (`L352-355`) | `log_add_one_le_minLZSESize_replicate`, `minLZSESize_replicate_le` | `GrammarRelation.lean` |
| §4 Theorem: `O(n)` greedy LZSE (`L379-381, 422-448`) | `markedGreedyLZSE`, `markedGreedyLZSE_eq_greedyLZSE`, `markedGreedyOps_le`, `lcpLen_eq_finset_inf'_kasai` | `LinearGreedy.lean` |
| §4 Lemma `lem:extended_factor_distinct` (`L396-407`) | `extendedFactor_ne_of_add_one_lt`, `count_extendedFactors_le_two` | `LinearGreedy.lean` |
| §4 Lemma: leftmost copy starts with `E_i` (`L409-420`) | `extendedFactor_isPrefix_of_leftmost_copy` | `LinearGreedy.lean` |
| §5 Theorem `thm:LZSE_random_access` (`L454-457`) | `LZSERandomAccess.build`, `LZSERandomAccess.access`, `LZSERandomAccess.lzse_random_access` | `RandomAccess.lean` |
| §5.1.1 Definition IBST (`L471-483, 501`) | `IsIBST`, `buildIBST`, `buildIBST_isIBST`, `buildIBST_ops_le` | `IBST.lean` |
| §5.1.1 & App. B Lemma `lem:IBST_intervalsearch` (`L494-500, 901-924`) | `SVLCA.build`, `SVLCA.query_spec`, `IBSTIndex.build`, `IBSTIndex.precomputeHints_ops_le`, `IBSTIndex.searchWithHint_spec` | `CBTBits.lean`, `LCA.lean`, `IBST.lean` |
| §5.1.2 Lemma `lem:SymCPD` (`L505-513`) | `FinDAG`, `FinDAG.symCPD_heavy_out_unique`, `FinDAG.symCPD_heavy_in_unique`, `FinDAG.symCPD_lightCount_le` | `SymCPD.lean` |
| §5.2 Lemma `lem:heavy_skip` (`L575-611`) | `HeavyPathIndex.build`, `HeavyPathIndex.skip`, `HeavyPathIndex.build_and_skip_spec` | `RandomAccess.lean` |
| §5.2 Algorithm 1 `alg:faster_random_access` (`L622-636`) | `LZSERandomAccess.accessLoop`, `LZSERandomAccess.access`, `algo1_char_exit_witness` | `RandomAccess.lean` |
| App. A Theorem: greedy ratio → 2 (`L802-880`) | `approxString`, `altApproxFact`, `greedyLZSESize_approxString`, `approxString_three_witness`, `greedy_approx_ratio_tendsto_two`, `exists_binary_family_greedy_approx_ratio_two` | `GreedyApproxFamily.lean`, `GreedyApproxLemmas.lean`, `GreedyApprox.lean` |
| App. B Theorem `thm:SymCPD_lineartime` (`L939-967`) | `RMQIndex.build`, `RMQIndex.query_spec`, `LZSEFactorization.computeSymCPD`, `LZSEFactorization.computeSymCPD_spec` | `CartesianRMQ.lean`, `SymCPD.lean` |
| Concrete ground witnesses | `paperExample_greedy_and_random_access_witness`, `exampleCFG_witness`, `exampleORSP_witness`, `exampleIBST_and_rmq_witness` | `Examples.lean` |

## Module Structure

- `Defs.lean`: Core definitions for `SingleStringCFG`, `SLP`, `LZSEFactor`, `LZSEFactorization`, coordinates, `jump`, `restore`, `derivationEdge`, `minCFGSize`, `minLZSESize`.
- `Greedy.lean`: `IsGreedyLZSE`, `IsLeftmostGreedyLZSE`, uniqueness, and constructive parser `greedyLZSE`.
- `LinearGreedy.lean`: Extended-factor lemmas, marked-candidate linear-time parser `markedGreedyLZSE`, and Kasai/LCP-array RMQ identity.
- `GrammarRelation.lean`: LZSE-to-CFG (`O(z_se^2)`), CFG-to-LZSE (Theorem 1), CFG-to-SLP, and `a^n` bounds.
- `ORSP.lean`, `GrammarORSP.lean`, `IntervalCircuit.lean`, `ORSPLowerBound.lean`: ORSP specification, CFG-to-circuit reduction, self-contained Chazelle–Rosenberg lower bound, and `Ω(α(n))` grammar-vs-LZSE separation.
- `CBTBits.lean`, `LCA.lean`, `IBST.lean`, `CartesianRMQ.lean`, `SymCPD.lean`, `RandomAccess.lean`: Schieber–Vishkin LCA, IBST with hinted queries, Vuillemin Cartesian-tree RMQ, linear-time SymCPD, heavy-path skipping, and `O(log n)` random access.
- `GreedyApproxFamily.lean`, `GreedyApproxLemmas.lean`, `GreedyApprox.lean`: Appendix A binary string family, exact greedy parse, and asymptotic ratio `2`.
- `Examples.lean`: Unconditional ground witnesses on non-degenerate inputs.

## Formalization Notes

1. **Factorization naming (`LZBE` vs. `LZSE`)**: The arXiv metadata title refers to the scheme as *LZBE*, whereas the staged source `main.tex` (`arXiv:2506.20107`) uses *LZSE* (*"LZ-Start-End"*). Lean declarations follow the staged LaTeX terminology (`LZSEFactor`, `LZSEFactorization`, etc.).
2. **IBST midpoint and search-interval notation (`main.tex:480, 909-916`)**: In the IBST definition (`main.tex:480`) and the proof of `lem:IBST_intervalsearch` (`main.tex:915`), the midpoint of $[a_0, a_m)$ (respectively $[a_s, a_c)$) is printed as $(a_m - a_0)/2$ (respectively $(a_c - a_s)/2$), while `main.tex:916` uses the arithmetic midpoint $(a_c + a_s)/2$ required by the halving argument. Likewise, `main.tex:909-910` writes $q \in [a_l, a_c)$ and $q \in [a_{c+1}, a_r)$ where the left and right hint subtrees handle $q \in [a_i, a_c)$ and $q \in [a_{c+1}, a_j)$. `IBST.lean` uses the arithmetic midpoint `(a lo + a hi) / 2` and proves `IBSTIndex.searchWithHint_spec` for all `q ∈ [a i, a j)`.
3. **Derivation DAG edge orientation wording (`main.tex:198, 963`)**: `main.tex:198` defines derivation DAG edges as $(F_i, F_j)$ from copy factor $F_i$ to source factor $F_j$, whereas `main.tex:963` writes `"edge from F_j to F_i"`. `SymCPD.lean` consistently orients edges as `(F_i, F_j)` (matching `main.tex:198, 505-513, 944-961`).
4. **Algorithm 1 char-factor exit guard (`main.tex:628-634`)**: In Algorithm 1 (`alg:faster_random_access`), each loop iteration invokes `heavy_skip` and immediately applies `jump` to the resulting exit pair `(F_t', r_t')`. When a heavy path ends at a char factor `F_t'` and the query stays on the heavy path until `F_t'`, the exit factor is already a char factor and should be returned directly rather than jumped from. `RandomAccess.lean` handles this explicitly via `ExitKind.bottom` (returning directly when `F_t'` is a char factor, vs. jumping on copy factors / `ExitKind.left` / `ExitKind.right`) in `LZSERandomAccess.accessLoop`; the compiling witness `Papers.arxiv_2506_20107.algo1_char_exit_witness` (`RandomAccess.lean`, using `algo1CharExitExample` expanding to `[true, true]`) exhibits a valid 2-factor LZSE factorization whose unique heavy path reaches its char factor directly.
5. **Appendix A exact greedy factor count (`main.tex:860-865`)**: For the binary string family $T_{m-1,m-1}$ (`approxString m`, `m ≥ 3`), `main.tex:864` gives the greedy factor count as $2m + 5 + 2(m - 1)^2 = 2m^2 - 2m + 7$. For each group $2 \le i < m$, the final factor absorbs the trailing `b` into a single factor of length $2^{m-1} + 1$, giving $2m - 3$ factors per group rather than $2m - 2$ and an exact greedy count of $2m^2 - 3m + 9$ (`greedyLZSESize_approxString`). The compiling witness `Papers.arxiv_2506_20107.approxString_three_witness` (`GreedyApprox.lean`) verifies that for $m = 3$, `greedyLZSESize (approxString 3) = 18` (rather than `2 * 3^2 - 2 * 3 + 7 = 19`), while `(altApproxFact 3).size = 15`. The asymptotic theorem of Appendix A (`main.tex:802-804`) holds unconditionally: `(2m^2 - 3m + 9) / (m^2 + 6) → 2` as `m → ∞` (`greedy_approx_ratio_tendsto_two`, `exists_binary_family_greedy_approx_ratio_two`).
6. **Section 4 linear-time greedy model (`main.tex:377-449`)**: `LinearGreedy.lean` formalizes both structural lemmas (`count_extendedFactors_le_two` and `extendedFactor_isPrefix_of_leftmost_copy`), proves exact agreement and the operation bound `markedGreedyOps T ≤ 3 * T.length` for the marked-candidate parser `markedGreedyLZSE`, and connects LCP queries to `CslibFrontier`'s suffix array and Kasai LCP array (`lcpLen_eq_finset_inf'_kasai`), abstracting low-level word-RAM suffix-tree / WLA / NMA pointer structures.
7. **Explicit random-access constants (`thm:LZSE_random_access`)**: `LZSERandomAccess.lzse_random_access` (`RandomAccess.lean`) proves `totalIBSTNodes ≤ 3 * F.size`, `buildOps ≤ 84 * F.size + 6`, and `(ra.access p).2 ≤ 21 * Nat.log 2 F.expand.length + 6` for every `p < F.expand.length`.
