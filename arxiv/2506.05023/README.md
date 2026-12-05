# Compressing Hypergraphs using Suffix Sorting (`arXiv:2506.05023`)

A complete Lean 4 formalization of the mathematical definitions, data-structure invariants, algorithms, query correctness theorems, complexity bounds, and empirical-entropy analysis in *"Compressing Hypergraphs using Suffix Sorting"* by Enno Adler, Stefan Böttcher, and Rita Hartel (`arXiv:2506.05023`). Every theorem is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms. Four minor discrepancies in the paper's prose descriptions and algorithms are documented collegially in `## Formalization Notes` below, each backed by a compiling counterexample on a valid hypergraph and its corresponding unconditional repair.

## Source & Attribution

- **Title**: *Compressing Hypergraphs using Suffix Sorting*
- **Author(s)**: Enno Adler, Stefan Böttcher, Rita Hartel
- **Copyright**: Copyright © 2025 Enno Adler, Stefan Böttcher, Rita Hartel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.05023 (`arXiv:2506.05023`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

All declarations live in `namespace Papers.arxiv_2506_05023` and are re-exported by `Papers/arxiv_2506_05023.lean`.

| Paper item (`main.tex`) | Lean declaration(s) | Summary |
| :--- | :--- | :--- |
| Preliminaries: $M_G = \sum \mathrm{rank}(e) = \sum \mathrm{degree}(v)$ (`main.tex:113–117`) | `totalRank_eq_sum_degree`, `totalRank_eq_card_flags` | Handshaking and flag-count identities on `MultiHypergraph ℕ E`. |
| Preliminaries: `rank`/`select`, $D$, $\Psi_{\mathrm{CSA}}$ (`main.tex:125–136`) | `selectT_spec`, `rankD_sub_one_eq_text_sa`, `psiCSA_single_cycle`, `psiCSA_recovers_rotation` | Exact `rank`/`select` specification, $T[\mathrm{SA}[i]] = \mathrm{rank}_D(i, 1) - 1$, single-cycle property of $\Psi_{\mathrm{CSA}}$, and rotation recovery. |
| Construction & Algorithm 1 (`constructT`, `main.tex:139–176`) | `constructT`, `reconstructEdges_constructT`, `bitvectorD_getElem_eq_true_iff`, `mem_nodeInterval_iff`, `degree_eq_nodeInterval_len` | Edge reconstruction from $T$, unary-degree bitvector $D$, node intervals $S(v)$, and $\mathrm{degree}(v) = \lvert S(v) \rvert$. |
| **Theorem 1 (`theorem:suffix_order`, `main.tex:405–429`)** | `theorem_suffix_order`, `psiCSA_lt_iff_le`, `psiCSA_gt_iff_lt`, `no_adjacent_eq_of_no_duplicate_loops` | $T[j+1] \le T[j] \implies T[j+1..] < T[j..]$, CSA sign equivalences $\Psi_{\mathrm{CSA}}[i] < i \iff T[\mathrm{SA}[i]+1] \le T[\mathrm{SA}[i]]$ and $i < \Psi_{\mathrm{CSA}}[i] \iff T[\mathrm{SA}[i]] < T[\mathrm{SA}[i]+1]$, and no-runs property (under standard descending lexicographic edge order; see Note 1). |
| **Theorem 2 (`theorem:increasing_subsequence`, `main.tex:220, 431–442`)** | `psi_strictMonoOn_nodeInterval`, `theorem_increasing_subsequence` | $\Psi$ is strictly increasing on each $S(v)$ and partitions into $\lvert V_G \rvert$ contiguous strictly increasing subsequences. |
| Algorithm 2 (`adjustΨ`, `main.tex:178–206, 441`) | `suffixArray_paddedText`, `psiCSA_padded_strictMonoOn_symbol`, `adjustPsiPadded_constructT_eq_psi` | Sentinel-padded CSA preserves $\mathrm{SA}(T)$, restores strict monotonicity of $\Psi'_{\mathrm{CSA}}$ on symbol intervals, and makes `adjustΨ` produce $\Psi$ exactly (see Note 2). |
| Decompression & $\Psi_\Delta$ (`main.tex:209–215, 225`) | `psiOfEdges_le_self_iff_last_in_block`, `decompressEdges_eq_edges`, `decodePsiDelta_psiDelta` | Unique cycle representative $\Psi[i] \le i$ per hyperedge, exact multiset decompression of $E_G$ (see Note 3), and exact decoding of $\Psi_\Delta$ in $\le t$ additions. |
| Space & Empirical Entropy (`main.tex:218–223`) | `bitvectorD_size_bound`, `zeroOrderEntropy_eq_pmf_entropy`, `zeroOrderEntropy_le_log_verts`, `totalRank_mul_zeroOrderEntropy_le`, `kthOrderEntropy_zero`, `kthOrderEntropy_le_zeroOrderEntropy`, `kthOrderEntropy_constructT_le` | $\lvert D \rvert = M_G + 1$ ($1.45(M_G + 1)$ bits with rank/select overhead), $H_0(T)$ identified with `Cslib.Probability.PMF.entropy`, and $0 \le H_k(T) \le H_0(T) \le \log_2 \lvert V_G \rvert$. |
| Queries: `degree` & `contains` (`main.tex:235–250, 260`) | `degreeQuery_eq_degree`, `containsCheckEdge_spec`, `containsQuery_eq_filter`, `containsQuerySteps_le`, `avg_degree_mul_maxRank` | Exactness of `degree(v)` and `contains(Q)` with all four early-discard conditions, per-query $\Psi$-step bound $\le \min_{v \in Q} \mathrm{degree}(v) \cdot R$, and average $(M_G / \lvert V_G \rvert) R$. |
| **Theorem 3 (`theorem:exists_correct`, `main.tex:252–262, 444–458`)** | `theorem_exists_correct`, `eval_existsQueryM`, `countQueries_existsQueryM_le`, `avg_logb_degree_le` | Exact `exists(Q)` multiplicity via $2\lvert Q \rvert$ backward binary searches on $\Psi$, probe bound $2\sum_{v \in Q}(\lfloor \log_2 \mathrm{degree}(v) \rfloor + 1)$ in `Cslib.FreeM`, and Jensen average bound $\frac{1}{\lvert V_G \rvert}\sum \log_2 \mathrm{degree}(v) \le \log_2(M_G / \lvert V_G \rvert)$ (see Note 4). |
| Running Example $H$ & Witnesses (`main.tex:107–205`) | `exampleH_isValid`, `exampleH_totalRank`, `exampleH_constructT`, `exampleH_suffixArray`, `exampleH_bitvectorD`, `exampleH_psi`, `exampleH_adjustPsiPadded`, `exampleH_queries` | Non-vacuity witness for `IsValidHypergraph` matching every value of $H$ in Figures 1–3. |

## Upstream Library Reuse

- **`PaperLib.Combinatorics.Hypergraph.MultiHypergraph`**: edge-indexed finite multi-hypergraph carrier `MultiHypergraph ℕ E`, `degree`, `flags`, `sum_degree_eq_sum_card_inc`, and `sum_card_inc_eq_card_flags`.
- **`CslibFrontier.Algorithms.Lean.SuffixArray.Basic`**: `Cslib.Algorithms.Lean.SuffixArray.suffixArray`, `IsSuffixArray`, `isSuffixArray_suffixArray`, `isSuffixArray_iff_eq_suffixArray`, and `IsSuffixArray.lt_iff_drop_lt`.
- **`CslibFrontier.Algorithms.Lean.Query.BinarySearch`**: `Cslib.Algorithms.Lean.lowerBound`, `lowerBound_spec`, `Cslib.Query.lowerBoundBy`, `eval_lowerBoundBy`, and `countQueries_lowerBoundBy_le` over `Cslib.FreeM`.
- **`CslibFrontier.Probability.Entropy`**: `Cslib.Probability.PMF.entropy`, `entropy_nonneg`, `entropy_le_log_card`, and `entropy_eq_sum_surprisal`.
- **`Mathlib`**: finite sorting (`Finset.sort`, `Multiset.sort`), `PMF.ofFintype`, `Real.concaveOn_negMulLog`, and `strictConcaveOn_log_Ioi`.

## Module Structure

- `Papers/arxiv_2506_05023.lean`: top-level export module.
- `Papers/arxiv_2506_05023/Defs.lean`: core hypergraph, `rank`/`select`, `constructT`, `SA`, `D`, `Ψ_CSA`, `adjustΨ`, sentinel-padding, `Ψ`, and `Ψ_Δ` definitions.
- `Papers/arxiv_2506_05023/SuffixOrder.lean`: edge reconstruction, Theorem 1, bitvector $D$ characterization, and $\Psi_{\mathrm{CSA}}$ single-cycle / rotation recovery.
- `Papers/arxiv_2506_05023/PsiCycles.lean`: Theorem 2, sentinel-padded `adjustΨ` correctness, exact decompression, and `Ψ_Δ` decoding.
- `Papers/arxiv_2506_05023/ContainsQuery.lean`: `degree(v)`, `contains(Q)` with all four discard conditions, and step/average bounds.
- `Papers/arxiv_2506_05023/ExistsQuery.lean`: Theorem 3, `Cslib.FreeM` binary-search query complexity, Jensen average bound, and literal forward `exists` definition.
- `Papers/arxiv_2506_05023/Analysis.lean`: space bound for $D$, zero-order empirical entropy $H_0(T)$, and $k$-th order empirical entropy $H_k(T)$.
- `Papers/arxiv_2506_05023/Witnesses.lean`: concrete running example $H$ and the four counterexample theorems below.

## Formalization Notes

During formalization of `arXiv:2506.05023`, four localized discrepancies between prose/pseudocode statements and the mathematical proofs or edge cases surfaced. Each is witnessed by a compiling theorem on a valid hypergraph (`IsValidHypergraph`) under standard Lean axioms and resolved cleanly in the main theorems:

1. **Prefix tie-breaking in `constructT` (`main.tex:141` vs. Theorem 1 proof `main.tex:413`).**
   Section "Construction" (`main.tex:141`) states that if hyperedge $e_p$ is a proper prefix of $e_q$, then the shorter edge $e_p$ precedes $e_q$ in $T$. On the valid hypergraph $G_1 = (\{0, 1\}, \{\{0\}, \{0, 1\}\})$, shorter-prefix-first sorting (`constructTShortPrefixFirst`) gives $T = [0, 0, 1]$, where $T[1] \le T[0]$ yet $T[1..] = [0, 1] > [0, 0, 1] = T[0..]$, violating Theorem 1 (`theorem:suffix_order`). This is formalized in `Papers.arxiv_2506_05023.counterexample_shortPrefixFirst_suffixOrder`. Adopting standard descending lexicographic order (`descLex`, where a longer extension precedes a proper prefix — matching the case analysis in the proof of Theorem 1 at `main.tex:413` and the paper's example $H$) yields $T = [0, 1, 0]$ on $G_1$ and makes `theorem_suffix_order`, edge reconstruction, and `theorem_increasing_subsequence` hold unconditionally.

2. **Top/bottom sentinels required for Algorithm 2 (`adjustΨ`) and $\Psi_{\mathrm{CSA}}$ monotonicity (`main.tex:178–201, 433` vs. `main.tex:441`).**
   Algorithm 2 (`main.tex:178–201`) and Step 1 of the proof of Theorem 2 (`main.tex:433`) are stated on unpadded $T$ and $\Psi_{\mathrm{CSA}}$, while Step 3 of the proof of Theorem 2 (`main.tex:441`) notes that the HyperCSA implementation prepends a highest sentinel and appends a lowest sentinel before building $\Psi_{\mathrm{CSA}}$ and strips the resulting sentinel 2-cycle $\{0, M_G + 1\}$. Without these sentinels:
   - On the valid hypergraph $G_2 = (\{0, 1\}, \{\{1\}, \{0\}\})$, unpadded `adjustPsi` applied to $\Psi_{\mathrm{CSA}} = [1, 0]$ leaves $[1, 0]$ (a 2-cycle) instead of the true $\Psi = [0, 1]$ (`Papers.arxiv_2506_05023.counterexample_unpadded_adjustPsi`).
   - On the valid hypergraph $G_3 = (\{0, 1, 2\}, \{\{1\}, \{0, 2\}, \{0, 1, 2\}, \{0, 1, 2\}\})$, unpadded $\Psi_{\mathrm{CSA}}$ takes values $[3, 0, 1]$ on $S(2) = \{6, 7, 8\}$, which is not strictly increasing (`Papers.arxiv_2506_05023.counterexample_unpadded_psiCSA_not_mono`).
   Padding $T$ as `paddedText T = [⊤] ++ T ++ [⊥]` over `WithBot (WithTop ℕ)` preserves $\mathrm{SA}(T)$ (`suffixArray_paddedText`), makes $\Psi'_{\mathrm{CSA}}$ strictly increasing on every symbol interval (`psiCSA_padded_strictMonoOn_symbol`), and causes `adjustPsiPadded` to produce the exact edge-cycle permutation $\Psi$ for every valid hypergraph (`adjustPsiPadded_constructT_eq_psi`).

3. **Rank-1 loops in decompression and `contains` discard conditions (`main.tex:213, 247–248` vs. Figure 2 `main.tex:205` & `main.tex:437`).**
   Section "Decompression" (`main.tex:213`) scans SA-positions satisfying the strict inequality $\Psi[i] < i$, and discard conditions 3–4 of `contains` (`main.tex:247–248`) similarly test $\Psi[j] < j$. For a rank-1 hyperedge (loop) $\{v\}$, the unique SA-position $i$ representing that edge is a fixed point $\Psi[i] = i$, so strict `<` omits all rank-1 loops. On the paper's own running example $H$ (which has two $\{2\}$ loops), `decompressEdgesStrictLt` outputs only 3 hyperedges instead of 5 (`Papers.arxiv_2506_05023.counterexample_strict_lt_decompression`). Replacing `<` with $\Psi[i] \le i$ (matching Figure 2 at `main.tex:205` and the cycle characterization at `main.tex:437`) characterizes the unique highest-node representative of every edge block (`psiOfEdges_le_self_iff_last_in_block`) and makes both `decompressEdges_eq_edges` and `containsQuery_eq_filter` hold for all valid multi-hypergraphs including loops.

4. **Forward bounding-box `exists` procedure vs. backward binary search for Theorem 3 (`main.tex:254, 456` vs. `main.tex:262, 444–446`).**
   Section "Queries" (`main.tex:254`) describes answering `exists(v_0, …, v_n)` by stepping forward from $v_0$ to $v_n$ and back to $v_0$, replacing the image $\Psi[\mathcal{S}]$ at each step by its bounding interval $[\Psi[\min \mathcal{S}], \Psi[\max \mathcal{S}]]$. Because $\Psi[\mathcal{S}]$ need not be contiguous inside $S(v_i)$, taking the bounding box can sweep in intermediate SA-positions belonging to unrelated hyperedges. On the valid, simple, loop-free hypergraph $G_4 = (\{0, 1, 2, 3\}, \{\{0, 2\}, \{0, 1, 2, 3\}, \{0, 1, 2\}\})$ with query $Q = \{0, 1, 2\}$ (true multiplicity $1$), the literal forward bounding-box procedure (`forwardExistsQuery`) returns $3$, and even returning $\lvert \mathcal{S} \rvert$ at the final step (`forwardExistsQueryCard`) returns $2$ because the intermediate bounding box on $S(2)$ absorbs $\{0, 2\}$ (`Papers.arxiv_2506_05023.counterexample_forward_exists`). Theorem 3 itself (`theorem:exists_correct`: `exists` can be solved via $2(n + 1)$ binary searches on $\Psi$) holds unconditionally by running standard CSA backward search over $v_n, v_{n-1}, \dots, v_0$ starting from $S(v_0)$: since $\Psi$ is strictly increasing on each $S(v)$ (Theorem 2), every preimage $\{i \in S(v) : \Psi[i] \in I\}$ is an exact contiguous subinterval computed by two binary searches (`backwardStep_spec`, `theorem_exists_correct`, `countQueries_existsQueryM_le`).
