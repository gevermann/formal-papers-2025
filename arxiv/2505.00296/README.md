# Minimizing Envy and Maximizing Happiness in Graphical House Allocation (`arXiv:2505.00296`)

Lean 4 formalization of *Minimizing Envy and Maximizing Happiness in Graphical House Allocation* by Anubhav Dhar, Ashlesha Hota, Palash Dey, and Sudeshna Kolay (`arXiv:2505.00296`).

All formalizable compiled theorems, claims, corollaries, algorithms, and remarks of `arXiv:2505.00296` are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero `admit`, zero `native_decide`, and zero megatheorem axioms. Every algorithmic upper bound and `NP`-hardness reduction is verified on the native multi-tape Turing machine complexity model from `CslibFrontier`.

## Source & Attribution

- **Title**: *Minimizing Envy and Maximizing Happiness in Graphical House Allocation*
- **Author(s)**: Anubhav Dhar, Ashlesha Hota, Palash Dey, Sudeshna Kolay
- **Copyright**: Copyright © 2025–2026 Anubhav Dhar, Ashlesha Hota, Palash Dey, Sudeshna Kolay (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.00296 (`arXiv:2505.00296`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

Every declaration below lives in `namespace Papers.arxiv_2505_00296` and is re-exported by `Papers/arxiv_2505_00296.lean`.

| Paper Result | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Core model: **OHAAN**, **OHHAAN**, **OHAANR**, **OHAANR-H**, `f`-balanced-separability (Sections 2 & 4.2) | `GHAInstance`, `AnnotatedGHAInstance`, `envy`, `happiness`, `annotatedEnvy`, `IsMinEnvy`, `IsOptimallyHappy`, `IsAnnotatedMinEnvy`, `IsAnnotatedOptimallyHappy`, `IsBalancedSeparator`, `IsBalancedSeparable`, `OHAAN`, `OHAANRestricted`, `annotatedEnvy_empty_eq_envy` | `Defs.lean` |
| Claim 3.2: envy equals sum of edge weights for `d = 1` | `d1Weight`, `envy_eq_sum_d1Weight`, `sum_d1HappyWeight`, `isOptimallyHappy_of_min_lex`, `hungarian_rectangular_optimal` | `PolyTimeD1.lean` |
| Theorem 3.1: polynomial-time algorithm for **OHAAN** when `d = 1` | `solveD1`, `computableInPolyTime_solveD1`, `solveD1_correct` | `PolyTimeD1.lean` |
| Corollary 3.3: polynomial-time algorithm for **OHHAAN** when `d = 1` | `solveD1Happy`, `computableInPolyTime_solveD1Happy`, `solveD1Happy_correct` | `PolyTimeD1.lean` |
| Theorem 3.4: `NP`-hardness of **OHAAN** on complete bipartite graphs with `d ≤ 2` | `thm_bip_d_2` | `BipartiteHardness.lean` (using `ChainSwap.lean`, `RegularizeGraph.lean`) |
| Claims 3.8 & 3.9 (Appendix Claims B.1 & B.2): equivalence between `|A| = |H|` identical-preference **OHAAN** and `1/2`-vertex separator | `clm_half_vs_equiv`, `clm_half_exact` | `ThreeRegularHardness.lean` |
| Theorem 3.6: `NP`-hardness of **OHAAN** on 3-regular graphs with `|A| = |H|` and identical preferences | `thm_3reg_hard` | `ThreeRegularHardness.lean` (using `MinBisection3Reg.lean`) |
| Theorem 4.1, Algorithm 1 & Remark 4.2: `2^{n + 2|E_A|} · (n + m)^{O(1)}` exact algorithm for **OHAAN** and **OHHAAN** | `solveExactEdge`, `solveExactEdge_correct`, `thm_exp_edge` | `ExactEdge.lean` (using `ExactUtils.lean`) |
| Section 4.2 structural fact: graphs of treewidth `≤ tw` are `(tw + 1)`-balanced-separable | `isBalancedSeparable_treewidth_le` | `TreewidthSeparator.lean` |
| Theorem 4.5, Algorithm 3 & Remark 4.6: `O((n + m + 1)^e · 2^{m + O(f(n) log² n + n)})` balanced-separator recursive algorithm for **OHAANR**, **OHAANR-H**, **OHAAN**, and **OHHAAN** | `solveSepRecAnnotated`, `solveSepRec`, `solveSepRecAnnotated_correct`, `solveSepRec_correct`, `thm_sep_rec`, `thm_sep_rec_gha` | `SeparatorRec.lean` (using `SeparatorBounds.lean`, `SeparatorFind.lean`, `SeparatorCore.lean`, `SeparatorStack.lean`, `SeparatorPoly.lean`) |
| Corollary 4.7 (Part 1): `2^{O((tw + 1) log² n + n)}` worst-case time for treewidth `≤ tw` graphs with `m = O(n)` | `cor_sep_rec_treewidth` | `SeparatorRec.lean` |
| Corollary 4.7 (Part 2): `2^{O(n)}` worst-case time for `O(n / log n)`-balanced-separable graphs with `m = O(n)` | `cor_sep_rec_sublinear` | `SeparatorRec.lean` |
| Theorem 5.1, Algorithm 4 & Remark 5.2: `(2m)^{vc} · (n + m)^{O(1)}` XP algorithm for **OHAAN** and **OHHAAN** parameterized by vertex cover number `vc` | `solveVcXP`, `solveVcGivenCover_correct`, `solveVcXP_correct`, `thm_xp_vc`, `thm_xp_vc_of_cover` | `VertexCoverXP.lean` (using `RadixCounter.lean`, `MinVertexCover.lean`, `VertexCoverEval.lean`) |
| Theorem 5.3: `NP`-hardness of **OHAAN** on complete bipartite graphs with one part of size `≤ n^ε` (`ε ∈ (0, 1)`) and each house preferred by at most 4 agents | `thm_vc_bip` | `VcBipHardness.lean` |
| Theorem 5.5 (Appendix Theorem D.1): `NP`-hardness of **OHAAN** on split graphs with max clique `≤ n^ε` (`ε ∈ (0, 1)`) and each house preferred by at most 3 agents | `thm_vc_split` | `VcSplitHardness.lean` |

## Module Structure & Reused Foundations

The formalization is organized into 22 focused modules under `Papers/arxiv_2505_00296/` plus the root umbrella `Papers/arxiv_2505_00296.lean`:

- **Core model**: `Defs.lean`.
- **Unique-preference (`d = 1`) polynomial-time algorithms**: `PolyTimeD1.lean`, reusing `CslibFrontier.Algorithms.WordRAM.Hungarian.Programs` and `CslibFrontier.Computability.WordRAM.Turing.ListOutput` for polynomial-time minimum-weight bipartite matching.
- **Graph-structure hardness reductions**: `ChainSwap.lean`, `RegularizeGraph.lean`, `BipartiteHardness.lean` (reducing from `CslibFrontier.Computability.Complexity.Problems.Clique.Clique_npHard`), `MinBisection3Reg.lean`, and `ThreeRegularHardness.lean` (reducing from `CslibFrontier.Computability.Complexity.Problems.MaxCut.Simple.SimpleMaxCut_npHard`).
- **Exact exponential algorithm (`2^{n + 2|E_A|}`)**: `ExactUtils.lean`, `ExactEdge.lean`.
- **Balanced-separator recursive algorithm**: `TreewidthSeparator.lean` (reusing `CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.*`), `SeparatorBounds.lean`, `SeparatorFind.lean`, `SeparatorCore.lean`, `SeparatorStack.lean`, `SeparatorPoly.lean`, and `SeparatorRec.lean`.
- **Vertex-cover parameterization & hardness**: `RadixCounter.lean`, `MinVertexCover.lean`, `VertexCoverEval.lean`, `VertexCoverXP.lean`, `VcBipHardness.lean`, and `VcSplitHardness.lean`.

## Formalization Notes

- **Multi-tape Turing machine model and encoding conventions**: All algorithmic runtime bounds (`ComputableInPolyTime`, `ComputableInTimeO`) and `NP`-hardness proofs (`NPHard`) are verified directly in `CslibFrontier`'s native multi-tape Turing machine model (`Turing.MultiTapeTM` and `Cslib.Complexity`), using explicit canonical bit-string encodings `GHAInstance.encGHAInstance`, `AnnotatedGHAInstance.encAnnotatedGHAInstance`, and `encOHAANDecision`.
- **1/2-vertex separator equivalence (`clm_half_exact`, Claim 3.9 / Appendix Claim B.2)**: The formalization of Claim 3.9 (`clm_half_exact` in `ThreeRegularHardness.lean`) adds the necessary size hypothesis `hkn : 2 * (k / 2) ≤ n` (where `n = |V|`), since no separator subset `S ⊆ V` can have cardinality `2 * ⌊k / 2⌋ > |V|`. In the full reduction (`halfVSToOHAAN_mem_iff` and `thm_3reg_hard`), the case `2 * (k / 2) ≥ n` is handled directly.
- **Split-graph clique-size bound (`thm_vc_split`, Theorem 5.5 / Appendix Theorem D.1)**: The theorem statement `thm_vc_split` is formalized directly. In the reduction construction (`vcSplitInstance` in `VcSplitHardness.lean`), because every independent-set agent `a^j_e` is adjacent to all `N` vertices of the clique `C = {a_v | v ∈ V}`, the sets `C ∪ {a^j_e}` form cliques of size `N + 1`. To ensure the maximum clique size satisfies `|K| ≤ n^ε` (not just `|C| = N ≤ n^ε`), the formalization sets the replication parameter to `t = (N + 1)^{⌈1/ε⌉}` rather than `N^{⌈1/ε⌉}` as written in the proof of Theorem 5.5.
- **Balanced-separator recurrence (`thm_sep_rec`, `cor_sep_rec_treewidth`, `cor_sep_rec_sublinear`)**:
  - In the proof of Theorem 4.5, the bound `f(n) + f(2n/3) + f(4n/9) + ⋯ ≤ f(n) · O(log n)` implicitly uses non-decreasing growth of `f`. Accordingly, `thm_sep_rec` and `thm_sep_rec_gha` state `Monotone f` explicitly. For `cor_sep_rec_sublinear` (Corollary 4.7, Part 2), no monotonicity assumption on `f` is required: the proof monotonizes `f` via `t ↦ sup_{u ≤ t} f(u)` while preserving the bound `Cf · t / log(t + 2)` because `u ↦ u / log(u + 2)` is monotone on `ℕ`.
  - In `thm_sep_rec`, the native multi-tape TM runtime is stated as `O((n + m + 1)^e · 2^{m + 10 · f(n) · log²(n + 2) + 250 · n})` to retain the exact polynomial tape overhead when `m` is arbitrarily large relative to `n`. Whenever `m ≤ Cm · n` (the hypothesis of Corollary 4.7), the polynomial factor `(n + m + 1)^e` is absorbed completely into the exponent, yielding pure `2^{O((tw + 1) · log²(n + 2) + n)}` in `cor_sep_rec_treewidth` and pure `2^{O(n)}` in `cor_sep_rec_sublinear`.
  - The recursive procedure in Algorithm 3 is implemented via an explicit bounded-depth stack machine (`SeparatorStack.lean`) inside `exists_computableInTimeAndSpace_iterateWhile`, so every call frame and intermediate tape state is bounded in size by `O((n + m + 1)^3)`.
- **Vertex-cover XP algorithm (`thm_xp_vc`)**: Algorithm 4 assumes a minimum vertex cover `S` of size `vc`. Our `solveVcXP` computes an optimal vertex cover of size `minVertexCoverNum x.graph` from scratch in phase 1 (via iterative-deepening 2-way edge branching in time `O(2^{vc} · (n + m)^{O(1)})`, `MinVertexCover.lean`) before running phase 2 (`(2 · max(m, 1))^{vc}` rounds of Hungarian matching, `VertexCoverEval.lean` and `VertexCoverXP.lean`), so `thm_xp_vc` requires no external vertex-cover oracle. The companion theorem `thm_xp_vc_of_cover` specializes the bound to any given vertex-cover size upper bound `k : GHAInstance → ℕ`.
- **Edge cases (`m = 0`, `n = 0`, `n > m`)**: Where the paper writes `(2m)^{vc}` or `log n`, the Lean statements use `2 * max m 1` and `Real.log (n + 2)` so all bounds hold uniformly for every `n, m ∈ ℕ` without degenerate `0^0` or `log 0` singularities.
