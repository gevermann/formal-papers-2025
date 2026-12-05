# Even Faster Algorithm for the Chamfer Distance (`arXiv:2505.08957`)

Lean 4 (`v4.36.0`) formalization of **Ying Feng** and **Piotr Indyk**, *Even Faster Algorithm for the Chamfer Distance* (`arXiv:2505.08957`). All definitions, lemmas, claims, conditions, and theorems from the compiled manuscript (`main.tex`, including Appendices A and B) are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with compiling counterexample theorems for seven local edge-case and statement adjustments and non-degenerate joint-hypothesis non-vacuity witnesses for all headline results.

## Source & Attribution

- **Title**: *Even Faster Algorithm for the Chamfer Distance*
- **Author(s)**: Ying Feng, Piotr Indyk
- **Copyright**: Copyright © 2025 Ying Feng, Piotr Indyk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.08957 (`arXiv:2505.08957`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2505_08957` and are re-exported by `Papers/arxiv_2505_08957.lean`.

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2505_08957.Defs` | `ℓ₁` metric (`l1Dist`), nearest-neighbor distance (`optDist`), Chamfer distance (`chamferDist`), distortion bound `D = min(d, 3 log n)`, shifted grid hashes (`quadHashFloor`, `quadHashCeil`), transposed bit strings (`quadHashTransposeString`), LCP length (`lcpLen`), and `f`-Chamfer distributions (`IsChamferDist`). |
| `Papers.arxiv_2505_08957.QuadTree` | Section 3 correctness: Claim 3.1 (`claim_prefix_iff`), Claim 3.2 (`claim_cite_eq_le`, `claim_cite_ne_le`), Lemma 3.3 (`lemma_cube`, `lemma_cube_ceil`), Lemma 3.4 (`lemma_logn_below_top`, `lemma_logn`), and Theorem 3.5 (`theorem_quadtree`). |
| `Papers.arxiv_2505_08957.QuadTreeRuntime` | Section 3 bit-packing, periodic masks, square and rectangular bit-matrix transposition (`transposeRec`), repaired `concatenateRec`, sorted-array LCP maximization, and `Cslib.WordRAM` proofs of Claims 3.7–3.8. |
| `Papers.arxiv_2505_08957.QuadTreeBitRotate` | 3-reversal bit-address rotation (`swapAddrBits`, `rotateAddrSwaps`) realizing Case 2 bit-matrix transposition in `O(d log log n)` Word-RAM operations. |
| `Papers.arxiv_2505_08957.QuadTreeWordRAM` | Symbolic-execution `Cslib.WordRAM` proofs of Lemma 3.6 Cases 1 and 2 (`lemma_transpose_hx_case1_wordram`, `lemma_transpose_hx_case2_wordram`) and Theorem 3.9 (`theorem_quadtree_runtime`). |
| `Papers.arxiv_2505_08957.TournamentCauchy` | Section 4 & Appendix B Cauchy projection machinery (`cauchyVecMeasure`, `cauchyProjMeasure`) and Lemma 4.1 (`lemma_comparison`, `lemma_comparison_bad_cover`). |
| `Papers.arxiv_2505_08957.Tournament` | Section 4 `Tournament` algorithm: uniform random permutation and sample spaces (`PermOutcome`, `tournamentMeasure`), Lemmas 4.2–4.5, Theorem 4.6 (`theorem_tournament_correct`), linear-time median selection (`[BFP73]`, `median_selection_queries_le`), repaired Theorem 4.7 (`theorem_tournament_time`), and Chamfer-regime runtime (`theorem_tournament_time_chamfer_regime`). |
| `Papers.arxiv_2505_08957.RejectionSampling` | Section 5 probability infrastructure: finite-PMF expectation/Markov/Chebyshev, Lemma 5.1 (`lemma_general`), Conditions 5.2–5.3, Claims 5.4–5.5, Lemma 5.6 (`lemma_size`), Lemma 5.7 (`lemma_equivalent`), and exact first-`s` accepted-sample distribution (`extractFirstS_prob_eq`). |
| `Papers.arxiv_2505_08957.MainTheorem` | Repaired two-batch `Chamfer-Estimate`: Theorem 5.8 (`theorem_chamfer_estimate_correct`), end-to-end coupled Theorem 1.1 correctness (`theorem_main_correct`), and Theorem 5.9 / Theorem 1.1 runtime (`theorem_chamfer_estimate_time`). |
| `Papers.arxiv_2505_08957.PrecisionReduction` | Appendix A: 1D sorted adjacent nearest neighbors (`oneDimNearestNeighbor_at_adjacent`), Lemma A.2 (`lemma_coarse_estimate`, `coarseEst_time`), and Claim A.1 / Lemma A.3 of `[BIJ24]` (`claim_precision_reduction`). |
| `Papers.arxiv_2505_08957.SourceNotes` | Compiling public counterexample theorems for all seven items in `## Formalization Notes` and non-degenerate joint-hypothesis non-vacuity witnesses for all headline theorems. |

### Upstream Declarations Reused

- **`Mathlib`**: Lebesgue/Bochner integration, product measures, Cauchy probability measures, real analytic bounds (`Real.exp_one_lt_d9`, `Real.log_two_lt_d9`, `Real.pi_gt_three`, `Real.arctan`), and finite-set combinatorics.
- **`Cslib` & `CslibFrontier`**:
  - `Cslib.Probability.PMF` (`PMF.uniformOfFintype`), `CslibFrontier.Probability.IID`, `CslibFrontier.Probability.PMF.{Event,Expect,Uniform}`
  - `CslibFrontier.Probability.LocalitySensitiveHash.PStable` (`Cslib.Probability.uniformInterval`, `measureReal_uniformInterval_floor_eq`)
  - `CslibFrontier.Foundations.Probability.Cauchy` (`ProbabilityTheory.pi_cauchyMeasure_map_dotProduct`, `cauchyMeasure_map_const_mul`)
  - `CslibFrontier.Foundations.Data.Finset.Median` (`Cslib.median`, `Cslib.median_le`, `Cslib.le_median`, `Cslib.median_const`)
  - `CslibFrontier.Algorithms.Lean.Query.Select.Cost` (`Cslib.Query.select_countQueries_le`)
  - `CslibFrontier.Computability.WordRAM.{ListArray,CountingLoop,SymbolicExec.Frame}`

## Source-to-Lean Result Map

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2505_08957.*`) |
| :--- | :--- |
| Theorem 1.1 (`t:main`, L337) | `theorem_main_correct`, `theorem_chamfer_estimate_time` |
| Claim 3.1 (`Claim:prefix`, L450) | `claim_prefix_iff` (Note 1; counterexample `claim_prefix_ceil_counterexample`) |
| Claim 3.2 (`Claim:cite`, L476) | `claim_cite_eq_le`, `claim_cite_ne_le` (Note 2; counterexample `claim_cite_top_level_counterexample`) |
| Lemma 3.3 (`Lemma:cube`, L489) | `lemma_cube`, `lemma_cube_ceil` |
| Lemma 3.4 (`Lemma:logn`, L499) | `lemma_logn_below_top`, `lemma_logn` (Note 2; counterexample `lemma_logn_top_level_counterexample`) |
| Theorem 3.5 (`Theorem:quadtree`, L523) | `theorem_quadtree` (Note 2; counterexample `theorem_quadtree_small_t_counterexample`) |
| Lemma 3.6 (L561) | `lemma_transpose_hx_case1_wordram`, `lemma_transpose_hx_case2_wordram` (Note 3; `concatenate_basecase_counterexample`, `case2_spacing_runtime_gap`) |
| Claim 3.7 (L653) | `claim_transpose_square_time`, `transposeRec_correct` |
| Claim 3.8 (L670) | `claim_transpose_rect_time` |
| Theorem 3.9 (L727) | `theorem_quadtree_runtime` |
| Lemma 4.1 (`Lemma:comparison`, L745 & Appendix B L1103) | `lemma_comparison`, `lemma_comparison_bad_cover` |
| Lemma 4.2 (`Lemma:large`, L813) | `lemma_large` (Note 4; counterexample `lemma_large_small_t_counterexample`) |
| Lemma 4.3 (`Lemma:small`, L822) | `lemma_small` |
| Lemma 4.4 (`Lemma:unique`, L830) | `lemma_unique`, `lemma_unique_bad_cover` |
| Lemma 4.5 (`Lemma:root`, L846) | `lemma_root`, `lemma_root_bad_cover` |
| Theorem 4.6 (L875) | `theorem_tournament_correct`, `theorem_tournament_bad_cover` |
| Theorem 4.7 (`Theorem:tournamentTime`, L881) | `theorem_tournament_time`, `theorem_tournament_time_chamfer_regime`, `median_selection_queries_le` (Note 5; counterexample `theorem_tournament_time_missing_term_counterexample`) |
| Lemma 5.1 (`Lemma:general`, L908) | `lemma_general` |
| Condition 5.2 (`Condition:QuadTree`, L968) | `QuadTreeSucceeds`, `QuadTreeSucceedsOn` |
| Condition 5.3 (`Condition:Tournament`, L972) | `TournamentSucceeds`, `TournamentPointwiseSucceeds` |
| Claim 5.4 (`Claim:P`, L984) | `claim_P`, `claim_P_on_event`, `weightsToPMF_isChamferDist` |
| Claim 5.5 (`Claim:D'`, L993) | `claim_D'` |
| Lemma 5.6 (`Lemma:size`, L1003) | `lemma_size` (Note 6) |
| Lemma 5.7 (`Lemma:equivalent`, L1021) | `lemma_equivalent`, `extractFirstS_prob_eq` (Note 6; counterexample `lemma_equivalent_data_dependent_M_counterexample`) |
| Theorem 5.8 (L1040) | `theorem_chamfer_estimate_correct` (Note 6) |
| Theorem 5.9 (L1050) | `theorem_chamfer_estimate_time` |
| Claim A.1 (L1082, Lemma A.3 of `[BIJ24]`) | `claim_precision_reduction` |
| Lemma A.2 (L1090) | `lemma_coarse_estimate`, `oneDimNearestNeighbor_at_adjacent`, `coarseEst_time` (Note 7; counterexample `lemma_coarse_estimate_unscaled_counterexample`) |

## Formalization Notes

During formalization of `arXiv:2505.08957` (`main.tex`), seven local statements required small edge-case or formulation refinements to hold literally; all downstream results and the main Theorem 1.1 runtime and accuracy guarantees remain valid under these adjustments. Each item is accompanied by a compiling counterexample theorem in `Papers.arxiv_2505_08957.SourceNotes` (proved under standard Lean axioms) alongside the repaired theorem.

1. **Claim 3.1 (`Claim:prefix`, `main.tex:413, 446, 450–452`) — floor vs. ceiling grid hash**:
   The text defines $h_k(x)_j = \lceil (x_j + z_j)/2^k \rceil$, for which binary prefix agreement of $h_0(x)$ is not equivalent to equality of $h_k(x)$: at $d = 1, t = 2, k = 1, z = 1/2$, the points $q = 2, p = 1$ share the leading bit of $h_0$ ($3$ and $2$) while $h_1(q) = 2 \neq 1 = h_1(p)$, and $q = 1, p = 0$ satisfy $h_1(q) = 1 = h_1(p)$ while $h_0(q) = 2$ and $h_0(p) = 1$ differ in their leading bit (`Papers.arxiv_2505_08957.claim_prefix_ceil_counterexample`). Replacing ceiling by floor (`quadHashFloor`) yields the exact equivalence in `Papers.arxiv_2505_08957.claim_prefix_iff` while preserving Claim 3.2 and Lemma 3.3.

2. **Claim 3.2 (`Claim:cite`, `main.tex:476–484`), Lemma 3.4 (`Lemma:logn`, `main.tex:499–501`), and Theorem 3.5 (`Theorem:quadtree`, `main.tex:523–525`) — top-level scale `k = t` and bit-length `t`**:
   Because the shift is drawn from $[0, 2^{t-1})^d$, at the top level $k = t$ the shift period $2^{t-1}$ is strictly smaller than the grid width $2^t$. Consequently, at $d = 1, t = 1, k = 1, q = 0, p = 1$, every shift collides so the collision probability is $1 > \exp(-\|q - p\|_1 / 2^1)$ (`Papers.arxiv_2505_08957.claim_cite_top_level_counterexample`). Similarly, at $n = 2, d = 10, \alpha = 2, t = 2$, $q = 0$ and $p = (2,\dots,2)$ collide at $k = t = 2$ with probability $1$ while $\|q - p\|_1 = 20 > 2^2 \cdot 3 \ln 2$ (`Papers.arxiv_2505_08957.lemma_logn_top_level_counterexample`), and with literal $t = \lceil \log_2 \alpha \rceil + 1$ at $n = 2, d = 60, \alpha = 3, t = 3$, the two-tree expectation satisfies $\mathbb{E}[D_0] \ge 45/4 > 15 \ln 2 = 5 D\,\mathrm{opt}_0$ (`Papers.arxiv_2505_08957.theorem_quadtree_small_t_counterexample`). Restricting Claim 3.2 to proper levels $0 \le k < t$ (`claim_cite_eq_le`), requiring $d\alpha \le 2^t \cdot 3 \ln n$ (adding $O(\log d)$ bits, which still keeps $t = O(\log n)$ for $d \le \mathrm{poly}(n)$) for level $k = t$ (`lemma_logn`), and taking the truncated expectation on Lemma 3.4's high-probability event $G$ ($\Pr[G] \ge 1 - 2/n$) establishes Theorem 3.5 cleanly with exact constant $5$ (`Papers.arxiv_2505_08957.theorem_quadtree`).

3. **Section 3 `Concatenate` base case (`main.tex:698`) and Lemma 3.6 Case 2 spacing (`main.tex:719–723`)**:
   Line 698 lists the base case of `Concatenate(M, w)` as $w = I$, which already holds on the initial Case 1 invocation `Concatenate(M', d)` (where $I = d$ and $w = d$, leaving $I > 1$ separate rows unmerged; witnessed by `Papers.arxiv_2505_08957.concatenate_basecase_counterexample`). Changing the base case to $I = 1$ (`concatenateRec`, `concatenateRec_correct`) repairs Case 1. In Case 2 ($d < t$), inserting $t - 1$ zero bits between adjacent bits spans $\Omega(t) = \Omega(\log n)$ words per point, exceeding $O(d \log\log n)$ when $d = O(1)$ (`Papers.arxiv_2505_08957.case2_spacing_runtime_gap`). Performing a 3-reversal bit-address rotation directly in `Cslib.WordRAM` (`QuadTreeBitRotate`, `QuadTreeWordRAM`) achieves the claimed $O(d \log\log n)$ bound unconditionally (`Papers.arxiv_2505_08957.lemma_transpose_hx_case2_wordram`).

4. **Lemma 4.2 (`Lemma:large`, `main.tex:813–820`) — small-`t` edge case**:
   The proof uses $t^{-3} \le 1/(10 t)$, which fails for $t \in \{1, 2, 3\}$ (`Papers.arxiv_2505_08957.lemma_large_small_t_counterexample`). Adding $t \ge 4$ (`Papers.arxiv_2505_08957.lemma_large`) resolves this edge case cleanly (and $t \ge 40$ already holds in Theorem 4.6).

5. **Theorem 4.7 (`Theorem:tournamentTime`, `main.tex:881–892`) — size of $|\tilde{S}|$ in the runtime expression**:
   Line 888 writes $|\tilde{S}| = \log n$ rather than $|\tilde{S}| = n / \log n$ (from Line 767, where $P$ is partitioned into $n / \log n$ blocks of size $\log n$), omitting the $\Theta(n d t / \log n)$ exact distance scan over $\tilde{S}$. For general $(n, d, t)$ (e.g., $d = t = 2^s$, $n = s \cdot 2^{3s}$), this omitted term dominates the stated bound (`Papers.arxiv_2505_08957.theorem_tournament_time_missing_term_counterexample`). Retaining the explicit `n d t / b` term yields the exact general runtime bound (`Papers.arxiv_2505_08957.theorem_tournament_time`). Crucially, in the Chamfer parameter regime ($t = O(D / \varepsilon^2)$ with $D \le 3 \log n$), we have $n d t / \log n = O(n d / \varepsilon^2)$, so the main Theorem 1.1 and Theorem 5.9 runtime bound is completely unaffected (`Papers.arxiv_2505_08957.theorem_tournament_time_chamfer_regime`, `theorem_chamfer_estimate_time`).

6. **Section 5 Lemma 5.6 (`Lemma:size`, `main.tex:1016`), Lemma 5.7 (`Lemma:equivalent`, `main.tex:953, 1021–1035`), and Theorem 5.8 (`main.tex:958, 1040–1047`) — rejection-sampling threshold and normalization**:
   (a) Line 1016 applies Markov's inequality to a lower tail on the number of accepted samples; our formalization proves `Papers.arxiv_2505_08957.lemma_size` via Chebyshev's inequality.
   (b) Defining the rejection-sampling threshold $M = \max_{i \in [q]} \mathcal{P}'(x_i)/\mathcal{P}(x_i)$ from the same sample batch couples the trials: on a concrete 2-point instance with $q = 2$, $\Pr[x_1 = a_1 \mid x_1 \text{ accepted}] = 11/112 < 1/4 = \mathrm{opt}_{a_1}/(2\,\mathsf{CH})$ and $\Pr[x_1, x_2 \text{ both accepted}] = 103/121 \neq (112/121)^2$ (`Papers.arxiv_2505_08957.lemma_equivalent_data_dependent_M_counterexample`). Moreover, dividing by $\mathcal{P}'(s_j) = \mathcal{D}'(s_j)/\mathcal{D}'$ in Line 958 yields expectation $(\mathcal{D}' / Z)\,\mathsf{CH}$, requiring $\mathcal{D}' \in (1 \pm \varepsilon/3) Z$. Splitting the `q` queries into an independent Batch 1 (`q₁ = Θ(D / ε²)`) that estimates $Z = \sum_a \mathcal{D}'(a)$ within $1 \pm \varepsilon/3$ and an independent Batch 2 (`q₂ = Θ(D / ε²)`) using the deterministic threshold $M = 200 D$ recovers Lemma 5.7 (`lemma_equivalent`, `extractFirstS_prob_eq`), Theorem 5.8 (`theorem_chamfer_estimate_correct`), and end-to-end Theorem 1.1 (`theorem_main_correct`) with the same asymptotic query and time complexity.

7. **Appendix A Lemma A.2 (`main.tex:1097`) — scaling factor for `CH₁(v · A, v · B)`**:
   Without scaling, the 1D Cauchy projection $\mathsf{CH}_1(v \cdot A, v \cdot B)$ lies in $[\mathsf{CH}/\mathrm{poly}(n),\, \mathrm{poly}(n)\,\mathsf{CH}]$ rather than $[\mathsf{CH},\, \mathrm{poly}(n)\,\mathsf{CH}]$ (`Papers.arxiv_2505_08957.lemma_coarse_estimate_unscaled_counterexample`). Multiplying by $2 n^3$ (`coarseEst`) gives $\mathsf{CH}(A, B) \le \mathrm{est} \le 4 n^6\,\mathsf{CH}(A, B)$ with probability at least $1 - 1/n$ (`Papers.arxiv_2505_08957.lemma_coarse_estimate`), feeding directly into Claim A.1 (`claim_precision_reduction`).
