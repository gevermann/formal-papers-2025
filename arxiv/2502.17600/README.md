# Tight Bounds on the Number of Closest Pairs in Vertical Slabs

Lean 4 (`v4.36.0`) formalization of all 13 compiled theorems, lemmas, and corollaries in
*Tight Bounds on the Number of Closest Pairs in Vertical Slabs*
(`arXiv:2502.17600v1`), verified unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Tight Bounds on the Number of Closest Pairs in Vertical Slabs*
- **Author(s)**: Ahmad Biniaz, Prosenjit Bose, Chaeyoon Chung, Jean-Lou De Carufel, John Iacono, Anil Maheshwari, Saeed Odak, Michiel Smid, Csaba D. Tóth
- **Copyright**: Copyright © 2025 Ahmad Biniaz, Prosenjit Bose, Chaeyoon Chung, Jean-Lou De Carufel, John Iacono, Anil Maheshwari, Saeed Odak, Michiel Smid, Csaba D. Tóth (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.17600 (`arXiv:2502.17600v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Foundations

All declarations live in `namespace Papers.arxiv_2502_17600` and are re-exported by the root
umbrella module `Papers/arxiv_2502_17600.lean` (with submodules under `Papers/arxiv_2502_17600/`).
Section 5 of `main.tex` (`main.tex:1063-1100`) poses two open research problems (`Problem 1` and
`Problem 2` at lines 1078 and 1089) rather than proved claims; line 415 is a `%`-commented remark
excluded from the compiled TeX.

Key upstream carriers reused directly:

- **`Mathlib`**: `EuclideanSpace ℝ (Fin d)` (for `Point d`), `dist`, `Finset`, `Sym2`, `Real.log`,
  `Real.logb`, `Real.sqrt`, `Real.rpow`, `Nat.log`, `Nat.choose`, `List.Perm`, `List.mergeSort`.
- **`Cslib`**: `Cslib.GenericRAM` (`InstructionSet`, `Program`, `State`, `Data`, `Runs`, `Executes`,
  `step`) instantiated with `realRAM : Cslib.GenericRAM.InstructionSet` over `ℕ ⊕ ℝ` values.
- **`CslibFrontier`**: `CslibFrontier.Computability.Program.Structured` (`Code`, `ExecWithin`,
  `compile`, `loop_invariant`, `loop_iter`, `loop_exit`, `branch_pos`, `branch_neg`) compiled to
  flat `Cslib.GenericRAM.Program`s with exact worst-case step bounds and static memory support
  `MemSupported`.

## Module Structure

- **Combinatorial framework & bounds (Sections 1–3)**:
  - `Defs.lean`: `Point d`, `InGeneralPosition`, `slabPoints`, `IsSlabPartition`,
    `slabClosestPair`, `slabClosestPairs` ($A(S, m)$), `maxClosestPairs` ($f_d(n, m)$), `WSPD`,
    and **Lemma 5** (`card_le_packing_box`).
  - `Perturbation.lean`: general-position perturbation lifting distinct-$x_1$ configurations with
    strict unique slab closest pairs into `InGeneralPosition`.
  - `SplitTree.lean`, `WSPD.lean`: fair split trees, packing bound, and `O_d(s^d n)` WSPD
    existence (`exists_wspd_card_le`, `wspd_of_splitTree`).
  - `UpperBounds.lean`: **Lemma 1** (`card_crossing_pairs_two_le` for $d = 2$ and
    `card_crossing_pairs_le` for general $d$) and **Theorem 3** (`maxClosestPairs_le_upper`,
    `theorem_odak_set`).
  - `LowerBoundsSmid.lean`, `LowerBoundsSmall.lean`, `LowerBoundsHypercube.lean`,
    `LowerBounds.lean`: **Theorem 4** (`theorem_smid_set`), **Corollary 1** (`corollary_small_m`,
    `lower_bound_small_m`), **Theorem 5** (`theorem_odak_set_lower`), **Theorem 6**
    (`theorem_toth_set`), and **Theorem 1** (`theorem_main1`).
- **Real-RAM engine & Section 4 data structures**:
  - `RealRAM.lean`: `realRAM`, `RData`, `RCode`, `RExecWithin`, `compileRCode`, `MemSupported`,
    and compiled binary search (`binSearchCode`).
  - `PersistentBTree.lean`, `PersistentBTreeInsert.lean`, `PersistentBTreeDeleteZero.lean`,
    `PersistentBTreeDeleteSucc.lean`, `PersistentBTreeDelete.lean`, `PersArena.lean`,
    `PersArenaOps.lean`, `PersArenaRAM.lean`, `ShortestSegmentSweep.lean`,
    `ShortestSegment.lean`: Sarnak–Tarjan node-copying persistent $(2,5)$-B+-tree with Xue et al.
    dominance-reduction sweep, flat Real-RAM arena compilation, and **Lemma 3**
    (`lemma_shortest_segment`).
  - `RangeTree.lean`, `RangeTreeFlat.lean`, `RangeReportingLayout.lean`,
    `RangeReportingSteps.lean`, `RangeReporting.lean`: $O(1/\varepsilon)$-height $d$-dimensional
    orthogonal range tree compiled onto the Real RAM proving **Lemma 4** (`lemma_range_report`).
  - `DataStructureSlice.lean`, `DataStructureMerge.lean`, `DataStructureCross.lean`,
    `DataStructureLayout.lean`, `DataStructure.lean`: compiled vertical-slab closest-pair query
    data structure proving **Theorem 7** (`theorem_main2`), **Theorem 2**
    (`theorem_main2_linear`), and non-degenerate witness `exists_nondegenerate_generalPosition_r2`.
- **Callahan–Kosaraju WSPD algorithm on the Real RAM (Section 2)**:
  - `WSPDAlgorithmMerge.lean`, `WSPDAlgorithmSort.lean`, `WSPDAlgorithmDLL.lean`,
    `WSPDAlgorithmScan.lean`, `WSPDAlgorithmMeta.lean`, `WSPDAlgorithmSubStep.lean`,
    `WSPDAlgorithmSubSplit.lean`, `WSPDAlgorithmSubDist.lean`, `WSPDAlgorithmSubProc.lean`,
    `WSPDAlgorithmTree.lean`, `WSPDAlgorithmPairsBase.lean`, `WSPDAlgorithmPairsStep.lean`,
    `WSPDAlgorithmPairs.lean`, `WSPDAlgorithm.lean`: full 3-stage $O_d(n \log n + s^d n)$
    Real-RAM Callahan–Kosaraju fair split tree and WSPD algorithm proving **Lemma 2**
    (`lemma_callahan`) and non-degenerate witness `exists_nondegenerate_callahan_r2`.

## Theorem Fidelity Table

| Source statement (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Theorem 1 (`main.tex:264-274`) | `Papers.arxiv_2502_17600.theorem_main1` (`LowerBounds.lean`) | Source assumes constant $d \ge 2$ and integers $1 \le m \le n$ with $m = O(\sqrt{n})$, $m = \omega(\sqrt{n})$, or $m = n$. Lean takes `{d : ℕ} (hd : 2 ≤ d)` and universally quantifies thresholds `C > 0` (`2 ≤ n`, avoiding degenerate `n = 1` with zero pairs), `c₀ > 1`, and `4 ≤ n` for `m = n`. | Matches all three tight $\Theta$ bounds: $f_d(n, m) = \Theta(m^2)$ for $m \le C\sqrt{n}$, $f_d(n, m) = \Theta(n \log(m / \sqrt{n}))$ for $c_0 \sqrt{n} \le m \le n$, and $f_d(n, n) = \Theta(n \log n)$. | `maxClosestPairs` ($f_d(n, m)$), `slabClosestPairs`, `InGeneralPosition`, `IsSlabPartition`, `Point d` (`EuclideanSpace ℝ (Fin d)`), `Real.log`, `Real.sqrt`. | Standard Lean axioms only; no smuggled binders; combines `theorem_odak_set`, `lower_bound_small_m`, `theorem_odak_set_lower`, `theorem_toth_set`, and dimension monotonicity `maxClosestPairs_mono_dim`; `exists_nondegenerate_generalPosition_r2` confirms non-vacuity. | `FAITHFUL` |
| Theorem 2 (`main.tex:324-330`) | `Papers.arxiv_2502_17600.theorem_main2_linear` (`DataStructure.lean`) | Source assumes integer constant $d \ge 2$, real constant $\varepsilon > 0$, and a general-position set $S$ of $n$ points in $\mathbb{R}^d$ (Section 1 standing convention, `main.tex:188-193`). Lean binds `{d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε)` and `∀ S, InGeneralPosition _ S`. | Produces a 40-register compiled `Cslib.GenericRAM.Program realRAM 40` and static memory `mem` with `MemSupported mem (C_space * S.card + 20)` answering every vertical-slab query `a < b` in $\le C_{\mathrm{time}} (n^{1/2+\varepsilon} + 1)$ steps, halting with flag `0` (empty/singleton slab) or `1` with the exact indices of `slabClosestPair`. | `realRAM`, `Cslib.GenericRAM.{Program,State,Runs,Executes,step}`, `MemSupported`, `InGeneralPosition`, `slabClosestPair`, `Point d`. | Standard Lean axioms only; proved from `theorem_main2` and `theorem_main1` at $m = \lfloor\sqrt{n}\rfloor$ following `main.tex:1055-1056`; joint non-vacuity verified by `exists_nondegenerate_generalPosition_r2`. | `FAITHFUL` |
| Lemma 1 (`main.tex:371-373`) | `Papers.arxiv_2502_17600.card_crossing_pairs_two_le` and `Papers.arxiv_2502_17600.card_crossing_pairs_le` (`UpperBounds.lean`) | Source assumes a general-position set $S$ of $n$ points in $\mathbb{R}^d$ and any vertical hyperplane $H_\ell$. Lean binds `{S : Finset (Point 2)} (hgp : InGeneralPosition _ S) (ℓ : ℝ)` for 2D and `{d : ℕ} (hd : 0 < d) {S : Finset (Point d)} (hgp : InGeneralPosition hd S) (ℓ : ℝ)` for general $d \ge 1$. | 2D proves `\lvert crossingPairs _ S ℓ \rvert ≤ 2 * S.card` via positive/negative-slope 2-core acyclicity (`main.tex:380-412`); general $d$ proves `\lvert crossingPairs hd S ℓ \rvert ≤ crossingConst d * S.card` via a $s = 3$ WSPD (`main.tex:445-461`). | `crossingPairs`, `crossesHyperplane`, `slabClosestPairs`, `InGeneralPosition`, `WSPD`, `crossingConst`, `Point d`. | Standard Lean axioms only; both paper proofs (2D slope decomposition and higher-dimensional WSPD proof) formalized faithfully; general-dimension statement holds for all $d \ge 1$. | `GENERALIZES` |
| Lemma 2 (`main.tex:440-442`) | `Papers.arxiv_2502_17600.lemma_callahan` (`WSPDAlgorithm.lean`) | Source assumes a set $S$ of $n$ points in $\mathbb{R}^d$ and real $s > 1$. Lean fixes `(d : ℕ) (hd : 0 < d)` and quantifies over duplicate-free `pts : List (Point d)`, `s : ℝ` with `1 < s`, and any initial Real-RAM state `x₀` encoding `(pts.length, d, s)` and `WSPDPtsAt x₀.mem 0 pts`. | The single compiled 44-register Real-RAM program `wspdComputeProg` halts in $\le C_{\mathrm{time}}(n \log(n+2) + s^d n + 1)$ steps returning a `WSPD pts.toFinset s` of size $\le C_{\mathrm{pairs}} s^d n$, together with the finalized fair split tree in memory (`WSPDTreeMemAt`) and the emitted node-index pairs at `outPairsBase`. | `wspdComputeProg`, `realRAM`, `Cslib.GenericRAM.{Runs,Executes}`, `WSPD`, `SplitTree`, `WSPDPtsAt`, `WSPDTreeMemAt`, `Point d`. | Standard Lean axioms only; full 3-stage Callahan–Kosaraju algorithm (merge sort, doubly linked list top-down fair split tree, iterative DFS pair generation) compiled end-to-end; joint non-vacuity verified by `exists_nondegenerate_callahan_r2`. | `FAITHFUL` |
| Theorem 3 (`main.tex:469-502`) | `Papers.arxiv_2502_17600.theorem_odak_set` and `Papers.arxiv_2502_17600.maxClosestPairs_le_upper` (`UpperBounds.lean`) | Source assumes constant $d \ge 2$ and integers $m = \omega(\sqrt{n})$, $m \le n$. Lean binds `{d : ℕ} (hd : 2 ≤ d) {c : ℝ} (hc : 1 < c)` and quantifies over `n m : ℕ` with `1 ≤ m`, `m ≤ n`, `c * Real.sqrt n ≤ m` (`maxClosestPairs_le_upper` holds for all `0 < d`, `n ≤ m^2`). | Proves `∃ C > 0, (maxClosestPairs d _ n m : ℝ) ≤ C * n * Real.log (m / Real.sqrt n)` (and explicit bound `5 * n + 2 * crossingConst d * n * logb 2 (m / √n)`). | `maxClosestPairs`, `crossingConst`, `slabRangePairs`, `Real.log`, `Real.logb`, `Real.sqrt`. | Standard Lean axioms only; follows the binary recursion over vertical slabs (`main.tex:474-502`) calling `card_crossing_pairs_le`; no smuggled hypotheses. | `FAITHFUL` |
| Theorem 4 (`main.tex:513-569`) | `Papers.arxiv_2502_17600.theorem_smid_set` (`LowerBoundsSmid.lean`) | Source assumes positive integers $n, m$ with $n \ge m(m+1)$. Lean binds `{n m : ℕ} (hm : 1 ≤ m) (hnm : m * (m + 1) ≤ n)`. | Proves exact equality `maxClosestPairs 2 _ n m = (m + 1).choose 2`. | `maxClosestPairs`, `Nat.choose`, `Perturbation` (`exists_generalPosition_card_slabClosestPairs_ge`), `Point 2`. | Standard Lean axioms only; constructs the exact paired-slab configuration with padding and lifts to general position via `Perturbation.lean`; matches the exact binomial value. | `FAITHFUL` |
| Corollary 1 (`main.tex:571-605`) | `Papers.arxiv_2502_17600.corollary_small_m` and `Papers.arxiv_2502_17600.lower_bound_small_m` (`LowerBoundsSmall.lean`) | Source assumes sufficiently large positive integers $n, m$ with $n < m(m+1)$ and $m \le 3\sqrt{n}$. Lean proves `corollary_small_m` (`N₀ = 9`) and `lower_bound_small_m` for arbitrary `C > 0`, `2 ≤ n`, `1 ≤ m ≤ n`, `m ≤ C * Real.sqrt n`. | Proves `∃ c > 0, c * m^2 ≤ maxClosestPairs 2 _ n m` via slab-block monotonicity (`maxClosestPairs_mono_of_slab_le`) and `theorem_smid_set`. | `maxClosestPairs`, `blockSize`, `Real.sqrt`, `theorem_smid_set`. | Standard Lean axioms only; zero extra binders; `lower_bound_small_m` generalizes `C = 3` to arbitrary `C > 0` for `theorem_main1`. | `GENERALIZES` |
| Theorem 5 (`main.tex:611-720`) | `Papers.arxiv_2502_17600.theorem_odak_set_lower` (`LowerBoundsHypercube.lean`) | Source states $f_2(n, n) = \Omega(n \log n)$ (asymptotic in $n$). Lean states `∃ c > 0, ∀ n ≥ 4, c * n * Real.log n ≤ maxClosestPairs 2 _ n n` with explicit constant `c = 1 / (8 * Real.log 2)`. | Proves the $\Omega(n \log n)$ lower bound on `maxClosestPairs 2 _ n n` via the planar projected hypercube $Q_k$ (`k = Nat.log 2 n`) plus padding and general-position perturbation. | `maxClosestPairs`, `hcVec`, `hcSum`, `Real.log`, `Perturbation`. | Standard Lean axioms only; constructs exact projected hypercube edges with unique slab closest pairs and lifts via `exists_generalPosition_card_slabClosestPairs_ge`. | `FAITHFUL` |
| Theorem 6 (`main.tex:722-913`) | `Papers.arxiv_2502_17600.theorem_toth_set` (`LowerBounds.lean`) | Source assumes positive integers $n, m$ with $3\sqrt{n} < m \le n$. Lean universally quantifies `n m : ℕ` with `1 ≤ n`, `1 ≤ m`, `m ≤ n`, `3 * Real.sqrt n < m`. | Proves `∃ c > 0, c * n * Real.log (m / Real.sqrt n) ≤ maxClosestPairs 2 _ n m` with explicit constant `c = 1 / (12 * Real.log 2)`. | `maxClosestPairs`, `tothS`, `tothW`, `Real.log`, `Real.sqrt`, `Perturbation`. | Standard Lean axioms only; formalizes the multi-group hypercube cluster construction and exact summation lower bound (`main.tex:726-913`) lifted to general position. | `FAITHFUL` |
| Lemma 3 (`main.tex:920-933`) | `Papers.arxiv_2502_17600.lemma_shortest_segment` (`ShortestSegment.lean`) | Source assumes a set $S$ of $n$ points in $\mathbb{R}^d$ and $k$ segments $L$ with endpoints in $S$. Lean binds `{d : ℕ} (hd : 0 < d) (S : Finset (Point d)) (L : Finset (Sym2 (Point d))) (hEnd : ∀ e ∈ L, segEndpointsIn e S)`. | Constructs a 15-register `Cslib.GenericRAM.Program realRAM 15` and static memory `mem` with `MemSupported mem (d * S.card + 682 * L.card + 10)` answering any slab query `a < b` in `≤ 210 * Nat.log 2 (S.card + 2) + 400` steps, reporting `0` iff no segment lies in the slab or `idx + 1` for a shortest segment in `L` inside the slab. | `realRAM`, `Cslib.GenericRAM.{Program,Executes}`, `MemSupported`, `segEndpointsIn`, `segInSlab`, `segLen`, persistent $(2,5)$-B+-tree (`PersistentBTree*`, `PersArena*`, `ShortestSegmentSweep`). | Standard Lean axioms only; proved unconditionally by compiling a Sarnak–Tarjan node-copying persistent $(2,5)$-B+-tree over Xue et al.’s dominance-reduction sweep onto the Real RAM; holds for all $d \ge 1$. | `GENERALIZES` |
| Lemma 4 (`main.tex:937-939`) | `Papers.arxiv_2502_17600.lemma_range_report` (`RangeReporting.lean`) | Source assumes a set $S$ of $n$ points in $\mathbb{R}^d$ and real constant $\varepsilon > 0$. Lean binds `{d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε)` and universally quantifies `S : Finset (Point d)` and axis-aligned query box `B : Box d`. | Constructs a 19-register `Cslib.GenericRAM.Program realRAM 19` and static memory `mem` with `MemSupported mem (C_space * S.card + 2 * d + 20)` halting in `≤ C_time * (Nat.ceil ((S.card : ℝ) ^ ε) + (boxPoints S B).card + 1)` steps, returning `\lvert B ∩ S \rvert` and writing the exact duplicate-free list of indices of `B ∩ S` to `[outBase, outBase + outLen)`. | `realRAM`, `Cslib.GenericRAM.{Program,State,Runs,Executes,step}`, `MemSupported`, `Box d`, `boxPoints`, `RangeTree*`. | Standard Lean axioms only; proved unconditionally by compiling a $d$-dimensional range tree of height $O(1/\varepsilon)$ and branching factor $\lceil n^{\varepsilon/d} \rceil$ onto the Real RAM; holds for all $d \ge 1$. | `GENERALIZES` |
| Lemma 5 (`main.tex:943-951`) | `Papers.arxiv_2502_17600.card_le_packing_box` (`Defs.lean`) | Source assumes real $r > 0$ and a set $X \subseteq \mathbb{R}^d$ inside an $r \times 2r \times \cdots \times 2r$ box with pairwise distances $\ge r$. Lean binds `{d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 < r) (origin : Point d) (X : Finset (Point d))`, box containment `hBox`, and separation `hSep`. | Proves `X.card ≤ 2 ^ (d - 1) * (1 + Nat.ceil (Real.sqrt d)) ^ d`, matching the exact formula $2^{d-1} c^d$ with $c = 1 + \lceil \sqrt{d} \rceil$ in `main.tex:944`. | `Point d` (`EuclideanSpace ℝ (Fin d)`), `dist`, `Nat.ceil`, `Real.sqrt`. | Standard Lean axioms only; follows the exact grid-cell pigeonhole proof of `main.tex:946-951` and is directly applied via `card_filter_box_le_packConst` in `DataStructureMerge` and `DataStructureCross`. | `FAITHFUL` |
| Theorem 7 (`main.tex:955-1053`) | `Papers.arxiv_2502_17600.theorem_main2` (`DataStructure.lean`) | Source assumes a general-position set $S$ of $n$ points in $\mathbb{R}^d$ (Section 1 convention, `main.tex:188-193`), integer $1 \le m \le n$, and real constant $\varepsilon > 0$. Lean binds `{d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε)` and quantifies over `S`, `m` with `InGeneralPosition hd S`, `1 ≤ m`, `m ≤ S.card`. | Constructs a 40-register `Cslib.GenericRAM.Program realRAM 40` and static memory `mem` with `MemSupported mem (C_space * (S.card + maxClosestPairs d hd S.card m) + 20)` answering any slab query `a < b` in `≤ C_time * ((S.card : ℝ) ^ (1 + ε) / m)` steps, returning flag `0` iff `\lvert ⟦H_a, H_b⟧ ∩ S \rvert ≤ 1` or `1` with the unique closest-pair indices at `ansBase`. | `realRAM`, `Cslib.GenericRAM.{Program,State,Runs,Executes,step}`, `MemSupported`, `InGeneralPosition`, `maxClosestPairs`, `slabClosestPair`, `lemma_shortest_segment`, `lemma_range_report`, `card_le_packing_box`. | Standard Lean axioms only; follows the 3-region $(A, B, C)$ slab decomposition, persistent shortest-segment query for $(B)$, divide-and-conquer closest pair for $(A)$ and $(C)$, and one-sided range-reporting cross scans of `main.tex:963-1053`; joint non-vacuity verified by `exists_nondegenerate_generalPosition_r2`. | `GENERALIZES` |

## Formalization Notes

- **Divisibility assumption removed**: Footnote 1 of `main.tex` assumes $m \mid n$ to avoid floors and ceilings. The formalization drops this assumption throughout via balanced `blockSize` partitions in `Defs.lean`.
- **Minor source typos handled cleanly**: In Theorem 4 (`main.tex:565`), the padding count per slab written as $n/m - (m - 1)$ is formalized as `blockSize - (m + 1)`.
- **Dimension generalizations**: Lemma 1 (WSPD bound), Lemma 3, Lemma 4, and Theorem 7 are proved for all $d \ge 1$ rather than restricting to $d \ge 2$.
