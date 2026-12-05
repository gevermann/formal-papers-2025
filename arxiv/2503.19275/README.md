# Boundary Measurements of Positive Networks on a Cylinder of Maximal Rank 2 and 3

Lean 4 (`v4.36.0`, `module` system) formalization of David Whiting, *Boundary measurements of positive networks on a cylinder of maximal rank 2 and 3* (`arXiv:2503.19275v1`, `math.CO`, 25 March 2025).

## Verification Status

All 22 Lean modules in this formalization compile with **zero `sorry`s** under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Preliminaries & Perfect Cylindrical Networks (`Section 2`)**:
  - Acyclic positive-weight networks embedded in a cylinder `S¹ × [a, b]` with strictly monotone axial edge arcs (`CylindricalNetwork`, `Definition 2.1` and `Remark 2.3`), vertex degrees (`Definition 2.2`), perfect networks (`IsPerfect`, `Definition 2.4`), directed path weights (`Definition 2.5`), and boundary measurement matrices (`boundaryMatrix`, `IsBoundaryMeasurementMatrix`, `Definition 2.6`).
  - Trivalent perfect network representation (`lem_perfect_networks`, `Lemma 2.7`) for every cylindrical network without isolated boundary vertices, paired with `exists_nonperfect_without_perfect_lift` refuting the literal statement when degree-`0` boundary vertices are present.
- **Network Cuts, Axial Decomposition & Constructive Realization (`Section 3`)**:
  - Induced cut subnetworks `cutNetwork` (`Definition 3.1`) and explicit realizations of `Figure 1` (`figure1Network`) and `Figure 2` (`figure1CutNetwork`).
  - Elementary column operations Join, Double, Cyclic Shift, and nonnegative Re-scale (`a ≥ 0`) (`Definition 3.3`), constructibility `IsConstructibleFrom`, invertibility of strictly positive rescalings and cyclic shifts (`Lemma 3.6`, `IsPosRescaleShiftFrom.symm`), full representation invariance for `I_m` across any two coherent boundary orderings (`Remark 3.8`, `rem_representation_invariance_identity`), sink cyclic-order invariance (`Corollary 3.7`, `cor_cyclic_order_invariance`), and `exists_representation_not_constructibleFrom_general` refuting literal `Corollary 3.7` under source rotations when `M'' ≠ I_m`.
  - Complete bidirectional `Proposition 3.5` (`prop_construct_network`): for `0 < m` and `0 < n`, `IsBoundaryMeasurementMatrix M ↔ IsConstructibleFrom M I_m`, combining level-circle axial slicing (`SliceOperations.lean`, `AxialDecomposition.lean`, `Proposition35.lean`) with explicit collar attachment (`PositiveNetworks.lean`, `ZeroColumnNetworks.lean`).
- **Rank-2 Classification (`Section 4` & `Theorem 1.1(i)`)**:
  - Sign variation `listSignVar` (proved equal to `List.signVariations`), cyclic sign variation `cvar`, monotonicity under column operations (`Remark 4.5`), cone reduction (`Lemma 4.7`), `2 × 2` reduction (`Corollary 4.8`), the equivalences `cvar M = 2 ↔ IsConstructibleFrom M I₂` (`Thm_main_2xn`, `Theorem 4.9`) and `cvar (nonzeroColsMatrix M) = 2 ↔ IsConstructibleFrom M I₂` (`Thm_main_2xn_general`), and the full boundary-measurement equivalences `Thm_main_part1_iff` and `Thm_main_part1_general_iff`, together with counterexamples `nonneg_necessary_in_Thm_main_part1` and `nonzero_col_necessary_in_Thm_main_part1`.
- **Rank-3 Classification (`Section 5` & `Theorem 1.1(ii)`)**:
  - Column dependency cone removal (`col_rem`, `Lemma 5.1`), three-column linear independence (`col_indep`, `Lemma 5.2`), positive `3 × 3` minor reduction (`cor_3x3_pos_induction`, `Corollary 5.3`), minimal neighbor subtraction (`Definition 5.4`, `lem_col_subtract`, `Lemma 5.5`), cyclic consecutiveness of row zeros (`lem_zero_order`, `Lemma 5.6`), incomparable `3 × 3` classification (`lem_three_cols`, `Lemma 5.7`), the equivalence `HasNonnegOddMinors M ↔ IsConstructibleFrom M I₃` (`Thm_main_3xn_iff`, `Theorem 5.8`), and the full boundary-measurement equivalence `IsBoundaryMeasurementMatrix M ↔ HasNonnegOddMinors M` (`Thm_main_part2_iff`), united in `Thm_main` (`Theorem 1.1`).
- **Joint Non-Vacuity Witnesses**:
  - `nonvacuity_rank3_network` (`m = 3`), `nonvacuity_figure1_network` (`Figure 1`), and `nonvacuity_rank2_network` (`m = 2`).

## Section-to-Module Map

| Paper Section / Result | Lean Module | Key Declarations |
| --- | --- | --- |
| Umbrella export | `Papers/arxiv-2503.19275.lean` | Re-exports all 21 submodules |
| Sec. 2 (`Def. 2.1–2.6`, `Rem. 2.3`, `Lem. 2.7` counterexample) | `Papers/arxiv-2503.19275/CylindricalNetwork.lean` | `CylindricalNetwork`, `IsPerfect`, `boundaryMeasurement`, `boundaryMatrix`, `IsBoundaryMeasurementMatrix`, `exists_strict_axial_embedding`, `identityNetwork`, `exists_nonperfect_without_perfect_lift` |
| Sec. 2 (`Lem. 2.7`) | `Papers/arxiv-2503.19275/PerfectCollarOps.lean`, `Papers/arxiv-2503.19275/PerfectNetworks.lean` | `extendSinkEdgeArc`, `HasPerfectCollarNetwork`, `hasPerfectCollarNetwork_of_isPosConstructibleFrom_one`, `lem_perfect_networks` |
| Sec. 1 & 3 (`Fig. 1`, `Def. 3.1`, `Fig. 2`) | `Papers/arxiv-2503.19275/NetworkExamples.lean` | `cutNetwork`, `figure1Network`, `figure1Network_isPerfect`, `figure1Network_isBoundaryMeasurementMatrix`, `figure1CutNetwork_isBoundaryMeasurementMatrix` |
| Sec. 3 (`Def. 3.3`, `Rem. 3.4`, `Lem. 3.6`) | `Papers/arxiv-2503.19275/ColumnOperations.lean` | `colJoin`, `colDouble`, `colShift`, `colRescale`, `ColOpStep`, `IsConstructibleFrom`, `IsPosRescaleShiftFrom`, `IsPosRescaleShiftFrom.symm`, `IsPosRescaleShiftFrom.isConstructibleFrom_iff` |
| Sec. 3 (`Prop. 3.5` reverse, `Cor. 3.7`, `Rem. 3.8`) | `Papers/arxiv-2503.19275/PositiveNetworks.lean`, `Papers/arxiv-2503.19275/ZeroColumnNetworks.lean` | `HasCollarNetwork`, `PosColOpStep`, `IsPosConstructibleFrom`, `cor_cyclic_order_invariance`, `rem_cyclic_order_identity`, `rem_representation_invariance_identity`, `exists_representation_not_constructibleFrom_general`, `isBoundaryMeasurementMatrix_of_isConstructibleFrom_one` |
| Sec. 3 (`Prop. 3.5` forward & full `↔`) | `Papers/arxiv-2503.19275/SliceOperations.lean`, `Papers/arxiv-2503.19275/AxialDecomposition.lean`, `Papers/arxiv-2503.19275/Proposition35.lean` | `edgeAxialHomeo`, `sliceMatrix`, `isPosConstructibleFrom_sliceMatrix_of_no_vert`, `sliceMatrix_eq_blocks_of_clusters`, `isPosConstructibleFrom_one_of_nonIsolated`, `isConstructibleFrom_one_of_isBoundaryMeasurementMatrix`, `prop_construct_network` |
| Sec. 4 & 5 (`2 × 2` and `3 × 3` base constructions) | `Papers/arxiv-2503.19275/BaseMatrices.lean` | `isConstructibleFrom_one_fin2`, `isConstructibleFrom_one_fin3_monomial`, `isConstructibleFrom_one_fin3_single_zero` |
| Sec. 4 (`Def. 4.1, 4.2, 4.4`, `Rem. 4.3, 4.5, 4.6`) | `Papers/arxiv-2503.19275/SignVariation.lean` | `listSignVar`, `listSignVar_eq_signVariations`, `vecSignVar`, `listCvar`, `vecCvar`, `cyclicMinor`, `cvar`, `even_cvar`, `cvar_eq_col_card_of_alternating`, `colArg` |
| Sec. 4 (`Rem. 4.5`, `Lem. 4.7`, `Cor. 4.8`, `Thm. 4.9`) | `Papers/arxiv-2503.19275/RankTwoMonotone.lean`, `Papers/arxiv-2503.19275/RankTwoZeroCols.lean`, `Papers/arxiv-2503.19275/RankTwo.lean` | `IsConstructibleFrom.cvar_le`, `lem_2xm_reduction`, `cor_2x2_const`, `Thm_main_2xn`, `Thm_main_2xn_general` |
| Sec. 5 (`3 × 3` minor preservation & `Lem. 5.1–5.3`) | `Papers/arxiv-2503.19275/RankThreeMinors.lean`, `Papers/arxiv-2503.19275/RankThreeReduction.lean` | `HasNonnegThreeMinors`, `HasPosMaximalThreeMinors`, `HasNonnegOddMinors`, `col_rem`, `col_rem_of_no_zero_col`, `col_indep`, `cor_3x3_pos_induction` |
| Sec. 5 (`Def. 5.4`, `Lem. 5.5–5.7`, `Thm. 5.8`) | `Papers/arxiv-2503.19275/RankThreeColSub.lean`, `Papers/arxiv-2503.19275/RankThree.lean`, `Papers/arxiv-2503.19275/MainTheorem.lean` | `ColZeroLe`, `colSub`, `lem_col_subtract`, `lem_zero_order`, `lem_three_cols`, `Thm_main_3xn`, `Thm_main_3xn_iff` |
| Sec. 1 (`Thm. 1.1`, refutations & non-vacuity) | `Papers/arxiv-2503.19275/BoundaryClassification.lean` | `Thm_main_part1_iff`, `Thm_main_part1_general_iff`, `Thm_main_part2_iff`, `Thm_main`, `nonneg_necessary_in_Thm_main_part1`, `nonzero_col_necessary_in_Thm_main_part1`, `nonvacuity_rank3_network`, `nonvacuity_figure1_network`, `nonvacuity_rank2_network` |

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex` of David Whiting, *Boundary measurements of positive networks on a cylinder of maximal rank 2 and 3* (`arXiv:2503.19275v1`).

### 1. Isolated Degree-0 Boundary Vertices in Lemma 2.7

- **Source location**: `main.tex`, Section 2, Lemma 2.7 (lines 191–195), together with Definitions 2.1 and 2.4 (lines 145–175).
- **Note**: Definition 2.1 allows a cylindrical network $N = (V, E, w)$ to contain a source on $S^1 \times \{a\}$ or a sink on $S^1 \times \{b\}$ of degree $0$ (incident to no edges, producing an all-zero row or column in the boundary measurement matrix $M$). By contrast, Definition 2.4 requires every source and sink of a perfect network to have degree $1$, and any degree-$1$ source or sink in a directed acyclic cylindrical network with positive weights has at least one directed path to the opposite boundary, so its boundary row or column cannot vanish. Thus a network with an isolated source or sink cannot be represented by a perfect network with the same boundary measurement matrix.
- **Lean counterexample**: `Papers.arxiv_2503_19275.exists_nonperfect_without_perfect_lift` in `Papers/arxiv-2503.19275/CylindricalNetwork.lean` constructs a cylindrical network (`emptyTwoVertexNetwork`) with $1$ isolated source on $S^1 \times \{0\}$ and $1$ isolated sink on $S^1 \times \{1\}$ (realizing the $1 \times 1$ zero matrix) and proves that no perfect cylindrical network realizes it.
- **Amended formalization**: Assuming no isolated boundary vertices (`∀ v, (N.IsSource v ∨ N.IsSink v) → 0 < N.degree v`), `Papers.arxiv_2503_19275.lem_perfect_networks` in `Papers/arxiv-2503.19275/PerfectNetworks.lean` proves Lemma 2.7 in full by combining positive axial decomposition (`isPosConstructibleFrom_one_of_nonIsolated`) with degree-preserving trivalent collar attachments (`hasPerfectCollarNetwork_of_isPosConstructibleFrom_one`).

### 2. Non-Invertibility of Zero Re-scaling in Lemma 3.6

- **Source location**: `main.tex`, Section 3, Lemma 3.6 (lines 532–542), referencing Definition 3.3 (lines 382–391).
- **Note**: Definition 3.3 permits $a = 0$ in the Re-scale column operation $v_i \mapsto a v_i$ ($a \geq 0$), whereas the proof of Lemma 3.6 states that every re-scale operator is invertible. For $a = 0$, rescaling every column of $I_2$ by $0$ yields the $2 \times 2$ zero matrix $0$, from which $I_2$ cannot be reconstructed by any sequence of elementary column operations (every elementary operation maps $0$ to $0$).
- **Lean counterexample**: `Papers.arxiv_2503_19275.exists_zero_rescale_not_symm` in `Papers/arxiv-2503.19275/ColumnOperations.lean` constructs $0$ from $I_2$ using `RescaleShiftStep` with $a = 0$ and proves `¬ IsConstructibleFrom (1 : Matrix (Fin 2) (Fin 2) ℝ) 0`.
- **Amended formalization**: Restricting Re-scale in Lemma 3.6 to strictly positive scalars $a > 0$ (`PosRescaleShiftStep` and `IsPosRescaleShiftFrom`) restores invertibility and equivalence of constructibility: `Papers.arxiv_2503_19275.IsPosRescaleShiftFrom.symm` and `Papers.arxiv_2503_19275.IsPosRescaleShiftFrom.isConstructibleFrom_iff` in `Papers/arxiv-2503.19275/ColumnOperations.lean`.

### 3. Source-Rotation Non-Invariance for General $M'' \neq I_m$ in Corollary 3.7

- **Source location**: `main.tex`, Section 3, Corollary 3.7 (lines 544–549) and Remark 3.8 (lines 551–556).
- **Note**: Corollary 3.7 claims that if $M$ and $M'$ are any two boundary measurement matrices representing the same cylindrical network $N$, then for *any* matrix $M''$, $M$ can be constructed from $M''$ if and only if $M'$ can be constructed from $M''$. While rotating the linear ordering of *sinks* around $S^1 \times \{b\}$ applies cyclic column shifts (preserving constructibility from arbitrary $M''$), rotating the linear ordering of *sources* around $S^1 \times \{a\}$ permutes *rows*: elementary column operations preserve row-wise linear inequalities across all columns, so row permutations do not preserve constructibility from a general $M'' \neq I_m$. Specifically, for a network $N$ realizing
  $$M = M'' = \begin{bmatrix} 1 & 2 \\ 0 & 1 \end{bmatrix}, \qquad M' = \begin{bmatrix} 0 & 1 \\ 1 & 2 \end{bmatrix}$$
  (obtained by cyclically rotating the two sources on $S^1 \times \{a\}$), every column $(x, y)^T$ of any matrix constructible from $M''$ satisfies $x \geq 2y \geq 0$, whereas column $2$ of $M'$ has $1 < 2 \cdot 2$.
- **Lean counterexample**: `Papers.arxiv_2503_19275.exists_representation_not_constructibleFrom_general` in `Papers/arxiv-2503.19275/ZeroColumnNetworks.lean` constructs this cylindrical network $N$, exhibits two coherent boundary orderings `(srcs, snks)` and `(srcs', snks)` differing by source rotation, and proves `IsConstructibleFrom (N.boundaryMatrix srcs snks) M'' ∧ ¬ IsConstructibleFrom (N.boundaryMatrix srcs' snks) M''`.
- **Amended formalization**: `Papers.arxiv_2503_19275.cor_cyclic_order_invariance` (`Papers/arxiv-2503.19275/PositiveNetworks.lean`) proves invariance for arbitrary $M''$ under cyclic sink rotations, and `Papers.arxiv_2503_19275.rem_representation_invariance_identity` (`Papers/arxiv-2503.19275/ZeroColumnNetworks.lean`) proves full representation invariance when $M'' = I_m$ (`Remark 3.8`) across arbitrary cyclic rotations of both sources and sinks as well as simultaneous orientation reversal of both boundary circles.

### 4. Missing Entrywise Nonnegativity Hypothesis in Theorem 1.1(i)

- **Source location**: `main.tex`, Section 1, Theorem 1.1(i) (lines 66–69), compared with Section 4, Theorem 4.9 (line 631).
- **Note**: Theorem 4.9 explicitly assumes that $M$ is a *nonnegative* $2 \times n$ real-valued matrix, whereas the headline statement in Theorem 1.1(i) states "Let $M$ be an $m \times n$ real-valued matrix of maximal rank $m$ ... For $m = 2$, $M$ is a boundary measurement matrix for a network on a cylinder if and only if $\operatorname{cvar}(M) = 2$", omitting entrywise nonnegativity (unlike Theorem 1.1(ii), where "every odd-dimensional minor is nonnegative" includes the $1 \times 1$ minors, i.e., the entries of $M$). For
  $$M = \begin{bmatrix} 1 & 0 \\ 0 & -1 \end{bmatrix},$$
  $M$ has no zero columns, $\operatorname{rank}(M) = 2$, and consecutive cyclic $2 \times 2$ minors $(-1, 1)$ so $\operatorname{cvar}(M) = 2$, yet $M_{2,2} = -1 < 0$ cannot arise from positive edge weights.
- **Lean counterexamples**: `Papers.arxiv_2503_19275.nonneg_necessary_in_Thm_main_part1` in `Papers/arxiv-2503.19275/BoundaryClassification.lean` proves `(∀ j, M.col j ≠ 0) ∧ M.rank = 2 ∧ cvar M = 2 ∧ ¬ IsBoundaryMeasurementMatrix M` (alongside `nonneg_necessary_in_Thm_main_2xn` in `Papers/arxiv-2503.19275/RankTwo.lean` for `¬ IsConstructibleFrom M 1`).
- **Amended formalization**: `Papers.arxiv_2503_19275.Thm_main_part1_iff`, `Thm_main_part1_general_iff`, and `Thm_main` in `Papers/arxiv-2503.19275/BoundaryClassification.lean` include `IsNonnegMatrix M` in the bidirectional rank-$2$ boundary-measurement characterization.

### 5. Zero Columns in Corollary 4.8, Theorem 4.9, and Theorem 1.1(i)

- **Source location**: `main.tex`, Section 4, Corollary 4.8 (lines 620–628) and Theorem 4.9 (lines 630–643), and Section 1, Theorem 1.1(i) (lines 66–72).
- **Note**: The statements of Corollary 4.8, Theorem 4.9, and Theorem 1.1(i) omit the hypothesis that $M$ has no zero columns (which is assumed in Lemma 4.7, line 599). In Definition 4.2, zero entries are removed before counting cyclic sign changes, so inserting a zero column into a $2 \times n$ matrix leaves $\operatorname{cvar}(M)$ unchanged while replacing two consecutive $2 \times 2$ minors by $0$. For the $2 \times 5$ matrix
  $$M = \begin{bmatrix} 1 & 0 & 1 & 0 & 0 \\ 0 & 1 & 0 & 1 & 0 \end{bmatrix},$$
  $M$ is nonnegative of rank $2$ with consecutive cyclic $2 \times 2$ minors $(1, -1, 1, 0, 0)$, hence $\operatorname{cvar}(M) = 2$, yet its four nonzero columns have strictly alternating consecutive minors $(1, -1, 1, -1)$ so $M$ cannot be reduced to $2$ columns, constructed from $I_2$, or realized as a boundary measurement matrix.
- **Lean counterexamples**: `Papers.arxiv_2503_19275.nonzero_col_necessary_in_Thm_main_2xn` (`Papers/arxiv-2503.19275/RankTwo.lean`) and `Papers.arxiv_2503_19275.nonzero_col_necessary_in_Thm_main_part1` (`Papers/arxiv-2503.19275/BoundaryClassification.lean`) prove `IsNonnegMatrix M ∧ M.rank = 2 ∧ cvar M = 2 ∧ ¬ IsConstructibleFrom M 1` and `¬ IsBoundaryMeasurementMatrix M`.
- **Amended formalization**: Assuming no zero columns (`∀ j, M.col j ≠ 0`), `Papers.arxiv_2503_19275.cor_2x2_const` (`Papers/arxiv-2503.19275/RankTwo.lean`), `Papers.arxiv_2503_19275.Thm_main_2xn` (`Papers/arxiv-2503.19275/RankTwo.lean`), and `Papers.arxiv_2503_19275.Thm_main_part1_iff` (`Papers/arxiv-2503.19275/BoundaryClassification.lean`) establish the bidirectional classification, while `Papers.arxiv_2503_19275.Thm_main_2xn_general` and `Papers.arxiv_2503_19275.Thm_main_part1_general_iff` characterize arbitrary rank-$2$ matrices (allowing zero columns) via `cvar (nonzeroColsMatrix M) = 2`.

### 6. Zero Neighbor vs. Nonzero Middle Column in Lemma 5.1

- **Source location**: `main.tex`, Section 5, Lemma 5.1 (lines 650–666).
- **Note**: In the proof of Lemma 5.1 (line 657), when $v_{i-1}, v_i, v_{i+1}$ are linearly dependent and the pair $(v_{i-1}, v_i)$ is linearly dependent, the text states that $v_{i-1}$ and $v_i$ are scalar multiples of one another. If $v_{i-1} = 0$ and $v_i \neq 0$, then $v_{i-1} = 0 \cdot v_i$ holds, but $v_i$ is not a scalar multiple of $v_{i-1}$; if in addition $v_{i+1}$ is not a scalar multiple of $v_i$, then $v_i \neq a v_{i-1} + b v_{i+1}$ for all $a, b \geq 0$ (even though $M$ can still be constructed from the matrix obtained by deleting the zero column $v_{i-1}$).
- **Lean counterexample**: `Papers.arxiv_2503_19275.exists_zeroCol_counterexample_col_rem` in `Papers/arxiv-2503.19275/RankThreeReduction.lean` exhibits a nonnegative $3 \times 4$ matrix of rank $3$ with nonnegative $3 \times 3$ minors where $v_0 = 0$, $v_1 = e_1$, $v_2 = e_2$, and $v_3 = e_3$, for which $v_0, v_1, v_2$ are linearly dependent yet $v_1 \notin \operatorname{cone}(v_0, v_2)$.
- **Amended formalization**: `Papers.arxiv_2503_19275.col_rem` and `Papers.arxiv_2503_19275.col_rem_of_no_zero_col` in `Papers/arxiv-2503.19275/RankThreeReduction.lean` prove that when $v_{i-1}, v_i, v_{i+1}$ are linearly dependent and $v_{i-1}, v_{i+1} \neq 0$, $v_i = a v_{i-1} + b v_{i+1}$ for some $a, b \geq 0$ and $M$ is constructible from the matrix obtained by deleting $v_i$; when $v_i = 0$, `Papers.arxiv_2503_19275.col_rem_zero_col` (`Papers/arxiv-2503.19275/RankThreeReduction.lean`) directly reconstructs $M$ after deleting $v_i$.

### 7. Matrix Label Typo ($M$ vs. $M'$) in Corollary 5.3

- **Source location**: `main.tex`, Section 5, Corollary 5.3 (lines 687–693).
- **Note**: The statement of Corollary 5.3 reads "Then $M$ can be constructed from a nonnegative $3 \times n$ real-valued matrix $M'$ such that every $3 \times 3$ minor of $M$ is strictly positive and $\operatorname{rank}(M') = 3$." Here "every $3 \times 3$ minor of $M$" is a typographical slip for "every $3 \times 3$ minor of $M'$", and $M'$ generally has $n' \leq n$ columns after deleting dependent columns via Lemma 5.1: if $M$ has a zero column or proportional adjacent columns, $M$ itself has vanishing $3 \times 3$ minors while the reduced matrix $M'$ has strictly positive $3 \times 3$ minors.
- **Lean counterexample**: `Papers.arxiv_2503_19275.exists_fin3_fin4_no_same_width_posThreeMinors_cone` in `Papers/arxiv-2503.19275/RankThreeReduction.lean` exhibits a $3 \times 4$ matrix $M$ satisfying all hypotheses of Corollary 5.3 that has no same-width $3 \times 4$ generating matrix $M'$ with strictly positive $3 \times 3$ minors.
- **Amended formalization**: `Papers.arxiv_2503_19275.cor_3x3_pos_induction` in `Papers/arxiv-2503.19275/RankThreeReduction.lean` proves that every predicate preserved under positive column-cone insertion reduces $M$ to a nonnegative $3 \times n'$ matrix $M'$ ($3 \leq n' \leq n$) of rank $3$ whose $3 \times 3$ minors are all strictly positive.

### 8. Nonnegativity of $3 \times 3$ Minors in Lemma 5.6

- **Source location**: `main.tex`, Section 5, Lemma 5.6 (lines 722–731).
- **Note**: The literal statement of Lemma 5.6 assumes only that $M$ is a nonnegative $m \times n$ matrix with $m \geq 3$ and every three distinct columns linearly independent, omitting the hypothesis that every $3 \times 3$ minor of $M$ is nonnegative (which is used in the proof to deduce that the two $3 \times 3$ determinants $\det([\tilde{v}_i \mid \tilde{v}_s \mid \tilde{v}_j])$ and $\det([\tilde{v}_i \mid \tilde{v}_j \mid \tilde{v}_t])$ are both strictly positive). Without `HasNonnegThreeMinors M`, the zeros in a row need not be cyclically consecutive: for
  $$M = \begin{bmatrix} 0 & 1 & 0 & 1 \\ 1 & 0 & 0 & 1 \\ 0 & 0 & 1 & 1 \end{bmatrix},$$
  every three distinct columns are linearly independent, yet row $0$ is $[0, 1, 0, 1]$, whose zeros at columns $0$ and $2$ are not cyclically adjacent.
- **Lean counterexample**: `Papers.arxiv_2503_19275.exists_counterexample_lem_zero_order_without_nonneg_minors` in `Papers/arxiv-2503.19275/RankThreeColSub.lean` constructs this $3 \times 4$ matrix and proves that every three distinct columns are linearly independent while $M_{0,0} = M_{0,2} = 0$ and $M_{0,3}, M_{0,1} \neq 0$.
- **Amended formalization**: `Papers.arxiv_2503_19275.lem_zero_order` in `Papers/arxiv-2503.19275/RankThreeColSub.lean` includes `h3 : HasNonnegThreeMinors M` and establishes cyclic consecutiveness of row zeros in full.

## Source & Attribution

- **Title**: *Boundary measurements of positive networks on a cylinder of maximal rank 2 and 3*
- **Author**: David Whiting
- **Source**: [https://arxiv.org/abs/2503.19275](https://arxiv.org/abs/2503.19275) (`arXiv:2503.19275v1`, `math.CO`, 25 March 2025)
- **Copyright**: Copyright © 2025 David Whiting (retained under the Creative Commons Attribution 4.0 International License)
- **License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Pursuant to Section 5 of the CC BY 4.0 license, the original work and this adapted formalization are provided as-is without warranties of any kind.
- **Adaptation Notice**: The Lean 4 modules in `Papers/arxiv-2503.19275.lean` and `Papers/arxiv-2503.19275/*.lean`, together with `README.md`, constitute an AI-generated Lean 4 formalization adapted from `arXiv:2503.19275v1`.
- **Non-Endorsement Notice**: David Whiting has not reviewed or endorsed this formalization, and no endorsement by the original author is implied.
