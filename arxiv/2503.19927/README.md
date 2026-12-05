# Fully Personalized PageRank and Algebraic Methods to Distribute a Random Walker

Lean 4 formalization of Gonzalo Contreras-Aso, Regino Criado, and Miguel Romance,
*Fully personalized PageRank and algebraic methods to distribute a random walker*
(`arXiv:2503.19927v1`, DOI: `10.1007/s40314-025-03336-2`).

## Scope

- All definitions, constructions, lemmas, propositions, theorems, corollaries, and counterexamples
  in `content_PRcontrol.tex` (`arXiv:2503.19927v1`) are formalized in
  Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero
  `sorry`s and zero extra axioms.
- Section 4.2 includes an empirical scatter plot (`Figure 3`)
  evaluating the ranking-control bound across 84 real-world networks from the KONECT and CASOS
  repositories; this numerical dataset plot is outside the theorem/proof scope, whereas the
  underlying theoretical bound (`\label{thm:ranking}`, `\eqref{eq-necessary}`) is proved in full.
- Four minor algebraic discrepancies in Section 4.3 are
  documented with exact repaired theorems and explicit finite-digraph counterexamples in
  [Formalization Notes](#formalization-notes) and [`ErrataCounterexamples.lean`](Papers/arxiv_2503_19927/ErrataCounterexamples.lean).

## Module Map

| File | Namespace | Contents |
| :--- | :--- | :--- |
| [`Papers/arxiv_2503_19927.lean`](Papers/arxiv_2503_19927/) | `Papers.arxiv_2503_19927` | Umbrella module re-exporting all 9 formalization leaves |
| [`Defs.lean`](Papers/arxiv_2503_19927/Defs.lean) | `Papers.arxiv_2503_19927` | Canonical simplex carriers (`TopologicalSpace.stdSimplexSet`, `TopologicalSpace.stdSimplexInterior`), digraph hypotheses (`IsPositiveWeighting`, `HasNoDanglingNodes`, `rowNormMatrix`), `IsEigenvectorCentrality`, classical PageRank (`googleMatrix`, `pageRankVec`), node-dependent restart PageRank (`ndrGoogleMatrix`, `ndrPageRankVec`), matrix-personalized PageRank (`mprGoogleMatrix`), and ranking predicates (`Order.RepresentsTotalPreorder`, `RealizesStrictOrder`) |
| [`PerronFrobenius.lean`](Papers/arxiv_2503_19927/PerronFrobenius.lean) | `Papers.arxiv_2503_19927` | Perron–Frobenius theorem, eigenvector centrality uniqueness, structural weight tuning (`\label{thm:weightcontrol}`, both unit-sum and arbitrary positive vectors + Figure 1 `\label{fig:fullcontrol}` 4-node witness), and directed 6-cycle invariance counterexamples |
| [`LaxSimpleEigenvalue.lean`](Papers/arxiv_2503_19927/LaxSimpleEigenvalue.lean) | `Papers.arxiv_2503_19927` | Lax's simple-eigenvalue differentiability theorem, in both pointwise (`lax_differentiable_simple_eigenvector`) and open-neighborhood (`lax_differentiableOn_simple_eigenvector`) forms |
| [`SelfLoopPageRank.lean`](Papers/arxiv_2503_19927/SelfLoopPageRank.lean) | `Papers.arxiv_2503_19927` | Self-loop asymptotic eigenvector limit (`selfLoop_transition_tendsto_eigenvector`), stationarity for all `α ∈ [0, 1]`, and PageRank/MPR dominance (`selfLoop_pageRank_increase`, `selfLoop_mprPageRank_increase`) |
| [`ParametricPageRank.lean`](Papers/arxiv_2503_19927/ParametricPageRank.lean) | `Papers.arxiv_2503_19927` | Classical PageRank localization, complete parametric control, barycenter reachability (`\eqref{eq-rankingcenter}`), and ranking control (`\label{thm:ranking}`, `\eqref{eq-necessary}`) |
| [`NodeDependentLocalization.lean`](Papers/arxiv_2503_19927/NodeDependentLocalization.lean) | `Papers.arxiv_2503_19927` | Standard PageRank realization of NPR, diagonal dominance, and repaired NPR localization (`nprFundMatrix`, `nprFundMatrix_offDiag_lt_diag`, `nprLocalization_eq_Ioo`) |
| [`NodeDependentControl.lean`](Papers/arxiv_2503_19927/NodeDependentControl.lean) | `Papers.arxiv_2503_19927` | Exact and sufficient complete/ranking control for NPR (`exists_posSimplex_ndrPageRankVec_iff`, `exists_posSimplex_ndrPageRankVec_of_sup_lt`, `npr_preorder_rankingControl_iff`, `npr_strictOrder_rankingControl_iff`, `npr_rankingControl_of_sup_mul_colSum_lt`) |
| [`MatrixPageRank.lean`](Papers/arxiv_2503_19927/MatrixPageRank.lean) | `Papers.arxiv_2503_19927` | Matrix-personalized PageRank stationarity and equivalence (`existsUnique_stationary_mprGoogleMatrix`, localization and complete/ranking controllability corollaries) |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2503_19927/ErrataCounterexamples.lean) | `Papers.arxiv_2503_19927` | Compiling finite-digraph counterexamples on strongly connected digraphs (`Fin 2` 2-cycle and `Fin 3` unweighted loopless star) for the four Section 4.3 statements noted in [Formalization Notes](#formalization-notes) |

## Source & Attribution

- **Title**: *Fully personalized PageRank and algebraic methods to distribute a random walker*
- **Author(s)**: Gonzalo Contreras-Aso, Regino Criado, Miguel Romance
- **Copyright**: Copyright © 2025 Gonzalo Contreras-Aso, Regino Criado, Miguel Romance (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.19927 (`arXiv:2503.19927v1`); DOI: https://doi.org/10.1007/s40314-025-03336-2; arXiv cs.SI (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This note documents four algebraic discrepancies identified while formalizing
`content_PRcontrol.tex` (`arXiv:2503.19927v1`), Section 4.3, together with the repaired Lean 4 statements in
[`NodeDependentLocalization.lean`](Papers/arxiv_2503_19927/NodeDependentLocalization.lean) and
[`NodeDependentControl.lean`](Papers/arxiv_2503_19927/NodeDependentControl.lean) and compiling counterexamples in
[`ErrataCounterexamples.lean`](Papers/arxiv_2503_19927/ErrataCounterexamples.lean).

### 1. Normalizing Factor for Node-Dependent Restart PageRank (`\eqref{eq:boldi-dampinig_vector}`–`\eqref{eq:gamma_NDPR}`)

- **Source location**: `content_PRcontrol.tex` (`arXiv:2503.19927v1`),
  Section 4.3, Equations `\eqref{eq:boldi-dampinig_vector}` and `\eqref{eq:gamma_NDPR}` (lines 524–529).
- **Source claim**: Writes $\bm{\pi}_{\rm NPR}(\mathcal{A}, \bm{w}) = \frac{1}{\gamma} \bm{w}^T (\mathbb{I}_N - \mathcal{A} P)^{-1}$ with $\gamma = \bm{w}^T (\mathbb{I}_N - \mathcal{A})^{-1} \bm{e} = \sum_{i=1}^N \frac{w_i}{1 - \alpha_i}$.
- **Discrepancy**: For heterogeneous damping factors $\alpha_i \in (0, 1)$, the row sums of $(\mathbb{I}_N - \mathcal{A} P)^{-1}$ depend on the row index, so $\bm{w}^T (\mathbb{I}_N - \mathcal{A} P)^{-1} \bm{e}$ does not generally equal $\bm{w}^T (\mathbb{I}_N - \mathcal{A})^{-1} \bm{e}$. Dividing by $\sum_{i=1}^N w_i / (1 - \alpha_i)$ therefore fails to yield a unit-sum vector.
- **Counterexample (`counterexample_ndr_normalization_factor`)**: On the strongly connected directed 2-cycle $C_2$ ($P = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$) with $\bm{\alpha} = (1/2, 1/4)$ and $\bm{w} = (1/2, 1/2)$, $\sum_{i=1}^2 w_i / (1 - \alpha_i) = 5/3$, whereas $\bm{w}^T (\mathbb{I}_2 - \mathcal{A} P)^{-1} \bm{e} = 11/7$; dividing by $5/3$ gives total mass $33/35 \neq 1$.
- **Repaired formulation**: Defined `ndrNormFactor P α w := ∑ i, (w ᵥ* (1 - Matrix.diagonal α * P)⁻¹) i` in [`Defs.lean`](Papers/arxiv_2503_19927/Defs.lean), yielding unit-sum stationarity (`ndrPageRankVec_mem_stdSimplexInterior`, `ndrPageRankVec_vecMul_ndrGoogleMatrix`).

### 2. Localization Matrix for Node-Dependent Restart PageRank (`\label{lem:diagonaldom-NPR}` and Theorem at lines 615–620)

- **Source location**: `content_PRcontrol.tex` (`arXiv:2503.19927v1`),
  Section 4.3, Lemma `\label{lem:diagonaldom-NPR}` (lines 577–584) and the subsequent localization theorem (lines 615–620).
- **Source claim**: Defines $X = \gamma (\mathbb{I}_N - \mathcal{A} P)^{-1}$ with scalar $\gamma = [\bm{w}^T (\mathbb{I}_N - \mathcal{A})^{-1} \bm{e}]^{-1}$ and states $\mathcal{PR}(i) = (\min_j x_{ji}, x_{ii})$.
- **Discrepancy**: Because the normalizing factor $\bm{w}^T (\mathbb{I}_N - \mathcal{A} P)^{-1} \bm{e}$ varies with $\bm{w}$ whenever $\alpha_i$ are not all equal, a fixed scalar multiple of $(\mathbb{I}_N - \mathcal{A} P)^{-1}$ does not characterize the achievable range of $\bm{\pi}_{\rm NPR}(\bm{w})_i$ as $\bm{w}$ ranges over the open simplex `stdSimplexInterior`. Instead, $\bm{\pi}_{\rm NPR}(\bm{w})_i = \sum_j \theta_j \widetilde{X}_{ji}$ for a convex combination $\theta_j = w_j s_j / \sum_k w_k s_k$, where $s_j = \sum_r (\mathbb{I}_N - \mathcal{A} P)^{-1}_{jr}$ and $\widetilde{X}_{ji} = (\mathbb{I}_N - \mathcal{A} P)^{-1}_{ji} / s_j$ is the row-normalized resolvent.
- **Counterexample (`counterexample_ndr_localization_interval`)**: On the strongly connected directed 2-cycle $C_2$ with $\bm{\alpha} = (1/2, 1/4)$ and $\bm{w} = (1/2, 1/2)$, the scalar-rescaled matrix gives interval $(6/35, 24/35)$ at node $0$, which contains $13/70$, whereas the true localization interval `nprLocalization` is $(1/5, 2/3)$ and $13/70 < 1/5$.
- **Repaired formulation**: Proved strict column-entry dominance for every positive scalar multiple (`ndr_diagDom_lemma`) and for the row-normalized resolvent `nprFundMatrix P α_vec` (`nprFundMatrix_offDiag_lt_diag`), establishing `nprLocalization_eq_Ioo` in [`NodeDependentLocalization.lean`](Papers/arxiv_2503_19927/NodeDependentLocalization.lean).

### 3. Necessity in Complete Control for Node-Dependent Restart PageRank

- **Source location**: `content_PRcontrol.tex` (`arXiv:2503.19927v1`),
  Section 4.3, Theorem `\label{thm:prop-existencev-ndpr}` (lines 662, 670–686).
- **Source claim**: States that a positive unit-sum personalization vector $\bm{w}$ realizing $\bm{\pi}_{\rm NPR} = \bm{\pi}_0$ exists **if and only if** $\bm{\pi}_0^T \bm{e}_j > (\max_i \alpha_i) \bm{\pi}_0^T P \bm{e}_j$ for all $j$.
- **Discrepancy**: In the proof (line 683), replacing $\alpha_i$ by $\max_i \alpha_i$ bounds $\bm{\pi}_0^T (\mathbb{I}_N - \mathcal{A} P) \bm{e}_j$ from below by $\bm{\pi}_0^T (\mathbb{I}_N - (\max_i \alpha_i) P) \bm{e}_j$. Thus the max-damping inequality is **sufficient**, not necessary; the exact necessary and sufficient condition is $\sum_{i=1}^N (\pi_0)_i \alpha_i P_{ij} < (\pi_0)_j$ for all $j$.
- **Counterexample (`counterexample_ndr_complete_control_necessity`)**: On the strongly connected directed 2-cycle $C_2$ with $\bm{\alpha} = (3/4, 1/4)$ and $\bm{\pi}_0 = (2/5, 3/5)$, the exact inequalities hold ($3/20 < 2/5$ and $6/20 < 3/5$), so $\bm{\pi}_0$ is realized by $\bm{w}$ in `stdSimplexInterior (Fin 2)`, yet $(\max_i \alpha_i) (\bm{\pi}_0^T P)_0 = (3/4)(3/5) = 9/20 > 2/5 = (\pi_0)_0$.
- **Repaired formulation**: Proved both the exact equivalence `exists_posSimplex_ndrPageRankVec_iff` and the paper's sufficient condition `exists_posSimplex_ndrPageRankVec_of_sup_lt` in [`NodeDependentControl.lean`](Papers/arxiv_2503_19927/NodeDependentControl.lean).

### 4. Necessity in Ranking Control for Node-Dependent Restart PageRank (`content_PRcontrol.tex:700-720`)

- **Source location**: `content_PRcontrol.tex` (`arXiv:2503.19927v1`),
  Section 4.3, Theorem at lines 700–705, proof at line 714, and concluding remark at line 720.
- **Source claim**: States that every ranking of the nodes can be obtained under node-dependent restart PageRank **if and only if** $\frac{1}{\max_k \alpha_k} > \max_j \left(\sum_{i=1}^N P_{ij}\right)$.
- **Discrepancy**: Line 714 writes $1 > \bm{e}^T \mathcal{A} P \bm{e}_j \geq (\max_k \alpha_k) \sum_{i=1}^N P_{ij}$, reversing the inequality $\sum_i \alpha_i P_{ij} \leq (\max_k \alpha_k) \sum_i P_{ij}$. Consequently, $(\max_k \alpha_k) \max_j \sum_i P_{ij} < 1$ is **sufficient**, not necessary; the exact necessary and sufficient condition is $\sum_{i=1}^N \alpha_i P_{ij} < 1$ for all $j$.
- **Counterexample (`counterexample_ndr_ranking_control_necessity`)**: On the unweighted loopless strongly connected 3-node star digraph `threeNodeStarDigraph` ($0 \leftrightarrow 1$, $0 \leftrightarrow 2$), row normalization gives transition matrix $P$ with rows $(0, 1/2, 1/2)$, $(1, 0, 0)$, $(1, 0, 0)$. With $\bm{\alpha} = (3/4, 1/4, 1/4)$, we have $\sum_i \alpha_i P_{i,0} = 1/2 < 1$ and $\sum_i \alpha_i P_{i,1} = \sum_i \alpha_i P_{i,2} = 3/8 < 1$, so every total preorder and every strict linear order on `Fin 3` is realizable, even though $(\max_k \alpha_k) \sum_i P_{i,0} = (3/4) \cdot 2 = 3/2 > 1$ (equivalently $(\max_k \alpha_k)^{-1} = 4/3 < 2 = \max_j \sum_i P_{ij}$).
- **Repaired formulation**: Proved the exact characterizations `npr_preorder_rankingControl_iff` and `npr_strictOrder_rankingControl_iff` alongside the sufficient max-damping corollary `npr_rankingControl_of_sup_mul_colSum_lt` in [`NodeDependentControl.lean`](Papers/arxiv_2503_19927/NodeDependentControl.lean).
