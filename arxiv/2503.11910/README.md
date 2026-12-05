# RTD-Lite: Scalable Topological Analysis for Comparing Weighted Graphs in Learning Tasks

Lean 4 formalization of the mathematical content of `arXiv:2503.11910v1`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorems.

## Formalization Notes

The notes below record a minor boundary-endpoint convention discrepancy noticed while formalizing `arXiv:2503.11910v1` (*"RTD-Lite: Scalable Topological Analysis for Comparing Weighted Graphs in Learning Tasks"*).

### 1. Half-Open Barcode Intervals `[c_e, a_{t(e)})` in Appendix H, Lemma H.1

- **Source location** (`main.tex`, `arXiv:2503.11910v1`):
  - Section 3 (`\label{sec:methodology}`, lines 116 and 162) defines each RTD-Lite barcode interval as a closed interval $[c_e, a_{t(e)}]$.
  - Appendix H (`\label{app:proof}`, lines 921–923) states **Lemma H.1**: *"Dimensionality of $\ker{(r_{0, \alpha})}$ equals to the number of intervals in RTD-Lite barcode that contains $\alpha$."* (concluding at line 967 *"Thus, for each $\alpha$, $\dim \ker (r_0, \alpha)$ equals the number of intervals in the RTD-Lite barcode that contain $\alpha$."*).
  - In the proof of Lemma H.1 (`main.tex`, lines 962 and 964), the text switches to open intervals, writing *"This corresponds to closing of the interval $(\alpha, \alpha_2)$ in RTD-Lite barcode."* and *"This corresponds to opening of the interval $(\alpha_2, \alpha)$ in RTD-Lite barcode for some $\alpha > \alpha_2$."*
- **Boundary behavior under $G^{\le \alpha}$**:
  - Because the sublevel graph $G^{\le \alpha}$ (`main.tex`, line 238) retains edges of weight $\le \alpha$, the number of connected components of a connected finite graph $G$ at threshold $\alpha$ equals $|V| - |\{e \in T_G : w_G(e) \le \alpha\}|$.
  - Consequently, $\dim_k \ker(r_{0,\alpha}) = |\{e \in T_C : c_e \le \alpha\}| - |\{e' \in T_A : a_{e'} \le \alpha\}|$ equals the number of edges $e \in T_C$ satisfying $c_e \le \alpha < a_{t(e)}$ (consistent with a component pair merging in $C^{\le \alpha}$ at $\alpha \ge c_e$ and merging in $A^{\le \alpha}$ once $\alpha \ge a_{t(e)}$, cf. `main.tex`, lines 961–965), which corresponds to membership $\alpha \in [c_e, a_{t(e)})$ in the **half-open** persistence interval (`AlgebraicTopology.PersistenceInterval.ico`), rather than the closed interval $[c_e, a_{t(e)}]$ at $\alpha = a_{t(e)}$ or the open interval $(c_e, a_{t(e)})$ at $\alpha = c_e$.
- **Formalized statement & endpoint counterexamples**:
  - `Papers.arxiv_2503_11910.finrank_ker_r0_eq_card_halfOpen` and `Papers.arxiv_2503_11910.finrank_ker_r0_eq_count_rtdLiteIntervals` (`Papers/arxiv_2503_11910/Homology.lean`) prove the universal identity for all $\alpha \in \mathbb{R}$ using half-open intervals $[c_e, a_{t(e)})$ (where degenerate pairs with $c_e = a_{t(e)}$ have empty support $[c_e, c_e) = \emptyset$).
  - On two connected complete metric point-cloud graphs `graphA`, `graphB` on `Fin 3` with identical `0.9`-quantiles (`edgeQuantile graphA = edgeQuantile graphB = 4`, `Papers/arxiv_2503_11910/Witnesses.lean`):
    1. `Papers.arxiv_2503_11910.counterexample_appendix_lemma_closed_intervals` verifies that at $\alpha = 2$, $\dim_{\mathbb{R}} \ker(r_{0, 2}) = 0$, whereas `1` positive-length closed bar (`[1, 2]`) and `2` raw closed bars (`[1, 2]` and `[2, 2]`) contain $\alpha = 2$.
    2. `Papers.arxiv_2503_11910.counterexample_appendix_lemma_open_intervals` verifies that at $\alpha = 1$, $\dim_{\mathbb{R}} \ker(r_{0, 1}) = 1$, whereas `0` open bars $(c_e, a_{t(e)})$ contain $\alpha = 1$.

## Source & Attribution

- **Title**: *RTD-Lite: Scalable Topological Analysis for Comparing Weighted Graphs in Learning Tasks*
- **Author(s)**: Eduard Tulchinskii, Daria Voronkova, Ilya Trofimov, Evgeny Burnaev, Serguei Barannikov
- **Copyright**: Copyright © 2025 Eduard Tulchinskii, Daria Voronkova, Ilya Trofimov, Evgeny Burnaev, Serguei Barannikov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.11910 (`arXiv:2503.11910v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: All mathematical definitions, algorithms, propositions, exact sequences, and topological barcode identities in `arXiv:2503.11910v1` (Sections 3–4, Section 5.3, Appendix A, Appendix B, and Appendix H). Informal runtime/DSU complexity and subgradient prose remarks (Sections 3.1–3.2, 3.4, 5.2), empirical neural-network and LLM benchmarks, dataset tables, and plots (Section 5 and Appendices C–G), and asset license listings (Appendix I) are non-theorem prose or experimental evaluations.
- **Boundary-endpoint convention**: See `## Formalization Notes` for a formalization note on half-open persistence intervals $[c_e, a_{t(e)})$ versus closed $[c_e, a_{t(e)}]$ (Section 3) and open $(c_e, a_{t(e)})$ (Appendix H) at exact edge-weight thresholds in Lemma H.1.

## Module Structure & Main Results

All declarations live in `namespace Papers.arxiv_2503_11910` on canonical `SimpleGraph.WeightedGraph`, `SimpleGraph.IsSpanningTree`, `MeasureTheory.Measure.quantile`, `AlgebraicTopology.PersistenceInterval`, `SimpleGraph.cliqueComplex`, and `ShortComplex.ShortExact` carriers:

- **`Papers/arxiv_2503_11910/Defs.lean`**:
  - `auxGraph`, `extWeight`, `extWeight_auxGraph`: auxiliary graph $C$ on the union of edges with $c_e = \min(a_e, b_e)$ and $+\infty$-extended weights off edges.
  - `sublevelGraph`, `sublevelGraph_auxGraph`, `sublevelGraph_left_le_auxGraph`: threshold subgraphs $G^{\le \alpha}$ and the identity $C^{\le \alpha} = A^{\le \alpha} \sqcup B^{\le \alpha}$.
  - `comapEquiv`, `ofPointCloud`, `scaleGraph`, `edgeWeightMeasure`, `edgeQuantile`, `edgeQuantile_scaleGraph`, `edgeQuantile_pos`, `normalizeByQuantile`, `edgeQuantile_normalizeByQuantile`, `normalizeByQuantile_scaleGraph`: vertex-bijection transport, metric point-cloud complete graphs, and empirical `0.9`-quantile weight normalization with quantile alignment (`= 1`) and positive scale invariance.
- **`Papers/arxiv_2503_11910/Barcode.lean`**:
  - `IsMinSpanningTree`, `IsSortedMST`, `exists_isSortedMST`: minimum spanning trees and nondecreasingly sorted MST edge enumerations (via Kruskal's algorithm).
  - `closingIdx`, `closingEdge`, `rtdLiteBarcode`, `rtdLiteIntervals`, `rtdLiteSum`: Algorithm 1 (`alg:rtdlite_full`) matching each edge $e \in T_C$ to the unique edge $t(e) \in T_A$ closing its cut in $T_C \setminus \{e\}$.
  - `rtdLite_interval_valid` (**Proposition 1**): $c_e \le a_{t(e)}$ for every $e \in T_C$.
  - `rtdLiteSumOnly`, `closingIdx_bijective`, `rtdLiteSum_eq_rtdLiteSumOnly` (**Algorithm 2 & Proposition 2**): bijectivity of $t : T_C \to T_A$ and equality $\sum_{e \in T_C}(a_{t(e)} - c_e) = s_A - s_C$.
- **`Papers/arxiv_2503_11910/Homology.lean`**:
  - `zerothHomology`, `finrank_zerothHomology`, `r0`, `r0_surjective`, `ker_r0_eq_span_diffs`: $H_0(G^{\le \alpha}; k) = \mathrm{ConnectedComponent}(G^{\le \alpha}) \to_0 k$, surjectivity of $r_{0,\alpha} : H_0(A^{\le \alpha}; k) \to H_0(C^{\le \alpha}; k)$, and spanning of $\ker(r_{0,\alpha})$ by differences of merging components.
  - `sublevelShortComplex_shortExact`, `exact_sequence_eq_one` (**Equation (1) & Appendix A**): categorical short exactness of $0 \to \ker(r_{0,\alpha}) \to H_0(A^{\le \alpha}; k) \to H_0(C^{\le \alpha}; k) \to 0$.
  - `finrank_ker_r0_add_finrank_target`, `finrank_ker_r0_eq_sub`, `finrank_ker_r0_eq_card_halfOpen`, `finrank_ker_r0_eq_count_rtdLiteIntervals` (**Appendix H Equations (`app:eq1`)–(`app:eq2`) & Lemma H.1**): $\dim_k \ker(r_{0,\alpha})$ equals the number of half-open RTD-Lite barcode intervals $[c_e, a_{t(e)})$ containing $\alpha$.
- **`Papers/arxiv_2503_11910/Witnesses.lean`**:
  - `sublevelCliqueComplex`, `sublevelCliqueComplex_mono`, `sublevelCliqueComplexInclusion`, `oneSkeleton_sublevelCliqueComplex` (**Appendix B**): clique-complex simplicial filtration associated with $G^{\le \alpha}$.
  - `rtdl`, `rtdlNormalized`, `rtdlNormalized_scaleGraph`, `symmRtdLite`, `rtdLiteAutoencoderLoss`, `rtdLiteAutoencoderLoss_scale_latent` (**Sections 3.1–3.3 & 5.3**): pre-aligned and `0.9`-quantile-normalized MST discrepancy, symmetrized RTDL, and scale-invariant autoencoder topological loss functional.
  - `witness_main_theorems_fin_three`: concrete intended-domain witness on metric point clouds in $\mathbb{R}$ with identical `0.9`-quantiles (`= 4`), nontrivial closing bijection, positive `RTDL = 1`, and $\dim_{\mathbb{R}} \ker(r_{0, 3/2}) = 1$.
  - `counterexample_appendix_lemma_closed_intervals`, `counterexample_appendix_lemma_open_intervals`: endpoint counterexamples accompanying `## Formalization Notes`.
