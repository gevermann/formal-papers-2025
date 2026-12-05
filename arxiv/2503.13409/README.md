# Lean 4 Formalization of `arXiv:2503.13409`

Lean 4 (`v4.36.0`) formalization of Gabriel Bathie and Guillaume Lagarde, *"A $(1+\varepsilon)$-Approximation for Ultrametric Embedding in Subquadratic Time"* (`arXiv:2503.13409v1`), proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorem axioms.

## Source & Attribution

- **Title**: *A $(1+\varepsilon)$-Approximation for Ultrametric Embedding in Subquadratic Time*
- **Author(s)**: Gabriel Bathie, Guillaume Lagarde
- **Copyright**: Copyright © 2025 Gabriel Bathie, Guillaume Lagarde (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.13409 (`arXiv:2503.13409v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Architecture

All compiled definitions, algorithms, lemmas, propositions, theorems, and corollaries in `main.tex` (Sections 1–5; Section 6 reports empirical experiments) are formalized in `namespace Papers.arxiv_2503_13409` across 11 modules re-exported by [Papers/arxiv_2503_13409.lean](Papers/arxiv_2503_13409/):

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | $\tilde{O}$, ultrametrics, dendrograms, $\mathrm{BUF}_\infty$ distortion, $\gamma$-Kruskal trees, `OrderedTreeEdges`, cut weights, spread $\delta$ |
| `CartesianTree.lean` | Cartesian tree specification and LCA-weight / path-maximum ultrametric equivalence |
| `HighLevelApprox.lean` | Algorithm 1, Theorem 4 (`thm:main-approx`), exact `c = 1` MST optimality, Definition 3 (`def:cw`) counterexamples |
| `BallCarvingGeom.lean` | Self-contained $\chi^2$ tails, ball-intersection volume bounds, torus-wrapped grid geometry |
| `BallCarvingLSH.lean` | Definition 8 ($(\rho, c, R)$-LSH), finite-$n$ counterexample at $n = 3$, unconditional Andoni–Indyk $1/c^2 + \varepsilon$ LSH |
| `KruskalTree.lean` | Definition 9 (Property `(*)`), Algorithm 2 (Local-BFS), Lemmas 12–13, Corollary 14 |
| `KruskalTreeAlgo.lean` | Lemma 11 (`lemma:aux:kt`), multi-scale Local-BFS, Proposition 10 (`prop:algo-property-star`), Theorem 5 (`thm:gammakt`) |
| `AvlTopM.lean` | Definition 15 (`def:afn`), Gaussian tail bounds, top-`M` `AVLTree` merge and `L`-way query |
| `DynamicAFN.lean` | Pagh et al. (2017) analysis, `DynamicAFNState`, Theorem 16 (`thm:afn`) |
| `CutWeights.lean` | Small-to-large doubling bound, Algorithm 3 (`algo:cw`), Lemmas 17–18, Theorem 6 (`thm:cw`) |
| `MainTheorem.lean` | Theorem 1 (`thm:main`), Corollary 7 (`cor:main`), 4-point 2D Euclidean witness |

### Upstream Library Reuse

This formalization builds directly on `Mathlib` and `CslibFrontier`:

- `CslibFrontier.Probability.LocalitySensitiveHash.Measure` (`IsLocalitySensitive`, `measureCollisionProb`, `andHash`) and `CslibFrontier.DataStructure.NearNeighbor.MeasureLSH` (`numHashes`, `rho`) for LSH families and AND-amplification.
- `CslibFrontier.Algorithms.Lean.Kruskal.{Basic,SimpleGraph}` (`kruskalGraph`, `kruskalGraph_isMST`, `kruskalGraph_isTree`, `kruskalClient`, `runClient_kruskalClient`) for Kruskal's algorithm and MST verification.
- `CslibFrontier.DataStructure.DisjointSet.{Spec,Tarjan}` (`Partition`, `UnionFind.tarjan_run_correct`, `UnionFind.tarjan_run_two_param`) for dynamic partitions and inverse-Ackermann Union-Find step bounds.
- `CslibFrontier.DataStructure.AVLTree.{Basic,Erase}` (`AVLTree`, `insert`, `erase`, `minimum`, `Valid`, height/visit bounds) for the top-`M` balanced trees in the Dynamic Partition AFN structure.
- `CslibFrontier.Foundations.Probability.Gaussian.{Multivariate,CDF,Slepian}` (`stdGaussian_map_inner`, `cdf_eq_real`, `div_sq_add_one_mul_gaussianPDFReal_le`) for isotropic Gaussian projection tails.

## 1:1 Source-to-Lean Correspondence

Numbering follows the shared `theorem` counter in `main.tex` (with `Algorithm 1–3` numbered separately).

| Source item (`main.tex` line) | Lean declaration(s) in `Papers.arxiv_2503_13409` | Status |
| :--- | :--- | :--- |
| Preliminaries: $\tilde{O}$, ultrametrics, dendrograms, $\mathrm{BUF}_\infty$ (`main.tex:231–374`) | `IsOtilde`, `UltrametricOn`, `Dendrogram`, `Dominates`, `distortionRatio`, `optDistortion`, `IsBufApprox` | Faithful |
| Theorem 1 (`thm:main`, `main.tex:195–197`) | `thm_main`, `thm_main_gamma_one` | Repaired (see Notes 2–3 & Scope Notes) |
| Definition 2 (`def:gammakt`, `main.tex:384–390`): $\gamma$-Kruskal tree | `IsGammaKruskalTree`, `isGammaKruskalTree_iff` | Faithful |
| Definition 3 (`def:cw`, `main.tex:392–397`): Cut weights | `OrderedTreeEdges`, `OrderedTreeEdges.cutWeight`, `IsApproxCutWeight`, `OrderedTreeEdges.prefixGraph_eq_deleteEdges_of_injOn` | Repaired (see Note 1) |
| Algorithm 1 (`algo:highest-level-approx`, `main.tex:489–499`) | `cartesianTree`, `highLevelApproxDendrogram`, `highLevelApproxUltrametric` | Faithful (see Scope Notes) |
| Theorem 4 (`thm:main-approx`, `main.tex:501–504`) | `highLevelApprox_isBufApprox`, `exact_buf_of_isMST` | Faithful |
| Theorem 5 (`thm:gammakt`, `main.tex:533–535`) | `thm_gammakt_parametric`, `thm_gammakt` | Repaired (see Notes 2–3) |
| Theorem 6 (`thm:cw`, `main.tex:537–540`) | `thm_cw` | Faithful |
| Corollary 7 (`cor:main`, `main.tex:544–551`) | `cor_main`, `cor_main_one` | Repaired (see Notes 2–3 & Scope Notes) |
| Definition 8 (`main.tex:574–583`): $(\rho, c, R)$-LSH | `IsRhoLSH`, `exists_andHash_ballCarvingLSH`, `exists_isRhoLSH_eventually` | Repaired (see Note 2) |
| Definition 9 (`main.tex:593–595`): Property `(*)` | `SatisfiesPropertyStar`, `satisfiesPropertyStar_iff` | Faithful |
| Proposition 10 (`prop:algo-property-star`, `main.tex:605–607`) | `prop_algo_property_star_parametric`, `prop_algo_property_star_euclidean` | Repaired (see Notes 2–3) |
| Lemma 11 (`lemma:aux:kt`, `main.tex:610–614`) | `isGammaKruskalTree_of_isMST_of_propertyStar`, `lemma_aux_kt` | Faithful (see Note 4) |
| Algorithm 2 (`algo:kt-bfs`, `main.tex:619–650`) | `localBfsQueueStep`, `localBfsBucket`, `bucketsOf`, `localBfs`, `localBfsGraph` | Faithful |
| Lemma 12 (`lemma:algo-kt-bfs-complexity`, `main.tex:654–657`) | `lemma_algo_kt_bfs_complexity` | Faithful |
| Lemma 13 (`lemma:algo-kt-bfs-correct`, `main.tex:683–686`) | `lemma_algo_kt_bfs_correct` | Faithful |
| Corollary 14 (`coro:kt-bfs`, `main.tex:711–715`) | `coro_kt_bfs` | Faithful |
| Definition 15 (`def:afn`, `main.tex:783–788`): $\alpha$-AFN | `IsApproxFarthestNeighbor`, `isApproxFarthestNeighbor_iff` | Faithful |
| Theorem 16 (`thm:afn`, `main.tex:792–802`): Dynamic Partition AFN | `DynamicAFNState`, `afnInit`, `afnQuery`, `afnMerge`, `thm_afn` | Faithful |
| Algorithm 3 (`algo:cw`, `main.tex:855–874`): Approximate cut weights | `afnPrefixState`, `approxCutWeights`, `algoCWDisjointSetClient` | Faithful |
| Lemma 17 (`lemma:algocw-complexity`, `main.tex:883–885`) | `sum_min_card_left_right_le`, `lemma_algocw_complexity` | Faithful |
| Lemma 18 (`lemma:algocw-correct`, `main.tex:910–915`) | `lemma_algocw_correct` | Faithful |

### Algorithmic Scope Notes

- **Phase 3 (`cartesianTree`)**: `CartesianTree.lean` formalizes the inductive Cartesian-tree specification and proves exact LCA-weight / minimax-path ultrametric correctness (`cartesianTree_lcaWeight_eq_pathMax`, `cartesianTree_toUltrametric_eq_pathMax`) used by Algorithm 1 and Theorem 4 (`highLevelApprox_isBufApprox`). It does not separately formalize the $O(n \log n)$ disjoint-set (DSU) construction complexity for Phase 3 noted in Section 3.
- **Phase 1 Kruskal Union-Find step bound**: `thm_main` (in `MainTheorem.lean`) establishes all Phase 1 Local-BFS work, hash-evaluation, and edge-count bounds, all Phase 2 AVL space, AFN query/merge visit, and Tarjan Union-Find step bounds, and the end-to-end $1 - 2/n$ $(\gamma \cdot \alpha)$-$\mathrm{BUF}_\infty$ approximation guarantee; it delegates the Phase 1 Kruskal Union-Find step bound to `thm_gammakt` (in `KruskalTreeAlgo.lean`).

### Joint Non-Vacuity Witness

`Papers.arxiv_2503_13409.witness_nondegenerate_fourPtQuad` (in `MainTheorem.lean`) jointly witnesses all main structural predicates (`IsGammaKruskalTree`, `SatisfiesPropertyStar`, `OrderedTreeEdges`, `IsApproxCutWeight`, `IsBufApprox`, `DynamicAFNState.Valid`, and `afnPrefixState`) on the genuine non-ultrametric 4-point configuration `{(0,0), (1,0), (1,2), (0,3)} ⊆ EuclideanSpace ℝ (Fin 2)`.

## Formalization Notes

During formalization of `arXiv:2503.13409v1`, we recorded four minor clarifications in the compiled source (`main.tex`), each accompanied by a compiling witness or sharp repair under standard Lean axioms:

1. **Cut-weight forest deletion direction and equal-weight tie-breaking (Definition 3 / `def:cw`, `main.tex:392`)**:
   The prose before Definition 3 (`def:cw`) defines $L(e), R(e)$ as the components of $T \setminus \{e' \in T \mid \ell_2(e') \le \ell_2(e)\}$ (deleting edges of weight $\le \ell_2(e)$ instead of $\ge \ell_2(e)$, whereas Figure 2 at `main.tex:441` and Algorithm 3 at `main.tex:863` keep strictly earlier/lighter edges) and does not specify tie-breaking when distinct tree edges share equal weight.
   - `Papers.arxiv_2503_13409.counterexample_literal_cutWeight_L392` shows on `Pts013` (`{0, 1, 3} ⊆ ℝ`, exact MST `0 — 1 — 3`, a `1`-KT) that the literal `≤` deletion gives `literalCutWeightL392 T p0 p1 = 3` and `literalCutWeightL392 T p1 p3 = 2`, yielding ratio `3 / 1 = 3` while `optDistortion Pts013 ≤ 3 / 2`, refuting Theorem 4 (`thm:main-approx`) for `γ = α = 1`.
   - `Papers.arxiv_2503_13409.counterexample_untiebroken_cutWeight_equal_weights` shows on `Pts012` (`{0, 1, 2} ⊆ ℝ`, tree `0 — 1 — 2` with equal edge weights `1`) that deleting all edges of weight `≥ 1` without tie-breaking yields `untiebrokenCutWeight = 1` on both edges, giving `max(1, 1) < dist 0 2 = 2` and violating domination in Theorem 4.
   - **Repair**: `OrderedTreeEdges` fixes any non-decreasing edge ordering matching Algorithm 3 (`main.tex:859, 863`); `OrderedTreeEdges.prefixGraph_eq_deleteEdges_of_injOn` proves this coincides identically with $T \setminus \{e' \mid w(e') \ge w(e)\}$ whenever edge weights are distinct, and Theorem 4 (`highLevelApprox_isBufApprox`) and Algorithm 3 (`lemma_algocw_correct`) hold for all trees without assuming distinct weights.

2. **Exact finite-$n$ Euclidean $(1/c^2, c, R)$-LSH (`main.tex:585–588`)**:
   Section 4 states that for every $c > 1$, $R > 0$, and $n$-point Euclidean space there exists an exact $(1/c^2, c, R)$-LSH family (near collision probability $\ge n^{-1/c^2}$, far collision probability $\le 1/n$). On small $n$, no such family exists without either an $n$-independent constant factor or an $+\varepsilon$ slack in the exponent: `Papers.arxiv_2503_13409.not_exists_exact_lsh_fin3` proves unconditionally that on the 3-point Euclidean space `{0, 1, 2} ⊆ ℝ` with $c = 2, R = 1, \rho = 1/4$, any randomized hash family satisfies $2 \Pr[h(0) = h(1)] - 1 \le \Pr[h(0) = h(2)]$, contradicting $2 \cdot 3^{-1/4} - 1 > 1/3$.
   - **Repair**: Section 4 is proved both parametrically over any exact $(\rho, c, R)$-LSH family (`prop_algo_property_star_parametric`, `thm_gammakt_parametric`) and unconditionally in Euclidean space (`exists_andHash_ballCarvingLSH`, `exists_isRhoLSH_eventually`, `prop_algo_property_star_euclidean`, `thm_gammakt`, `thm_main`, `cor_main`) via self-contained Andoni–Indyk ball carving achieving exponent $1/c^2 + \varepsilon$ for every $\varepsilon > 0$.

3. **Geometric scale ratio $\tau$, spread dependence $\log \delta$, and boundary endpoints $\gamma = 1, c = 1$ (`main.tex:196, 534, 546, 740`)**:
   In the proof of Proposition 10 (`prop:algo-property-star`, `main.tex:740`), $\tau = 1 + 1 / \log n$ exceeds $\gamma$ for small $n$ when $\gamma$ is close to $1$ (making $\gamma' = \gamma / \tau \le 1$). We repair this for all $n \ge 2, \gamma > 1$ via `scaleRatio γ n = 1 + min ((γ - 1) / 2) (min 1 (1 / Real.log n))` (keeping $1 < \tau < \gamma$ while preserving $\tau^{\log n} = O(1)$). In Theorem 1 (`thm_main`) and Corollary 7 (`cor_main`), the spread factor $O(\log \delta + 1)$ inherited from Theorem 5 (`thm:gammakt`, `main.tex:534`) is tracked explicitly, and the boundary cases $\gamma = 1$ (`thm_main_gamma_one`) and $c = 1$ (`cor_main_one`, `exact_buf_of_isMST`) are proved via exact Kruskal MSTs.

4. **Typographical symbol $E'$ in Lemma 11 (`lemma:aux:kt`, `main.tex:613, 760`)**:
   The statement (`main.tex:613`) and proof (`main.tex:760`) of Lemma 11 refer to $E'$ where the input edge set $E$ satisfying Property `(*)` is meant; `Papers.arxiv_2503_13409.lemma_aux_kt` formalizes the statement on $E$.
