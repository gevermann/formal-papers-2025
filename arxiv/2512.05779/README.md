# On Sparse Representations of 3-Manifolds (`arXiv:2512.05779v1`)

Lean 4 formalization of Kristóf Huszár and Clément Maria, *On Sparse Representations of 3-Manifolds* (`arXiv:2512.05779v1`; 42nd International Symposium on Computational Geometry, SoCG 2026; DOI: `10.4230/LIPIcs.SoCG.2026.58`).

All mathematical definitions, constructions, lemmas, propositions, claims, theorems, corollaries, remarks, and examples from `arXiv:2512.05779` are formalized without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Combinatorial/structural modeling conventions and six minor quantitative discrepancies in intermediate source statements (each accompanied by a public counterexample and a sharp repair) are documented under [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title:** *On Sparse Representations of 3-Manifolds*
- **Author(s):** Kristóf Huszár, Clément Maria
- **Copyright:** Original paper copyright © 2026 Kristóf Huszár and Clément Maria.
- **Source:** https://arxiv.org/abs/2512.05779 (`arXiv:2512.05779v1`); published in the 42nd International Symposium on Computational Geometry (SoCG 2026), DOI: https://doi.org/10.4230/LIPIcs.SoCG.2026.58
- **Source Paper License:** Creative Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties (§5):** Provided as-is without warranties of any kind; see Section 5 of the CC BY 4.0 legal code for details.
- **Modifications / Adaptation Notice:** This directory contains an AI-authored Lean 4 formalization adapting the mathematical definitions, statements, and proofs of the original work into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

### Shared `PaperLib` Foundations

| Module | Contents |
|---|---|
| `PaperLib.Combinatorics.GraphMinor.Treewidth` | Tree decompositions and graph treewidth (`SimpleGraph.IsTreeDecomposition`, `SimpleGraph.treewidth`). |
| `PaperLib.Combinatorics.GraphMinor.TreeLayout` | Subcubic tree layouts (`SimpleGraph.IsTreeLayout`, `SimpleGraph.IsSubcubicTree`), routed-edge congestion (`SimpleGraph.IsTreeLayoutOfCongestionLe`), vertex congestion (`SimpleGraph.treeVertexCongestion`), and pruned subcubic contraction-tree existence (`SimpleGraph.exists_isTreeLayout_treeVertexCongestion_card_le_two_mul`). |
| `PaperLib.Combinatorics.GraphMinor.VertexCongestion` | Bienstock's vertex congestion bound $\mathrm{vc}(G) \le \frac{3}{2} \Delta(G) (\mathrm{tw}(G) + 1)$ (`SimpleGraph.treeVertexCongestion_le_three_halves_maxDegree_mul_treewidth_add_one`) and exact computations on $K_2, P_3, K_3, K_4$. |
| `PaperLib.Combinatorics.SimpleGraph.Multigraph.Basic` | Finite multigraphs reused for dual graphs and crossing multigraphs. |

### Paper Modules (`Papers/arxiv_2512_05779/`)

| Module | Paper Section | Key Declarations |
|---|---|---|
| `ModelSimplex.lean` | §2.1–2.2 (`prelims.tex`) | `Multigraph`, `Multigraph.treewidth`, `ModelEdge`, `DirectedModelEdge`, `TetFlag`, `OrbitQuot`, `permOrbitGraph` |
| `Triangulation.lean` | §2.2, App. C.2 (`prelims.tex`, `app-retriangulate.tex`) | `Triangulation3D`, `BundledTriangulation3D`, Lemma 24 (`numEdges_eq_numVertices_add_numTetrahedra`), Corollary 25 (`sum_valence_eq_six_mul_numTetrahedra`), Lemma 26 (`sum_sqrt_valence_le`), concrete $S^3$ triangulations (`oneTetTriangulation`, `twoTetTriangulation`, `tenTetHighValenceS3`) |
| `IteratedRadicals.lean` | App. C.1 (`app-retriangulate.tex`) | Lemma 21 (`iteratedRadicalSeq_nonneg_and_le`, `tendsto_iteratedRadicalSeq`), Lemma 22 (`abs_iteratedRadicalSeq_sub_limit_le_two`), Lemma 23 (`retriDominantEigenvalue_charpoly`, `retriTetSeq_add_retriVertSeq_le_two_mul_dominantEigenvalue_pow`, `not_exists_retriTetSeq_lt_paperLambda_add_isLittleO`), discrete radical termination (`discreteRadicalStep_iterate_numRetriSteps_le_nine`) |
| `SpineFace.lean` | §4 (`retriangulate.tex`) | `spineDegreeParam`, `spineRingCount`, `annulus_bounds_of_gt_nine`, `SpineFaceVert`, `SpineFaceTri`, `interiorSidePartner`, corner link orbits |
| `SpineFaceGraph.lean` | §4 (`retriangulate.tex`) | `spineFaceGraph`, Proposition 7 (`spineFaceGraph_prop_maxdeg`, `spineFaceGraph_wheel_degrees`) |
| `HeegaardDiagram.lean` | §1, §2.2, §3 (`intro.tex`, `prelims.tex`, `algo.tex`) | `HeegaardDiagram`, `Triangulation3D.inducedHeegaardDiagram`, Theorem 1 (`heegaard_diagram_vertices_and_treewidth`), `secondBarycentricTetCount_eq`, Remark 4 (`minimalAlphaCount_eq_splittingGenus`, `minimalBetaCount_eq_splittingGenus`) |
| `TensorAlgebra.lean` | App. D (`app-tensor.tex`) | Coordinate-free `Tensor`, `contractPair`, `contractWires`, trace, Example 27 (`crossProductTensor`) |
| `TensorNetwork.lean` | §5, App. D (`tensor.tex`, `app-tensor.tex`) | `TensorNetwork`, `TensorNetwork.eval`, `eval_eq_sum_basis`, `mergeStepTensor`, Theorem 19 (`TensorNetwork.contraction_tree_eval`) |
| `KuperbergGraph.lean` | §5, App. E (`tensor.tex`, `app-kuperberg.tex`) | `OrientedHeegaardDiagram`, $G_{\mathcal{K}}^\ast$, $G_{\mathcal{K}}$, Lemma 18 (`kuperberg_vertices_and_treewidth`), subcubic degree and congestion bounds (`kuperberg_fpt_graph_bounds`) |
| `KuperbergNetwork.lean` | §5 (`tensor.tex`) | `CyclicOrientedHeegaardDiagram`, `inducedCyclicOrientedHeegaardDiagram`, `inducedCrossingSign`, `canonicalInducedCyclicDiagram`, `kuperbergTensorNetwork`, `wireMultiplicity_kuperbergTensorNetwork_le_two`, `wireCongestion_kuperbergTensorNetwork_le` |
| `KuperbergTensor.lean` | §5 (`tensor.tex`) | `IsInvolutoryHopfAlgebra`, Example 17 (`kuperbergZ_monoidAlgebra`, `s3CyclicDiagram_kuperbergInvariant_monoidAlgebra`, `rp3CyclicDiagram_kuperbergInvariant_monoidAlgebra`, `rp3CyclicDiagram_kuperbergInvariant_symmGroup3`), Corollary 20 (`kuperberg_contraction_tree`), Theorem 15 (`kuperberg_fpt_theorem`, `canonical_kuperberg_fpt_theorem`) |
| `RetriangulationGluing.lean` | §4 (`retriangulate.tex`) | `RetriTet`, `RetriVert`, `retriFaceGluing`, `retriGluingPerm`, `retriSlotVertex_faceGluing`, `retri_no_edge_fold` |
| `RetriangulationOrbits.lean` | §4 (`retriangulate.tex`) | `retriVGEquiv` (vertex-orbit classification of $\mathcal{T}^\ast$) |
| `RetriangulationMesh.lean` | §4 (`retriangulate.tex`) | `RetriDirKey`, `retriDGEquiv` (directed-edge orbit classification of $\mathcal{T}^\ast$), `retriDirKeySrc` |
| `RetriangulationTreewidth.lean` | §4, App. B (`retriangulate.tex`, `missingproof.tex`) | `retriDualGraph`, `retriTetSupport`, `expandRetriBags`, Appendix B Cases (a)–(g), Claim 11 (`isTreeDecomposition_retriDualGraph`), Claim 12 (`isTreeDecompositionOfWidthLe_retriDualGraph`), Lemma 10 (`treewidth_retriDualGraph_lt`) |
| `RetriangulationValence.lean` | §4 (`retriangulate.tex`) | `retri_link_euler`, `Triangulation3D.retriangulate : Triangulation3D T.RetriTet`, Definition 8 (`retriangulateVertexType_classification`), Lemma 9 (`maxValence_retriangulate_le`, `maxValence_retriangulate_le_discreteRadicalStep`) |
| `RetriangulationBounds.lean` | §1, §4 (`intro.tex`, `retriangulate.tex`) | Lemma 13 (`numTetrahedra_retriangulate_le`), Lemma 14 (`numVertices_retriangulate_le`), Theorem 6 (`itestep_retriangulation`), Theorem 5 & Theorem 2 (`generalalgo_retriangulation`), Corollary 3 (`sparse_heegaard_diagram_corollary`), concrete instantiations on `oneTetTriangulation`, `twoTetTriangulation`, and `tenTetHighValenceS3` |

## Theorem Correspondence

The paper compiles under `socg-lipics-v2021` without `numberwithinsect`, so all numbered theorem-like environments across Sections 1–5 and Appendices C–D share a single global counter `1..27`.

| Paper Result | Source Location | Lean Declaration (`Papers.arxiv_2512_05779.*`) |
|---|---|---|
| Theorem 1 (Eqs. (1a)–(1b)) | `intro.tex:10`, `algo.tex:63` | `Triangulation3D.heegaard_diagram_vertices_and_treewidth`, `Triangulation3D.numVertices_inducedHeegaardDiagram`, `Triangulation3D.treewidth_inducedHeegaardDiagram_le`, `Triangulation3D.secondBarycentricTetCount_eq` |
| Theorem 2 | `intro.tex:50` | `Triangulation3D.generalalgo_retriangulation`, `generalalgo_retriangulation` |
| Corollary 3 | `intro.tex:57` | `Triangulation3D.sparse_heegaard_diagram_corollary` |
| Remark 4 | `algo.tex:146` | `Triangulation3D.minimalAlphaCount_eq_splittingGenus`, `Triangulation3D.minimalBetaCount_eq_splittingGenus` |
| Theorem 5 | `retriangulate.tex:5` | `generalalgo_retriangulation`, `Triangulation3D.generalalgo_retriangulation` |
| Theorem 6 | `retriangulate.tex:13` | `itestep_retriangulation` |
| Proposition 7 | `retriangulate.tex:42` | `spineFaceGraph_prop_maxdeg`, `spineFaceGraph_wheel_degrees` |
| Definition 8 | `retriangulate.tex:63` | `Triangulation3D.retriangulateVertexType`, `Triangulation3D.retriangulateVertexType_classification` |
| Lemma 9 | `retriangulate.tex:73` | `Triangulation3D.maxValence_retriangulate_le`, `Triangulation3D.maxValence_retriangulate_le_discreteRadicalStep` |
| Lemma 10 | `retriangulate.tex:92` | `Triangulation3D.treewidth_retriangulate_lt`, `Triangulation3D.treewidth_retriDualGraph_lt` |
| Claim 11 & App. B | `retriangulate.tex:123`, `missingproof.tex:5` | `Triangulation3D.isTreeDecomposition_retriDualGraph`, `Triangulation3D.exists_support_eq_or_adj_of_retriFaceGluing` |
| Claim 12 | `retriangulate.tex:139` | `Triangulation3D.isTreeDecompositionOfWidthLe_retriDualGraph`, `Triangulation3D.card_retriTetsOf_le` |
| Lemma 13 | `retriangulate.tex:151` | `Triangulation3D.numTetrahedra_retriangulate_le` |
| Lemma 14 | `retriangulate.tex:164` | `Triangulation3D.numVertices_retriangulate_le` |
| Theorem 15 | `tensor.tex:15` | `Triangulation3D.canonical_kuperberg_fpt_theorem`, `Triangulation3D.kuperberg_fpt_theorem` |
| Example 17 | `tensor.tex:100` | `CyclicOrientedHeegaardDiagram.kuperbergZ_monoidAlgebra`, `s3CyclicDiagram_kuperbergInvariant_monoidAlgebra`, `rp3CyclicDiagram_kuperbergInvariant_monoidAlgebra`, `rp3CyclicDiagram_kuperbergInvariant_symmGroup3` |
| Lemma 18 (Eqs. (3a)–(3b)) & App. E | `tensor.tex:131`, `app-kuperberg.tex:3` | `OrientedHeegaardDiagram.kuperberg_vertices_and_treewidth`, `CyclicOrientedHeegaardDiagram.treewidth_kuperbergTensorNetwork_le` |
| Theorem 19 | `tensor.tex:213` | `TensorNetwork.contraction_tree_eval` |
| Corollary 20 | `tensor.tex:219` | `CyclicOrientedHeegaardDiagram.kuperberg_contraction_tree` |
| Lemma 21 | `app-retriangulate.tex:6` | `strictAnti_iteratedRadicalSeq`, `tendsto_iteratedRadicalSeq`, `iteratedRadicalSeq_nonneg_and_le`, `iteratedRadicalLimit_four_lt` |
| Lemma 22 | `app-retriangulate.tex:26` | `abs_iteratedRadicalSeq_sub_limit_le_two` |
| Lemma 23 | `app-retriangulate.tex:41` | `retriDominantEigenvalue_charpoly`, `retriTetSeq_add_retriVertSeq_le_two_mul_dominantEigenvalue_pow`, `retriDominantEigenvalue_lt_two_rpow` |
| Lemma 24 | `app-retriangulate.tex:69` | `Triangulation3D.numEdges_eq_numVertices_add_numTetrahedra`, `Triangulation3D.eulerChar_eq_zero` |
| Corollary 25 | `app-retriangulate.tex:78` | `Triangulation3D.sum_valence_eq_six_mul_numTetrahedra` |
| Lemma 26 | `app-retriangulate.tex:87` | `Triangulation3D.sum_sqrt_valence_le` |
| Example 27 | `app-tensor.tex:8` | `crossProductTensor`, `crossProductTensor_apply` |

Remark 16 (`tensor.tex:80`) is a narrative complexity remark noting that Theorem 15 yields linear-time evaluation on bounded-treewidth triangulations while general tensor-network contraction is $\sharp\mathbf{P}$-hard (Equation (2) at `tensor.tex:85` gives the Kuperberg normalization formula formalized in `KuperbergTensor.lean`). Appendix A (`edgeval.tex`) reports empirical `Regina` experiments plotting admissible coloring counts for the Turaev–Viro invariant against edge-valence variance on triangulations of $L(11,1)$ and the Poincaré homology sphere, and contains no mathematical theorem statements.

## Formalization Notes

### Scope and Modeling Conventions

- **Combinatorial 3-manifold and Heegaard-splitting representation:** Closed orientable 3-manifold triangulations (`Triangulation3D`) and Heegaard diagrams (`HeegaardDiagram`, `OrientedHeegaardDiagram`, `CyclicOrientedHeegaardDiagram`) are modeled combinatorially via abstract tetrahedra, orientation-reversing face gluings, edge-fold freedom, and 2-sphere vertex-link Euler characteristics (`link_euler`). In particular, `Triangulation3D.retriangulate` verifies that $\mathcal{T}^\ast$ is a valid closed orientable combinatorial 3-manifold triangulation with 2-sphere vertex links, without formalizing a geometric-realization homeomorphism functor $|\mathcal{T}^\ast| \cong |\mathcal{T}|$. The splitting surface genus is defined as `splittingGenus := numTetrahedra + 1` under the paper's standard single-connected-component convention for closed connected 3-manifolds (matching Remark 4's minimal curve counts for `1 ≤ V` and `1 ≤ n`; on the degenerate empty carrier `Empty`, `numTetrahedra = 0` yields `splittingGenus = 1`).
- **Structural modeling of algorithmic running-time bounds:** Running-time bounds in Theorems 1, 2, 5, 6, 15, 19 and Corollaries 3, 20 ($O(n)$, $O(n \log \log n)$, $O(2^{O(t)} n)$) are modeled structurally rather than via a formal RAM cost model: through explicit output-size bounds (`numVertices_inducedHeegaardDiagram`, `numTetrahedra_retriangulate_le`, `numVertices_retriangulate_le`), the iteration count `numRetriSteps Δ₀ = ⌊log₂ log₂ Δ₀⌋`, and explicit pruned subcubic contraction trees (`TensorNetwork.bottomUpTensor`) certifying bounded tree size, arity $\le 3$, cut congestion, and boundary port rank alongside exact algebraic equality with the tensor-network evaluation and Kuperberg invariant.

### Quantitative Statement Notes and Repairs

During formalization of `arXiv:2512.05779v1`, six minor quantitative discrepancies in intermediate statements or constants were identified; each is accompanied by a public disproof theorem under standard Lean axioms and a sharp repair that preserves all main algorithmic conclusions:

1. **Lemma 21 (`app-retriangulate.tex:12`, `arXiv:2512.05779v1`) — numerical bound on $L$ for $c = 4$:**
   The text writes $L < 6.32$ for $c = 4$, whereas $L = 4 + \frac{1}{2} + \sqrt{4 + \frac{1}{4}} = \frac{9 + \sqrt{17}}{2} \approx 6.56155 > 6.56$. We prove the disproof `Papers.arxiv_2512_05779.not_iteratedRadicalLimit_four_lt` ($\neg\, L(4) < 6.32$) and the sharp bounds `iteratedRadicalLimit_four_lt` ($L(4) < 6.57$) and `iteratedRadicalLimit_four_add_two_lt_nine` ($L(4) + 2 < 9$). Because $L(4) + 2 < 8.57 < 9$, the termination threshold $\le 9$ in Theorem 5 (and Theorem 2) is unaffected.

2. **Lemma 23 (`app-retriangulate.tex:41–63`, `arXiv:2512.05779v1`) and Theorem 5 (`retriangulate.tex:7,188`) — dominant eigenvalue of the size recurrence:**
   The proof of Lemma 23 diagonalizes $\begin{pmatrix} 28+4\sqrt{6} & 16+4\sqrt{6} \\ 1 & 6+\sqrt{6} \end{pmatrix}$ in place of $A = \begin{pmatrix} 28+4\sqrt{6} & 16+4\sqrt{6} \\ 6+\sqrt{6} & 6+\sqrt{6} \end{pmatrix}$, obtaining $\lambda = 30 + 4\sqrt{6} < 2^{5.32}$. We prove both `Papers.arxiv_2512_05779.not_exists_retriTetSeq_le_paperLambda` and the verbatim little-$o$ disproof `Papers.arxiv_2512_05779.not_exists_retriTetSeq_lt_paperLambda_add_isLittleO` (showing $x_n$ grows at least like $(31 + 4\sqrt{6})^n > (30 + 4\sqrt{6})^n$ for $x_0 = y_0 = 1$) and establish the sharp dominant eigenvalue $\lambda_{\max} = \frac{34 + 5\sqrt{6} + \sqrt{1018 + 292\sqrt{6}}}{2} \approx 43.940 < 2^{5.48}$ (`retriDominantEigenvalue_charpoly`, `retriTetSeq_add_retriVertSeq_le_two_mul_dominantEigenvalue_pow`, `retriDominantEigenvalue_lt_two_rpow`). Theorem 5 (`generalalgo_retriangulation`) therefore holds with the explicit size exponent $5.48$ in place of $5.32$, preserving the polylogarithmic $O((n+\mathbf{v})\,\mathrm{poly}(\log_2 \bm{\Delta}))$ bound of Theorem 2 and Corollary 3.

3. **Section 4 spine 2-face parameters (`retriangulate.tex:38,149`, `arXiv:2512.05779v1`):**
   Line 38 requires $(m - 1)(d - 1) < k \le m(d - 1)$ for the triangulated annulus on a $k$-gon spine face ($k > 9$), whereas line 149 sets $m = \lfloor\sqrt{k}\rfloor + 4$ and $d = \lfloor\sqrt{k}\rfloor + 1$, giving $(m - 1)(d - 1) \ge k$ for every $k \ge 1$ (`Papers.arxiv_2512_05779.not_annulus_lower_bound_of_sqrt_add_four`). Setting $m_F = \lceil k / \lfloor\sqrt{k}\rfloor \rceil$ (`spineRingCount`) for $k > 9$ satisfies both $(m_F - 1)(d_F - 1) < k \le m_F(d_F - 1)$ (`annulus_bounds_of_gt_nine`) and $m_F \le \lfloor\sqrt{k}\rfloor + 2 \le \lfloor\sqrt{k}\rfloor + 4$ (`spineRingCount_le_paperRingParam`), preserving Proposition 7, Lemmas 9–10, and Lemmas 13–14 verbatim.

4. **Proof of Lemma 9 (`retriangulate.tex:86`, `arXiv:2512.05779v1`) — valence of boundary spine edges $\{u_i, u_{i+1}\}$:**
   Line 86 asserts $\mathrm{val}(\{u_i, u_{i+1}\}) \le 3$ by counting one tetrahedron per incident spine 2-face across at most three 2-faces. Because each of the three incident 2-faces has tetrahedra on both sides, every boundary spine edge has exact valence $6$ (`Papers.arxiv_2512_05779.Triangulation3D.valence_bdryOuter_eq_six`, witnessed concretely by `not_oneTetTriangulation_bdryOuter_valence_le_three`). Since $6 \le 9$, Lemma 9 (`maxValence_retriangulate_le`) holds without modification.

5. **Theorem 6 (`retriangulate.tex:14,182`, `arXiv:2512.05779v1`) — additive constant in one-step treewidth bound:**
   Theorem 6 states $\mathrm{tw}(\Gamma(\mathcal{T}^\ast)) \le 36 \cdot \mathbf{tw}$, whereas its proof (`retriangulate.tex:182`) invokes Lemma 10 (`retriangulate.tex:93`), which proves $\mathrm{tw}(\Gamma(\mathcal{T}^\ast)) < 36 \cdot (\mathbf{tw} + 1)$ (i.e., $\le 36 \cdot \mathbf{tw} + 35$). For the unconditional spine retriangulation `Triangulation3D.retriangulate` applied to the 1-tetrahedron triangulation of $S^3$ ($\mathbf{tw} = 0$), we obtain $\mathrm{tw}(\Gamma(\mathcal{T}^\ast)) \ge 1 > 36 \cdot 0$ (`Papers.arxiv_2512_05779.not_oneTetTriangulation_retriangulate_treewidth_le_36_mul`); when $\mathbf{tw} = 0$ the early-exit branch of `retriStep` is triggered because $\Delta(\mathcal{T}) \le 6 \le 9$ (`Triangulation3D.maxValence_le_six_of_treewidth_eq_zero`), while for $\Delta(\mathcal{T}) > 9$ Lemma 10 supplies `< 36 * (B.treewidth + 1)` rather than `≤ 36 * B.treewidth`. Note that the proof of Theorem 5 (`retriangulate.tex:188`) already uses Lemma 10's bound `< 36^r \cdot (\mathbf{tw} + 1)`. We prove Theorem 6 (`itestep_retriangulation`) with Lemma 10's `< 36 * (B.treewidth + 1)` bound.

6. **Lemma 18 (`tensor.tex:150`, Eq. (3b), and `app-kuperberg.tex:15`, `arXiv:2512.05779v1`) — additive $+1$ in Kuperberg treewidth bound:**
   Doubling bags of size $\mathrm{tw}(\vec{\mathcal{D}}) + 1$ produces bags of size $2(\mathrm{tw}(\vec{\mathcal{D}}) + 1)$, hence treewidth at most $2\,\mathrm{tw}(\vec{\mathcal{D}}) + 1$ rather than $2\,\mathrm{tw}(\vec{\mathcal{D}})$. On the standard genus-1 Heegaard diagram of $S^3$ ($1$ crossing, $\mathrm{tw}(\vec{\mathcal{D}}) = 0$), the Kuperberg graph has a single edge between its multiplication and comultiplication coupons, so $\mathrm{tw}(G_{\mathcal{K}}^\ast) = 1 > 2 \cdot 0$ (`Papers.arxiv_2512_05779.not_s3GenusOneDiagram_kuperberg_treewidth_le_two_mul`). We prove the sharp bound $\mathrm{tw}(G_{\mathcal{K}}) \le 2\,\mathrm{tw}(\vec{\mathcal{D}}) + 1$ (`OrientedHeegaardDiagram.kuperberg_vertices_and_treewidth`), and all downstream FPT bounds in Corollary 20 and Theorem 15 hold unchanged.
