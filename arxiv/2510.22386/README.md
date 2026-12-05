# On the complexity of the free space of a translating box in R^3 (`arXiv:2510.22386`)

Complete, `sorry`-free Lean 4 formalization of Gabriel Nivasch's paper (`arXiv:2510.22386`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2510_22386`.

## Source & Attribution

- **Title**: *On the complexity of the free space of a translating box in R^3*
- **Author(s)**: Gabriel Nivasch
- **Copyright**: Copyright © 2025 Gabriel Nivasch (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.22386 (`arXiv:2510.22386`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** None used as theorem hypotheses. Conjecture 2 is stated as the `Prop` definition `Papers.arxiv_2510_22386.FullyParallelFreeSpaceConjecture`.

## Formalized Results

All compiled results in `main.tex` are formalized under `namespace Papers.arxiv_2510_22386` and exported via `Papers/arxiv_2510_22386.lean`:

| Paper Item (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| **Theorem 1** (`\label{thm_rect}`, `main.tex:70, 76–78`): `O(n²)` free-space complexity for translating squares, rectangles, and parallelograms in `ℝ³` | `card_unitSquare_triple_contacts`, `card_unitSquare_freeSpaceComplexity`, `card_parallelogram_freeSpaceComplexity` | `SquareAndPolygon.lean` |
| **Conjecture 2** (`\label{conj_fully_parallel}`, `main.tex:91–93`): `O_B(n²)` free-space complexity for fully-parallel convex polygons | `FullyParallelFreeSpaceConjecture` | `SquareAndPolygon.lean` |
| **Theorem 3** (`\label{thm_fully-parallel_wo_one_case}`, `main.tex:97–99`): `O_B(n²)` triple contacts of a fully-parallel convex polygon not involving three mutually non-parallel edges | `card_fullyParallel_triple_contacts_wo_three_nonparallel_edges_explicit`, `card_fullyParallel_triple_contacts_wo_three_nonparallel_edges` | `SquareAndPolygon.lean` |
| **Theorem 4** (`\label{thm_box_wo_one_case}`, `main.tex:70, 105–107, 344`): `O(n²)` triple contacts of a translating cube, box, or parallelepiped not involving three mutually non-parallel edges | `card_unitCube_triple_contacts_wo_three_nonparallel_edges_explicit`, `card_unitCube_triple_contacts_wo_three_nonparallel_edges`, `card_parallelepiped_triple_contacts_wo_three_nonparallel_edges` | `Cube.lean` |
| **Section 2 preliminaries** (`main.tex:70, 113–136`): Minkowski-sum free space, affine invariance, and vertices-to-complexity reduction | `freeSpace_eq_compl_iUnion_minkowski`, `InGeneralPosition.mapAffine`, `freeSpaceComplexity_mapAffine`, `card_freeSpaceComplexity_le` | `GeometryDefs.lean`, `AffineRobot.lean`, `Complexity.lean` |
| **Remark** (Section 3, `main.tex:146–148`): Probabilistic bipartition averaging bound | `exists_bipartition_ge_half_pairs` | `Envelopes.lean` |
| **Lemma 5** (`\label{lem_seg_noint}`, `main.tex:150–156`): `O(n)` envelope intersections between two pairwise-nonintersecting segment families | `card_envelopeIntersections_two_nonintersecting` | `Envelopes.lean` |
| **Lemma 6** (`\label{lem_seg_one_noint}`, `main.tex:160–181`): `O(n)` envelope intersections when only `S₁` is pairwise-nonintersecting | `card_envelopeIntersections_one_nonintersecting` | `Envelopes.lean` |
| **Lemma 7** (`\label{lem_triangular_vvv}`, `main.tex:187–189`): `O(n²)` triple vertex contacts for a translating triangular robot in `ℝ³` | `card_triangular_triple_vertex_contacts_faces`, `card_triangular_triple_vertex_contacts` | `TriangularVVVMain.lean` |
| **Corollary 8** (`\label{cor_poly_vvv}`, `main.tex:273–279`): `O_B(n²)` triple vertex contacts for a constant-complexity convex polyhedral robot in `ℝ³` | `card_convexPolyhedron_triple_vertex_contacts` | `TriangularVVVMain.lean` |
| **Lemma 9** (`\label{lem_face_contact}`, `main.tex:290–296`): `O_B(n²)` triple contacts involving at least one face contact for squares and fully-parallel polygons | `card_fullyParallel_face_contacts` | `PolygonFace.lean` |
| **Lemma 10** (`\label{lem_parallel_edge_contacts}`, `main.tex:298–304`): `O_B(n²)` triple contacts involving two same or parallel edges of a fully-parallel polygon or unit square | `card_fullyParallel_parallel_edge_contacts`, `card_unitSquare_parallel_edge_contacts` | `PolygonSlide.lean` |
| **Joint non-vacuity witnesses**: unconditional witnesses on a concrete non-degenerate tetrahedron scene, non-square non-centrally-symmetric hexagon, non-isometric affine shear, and intersecting planar segments | `witnessCube_inGeneralPosition`, `witnessSquare_inGeneralPosition`, `witnessHexagon_inGeneralPosition`, `witnessCube_polyhedralTripleGP`, `witnessTri_triangularGP`, `all_headline_theorems_nonvacuous` | `WitnessTet.lean`, `WitnessCubeSingly.lean`, `WitnessCube.lean`, `WitnessHexagon.lean`, `Witnesses.lean` |

## Module Structure

- `Papers/arxiv_2510_22386.lean` — Umbrella module re-exporting all submodules.
- `Papers/arxiv_2510_22386/Envelopes.lean` — Planar nonvertical segments, upper/lower envelopes, Remark (bipartition), Lemmas 5 and 6, and 1D sliding-interval bounds.
- `Papers/arxiv_2510_22386/GeometryDefs.lean` — Core 3D geometry (`Point3`, `det2`, `cross3`, `det3`), obstacle triangles/edges/scenes (`ObstacleScene`, `HasLinearFeatureComplexity`), Lozano-Pérez & Wesley Minkowski-sum identity (`freeSpace_eq_compl_iUnion_minkowski`), and affine push-forwards of obstacle features.
- `Papers/arxiv_2510_22386/Defs.lean` — Polyhedral/triangular/fully-parallel robots, contact specifications, and standing general position (`InGeneralPosition`).
- `Papers/arxiv_2510_22386/SceneGeometry.lean` — Affine push-forwards of obstacle scenes, topological free-space features (`freeSpaceVertices`, `freeSpaceEdges`, `freeSpaceFaces`, `freeSpaceComplexity`), and free-space vertex counting (`card_freeSpaceVertices_le`).
- `Papers/arxiv_2510_22386/PolygonRobots.lean` — Convex geometry of `FullyParallelPolygon`, H-representation, slice-pushing lemmas, `toRobot`, and `unitSquarePolygon` / `unitSquareRobot`.
- `Papers/arxiv_2510_22386/TriangularVVV.lean`, `TriangularVVVCount.lean`, `TriangularVVVMain.lean` — Subtriangle slicing, covering/visibility relations, parametric-plane envelope counting via Lemma 6, affine reduction to horizontal triangles, Lemma 7, and Corollary 8.
- `Papers/arxiv_2510_22386/ComplexityBase.lean`, `Complexity.lean` — Vertices, edges, and faces of the 3D free space and the Section 2 linear-in-triple-contacts complexity reduction.
- `Papers/arxiv_2510_22386/AffineRobot.lean` — Affine invariance of `ConvexPolyhedralRobot`, `InGeneralPosition`, triple contact sets, and `freeSpaceComplexity`.
- `Papers/arxiv_2510_22386/PolygonSlide.lean`, `PolygonFace.lean`, `PolygonEdge.lean`, `SquareAndPolygon.lean` — Universal 1D sliding bounds, Lemma 10, Lemma 9, edge-contact parametric-plane strips, Theorem 3, Conjecture 2, and Theorem 1 (square and parallelogram forms).
- `Papers/arxiv_2510_22386/CubeDefs.lean`, `Cube.lean` — Canonical `unitCubeRobot`, face/edge parametric-plane strips, and Theorem 4 (cube and parallelepiped forms).
- `Papers/arxiv_2510_22386/Tetrahedron.lean`, `WitnessTet.lean`, `WitnessCubeSingly.lean`, `WitnessCube.lean`, `WitnessHexagonBase.lean`, `WitnessHexagon.lean`, `Witnesses.lean` — Concrete polyhedral tetrahedron construction and unconditional non-degenerate joint-hypothesis witnesses for every headline result.

## Formalization Notes

- **Manuscript title vs. arXiv metadata**: The arXiv metadata title (retained in `## Source & Attribution` and `formalization.yaml`) is *"On the complexity of the free space of a translating box in R^3"*, while the compiled LaTeX source (`main.tex`) uses *"On the complexity of the free space of a translating square in $\R^3$"*. Both squares/parallelograms (Theorem 1), fully-parallel convex polygons (Theorem 3 and Conjecture 2), and cubes/boxes/parallelepipeds (Theorem 4) are formalized in full.
- **Standing assumptions made explicit**: In the paper, obstacles are pairwise-disjoint polyhedra of total complexity `n` (vertices, edges, and triangular faces bounded linearly in `n`, `main.tex:53`) in general position (`main.tex:119, 198, 295, 350`). The formalization captures linear feature complexity explicitly via `ObstacleScene.HasLinearFeatureComplexity cE cF` and general position via `InGeneralPosition` (and `TriangularGeneralPosition` / `PolyhedralTripleGeneralPosition` for Section 4), and proves unconditional non-vacuity of all hypotheses on concrete non-degenerate geometric witnesses (`Witnesses.lean`).
- **Source fidelity**: No mathematical errors were found in the compiled claims of `main.tex`. Every asymptotic `O(n)` / `O(n²)` / `O_B(n²)` bound is proved with an explicit constructive constant.
