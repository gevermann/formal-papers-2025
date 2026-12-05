# Illumination of $n$ Nonoverlapping Circular Discs' Boundaries (`arXiv:2503.20440`)

This directory contains a complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of the
mathematical definitions, lemmas, theorems, corollary, geometric remarks, and illumination
algorithm from Phapaengmuang Sukkasem, Supanut Chaidee, and Watit Khokthong, *"An Algorithm for
Illuminating $n$ Nonoverlapping Circular Discs' Boundaries on the Plane with Application to Tree
Stem Illumination Problem"* (`arXiv:2503.20440`), proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *An Algorithm for Illuminating $n$ Nonoverlapping Circular Discs' Boundaries on the Plane with Application to Tree Stem Illumination Problem*
- **Author(s)**: Phapaengmuang Sukkasem, Supanut Chaidee, Watit Khokthong
- **Copyright**: Copyright © 2025 Phapaengmuang Sukkasem, Supanut Chaidee, Watit Khokthong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.20440 (`arXiv:2503.20440`); DOI: https://doi.org/10.2306/scienceasia1513-1874.2025.s018
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

This formalization builds directly on canonical geometric and polyhedral carriers from `Mathlib`
and `CslibFrontier`:

- `Mathlib.Geometry.Euclidean.Sphere.Basic` (`EuclideanGeometry.Sphere`) and
  `Mathlib.Geometry.Euclidean.Sphere.Power` (`EuclideanGeometry.Sphere.power`, aliased by
  `laguerreDistance`).
- `Mathlib.Geometry.Polygon.Basic` (`Polygon`, `Polygon.HasNondegenerateVertices`).
- `CslibFrontier.Foundations.Geometry.Polyhedra.Polytope` (`Cslib.Polyhedra.IsHPolytope`,
  `Cslib.Polyhedra.IsPolytope`, `Cslib.Polyhedra.isHPolytope_iff_isVPolytope`,
  `Cslib.Polyhedra.IsPolytope.inter`, `Cslib.Polyhedra.vertexCentroid`,
  `Cslib.Polyhedra.vertexCentroid_mem`).

## Module Structure

All declarations live inside `namespace Papers.arxiv_2503_20440` and are re-exported by
`Papers/arxiv_2503_20440.lean`:

- `Papers/arxiv_2503_20440/Defs.lean`: Euclidean plane `Plane`, `CircularDisc`, `Nonoverlapping`,
  `Illuminates`, `IlluminatesAmong`, `tangentLine`, `outerHalfPlane`, `segmentIntersectionPoint`,
  `slab` (Definition 1), `slabMiddleLine`, `objectiveArc`, `feasibleRegion` (Definition 2),
  `laguerreDistance`, `laguerreVoronoiCell`, `closedLaguerreVoronoiCell`, `voronoiCell`, and
  `laguerreLift`.
- `Papers/arxiv_2503_20440/SlabIllumination.lean`: 2D determinant/Cramer utilities, **Lemma 1**
  (outer half-plane illumination), antipodal obstruction and 3-point boundary illumination,
  **Lemma 2** (slab illumination), objective-arc angle characterization, **Theorem 1** (feasible
  region illuminates all objective arcs), radical-center interiority, equal-radius Voronoi
  observation, and 3D paraboloid lifting duality.
- `Papers/arxiv_2503_20440/HalfPlaneDuality.lean`: planar H-polytope duality between active
  facets and extreme points, recession-ray criteria, and lower bounds on active facet count.
- `Papers/arxiv_2503_20440/FeasiblePolygon.lean`: 6-half-plane representation of `feasibleRegion`,
  parallelogram intersection of two slabs, **Lemma 3** (`IsHPolytope` / `IsPolytope` / compactness),
  Farkas-duality proof excluding triangular feasible regions, and the $4 \le n \le 6$ extreme-point
  and cyclic `Polygon Plane n` bounds of **Theorem 2**.
- `Papers/arxiv_2503_20440/ShapeWitnesses.lean`: explicit 4-, 5-, and 6-gon realizations
  completing **Theorem 2** (`feasibleRegion_shape_range`), plus the external-tangency degeneracy
  witness `exists_externally_tangent_singleton_feasibleRegion`.
- `Papers/arxiv_2503_20440/Algorithm.lean`: `DiscTriple`, `interFeasibleRegion`, **Corollary 1**
  (polytope closure and objective-arc illumination on overlapping feasible regions), **Algorithm 1**
  (terminating greedy merging and vertex-centroid selection with soundness and strict compression),
  and the 4-disc overlapping-region witness `exists_overlapping_feasibleRegions_compressed`.

## Formalized Results Map

Every compiled mathematical definition, lemma, theorem, corollary, remark, and algorithm in
`main.tex` (lines 1–525, up to `\end{document}`) is formalized 1:1:

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2503_20440` |
| :--- | :--- |
| Single-point antipodal bound & 3-point illumination (`main.tex:162, 219, 297, 435`) | `not_illuminates_antipodal`, `exists_three_points_illuminate_boundary` |
| Laguerre power distance, Laguerre Voronoi diagram, 3D lifting (`main.tex:164-170`) | `laguerreDistance`, `laguerreVoronoiCell`, `closedLaguerreVoronoiCell_eq_voronoiCell_of_const_radius`, `laguerreLift`, `laguerreLift_lowerHull_iff` |
| **Lemma 1** (`\Llabel{illuminate}`, `main.tex:184-190`) | `illuminates_of_mem_outerHalfPlane`, `illuminates_iff_mem_outerHalfPlane` |
| **Definition 1** (Slab, `main.tex:204-205`) | `slab`, `mem_slab_iff`, `mem_slab_inner_iff`, `convex_slab`, `isClosed_slab` |
| **Lemma 2** (`\Llabel{slabillumination}`, `main.tex:209-215`) | `slab_illuminates_intersectionPoints`, `mem_slab_iff_illuminates_intersectionPoints` |
| Objective arc (`main.tex:219`) | `objectiveArc`, `angle_segmentIntersectionPoints_lt_pi`, `mem_objectiveArc_iff_angle_add` |
| Parallelogram intersection of two slabs (`main.tex:224`) | `slab_inter_slab_eq_parallelogram`, `slab_inter_slab_isPolytope` |
| **Definition 2** (Feasible region, `main.tex:233-234`) | `feasibleRegion`, `convex_feasibleRegion`, `isClosed_feasibleRegion` |
| **Lemma 3** (`\Llabel{feasibleconvex}`, `main.tex:236-242`) | `feasibleRegion_isHPolytope`, `feasibleRegion_isPolytope`, `feasibleRegion_isCompact` |
| **Theorem 1** (`\Tlabel{feasible}`, `main.tex:244-250`) | `feasibleRegion_illuminates_objectiveArc_left`, `feasibleRegion_illuminates_all_objectiveArcs` |
| **Theorem 2** (4-gon to 6-gon shape range, `main.tex:257-271`) | `feasibleRegion_four_le_ncard_extremePoints_le_six`, `feasibleRegion_exists_polygon_four_to_six`, `exists_feasibleRegion_quadrilateral`, `exists_feasibleRegion_pentagon`, `exists_feasibleRegion_hexagon`, `feasibleRegion_shape_range` |
| Equal-radius Voronoi remark (`main.tex:283`) | `voronoiBisector_eq_slabMiddleLine`, `voronoiVertex_mem_feasibleRegion`, `radicalCenter_mem_interior_feasibleRegion` |
| **Corollary 1** (Overlapping feasible regions, `main.tex:287-295`) | `interFeasibleRegion_isPolytope`, `iInter_feasibleRegion_illuminates_all_objectiveArcs`, `interFeasibleRegion_illuminates_all_objectiveArcs`, `vertexCentroid_interFeasibleRegion_illuminates` |
| **Algorithm 1** (Greedy merging & centroids, `main.tex:299-317`) | `DiscTriple`, `greedyMergeGroups`, `algorithm1Regions`, `algorithm1Points`, `algorithm1Regions_isPolytope_and_nonempty`, `algorithm1_soundness`, `algorithm1Points_length_le_card`, `algorithm1Points_length_lt_card_of_overlap`, `exists_overlapping_feasibleRegions_compressed` |

## Formalization Notes

- **Strict disjointness of closed discs in Theorem 2 (`main.tex:257-271`, `arXiv:2503.20440`)**:
  The paper refers to *nonoverlapping circular discs* without explicitly distinguishing disjoint
  open discs ($r_i + r_j \le \mathrm{dist}(c_i, c_j)$) from strictly disjoint closed discs
  ($r_i + r_j < \mathrm{dist}(c_i, c_j)$). If external tangency is allowed, the 4-gon to 6-gon
  claim of Theorem 2 does not hold: `Papers.arxiv_2503_20440.exists_externally_tangent_singleton_feasibleRegion`
  constructs three non-collinear discs on the 3-4-5 right triangle $(0,0)$, $(16,0)$, $(0,12)$
  with radii $(4, 12, 8)$ whose open discs are pairwise disjoint, yet whose feasible region
  collapses to the singleton $\{(4, 4)\}$ (1 extreme point). Formalizing `Nonoverlapping` as
  `Disjoint C₁.closedDisc C₂.closedDisc` (equivalently `C₁.radius + C₂.radius < dist C₁.center C₂.center`)
  together with non-collinear centers (`AffineIndependent ℝ ![C₁.center, C₂.center, C₃.center]`,
  as noted at `main.tex:270`) makes all lemmas, theorems, and corollaries hold unconditionally.
- **Terminating fallback in Algorithm 1 (`main.tex:311-313`, `arXiv:2503.20440`)**:
  In Algorithm 1, Steps 7–9 pick a largest candidate neighborhood group $P_i \in P$ and remove its
  members from $F$ when their intersection $J$ is nonempty, without writing an explicit fallback
  branch when $J = \emptyset$. In `Algorithm.lean`, `chooseLargestFeasibleGroup` selects a
  maximum-cardinality nonempty subset `G ⊆ F` whose intersection `interFeasibleRegion G` is
  nonempty (which is always inhabited by every singleton `{T}` via `radicalCenter_mem_interior_feasibleRegion`).
  This guarantees strict cardinality decrease, provable termination, full objective-arc coverage
  (`algorithm1_soundness`), and strict compression (`|R| < |F|`) whenever two feasible regions
  overlap (`algorithm1Points_length_lt_card_of_overlap`).
- **Non-theorem prose sections (`main.tex:319-525`)**: The informal $O(n \log n)$ complexity
  discussion (`main.tex:319`), Section 4's empirical GeoGebra and terrestrial laser scanning (TLS)
  forestry experiments (`main.tex:321-450`), and Section 5's conclusions (`main.tex:451-525`) do
  not state additional formal mathematical theorems beyond the geometric results formalized above.
