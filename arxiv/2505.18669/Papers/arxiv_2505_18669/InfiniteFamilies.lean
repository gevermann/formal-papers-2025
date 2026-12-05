module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoffer Tarmet, "The Optimal Ratio of a
   Generalized Chaos Game in Regular Polytopes", arXiv:2505.18669,
   https://arxiv.org/abs/2505.18669. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_18669.InfiniteFamilies.Helpers
public import Papers.arxiv_2505_18669.InfiniteFamilies.Polygons
public import Papers.arxiv_2505_18669.InfiniteFamilies.Simplices
public import Papers.arxiv_2505_18669.InfiniteFamilies.Cubes
public import Papers.arxiv_2505_18669.InfiniteFamilies.Orthoplexes

/-!
# Infinite Families of Regular Polytopes and Tables 1–4 Optimal GCG Ratios

Umbrella module re-exporting all infinite-family regular polytope modules for `arXiv:2505.18669`:
shared flag-transitivity helpers (`InfiniteFamilies.Helpers`), regular $k$-gons for $k \ge 3$ and
Table 1 (`InfiniteFamilies.Polygons`), regular $n$-simplices for $n \ge 1$ and Tables 2–4
(`InfiniteFamilies.Simplices`), regular $n$-cubes for $n \ge 1$ and Tables 2–4
(`InfiniteFamilies.Cubes`), and regular $n$-orthoplexes for $n \ge 1$ and Tables 2–4
(`InfiniteFamilies.Orthoplexes`).

## Main declarations

- **Regular $k$-gons ($k \ge 3$)**: `regularPolygonHull`, `isRegularPolytope_regularPolygonHull`,
  `edgeLength_regularPolygonHull`, `isOptimalRatio_regularPolygonHull`, `isOptimalRatio_triangle`,
  `isOptimalRatio_square`, `isOptimalRatio_pentagon`, `isOptimalRatio_hexagon`.
- **Regular $n$-simplices ($n \ge 1$)**: `regularSimplexVertex`, `regularSimplexHull`,
  `isRegularPolytope_regularSimplexHull`, `edgeLength_regularSimplexHull`,
  `deltaParallel_regularSimplexHull`, `isOptimalRatio_regularSimplexHull`,
  `isOptimalRatio_tetrahedron`, `isOptimalRatio_fiveCell`, `isOptimalRatio_fiveSimplex`.
- **Regular $n$-cubes ($n \ge 1$)**: `symmUnitCube_eq_euclideanBox`,
  `extremePoints_symmUnitCube`, `isRegularPolytope_symmUnitCube`, `isEdge_symmUnitCube_iff`,
  `edgeLength_symmUnitCube`, `deltaParallel_symmUnitCube`, `isOptimalRatio_symmUnitCube`,
  `isOptimalRatio_cube`, `isOptimalRatio_eightCell`, `isOptimalRatio_fiveCube`.
- **Regular $n$-orthoplexes ($n \ge 1$)**: `euclideanUnitCrosspolytope_subset_closedBall`,
  `isFullDimensional_euclideanUnitCrosspolytope`, `isRegularPolytope_euclideanUnitCrosspolytope`,
  `isPolytope_euclideanUnitCrosspolytope`, `euclideanUnitCrosspolytope_eq_convexHull`,
  `extremePoints_euclideanUnitCrosspolytope`, `isEdge_euclideanUnitCrosspolytope_one_iff`,
  `isEdge_euclideanUnitCrosspolytope_iff`, `edgeLength_euclideanUnitCrosspolytope_one`,
  `deltaParallel_euclideanUnitCrosspolytope_one`, `edgeLength_euclideanUnitCrosspolytope`,
  `deltaParallel_euclideanUnitCrosspolytope`, `isOptimalRatio_euclideanUnitCrosspolytope`,
  `isOptimalRatio_octahedron`, `isOptimalRatio_sixteenCell`, `isOptimalRatio_fiveOrthoplex`.

## Source correspondence

Corresponds to `main.tex`, Section 5 (Tables 1–4).
-/

@[expose] public section
