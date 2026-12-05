# Automatic Ply Partitioning for Laminar Composite Process Planning

Lean 4 formalization of the planar geometry, manufacturing constraint formulations, piecewise-linear
and quadratic optimization models, search termination bounds, and statement repairs from
`arXiv:2502.04586v1`.

## Formalization Notes

The notes below record three mathematical statement discrepancies identified while formalizing
Eric Garner and Amir Mirzendehdel, *"Automatic Ply Partitioning for Laminar Composite Process
Planning"*, `arXiv:2502.04586v1` (`https://arxiv.org/abs/2502.04586`, 2025). Each item cites the
compiled LaTeX source location in `arXiv:2502.04586v1`, summarizes the discrepancy under the
paper's standing assumptions, and points to both a compiling Lean 4 counterexample on canonical
Euclidean carriers and the corresponding sharp amended theorem.

---

### 1. Ply Bundle Size When Per-Bundle Overlap Count Does Not Divide Tolerance Count

- **Source location**: `method.tex`, Section 4.1 ("Overlap stacking"), lines 35–38,
  Equation (3) in `arXiv:2502.04586v1`:
  $$m = \left\lceil \frac{M n}{N} \right\rceil.$$
- **Note**: Given $M$ total plies, a maximum allowed number $N$ of stacked
  overlaps across the full laminate (thickness variation $\delta = N / M$), and at most $n$
  intersecting overlaps permitted within each bundle of $m$ plies, Equation (3) agrees with the
  exact minimum bundle size whenever $n \mid N$ (which holds in all worked examples in Section 5,
  where $n = 2$ and $N$ is even), since $B = N / n \in \mathbb{N}$ implies
  $\lceil M / \lceil M / B \rceil \rceil \le B$ and hence at most $B n = N$ stacked overlaps.
  When $n \nmid N$, however, partitioning $M$ plies into bundles of at most $m = \lceil M n / N \rceil$
  plies requires $\lceil M / m \rceil$ bundles, and $\lceil M / m \rceil \cdot n$ can strictly
  exceed $N$. For $M = 10$ plies, $n = 2$ (the paper's standing bundle-overlap parameter on
  `method.tex:39`), and $N = 5$ ($\delta = 0.5$), Equation (3) yields $m = \lceil 20 / 5 \rceil = 4$,
  which requires at least $\lceil 10 / 4 \rceil = 3$ bundles (for instance of sizes $4$, $4$, and
  $2$). Using alternating perpendicular unit normals $(1, 0)$ and $(0, 1)$ on
  `Polygon.unitSquarePolygon` with parallel seams separated by $3 / 10 \ge w_l = 1 / 10$ inside
  each bundle, every bundle satisfies Equation (1), Equation (4), and zero triple-overlap stacking
  (at most $2$ overlaps anywhere in $\mathbb{R}^2$ per bundle), while two perpendicular overlaps per
  bundle compound across the three bundles to $6 > 5$ overlaps ($\delta = 0.6 > 0.5$) on an interior
  square of positive planar area.
- **Lean counterexample**:
  `Papers.arxiv_2502_04586.paperBundleSize_counterexample_ten_five_two` and
  `Papers.arxiv_2502_04586.ten_ply_bundle_count_ge_three` in
  `Papers/arxiv_2502_04586/SeamGeometry.lean`.
- **Sharp amended theorem**:
  `Papers.arxiv_2502_04586.ceil_div_sharpBundleSize_mul_le`,
  `Papers.arxiv_2502_04586.thicknessVariation_sharpBundleSize_le`,
  `Papers.arxiv_2502_04586.paperBundleSize_eq_sharpBundleSize_of_dvd`, and
  `Papers.arxiv_2502_04586.ceil_div_paperBundleSize_mul_le_of_dvd` in
  `Papers/arxiv_2502_04586/SeamGeometry.lean`, establishing that
  $m = \lceil M / \lfloor N / n \rfloor \rceil$ (`sharpBundleSize M N n`) guarantees
  $\lceil M / m \rceil n \le N$ for all $1 \le n \le N$ and $M \ge 1$, and coincides with
  Equation (3) whenever $n \mid N$.

---

### 2. Non-Parallel Triple-Overlap Inequality Direction and Rhombus Projection Threshold

- **Source location**: `method.tex`, Section 4.1 ("Overlap stacking"), lines 66–83,
  Equations (6)–(7), and Section 4.4 ("Optimization"), line 174, Equation (13)
  in `arXiv:2502.04586v1`:
  $$d_{(ij)k} \le d_{(ij)k}^{\min}, \qquad
    d_{(ij)k}^{\min} = \left|\mathrm{proj}_{k_\perp} \frac{w_l}{\sin(\theta_{ij}/2)}\right| - \frac{w_l}{2}.$$
- **Note**:
  1. *Inequality direction*: As noted in the surrounding prose on `method.tex:54` ("the distance
     between the projection of the $ij$ intersecting area in the direction normal to $k$ must be
     greater than $w_l / 2$"), avoiding triple overlap requires $d_{(ij)k}$ to be bounded *below*,
     not above. Writing $d_{(ij)k} \le d_{(ij)k}^{\min}$ in Equations (6) and (13) accepts
     concurrent seams ($d_{(ij)k} = 0$) where all three open overlap strips intersect in a region
     of positive area inside the ply polygon, and rejects widely separated disjoint strips.
  2. *Minimum-distance formula*: Even after restoring $d_{(ij)k} \ge d_{(ij)k}^{\min}$, Equation (7)
     projects a single full diagonal of length $w_l / \sin(\theta_{ij} / 2)$ onto the unit normal
     $k_\perp$ and subtracts $w_l / 2$, rather than taking the maximum half-diagonal projection
     $\rho_{(ij)k}$ over both diagonals of the $(i, j)$ overlap rhombus and *adding* the half-width
     $w_l / 2$ of strip $k$. On three pairwise non-parallel Pythagorean unit normals
     $n_1 = (3/5, 4/5)$, $n_2 = (-3/5, 4/5)$, and $n_3 = (7/25, 24/25)$ with positive seam offsets
     inside $[-2, 2]^2$ and overlap width $w_l = 1/5$, Equation (7) evaluates to
     $-(1/30) w_l < 0$ on $(12)3$, admits interior open triple overlap at $(0, \frac{3}{5} w_l)$
     while satisfying $(12)3$ and $(23)1$ at $c_3 = -w_l$, and fails permutation $(31)2$
     ($\frac{45}{11} w_l < \frac{9}{2} w_l$) at $c_3 = -\frac{3}{2} w_l$ even though all three
     closed overlap strips are completely disjoint.
- **Lean counterexamples**:
  `Papers.arxiv_2502_04586.reversed_triple_inequality_counterexample` and
  `Papers.arxiv_2502_04586.paperTripleMinDist_counterexamples` in
  `Papers/arxiv_2502_04586/TripleOverlap.lean`.
- **Sharp amended theorems**:
  `Papers.arxiv_2502_04586.isGreatest_abs_inner_rhombus`,
  `Papers.arxiv_2502_04586.openOverlapStrip_triple_inter_eq_empty_iff`,
  `Papers.arxiv_2502_04586.closedOverlapStrip_triple_inter_eq_empty_iff`,
  `Papers.arxiv_2502_04586.repairedTripleMinDist_le_tripleSeamDist_iff_symm`,
  `Papers.arxiv_2502_04586.repairedTripleMinDist_cyclic_231`, and
  `Papers.arxiv_2502_04586.repairedTripleMinDist_cyclic_312` in
  `Papers/arxiv_2502_04586/TripleOverlap.lean`, proving that for pairwise non-parallel unit normals
  and $w_l > 0$, the three open overlap strips have empty triple intersection if and only if
  $$d_{(ij)k} \ge \rho_{(ij)k} + \frac{w_l}{2}, \qquad
    \rho_{(ij)k} = \frac{w_l}{2}\,\frac{|\Delta_{jk}| + |\Delta_{ki}|}{|\Delta_{ij}|},$$
  and that the amended conditions for $(ij)k$, $(jk)i$, and $(ki)j$ are mutually equivalent.

---

### 3. Summand Parenthesization in Rectangular Trim-Loss and Reduced Cost Expressions

- **Source location**: `method.tex`, Section 4.5 ("Cost minimization"), lines 242–256,
  Equations (15) and (16) in `arXiv:2502.04586v1`:
  $$A_{\mathrm{trim}} = \sum_{j=1}^m \sum_{i=1}^{n^j - 1} w_s - (x_{i+1}^j - x_i^j)\,\bar{h}_{sp},$$
  $$C = \Bigl(A_d + \sum_{j=1}^m \sum_{i=1}^{n^j - 1} w_s - (x_{i+1}^j - x_i^j)\,\bar{h}_{sp}\Bigr)
    \cdot (\hat{a}_{\mathrm{mat}} w_s + \hat{b}_{\mathrm{mat}})
    + \hat{c}_{\mathrm{seam}} \sum_{j=1}^m w_s \cdot (n^j - 1) - x_n^j.$$
- **Note**: Under normalized part length $\bar{h}_{sp} = 1$, the rectangular excess
  area $(w_s - (x_{i+1}^j - x_i^j))\,\bar{h}_{sp}$ numerically coincides with
  $w_s - (x_{i+1}^j - x_i^j)\,\bar{h}_{sp}$. For general rectangular sub-ply length
  $\bar{h}_{sp} > 0$, however, omitting parentheses around $w_s - (x_{i+1}^j - x_i^j)$ omits the
  length factor $\bar{h}_{sp}$ on $w_s$ and can evaluate to a negative value on feasible sub-plies
  (for example $w_s = 1$, $w_l = 1/10$, $w_{\min} = 1/5$, $x_0^0 = 0$, $x_1^0 = 3/5$, and
  $\bar{h}_{sp} = 2$ gives $1 - \frac{3}{5}\cdot 2 = -\frac{1}{5} < 0$, whereas the rectangular
  excess area is $(1 - \frac{3}{5})\cdot 2 = \frac{4}{5} > 0$). Similarly, omitting parentheses
  around $w_s (n^j - 1) - x_{n^j}^j$ in Equation (16) leaves $-x_{n^j}^j$ unscaled by
  $\hat{c}_{\mathrm{seam}}$ whenever $\hat{c}_{\mathrm{seam}} \ne 1$ (including the paper's
  benchmark $\hat{c}_{\mathrm{seam}} = 0.01$ in `results.tex:68`).
- **Lean counterexamples**:
  `Papers.arxiv_2502_04586.paperPrintedTrimLoss_neg_counterexample`,
  `Papers.arxiv_2502_04586.paperPrintedReducedCost_discrepancy_cSeam`, and
  `Papers.arxiv_2502_04586.paperPrintedReducedCost_discrepancy_hSp` in
  `Papers/arxiv_2502_04586/CostModel.lean`.
- **Sharp amended theorems**:
  `Papers.arxiv_2502_04586.subPlyOverlapRectArea_add_subPlyTrimWasteRectArea`,
  `Papers.arxiv_2502_04586.rectExcessMaterialArea_eq_sum_of_zero`,
  `Papers.arxiv_2502_04586.paperPrintedTrimLoss_one`,
  `Papers.arxiv_2502_04586.reducedManufacturingCost_eq_affine_of_zero`,
  `Papers.arxiv_2502_04586.reducedManufacturingCost_le_iff_neg_sum_le`,
  `Papers.arxiv_2502_04586.reducedManufacturingCost_eq_quadratic`,
  `Papers.arxiv_2502_04586.strictConvexOn_reducedManufacturingCost`, and
  `Papers.arxiv_2502_04586.existsUnique_isLeast_reducedManufacturingCost_Icc` in
  `Papers/arxiv_2502_04586/CostModel.lean`.

## Source & Attribution

- **Title**: *Automatic Ply Partitioning for Laminar Composite Process Planning*
- **Author(s)**: Eric Garner, Amir Mirzendehdel
- **Copyright**: Copyright © 2025 Eric Garner, Amir Mirzendehdel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.04586 (`arXiv:2502.04586v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers.arxiv_2502_04586` are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no custom axioms or external axiomatized theorems.

- **Formalized mathematical content**:
  - Section 4 (`method.tex`, Equations (1)–(16) and Algorithm 1): planar orthonormal ply frames,
    parametric and standard-form straight seam lines, symmetric overlap strips, sub-ply spool-width
    bounds, laminate thickness variation and ply-bundle sizing, parallel seam separation and
    single-orientation staggering, Cramér two-seam intersections, affine three-seam distance
    evaluation and exact overlap-rhombus support thresholds, transverse stay-out zone projections
    and polygonal hull interval characterizations, convex (`[0, π]`) and reflex (`(π, 2π)`) vertex
    cones for small and flimsy sub-ply avoidance on `Polygon (EuclideanSpace ℝ (Fin 2)) n`,
    telescoping strip-coverage objectives, compactness and finite convex-polyhedral LP branch
    decomposition of the multi-ply seam optimization problem (over placed cut seams `x j i.succ`
    with orientation-invariant parallel/antiparallel separation, unified bundle triple-overlap
    soundness, and a concrete four-ply multi-orientation reflex/convex witness), sequential
    seam-insertion termination bounds, and linear/quadratic manufacturing cost models.
  - Section 5 (`results.tex`, analytical results in Sections 5.2, 5.3, and 5.5): planar Lebesgue
    area $w_l^2 / |\det(n_1, n_2)|$ of intersecting overlap strips and its minimization by
    perpendicular fiber orientations, exactness of beam search relative to exhaustive breadth-first
    search whenever beam width dominates frontier cardinality (including width $10{,}000$), and
    strict quadratic convexity and unique compact attainment of the manufacturing cost in the spool
    width $w_s \in [w_s^{\min}, w_s^{\max}]$.
- **Empirical / numerical material outside formal theorem scope**:
  - Python `NumPy`/`SciPy` (`SLSQP`) runtime benchmarks and CAD mesh case studies on airplane wing
    and armored vehicle panels (Sections 5.1, 5.2, 5.4, and 5.5 plots), and the empirical finding
    over $100{,}000$ synthetic random trials that width-$1$ greedy search matched width-$10{,}000$
    beam search (Section 5.3, `results.tex:40–42`).
- **Statement discrepancies**: Three compiled-source statement discrepancies in `arXiv:2502.04586v1`
  (Equation (3) when $n \nmid N$, Equations (6)–(7) and (13) for non-parallel triple-overlap
  separation, and summand parenthesization in Equations (15)–(16)) are documented with compiling
  counterexamples and sharp amended theorems in `## Formalization Notes`.

## Module Structure

| Module | Compiled source coverage (`arXiv:2502.04586v1`) | Key Lean declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2502_04586/SeamGeometry.lean` | `method.tex` §4, §4.1 (Eqs. (1)–(4)); `results.tex` §5.2 | `perpVec`, `seamLineParametric`, `seamLineConst`, `stdLine`, `seamLineParametric_eq_stdLine`, `closedOverlapStrip`, `openOverlapStrip`, `subPlySlab`, `subPlySlab_union_adjacent`, `subPlyWidth`, `subPlyWidth_le_iff`, `thicknessVariation`, `paperBundleSize`, `sharpBundleSize`, `ceil_div_sharpBundleSize_mul_le`, `paperBundleSize_counterexample_ten_five_two`, `disjoint_openOverlapStrip_iff`, `staggeredSeamOffset`, `measureReal_closedOverlapStrip_inter`, `measureReal_closedOverlapStrip_inter_eq_sq_iff` |
| `Papers/arxiv_2502_04586/TripleOverlap.lean` | `method.tex` §4.1, §4.4 (Eqs. (5)–(7), Eq. (13) line 174) | `seamIntersection`, `mem_stdLine_inter_iff`, `signedTripleEval_eq_linear_comb`, `tripleSeamDist`, `rhombusProjHalfWidth`, `isGreatest_abs_inner_rhombus`, `repairedTripleMinDist`, `openOverlapStrip_triple_inter_eq_empty_iff`, `closedOverlapStrip_triple_inter_eq_empty_iff`, `repairedTripleMinDist_cyclic_231`, `repairedTripleMinDist_cyclic_312`, `paperTripleMinDist`, `reversed_triple_inequality_counterexample`, `paperTripleMinDist_counterexamples` |
| `Papers/arxiv_2502_04586/Constraints.lean` | `method.tex` §4.2, §4.3 (Eqs. (8)–(11)) | `stayOutProj`, `disjoint_seamLine_iff_notMem_stayOutProj`, `stayOutProj_eq_Icc_sInf_sSup`, `polyMinOffset`, `polyMaxOffset`, `stayOutProj_hull_eq_Icc`, `notMem_stayOutProj_hull_iff`, `vertexInteriorAngle`, `smallSubPlyVertices`, `flimsySubPlyVertices`, `disjoint_smallSubPlyVertices_flimsySubPlyVertices`, `inner_vertexInEdge_mul_inner_vertexOutEdge_pos`, `SatisfiesPlyQuality`, `smallSubPlyVertices_and_flimsySubPlyVertices_dartPolygon_nonempty` |
| `Papers/arxiv_2502_04586/Optimization.lean` | `method.tex` §4.4 (Eqs. (12)–(13), Alg. 1); `results.tex` §5.3 | `stripCoverageObjective`, `endpointCoverageObjective`, `stripCoverageObjective_eq_endpointCoverageObjective`, `IsFeasibleSeamDesign`, `IsFeasibleSeamDesign.openOverlapStrip_any_triple_eq_empty`, `IsPolyhedralStayOutFeasible`, `SeamBranchChoice`, `branchSubdomain`, `convex_branchSubdomain`, `iUnion_branchSubdomain_eq_polyhedralFeasibleSet`, `isCompact_polyhedralFeasibleSet`, `exists_branch_isLeast_endpointCoverageObjective`, `alg1_termination_bound_ply`, `beamFrontier_beamPrune_eq_exhaustiveFrontier`, `witness_stayOut_straddled_and_poly_covered`, `isFeasibleSeamDesign_fourPlyDartWitness`, `fourPlyDartWitness_global_attainment` |
| `Papers/arxiv_2502_04586/CostModel.lean` | `method.tex` §4.5 (Eqs. (14)–(16)); `results.tex` §5.5 | `manufacturingCost`, `materialUnitCost`, `subPlyOverlapRectArea_add_subPlyTrimWasteRectArea`, `rectExcessMaterialArea`, `rectExcessMaterialArea_eq_sum_of_zero`, `paperPrintedTrimLoss_neg_counterexample`, `seamCostSurrogate`, `reducedManufacturingCost`, `reducedManufacturingCost_le_iff_neg_sum_le`, `reducedManufacturingCost_eq_quadratic`, `strictConvexOn_reducedManufacturingCost`, `existsUnique_isLeast_reducedManufacturingCost_Icc` |
| `Papers/arxiv_2502_04586.lean` | Paper umbrella re-exporting all modules | `Papers.arxiv_2502_04586` |
