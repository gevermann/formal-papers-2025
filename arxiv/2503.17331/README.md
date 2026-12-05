# A Topological Data Analysis Framework for Quantifying Necrosis in Glioblastomas (`arXiv:2503.17331v1`)

Lean 4 formalization of the mathematical definitions, stability theorems, and lacunarity index
analysis from Francisco Téllez and Enrique Torres-Giese, *A Topological Data Analysis Framework for
Quantifying Necrosis in Glioblastomas* (`arXiv:2503.17331v1`, 21 March 2025).

## Source & Attribution

- **Title**: *A Topological Data Analysis Framework for Quantifying Necrosis in Glioblastomas*
- **Author(s)**: Francisco Tellez, Enrique Torres-Giese
- **Copyright**: Copyright © 2025 Francisco Tellez, Enrique Torres-Giese (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.17331 (`arXiv:2503.17331v1`); arXiv math.AT
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

All formalized definitions and theorems are proved in Lean under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Formalized**: All mathematical definitions, propositions, and structural index properties in
  **Section 2** (*The interior function*) and **Section 3** (*Indices for measuring the shape of
  necrosis*), including:
  - Semialgebraic Alexander duality in $\mathbb{R}^n$ ($n \ge 1$), extended persistence diagram
    bottleneck stability, persistence landscape supremum-norm stability (Bubenik Theorem 13 and
    Proposition 5), and the exact degree-$(n - 1)$ continuous sublevel-set barcode of
    $h_v(x) = -\mathrm{dist}(v, x)$ on compact semialgebraic sets in $\mathbb{R}^n$ (in
    `PaperLib.AlgebraicTopology.Duality.SemialgebraicAlexander`,
    `PaperLib.AlgebraicTopology.PersistentHomology.LandscapeBottleneckStability`, and
    `PaperLib.AlgebraicTopology.PersistentHomology.NegDistSublevel`).
  - The continuous negative-distance sublevel-set filtration $h_v(x) = -\mathrm{dist}(v, x)$ on
    the geometric realization $|M| \subseteq \mathbb{R}^n$ ($n \ge 1$) of a finite simplicial
    complex, the Interior Function Transform $\mathrm{IFT} : \mathbb{R}^n \to \mathcal{D}$
    (Definition 2.1) with verified degree-$(n - 1)$ extended barcode, and its $1$-Lipschitz
    stability and continuity (Proposition 2.2).
  - Persistence landscapes, $p$-norms, $\infty$-norm, and landscape distances (Bubenik
    Definitions 2.3–2.4), the Interior Function $I_M(x) = 2\|\lambda^x\|_\infty$ (Definition 2.5),
    its longest-bar identity (Bubenik Proposition 5), the Alexander-duality identity
    $I_M(x) = \mathrm{dist}(x, \mathbb{R}^n \setminus |M|)$, its $2$-Lipschitz stability and
    continuity (Proposition 2.6, plus the sharp $1$-Lipschitz bound), and its Example 2.7
    properties (nonnegativity, positivity precisely on $\mathrm{int}(|M|)$, vanishing outside
    $\mathrm{int}(|M|)$ and inside necrotic holes, subcomplex monotonicity $I_S \le I_K$, compact
    support, and unconditional Lebesgue integrability over all of $\mathbb{R}^n$ as well as
    $[-1, 1]^n$).
  - Subcomplex lacunarity $\omega(K, S)$ over $\mathbb{R}^n$ (Definition 3.1), primary indices
    $\eta = \omega(K, N)$ and $\tau = \omega(K, E)$, secondary indices $\sigma = \tau - \eta$ and
    $\rho = (\tau + \eta) / 2$, primary index diagram vector $(\tau, \eta)$ (Definition 3.2),
    unconditional range bounds $\omega(K, S) \in [0, 1]$, $(\tau, \eta) \in [0, 1]^2$,
    $\sigma \in [-1, 1]$, and $\rho \in [0, 1]$ for all finite subcomplexes $S, E, N \le K$, and
    concrete geometric simplicial-complex witnesses in $\mathbb{R}^2$ covering Examples 2.7 and
    3.3–3.4.
- **Not formalized (empirical sections)**: **Section 4** (*Primary index based clustering
  analysis*) and **Section 5** (*Remarks*) present computational experiments ($K$-means clustering
  and Silhouette scores on 1,065 TCGA-GBM MRI slices and 2D trapezoidal-rule runtime timings)
  rather than formal mathematical theorems.

## Module Overview

| Paper Section | Lean Module | Key Declarations |
| --- | --- | --- |
| Background (Alexander duality for compact semialgebraic sets in $\mathbb{R}^n$) | `PaperLib/AlgebraicTopology/Duality/SemialgebraicAlexander.lean` | `isSemialgebraic_preimage_toLp_simplicialComplex_space`, `isCompact_simplicialComplex_space`, `semialgebraicAlexanderDualityIso`, `semialgebraicAlexanderDualityIso_naturality` |
| Background (extended diagrams, landscapes, and continuous sublevel stability) | `PaperLib/AlgebraicTopology/PersistentHomology/LandscapeBottleneckStability.lean` | `ExtendedBottleneckDiagram`, `BottleneckDiagram`, `supNorm_landscape_sub_le_bottleneckDist`, `two_mul_supNorm_landscape_eq_longest_bar`, `HasExtendedBarcode`, `negDistSublevelHomology`, `realInterleavingDist_negDistSublevelHomology_le` |
| Background (exact degree-$(n-1)$ barcode of $-d(v, \cdot)$ sublevel sets) | `PaperLib/AlgebraicTopology/PersistentHomology/NegDistSublevel.lean` | `negDistSublevelDiagram`, `hasExtendedBarcode_negDistSublevelDiagram`, `toPersistenceDiagram_negDistSublevelDiagram`, `two_mul_supNorm_landscape_negDistSublevelDiagram`, `extendedDiagramBottleneckDist_negDistSublevelDiagram_le` |
| Section 2 (Definitions 2.1, 2.3–2.5; Propositions 2.2, 2.6; Example 2.7) | `Papers/arxiv_2503_17331/InteriorFunction.lean` | `negDistFun`, `interiorSublevelHomology`, `interiorFunctionTransform`, `interiorFunctionFiniteTransform`, `hasExtendedBarcode_interiorFunctionTransform`, `lipschitzWith_interiorFunctionTransform`, `continuous_interiorFunctionTransform`, `diagramPersistenceLandscape`, `diagramLandscapeLpNorm`, `diagramLandscapeSupNorm`, `interiorFunction`, `interiorFunction_eq_longest_bar`, `interiorFunction_eq_infDist_compl`, `lipschitzWith_interiorFunction`, `continuous_interiorFunction`, `interiorFunction_mono`, `integrable_interiorFunction`, `integral_interiorFunction_pos_iff_nonempty_interior` |
| Section 3 (Definitions 3.1–3.2; unconditional range theorems on $\mathbb{R}^n$) | `Papers/arxiv_2503_17331/LacunarityIndices.lean` | `subcomplexLacunarity`, `subcomplexLacunarity_mem_Icc`, `necroticLacunarity`, `tumourMassLacunarity`, `lacunarityDisorder`, `lacunarityPolarity`, `primaryIndexVector`, `primaryIndexVector_mem_unitSquare`, `lacunarityDisorder_mem_Icc`, `lacunarityPolarity_mem_Icc` |
| Section 3 (constructive $\mathbb{R}^2$ simplicial complexes & interiors) | `Papers/arxiv_2503_17331/GeometricComplexes.lean` | `mkPt2`, `ptA`, `ptB`, `ptC`, `singleVertexComplex2`, `pathComplex2`, `filledTriangleComplex2`, `interior_singleVertexComplex2_space`, `interior_pathComplex2_space`, `mkPt2_zero_third_mem_interior_filledTriangleComplex2_space`, `integral_infDist_filledTriangleComplex2_space_compl_pos` |
| Sections 2–3 (concrete $\mathbb{R}^2$ witnesses & Example 3.3 note) | `Papers/arxiv_2503_17331/Examples.lean` | `interiorFunction_filledTriangleComplex2_pos_at_center`, `integral_interiorFunction_filledTriangleComplex2_pos`, `interiorFunction_pathComplex2_eq_zero`, `subcomplexLacunarity_filledTriangle_self`, `example3_3_disorder_outside_unit_interval`, `example3_3_disorder_outside_unit_interval_path` |
| Umbrella export | `Papers/arxiv_2503_17331.lean` | Re-exports all four `Papers/arxiv_2503_17331/*.lean` modules |

## Formalization Notes

### Metric, homology coefficient, and complex-type specializations in Section 2

- **Source location**: Section 2, Definition 2.1, Proposition 2.2, Definition 2.5, Proposition 2.6,
  and Example 2.7 (`MAIN.tex`, Section 2 in `arXiv:2503.17331v1`).
- **Euclidean metric specialization**: While Definition 2.1, Definition 2.5, and Propositions 2.2
  and 2.6 are stated in the manuscript for an arbitrary metric $d : \mathbb{R}^n \times \mathbb{R}^n
  \to \mathbb{R}$, the formalization in `Papers/arxiv_2503_17331/InteriorFunction.lean` specializes
  $d$ to the standard Euclidean metric `dist` on `EuclideanSpace ℝ (Fin n)`. In Proposition 2.6,
  the formalization also resolves minor notational slips in the manuscript (which refers to
  Definition 2.5 as "Definition 2.4", writes "interior surface" / $IS$ for $I$, and writes
  $2\|v_1 - v_2\|_\infty$ in place of $2d(v_1, v_2)$) by proving the $2$-Lipschitz bound
  `Papers.arxiv_2503_17331.abs_interiorFunction_sub_le` /
  `Papers.arxiv_2503_17331.lipschitzWith_interiorFunction`, continuity
  `Papers.arxiv_2503_17331.continuous_interiorFunction`, and the sharp $1$-Lipschitz bound
  `Papers.arxiv_2503_17331.lipschitzWith_one_interiorFunction` with respect to `dist`.
- **Homology coefficients and ambient dimension**: The manuscript leaves the homology coefficient
  field and the lower bound on $n$ implicit in $\mathcal{D}_{n-1}(h_v)$. The formalization fixes
  singular homology coefficients to $\mathbb{Q}$ and explicitly assumes `1 ≤ n` so that degree
  $n - 1$ is well-defined and semialgebraic Alexander duality applies.
- **Simplicial vs. cubical complexes in Example 2.7**: Example 2.7 illustrates the interior
  function on black-and-white MRI images via cubical complexes embedded in $[-1, 1]^2 \subseteq
  \mathbb{R}^2$. Consistent with Section 2's remark that finite cubical complexes are homotopy
  equivalent to finite simplicial complexes, the formalization models all complexes—including the
  Example 2.7 properties in `Papers/arxiv_2503_17331/InteriorFunction.lean` and the concrete
  $\mathbb{R}^2$ witnesses in `Papers/arxiv_2503_17331/GeometricComplexes.lean` and
  `Papers/arxiv_2503_17331/Examples.lean`—using Mathlib's `Geometry.SimplicialComplex` rather than
  a dedicated cubical complex type.

### Secondary-index interval swap between lacunarity disorder $\sigma$ and polarity $\rho$

- **Source location**: Section 3, Example 3.3 (`MAIN.tex`, line 272; Figures 2–3 and Example 3.4,
  lines 259–294 in `arXiv:2503.17331v1`).
- **Discrepancy**: After defining $\sigma = \tau - \eta$ (lacunarity disorder) and
  $\rho = (\tau + \eta) / 2$ (lacunarity polarity) in Definition 3.2 (`MAIN.tex`, lines 245–250),
  Example 3.3 states: *"all index values fall within the range $[0,1]$, except lacunarity polarity
  which falls within $[-1,1]$."* For $\tau, \eta \in [0, 1]$, their average $\rho = (\tau + \eta)/2$
  always lies in $[0, 1]$, whereas their difference $\sigma = \tau - \eta$ takes values in $[-1, 1]$
  and is negative whenever $\eta > \tau$. Comparing the printed values in Figure 2
  (`ex-3-1-img.png`) against the $(\tau, \eta)$ coordinates plotted in Figure 3
  (`primary_index_example.png`) and the corner descriptions in Example 3.4 (`MAIN.tex`, lines
  287–293) indicates that the empirical plots evaluated $\eta - \tau \in [-1, 1]$ under "Lacunarity
  Polarity" (e.g., `TCGA-06-0171` at $\approx (0.651, 0)$ giving $-0.651$ and `TCGA-06-5417` image
  37 at $\approx (0.003, 0.758)$ giving $0.755$) and $1 - (\tau + \eta)$ under "Lacunarity Disorder"
  (e.g., `TCGA-06-0128` at $\approx (0.028, 0.528)$ giving $0.444$ and `TCGA-19-2624` at
  $\approx (0.007, 0.042)$ giving $0.951$, peaking near $(0, 0)$), rather than the Definition 3.2
  formulas $(\tau + \eta)/2$ and $\tau - \eta$. (Two minor figure typos also appear: the rightmost
  panel of "Tumor Mass Lacunarity" in Figure 2 lists $0.369, 0.179, 0.007$ in descending order
  despite the caption stating ascending order, and `MAIN.tex`, line 289 writes `TCGA-70-6663` where
  the Figure 3 legend reads `TCGA-76-6663`.)
- **Lean witness**: `Papers.arxiv_2503_17331.example3_3_disorder_outside_unit_interval` (and
  `Papers.arxiv_2503_17331.example3_3_disorder_outside_unit_interval_path`) in
  `Papers/arxiv_2503_17331/Examples.lean`. Taking $K = N = \Delta(A, B, C) \subseteq [-1, 1]^2$
  (the filled $2$-simplex on $A = (-1, 0)$, $B = (0, 1)$, $C = (1, 0)$) and $E = \{\{A\}\}$ (or
  the two-edge path $A - B - C$) satisfies $E \le K$, $N \le K$, $E \cup N = K$, and
  $\int_{\mathbb{R}^2} I_K > 0$, while giving $\tau = 0$, $\eta = 1$, $\rho = 1/2 \in [0, 1]$, and
  $\sigma = -1 \notin [0, 1]$.
- **Repaired statement**: Under Definition 3.2 for arbitrary finite subcomplexes $E, N \le K$ in
  $\mathbb{R}^n$ ($n \ge 1$), $\sigma \in [-1, 1]$
  (`Papers.arxiv_2503_17331.lacunarityDisorder_mem_Icc`) and $\rho \in [0, 1]$
  (`Papers.arxiv_2503_17331.lacunarityPolarity_mem_Icc`).
