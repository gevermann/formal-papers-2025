# VoroLight (`arXiv:2512.12984v2`)

Lean 4 formalization of the mathematical foundations, three-stage geometric pipeline, loss functions, and analytic implicit benchmarks of *VoroLight* (`arXiv:2512.12984v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *VoroLight: Learning Voronoi Surface Meshes via Sphere Intersection*
- **Author(s)**: Jiayin Lu, Ying Jiang, Yumeng He, Yin Yang, Chenfanfu Jiang
- **Copyright**: Copyright © 2026 Jiayin Lu, Ying Jiang, Yumeng He, Yin Yang, Chenfanfu Jiang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.12984 (`arXiv:2512.12984v2`); arXiv cs.CG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical constructions, loss formulations, differentiability and exact-reconstruction theorems, iterative Voronoi filtering guarantees, continuous Lloyd CVT descent theorems, and analytic implicit shape models from Sections 1–5 and Appendices A–C of `arXiv:2512.12984v2`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without external axioms or conjectures. Empirical GPU training benchmarks, timing comparisons, and 3D-printed physical fabrication experiments (Sections 4.2–4.3, Section 5, and Appendix D tables) are outside formal proof scope.

## Module Map

| Source Section | Lean Module | Mathematical Content |
|:--- |:--- |:--- |
| Stage I & Appendix B (`sec/3_method.tex`, `sec/X_suppl_method.tex`) | `Papers.arxiv_2512_12984.VoronoiSurface` | Uniform voxel spacing $h_0 = L_{\max}/n_{\mathrm{init}}$, Gaussian-smoothed unit normal $\bm{n}(\bm{x}) = \bm{g}/(\|\bm{g}\| + \varepsilon)$ and $\varepsilon \to 0^+$ limit, inward boundary reflection $\bm{g}_{\mathrm{in}} = \bm{g}_{\mathrm{ext}} - 2\delta \bm{n}$, closed-form 3D Voronoi vertex $\bm{v}_c = \frac{1}{2}A^{-1}\bm{b}$, $C^\infty$ smoothness and implicit differentiation on $\{\det A \neq 0\}$, bipartite Voronoi interface extraction, $\ell_\infty$ remeshing trigger, and 2D/3D generic degree vs. cospherical degeneracy |
| Stage II (`sec/3_method.tex`) | `Papers.arxiv_2512_12984.SphereRefinement` | Symmetric face intersection points $\bm{p}_f^{(1,2)} = \bm{c}_f \pm \delta_f \bm{n}_f$, power-distance intersection and exclusion losses ($\mathcal{L}_{\mathrm{int}}, \mathcal{L}_{\mathrm{excl}}, \mathcal{L}_{\mathrm{sphere}}$), exact Voronoi face and Delaunay pair reconstruction when $\mathcal{L}_{\mathrm{sphere}} = 0$, $n$-gon coplanarity rigidity vs. non-coplanar infeasibility, and universal exact three-sphere radical-line solvability on triangle faces |
| Stage III & Appendix B (`sec/3_method.tex`, `sec/X_suppl_method.tex`) | `Papers.arxiv_2512_12984.VolumetricMeshing` | Tight mesh bounding box $[\bm{m}_{\min}, \bm{m}_{\max}]$ and $3\times$ candidate over-sampling schedule, finite iterative Voronoi boundary-violation filtering (`maxInnerFilterIters = 50`), exact Stage II Voronoi surface preservation under interface-safe interior generator insertion, and volumetric CVT energy with continuous Lloyd descent and stationarity |
| Losses & Appendix A (`sec/3_method.tex`, `sec/X_suppl_losses.tex`) | `Papers.arxiv_2512_12984.LossFormulations` | Shape losses ($\mathcal{L}_d$, bidirectional Chamfer $\mathcal{L}_{\mathrm{pc}}$, silhouette MSE, front-facing normal loss, SmoothL1 shading loss), surface regularizers ($\mathcal{L}_{\mathrm{normal}}, \mathcal{L}_{\mathrm{area}}, \mathcal{L}_{\mathrm{circ}}, \mathcal{L}_{\mathrm{centroid}}, \mathcal{L}_{\mathrm{lap}}$), sharp isoperimetric bound $(1 - \pi/(3\sqrt{3}))^2$ on triangle circularity loss, discrete harmonic rigidity on connected meshes, and Stage I–III loss compositions |
| Analytic Implicit Shapes & End-to-End Witness (`sec/4_experiments.tex`, `sec/3_method.tex`) | `Papers.arxiv_2512_12984.ImplicitShapesAndWitnesses` | Taubin heart smoothness, reflection symmetries, and sublevel/zero-level compactness in $\overline{B}(0, \sqrt{6})$; cube–sphere cavity SDF CSG equivalence, $1$-Lipschitz eikonal bound, and interior phase thresholds; and a joint non-degenerate 3D regular tetrahedral pipeline witness across Stages I–III |
| Umbrella Export | `Papers.arxiv_2512_12984` | Public re-export of all five *VoroLight* formalization modules |

Reusable Euclidean geometry infrastructure developed alongside this formalization resides in `PaperLib.Geometry.RadicalLine` (radical planes, radical center, radical line, and three-sphere intersection classification) and `PaperLib.Geometry.VoronoiVertex` (general-dimension Voronoi vertex linear system, $C^\infty$ smoothness, bipartite Voronoi interface safety, and finite boundary-violation filtering).
