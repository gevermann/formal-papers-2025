module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanpeng Gong, Yida He, Yue Mei, Xiaoying
   Zhuang, Fei Qin, Timon Rabczuk, "Physics-Informed Kolmogorov-Arnold Networks for
   multi-material elasticity problems in electronic packaging", arXiv:2508.16999,
   https://arxiv.org/abs/2508.16999v1, DOI: https://doi.org/10.1016/j.apm.2026.116793. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Shared Carriers for Multi-Material Elasticity and Planar Mesh Quadrature (`arXiv:2508.16999`)

Core carrier definitions shared across the formalization of Yanpeng Gong, Yida He, Yue Mei,
Xiaoying Zhuang, Fei Qin, and Timon Rabczuk, *Physics-Informed Kolmogorov-Arnold Networks for
multi-material elasticity problems in electronic packaging* (`arXiv:2508.16999`,
*Applied Mathematical Modelling* **156** (2026), 116793):

- `Papers.arxiv_2508_16999.IsotropicModuli`: isotropic linear-elastic material parameters
  `(E, ν)` (Young's modulus and Poisson's ratio).
- `Papers.arxiv_2508_16999.PlanarTriangle`: ordered three-vertex planar triangle in
  `EuclideanSpace ℝ (Fin 2)`.
-/

@[expose] public section

namespace Papers.arxiv_2508_16999

/-- Isotropic linear elastic material moduli consisting of Young's modulus `E` and Poisson's
ratio `ν`. -/
@[ext]
structure IsotropicModuli where
  /-- Young's modulus $E$. -/
  youngModulus : ℝ
  /-- Poisson's ratio $\nu$. -/
  poissonRatio : ℝ

/-- A planar triangle in `EuclideanSpace ℝ (Fin 2)` specified by its three ordered vertices. -/
@[ext]
structure PlanarTriangle where
  /-- First vertex of the triangle. -/
  v0 : EuclideanSpace ℝ (Fin 2)
  /-- Second vertex of the triangle. -/
  v1 : EuclideanSpace ℝ (Fin 2)
  /-- Third vertex of the triangle. -/
  v2 : EuclideanSpace ℝ (Fin 2)

end Papers.arxiv_2508_16999
