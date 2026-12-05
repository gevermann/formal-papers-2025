module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosper Rosaire Mama Assandje, Joseph
   Dongho, Thomas Bouetou Bouetou, "Riemannian curvature of gaussian distribution in dual
   coordinate system", arXiv:2507.08141v1, https://arxiv.org/abs/2507.08141. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_08141/README.md.
-/

public import Papers.arxiv_2507_08141.Basic
public import Papers.arxiv_2507_08141.Metric
public import Papers.arxiv_2507_08141.Torsion
public import Papers.arxiv_2507_08141.Curvature

/-!
# Riemannian Curvature of the Gaussian Distribution in the Dual Coordinate System

Umbrella module re-exporting the Lean 4 formalization of `arXiv:2507.08141v1`, *Riemannian
curvature of gaussian distribution in dual coordinate system*, by Prosper Rosaire Mama Assandje,
Joseph Dongho, and Thomas Bouetou Bouetou (`CC0-1.0`).

## Submodules

- `Papers.arxiv_2507_08141.Basic`: natural `(μ, σ)` and dual `(ξ₁, ξ₂) = (μ, μ² + σ²)` smooth
  coordinate charts on the univariate Gaussian family (`ProbabilityTheory.gaussianReal` /
  `ProbabilityTheory.gaussianPDFReal`), Jacobian `J_M` (`det J_M = 2 σ`) and inverse `J_M⁻¹`,
  quadratic polynomial tangent representation (`Polynomial.degreeLE ℝ 2`), score expectations,
  corrected dual score basis, and refutation `not_literal_dualScoreBasis` of the untransposed
  formula in `Manuscript.tex` lines 468--475.
- `Papers.arxiv_2507_08141.Metric`: centered Gaussian moments up to order `4`, natural Fisher
  information matrix `diag(1 / σ², 2 / σ²)`, dual Fisher metric pullback (Theorem 2), explicit dual
  Fisher matrix `G_d`, determinant `1 / (2 σ⁶)`, inverse `G_d⁻¹` (Theorem 3), positive
  definiteness, and smooth `Bundle.ContMDiffRiemannianMetric` / `TauCeti.RiemannianIsometry`
  realizations.
- `Papers.arxiv_2507_08141.Torsion`: natural and dual `α = 1` Christoffel symbols, symmetry of
  mixed second partial derivatives of the dual log-likelihood, incomplete tensorial contraction
  `paperTensorialChristoffelSum`, genuine `CovariantDerivative` statistical connections
  `dualMixtureConnection` (`∇^{(-1)}`) and `dualAlphaOneConnection` (`∇^{(1)}`) on `dualDomain`,
  identical vanishing of torsion (`dualAlphaOneConnection.torsion = 0`), non-metricity witness
  (`cubicForm ≠ 0`), and refutations `not_literal_theorem4_dualTorsion_nonzero` and
  `not_literal_theorem4_dualAlphaOneConnection_torsion_nonzero` of Theorem 4.
- `Papers.arxiv_2507_08141.Curvature`: dually flat vanishing curvature and scalar curvature of
  `dualAlphaOneConnection` (`R^{(1)} = 0`, `𝒦^{(1)} = 0`), Levi-Civita connection
  `dualLeviCivitaConnection` (`∇^{(0)}`) with exact Christoffel symbols, all `16` covariant Riemann
  curvature components (`± 1 / (4 σ⁶)` and `0`), constant scalar curvature `-1` and normalized
  Gaussian/scalar curvature `𝒦^{(0)} = -1 / 2`, and compiled refutations of the literal curvature
  formulas printed in `Manuscript.tex` lines 992--1007.

See `Papers/arxiv_2507_08141/README.md` (`## Formalization Notes`) for full source
correspondence and mathematical audit notes.
-/

namespace Papers.arxiv_2507_08141

end Papers.arxiv_2507_08141
