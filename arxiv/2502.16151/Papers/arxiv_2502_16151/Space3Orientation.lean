module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvester G. A. Borsboom, Hessel B.
   Posthuma, "Global Gauge Symmetries and Spatial Asymptotic Boundary Conditions in Yang-Mills
   Theory", arXiv:2502.16151, https://arxiv.org/abs/2502.16151v4, DOI:
   https://doi.org/10.21468/SciPostPhys.20.6.185. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16151.Defs
public import Mathlib.LinearAlgebra.Orientation

/-!
# Standard Orientation on Spatial `ℝ³`

Lightweight orientation carrier for `Space3 = EuclideanSpace ℝ (Fin 3)`, shared across the
momentum-map, asymptotic boundary-flux, and Coulomb electric-flux modules without importing the
full momentum-map machinery.
-/

public section

noncomputable section

open Module

namespace Papers.arxiv_2502_16151

/-- Standard orientation on `Space3 = EuclideanSpace ℝ (Fin 3)`. -/
def stdSpace3Orientation : Orientation ℝ Space3 (Fin 3) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation

theorem stdSpace3Orientation_def :
    stdSpace3Orientation = (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation := (rfl)

end Papers.arxiv_2502_16151
