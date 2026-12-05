module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Marazzato, Shankar Venkataramani,
   "Computation of stresses in jammed packings modeled with Tresca friction", arXiv:2510.13021,
   https://arxiv.org/abs/2510.13021. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_13021.StressReconstruction

/-!
# $\mathbb{RT}_0$ Edge-Flux Isomorphisms and Boundary Traction Lifting on Polygonal Cells

This module constructs the canonical edge-flux linear isomorphisms for the conforming local
Raviart–Thomas space $\mathfrak{V} := \mathbb{RT}_0(\mathcal{M}_c)^2$ and its homogeneous
subspace $\mathfrak{V}_0$ from Section 3.1 of Frédéric Marazzato and Shankar Venkataramani,
*Computation of stresses in jammed packings modeled with Tresca friction* (`arXiv:2510.13021`),
in Lean with standard axioms:

1. Explicit triangle Raviart–Thomas basis element `fanTriangleRT0OfFluxes` realizing prescribed
   outer boundary traction `h_i` and radial fluxes `Φ_left`, `Φ_right`.
2. Linear isomorphism `cellRT0EdgeFluxEquiv` between `CellRT0Space hpoly hxc` and
   `(Fin n → ℝ²) × (Fin n → ℝ²)`, proving `finrank ℝ (CellRT0Space hpoly hxc) = 4 * n`.
3. Homogeneous radial-flux isomorphism `cellRT0ZeroFluxEquiv` for `CellRT0ZeroSpace hpoly hxc`,
   proving `finrank ℝ (CellRT0ZeroSpace hpoly hxc) = 2 * n`.
4. Unconditional boundary traction lifting `cellRT0DirichletSet_nonempty` showing $\mathfrak{V}_D$
   is nonempty for arbitrary boundary data `bdryData : Fin n → ℝ²`.

## Main declarations

* `Papers.arxiv_2510_13021.fanTriangleRT0OfFluxes`,
  `Papers.arxiv_2510_13021.cellRT0EdgeFluxEquiv`,
  `Papers.arxiv_2510_13021.finrank_cellRT0Space`,
  `Papers.arxiv_2510_13021.cellRT0ZeroFluxEquiv`,
  `Papers.arxiv_2510_13021.finrank_cellRT0ZeroSpace`,
  `Papers.arxiv_2510_13021.cellRT0DirichletSet_nonempty`.

## Source correspondence

* `arxiv.tex`, Section 3.1 (`\label{sec:reconstruction}`, lines
  536–542) and Proposition 8 lifting (`\label{th:recon}`, lines 589–590 and 641–647).

## Formalization Notes

See `README.md#formalization-notes` for Proposition 8. Note that
`dim \mathfrak{V} = 4n` (2n boundary tractions + 2n radial fluxes) and `dim \mathfrak{V}_0 = 2n`
for every convex $n$-gon, rather than $6n - 2n$ and $2n$ over $6n$ dofs before accounting for
normal-trace continuity.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2510_13021

open EuclideanGeometry FiniteElement MeasureTheory Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

section CellRT0EdgeFluxes

variable {n : ℕ}

/-- Exact triangle Raviart–Thomas basis element on `fanCellTriangle hpoly hxc i` realizing
prescribed outer boundary normal trace `h_i`, right radial flux `Φ_{i+1}`, and left radial flux
`Φ_i`. -/
def fanTriangleRT0OfFluxes {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (i : Fin n)
    (h_i Φ_left Φ_right : EuclideanSpace ℝ (Fin 2)) : LocalMatrixRT0 2 :=
  let T := fanCellTriangle hpoly hxc i
  let vol := T.volume
  let xT := simplexBarycenter T
  let F0 := poly.edgeLength i • h_i.ofLp
  let F1 := Φ_right.ofLp
  let F2 := -Φ_left.ofLp
  { constPart := Matrix.of fun r c ↦ (2 * vol)⁻¹ *
      (F0 r * (xT.ofLp c - xc.ofLp c) +
       F1 r * (xT.ofLp c - (poly i).ofLp c) +
       F2 r * (xT.ofLp c - (poly (finRotate n i)).ofLp c))
    linearCoeff := (2 * vol)⁻¹ • (F0 + F1 + F2) }

private lemma areaForm_rvec_eq_two_mul_volume
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (i : Fin n) :
    stdPlaneOrientation.areaForm (poly i - xc) (poly (finRotate n i) - xc) =
      2 * (fanCellTriangle hpoly hxc i).volume := by
  rw [fanCellTriangle_volume]; ring

private lemma fanTriangleRT0OfFluxes_eval
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (i : Fin n)
    (h_i Φ_left Φ_right x : EuclideanSpace ℝ (Fin 2)) :
    (fanTriangleRT0OfFluxes hpoly hxc i h_i Φ_left Φ_right).eval
        (simplexBarycenter (fanCellTriangle hpoly hxc i)) x =
      Matrix.of fun r c ↦ (2 * (fanCellTriangle hpoly hxc i).volume)⁻¹ *
        ((poly.edgeLength i * (h_i.ofLp r)) * (x.ofLp c - xc.ofLp c) +
         (Φ_right.ofLp r) * (x.ofLp c - (poly i).ofLp c) +
         (-Φ_left.ofLp r) * (x.ofLp c - (poly (finRotate n i)).ofLp c)) := by
  ext r c
  simp only [fanTriangleRT0OfFluxes, LocalMatrixRT0.eval_apply, Matrix.of_apply, Pi.smul_apply,
    Pi.add_apply, Pi.neg_apply, smul_eq_mul]
  ring

private lemma normalTrace_fanTriangleRT0OfFluxes_split
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (i : Fin n)
    (h_i Φ_left Φ_right m ν : EuclideanSpace ℝ (Fin 2)) (r : Fin 2) :
    (∑ c : Fin 2, (2 * (fanCellTriangle hpoly hxc i).volume)⁻¹ *
        ((poly.edgeLength i * h_i.ofLp r) * (m.ofLp c - xc.ofLp c) +
         Φ_right.ofLp r * (m.ofLp c - (poly i).ofLp c) +
         -Φ_left.ofLp r * (m.ofLp c - (poly (finRotate n i)).ofLp c)) * ν.ofLp c) =
      (2 * (fanCellTriangle hpoly hxc i).volume)⁻¹ *
        ((poly.edgeLength i * h_i.ofLp r) * (∑ c : Fin 2, (m.ofLp c - xc.ofLp c) * ν.ofLp c) +
         Φ_right.ofLp r * (∑ c : Fin 2, (m.ofLp c - (poly i).ofLp c) * ν.ofLp c) +
         -Φ_left.ofLp r *
           (∑ c : Fin 2, (m.ofLp c - (poly (finRotate n i)).ofLp c) * ν.ofLp c)) := by
  have hadd1 : ∀ (f g h : Fin 2 → ℝ),
      (∑ c : Fin 2, (f c + g c + h c)) = (∑ c : Fin 2, f c) + (∑ c : Fin 2, g c) +
        (∑ c : Fin 2, h c) := fun f g h ↦ by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hpt : ∀ c : Fin 2,
      (2 * (fanCellTriangle hpoly hxc i).volume)⁻¹ *
          ((poly.edgeLength i * h_i.ofLp r) * (m.ofLp c - xc.ofLp c) +
           Φ_right.ofLp r * (m.ofLp c - (poly i).ofLp c) +
           -Φ_left.ofLp r * (m.ofLp c - (poly (finRotate n i)).ofLp c)) * ν.ofLp c =
      (2 * (fanCellTriangle hpoly hxc i).volume)⁻¹ *
        ((poly.edgeLength i * h_i.ofLp r) * ((m.ofLp c - xc.ofLp c) * ν.ofLp c)) +
      (2 * (fanCellTriangle hpoly hxc i).volume)⁻¹ *
        (Φ_right.ofLp r * ((m.ofLp c - (poly i).ofLp c) * ν.ofLp c)) +
      (2 * (fanCellTriangle hpoly hxc i).volume)⁻¹ *
        (-Φ_left.ofLp r * ((m.ofLp c - (poly (finRotate n i)).ofLp c) * ν.ofLp c)) :=
    fun c ↦ by ring
  simp_rw [hpt, hadd1, ← Finset.mul_sum]
  ring

private lemma normalTrace_fanTriangleRT0OfFluxes_outer
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (i : Fin n)
    (h_i Φ_left Φ_right : EuclideanSpace ℝ (Fin 2)) :
    (fanTriangleRT0OfFluxes hpoly hxc i h_i Φ_left Φ_right).normalTrace
        (simplexBarycenter (fanCellTriangle hpoly hxc i))
        (cellSideMidpoint poly i) (cellSideOutwardNormal poly i) = h_i.ofLp := by
  let T := fanCellTriangle hpoly hxc i
  let m := cellSideMidpoint poly i
  let ν := cellSideOutwardNormal poly i
  have hlen : 0 < poly.edgeLength i :=
    (poly.edgeLength_pos_iff i).mpr (hpoly.isWeaklyPosConvex.hasNondegenerateEdges i)
  have hvol : 0 < T.volume := fanCellTriangle_volume_pos hpoly hxc i
  have hm_eq : m = (2⁻¹ : ℝ) • poly i + (2⁻¹ : ℝ) • poly (finRotate n i) := by
    change cellSideMidpoint poly i = _
    rw [cellSideMidpoint_def, midpoint_eq_smul_add, smul_add]; simp [invOf_eq_inv]
  have hm_orth1 : ∑ c : Fin 2, (m.ofLp c - (poly i).ofLp c) * ν.ofLp c = 0 := by
    have hsp : m - poly i = (2⁻¹ : ℝ) • poly.edgeVec i := by
      rw [hm_eq, Polygon.edgeVec_def, vsub_eq_sub]; module
    have hin : ⟪m - poly i, ν⟫_ℝ = 0 := by
      rw [hsp, real_inner_smul_left, inner_edgeVec_cellSideOutwardNormal, mul_zero]
    simpa [PiLp.inner_apply, mul_comm] using hin
  have hm_orth2 : ∑ c : Fin 2, (m.ofLp c - (poly (finRotate n i)).ofLp c) * ν.ofLp c = 0 := by
    have hsp : m - poly (finRotate n i) = (-(2⁻¹ : ℝ)) • poly.edgeVec i := by
      rw [hm_eq, Polygon.edgeVec_def, vsub_eq_sub]; module
    have hin : ⟪m - poly (finRotate n i), ν⟫_ℝ = 0 := by
      rw [hsp, real_inner_smul_left, inner_edgeVec_cellSideOutwardNormal, mul_zero]
    simpa [PiLp.inner_apply, mul_comm] using hin
  have hm_xc : ∑ c : Fin 2, (m.ofLp c - xc.ofLp c) * ν.ofLp c =
      (poly.edgeLength i)⁻¹ * (2 * T.volume) := by
    have hsp : m - xc = (2⁻¹ : ℝ) • (poly i - xc) + (2⁻¹ : ℝ) • (poly (finRotate n i) - xc) := by
      rw [hm_eq]; module
    have hin : ⟪m - xc, ν⟫_ℝ = (poly.edgeLength i)⁻¹ * (2 * T.volume) := by
      rw [inner_cellSideOutwardNormal_eq_areaForm, Polygon.edgeVec_def, vsub_eq_sub]
      have hev : poly (finRotate n i) - poly i = (poly (finRotate n i) - xc) - (poly i - xc) :=
        (sub_sub_sub_cancel_right _ _ _).symm
      rw [hev, hsp, map_sub, LinearMap.sub_apply, map_add, map_add, map_smul, map_smul,
        map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        stdPlaneOrientation.areaForm_apply_self, stdPlaneOrientation.areaForm_apply_self,
        stdPlaneOrientation.areaForm_swap (poly (finRotate n i) - xc) (poly i - xc),
        areaForm_rvec_eq_two_mul_volume hpoly hxc i]
      ring
    simpa [PiLp.inner_apply, mul_comm] using hin
  rw [← LocalMatrixRT0.eval_mulVec_eq_normalTrace, fanTriangleRT0OfFluxes_eval]
  ext r
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [normalTrace_fanTriangleRT0OfFluxes_split hpoly hxc i h_i Φ_left Φ_right m ν r,
    hm_xc, hm_orth1, hm_orth2, mul_zero, mul_zero, add_zero, add_zero]
  dsimp only [T] at hvol ⊢
  field_simp [hlen.ne', hvol.ne']

private lemma normalTrace_fanTriangleRT0OfFluxes_right
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (i : Fin n)
    (h_i Φ_left Φ_right : EuclideanSpace ℝ (Fin 2)) :
    (fanTriangleRT0OfFluxes hpoly hxc i h_i Φ_left Φ_right).normalTrace
        (simplexBarycenter (fanCellTriangle hpoly hxc i))
        (midpoint ℝ xc (poly (finRotate n i)))
        (radialEdgeUnitNormal poly xc (finRotate n i)) =
      ‖poly (finRotate n i) - xc‖⁻¹ • Φ_right.ofLp := by
  let T := fanCellTriangle hpoly hxc i
  let j := finRotate n i
  let m := midpoint ℝ xc (poly j)
  let ν := radialEdgeUnitNormal poly xc j
  have hr_ne : poly j - xc ≠ 0 := poly_sub_xc_ne_zero hpoly hxc j
  have hnr : 0 < ‖poly j - xc‖ := norm_pos_iff.mpr hr_ne
  have hvol : 0 < T.volume := fanCellTriangle_volume_pos hpoly hxc i
  have hm_eq : m = (2⁻¹ : ℝ) • xc + (2⁻¹ : ℝ) • poly j := by
    change midpoint ℝ xc (poly j) = _
    rw [midpoint_eq_smul_add, smul_add]; simp [invOf_eq_inv]
  have h_orth_xc : ∑ c : Fin 2, (m.ofLp c - xc.ofLp c) * ν.ofLp c = 0 := by
    have hsp : m - xc = (2⁻¹ : ℝ) • (poly j - xc) := by rw [hm_eq]; module
    have hin : ⟪m - xc, ν⟫_ℝ = 0 := by
      change ⟪m - xc, radialEdgeUnitNormal poly xc j⟫_ℝ = 0
      rw [hsp, real_inner_smul_left, radialEdgeUnitNormal_def, real_inner_smul_right,
        real_inner_comm, stdPlaneOrientation.inner_rightAngleRotation_left,
        stdPlaneOrientation.areaForm_apply_self, mul_zero, mul_zero]
    simpa [PiLp.inner_apply, mul_comm] using hin
  have h_orth_j : ∑ c : Fin 2, (m.ofLp c - (poly j).ofLp c) * ν.ofLp c = 0 := by
    have hsp : m - poly j = (-(2⁻¹ : ℝ)) • (poly j - xc) := by rw [hm_eq]; module
    have hin : ⟪m - poly j, ν⟫_ℝ = 0 := by
      change ⟪m - poly j, radialEdgeUnitNormal poly xc j⟫_ℝ = 0
      rw [hsp, real_inner_smul_left, radialEdgeUnitNormal_def, real_inner_smul_right,
        real_inner_comm, stdPlaneOrientation.inner_rightAngleRotation_left,
        stdPlaneOrientation.areaForm_apply_self, mul_zero, mul_zero]
    simpa [PiLp.inner_apply, mul_comm] using hin
  have h_vi : ∑ c : Fin 2, (m.ofLp c - (poly i).ofLp c) * ν.ofLp c =
      ‖poly j - xc‖⁻¹ * (2 * T.volume) := by
    have hsp : m - poly i = (2⁻¹ : ℝ) • (poly j - xc) - (poly i - xc) := by
      rw [hm_eq]; module
    have hin : ⟪m - poly i, ν⟫_ℝ = ‖poly j - xc‖⁻¹ * (2 * T.volume) := by
      change ⟪m - poly i, radialEdgeUnitNormal poly xc j⟫_ℝ = _
      rw [hsp, radialEdgeUnitNormal_def, real_inner_smul_right, real_inner_comm,
        stdPlaneOrientation.inner_rightAngleRotation_left, map_sub, map_smul,
        stdPlaneOrientation.areaForm_apply_self, smul_zero, zero_sub,
        stdPlaneOrientation.areaForm_swap (poly j - xc) (poly i - xc), neg_neg,
        areaForm_rvec_eq_two_mul_volume hpoly hxc i]
    simpa [PiLp.inner_apply, mul_comm] using hin
  rw [← LocalMatrixRT0.eval_mulVec_eq_normalTrace, fanTriangleRT0OfFluxes_eval]
  ext r
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  rw [normalTrace_fanTriangleRT0OfFluxes_split hpoly hxc i h_i Φ_left Φ_right m ν r,
    h_orth_xc, h_vi, h_orth_j, mul_zero, zero_add, mul_zero, add_zero]
  change (2 * T.volume)⁻¹ * (Φ_right.ofLp r * (‖poly j - xc‖⁻¹ * (2 * T.volume))) =
    ‖poly j - xc‖⁻¹ * Φ_right.ofLp r
  field_simp [hnr.ne', hvol.ne']

private lemma normalTrace_fanTriangleRT0OfFluxes_left
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (i : Fin n)
    (h_i Φ_left Φ_right : EuclideanSpace ℝ (Fin 2)) :
    (fanTriangleRT0OfFluxes hpoly hxc i h_i Φ_left Φ_right).normalTrace
        (simplexBarycenter (fanCellTriangle hpoly hxc i))
        (midpoint ℝ xc (poly i)) (radialEdgeUnitNormal poly xc i) =
      ‖poly i - xc‖⁻¹ • Φ_left.ofLp := by
  let T := fanCellTriangle hpoly hxc i
  let m := midpoint ℝ xc (poly i)
  let ν := radialEdgeUnitNormal poly xc i
  have hr_ne : poly i - xc ≠ 0 := poly_sub_xc_ne_zero hpoly hxc i
  have hnr : 0 < ‖poly i - xc‖ := norm_pos_iff.mpr hr_ne
  have hvol : 0 < T.volume := fanCellTriangle_volume_pos hpoly hxc i
  have hm_eq : m = (2⁻¹ : ℝ) • xc + (2⁻¹ : ℝ) • poly i := by
    change midpoint ℝ xc (poly i) = _
    rw [midpoint_eq_smul_add, smul_add]; simp [invOf_eq_inv]
  have h_orth_xc : ∑ c : Fin 2, (m.ofLp c - xc.ofLp c) * ν.ofLp c = 0 := by
    have hsp : m - xc = (2⁻¹ : ℝ) • (poly i - xc) := by rw [hm_eq]; module
    have hin : ⟪m - xc, ν⟫_ℝ = 0 := by
      change ⟪m - xc, radialEdgeUnitNormal poly xc i⟫_ℝ = 0
      rw [hsp, real_inner_smul_left, radialEdgeUnitNormal_def, real_inner_smul_right,
        real_inner_comm, stdPlaneOrientation.inner_rightAngleRotation_left,
        stdPlaneOrientation.areaForm_apply_self, mul_zero, mul_zero]
    simpa [PiLp.inner_apply, mul_comm] using hin
  have h_orth_i : ∑ c : Fin 2, (m.ofLp c - (poly i).ofLp c) * ν.ofLp c = 0 := by
    have hsp : m - poly i = (-(2⁻¹ : ℝ)) • (poly i - xc) := by rw [hm_eq]; module
    have hin : ⟪m - poly i, ν⟫_ℝ = 0 := by
      change ⟪m - poly i, radialEdgeUnitNormal poly xc i⟫_ℝ = 0
      rw [hsp, real_inner_smul_left, radialEdgeUnitNormal_def, real_inner_smul_right,
        real_inner_comm, stdPlaneOrientation.inner_rightAngleRotation_left,
        stdPlaneOrientation.areaForm_apply_self, mul_zero, mul_zero]
    simpa [PiLp.inner_apply, mul_comm] using hin
  have h_vj : ∑ c : Fin 2, (m.ofLp c - (poly (finRotate n i)).ofLp c) * ν.ofLp c =
      -(‖poly i - xc‖⁻¹ * (2 * T.volume)) := by
    have hsp : m - poly (finRotate n i) =
        (2⁻¹ : ℝ) • (poly i - xc) - (poly (finRotate n i) - xc) := by
      rw [hm_eq]; module
    have hin : ⟪m - poly (finRotate n i), ν⟫_ℝ = -(‖poly i - xc‖⁻¹ * (2 * T.volume)) := by
      change ⟪m - poly (finRotate n i), radialEdgeUnitNormal poly xc i⟫_ℝ = _
      rw [hsp, radialEdgeUnitNormal_def, real_inner_smul_right, real_inner_comm,
        stdPlaneOrientation.inner_rightAngleRotation_left, map_sub, map_smul,
        stdPlaneOrientation.areaForm_apply_self, smul_zero, zero_sub,
        areaForm_rvec_eq_two_mul_volume hpoly hxc i]
      ring
    simpa [PiLp.inner_apply, mul_comm] using hin
  rw [← LocalMatrixRT0.eval_mulVec_eq_normalTrace, fanTriangleRT0OfFluxes_eval]
  ext r
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  rw [normalTrace_fanTriangleRT0OfFluxes_split hpoly hxc i h_i Φ_left Φ_right m ν r,
    h_orth_xc, h_orth_i, h_vj, mul_zero, mul_zero, zero_add, zero_add]
  dsimp only [T] at hvol ⊢
  field_simp [hnr.ne', hvol.ne']

private lemma localMatrixRT0_eq_zero_of_normalTrace_zero
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (i : Fin n) (τ₀ : LocalMatrixRT0 2)
    (h0 : τ₀.normalTrace (simplexBarycenter (fanCellTriangle hpoly hxc i))
      (cellSideMidpoint poly i) (cellSideOutwardNormal poly i) = 0)
    (h1 : τ₀.normalTrace (simplexBarycenter (fanCellTriangle hpoly hxc i))
      (midpoint ℝ xc (poly (finRotate n i)))
      (radialEdgeUnitNormal poly xc (finRotate n i)) = 0)
    (h2 : τ₀.normalTrace (simplexBarycenter (fanCellTriangle hpoly hxc i))
      (midpoint ℝ xc (poly i)) (radialEdgeUnitNormal poly xc i) = 0) :
    τ₀ = 0 := by
  let T := fanCellTriangle hpoly hxc i
  let xT := simplexBarycenter T
  have hface_zero : ∀ k : Fin 3,
      τ₀.normalTrace xT (crFaceBarycenter T k) (simplexOutwardNormal T k) = 0 := fun k ↦ by
    fin_cases k
    · change τ₀.normalTrace xT (crFaceBarycenter T 0)
          (simplexOutwardNormal (fanCellTriangle hpoly hxc i) 0) = 0
      rw [simplexOutwardNormal_fanCellTriangle_zero hpoly hxc i]
      have hcr : crFaceBarycenter T 0 = cellSideMidpoint poly i := by
        rw [crFaceBarycenter_eq_sum, cellSideMidpoint_def, midpoint_eq_smul_add]
        have hfin : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
        rw [hfin, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), Nat.cast_ofNat, smul_add]
        simp only [T, fanCellTriangle_points_one, fanCellTriangle_points_two, invOf_eq_inv]
        module
      rw [hcr]; exact h0
    · change τ₀.normalTrace xT (crFaceBarycenter T 1)
          (simplexOutwardNormal (fanCellTriangle hpoly hxc i) 1) = 0
      rw [simplexOutwardNormal_fanCellTriangle_one hpoly hxc i]
      have hcr : crFaceBarycenter T 1 = midpoint ℝ xc (poly (finRotate n i)) := by
        rw [crFaceBarycenter_eq_sum, midpoint_eq_smul_add]
        have hfin : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
        rw [hfin, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2), Nat.cast_ofNat, smul_add]
        simp only [T, fanCellTriangle_points_zero, fanCellTriangle_points_two, invOf_eq_inv]
        module
      rw [hcr]; exact h1
    · change τ₀.normalTrace xT (crFaceBarycenter T 2)
          (simplexOutwardNormal (fanCellTriangle hpoly hxc i) 2) = 0
      rw [simplexOutwardNormal_fanCellTriangle_two hpoly hxc i]
      have hcr : crFaceBarycenter T 2 = midpoint ℝ xc (poly i) := by
        rw [crFaceBarycenter_eq_sum, midpoint_eq_smul_add]
        have hfin : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
        rw [hfin, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), Nat.cast_ofNat, smul_add]
        simp only [T, fanCellTriangle_points_zero, fanCellTriangle_points_one, invOf_eq_inv]
        module
      rw [hcr]
      ext r
      have hr := congrFun h2 r
      simp only [LocalMatrixRT0.normalTrace_apply, Pi.zero_apply] at hr ⊢
      rw [WithLp.ofLp_neg, Matrix.mulVec_neg, Pi.neg_apply]
      have hsum_neg : (∑ j : Fin 2, ((midpoint ℝ xc (poly i)).ofLp j - xT.ofLp j) *
            (-(radialEdgeUnitNormal poly xc i).ofLp) j) =
          -(∑ j : Fin 2, ((midpoint ℝ xc (poly i)).ofLp j - xT.ofLp j) *
            (radialEdgeUnitNormal poly xc i).ofLp j) := by
        simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
      rw [hsum_neg]
      linarith
  have ha0 : ∀ r : Fin 2, τ₀.linearCoeff r = 0 := fun r ↦ by
    have hvol : 0 < T.volume := fanCellTriangle_volume_pos hpoly hxc i
    have h1 : τ₀.constPart.mulVec (simplexOutwardNormal T 1).ofLp r +
        ⟪crFaceBarycenter T 1 - xT, simplexOutwardNormal T 1⟫_ℝ * τ₀.linearCoeff r = 0 := by
      have := congrFun (hface_zero 1) r
      simpa [LocalMatrixRT0.normalTrace_apply, PiLp.inner_apply, mul_comm] using this
    have h2' : τ₀.constPart.mulVec (simplexOutwardNormal T 2).ofLp r +
        ⟪crFaceBarycenter T 2 - xT, simplexOutwardNormal T 2⟫_ℝ * τ₀.linearCoeff r = 0 := by
      have := congrFun (hface_zero 2) r
      simpa [LocalMatrixRT0.normalTrace_apply, PiLp.inner_apply, mul_comm] using this
    have h0' : τ₀.constPart.mulVec (simplexOutwardNormal T 0).ofLp r +
        ⟪crFaceBarycenter T 0 - xT, simplexOutwardNormal T 0⟫_ℝ * τ₀.linearCoeff r = 0 := by
      have := congrFun (hface_zero 0) r
      simpa [LocalMatrixRT0.normalTrace_apply, PiLp.inner_apply, mul_comm] using this
    have hl0 : 0 < poly.edgeLength i :=
      (poly.edgeLength_pos_iff i).mpr (hpoly.isWeaklyPosConvex.hasNondegenerateEdges i)
    let len0 := poly.edgeLength i
    let len1 := ‖poly (finRotate n i) - xc‖
    let len2 := ‖poly i - xc‖
    have hsum_vec :
        len0 • simplexOutwardNormal T 0 + len1 • simplexOutwardNormal T 1 +
          len2 • simplexOutwardNormal T 2 = 0 := by
      change len0 • simplexOutwardNormal (fanCellTriangle hpoly hxc i) 0 +
          len1 • simplexOutwardNormal (fanCellTriangle hpoly hxc i) 1 +
          len2 • simplexOutwardNormal (fanCellTriangle hpoly hxc i) 2 = 0
      rw [simplexOutwardNormal_fanCellTriangle_zero hpoly hxc i,
        simplexOutwardNormal_fanCellTriangle_one hpoly hxc i,
        simplexOutwardNormal_fanCellTriangle_two hpoly hxc i,
        cellSideOutwardNormal_def, radialEdgeUnitNormal_def, radialEdgeUnitNormal_def]
      have hs0 : len0 • (-(poly.edgeLength i)⁻¹ •
          stdPlaneOrientation.rightAngleRotation (poly.edgeVec i)) =
          -stdPlaneOrientation.rightAngleRotation (poly.edgeVec i) := by
        rw [show -(poly.edgeLength i)⁻¹ • stdPlaneOrientation.rightAngleRotation (poly.edgeVec i) =
            -((poly.edgeLength i)⁻¹ • stdPlaneOrientation.rightAngleRotation (poly.edgeVec i)) by
          rw [neg_smul], smul_neg, smul_smul, mul_inv_cancel₀ hl0.ne', one_smul]
      have hs1 : len1 • (‖poly (finRotate n i) - xc‖⁻¹ •
          stdPlaneOrientation.rightAngleRotation (poly (finRotate n i) - xc)) =
          stdPlaneOrientation.rightAngleRotation (poly (finRotate n i) - xc) := by
        rw [smul_smul, mul_inv_cancel₀
          (norm_ne_zero_iff.mpr (poly_sub_xc_ne_zero hpoly hxc (finRotate n i))), one_smul]
      have hs2 : len2 • -(‖poly i - xc‖⁻¹ •
          stdPlaneOrientation.rightAngleRotation (poly i - xc)) =
          -stdPlaneOrientation.rightAngleRotation (poly i - xc) := by
        rw [smul_neg, smul_smul, mul_inv_cancel₀
          (norm_ne_zero_iff.mpr (poly_sub_xc_ne_zero hpoly hxc i)), one_smul]
      rw [hs0, hs1, hs2, Polygon.edgeVec_def, vsub_eq_sub,
        show poly (finRotate n i) - poly i = (poly (finRotate n i) - xc) - (poly i - xc) by abel,
        map_sub]
      module
    have hC_sum : len0 * (τ₀.constPart.mulVec (simplexOutwardNormal T 0).ofLp r) +
        len1 * (τ₀.constPart.mulVec (simplexOutwardNormal T 1).ofLp r) +
        len2 * (τ₀.constPart.mulVec (simplexOutwardNormal T 2).ofLp r) = 0 := by
      have hvec : (∑ c : Fin 2, τ₀.constPart r c *
          (len0 • simplexOutwardNormal T 0 + len1 • simplexOutwardNormal T 1 +
            len2 • simplexOutwardNormal T 2).ofLp c) = 0 := by
        rw [hsum_vec]; simp
      simpa only [Matrix.mulVec, dotProduct, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
        mul_left_comm] using hvec
    have hm_sum :
        len0 * ⟪crFaceBarycenter T 0 - xT, simplexOutwardNormal T 0⟫_ℝ +
        len1 * ⟪crFaceBarycenter T 1 - xT, simplexOutwardNormal T 1⟫_ℝ +
        len2 * ⟪crFaceBarycenter T 2 - xT, simplexOutwardNormal T 2⟫_ℝ = 2 * T.volume := by
      have ht0 : len0 * ⟪crFaceBarycenter T 0 - xT, simplexOutwardNormal T 0⟫_ℝ =
          (2 / 3 : ℝ) * T.volume := by
        change len0 * ⟪crFaceBarycenter T 0 - xT,
          simplexOutwardNormal (fanCellTriangle hpoly hxc i) 0⟫_ℝ = _
        rw [simplexOutwardNormal_fanCellTriangle_zero hpoly hxc i]
        have hcr : crFaceBarycenter T 0 = cellSideMidpoint poly i := by
          rw [crFaceBarycenter_eq_sum, cellSideMidpoint_def, midpoint_eq_smul_add]
          have hfin : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
          rw [hfin, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), Nat.cast_ofNat, smul_add]
          simp only [T, fanCellTriangle_points_one, fanCellTriangle_points_two, invOf_eq_inv]
          module
        rw [hcr, show cellSideMidpoint poly i - xT =
            (6 : ℝ)⁻¹ • ((poly i - xc) + (poly (finRotate n i) - xc)) by
          rw [cellSideMidpoint_def, midpoint_eq_smul_add, show xT = simplexBarycenter T from rfl,
            simplexBarycenter_eq_sum, Fin.sum_univ_three, Nat.cast_ofNat]
          simp only [T, fanCellTriangle_points_zero, fanCellTriangle_points_one,
            fanCellTriangle_points_two, invOf_eq_inv]
          module]
        rw [real_inner_smul_left, inner_cellSideOutwardNormal_eq_areaForm, Polygon.edgeVec_def,
          vsub_eq_sub, show poly (finRotate n i) - poly i =
            (poly (finRotate n i) - xc) - (poly i - xc) by abel,
          map_sub, LinearMap.sub_apply, map_add, map_add,
          stdPlaneOrientation.areaForm_apply_self, stdPlaneOrientation.areaForm_apply_self,
          stdPlaneOrientation.areaForm_swap (poly (finRotate n i) - xc) (poly i - xc),
          areaForm_rvec_eq_two_mul_volume hpoly hxc i]
        field_simp [hl0.ne']; ring
      have ht1 : len1 * ⟪crFaceBarycenter T 1 - xT, simplexOutwardNormal T 1⟫_ℝ =
          (2 / 3 : ℝ) * T.volume := by
        change len1 * ⟪crFaceBarycenter T 1 - xT,
          simplexOutwardNormal (fanCellTriangle hpoly hxc i) 1⟫_ℝ = _
        rw [simplexOutwardNormal_fanCellTriangle_one hpoly hxc i]
        have hcr : crFaceBarycenter T 1 = midpoint ℝ xc (poly (finRotate n i)) := by
          rw [crFaceBarycenter_eq_sum, midpoint_eq_smul_add]
          have hfin : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
          rw [hfin, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2), Nat.cast_ofNat, smul_add]
          simp only [T, fanCellTriangle_points_zero, fanCellTriangle_points_two, invOf_eq_inv]
          module
        rw [hcr, show midpoint ℝ xc (poly (finRotate n i)) - xT =
            (6 : ℝ)⁻¹ • ((poly (finRotate n i) - xc) - (2 : ℝ) • (poly i - xc)) by
          rw [midpoint_eq_smul_add, show xT = simplexBarycenter T from rfl,
            simplexBarycenter_eq_sum, Fin.sum_univ_three, Nat.cast_ofNat]
          simp only [T, fanCellTriangle_points_zero, fanCellTriangle_points_one,
            fanCellTriangle_points_two, invOf_eq_inv]
          module]
        rw [real_inner_smul_left, radialEdgeUnitNormal_def, real_inner_smul_right, real_inner_comm,
          stdPlaneOrientation.inner_rightAngleRotation_left, map_sub, map_smul, smul_eq_mul,
          stdPlaneOrientation.areaForm_apply_self, zero_sub,
          stdPlaneOrientation.areaForm_swap (poly (finRotate n i) - xc) (poly i - xc),
          areaForm_rvec_eq_two_mul_volume hpoly hxc i]
        change len1 * (6⁻¹ * (‖poly (finRotate n i) - xc‖⁻¹ *
          -(2 * -(2 * (fanCellTriangle hpoly hxc i).volume)))) = (2 / 3 : ℝ) * T.volume
        have hnr1 : ‖poly (finRotate n i) - xc‖ ≠ 0 :=
          norm_ne_zero_iff.mpr (poly_sub_xc_ne_zero hpoly hxc (finRotate n i))
        change ‖poly (finRotate n i) - xc‖ * _ = _
        field_simp [hnr1]; ring
      have ht2 : len2 * ⟪crFaceBarycenter T 2 - xT, simplexOutwardNormal T 2⟫_ℝ =
          (2 / 3 : ℝ) * T.volume := by
        change len2 * ⟪crFaceBarycenter T 2 - xT,
          simplexOutwardNormal (fanCellTriangle hpoly hxc i) 2⟫_ℝ = _
        rw [simplexOutwardNormal_fanCellTriangle_two hpoly hxc i]
        have hcr : crFaceBarycenter T 2 = midpoint ℝ xc (poly i) := by
          rw [crFaceBarycenter_eq_sum, midpoint_eq_smul_add]
          have hfin : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
          rw [hfin, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), Nat.cast_ofNat, smul_add]
          simp only [T, fanCellTriangle_points_zero, fanCellTriangle_points_one, invOf_eq_inv]
          module
        rw [hcr, show midpoint ℝ xc (poly i) - xT =
            (6 : ℝ)⁻¹ • ((poly i - xc) - (2 : ℝ) • (poly (finRotate n i) - xc)) by
          rw [midpoint_eq_smul_add, show xT = simplexBarycenter T from rfl,
            simplexBarycenter_eq_sum, Fin.sum_univ_three, Nat.cast_ofNat]
          simp only [T, fanCellTriangle_points_zero, fanCellTriangle_points_one,
            fanCellTriangle_points_two, invOf_eq_inv]
          module]
        rw [real_inner_smul_left, inner_neg_right, radialEdgeUnitNormal_def, real_inner_smul_right,
          real_inner_comm, stdPlaneOrientation.inner_rightAngleRotation_left, map_sub,
          stdPlaneOrientation.areaForm_apply_self, zero_sub, map_smul, smul_eq_mul,
          areaForm_rvec_eq_two_mul_volume hpoly hxc i]
        change len2 * (6⁻¹ * -(‖poly i - xc‖⁻¹ *
            -(2 * (2 * (fanCellTriangle hpoly hxc i).volume)))) =
          (2 / 3 : ℝ) * T.volume
        have hnr2 : ‖poly i - xc‖ ≠ 0 :=
          norm_ne_zero_iff.mpr (poly_sub_xc_ne_zero hpoly hxc i)
        change ‖poly i - xc‖ * _ = _
        field_simp [hnr2]; ring
      linarith
    have hmul0 : 2 * T.volume * τ₀.linearCoeff r = 0 := by
      calc 2 * T.volume * τ₀.linearCoeff r
          = (len0 * ⟪crFaceBarycenter T 0 - xT, simplexOutwardNormal T 0⟫_ℝ +
             len1 * ⟪crFaceBarycenter T 1 - xT, simplexOutwardNormal T 1⟫_ℝ +
             len2 * ⟪crFaceBarycenter T 2 - xT, simplexOutwardNormal T 2⟫_ℝ) *
              τ₀.linearCoeff r := by rw [hm_sum]
        _ = len0 * (τ₀.constPart.mulVec (simplexOutwardNormal T 0).ofLp r +
              ⟪crFaceBarycenter T 0 - xT, simplexOutwardNormal T 0⟫_ℝ * τ₀.linearCoeff r) +
            len1 * (τ₀.constPart.mulVec (simplexOutwardNormal T 1).ofLp r +
              ⟪crFaceBarycenter T 1 - xT, simplexOutwardNormal T 1⟫_ℝ * τ₀.linearCoeff r) +
            len2 * (τ₀.constPart.mulVec (simplexOutwardNormal T 2).ofLp r +
              ⟪crFaceBarycenter T 2 - xT, simplexOutwardNormal T 2⟫_ℝ * τ₀.linearCoeff r) -
            (len0 * (τ₀.constPart.mulVec (simplexOutwardNormal T 0).ofLp r) +
             len1 * (τ₀.constPart.mulVec (simplexOutwardNormal T 1).ofLp r) +
             len2 * (τ₀.constPart.mulVec (simplexOutwardNormal T 2).ofLp r)) := by ring
        _ = 0 := by rw [h0', h1, h2', hC_sum]; ring
    exact (mul_eq_zero.mp hmul0).resolve_left (by positivity)
  have hC0 : τ₀.constPart = 0 := by
    ext r c
    have hc1 : τ₀.constPart.mulVec (radialEdgeUnitNormal poly xc (finRotate n i)).ofLp r = 0 := by
      have hr := congrFun h1 r
      simp only [LocalMatrixRT0.normalTrace_apply, Pi.zero_apply, ha0 r, mul_zero, add_zero] at hr
      exact hr
    have hc2 : τ₀.constPart.mulVec (radialEdgeUnitNormal poly xc i).ofLp r = 0 := by
      have hr := congrFun h2 r
      simp only [LocalMatrixRT0.normalTrace_apply, Pi.zero_apply, ha0 r, mul_zero, add_zero] at hr
      exact hr
    let row : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun col ↦ τ₀.constPart r col)
    have hr1 : stdPlaneOrientation.areaForm (poly (finRotate n i) - xc) row = 0 := by
      have hin : ⟪row, radialEdgeUnitNormal poly xc (finRotate n i)⟫_ℝ = 0 := by
        simpa [row, PiLp.inner_apply, Matrix.mulVec, dotProduct, mul_comm] using hc1
      rw [radialEdgeUnitNormal_def, real_inner_smul_right, real_inner_comm,
        stdPlaneOrientation.inner_rightAngleRotation_left] at hin
      exact (mul_eq_zero.mp hin).resolve_left
        (inv_ne_zero (norm_ne_zero_iff.mpr (poly_sub_xc_ne_zero hpoly hxc (finRotate n i))))
    have hr2 : stdPlaneOrientation.areaForm (poly i - xc) row = 0 := by
      have hin : ⟪row, radialEdgeUnitNormal poly xc i⟫_ℝ = 0 := by
        simpa [row, PiLp.inner_apply, Matrix.mulVec, dotProduct, mul_comm] using hc2
      rw [radialEdgeUnitNormal_def, real_inner_smul_right, real_inner_comm,
        stdPlaneOrientation.inner_rightAngleRotation_left] at hin
      exact (mul_eq_zero.mp hin).resolve_left
        (inv_ne_zero (norm_ne_zero_iff.mpr (poly_sub_xc_ne_zero hpoly hxc i)))
    have hrow0 : row = 0 := eq_zero_of_areaForm_eq_zero_pair
      (fanCellTriangle_areaForm_pos hpoly hxc i).ne' hr2 hr1
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp c) hrow0
  ext r c
  · exact congrFun (congrFun hC0 r) c
  · exact ha0 r

/-- **RT0 Edge-Flux Isomorphism**: `CellRT0Space hpoly hxc` is linearly isomorphic to
`(Fin n → ℝ²) × (Fin n → ℝ²)` via the $n$ boundary edge tractions `h` and $n$ radial edge
fluxes `Φ` (dimension $4n$). -/
def cellRT0EdgeFluxEquiv {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) :
    CellRT0Space hpoly hxc ≃ₗ[ℝ]
      ((Fin n → EuclideanSpace ℝ (Fin 2)) × (Fin n → EuclideanSpace ℝ (Fin 2))) where
  toFun τ :=
    (fun i ↦ WithLp.toLp 2 ((τ.1 i).normalTrace (simplexBarycenter (fanCellTriangle hpoly hxc i))
      (cellSideMidpoint poly i) (cellSideOutwardNormal poly i)),
     fun i ↦ ‖poly i - xc‖ • WithLp.toLp 2
      ((τ.1 i).normalTrace (simplexBarycenter (fanCellTriangle hpoly hxc i))
        (midpoint ℝ xc (poly i)) (radialEdgeUnitNormal poly xc i)))
  map_add' τ₁ τ₂ := by
    ext i r
    · simp only [Prod.fst_add, Pi.add_apply, WithLp.ofLp_add, Submodule.coe_add,
        LocalMatrixRT0.normalTrace_apply, LocalMatrixRT0.add_constPart,
        LocalMatrixRT0.add_linearCoeff, Matrix.add_mulVec, Pi.add_apply]
      ring
    · change ‖poly i - xc‖ * ((τ₁.1 i + τ₂.1 i).normalTrace
          (simplexBarycenter (fanCellTriangle hpoly hxc i))
          (midpoint ℝ xc (poly i)) (radialEdgeUnitNormal poly xc i) r) =
        ‖poly i - xc‖ * ((τ₁.1 i).normalTrace (simplexBarycenter (fanCellTriangle hpoly hxc i))
          (midpoint ℝ xc (poly i)) (radialEdgeUnitNormal poly xc i) r) +
        ‖poly i - xc‖ * ((τ₂.1 i).normalTrace (simplexBarycenter (fanCellTriangle hpoly hxc i))
          (midpoint ℝ xc (poly i)) (radialEdgeUnitNormal poly xc i) r)
      simp only [LocalMatrixRT0.normalTrace_apply, LocalMatrixRT0.add_constPart,
        LocalMatrixRT0.add_linearCoeff, Matrix.add_mulVec, Pi.add_apply]
      ring
  map_smul' c τ := by
    ext i r
    · simp only [Prod.smul_mk, RingHom.id_apply, Pi.smul_apply, WithLp.ofLp_smul, smul_eq_mul,
        SetLike.val_smul, LocalMatrixRT0.normalTrace_apply, LocalMatrixRT0.smul_constPart,
        LocalMatrixRT0.smul_linearCoeff, Matrix.smul_mulVec]
      ring
    · simp only [Prod.smul_mk, RingHom.id_apply, Pi.smul_apply, WithLp.ofLp_smul, smul_eq_mul,
        SetLike.val_smul, LocalMatrixRT0.normalTrace_apply, LocalMatrixRT0.smul_constPart,
        LocalMatrixRT0.smul_linearCoeff, Matrix.smul_mulVec]
      ring
  invFun hΦ :=
    ⟨fun i ↦ fanTriangleRT0OfFluxes hpoly hxc i (hΦ.1 i) (hΦ.2 i) (hΦ.2 (finRotate n i)),
      (mem_cellRT0Space_iff hpoly hxc _).mpr fun i ↦ by
        rw [normalTrace_fanTriangleRT0OfFluxes_right hpoly hxc i,
          normalTrace_fanTriangleRT0OfFluxes_left hpoly hxc (finRotate n i)]⟩
  left_inv τ := by
    have hsub_eq : ∀ i : Fin n,
        fanTriangleRT0OfFluxes hpoly hxc i
          (WithLp.toLp 2 ((τ.1 i).normalTrace (simplexBarycenter (fanCellTriangle hpoly hxc i))
            (cellSideMidpoint poly i) (cellSideOutwardNormal poly i)))
          (‖poly i - xc‖ • WithLp.toLp 2 ((τ.1 i).normalTrace
            (simplexBarycenter (fanCellTriangle hpoly hxc i))
            (midpoint ℝ xc (poly i)) (radialEdgeUnitNormal poly xc i)))
          (‖poly (finRotate n i) - xc‖ • WithLp.toLp 2 ((τ.1 (finRotate n i)).normalTrace
            (simplexBarycenter (fanCellTriangle hpoly hxc (finRotate n i)))
            (midpoint ℝ xc (poly (finRotate n i)))
            (radialEdgeUnitNormal poly xc (finRotate n i)))) = τ.1 i := fun i ↦ by
      refine sub_eq_zero.mp (localMatrixRT0_eq_zero_of_normalTrace_zero hpoly hxc i _ ?_ ?_ ?_)
      · ext r
        have hsub : ∀ a b : LocalMatrixRT0 2,
            (a - b).normalTrace (simplexBarycenter (fanCellTriangle hpoly hxc i))
              (cellSideMidpoint poly i) (cellSideOutwardNormal poly i) r =
            a.normalTrace (simplexBarycenter (fanCellTriangle hpoly hxc i))
              (cellSideMidpoint poly i) (cellSideOutwardNormal poly i) r -
            b.normalTrace (simplexBarycenter (fanCellTriangle hpoly hxc i))
              (cellSideMidpoint poly i) (cellSideOutwardNormal poly i) r := fun a b ↦ by
          simp [LocalMatrixRT0.normalTrace_apply, Matrix.sub_mulVec]; ring
        rw [hsub, normalTrace_fanTriangleRT0OfFluxes_outer hpoly hxc i]
        simp [sub_self]
      · ext r
        have hsub : ∀ a b : LocalMatrixRT0 2,
            (a - b).normalTrace (simplexBarycenter (fanCellTriangle hpoly hxc i))
              (midpoint ℝ xc (poly (finRotate n i)))
              (radialEdgeUnitNormal poly xc (finRotate n i)) r =
            a.normalTrace (simplexBarycenter (fanCellTriangle hpoly hxc i))
              (midpoint ℝ xc (poly (finRotate n i)))
              (radialEdgeUnitNormal poly xc (finRotate n i)) r -
            b.normalTrace (simplexBarycenter (fanCellTriangle hpoly hxc i))
              (midpoint ℝ xc (poly (finRotate n i)))
              (radialEdgeUnitNormal poly xc (finRotate n i)) r := fun a b ↦ by
          simp [LocalMatrixRT0.normalTrace_apply, Matrix.sub_mulVec]; ring
        rw [hsub, normalTrace_fanTriangleRT0OfFluxes_right hpoly hxc i]
        have hτi := congrFun ((mem_cellRT0Space_iff hpoly hxc τ.1).mp τ.2 i) r
        have hnr : ‖poly (finRotate n i) - xc‖ ≠ 0 :=
          norm_ne_zero_iff.mpr (poly_sub_xc_ne_zero hpoly hxc (finRotate n i))
        simp only [Pi.smul_apply, WithLp.ofLp_smul, smul_eq_mul, Pi.zero_apply] at hτi ⊢
        rw [← mul_assoc, inv_mul_cancel₀ hnr, one_mul, hτi, sub_self]
      · ext r
        have hsub : ∀ a b : LocalMatrixRT0 2,
            (a - b).normalTrace (simplexBarycenter (fanCellTriangle hpoly hxc i))
              (midpoint ℝ xc (poly i)) (radialEdgeUnitNormal poly xc i) r =
            a.normalTrace (simplexBarycenter (fanCellTriangle hpoly hxc i))
              (midpoint ℝ xc (poly i)) (radialEdgeUnitNormal poly xc i) r -
            b.normalTrace (simplexBarycenter (fanCellTriangle hpoly hxc i))
              (midpoint ℝ xc (poly i)) (radialEdgeUnitNormal poly xc i) r := fun a b ↦ by
          simp [LocalMatrixRT0.normalTrace_apply, Matrix.sub_mulVec]; ring
        rw [hsub, normalTrace_fanTriangleRT0OfFluxes_left hpoly hxc i]
        have hnr : ‖poly i - xc‖ ≠ 0 :=
          norm_ne_zero_iff.mpr (poly_sub_xc_ne_zero hpoly hxc i)
        simp only [Pi.smul_apply, WithLp.ofLp_smul, smul_eq_mul, Pi.zero_apply]
        rw [← mul_assoc, inv_mul_cancel₀ hnr, one_mul, sub_self]
    exact Subtype.ext (funext hsub_eq)
  right_inv hΦ := by
    ext i r
    · exact congrFun (normalTrace_fanTriangleRT0OfFluxes_outer hpoly hxc i _ _ _) r
    · have hnr : ‖poly i - xc‖ ≠ 0 :=
        norm_ne_zero_iff.mpr (poly_sub_xc_ne_zero hpoly hxc i)
      simp only [normalTrace_fanTriangleRT0OfFluxes_left, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hnr, one_mul]

/-- Exact dimension `finrank ℝ (CellRT0Space hpoly hxc) = 4 * n`. -/
theorem finrank_cellRT0Space {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) :
    Module.finrank ℝ (CellRT0Space hpoly hxc) = 4 * n := by
  rw [(cellRT0EdgeFluxEquiv hpoly hxc).finrank_eq, finrank_prod, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, finrank_euclideanSpace_fin,
    smul_eq_mul]
  ring

/-- **Homogeneous $\mathrm{RT}_0$ Radial-Flux Isomorphism**: `CellRT0ZeroSpace hpoly hxc` is
linearly isomorphic to `Fin n → EuclideanSpace ℝ (Fin 2)` via the $n$ radial fluxes `Φ`
(dimension $2n$). -/
def cellRT0ZeroFluxEquiv {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) :
    CellRT0ZeroSpace hpoly hxc ≃ₗ[ℝ] (Fin n → EuclideanSpace ℝ (Fin 2)) where
  toFun τ i := ‖poly i - xc‖ • WithLp.toLp 2
    ((τ.1 i).normalTrace (simplexBarycenter (fanCellTriangle hpoly hxc i))
      (midpoint ℝ xc (poly i)) (radialEdgeUnitNormal poly xc i))
  map_add' τ₁ τ₂ := by
    ext i r
    change ‖poly i - xc‖ * ((τ₁.1 i + τ₂.1 i).normalTrace
        (simplexBarycenter (fanCellTriangle hpoly hxc i))
        (midpoint ℝ xc (poly i)) (radialEdgeUnitNormal poly xc i) r) =
      ‖poly i - xc‖ * ((τ₁.1 i).normalTrace (simplexBarycenter (fanCellTriangle hpoly hxc i))
        (midpoint ℝ xc (poly i)) (radialEdgeUnitNormal poly xc i) r) +
      ‖poly i - xc‖ * ((τ₂.1 i).normalTrace (simplexBarycenter (fanCellTriangle hpoly hxc i))
        (midpoint ℝ xc (poly i)) (radialEdgeUnitNormal poly xc i) r)
    simp only [LocalMatrixRT0.normalTrace_apply, LocalMatrixRT0.add_constPart,
      LocalMatrixRT0.add_linearCoeff, Matrix.add_mulVec, Pi.add_apply]
    ring
  map_smul' c τ := by
    ext i r
    simp only [RingHom.id_apply, Pi.smul_apply, WithLp.ofLp_smul, smul_eq_mul, SetLike.val_smul,
      LocalMatrixRT0.normalTrace_apply, LocalMatrixRT0.smul_constPart,
      LocalMatrixRT0.smul_linearCoeff, Matrix.smul_mulVec]
    ring
  invFun Φ :=
    ⟨fun i ↦ fanTriangleRT0OfFluxes hpoly hxc i 0 (Φ i) (Φ (finRotate n i)),
      (mem_cellRT0ZeroSpace_iff hpoly hxc _).mpr ⟨(mem_cellRT0Space_iff hpoly hxc _).mpr fun i ↦ by
        rw [normalTrace_fanTriangleRT0OfFluxes_right hpoly hxc i,
          normalTrace_fanTriangleRT0OfFluxes_left hpoly hxc (finRotate n i)],
        fun i ↦ by rw [normalTrace_fanTriangleRT0OfFluxes_outer hpoly hxc i]; rfl⟩⟩
  left_inv τ := by
    refine Subtype.ext (funext fun i ↦ ?_)
    have hτmem : τ.1 ∈ CellRT0Space hpoly hxc ∧ ∀ j : Fin n,
        (τ.1 j).normalTrace (simplexBarycenter (fanCellTriangle hpoly hxc j))
          (cellSideMidpoint poly j) (cellSideOutwardNormal poly j) = 0 :=
      (mem_cellRT0ZeroSpace_iff hpoly hxc τ.1).mp τ.2
    have hmem : (⟨τ.1, hτmem.1⟩ : CellRT0Space hpoly hxc) =
        (cellRT0EdgeFluxEquiv hpoly hxc).symm
          ((cellRT0EdgeFluxEquiv hpoly hxc) ⟨τ.1, hτmem.1⟩) :=
      ((cellRT0EdgeFluxEquiv hpoly hxc).left_inv ⟨τ.1, hτmem.1⟩).symm
    have h0 : (cellRT0EdgeFluxEquiv hpoly hxc ⟨τ.1, hτmem.1⟩).1 = 0 := by
      ext j s; exact congrFun (hτmem.2 j) s
    have hcomp := congrArg (fun (x : CellRT0Space hpoly hxc) ↦ x.1 i) hmem
    change τ.1 i = fanTriangleRT0OfFluxes hpoly hxc i
      ((cellRT0EdgeFluxEquiv hpoly hxc ⟨τ.1, hτmem.1⟩).1 i) _ _ at hcomp
    rw [h0, Pi.zero_apply] at hcomp
    exact hcomp.symm
  right_inv Φ := by
    ext i r
    have hnr : ‖poly i - xc‖ ≠ 0 := norm_ne_zero_iff.mpr (poly_sub_xc_ne_zero hpoly hxc i)
    simp only [normalTrace_fanTriangleRT0OfFluxes_left, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hnr, one_mul]

/-- Exact dimension `finrank ℝ (CellRT0ZeroSpace hpoly hxc) = 2 * n`. -/
theorem finrank_cellRT0ZeroSpace {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) :
    Module.finrank ℝ (CellRT0ZeroSpace hpoly hxc) = 2 * n := by
  rw [(cellRT0ZeroFluxEquiv hpoly hxc).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, finrank_euclideanSpace_fin, smul_eq_mul]
  ring

/-- **Unconditional Boundary Traction Lifting**: for every convex polygonal cell and every
prescribed boundary traction data `bdryData : Fin n → EuclideanSpace ℝ (Fin 2)`, the Dirichlet
affine space `cellRT0DirichletSet hpoly hxc bdryData` is nonempty. -/
theorem cellRT0DirichletSet_nonempty {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ))
    (bdryData : Fin n → EuclideanSpace ℝ (Fin 2)) :
    (cellRT0DirichletSet hpoly hxc bdryData).Nonempty := by
  let τ : CellRT0Space hpoly hxc := (cellRT0EdgeFluxEquiv hpoly hxc).symm (bdryData, 0)
  refine ⟨τ.1, (mem_cellRT0DirichletSet_iff hpoly hxc bdryData τ.1).mpr ⟨τ.2, fun i ↦ ?_⟩⟩
  exact normalTrace_fanTriangleRT0OfFluxes_outer hpoly hxc i (bdryData i) 0 0

end CellRT0EdgeFluxes

end Papers.arxiv_2510_13021

end
