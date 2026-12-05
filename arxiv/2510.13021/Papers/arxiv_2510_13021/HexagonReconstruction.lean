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

public import Papers.arxiv_2510_13021.PolygonalPacking
public import Papers.arxiv_2510_13021.StressReconstructionWellPosedness

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Regular-Hexagon Inf-Sup Degeneracy and Figure 4 Mixed Stress Reconstruction

This module formalizes in Lean with standard axioms the hexagonal boundary-value geometry of the
local $\mathbb{RT}_0(\mathcal{M}_c)^2 \times \mathbb{P}^0(\mathcal{M}_c)$ mixed stress
reconstruction system in Section 3.1–3.2 of Frédéric Marazzato and Shankar Venkataramani,
*Computation of stresses in jammed packings modeled with Tresca friction* (`arXiv:2510.13021`):

1. **Euclidean regular hexagon Voronoi cell (`regHexagon`, center `0`)**: strict positive convexity,
   explicit vertices, zero centroid (`0 ∈ interior (regHexagon.hull ℝ)`), unit edge lengths,
   recurrence $P_{i+1} + P_{i-1} = P_i$, Voronoi perpendicular-bisector identity
   $\mathbf{x}_{e_i} - 0 = (\sqrt{3}/2)\mathbf{n}_{c,i}$, inf-sup degeneracy via
   `altHexMultiplier` ($q_i = (-1)^i$), rank-$5$ / $1$-dimensional-cokernel analysis of
   `cellZeroSkewConstraintMap` despite $\dim \mathfrak{V}_0 = 12 > 6$, infinite multiplier
   solutions under homogeneous compression (`regHexCompressionData`), and non-existence of solutions
   under force-balanced, torque-balanced, compressive, Tresca-admissible alternating shear tractions
   (`regHexAlternatingShearData`).
2. **Asymmetric hexagon (`fig4Hexagon`, center `fig4Center`)**: strict positive convexity, interior
   centroid $(1, 5/3)$, `IsInfSupNondegenerate`, surjectivity of `cellZeroSkewConstraintMap`
   (rank $6$), quantitative LBB inf-sup positivity, and unique solvability of
   `IsReconstructionSolution` for arbitrary boundary traction data.

## Main declarations

* `Papers.arxiv_2510_13021.regHexagon`,
  `Papers.arxiv_2510_13021.isStrictlyPosConvex_regHexagon`,
  `Papers.arxiv_2510_13021.zero_mem_interior_hull_regHexagon`,
  `Papers.arxiv_2510_13021.edgeLength_regHexagon`,
  `Papers.arxiv_2510_13021.cellSideMidpoint_regHexagon_sub_zero`,
  `Papers.arxiv_2510_13021.regHexagon_rotate_add_symm`.
* `Papers.arxiv_2510_13021.altHexMultiplier`,
  `Papers.arxiv_2510_13021.not_isInfSupNondegenerate_regHexagon`,
  `Papers.arxiv_2510_13021.cellZeroSkewConstraintMap`,
  `Papers.arxiv_2510_13021.zeroFluxSkewLinearMap`,
  `Papers.arxiv_2510_13021.ker_zeroFluxSkewLinearMap_regHexagon`,
  `Papers.arxiv_2510_13021.finrank_range_cellZeroSkewConstraintMap_regHexagon`,
  `Papers.arxiv_2510_13021.finrank_coker_cellZeroSkewConstraintMap_regHexagon`.
* `Papers.arxiv_2510_13021.regHexCompressionData`,
  `Papers.arxiv_2510_13021.regHexagon_homogeneousCompression_infinite_solutions`,
  `Papers.arxiv_2510_13021.regHexAlternatingShearData`,
  `Papers.arxiv_2510_13021.regHexagon_balancedTresca_no_solution`.
* `Papers.arxiv_2510_13021.fig4Hexagon`, `Papers.arxiv_2510_13021.fig4Center`,
  `Papers.arxiv_2510_13021.isStrictlyPosConvex_fig4Hexagon`,
  `Papers.arxiv_2510_13021.fig4Center_mem_interior_hull`,
  `Papers.arxiv_2510_13021.isInfSupNondegenerate_fig4Hexagon`,
  `Papers.arxiv_2510_13021.existsUnique_isReconstructionSolution_fig4Hexagon`.

## Source correspondence

* `arxiv.tex`, Section 3.1–3.2 (lines 478–659):
  Figure 4, mixed stress reconstruction system
  `\label{eq:reconstruction}`, and Proposition 8.

## Formalization Notes

In Proposition 8 (`\label{th:recon}`, `arxiv.tex`, lines 570–573
and 639–648), the degree-of-freedom count concludes from $\dim \mathfrak{V}_0 > \dim Q$ that the
$n$ elementwise skew-symmetry equations $\mathrm{skew}(\tau(\mathbf{x}_T)) = j(q|_T)$ are
surjective onto $Q = \mathbb{P}^0(\mathcal{M}_c)$. While this holds unconditionally whenever
`Odd n ∨ n = 4` (`existsUnique_isReconstructionSolution_of_odd_or_four`) and holds on asymmetric
hexagons such as the cell in Figure 4 (`existsUnique_isReconstructionSolution_fig4Hexagon`), on the
centered regular hexagon (`regHexagon`, a standard Voronoi cell) only $5$ of the $6$ equations are
linearly independent: $q_i = (-1)^i$ lies in the adjoint kernel, giving infinitely many multiplier
solutions under homogeneous compression (`regHexagon_homogeneousCompression_infinite_solutions`) and
no solution under balanced compressive Tresca-admissible alternating shear tractions
(`regHexagon_balancedTresca_no_solution`). See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2510_13021

open EuclideanGeometry FiniteElement MeasureTheory Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

/-! ### 1. Regular Hexagon Voronoi Geometry and Vertex Recurrence -/

section RegularHexagonGeometry

private lemma finRotate_six_vals :
    finRotate 6 0 = 1 ∧ finRotate 6 1 = 2 ∧ finRotate 6 2 = 3 ∧
      finRotate 6 3 = 4 ∧ finRotate 6 4 = 5 ∧ finRotate 6 5 = 0 := by decide

private lemma finRotate_six_symm_vals :
    (finRotate 6).symm 0 = 5 ∧ (finRotate 6).symm 1 = 0 ∧ (finRotate 6).symm 2 = 1 ∧
      (finRotate 6).symm 3 = 2 ∧ (finRotate 6).symm 4 = 3 ∧ (finRotate 6).symm 5 = 4 := by decide

/-- Canonical unit-circumradius regular hexagon `Polygon.regular 6 0 1 0` centered at `0`. -/
def regHexagon : Polygon (EuclideanSpace ℝ (Fin 2)) 6 := Polygon.regular 6 0 1 0

/-- Definitional unfolding of `regHexagon`. -/
theorem regHexagon_def : regHexagon = Polygon.regular 6 0 1 0 := rfl

/-- Strict positive convexity of `regHexagon`. -/
theorem isStrictlyPosConvex_regHexagon : regHexagon.IsStrictlyPosConvex stdPlaneOrientation :=
  Polygon.isStrictlyPosConvex_regular (by decide) 0 zero_lt_one 0

/-- Vertex `0` of `regHexagon` is `(1, 0)`. -/
@[simp, grind =] theorem regHexagon_zero : regHexagon 0 = !₂[1, 0] := by
  ext j; fin_cases j <;> simp [regHexagon]

/-- Vertex `1` of `regHexagon` is `(1/2, √3/2)`. -/
@[simp, grind =] theorem regHexagon_one : regHexagon 1 = !₂[2⁻¹, Real.sqrt 3 / 2] := by
  have hθ : (0 : ℝ) + 2 * Real.pi * ((1 : Fin 6) : ℕ) / (6 : ℕ) = Real.pi / 3 := by norm_num; ring
  ext j; rw [regHexagon_def, Polygon.regular_apply, hθ]
  fin_cases j <;> simp [Real.cos_pi_div_three, Real.sin_pi_div_three]

/-- Vertex `2` of `regHexagon` is `(-1/2, √3/2)`. -/
@[simp, grind =] theorem regHexagon_two : regHexagon 2 = !₂[-2⁻¹, Real.sqrt 3 / 2] := by
  have hθ : (0 : ℝ) + 2 * Real.pi * ((2 : Fin 6) : ℕ) / (6 : ℕ) = Real.pi - Real.pi / 3 := by
    norm_num; ring
  ext j; rw [regHexagon_def, Polygon.regular_apply, hθ]
  fin_cases j <;> simp [Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three,
    Real.sin_pi_div_three]

/-- Vertex `3` of `regHexagon` is `(-1, 0)`. -/
@[simp, grind =] theorem regHexagon_three : regHexagon 3 = !₂[-1, 0] := by
  have hθ : (0 : ℝ) + 2 * Real.pi * ((3 : Fin 6) : ℕ) / (6 : ℕ) = Real.pi := by norm_num; ring
  ext j; rw [regHexagon_def, Polygon.regular_apply, hθ]; fin_cases j <;> simp

/-- Vertex `4` of `regHexagon` is `(-1/2, -√3/2)`. -/
@[simp, grind =] theorem regHexagon_four : regHexagon 4 = !₂[-2⁻¹, -Real.sqrt 3 / 2] := by
  have hθ : (0 : ℝ) + 2 * Real.pi * ((4 : Fin 6) : ℕ) / (6 : ℕ) = Real.pi / 3 + Real.pi := by
    norm_num; ring
  ext j; rw [regHexagon_def, Polygon.regular_apply, hθ]
  fin_cases j <;> simp [Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_three,
    Real.sin_pi_div_three, neg_div]

/-- Vertex `5` of `regHexagon` is `(1/2, -√3/2)`. -/
@[simp, grind =] theorem regHexagon_five : regHexagon 5 = !₂[2⁻¹, -Real.sqrt 3 / 2] := by
  have hθ : (0 : ℝ) + 2 * Real.pi * ((5 : Fin 6) : ℕ) / (6 : ℕ) = -(Real.pi / 3) + 2 * Real.pi := by
    norm_num; ring
  ext j; rw [regHexagon_def, Polygon.regular_apply, hθ]
  fin_cases j <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_pi_div_three,
    Real.sin_pi_div_three, neg_div]

/-- The six vertices of `regHexagon` sum to `0`. -/
@[simp] theorem sum_regHexagon_eq_zero : ∑ k : Fin 6, regHexagon k = 0 := by
  ext j; rw [Fin.sum_univ_six]; fin_cases j
  · simp
  · simp; ring

/-- The vertex centroid of `regHexagon` is the origin `0`. -/
theorem centroid_regHexagon_eq_zero :
    (Finset.univ : Finset (Fin 6)).centroid ℝ regHexagon = 0 := by
  rw [Finset.univ.centroid_eq_centerMass Finset.univ_nonempty,
    Finset.centerMass_eq_of_sum_1 _ _
      (Finset.univ.sum_centroidWeights_eq_one_of_nonempty ℝ Finset.univ_nonempty)]
  simp [Finset.centroidWeights_apply, ← Finset.smul_sum, sum_regHexagon_eq_zero]

/-- The origin `0` lies strictly in the interior of `regHexagon.hull ℝ`. -/
theorem zero_mem_interior_hull_regHexagon :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (regHexagon.hull ℝ) :=
  centroid_regHexagon_eq_zero ▸ isStrictlyPosConvex_regHexagon.centroid_mem_interior_hull

/-- Every side of `regHexagon` has unit Euclidean length `1`. -/
@[simp, grind =] theorem edgeLength_regHexagon (i : Fin 6) : regHexagon.edgeLength i = 1 := by
  rw [regHexagon_def, Polygon.edgeLength_regular (by decide) 0 zero_le_one 0 i]
  norm_num [Real.sin_pi_div_six]

/-- Hexagonal vertex recurrence $P_{i+1} + P_{i-1} = P_i$ on `regHexagon`. -/
theorem regHexagon_rotate_add_symm (i : Fin 6) :
    regHexagon (finRotate 6 i) + regHexagon ((finRotate 6).symm i) = regHexagon i := by
  obtain ⟨r0, r1, r2, r3, r4, r5⟩ := finRotate_six_vals
  obtain ⟨s0, s1, s2, s3, s4, s5⟩ := finRotate_six_symm_vals
  fin_cases i <;>
    (ext j; fin_cases j <;> simp [r0, r1, r2, r3, r4, r5, s0, s1, s2, s3, s4, s5] <;> ring)

/-- Voronoi perpendicular-bisector property on `regHexagon`: every side midpoint lies on the ray
from `0` in direction `cellSideOutwardNormal regHexagon i` at apothem distance $\sqrt{3}/2$. -/
theorem cellSideMidpoint_regHexagon (i : Fin 6) :
    cellSideMidpoint regHexagon i = (Real.sqrt 3 / 2) • cellSideOutwardNormal regHexagon i := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  obtain ⟨r0, r1, r2, r3, r4, r5⟩ := finRotate_six_vals
  rw [cellSideMidpoint_def, midpoint_eq_smul_add, cellSideOutwardNormal_def,
    edgeLength_regHexagon i, inv_one, neg_one_smul, ← quarterTurn_def, Polygon.edgeVec_def,
    vsub_eq_sub]
  fin_cases i <;>
    (ext j; fin_cases j <;> simp [r0, r1, r2, r3, r4, r5, invOf_eq_inv] <;> nlinarith [hsq])

/-- Centered form `cellSideMidpoint regHexagon i - 0 = (√3 / 2) • cellSideOutwardNormal` of the
Voronoi perpendicular-bisector identity on `regHexagon`. -/
theorem cellSideMidpoint_regHexagon_sub_zero (i : Fin 6) :
    cellSideMidpoint regHexagon i - 0 =
      (Real.sqrt 3 / 2) • cellSideOutwardNormal regHexagon i := by
  rw [sub_zero, cellSideMidpoint_regHexagon]

end RegularHexagonGeometry

/-! ### 2. Inf-Sup Degeneracy and Rank-5 Skew-Constraint Analysis on `regHexagon` -/

section SkewConstraintRank

/-- Piecewise-constant integrated skew-part linear operator
$\tau \mapsto (|T_i| (\tau_i(\mathbf{x}_{T_i})_{01} - \tau_i(\mathbf{x}_{T_i})_{10}))_i$
from `CellRT0ZeroSpace hpoly hxc` into `CellP0Space n`. -/
def cellZeroSkewConstraintMap {n : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {xc : EuclideanSpace ℝ (Fin 2)} (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) : CellRT0ZeroSpace hpoly hxc →ₗ[ℝ] CellP0Space n where
  toFun τ i := volume.real (fanCellTriangle hpoly hxc i).closedInterior *
    ((τ.1 i).constPart 0 1 - (τ.1 i).constPart 1 0)
  map_add' _ _ := by ext i; simp [LocalMatrixRT0.add_constPart]; ring
  map_smul' _ _ := by ext i; simp [LocalMatrixRT0.smul_constPart]; ring

/-- Pointwise evaluation of `cellZeroSkewConstraintMap`. -/
@[simp, grind =] theorem cellZeroSkewConstraintMap_apply {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (hxc : xc ∈ interior (poly.hull ℝ))
    (τ : CellRT0ZeroSpace hpoly hxc) (i : Fin n) :
    cellZeroSkewConstraintMap hpoly hxc τ i =
      volume.real (fanCellTriangle hpoly hxc i).closedInterior *
        ((τ.1 i).constPart 0 1 - (τ.1 i).constPart 1 0) := rfl

/-- Duality identity relating `reconFormB` on `CellRT0ZeroSpace` to `cellZeroSkewConstraintMap`. -/
theorem reconFormB_eq_sum_cellZeroSkewConstraintMap {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (hxc : xc ∈ interior (poly.hull ℝ))
    (τ : CellRT0ZeroSpace hpoly hxc) (q : CellP0Space n) :
    reconFormB hpoly hxc τ.1 q = ∑ i : Fin n, cellZeroSkewConstraintMap hpoly hxc τ i * q i := by
  rw [reconFormB_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [cellZeroSkewConstraintMap_apply]; ring

/-- Equivalence between `IsInfSupNondegenerate` and surjectivity of `cellZeroSkewConstraintMap`. -/
theorem isInfSupNondegenerate_iff_surjective_cellZeroSkewConstraintMap {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (hxc : xc ∈ interior (poly.hull ℝ)) :
    IsInfSupNondegenerate hpoly hxc ↔
      Function.Surjective (cellZeroSkewConstraintMap hpoly hxc) := by
  classical
  let S := cellZeroSkewConstraintMap hpoly hxc
  refine ⟨fun hnd ↦ ?_, fun hsurj q hq ↦ ?_⟩
  · let eD := (Basis.ofVectorSpace ℝ (LinearMap.range S)).toDualEquiv.symm
    let pairMap : CellP0Space n →ₗ[ℝ] Module.Dual ℝ (LinearMap.range S) :=
      { toFun := fun q ↦
          { toFun := fun r ↦ ∑ i : Fin n, r.1 i * q i
            map_add' := fun _ _ ↦ by simp [add_mul, Finset.sum_add_distrib]
            map_smul' := fun _ _ ↦ by simp [Finset.mul_sum, mul_assoc] }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [Finset.mul_sum, mul_left_comm] }
    have hinj : Function.Injective (eD.toLinearMap.comp pairMap) :=
      eD.injective.comp fun q₁ q₂ heq ↦ sub_eq_zero.mp <|
        hnd (q₁ - q₂) fun τ hτ ↦ by
          rw [reconFormB_eq_sum_cellZeroSkewConstraintMap hpoly hxc ⟨τ, hτ⟩ (q₁ - q₂)]
          exact LinearMap.congr_fun (map_sub pairMap q₁ q₂ ▸ sub_eq_zero.mpr heq)
            ⟨S ⟨τ, hτ⟩, ⟨⟨τ, hτ⟩, rfl⟩⟩
    rw [← LinearMap.range_eq_top]
    exact Submodule.eq_top_of_finrank_eq
      (le_antisymm (Submodule.finrank_le _) (LinearMap.finrank_le_finrank_of_injective hinj))
  · obtain ⟨τ, hτ⟩ := hsurj q
    have hsq := hq τ.1 τ.2
    rw [reconFormB_eq_sum_cellZeroSkewConstraintMap hpoly hxc τ q, hτ] at hsq
    ext i
    exact mul_self_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (q j)).mp
        hsq i (Finset.mem_univ i))

/-- Adjoint radial-flux skew linear operator $q \mapsto (\mathrm{zeroFluxSkewVec}\,q)_i$ from
`CellP0Space n` into `Fin n → EuclideanSpace ℝ (Fin 2)`. -/
def zeroFluxSkewLinearMap {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (xc : EuclideanSpace ℝ (Fin 2)) :
    CellP0Space n →ₗ[ℝ] (Fin n → EuclideanSpace ℝ (Fin 2)) where
  toFun q i := zeroFluxSkewVec poly xc q i
  map_add' _ _ := by ext i j; simp [zeroFluxSkewVec_add]
  map_smul' _ _ := by ext i j; simp [zeroFluxSkewVec_smul]

/-- Pointwise evaluation of `zeroFluxSkewLinearMap`. -/
@[simp, grind =] theorem zeroFluxSkewLinearMap_apply {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (xc : EuclideanSpace ℝ (Fin 2))
    (q : CellP0Space n) (i : Fin n) :
    zeroFluxSkewLinearMap poly xc q i = zeroFluxSkewVec poly xc q i := rfl

/-- Nonzero alternating piecewise-constant multiplier $q_i = (-1)^i$ on a hexagon. -/
def altHexMultiplier : CellP0Space 6 := fun i ↦ (-1 : ℝ) ^ (i : ℕ)

/-- Definitional unfolding of `altHexMultiplier`. -/
theorem altHexMultiplier_def : altHexMultiplier = fun i : Fin 6 ↦ (-1 : ℝ) ^ (i : ℕ) := rfl

/-- Pointwise evaluation of `altHexMultiplier`. -/
@[simp, grind =] theorem altHexMultiplier_apply (i : Fin 6) :
    altHexMultiplier i = (-1 : ℝ) ^ (i : ℕ) := rfl

/-- `altHexMultiplier` is nonzero in `CellP0Space 6`. -/
theorem altHexMultiplier_ne_zero : altHexMultiplier ≠ 0 := by
  intro h; have h0 := congrFun h 0; simp at h0

/-- Alternating signed-sum linear form $r \mapsto \sum_{i=0}^5 (-1)^i r_i$ on `CellP0Space 6`. -/
def altHexDualForm : CellP0Space 6 →ₗ[ℝ] ℝ where
  toFun r := ∑ i : Fin 6, altHexMultiplier i * r i
  map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum, mul_left_comm]

/-- Pointwise evaluation of `altHexDualForm`. -/
@[simp, grind =] theorem altHexDualForm_apply (r : CellP0Space 6) :
    altHexDualForm r = ∑ i : Fin 6, altHexMultiplier i * r i := rfl

private lemma altHexMultiplier_symm_add_self (i : Fin 6) :
    altHexMultiplier i + altHexMultiplier ((finRotate 6).symm i) = 0 := by
  obtain ⟨s0, s1, s2, s3, s4, s5⟩ := finRotate_six_symm_vals
  fin_cases i <;> norm_num [altHexMultiplier_apply, s0, s1, s2, s3, s4, s5]

/-- Exact factorization of `zeroFluxSkewVec regHexagon 0 q i` via $P_{i+1} + P_{i-1} = P_i$. -/
theorem zeroFluxSkewVec_regHexagon_eq (q : CellP0Space 6) (i : Fin 6) :
    zeroFluxSkewVec regHexagon 0 q i =
      (q i + q ((finRotate 6).symm i)) •
        ((2 : ℝ) • regHexagon (finRotate 6 i) - regHexagon i) := by
  have hsymm : regHexagon ((finRotate 6).symm i) = regHexagon i - regHexagon (finRotate 6 i) :=
    eq_sub_of_add_eq' (regHexagon_rotate_add_symm i)
  rw [zeroFluxSkewVec_def, sub_zero, sub_zero, sub_zero, hsymm]; module

private lemma two_smul_regHexagon_rotate_sub_ne_zero (i : Fin 6) :
    (2 : ℝ) • regHexagon (finRotate 6 i) - regHexagon i ≠ 0 := by
  intro h0
  have hpos := fanCellTriangle_areaForm_pos
    isStrictlyPosConvex_regHexagon zero_mem_interior_hull_regHexagon i
  rw [sub_zero, sub_zero] at hpos
  have ha : stdPlaneOrientation.areaForm (regHexagon i)
      ((2 : ℝ) • regHexagon (finRotate 6 i) - regHexagon i) =
      2 * stdPlaneOrientation.areaForm (regHexagon i) (regHexagon (finRotate 6 i)) := by
    rw [map_sub, map_smul, stdPlaneOrientation.areaForm_apply_self, smul_eq_mul, sub_zero]
  rw [h0, map_zero] at ha; linarith

/-- On `(regHexagon, 0)`, `zeroFluxSkewVec regHexagon 0 q i = 0` iff $q_i + q_{i-1} = 0$. -/
theorem zeroFluxSkewVec_regHexagon_eq_zero_iff (q : CellP0Space 6) (i : Fin 6) :
    zeroFluxSkewVec regHexagon 0 q i = 0 ↔ q i + q ((finRotate 6).symm i) = 0 := by
  rw [zeroFluxSkewVec_regHexagon_eq,
    smul_eq_zero_iff_left (two_smul_regHexagon_rotate_sub_ne_zero i)]

/-- `zeroFluxSkewVec regHexagon 0 altHexMultiplier` vanishes identically on all $6$ radial edges. -/
@[simp] theorem zeroFluxSkewVec_regHexagon_altHexMultiplier (i : Fin 6) :
    zeroFluxSkewVec regHexagon 0 altHexMultiplier i = 0 :=
  (zeroFluxSkewVec_regHexagon_eq_zero_iff altHexMultiplier i).mpr (altHexMultiplier_symm_add_self i)

/-- Every homogeneous test stress $\tau \in \mathfrak{V}_0$ on `(regHexagon, 0)` has zero
`reconFormB` pairing against `altHexMultiplier`. -/
theorem reconFormB_regHexagon_altHexMultiplier_eq_zero :
    ∀ τ ∈ CellRT0ZeroSpace isStrictlyPosConvex_regHexagon zero_mem_interior_hull_regHexagon,
      reconFormB isStrictlyPosConvex_regHexagon zero_mem_interior_hull_regHexagon
        τ altHexMultiplier = 0 :=
  (forall_reconFormB_zero_iff_zeroFluxSkewVec
    isStrictlyPosConvex_regHexagon zero_mem_interior_hull_regHexagon altHexMultiplier).mpr
    zeroFluxSkewVec_regHexagon_altHexMultiplier

/-- **Inf-Sup Degeneracy on the Regular Hexagon**: `IsInfSupNondegenerate` fails on
`(regHexagon, 0)`. -/
theorem not_isInfSupNondegenerate_regHexagon :
    ¬ IsInfSupNondegenerate isStrictlyPosConvex_regHexagon zero_mem_interior_hull_regHexagon :=
  fun hnd ↦ altHexMultiplier_ne_zero
    (hnd altHexMultiplier reconFormB_regHexagon_altHexMultiplier_eq_zero)

/-- Exact characterization of the adjoint skew-vector kernel on `(regHexagon, 0)`: it equals the
$1$-dimensional line `Submodule.span ℝ {altHexMultiplier}`. -/
theorem ker_zeroFluxSkewLinearMap_regHexagon :
    LinearMap.ker (zeroFluxSkewLinearMap regHexagon 0) = Submodule.span ℝ {altHexMultiplier} := by
  ext q; rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  refine ⟨fun hq ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · have hz : ∀ i : Fin 6, q i + q ((finRotate 6).symm i) = 0 := fun i ↦
      (zeroFluxSkewVec_regHexagon_eq_zero_iff q i).mp (congrFun hq i)
    obtain ⟨_, s1, s2, s3, s4, s5⟩ := finRotate_six_symm_vals
    have h1 := hz 1; rw [s1] at h1
    have h2 := hz 2; rw [s2] at h2
    have h3 := hz 3; rw [s3] at h3
    have h4 := hz 4; rw [s4] at h4
    have h5 := hz 5; rw [s5] at h5
    refine ⟨q 0, ?_⟩; ext i; fin_cases i <;> simp [altHexMultiplier_apply] <;> linarith
  · subst hc; ext i j; simp [zeroFluxSkewVec_smul, zeroFluxSkewVec_regHexagon_altHexMultiplier]

/-- The adjoint skew-vector kernel on `(regHexagon, 0)` is $1$-dimensional. -/
theorem finrank_ker_zeroFluxSkewLinearMap_regHexagon :
    Module.finrank ℝ (LinearMap.ker (zeroFluxSkewLinearMap regHexagon 0)) = 1 := by
  rw [ker_zeroFluxSkewLinearMap_regHexagon, finrank_span_singleton altHexMultiplier_ne_zero]

/-- On `(regHexagon, 0)`, the homogeneous space $\mathfrak{V}_0$ has dimension $12$. -/
theorem finrank_cellRT0ZeroSpace_regHexagon :
    Module.finrank ℝ
      (CellRT0ZeroSpace isStrictlyPosConvex_regHexagon zero_mem_interior_hull_regHexagon) = 12 := by
  rw [finrank_cellRT0ZeroSpace]

private lemma ker_altHexDualForm_finrank : Module.finrank ℝ (LinearMap.ker altHexDualForm) = 5 := by
  have hsurj : Function.Surjective altHexDualForm := fun y ↦ ⟨(y / 6 : ℝ) • altHexMultiplier, by
    rw [altHexDualForm_apply, Fin.sum_univ_six]; simp [altHexMultiplier_apply]; ring⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker altHexDualForm
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    Module.finrank_pi, Fintype.card_fin] at hrn
  omega

/-- Exact range of `cellZeroSkewConstraintMap` on `(regHexagon, 0)`: a vector $r \in Q$ is realized
by some $\tau \in \mathfrak{V}_0$ iff its alternating sum $\sum_{i=0}^5 (-1)^i r_i$ vanishes. -/
theorem range_cellZeroSkewConstraintMap_regHexagon :
    LinearMap.range
        (cellZeroSkewConstraintMap isStrictlyPosConvex_regHexagon
          zero_mem_interior_hull_regHexagon) =
      LinearMap.ker altHexDualForm := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨τ, rfl⟩
    rw [LinearMap.mem_ker, altHexDualForm_apply]
    have hsum : (∑ i : Fin 6, altHexMultiplier i *
        cellZeroSkewConstraintMap isStrictlyPosConvex_regHexagon zero_mem_interior_hull_regHexagon
          τ i) =
        reconFormB isStrictlyPosConvex_regHexagon zero_mem_interior_hull_regHexagon
          τ.1 altHexMultiplier := by
      rw [reconFormB_eq_sum_cellZeroSkewConstraintMap]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hsum]; exact reconFormB_regHexagon_altHexMultiplier_eq_zero τ.1 τ.2
  · intro r hr
    rw [LinearMap.mem_ker, altHexDualForm_apply, Fin.sum_univ_six] at hr
    simp only [altHexMultiplier_apply] at hr; norm_num at hr
    let α : Fin 6 → ℝ :=
      ![0, r 0, r 1 - r 0, r 2 - r 1 + r 0, r 3 - r 2 + r 1 - r 0, r 4 - r 3 + r 2 - r 1 + r 0]
    let v : Fin 6 → EuclideanSpace ℝ (Fin 2) :=
      fun j ↦ (2 : ℝ) • regHexagon (finRotate 6 j) - regHexagon j
    let Φ : Fin 6 → EuclideanSpace ℝ (Fin 2) :=
      fun j ↦ (6 * α j / ‖v j‖ ^ 2) • (-stdPlaneOrientation.rightAngleRotation (v j))
    have harea_Φ : ∀ j : Fin 6, stdPlaneOrientation.areaForm (Φ j) (v j) = 6 * α j := fun j ↦ by
      have hv : ‖v j‖ ^ 2 ≠ 0 :=
        pow_ne_zero 2 (norm_ne_zero_iff.mpr (two_smul_regHexagon_rotate_sub_ne_zero j))
      dsimp only [Φ]
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_neg, LinearMap.neg_apply,
        stdPlaneOrientation.areaForm_swap,
        ← stdPlaneOrientation.inner_rightAngleRotation_left (v j)
          (stdPlaneOrientation.rightAngleRotation (v j)),
        real_inner_self_eq_norm_sq, LinearIsometryEquiv.norm_map, neg_neg, div_mul_cancel₀ _ hv]
    let τ := (cellRT0ZeroFluxEquiv isStrictlyPosConvex_regHexagon
      zero_mem_interior_hull_regHexagon).symm Φ
    refine ⟨τ, ?_⟩; ext i
    let e : CellP0Space 6 := Pi.single i 1
    have hpair : cellZeroSkewConstraintMap isStrictlyPosConvex_regHexagon
        zero_mem_interior_hull_regHexagon τ i =
        reconFormB isStrictlyPosConvex_regHexagon zero_mem_interior_hull_regHexagon τ.1 e := by
      rw [reconFormB_eq_sum_cellZeroSkewConstraintMap, Finset.sum_eq_single i
        (fun j _ hji ↦ by simp [e, Pi.single_eq_of_ne hji])
        (fun hi ↦ (hi (Finset.mem_univ i)).elim)]; simp [e]
    rw [hpair, reconFormB_zeroFlux_eq]
    have hterm : ∀ j : Fin 6,
        stdPlaneOrientation.areaForm (Φ j) (zeroFluxSkewVec regHexagon 0 e j) =
          (e j + e ((finRotate 6).symm j)) * (6 * α j) :=
      fun j ↦ by rw [zeroFluxSkewVec_regHexagon_eq, map_smul, smul_eq_mul, harea_Φ j]
    simp_rw [hterm]
    obtain ⟨s0, s1, s2, s3, s4, s5⟩ := finRotate_six_symm_vals
    rw [Fin.sum_univ_six, s0, s1, s2, s3, s4, s5]
    fin_cases i <;> simp [e, α] <;> linarith

/-- Membership criterion for `LinearMap.range (cellZeroSkewConstraintMap ...)` on `(regHexagon, 0)`.
-/
theorem mem_range_cellZeroSkewConstraintMap_regHexagon_iff (r : CellP0Space 6) :
    r ∈ LinearMap.range (cellZeroSkewConstraintMap isStrictlyPosConvex_regHexagon
      zero_mem_interior_hull_regHexagon) ↔ ∑ i : Fin 6, altHexMultiplier i * r i = 0 := by
  rw [range_cellZeroSkewConstraintMap_regHexagon, LinearMap.mem_ker, altHexDualForm_apply]

/-- Only $5$ of the $6$ piecewise-constant skew-symmetry equations are linearly independent on
`(regHexagon, 0)`, despite $\dim \mathfrak{V}_0 = 12 > 6$. -/
theorem finrank_range_cellZeroSkewConstraintMap_regHexagon :
    Module.finrank ℝ (LinearMap.range (cellZeroSkewConstraintMap isStrictlyPosConvex_regHexagon
      zero_mem_interior_hull_regHexagon)) = 5 := by
  rw [range_cellZeroSkewConstraintMap_regHexagon, ker_altHexDualForm_finrank]

/-- The skew-symmetry constraint map on `(regHexagon, 0)` has a $1$-dimensional cokernel in
`CellP0Space 6`. -/
theorem finrank_coker_cellZeroSkewConstraintMap_regHexagon :
    Module.finrank ℝ (CellP0Space 6 ⧸ LinearMap.range (cellZeroSkewConstraintMap
      isStrictlyPosConvex_regHexagon zero_mem_interior_hull_regHexagon)) = 1 := by
  have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range (cellZeroSkewConstraintMap
    isStrictlyPosConvex_regHexagon zero_mem_interior_hull_regHexagon))
  rw [finrank_range_cellZeroSkewConstraintMap_regHexagon, Module.finrank_pi, Fintype.card_fin] at hq
  omega

/-- The homogeneous skew-symmetric subspace in $\mathfrak{V}_0$ on `(regHexagon, 0)` has dimension
$7 = 12 - 5$. -/
theorem finrank_ker_cellZeroSkewConstraintMap_regHexagon :
    Module.finrank ℝ (LinearMap.ker (cellZeroSkewConstraintMap isStrictlyPosConvex_regHexagon
      zero_mem_interior_hull_regHexagon)) = 7 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (cellZeroSkewConstraintMap isStrictlyPosConvex_regHexagon zero_mem_interior_hull_regHexagon)
  rw [finrank_range_cellZeroSkewConstraintMap_regHexagon, finrank_cellRT0ZeroSpace_regHexagon]
    at hrn
  omega

end SkewConstraintRank

/-! ### 3. Non-Uniqueness under Compression and Non-Existence under Balanced Tresca Shear -/

section CounterexamplesOnRegularHexagon

/-- Homogeneous inward unit-compression traction data $\mathbf{g}_i = -\mathbf{n}_{c,i}$ on
`regHexagon`. -/
def regHexCompressionData : Fin 6 → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ -cellSideOutwardNormal regHexagon i

/-- Definitional unfolding of `regHexCompressionData`. -/
theorem regHexCompressionData_def :
    regHexCompressionData = fun i : Fin 6 ↦ -cellSideOutwardNormal regHexagon i := rfl

/-- Pointwise evaluation of `regHexCompressionData`. -/
@[simp, grind =] theorem regHexCompressionData_apply (i : Fin 6) :
    regHexCompressionData i = -cellSideOutwardNormal regHexagon i := rfl

/-- For every scalar $c \in \mathbb{R}$, `(constBrokenRT0 6 (-1), c • altHexMultiplier)` solves
`IsReconstructionSolution` on `(regHexagon, 0)` under homogeneous compression. -/
theorem isReconstructionSolution_regHexCompressionData (c : ℝ) :
    IsReconstructionSolution isStrictlyPosConvex_regHexagon zero_mem_interior_hull_regHexagon
      regHexCompressionData (constBrokenRT0 6 (-1)) (c • altHexMultiplier) := by
  have hsymm : (-1 : Matrix (Fin 2) (Fin 2) ℝ).IsSymm := by
    ext r col; fin_cases r <;> fin_cases col <;> simp
  have hbdry : (fun i : Fin 6 ↦ WithLp.toLp 2 ((-1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec
      (cellSideOutwardNormal regHexagon i).ofLp)) = regHexCompressionData := by
    ext i r; simp [regHexCompressionData, Matrix.neg_mulVec, Matrix.one_mulVec]
  have h0 := isReconstructionSolution_constSymm
    isStrictlyPosConvex_regHexagon zero_mem_interior_hull_regHexagon hsymm
  rw [hbdry] at h0; refine ⟨h0.1, fun τ hτ ↦ ?_, h0.2.2⟩
  have ha0 : reconFormA isStrictlyPosConvex_regHexagon zero_mem_interior_hull_regHexagon
      (constBrokenRT0 6 (-1)) τ = 0 := by
    simp [reconFormA_eq_sum, constBrokenRT0_linearCoeff, LocalMatrixRT0.rowDiv_def]
  have hb_smul : reconFormB isStrictlyPosConvex_regHexagon zero_mem_interior_hull_regHexagon
      τ (c • altHexMultiplier) =
      c * reconFormB isStrictlyPosConvex_regHexagon zero_mem_interior_hull_regHexagon
        τ altHexMultiplier := by
    simp only [reconFormB_eq_sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [ha0, hb_smul, reconFormB_regHexagon_altHexMultiplier_eq_zero τ hτ, mul_zero, add_zero]

/-- Distinct scalars yield distinct multipliers `c • altHexMultiplier`. -/
theorem smul_altHexMultiplier_ne_of_ne {c₁ c₂ : ℝ} (hc : c₁ ≠ c₂) :
    c₁ • altHexMultiplier ≠ c₂ • altHexMultiplier := by
  intro heq
  have h0 : (c₁ • altHexMultiplier) 0 = (c₂ • altHexMultiplier) 0 := congrFun heq 0
  simp only [Pi.smul_apply, altHexMultiplier_apply, Fin.val_zero, pow_zero, smul_eq_mul,
    mul_one] at h0
  exact hc h0

/-- **Failure of Uniqueness under Homogeneous Compression on `regHexagon`**: every scalar
$c \in \mathbb{R}$ defines a distinct solution `(constBrokenRT0 6 (-1), c • altHexMultiplier)`, so
the solution set of `IsReconstructionSolution` is infinite. -/
theorem regHexagon_homogeneousCompression_infinite_solutions :
    (∀ c : ℝ,
      IsReconstructionSolution isStrictlyPosConvex_regHexagon zero_mem_interior_hull_regHexagon
        regHexCompressionData (constBrokenRT0 6 (-1)) (c • altHexMultiplier)) ∧
    (∀ {c₁ c₂ : ℝ}, c₁ ≠ c₂ → c₁ • altHexMultiplier ≠ c₂ • altHexMultiplier) ∧
    Set.Infinite {sp : BrokenCellRT0 6 × CellP0Space 6 |
      IsReconstructionSolution isStrictlyPosConvex_regHexagon zero_mem_interior_hull_regHexagon
        regHexCompressionData sp.1 sp.2} :=
  ⟨isReconstructionSolution_regHexCompressionData,
    fun hc ↦ smul_altHexMultiplier_ne_of_ne hc,
    Set.infinite_of_injective_forall_mem
      (f := fun c : ℝ ↦ (constBrokenRT0 6 (-1), c • altHexMultiplier))
      (fun _ _ heq ↦ by
        by_contra hne; exact smul_altHexMultiplier_ne_of_ne hne (congrArg Prod.snd heq))
      isReconstructionSolution_regHexCompressionData⟩

/-- Force-balanced, torque-balanced, compressive boundary tractions on `regHexagon` with alternating
tangential shear $\varepsilon (-1)^i R(\pi/2)\mathbf{n}_{c,i}$. -/
def regHexAlternatingShearData (ε : ℝ) : Fin 6 → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ -cellSideOutwardNormal regHexagon i +
    (ε * (-1 : ℝ) ^ (i : ℕ)) •
      stdPlaneOrientation.rightAngleRotation (cellSideOutwardNormal regHexagon i)

/-- Definitional unfolding of `regHexAlternatingShearData`. -/
theorem regHexAlternatingShearData_def (ε : ℝ) :
    regHexAlternatingShearData ε = fun i : Fin 6 ↦ -cellSideOutwardNormal regHexagon i +
      (ε * (-1 : ℝ) ^ (i : ℕ)) •
        stdPlaneOrientation.rightAngleRotation (cellSideOutwardNormal regHexagon i) := rfl

/-- Pointwise evaluation of `regHexAlternatingShearData`. -/
@[grind =] theorem regHexAlternatingShearData_apply (ε : ℝ) (i : Fin 6) :
    regHexAlternatingShearData ε i = -cellSideOutwardNormal regHexagon i +
      (ε * (-1 : ℝ) ^ (i : ℕ)) •
        stdPlaneOrientation.rightAngleRotation (cellSideOutwardNormal regHexagon i) := rfl

/-- Every side of `regHexagon` carries strictly compressive unit normal traction `-1` under
`regHexAlternatingShearData ε`. -/
@[simp] theorem inner_regHexAlternatingShearData_outwardNormal (ε : ℝ) (i : Fin 6) :
    ⟪regHexAlternatingShearData ε i, cellSideOutwardNormal regHexagon i⟫_ℝ = -1 := by
  have hn : ‖cellSideOutwardNormal regHexagon i‖ = 1 :=
    norm_cellSideOutwardNormal isStrictlyPosConvex_regHexagon i
  rw [regHexAlternatingShearData_apply, inner_add_left, inner_neg_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hn, stdPlaneOrientation.inner_rightAngleRotation_self]
  ring

/-- Strict normal compression `⟪regHexAlternatingShearData ε i, n_i⟫ < 0` on every side. -/
theorem inner_regHexAlternatingShearData_outwardNormal_neg (ε : ℝ) (i : Fin 6) :
    ⟪regHexAlternatingShearData ε i, cellSideOutwardNormal regHexagon i⟫_ℝ < 0 := by
  rw [inner_regHexAlternatingShearData_outwardNormal]; norm_num

/-- Signed tangential component of `regHexAlternatingShearData ε i` along
`rightAngleRotation (cellSideOutwardNormal regHexagon i)`. -/
theorem inner_regHexAlternatingShearData_tangent (ε : ℝ) (i : Fin 6) :
    ⟪regHexAlternatingShearData ε i,
      stdPlaneOrientation.rightAngleRotation (cellSideOutwardNormal regHexagon i)⟫_ℝ =
      ε * (-1 : ℝ) ^ (i : ℕ) := by
  have hn : ‖cellSideOutwardNormal regHexagon i‖ = 1 :=
    norm_cellSideOutwardNormal isStrictlyPosConvex_regHexagon i
  rw [regHexAlternatingShearData_apply, ← quarterTurn_def, inner_add_left, inner_neg_left,
    real_inner_smul_left, inner_self_quarterTurn, real_inner_self_eq_norm_sq, norm_quarterTurn, hn]
  ring

/-- Absolute tangential traction magnitude on side `i` equals `|ε|`. -/
theorem abs_inner_regHexAlternatingShearData_tangent (ε : ℝ) (i : Fin 6) :
    |⟪regHexAlternatingShearData ε i,
      stdPlaneOrientation.rightAngleRotation (cellSideOutwardNormal regHexagon i)⟫_ℝ| = |ε| := by
  rw [inner_regHexAlternatingShearData_tangent, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    mul_one]

/-- Euclidean norm of `tangentialVec (cellSideOutwardNormal regHexagon i)` on
`regHexAlternatingShearData ε i` equals `|ε|`. -/
@[simp] theorem norm_tangentialVec_regHexAlternatingShearData (ε : ℝ) (i : Fin 6) :
    ‖tangentialVec (cellSideOutwardNormal regHexagon i) (regHexAlternatingShearData ε i)‖ =
      |ε| := by
  rw [norm_tangentialVec (norm_cellSideOutwardNormal isStrictlyPosConvex_regHexagon i),
    quarterTurn_def, abs_inner_regHexAlternatingShearData_tangent]

/-- Whenever `|ε| ≤ s_T`, `regHexAlternatingShearData ε` satisfies `IsKinematicContact 0` and
`SatisfiesTrescaCriterion s_T 0` on every side of `regHexagon`. -/
theorem satisfiesTrescaCriterion_regHexAlternatingShearData {ε s_T : ℝ} (hε : |ε| ≤ s_T)
    (i : Fin 6) :
    IsKinematicContact 0
        ⟪regHexAlternatingShearData ε i, cellSideOutwardNormal regHexagon i⟫_ℝ ∧
      SatisfiesTrescaCriterion s_T 0
        (tangentialVec (cellSideOutwardNormal regHexagon i) (regHexAlternatingShearData ε i)) := by
  refine ⟨?_, satisfiesTrescaCriterion_iff.mpr ⟨fun _ ↦ ?_, fun h0 ↦ (h0 rfl).elim⟩⟩
  · rw [inner_regHexAlternatingShearData_outwardNormal]; exact isKinematicContact_stick_witness
  · rw [norm_tangentialVec_regHexAlternatingShearData]; exact hε

private lemma rightAngleRotation_cellSideOutwardNormal_regHexagon (i : Fin 6) :
    stdPlaneOrientation.rightAngleRotation (cellSideOutwardNormal regHexagon i) =
      regHexagon.edgeVec i := by
  rw [cellSideOutwardNormal_def, edgeLength_regHexagon i, inv_one, neg_one_smul, map_neg,
    stdPlaneOrientation.rightAngleRotation_rightAngleRotation, neg_neg]

/-- **Exact Force Balance** of `regHexAlternatingShearData ε` around `regHexagon`. -/
theorem sum_force_regHexAlternatingShearData (ε : ℝ) :
    ∑ i : Fin 6, regHexagon.edgeLength i • regHexAlternatingShearData ε i = 0 := by
  simp_rw [edgeLength_regHexagon, one_smul, regHexAlternatingShearData_apply,
    rightAngleRotation_cellSideOutwardNormal_regHexagon, Finset.sum_add_distrib]
  have hnorm_sum : ∑ i : Fin 6, -cellSideOutwardNormal regHexagon i = 0 := by
    have h1 : ∀ i : Fin 6, -cellSideOutwardNormal regHexagon i =
        stdPlaneOrientation.rightAngleRotation (regHexagon.edgeVec i) := fun i ↦ by
      rw [cellSideOutwardNormal_def, edgeLength_regHexagon i, inv_one, neg_one_smul, neg_neg]
    simp_rw [h1, ← map_sum, regHexagon.sum_edgeVec, map_zero]
  have hshear_sum : ∑ i : Fin 6, (ε * (-1 : ℝ) ^ (i : ℕ)) • regHexagon.edgeVec i = 0 := by
    obtain ⟨r0, r1, r2, r3, r4, r5⟩ := finRotate_six_vals
    ext j; rw [Fin.sum_univ_six]
    simp only [Polygon.edgeVec_def, vsub_eq_sub, r0, r1, r2, r3, r4, r5]
    fin_cases j <;> simp <;> ring
  rw [hnorm_sum, hshear_sum, add_zero]

/-- **Exact Torque Balance** of `regHexAlternatingShearData ε` around center `0` on `regHexagon`. -/
theorem sum_torque_regHexAlternatingShearData (ε : ℝ) :
    ∑ i : Fin 6, stdPlaneOrientation.areaForm (cellSideMidpoint regHexagon i - 0)
      (regHexagon.edgeLength i • regHexAlternatingShearData ε i) = 0 := by
  have hterm : ∀ i : Fin 6,
      stdPlaneOrientation.areaForm (cellSideMidpoint regHexagon i - 0)
        (regHexagon.edgeLength i • regHexAlternatingShearData ε i) =
        (Real.sqrt 3 / 2) * ε * (-1 : ℝ) ^ (i : ℕ) := fun i ↦ by
    have hn : ‖cellSideOutwardNormal regHexagon i‖ = 1 :=
      norm_cellSideOutwardNormal isStrictlyPosConvex_regHexagon i
    rw [cellSideMidpoint_regHexagon_sub_zero, edgeLength_regHexagon i, one_smul,
      regHexAlternatingShearData_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      map_add, map_neg, stdPlaneOrientation.areaForm_apply_self, neg_zero, zero_add,
      map_smul, smul_eq_mul, stdPlaneOrientation.areaForm_rightAngleRotation_right,
      real_inner_self_eq_norm_sq, hn]
    ring
  simp_rw [hterm]; rw [Fin.sum_univ_six]; norm_num

/-- Exact evaluation of `reconFormB` on the canonical boundary lift of
`regHexAlternatingShearData ε` paired with `altHexMultiplier`: it equals $-\sqrt{3}\,\varepsilon$.
-/
theorem reconFormB_dirichletLift_regHexAlternatingShearData (ε : ℝ) :
    reconFormB isStrictlyPosConvex_regHexagon zero_mem_interior_hull_regHexagon
      ((cellRT0EdgeFluxEquiv isStrictlyPosConvex_regHexagon
        zero_mem_interior_hull_regHexagon).symm (regHexAlternatingShearData ε, 0)).1
      altHexMultiplier = -Real.sqrt 3 * ε := by
  rw [reconFormB_dirichletLift_eq]
  have hsum_mid : ∀ i : Fin 6,
      (regHexagon i - 0) + (regHexagon (finRotate 6 i) - 0) =
        Real.sqrt 3 • cellSideOutwardNormal regHexagon i := fun i ↦ by
    have hm := cellSideMidpoint_regHexagon i
    rw [cellSideMidpoint_def, midpoint_eq_smul_add, invOf_eq_inv] at hm
    calc (regHexagon i - 0) + (regHexagon (finRotate 6 i) - 0)
        = (2 : ℝ) • ((2⁻¹ : ℝ) • (regHexagon i + regHexagon (finRotate 6 i))) := by module
      _ = (2 : ℝ) • ((Real.sqrt 3 / 2) • cellSideOutwardNormal regHexagon i) :=
            congrArg ((2 : ℝ) • ·) hm
      _ = Real.sqrt 3 • cellSideOutwardNormal regHexagon i := by
            rw [smul_smul, mul_div_cancel₀ _ two_ne_zero]
  have hterm : ∀ i : Fin 6,
      regHexagon.edgeLength i * altHexMultiplier i *
        stdPlaneOrientation.areaForm (regHexAlternatingShearData ε i)
          ((regHexagon i - 0) + (regHexagon (finRotate 6 i) - 0)) =
        -Real.sqrt 3 * ε := fun i ↦ by
    have hn : ‖cellSideOutwardNormal regHexagon i‖ = 1 :=
      norm_cellSideOutwardNormal isStrictlyPosConvex_regHexagon i
    have harea_rot : stdPlaneOrientation.areaForm
        (stdPlaneOrientation.rightAngleRotation (cellSideOutwardNormal regHexagon i))
        (cellSideOutwardNormal regHexagon i) = -1 := by
      rw [stdPlaneOrientation.areaForm_swap, stdPlaneOrientation.areaForm_rightAngleRotation_right,
        real_inner_self_eq_norm_sq, hn, one_pow]
    have hpow : (-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (i : ℕ) = 1 := by
      rw [← mul_pow, mul_neg_one, neg_neg, one_pow]
    rw [edgeLength_regHexagon i, altHexMultiplier_apply, hsum_mid i,
      regHexAlternatingShearData_apply, map_add, LinearMap.add_apply,
      map_neg, LinearMap.neg_apply, map_smul, stdPlaneOrientation.areaForm_apply_self,
      smul_zero, neg_zero, zero_add, map_smul, stdPlaneOrientation.areaForm.map_smul,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, harea_rot]
    linear_combination -Real.sqrt 3 * ε * hpow
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Non-vanishing of `reconFormB` on the Dirichlet lift of `regHexAlternatingShearData ε` against
`altHexMultiplier` whenever `ε ≠ 0`. -/
theorem reconFormB_dirichletLift_regHexAlternatingShearData_ne_zero {ε : ℝ} (hε : ε ≠ 0) :
    reconFormB isStrictlyPosConvex_regHexagon zero_mem_interior_hull_regHexagon
      ((cellRT0EdgeFluxEquiv isStrictlyPosConvex_regHexagon
        zero_mem_interior_hull_regHexagon).symm (regHexAlternatingShearData ε, 0)).1
      altHexMultiplier ≠ 0 := by
  rw [reconFormB_dirichletLift_regHexAlternatingShearData]
  exact mul_ne_zero (neg_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))) hε

/-- For every `ε ≠ 0`, `IsReconstructionSolution` on `(regHexagon, 0)` with boundary data
`regHexAlternatingShearData ε` has **no solution**. -/
theorem not_exists_isReconstructionSolution_regHexAlternatingShearData {ε : ℝ} (hε : ε ≠ 0) :
    ¬ ∃ (σ : BrokenCellRT0 6) (p : CellP0Space 6),
      IsReconstructionSolution isStrictlyPosConvex_regHexagon zero_mem_interior_hull_regHexagon
        (regHexAlternatingShearData ε) σ p := by
  rintro ⟨σ, p, hsol⟩
  exact reconFormB_dirichletLift_regHexAlternatingShearData_ne_zero hε
    (reconFormB_dirichletLift_eq_zero_of_isReconstructionSolution
      isStrictlyPosConvex_regHexagon zero_mem_interior_hull_regHexagon hsol
      zeroFluxSkewVec_regHexagon_altHexMultiplier)

/-- **Failure of Existence under Force-Balanced, Torque-Balanced, Compressive, Tresca-Admissible
Tractions on `regHexagon`**: for any `ε ≠ 0` with `|ε| ≤ s_T`, `regHexAlternatingShearData ε`
satisfies strict normal compression, the Tresca threshold bound, exact net force balance, and exact
net torque balance around `0`, yet admits no solution `(σ, p)` of `IsReconstructionSolution`. -/
theorem regHexagon_balancedTresca_no_solution {ε s_T : ℝ} (hε : ε ≠ 0) (hTresca : |ε| ≤ s_T) :
    (∀ i : Fin 6,
      ⟪regHexAlternatingShearData ε i, cellSideOutwardNormal regHexagon i⟫_ℝ = -1) ∧
    (∀ i : Fin 6,
      ‖tangentialVec (cellSideOutwardNormal regHexagon i) (regHexAlternatingShearData ε i)‖ = |ε| ∧
        ‖tangentialVec (cellSideOutwardNormal regHexagon i) (regHexAlternatingShearData ε i)‖ ≤
          s_T ∧
        SatisfiesTrescaCriterion s_T 0
          (tangentialVec (cellSideOutwardNormal regHexagon i) (regHexAlternatingShearData ε i))) ∧
    (∑ i : Fin 6, regHexagon.edgeLength i • regHexAlternatingShearData ε i = 0) ∧
    (∑ i : Fin 6, stdPlaneOrientation.areaForm (cellSideMidpoint regHexagon i - 0)
      (regHexagon.edgeLength i • regHexAlternatingShearData ε i) = 0) ∧
    reconFormB isStrictlyPosConvex_regHexagon zero_mem_interior_hull_regHexagon
      ((cellRT0EdgeFluxEquiv isStrictlyPosConvex_regHexagon
        zero_mem_interior_hull_regHexagon).symm (regHexAlternatingShearData ε, 0)).1
      altHexMultiplier ≠ 0 ∧
    ¬ ∃ (σ : BrokenCellRT0 6) (p : CellP0Space 6),
      IsReconstructionSolution isStrictlyPosConvex_regHexagon zero_mem_interior_hull_regHexagon
        (regHexAlternatingShearData ε) σ p :=
  ⟨inner_regHexAlternatingShearData_outwardNormal ε,
    fun i ↦ ⟨norm_tangentialVec_regHexAlternatingShearData ε i,
      (norm_tangentialVec_regHexAlternatingShearData ε i).le.trans hTresca,
      (satisfiesTrescaCriterion_regHexAlternatingShearData hTresca i).2⟩,
    sum_force_regHexAlternatingShearData ε,
    sum_torque_regHexAlternatingShearData ε,
    reconFormB_dirichletLift_regHexAlternatingShearData_ne_zero hε,
    not_exists_isReconstructionSolution_regHexAlternatingShearData hε⟩

/-- Concrete parameter-free specialization of `regHexagon_balancedTresca_no_solution` at `ε = 1`
and `s_T = 1`. -/
theorem regHexagon_unitTresca_no_solution_witness :
    (∀ i : Fin 6,
      ⟪regHexAlternatingShearData 1 i, cellSideOutwardNormal regHexagon i⟫_ℝ = -1) ∧
    (∀ i : Fin 6,
      SatisfiesTrescaCriterion 1 0
        (tangentialVec (cellSideOutwardNormal regHexagon i) (regHexAlternatingShearData 1 i))) ∧
    (∑ i : Fin 6, regHexagon.edgeLength i • regHexAlternatingShearData 1 i = 0) ∧
    (∑ i : Fin 6, stdPlaneOrientation.areaForm (cellSideMidpoint regHexagon i - 0)
      (regHexagon.edgeLength i • regHexAlternatingShearData 1 i) = 0) ∧
    ¬ ∃ (σ : BrokenCellRT0 6) (p : CellP0Space 6),
      IsReconstructionSolution isStrictlyPosConvex_regHexagon zero_mem_interior_hull_regHexagon
        (regHexAlternatingShearData 1) σ p := by
  have h := regHexagon_balancedTresca_no_solution (ε := 1) (s_T := 1) one_ne_zero (by norm_num)
  exact ⟨h.1, fun i ↦ (h.2.1 i).2.2, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩

end CounterexamplesOnRegularHexagon

/-! ### 4. Inf-Sup Nondegeneracy and Well-Posedness on the Asymmetric Six-Sided Cell -/

section AsymmetricHexagonWellPosedness

/-- Asymmetric six-vertex convex cell in $\mathbb{R}^2$ with vertices $(0,0)$, $(2,0)$,
$(5/2,2)$, $(3/2,7/2)$, $(1/2,3)$, and $(-1/2,3/2)$. -/
def fig4Hexagon : Polygon (EuclideanSpace ℝ (Fin 2)) 6 :=
  ⟨![!₂[0, 0], !₂[2, 0], !₂[5 / 2, 2], !₂[3 / 2, 7 / 2], !₂[2⁻¹, 3], !₂[-2⁻¹, 3 / 2]]⟩

/-- Definitional unfolding of `fig4Hexagon`. -/
theorem fig4Hexagon_def :
    fig4Hexagon =
      ⟨![!₂[0, 0], !₂[2, 0], !₂[5 / 2, 2], !₂[3 / 2, 7 / 2], !₂[2⁻¹, 3], !₂[-2⁻¹, 3 / 2]]⟩ := rfl

/-- Vertex barycenter $\mathbf{x}_c = (1, 5/3)$ of `fig4Hexagon`. -/
def fig4Center : EuclideanSpace ℝ (Fin 2) := !₂[1, 5 / 3]

/-- Definitional unfolding of `fig4Center`. -/
theorem fig4Center_def : fig4Center = !₂[1, 5 / 3] := rfl

@[simp] private lemma fig4Hexagon_zero : fig4Hexagon 0 = !₂[0, 0] := rfl
@[simp] private lemma fig4Hexagon_one : fig4Hexagon 1 = !₂[2, 0] := rfl
@[simp] private lemma fig4Hexagon_two : fig4Hexagon 2 = !₂[5 / 2, 2] := rfl
@[simp] private lemma fig4Hexagon_three : fig4Hexagon 3 = !₂[3 / 2, 7 / 2] := rfl
@[simp] private lemma fig4Hexagon_four : fig4Hexagon 4 = !₂[2⁻¹, 3] := rfl
@[simp] private lemma fig4Hexagon_five : fig4Hexagon 5 = !₂[-2⁻¹, 3 / 2] := rfl

/-- Strict positive convexity of `fig4Hexagon`. -/
theorem isStrictlyPosConvex_fig4Hexagon :
    fig4Hexagon.IsStrictlyPosConvex stdPlaneOrientation := by
  refine ⟨by decide, fun i k hki hkr ↦ ?_⟩
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub]
  fin_cases i <;> fin_cases k
  all_goals first
    | exact (hki rfl).elim
    | exact (hkr (by decide)).elim
    | { simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, finRotate_apply,
          Fin.reduceAdd, fig4Hexagon_zero, fig4Hexagon_one, fig4Hexagon_two, fig4Hexagon_three,
          fig4Hexagon_four, fig4Hexagon_five, PiLp.sub_apply, stdPlaneOrientation_areaForm_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num }

/-- `fig4Center` equals `6⁻¹ • ∑ i : Fin 6, fig4Hexagon i`. -/
theorem six_inv_smul_sum_fig4Hexagon :
    (6 : ℝ)⁻¹ • ∑ i : Fin 6, fig4Hexagon i = fig4Center := by
  ext j; rw [Fin.sum_univ_six]; fin_cases j <;> simp [fig4Center] <;> norm_num

/-- `fig4Center` equals the vertex centroid `(Finset.univ : Finset (Fin 6)).centroid ℝ fig4Hexagon`.
-/
theorem centroid_fig4Hexagon_eq_fig4Center :
    (Finset.univ : Finset (Fin 6)).centroid ℝ fig4Hexagon = fig4Center := by
  rw [Finset.univ.centroid_eq_centerMass Finset.univ_nonempty,
    Finset.centerMass_eq_of_sum_1 _ _
      (Finset.univ.sum_centroidWeights_eq_one_of_nonempty ℝ Finset.univ_nonempty)]
  simpa [Finset.centroidWeights_apply, ← Finset.smul_sum] using six_inv_smul_sum_fig4Hexagon

/-- `fig4Center` lies strictly in the interior of `fig4Hexagon.hull ℝ`. -/
theorem fig4Center_mem_interior_hull : fig4Center ∈ interior (fig4Hexagon.hull ℝ) :=
  centroid_fig4Hexagon_eq_fig4Center ▸ isStrictlyPosConvex_fig4Hexagon.centroid_mem_interior_hull

/-- **Inf-Sup Nondegeneracy on `(fig4Hexagon, fig4Center)`**: the adjoint skew-vector system
`zeroFluxSkewVec fig4Hexagon fig4Center q = 0` has only the trivial solution `q = 0`. -/
theorem isInfSupNondegenerate_fig4Hexagon :
    IsInfSupNondegenerate isStrictlyPosConvex_fig4Hexagon fig4Center_mem_interior_hull := by
  rw [isInfSupNondegenerate_iff_zeroFluxSkewVec]; intro q hz
  obtain ⟨r0, _, _, _, _, _⟩ := finRotate_six_vals
  obtain ⟨s0, s1, s2, s3, s4, _⟩ := finRotate_six_symm_vals
  have hz0_x : (zeroFluxSkewVec fig4Hexagon fig4Center q 0) 0 = 0 := by rw [hz 0]; rfl
  have hz0_y : (zeroFluxSkewVec fig4Hexagon fig4Center q 0) 1 = 0 := by rw [hz 0]; rfl
  rw [zeroFluxSkewVec_def, r0, s0] at hz0_x hz0_y
  simp only [fig4Hexagon_zero, fig4Hexagon_one, fig4Hexagon_five, fig4Center_def,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hz0_x hz0_y
  have hq0 : q 0 = 0 := by linarith
  have hq5 : q 5 = 0 := by linarith
  have hc1 := fanVolume_mul_eq_neg_prev_of_zeroFluxSkewVec_eq_zero
    isStrictlyPosConvex_fig4Hexagon fig4Center_mem_interior_hull (hz 1)
  have hc2 := fanVolume_mul_eq_neg_prev_of_zeroFluxSkewVec_eq_zero
    isStrictlyPosConvex_fig4Hexagon fig4Center_mem_interior_hull (hz 2)
  have hc3 := fanVolume_mul_eq_neg_prev_of_zeroFluxSkewVec_eq_zero
    isStrictlyPosConvex_fig4Hexagon fig4Center_mem_interior_hull (hz 3)
  have hc4 := fanVolume_mul_eq_neg_prev_of_zeroFluxSkewVec_eq_zero
    isStrictlyPosConvex_fig4Hexagon fig4Center_mem_interior_hull (hz 4)
  rw [s1, hq0, mul_zero] at hc1
  have hq1 : q 1 = 0 := (mul_eq_zero.mp hc1).resolve_left
    (fanCellTriangle_volume_pos isStrictlyPosConvex_fig4Hexagon fig4Center_mem_interior_hull 1).ne'
  rw [s2, hq1, mul_zero] at hc2
  have hq2 : q 2 = 0 := (mul_eq_zero.mp hc2).resolve_left
    (fanCellTriangle_volume_pos isStrictlyPosConvex_fig4Hexagon fig4Center_mem_interior_hull 2).ne'
  rw [s3, hq2, mul_zero] at hc3
  have hq3 : q 3 = 0 := (mul_eq_zero.mp hc3).resolve_left
    (fanCellTriangle_volume_pos isStrictlyPosConvex_fig4Hexagon fig4Center_mem_interior_hull 3).ne'
  rw [s4, hq3, mul_zero] at hc4
  have hq4 : q 4 = 0 := (mul_eq_zero.mp hc4).resolve_left
    (fanCellTriangle_volume_pos isStrictlyPosConvex_fig4Hexagon fig4Center_mem_interior_hull 4).ne'
  ext i; fin_cases i <;> assumption

/-- On `(fig4Hexagon, fig4Center)`, `cellZeroSkewConstraintMap` is surjective onto `CellP0Space 6`.
-/
theorem surjective_cellZeroSkewConstraintMap_fig4Hexagon :
    Function.Surjective
      (cellZeroSkewConstraintMap isStrictlyPosConvex_fig4Hexagon fig4Center_mem_interior_hull) :=
  (isInfSupNondegenerate_iff_surjective_cellZeroSkewConstraintMap
    isStrictlyPosConvex_fig4Hexagon fig4Center_mem_interior_hull).mp
    isInfSupNondegenerate_fig4Hexagon

/-- Full rank (`= 6`) of `cellZeroSkewConstraintMap` on `(fig4Hexagon, fig4Center)`. -/
theorem finrank_range_cellZeroSkewConstraintMap_fig4Hexagon :
    Module.finrank ℝ
      (LinearMap.range
        (cellZeroSkewConstraintMap isStrictlyPosConvex_fig4Hexagon
          fig4Center_mem_interior_hull)) = 6 := by
  rw [LinearMap.range_eq_top.mpr surjective_cellZeroSkewConstraintMap_fig4Hexagon, finrank_top,
    Module.finrank_pi, Fintype.card_fin]

/-- Quantitative LBB inf-sup positivity on `(fig4Hexagon, fig4Center)`. -/
theorem exists_pos_infSup_fig4Hexagon :
    ∃ β > 0, ∀ q : CellP0Space 6,
      ∃ τ ∈ CellRT0ZeroSpace isStrictlyPosConvex_fig4Hexagon fig4Center_mem_interior_hull,
        τ ≠ 0 ∧
        β * hDivCellNorm fig4Hexagon
            (evalCellRT0 isStrictlyPosConvex_fig4Hexagon fig4Center_mem_interior_hull τ)
            (divCellRT0 isStrictlyPosConvex_fig4Hexagon fig4Center_mem_interior_hull τ) *
          l2CellP0Norm isStrictlyPosConvex_fig4Hexagon fig4Center_mem_interior_hull q ≤
          reconFormB isStrictlyPosConvex_fig4Hexagon fig4Center_mem_interior_hull τ q :=
  (isInfSupNondegenerate_iff_exists_pos_infSup
    isStrictlyPosConvex_fig4Hexagon fig4Center_mem_interior_hull).mp
    isInfSupNondegenerate_fig4Hexagon

/-- **Mixed Stress Reconstruction Well-Posedness on `(fig4Hexagon, fig4Center)`**: for every
boundary traction datum `bdryData : Fin 6 → EuclideanSpace ℝ (Fin 2)`, `IsReconstructionSolution`
admits a unique solution pair `(σ, p) ∈ BrokenCellRT0 6 × CellP0Space 6`. -/
theorem existsUnique_isReconstructionSolution_fig4Hexagon
    (bdryData : Fin 6 → EuclideanSpace ℝ (Fin 2)) :
    ∃! sp : BrokenCellRT0 6 × CellP0Space 6,
      IsReconstructionSolution isStrictlyPosConvex_fig4Hexagon fig4Center_mem_interior_hull
        bdryData sp.1 sp.2 :=
  (existsUnique_isReconstructionSolution_iff
    isStrictlyPosConvex_fig4Hexagon fig4Center_mem_interior_hull).mp
    isInfSupNondegenerate_fig4Hexagon bdryData

end AsymmetricHexagonWellPosedness

end Papers.arxiv_2510_13021

end
