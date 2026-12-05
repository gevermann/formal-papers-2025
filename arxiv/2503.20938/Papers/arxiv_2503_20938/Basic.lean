module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Díaz Fuentes, J. Estrada Sarlabous, V.
   Hernández Mederos, "ConicCurv: A curvature estimation algorithm for planar polygons",
   arXiv:2503.20938v1, https://arxiv.org/abs/2503.20938. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.PlanarCurve
public import PaperLib.Geometry.Euclidean.ProjectiveConic
public import PaperLib.Geometry.Polygon.OrientedArea
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Signed Triangle Area, Projective Duality, Pascal's Theorem Erratum, and ABFH Tangents

Foundational geometric constructions and theorems for the ConicCurv algorithm (`arXiv:2503.20938v1`,
Sections 2.1 and 3) under standard Lean axioms:

* **Clockwise-positive signed triangle area** (`signedAreaCW`): algebraic determinant area,
  bridges to `EuclideanGeometry.planarCross`, `EuclideanGeometry.affineToProj`,
  `Polygon.coordAreaForm`, `Polygon.homogTriangleDet`, `Polygon.orientedTriangleArea`, and
  `Polygon.signedArea`; cyclic/swap symmetries, collinearity characterization, and invariance
  under translations, $SA(2)$, and $SE(2)$.
* **Projective join/meet and general position** (`projLine`, `dehomog`, `NoThreeCollinear`,
  `InGeneralPosition`): homogeneous line joining two affine points via `crossProduct`, incidence,
  nonvanishing, and collinearity equivalence.
* **Pascal's theorem erratum and repair**: concrete 6-point parabola counterexample
  (`pascal2_source_counterexample`) to the literal source formulation (missing conic hypothesis and
  index pairing shift) and the repaired projective/affine theorem (`pascal2_repaired`) via
  `EuclideanGeometry.pascal_theorem`.
* **ABFH 5-point tangent estimator**: homogeneous and affine `abfhTangentLine`, center-point
  incidence, general projective and affine covariance (`abfhTangentLine_affine_covariant`),
  Veronese polynomial identity, exact conic-tangent reproduction
  (`abfhTangentLine_isTangentToConic_of_isOnConic`), and closed/open polygon extensions.

## Source correspondence

* Section 2.1 ("Pascal's theorem and tangent estimation"): `projLine`, `NoThreeCollinear`,
  `InGeneralPosition`, `pascal2_source_counterexample`, `pascal2_repaired`,
  `abfhHomogTangentLine`, `abfhTangentLine`, `abfhTangentLine_passes_center`,
  `abfhTangentLine_affine_covariant`, `abfhTangentLine_eq_smul_mulVec_of_isOnConic`,
  `abfhTangentLine_isTangentToConic_of_isOnConic`, `abfhClosedPolygonTangentLines`,
  `abfhOpenPolygonTangentLines`.
* Section 3 ("Curvature computation"): `signedAreaCW` and its $SA(2)$/$SE(2)$ invariance laws.

## Formalization Notes

* Section 2.1, Theorem `theo:Pascal2`: the source omits the hypothesis that the six points lie on
  a conic and writes `c_i = L_{P_i, P_{i+1}} ∧ L_{P_{i-2}, P_{i+2}}` (omitting `P_{i+3}`); both
  are witnessed by `pascal2_source_counterexample` and repaired in `pascal2_repaired`.
-/

@[expose] public section

namespace Papers.arxiv_2503_20938

open Matrix
open scoped Matrix

/-! ### Section 1: Clockwise-Positive Signed Triangle Area -/

section SignedAreaCW

/-- Clockwise-positive signed area of the triangle `(P₁, P₂, P₃)` in `EuclideanSpace ℝ (Fin 2)`,
matching `-planarCross (P₂ - P₁) (P₃ - P₁) / 2`. It is positive when `(P₁, P₂, P₃)` is traversed
clockwise. -/
noncomputable def signedAreaCW (P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((P₁ 1 - P₂ 1) * (P₁ 0 - P₃ 0) - (P₁ 0 - P₂ 0) * (P₁ 1 - P₃ 1)) / 2

/-- Definitional unfolding of `signedAreaCW`. -/
theorem signedAreaCW_def (P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)) :
    signedAreaCW P₁ P₂ P₃ =
      ((P₁ 1 - P₂ 1) * (P₁ 0 - P₃ 0) - (P₁ 0 - P₂ 0) * (P₁ 1 - P₃ 1)) / 2 := rfl

/-- `signedAreaCW` equals minus one-half of the counterclockwise `EuclideanGeometry.planarCross`
of the edge vectors from `P₁`. -/
theorem signedAreaCW_eq_neg_half_planarCross (P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)) :
    signedAreaCW P₁ P₂ P₃ = -EuclideanGeometry.planarCross (P₂ - P₁) (P₃ - P₁) / 2 := by
  rw [signedAreaCW_def, EuclideanGeometry.planarCross_def]
  simp only [PiLp.sub_apply]
  ring

/-- `signedAreaCW` equals minus one-half of the $3 \times 3$ homogeneous affine determinant. -/
theorem signedAreaCW_eq_neg_half_det_affineToProj (P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)) :
    signedAreaCW P₁ P₂ P₃ =
      -Matrix.det
        ![EuclideanGeometry.affineToProj P₁,
          EuclideanGeometry.affineToProj P₂,
          EuclideanGeometry.affineToProj P₃] / 2 := by
  rw [signedAreaCW_def, EuclideanGeometry.det_affineToProj]
  ring

/-- Bridge from `signedAreaCW` to `-Polygon.coordAreaForm ℝ (P₂.ofLp - P₁.ofLp)
(P₃.ofLp - P₁.ofLp) / 2`. -/
theorem signedAreaCW_eq_neg_half_coordAreaForm (P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)) :
    signedAreaCW P₁ P₂ P₃ =
      -Polygon.coordAreaForm ℝ (P₂.ofLp - P₁.ofLp) (P₃.ofLp - P₁.ofLp) / 2 := by
  rw [signedAreaCW_def, Polygon.coordAreaForm_apply]
  simp only [Pi.sub_apply]
  change ((P₁.ofLp 1 - P₂.ofLp 1) * (P₁.ofLp 0 - P₃.ofLp 0) -
    (P₁.ofLp 0 - P₂.ofLp 0) * (P₁.ofLp 1 - P₃.ofLp 1)) / 2 = _
  ring

/-- Bridge from `signedAreaCW` to `-Polygon.homogTriangleDet / 2`. -/
theorem signedAreaCW_eq_neg_half_homogTriangleDet (P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)) :
    signedAreaCW P₁ P₂ P₃ =
      -Polygon.homogTriangleDet ![P₁ 0, P₁ 1, 1] ![P₂ 0, P₂ 1, 1] ![P₃ 0, P₃ 1, 1] / 2 := by
  rw [signedAreaCW_def, Polygon.homogTriangleDet_eq_poly]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Bridge from `signedAreaCW` to `-Polygon.orientedTriangleArea`. -/
theorem signedAreaCW_eq_neg_orientedTriangleArea (P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)) :
    signedAreaCW P₁ P₂ P₃ = -Polygon.orientedTriangleArea P₁.ofLp P₂.ofLp P₃.ofLp := by
  rw [signedAreaCW_eq_neg_half_homogTriangleDet,
    Polygon.orientedTriangleArea_eq_half_homogTriangleDet]
  change -Polygon.homogTriangleDet ![P₁.ofLp 0, P₁.ofLp 1, 1] ![P₂.ofLp 0, P₂.ofLp 1, 1]
    ![P₃.ofLp 0, P₃.ofLp 1, 1] / 2 = _
  ring

/-- Cyclic permutation invariance of `signedAreaCW`. -/
theorem signedAreaCW_cycle (P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)) :
    signedAreaCW P₂ P₃ P₁ = signedAreaCW P₁ P₂ P₃ := by simp only [signedAreaCW_def]; ring

/-- Swapping the first two vertices negates `signedAreaCW`. -/
theorem signedAreaCW_swap_left (P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)) :
    signedAreaCW P₂ P₁ P₃ = -signedAreaCW P₁ P₂ P₃ := by simp only [signedAreaCW_def]; ring

/-- Swapping the last two vertices negates `signedAreaCW`. -/
theorem signedAreaCW_swap_right (P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)) :
    signedAreaCW P₁ P₃ P₂ = -signedAreaCW P₁ P₂ P₃ := by simp only [signedAreaCW_def]; ring

/-- `signedAreaCW` vanishes when the first two vertices coincide. -/
@[simp, grind =]
theorem signedAreaCW_self_left (P Q : EuclideanSpace ℝ (Fin 2)) :
    signedAreaCW P P Q = 0 := by simp only [signedAreaCW_def]; ring

/-- `signedAreaCW` vanishes when the last two vertices coincide. -/
@[simp, grind =]
theorem signedAreaCW_self_right (P Q : EuclideanSpace ℝ (Fin 2)) :
    signedAreaCW P Q Q = 0 := by simp only [signedAreaCW_def]; ring

/-- `signedAreaCW` vanishes when the first and third vertices coincide. -/
@[simp, grind =]
theorem signedAreaCW_self_outer (P Q : EuclideanSpace ℝ (Fin 2)) :
    signedAreaCW P Q P = 0 := by simp only [signedAreaCW_def]; ring

/-- `signedAreaCW P₁ P₂ P₃ = 0` iff `{P₁, P₂, P₃}` are collinear in `ℝ²`. -/
theorem signedAreaCW_eq_zero_iff_collinear (P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)) :
    signedAreaCW P₁ P₂ P₃ = 0 ↔
      Collinear ℝ ({P₁, P₂, P₃} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [signedAreaCW_eq_neg_half_det_affineToProj,
    ← EuclideanGeometry.affineToProj_det_eq_zero_iff_collinear]
  exact ⟨fun h ↦ by linarith, fun h ↦ by simp [h]⟩

/-- Translation invariance of `signedAreaCW`. -/
@[simp]
theorem signedAreaCW_add_const (P₁ P₂ P₃ v : EuclideanSpace ℝ (Fin 2)) :
    signedAreaCW (P₁ + v) (P₂ + v) (P₃ + v) = signedAreaCW P₁ P₂ P₃ := by
  simp only [signedAreaCW_def, PiLp.add_apply]; ring

/-- General affine scaling of `signedAreaCW`: an affine map `x ↦ M x + v` scales `signedAreaCW`
by `M.det`. -/
theorem signedAreaCW_affineMap (M : Matrix (Fin 2) (Fin 2) ℝ)
    (P₁ P₂ P₃ v : EuclideanSpace ℝ (Fin 2)) :
    signedAreaCW (WithLp.toLp 2 (M.mulVec P₁.ofLp) + v)
      (WithLp.toLp 2 (M.mulVec P₂.ofLp) + v)
      (WithLp.toLp 2 (M.mulVec P₃.ofLp) + v) =
      M.det * signedAreaCW P₁ P₂ P₃ := by
  rw [signedAreaCW_add_const]
  simp only [signedAreaCW_def, Matrix.det_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  change ((M 1 0 * P₁.ofLp 0 + M 1 1 * P₁.ofLp 1 - (M 1 0 * P₂.ofLp 0 + M 1 1 * P₂.ofLp 1)) *
      (M 0 0 * P₁.ofLp 0 + M 0 1 * P₁.ofLp 1 - (M 0 0 * P₃.ofLp 0 + M 0 1 * P₃.ofLp 1)) -
    (M 0 0 * P₁.ofLp 0 + M 0 1 * P₁.ofLp 1 - (M 0 0 * P₂.ofLp 0 + M 0 1 * P₂.ofLp 1)) *
      (M 1 0 * P₁.ofLp 0 + M 1 1 * P₁.ofLp 1 - (M 1 0 * P₃.ofLp 0 + M 1 1 * P₃.ofLp 1))) / 2 =
    (M 0 0 * M 1 1 - M 0 1 * M 1 0) *
      (((P₁.ofLp 1 - P₂.ofLp 1) * (P₁.ofLp 0 - P₃.ofLp 0) -
        (P₁.ofLp 0 - P₂.ofLp 0) * (P₁.ofLp 1 - P₃.ofLp 1)) / 2)
  ring

/-- $SA(2)$ invariance of `signedAreaCW`: unimodular affine maps (`M.det = 1`) preserve
`signedAreaCW`. -/
theorem signedAreaCW_linearMap_of_det_eq_one {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det = 1)
    (P₁ P₂ P₃ v : EuclideanSpace ℝ (Fin 2)) :
    signedAreaCW (WithLp.toLp 2 (M.mulVec P₁.ofLp) + v)
      (WithLp.toLp 2 (M.mulVec P₂.ofLp) + v)
      (WithLp.toLp 2 (M.mulVec P₃.ofLp) + v) =
      signedAreaCW P₁ P₂ P₃ := by
  rw [signedAreaCW_affineMap, hM, one_mul]

/-- $SE(2)$ rotation invariance of `signedAreaCW` (`x ↦ EuclideanGeometry.planarRot φ x`). -/
@[simp]
theorem signedAreaCW_planarRot_zero (φ : ℝ) (P₁ P₂ P₃ : EuclideanSpace ℝ (Fin 2)) :
    signedAreaCW (EuclideanGeometry.planarRot φ P₁)
      (EuclideanGeometry.planarRot φ P₂)
      (EuclideanGeometry.planarRot φ P₃) =
      signedAreaCW P₁ P₂ P₃ := by
  rw [signedAreaCW_eq_neg_half_planarCross, signedAreaCW_eq_neg_half_planarCross,
    ← map_sub, ← map_sub, EuclideanGeometry.planarCross_planarRot]

/-- $SE(2)$ invariance of `signedAreaCW` under direct rigid motions
`x ↦ EuclideanGeometry.planarRot φ x + v`. -/
theorem signedAreaCW_planarRot (φ : ℝ) (P₁ P₂ P₃ v : EuclideanSpace ℝ (Fin 2)) :
    signedAreaCW (EuclideanGeometry.planarRot φ P₁ + v)
      (EuclideanGeometry.planarRot φ P₂ + v)
      (EuclideanGeometry.planarRot φ P₃ + v) =
      signedAreaCW P₁ P₂ P₃ := by
  rw [signedAreaCW_add_const, signedAreaCW_planarRot_zero]

/-- Non-vacuity witness: the clockwise triangle `(0, 0), (0, 1), (1, 0)` has
`signedAreaCW = 1 / 2 > 0`. -/
theorem signedAreaCW_clockwise_triangle_pos :
    let P₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    let P₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let P₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    signedAreaCW P₁ P₂ P₃ = 1 / 2 ∧ 0 < signedAreaCW P₁ P₂ P₃ := by
  dsimp only
  simp only [signedAreaCW_def]
  change (((0 - 1 : ℝ) * (0 - 1) - (0 - 0) * (0 - 0)) / 2 = 1 / 2) ∧
    (0 < ((0 - 1 : ℝ) * (0 - 1) - (0 - 0) * (0 - 0)) / 2)
  norm_num

end SignedAreaCW

/-! ### Section 2: Projective Join/Meet and General Position -/

section ProjectiveJoinAndGeneralPosition

/-- The homogeneous line joining two affine points `P` and `Q` in `ℝ²`, given by the 3D cross
product of their homogeneous embeddings `EuclideanGeometry.affineToProj`. -/
def projLine (P Q : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ :=
  EuclideanGeometry.affineToProj P ⨯₃ EuclideanGeometry.affineToProj Q

/-- Definitional unfolding of `projLine`. -/
theorem projLine_def (P Q : EuclideanSpace ℝ (Fin 2)) :
    projLine P Q = EuclideanGeometry.affineToProj P ⨯₃ EuclideanGeometry.affineToProj Q := rfl

/-- Explicit coordinates of `projLine P Q`. -/
theorem projLine_apply (P Q : EuclideanSpace ℝ (Fin 2)) :
    projLine P Q = ![P 1 - Q 1, Q 0 - P 0, P 0 * Q 1 - P 1 * Q 0] := by
  ext i
  fin_cases i <;> simp [projLine_def, cross_apply, EuclideanGeometry.affineToProj_def]

/-- Antisymmetry of `projLine`. -/
theorem projLine_antisymm (P Q : EuclideanSpace ℝ (Fin 2)) :
    projLine P Q = -projLine Q P := by rw [projLine_def, projLine_def, cross_anticomm]

/-- Self-join vanishes identically. -/
@[simp, grind =]
theorem projLine_self (P : EuclideanSpace ℝ (Fin 2)) :
    projLine P P = 0 := by rw [projLine_def, cross_self]

/-- The point `P` lies on `projLine P Q`. -/
@[simp, grind =]
theorem projLine_dotProduct_left (P Q : EuclideanSpace ℝ (Fin 2)) :
    dotProduct (projLine P Q) (EuclideanGeometry.affineToProj P) = 0 := by
  rw [projLine_def, dotProduct_comm, dot_self_cross]

/-- The point `Q` lies on `projLine P Q`. -/
@[simp, grind =]
theorem projLine_dotProduct_right (P Q : EuclideanSpace ℝ (Fin 2)) :
    dotProduct (projLine P Q) (EuclideanGeometry.affineToProj Q) = 0 := by
  rw [projLine_def, dotProduct_comm, dot_cross_self]

/-- `projLine P Q = 0` iff `P = Q`. -/
@[simp, grind =]
theorem projLine_eq_zero_iff (P Q : EuclideanSpace ℝ (Fin 2)) :
    projLine P Q = 0 ↔ P = Q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ projLine_self P⟩
  ext i
  fin_cases i
  · have h1 : projLine P Q 1 = 0 := congrFun h 1
    rw [projLine_apply] at h1; exact (sub_eq_zero.mp h1).symm
  · have h0 : projLine P Q 0 = 0 := congrFun h 0
    rw [projLine_apply] at h0; exact sub_eq_zero.mp h0

/-- Distinct affine points determine a nonzero homogeneous line. -/
theorem projLine_ne_zero_of_ne {P Q : EuclideanSpace ℝ (Fin 2)} (h : P ≠ Q) :
    projLine P Q ≠ 0 := by rwa [ne_eq, projLine_eq_zero_iff]

/-- A third affine point `R` lies on `projLine P Q` iff `{P, Q, R}` are collinear. -/
theorem projLine_affineToProj_dotProduct_eq_zero_iff_collinear
    (P Q R : EuclideanSpace ℝ (Fin 2)) :
    dotProduct (projLine P Q) (EuclideanGeometry.affineToProj R) = 0 ↔
      Collinear ℝ ({P, Q, R} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [← EuclideanGeometry.affineToProj_det_eq_zero_iff_collinear, projLine_def]
  have hdet : dotProduct (EuclideanGeometry.affineToProj P ⨯₃ EuclideanGeometry.affineToProj Q)
      (EuclideanGeometry.affineToProj R) = Matrix.det
        ![EuclideanGeometry.affineToProj P, EuclideanGeometry.affineToProj Q,
          EuclideanGeometry.affineToProj R] := by
    change _ = (Matrix.of ![EuclideanGeometry.affineToProj P, EuclideanGeometry.affineToProj Q,
      EuclideanGeometry.affineToProj R]).det
    rw [Matrix.det_fin_three]
    simp only [cross_apply, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [hdet]

/-- Dehomogenization of a homogeneous vector `v : Fin 3 → ℝ` with `v 2 ≠ 0` to `ℝ²`. -/
noncomputable def dehomog (v : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![v 0 / v 2, v 1 / v 2]

/-- Definitional unfolding of `dehomog`. -/
theorem dehomog_def (v : Fin 3 → ℝ) :
    dehomog v = WithLp.toLp 2 ![v 0 / v 2, v 1 / v 2] := rfl

/-- Zero-coordinate evaluation of `dehomog`. -/
@[simp, grind =]
theorem dehomog_zero (v : Fin 3 → ℝ) : dehomog v 0 = v 0 / v 2 := rfl

/-- One-coordinate evaluation of `dehomog`. -/
@[simp, grind =]
theorem dehomog_one (v : Fin 3 → ℝ) : dehomog v 1 = v 1 / v 2 := rfl

/-- Projective lift of `dehomog v` when `v 2 ≠ 0` equals `(v 2)⁻¹ • v`. -/
theorem affineToProj_dehomog {v : Fin 3 → ℝ} (hv : v 2 ≠ 0) :
    EuclideanGeometry.affineToProj (dehomog v) = (v 2)⁻¹ • v := by
  ext i; fin_cases i <;> simp [div_eq_inv_mul, inv_mul_cancel₀ hv]

/-- No three points among the family `P : Fin n → EuclideanSpace ℝ (Fin 2)` are collinear. -/
def NoThreeCollinear {n : ℕ} (P : Fin n → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k →
    ¬ Collinear ℝ ({P i, P j, P k} : Set (EuclideanSpace ℝ (Fin 2)))

/-- Definitional unfolding of `NoThreeCollinear`. -/
theorem noThreeCollinear_def {n : ℕ} (P : Fin n → EuclideanSpace ℝ (Fin 2)) :
    NoThreeCollinear P =
      (∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k →
        ¬ Collinear ℝ ({P i, P j, P k} : Set (EuclideanSpace ℝ (Fin 2)))) := rfl

/-- Characterization of `NoThreeCollinear`. -/
@[grind =]
theorem noThreeCollinear_iff {n : ℕ} {P : Fin n → EuclideanSpace ℝ (Fin 2)} :
    NoThreeCollinear P ↔
      ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k →
        ¬ Collinear ℝ ({P i, P j, P k} : Set (EuclideanSpace ℝ (Fin 2))) := Iff.rfl

/-- An indexed family `P : Fin n → EuclideanSpace ℝ (Fin 2)` is in general position if its points
are pairwise distinct and no three are collinear. -/
def InGeneralPosition {n : ℕ} (P : Fin n → EuclideanSpace ℝ (Fin 2)) : Prop :=
  Function.Injective P ∧ NoThreeCollinear P

/-- Definitional unfolding of `InGeneralPosition`. -/
theorem inGeneralPosition_def {n : ℕ} (P : Fin n → EuclideanSpace ℝ (Fin 2)) :
    InGeneralPosition P = (Function.Injective P ∧ NoThreeCollinear P) := rfl

/-- Characterization of `InGeneralPosition`. -/
@[simp, grind =]
theorem inGeneralPosition_iff {n : ℕ} {P : Fin n → EuclideanSpace ℝ (Fin 2)} :
    InGeneralPosition P ↔ Function.Injective P ∧ NoThreeCollinear P := Iff.rfl

end ProjectiveJoinAndGeneralPosition

/-! ### Section 3: Pascal's Theorem Erratum and Repair -/

section PascalErratumAndRepair

private lemma inGeneralPosition_parabola {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) :
    InGeneralPosition (fun k ↦ WithLp.toLp 2 ![x k, x k ^ 2]) := by
  refine ⟨fun i j hij ↦ hx ?_, fun i j k hij hjk hik hcol ↦ ?_⟩
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
    simpa using h0
  · rw [← EuclideanGeometry.affineToProj_det_eq_zero_iff_collinear,
      EuclideanGeometry.det_affineToProj] at hcol
    change (x j - x i) * (x k ^ 2 - x i ^ 2) - (x j ^ 2 - x i ^ 2) * (x k - x i) = 0 at hcol
    have hfac :
        (x j - x i) * (x k ^ 2 - x i ^ 2) - (x j ^ 2 - x i ^ 2) * (x k - x i) =
          (x j - x i) * (x k - x i) * (x k - x j) := by ring
    rw [hfac] at hcol
    have h1 : x j - x i ≠ 0 := sub_ne_zero.mpr (hx.ne hij.symm)
    have h2 : x k - x i ≠ 0 := sub_ne_zero.mpr (hx.ne hik.symm)
    have h3 : x k - x j ≠ 0 := sub_ne_zero.mpr (hx.ne hjk.symm)
    exact mul_ne_zero (mul_ne_zero h1 h2) h3 hcol

private lemma det_smul_rows_three (c₁ c₂ c₃ : ℝ) (u v w : Fin 3 → ℝ) :
    Matrix.det ![c₁ • u, c₂ • v, c₃ • w] = c₁ * c₂ * c₃ * Matrix.det ![u, v, w] := by
  change (Matrix.of ![c₁ • u, c₂ • v, c₃ • w]).det = c₁ * c₂ * c₃ * (Matrix.of ![u, v, w]).det
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- Concrete counterexample to the literal opposite-side pairing and missing conic hypothesis
in the source statement of Pascal's theorem: the six points `(-2, 4), (-1, 1), (0, 0), (1, 1),
(2, 4), (3, 9)` lie on the parabola `y = x ^ 2` and are in general position, yet the literal
pairing produces three non-collinear points (`Matrix.det ![a, b, c] ≠ 0`). -/
theorem pascal2_source_counterexample :
    let xs : Fin 6 → ℝ := ![-2, -1, 0, 1, 2, 3]
    let P : Fin 6 → EuclideanSpace ℝ (Fin 2) := fun k ↦ WithLp.toLp 2 ![xs k, xs k ^ 2]
    let a := projLine (P 0) (P 1) ⨯₃ projLine (P 2) (P 3)
    let b := projLine (P 1) (P 2) ⨯₃ projLine (P 3) (P 4)
    let c := projLine (P 2) (P 3) ⨯₃ projLine (P 0) (P 4)
    InGeneralPosition P ∧ (∀ k : Fin 6, P k 0 ^ 2 = P k 1) ∧ Matrix.det ![a, b, c] ≠ 0 := by
  intro xs P a b c
  have hxs_inj : Function.Injective xs := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [xs] at h
  refine ⟨inGeneralPosition_parabola hxs_inj, fun k ↦ by simp [P], ?_⟩
  change (Matrix.of ![a, b, c]).det ≠ 0
  rw [Matrix.det_fin_three]
  simp only [a, b, c, projLine_apply, P, xs, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, cross_apply]
  norm_num

/-- Repaired projective Pascal's theorem: for six affine points lying on a nonsingular symmetric
conic `M`, the three opposite-side intersections of the hexagon `(P 0, P 1, P 2, P 3, P 4, P 5)`
satisfy `Matrix.det ![a, b, c] = 0`. -/
theorem pascal2_repaired {M : Matrix (Fin 3) (Fin 3) ℝ} (hMsym : M.IsSymm) (hMdet : M.det ≠ 0)
    {P : Fin 6 → EuclideanSpace ℝ (Fin 2)}
    (hP : ∀ k : Fin 6, EuclideanGeometry.IsOnConic M (EuclideanGeometry.affineToProj (P k))) :
    let a := projLine (P 0) (P 1) ⨯₃ projLine (P 3) (P 4)
    let b := projLine (P 1) (P 2) ⨯₃ projLine (P 4) (P 5)
    let c := projLine (P 2) (P 3) ⨯₃ projLine (P 5) (P 0)
    Matrix.det ![a, b, c] = 0 :=
  EuclideanGeometry.pascal_theorem two_ne_zero hMsym hMdet
    (hP 0) (hP 1) (hP 2) (hP 3) (hP 4) (hP 5)

/-- Repaired affine Pascal's theorem: when the three opposite-side intersections `a`, `b`, `c`
of six points on a nonsingular symmetric conic are finite affine points (`a 2 ≠ 0`, `b 2 ≠ 0`,
`c 2 ≠ 0`), their affine dehomogenizations are collinear in `ℝ²`. -/
theorem pascal2_repaired_collinear {M : Matrix (Fin 3) (Fin 3) ℝ} (hMsym : M.IsSymm)
    (hMdet : M.det ≠ 0) {P : Fin 6 → EuclideanSpace ℝ (Fin 2)}
    (hP : ∀ k : Fin 6, EuclideanGeometry.IsOnConic M (EuclideanGeometry.affineToProj (P k)))
    (ha : (projLine (P 0) (P 1) ⨯₃ projLine (P 3) (P 4)) 2 ≠ 0)
    (hb : (projLine (P 1) (P 2) ⨯₃ projLine (P 4) (P 5)) 2 ≠ 0)
    (hc : (projLine (P 2) (P 3) ⨯₃ projLine (P 5) (P 0)) 2 ≠ 0) :
    let a := projLine (P 0) (P 1) ⨯₃ projLine (P 3) (P 4)
    let b := projLine (P 1) (P 2) ⨯₃ projLine (P 4) (P 5)
    let c := projLine (P 2) (P 3) ⨯₃ projLine (P 5) (P 0)
    Collinear ℝ ({dehomog a, dehomog b, dehomog c} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro a b c
  rw [← EuclideanGeometry.affineToProj_det_eq_zero_iff_collinear,
    affineToProj_dehomog ha, affineToProj_dehomog hb, affineToProj_dehomog hc,
    det_smul_rows_three, pascal2_repaired hMsym hMdet hP, mul_zero]

/-- Projective recovery of the third Pascal intersection `c` from `a` and `b`: for six points on
a nonsingular symmetric conic `M`, `c = L_{P₂, P₃} ∧ L_{P₅, P₀}` and
`c' = L_{P₅, P₀} ∧ (a ∧ b)` satisfy `c ⨯₃ c' = 0` (so they represent the same projective point
whenever both are nonzero). -/
theorem pascal2_remark_projective {M : Matrix (Fin 3) (Fin 3) ℝ} (hMsym : M.IsSymm)
    (hMdet : M.det ≠ 0) {P : Fin 6 → EuclideanSpace ℝ (Fin 2)}
    (hP : ∀ k : Fin 6, EuclideanGeometry.IsOnConic M (EuclideanGeometry.affineToProj (P k))) :
    let a := projLine (P 0) (P 1) ⨯₃ projLine (P 3) (P 4)
    let b := projLine (P 1) (P 2) ⨯₃ projLine (P 4) (P 5)
    let c := projLine (P 2) (P 3) ⨯₃ projLine (P 5) (P 0)
    c ⨯₃ (projLine (P 5) (P 0) ⨯₃ (a ⨯₃ b)) = 0 := by
  intro a b c
  have hpas : Matrix.det ![a, b, c] = 0 := pascal2_repaired hMsym hMdet hP
  have hdot_ab : dotProduct c (a ⨯₃ b) = 0 := by
    have hdet : dotProduct c (a ⨯₃ b) = (Matrix.of ![a, b, c]).det := by
      rw [Matrix.det_fin_three]
      simp only [cross_apply, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    exact hdet.trans hpas
  have hdot_L : dotProduct c (projLine (P 5) (P 0)) = 0 := by
    dsimp only [c]; rw [dotProduct_comm, dot_cross_self]
  have htriple : c ⨯₃ (projLine (P 5) (P 0) ⨯₃ (a ⨯₃ b)) =
      dotProduct c (a ⨯₃ b) • projLine (P 5) (P 0) -
        dotProduct c (projLine (P 5) (P 0)) • (a ⨯₃ b) := by
    ext i; fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring
  rw [htriple, hdot_ab, hdot_L, zero_smul, zero_smul, sub_zero]

private lemma dehomog_eq_of_cross_eq_zero {u v : Fin 3 → ℝ} (hu : u 2 ≠ 0) (hv : v 2 ≠ 0)
    (h : u ⨯₃ v = 0) : dehomog u = dehomog v := by
  have h0 : u 2 * v 0 - u 0 * v 2 = 0 := by simpa [cross_apply] using congrFun h 1
  have h1 : u 0 * v 1 - u 1 * v 0 = 0 := by simpa [cross_apply] using congrFun h 2
  have h2 : u 1 * v 2 - u 2 * v 1 = 0 := by simpa [cross_apply] using congrFun h 0
  ext i; fin_cases i
  · change u 0 / u 2 = v 0 / v 2; rw [div_eq_div_iff hu hv]; linarith
  · change u 1 / u 2 = v 1 / v 2; rw [div_eq_div_iff hu hv]; linarith

/-- Affine recovery of the third Pascal intersection `dehomog c` from `a` and `b` when both
`c` and `L_{P₅, P₀} ∧ (a ∧ b)` are finite affine points. -/
theorem pascal2_remark_dehomog {M : Matrix (Fin 3) (Fin 3) ℝ} (hMsym : M.IsSymm)
    (hMdet : M.det ≠ 0) {P : Fin 6 → EuclideanSpace ℝ (Fin 2)}
    (hP : ∀ k : Fin 6, EuclideanGeometry.IsOnConic M (EuclideanGeometry.affineToProj (P k)))
    (hc : (projLine (P 2) (P 3) ⨯₃ projLine (P 5) (P 0)) 2 ≠ 0)
    (hc' : (projLine (P 5) (P 0) ⨯₃ ((projLine (P 0) (P 1) ⨯₃ projLine (P 3) (P 4)) ⨯₃
      (projLine (P 1) (P 2) ⨯₃ projLine (P 4) (P 5)))) 2 ≠ 0) :
    let a := projLine (P 0) (P 1) ⨯₃ projLine (P 3) (P 4)
    let b := projLine (P 1) (P 2) ⨯₃ projLine (P 4) (P 5)
    let c := projLine (P 2) (P 3) ⨯₃ projLine (P 5) (P 0)
    dehomog (projLine (P 5) (P 0) ⨯₃ (a ⨯₃ b)) = dehomog c :=
  (dehomog_eq_of_cross_eq_zero hc hc' (pascal2_remark_projective hMsym hMdet hP)).symm

end PascalErratumAndRepair

/-! ### Section 4: ABFH Five-Point Tangent Line Estimator -/

section ABFHTangent

section HomogeneousABFH

variable {K : Type*} [CommRing K]

/-- Homogeneous projective ABFH five-point tangent line estimator at `P_0` from five points
`(P_m2, P_m1, P_0, P_p1, P_p2)` in `Fin 3 → K`. -/
def abfhHomogTangentLine (P_m2 P_m1 P_0 P_p1 P_p2 : Fin 3 → K) : Fin 3 → K :=
  let a := (P_m2 ⨯₃ P_m1) ⨯₃ (P_0 ⨯₃ P_p1)
  let b := (P_m1 ⨯₃ P_0) ⨯₃ (P_p1 ⨯₃ P_p2)
  let c := (P_m2 ⨯₃ P_p2) ⨯₃ (a ⨯₃ b)
  c ⨯₃ P_0

/-- Definitional unfolding of `abfhHomogTangentLine`. -/
theorem abfhHomogTangentLine_def (P_m2 P_m1 P_0 P_p1 P_p2 : Fin 3 → K) :
    abfhHomogTangentLine P_m2 P_m1 P_0 P_p1 P_p2 =
      let a := (P_m2 ⨯₃ P_m1) ⨯₃ (P_0 ⨯₃ P_p1)
      let b := (P_m1 ⨯₃ P_0) ⨯₃ (P_p1 ⨯₃ P_p2)
      let c := (P_m2 ⨯₃ P_p2) ⨯₃ (a ⨯₃ b)
      c ⨯₃ P_0 := rfl

/-- The homogeneous ABFH tangent line always passes through the center point `P_0`. -/
@[simp, grind =]
theorem abfhHomogTangentLine_passes_center (P_m2 P_m1 P_0 P_p1 P_p2 : Fin 3 → K) :
    dotProduct (abfhHomogTangentLine P_m2 P_m1 P_0 P_p1 P_p2) P_0 = 0 := by
  rw [abfhHomogTangentLine_def, dotProduct_comm, dot_cross_self]

/-- Scaling invariance of `abfhHomogTangentLine` in its five homogeneous inputs. -/
theorem abfhHomogTangentLine_smul (c₀ c₁ c₂ c₃ c₄ : K) (P₀ P₁ P₂ P₃ P₄ : Fin 3 → K) :
    abfhHomogTangentLine (c₀ • P₀) (c₁ • P₁) (c₂ • P₂) (c₃ • P₃) (c₄ • P₄) =
      (c₀ ^ 2 * c₁ ^ 2 * c₂ ^ 3 * c₃ ^ 2 * c₄ ^ 2) •
        abfhHomogTangentLine P₀ P₁ P₂ P₃ P₄ := by
  simp only [abfhHomogTangentLine_def, map_smul, LinearMap.smul_apply, smul_smul]
  congr 1
  ring

/-- Projective covariance of `abfhHomogTangentLine` under any $3 \times 3$ matrix `G`. -/
theorem abfhHomogTangentLine_mulVec (G : Matrix (Fin 3) (Fin 3) K)
    (P_m2 P_m1 P_0 P_p1 P_p2 : Fin 3 → K) :
    abfhHomogTangentLine (G.mulVec P_m2) (G.mulVec P_m1) (G.mulVec P_0)
        (G.mulVec P_p1) (G.mulVec P_p2) =
      (G.det ^ 3) • G.adjugateᵀ.mulVec (abfhHomogTangentLine P_m2 P_m1 P_0 P_p1 P_p2) := by
  dsimp only [abfhHomogTangentLine]
  rw [EuclideanGeometry.double_crossProduct_mulVec G P_m2 P_m1 P_0 P_p1,
    EuclideanGeometry.double_crossProduct_mulVec G P_m1 P_0 P_p1 P_p2]
  simp only [map_smul, LinearMap.smul_apply, smul_smul]
  rw [EuclideanGeometry.double_crossProduct_mulVec G P_m2 P_p2 _ _]
  simp only [map_smul, LinearMap.smul_apply, smul_smul]
  rw [EuclideanGeometry.crossProduct_mulVec G _ P_0,
    show G.det * G.det * G.det = G.det ^ 3 by ring]

private def vLine (s₁ t₁ s₂ t₂ : K) : Fin 3 → K :=
  ![t₁ * t₂, -(s₁ * t₂ + t₁ * s₂), s₁ * s₂]

private lemma cross_veronese_eq (s₁ t₁ s₂ t₂ : K) :
    EuclideanGeometry.veronese s₁ t₁ ⨯₃ EuclideanGeometry.veronese s₂ t₂ =
      (s₁ * t₂ - t₁ * s₂) • vLine s₁ t₁ s₂ t₂ := by
  ext i
  fin_cases i <;>
    simp [EuclideanGeometry.veronese_def, vLine, cross_apply] <;> ring

private lemma dot_veronese_vLine (s₁ t₁ s₂ t₂ s₃ t₃ : K) :
    dotProduct (EuclideanGeometry.veronese s₃ t₃) (vLine s₁ t₁ s₂ t₂) =
      (s₁ * t₃ - t₁ * s₃) * (s₂ * t₃ - t₂ * s₃) := by
  simp only [EuclideanGeometry.veronese_def, vLine, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma dot_vLine_veronese_left (s₁ t₁ s₂ t₂ : K) :
    dotProduct (EuclideanGeometry.veronese s₁ t₁) (vLine s₁ t₁ s₂ t₂) = 0 := by
  rw [dot_veronese_vLine]; ring

private lemma dot_vLine_veronese_right (s₁ t₁ s₂ t₂ : K) :
    dotProduct (EuclideanGeometry.veronese s₂ t₂) (vLine s₁ t₁ s₂ t₂) = 0 := by
  rw [dot_veronese_vLine]; ring

private lemma vLine_cross_vLine_right (s₁ t₁ s₂ t₂ s₃ t₃ : K) :
    vLine s₁ t₁ s₃ t₃ ⨯₃ vLine s₂ t₂ s₃ t₃ =
      (s₁ * t₂ - t₁ * s₂) • EuclideanGeometry.veronese s₃ t₃ := by
  ext i
  fin_cases i <;>
    simp [vLine, EuclideanGeometry.veronese_def, cross_apply] <;> ring

private lemma vLine_cross_vLine_left (s₀ t₀ s₁ t₁ s₂ t₂ : K) :
    vLine s₀ t₀ s₁ t₁ ⨯₃ vLine s₀ t₀ s₂ t₂ =
      (s₁ * t₂ - t₁ * s₂) • EuclideanGeometry.veronese s₀ t₀ := by
  ext i
  fin_cases i <;>
    simp [vLine, EuclideanGeometry.veronese_def, cross_apply] <;> ring

private lemma cross_cross_left (u v w : Fin 3 → K) :
    u ⨯₃ (v ⨯₃ w) = dotProduct u w • v - dotProduct u v • w := by
  ext i; fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

private lemma cross_cross_right (u v w : Fin 3 → K) :
    (u ⨯₃ v) ⨯₃ w = dotProduct w u • v - dotProduct w v • u := by
  ext i; fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

private lemma dot_cross_cycle (u v w : Fin 3 → K) :
    dotProduct u (v ⨯₃ w) = dotProduct (u ⨯₃ v) w := by
  simp only [dotProduct, cross_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma vLine_tangent_combo (s₁ t₁ s₂ t₂ s₃ t₃ : K) :
    (s₁ * t₂ - t₁ * s₂) • vLine s₂ t₂ s₃ t₃ + (s₂ * t₃ - t₂ * s₃) • vLine s₁ t₁ s₂ t₂ =
      (s₁ * t₃ - t₁ * s₃) •
        EuclideanGeometry.veroneseConicMatrix.mulVec (EuclideanGeometry.veronese s₂ t₂) := by
  ext i
  fin_cases i <;>
    simp [vLine, EuclideanGeometry.veroneseConicMatrix_def, EuclideanGeometry.veronese_def] <;>
    ring

/-- Exact Veronese identity for `abfhHomogTangentLine`: on five points `veronese (s i) (t i)`
along the Veronese conic, the output equals minus the Vandermonde-like product of all
`s i * t j - t i * s j` (`i < j`) times the conic tangent `veroneseConicMatrix.mulVec (A 2)`. -/
theorem abfhHomogTangentLine_veronese (s t : Fin 5 → K) :
    let d : Fin 5 → Fin 5 → K := fun i j ↦ s i * t j - t i * s j
    abfhHomogTangentLine
        (EuclideanGeometry.veronese (s 0) (t 0)) (EuclideanGeometry.veronese (s 1) (t 1))
        (EuclideanGeometry.veronese (s 2) (t 2)) (EuclideanGeometry.veronese (s 3) (t 3))
        (EuclideanGeometry.veronese (s 4) (t 4)) =
      -(d 0 1 * d 0 2 * d 0 3 * d 0 4 * d 1 2 * d 1 3 * d 1 4 * d 2 3 * d 2 4 * d 3 4) •
        EuclideanGeometry.veroneseConicMatrix.mulVec (EuclideanGeometry.veronese (s 2) (t 2)) := by
  intro d
  let L01 := vLine (s 0) (t 0) (s 1) (t 1)
  let L12 := vLine (s 1) (t 1) (s 2) (t 2)
  let L23 := vLine (s 2) (t 2) (s 3) (t 3)
  let L34 := vLine (s 3) (t 3) (s 4) (t 4)
  let L04 := vLine (s 0) (t 0) (s 4) (t 4)
  let A2 := EuclideanGeometry.veronese (s 2) (t 2)
  have hred : abfhHomogTangentLine (EuclideanGeometry.veronese (s 0) (t 0))
      (EuclideanGeometry.veronese (s 1) (t 1)) A2 (EuclideanGeometry.veronese (s 3) (t 3))
      (EuclideanGeometry.veronese (s 4) (t 4)) =
      (d 0 1 * d 2 3 * d 1 2 * d 3 4 * d 0 4) •
        ((L04 ⨯₃ ((L01 ⨯₃ L23) ⨯₃ (L12 ⨯₃ L34))) ⨯₃ A2) := by
    simp only [abfhHomogTangentLine_def, A2, cross_veronese_eq, map_smul, LinearMap.smul_apply,
      smul_smul, L01, L12, L23, L34, L04, d]
    congr 1; ring
  rw [hred]
  have hα : dotProduct L04 (L12 ⨯₃ L34) = -(d 0 3 * d 1 4 * d 2 4) := by
    calc dotProduct L04 (L12 ⨯₃ L34) = -dotProduct L04 (L34 ⨯₃ L12) := by
          rw [← cross_anticomm L34 L12, dotProduct_neg]
      _ = -dotProduct (L04 ⨯₃ L34) L12 := by rw [dot_cross_cycle]
      _ = -(d 0 3 * dotProduct (EuclideanGeometry.veronese (s 4) (t 4)) L12) := by
          rw [vLine_cross_vLine_right, smul_dotProduct, smul_eq_mul]
      _ = -(d 0 3 * d 1 4 * d 2 4) := by rw [dot_veronese_vLine]; ring
  have hβ : dotProduct L04 (L01 ⨯₃ L23) = -(d 1 4 * d 0 2 * d 0 3) := by
    calc dotProduct L04 (L01 ⨯₃ L23) = dotProduct (L04 ⨯₃ L01) L23 := dot_cross_cycle L04 L01 L23
      _ = d 4 1 * dotProduct (EuclideanGeometry.veronese (s 0) (t 0)) L23 := by
          rw [vLine_cross_vLine_left, smul_dotProduct, smul_eq_mul]
      _ = -(d 1 4 * d 0 2 * d 0 3) := by
          rw [dot_veronese_vLine]
          have h41 : d 4 1 = -d 1 4 := by simp only [d]; ring
          have h20 : s 2 * t 0 - t 2 * s 0 = -d 0 2 := by simp only [d]; ring
          have h30 : s 3 * t 0 - t 3 * s 0 = -d 0 3 := by simp only [d]; ring
          rw [h41, h20, h30]; ring
  have h1 : (L01 ⨯₃ L23) ⨯₃ A2 = (d 0 2 * d 1 2) • L23 := by
    rw [cross_cross_right, dot_vLine_veronese_left, zero_smul, sub_zero, dot_veronese_vLine]
  have h2 : (L12 ⨯₃ L34) ⨯₃ A2 = -(d 2 3 * d 2 4) • L12 := by
    rw [cross_cross_right, dot_vLine_veronese_right, zero_smul, zero_sub, dot_veronese_vLine]
    have h32 : s 3 * t 2 - t 3 * s 2 = -d 2 3 := by simp only [d]; ring
    have h42 : s 4 * t 2 - t 4 * s 2 = -d 2 4 := by simp only [d]; ring
    rw [h32, h42, neg_mul_neg, neg_smul]
  rw [cross_cross_left, map_sub, map_smul, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, hα, hβ, h1, h2, smul_smul, smul_smul]
  have hcomb : (-(d 0 3 * d 1 4 * d 2 4) * (d 0 2 * d 1 2)) • L23 -
      (-(d 1 4 * d 0 2 * d 0 3) * -(d 2 3 * d 2 4)) • L12 =
      -(d 0 2 * d 0 3 * d 1 4 * d 2 4) • (d 1 2 • L23 + d 2 3 • L12) := by
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hcomb, vLine_tangent_combo, smul_smul, smul_smul]
  congr 1; simp only [d]; ring

/-- If `q` lies on a conic `M`, then `M.mulVec q` is tangent to `M`. -/
theorem isTangentToConic_mulVec_of_isOnConic {M : Matrix (Fin 3) (Fin 3) K}
    {q : Fin 3 → K} (hq : EuclideanGeometry.IsOnConic M q) :
    EuclideanGeometry.IsTangentToConic M (M.mulVec q) := by
  rw [EuclideanGeometry.isTangentToConic_iff, mulVec_mulVec, adjugate_mul, smul_mulVec,
    one_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm (M.mulVec q) q,
    EuclideanGeometry.isOnConic_iff.mp hq, mul_zero]

end HomogeneousABFH

section AffineABFH

/-- Projective covariance of `abfhHomogTangentLine` under `G : Matrix (Fin 3) (Fin 3) ℝ` with
`G.det ≠ 0` using the inverse-transpose line action. -/
theorem abfhHomogTangentLine_gl_covariant {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.det ≠ 0)
    (P_m2 P_m1 P_0 P_p1 P_p2 : Fin 3 → ℝ) :
    abfhHomogTangentLine (G.mulVec P_m2) (G.mulVec P_m1) (G.mulVec P_0)
        (G.mulVec P_p1) (G.mulVec P_p2) =
      (G.det ^ 4) • (G⁻¹)ᵀ.mulVec (abfhHomogTangentLine P_m2 P_m1 P_0 P_p1 P_p2) := by
  rw [abfhHomogTangentLine_mulVec]
  have hadj : G.adjugateᵀ = G.det • (G⁻¹)ᵀ := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.transpose_smul, smul_smul,
      mul_inv_cancel₀ hG, one_smul]
  rw [hadj, smul_mulVec, smul_smul, show G.det ^ 3 * G.det = G.det ^ 4 by ring]

/-- Planar ABFH five-point tangent line estimator at `P_0` from five points
`(P_m2, P_m1, P_0, P_p1, P_p2)` in `ℝ²`. -/
def abfhTangentLine (P_m2 P_m1 P_0 P_p1 P_p2 : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ :=
  let a := projLine P_m2 P_m1 ⨯₃ projLine P_0 P_p1
  let b := projLine P_m1 P_0 ⨯₃ projLine P_p1 P_p2
  let c := projLine P_m2 P_p2 ⨯₃ (a ⨯₃ b)
  c ⨯₃ EuclideanGeometry.affineToProj P_0

/-- Definitional unfolding of `abfhTangentLine`. -/
theorem abfhTangentLine_def (P_m2 P_m1 P_0 P_p1 P_p2 : EuclideanSpace ℝ (Fin 2)) :
    abfhTangentLine P_m2 P_m1 P_0 P_p1 P_p2 =
      let a := projLine P_m2 P_m1 ⨯₃ projLine P_0 P_p1
      let b := projLine P_m1 P_0 ⨯₃ projLine P_p1 P_p2
      let c := projLine P_m2 P_p2 ⨯₃ (a ⨯₃ b)
      c ⨯₃ EuclideanGeometry.affineToProj P_0 := rfl

/-- `abfhTangentLine` equals `abfhHomogTangentLine` applied to `affineToProj`. -/
theorem abfhTangentLine_eq_homog (P_m2 P_m1 P_0 P_p1 P_p2 : EuclideanSpace ℝ (Fin 2)) :
    abfhTangentLine P_m2 P_m1 P_0 P_p1 P_p2 = abfhHomogTangentLine
      (EuclideanGeometry.affineToProj P_m2) (EuclideanGeometry.affineToProj P_m1)
      (EuclideanGeometry.affineToProj P_0) (EuclideanGeometry.affineToProj P_p1)
      (EuclideanGeometry.affineToProj P_p2) := rfl

/-- The estimated tangent line `abfhTangentLine` always passes through the center point `P_0`. -/
@[simp, grind =]
theorem abfhTangentLine_passes_center (P_m2 P_m1 P_0 P_p1 P_p2 : EuclideanSpace ℝ (Fin 2)) :
    dotProduct (abfhTangentLine P_m2 P_m1 P_0 P_p1 P_p2) (EuclideanGeometry.affineToProj P_0) =
      0 :=
  abfhHomogTangentLine_passes_center _ _ _ _ _

/-- Homogeneous $3 \times 3$ matrix representing the planar affine map `x ↦ A x + v`. -/
def affineHomogMatrix (A : Matrix (Fin 2) (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![A 0 0, A 0 1, v 0], ![A 1 0, A 1 1, v 1], ![0, 0, 1]]

/-- Definitional unfolding of `affineHomogMatrix`. -/
theorem affineHomogMatrix_def (A : Matrix (Fin 2) (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    affineHomogMatrix A v =
      Matrix.of ![![A 0 0, A 0 1, v 0], ![A 1 0, A 1 1, v 1], ![0, 0, 1]] := rfl

/-- The determinant of `affineHomogMatrix A v` equals `A.det`. -/
@[simp, grind =]
theorem affineHomogMatrix_det (A : Matrix (Fin 2) (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    (affineHomogMatrix A v).det = A.det := by
  rw [affineHomogMatrix_def, Matrix.det_fin_three, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- `affineHomogMatrix A v` intertwines `EuclideanGeometry.affineToProj` with `x ↦ A x + v`. -/
theorem affineHomogMatrix_mulVec_affineToProj (A : Matrix (Fin 2) (Fin 2) ℝ)
    (v x : EuclideanSpace ℝ (Fin 2)) :
    (affineHomogMatrix A v).mulVec (EuclideanGeometry.affineToProj x) =
      EuclideanGeometry.affineToProj (WithLp.toLp 2 (A.mulVec x.ofLp) + v) := by
  ext i
  fin_cases i <;>
    simp [affineHomogMatrix_def, EuclideanGeometry.affineToProj_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.sum_univ_three]

/-- Affine covariance of `abfhTangentLine` under any planar affine map `x ↦ A x + v`. -/
theorem abfhTangentLine_affine_covariant (A : Matrix (Fin 2) (Fin 2) ℝ)
    (v P_m2 P_m1 P_0 P_p1 P_p2 : EuclideanSpace ℝ (Fin 2)) :
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 (A.mulVec x.ofLp) + v
    abfhTangentLine (f P_m2) (f P_m1) (f P_0) (f P_p1) (f P_p2) =
      (A.det ^ 3) •
        (affineHomogMatrix A v).adjugateᵀ.mulVec (abfhTangentLine P_m2 P_m1 P_0 P_p1 P_p2) := by
  intro f
  simp only [abfhTangentLine_eq_homog, f, ← affineHomogMatrix_mulVec_affineToProj,
    abfhHomogTangentLine_mulVec, affineHomogMatrix_det]

/-- Invertible affine covariance of `abfhTangentLine` when `A.det ≠ 0`. -/
theorem abfhTangentLine_gl_covariant {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0)
    (v P_m2 P_m1 P_0 P_p1 P_p2 : EuclideanSpace ℝ (Fin 2)) :
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 (A.mulVec x.ofLp) + v
    abfhTangentLine (f P_m2) (f P_m1) (f P_0) (f P_p1) (f P_p2) =
      (A.det ^ 4) •
        (affineHomogMatrix A v)⁻¹ᵀ.mulVec (abfhTangentLine P_m2 P_m1 P_0 P_p1 P_p2) := by
  intro f
  have hG : (affineHomogMatrix A v).det ≠ 0 := by rwa [affineHomogMatrix_det]
  simp only [abfhTangentLine_eq_homog, f, ← affineHomogMatrix_mulVec_affineToProj,
    abfhHomogTangentLine_gl_covariant hG, affineHomogMatrix_det]

/-- $2 \times 2$ counterclockwise planar rotation matrix by angle `φ`. -/
noncomputable def planarRotMatrix (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos φ, -Real.sin φ], ![Real.sin φ, Real.cos φ]]

/-- Definitional unfolding of `planarRotMatrix`. -/
theorem planarRotMatrix_def (φ : ℝ) :
    planarRotMatrix φ = Matrix.of ![![Real.cos φ, -Real.sin φ], ![Real.sin φ, Real.cos φ]] :=
  rfl

/-- `planarRotMatrix φ` has determinant `1`. -/
@[simp, grind =]
theorem planarRotMatrix_det (φ : ℝ) : (planarRotMatrix φ).det = 1 := by
  rw [planarRotMatrix_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination Real.cos_sq_add_sin_sq φ

/-- Multiplication by `planarRotMatrix φ` agrees with `EuclideanGeometry.planarRot φ`. -/
@[simp, grind =]
theorem planarRotMatrix_mulVec (φ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    WithLp.toLp 2 ((planarRotMatrix φ).mulVec x.ofLp) = EuclideanGeometry.planarRot φ x := by
  ext i
  fin_cases i
  · simp [planarRotMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
  · simp [planarRotMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- $SE(2)$ covariance of `abfhTangentLine` under direct planar rigid motions
`x ↦ EuclideanGeometry.planarRot φ x + v`. -/
theorem abfhTangentLine_planarRot_covariant (φ : ℝ)
    (v P_m2 P_m1 P_0 P_p1 P_p2 : EuclideanSpace ℝ (Fin 2)) :
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ EuclideanGeometry.planarRot φ x + v
    abfhTangentLine (g P_m2) (g P_m1) (g P_0) (g P_p1) (g P_p2) =
      (affineHomogMatrix (planarRotMatrix φ) v)⁻¹ᵀ.mulVec
        (abfhTangentLine P_m2 P_m1 P_0 P_p1 P_p2) := by
  intro g
  have h := abfhTangentLine_gl_covariant (A := planarRotMatrix φ)
    (by rw [planarRotMatrix_det]; exact one_ne_zero) v P_m2 P_m1 P_0 P_p1 P_p2
  simpa only [g, planarRotMatrix_mulVec, planarRotMatrix_det, one_pow, one_smul] using h

/-- **Exact conic tangent theorem** for `abfhTangentLine`: if five pairwise distinct affine
points `P : Fin 5 → EuclideanSpace ℝ (Fin 2)` lie on a nonsingular symmetric conic `M`, then
`abfhTangentLine (P 0) (P 1) (P 2) (P 3) (P 4)` is a nonzero scalar multiple of
`M.mulVec (EuclideanGeometry.affineToProj (P 2))`. -/
theorem abfhTangentLine_eq_smul_mulVec_of_isOnConic {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hMsym : M.IsSymm) (hMdet : M.det ≠ 0) {P : Fin 5 → EuclideanSpace ℝ (Fin 2)}
    (hP : Function.Injective P)
    (hOn : ∀ k : Fin 5, EuclideanGeometry.IsOnConic M (EuclideanGeometry.affineToProj (P k))) :
    ∃ c : ℝ, c ≠ 0 ∧
      abfhTangentLine (P 0) (P 1) (P 2) (P 3) (P 4) =
        c • M.mulVec (EuclideanGeometry.affineToProj (P 2)) := by
  let Q : Fin 5 → Fin 3 → ℝ := fun k ↦ EuclideanGeometry.affineToProj (P k)
  obtain ⟨PM, μ, hPMdet, hμ, hPM⟩ :=
    EuclideanGeometry.exists_congruence_veroneseConic two_ne_zero hMsym hMdet
      (EuclideanGeometry.affineToProj_ne_zero (P 0)) (hOn 0)
  have hPPinv : PM * PM⁻¹ = 1 := Matrix.mul_nonsing_inv PM (isUnit_iff_ne_zero.mpr hPMdet)
  have hpar : ∀ k : Fin 5, ∃ c s t : ℝ,
      Q k = c • PM.mulVec (EuclideanGeometry.veronese s t) := fun k ↦ by
    have hPB : PM.mulVec (PM⁻¹.mulVec (Q k)) = Q k := by rw [mulVec_mulVec, hPPinv, one_mulVec]
    have h' := (EuclideanGeometry.isOnConic_mulVec M PM (PM⁻¹.mulVec (Q k))).mp
      (by rw [hPB]; exact hOn k)
    rw [hPM] at h'
    obtain ⟨c, s, t, hB⟩ := EuclideanGeometry.exists_smul_veronese_of_isOnConic two_ne_zero
      ((EuclideanGeometry.isOnConic_smul_matrix_iff hμ).mp h')
    exact ⟨c, s, t, by rw [← hPB, hB, mulVec_smul]⟩
  choose c s t hQ using hpar
  have hc_ne : ∀ k : Fin 5, c k ≠ 0 := fun k hck ↦
    EuclideanGeometry.affineToProj_ne_zero (P k) (by change Q k = 0; rw [hQ k, hck, zero_smul])
  let d : Fin 5 → Fin 5 → ℝ := fun i j ↦ s i * t j - t i * s j
  have hd_ne : ∀ {i j : Fin 5}, i ≠ j → d i j ≠ 0 := fun {i j} hij hdij ↦ by
    have hvc : EuclideanGeometry.veronese (s i) (t i) ⨯₃ EuclideanGeometry.veronese (s j) (t j) =
        0 := by rw [cross_veronese_eq, show s i * t j - t i * s j = d i j from rfl, hdij, zero_smul]
    have hQc : Q i ⨯₃ Q j = 0 := by
      rw [hQ i, hQ j]
      simp only [map_smul, LinearMap.smul_apply, EuclideanGeometry.crossProduct_mulVec, hvc,
        mulVec_zero, smul_zero]
    exact hP.ne hij ((projLine_eq_zero_iff (P i) (P j)).mp hQc)
  have habfh : abfhTangentLine (P 0) (P 1) (P 2) (P 3) (P 4) =
      (c 0 ^ 2 * c 1 ^ 2 * c 2 ^ 3 * c 3 ^ 2 * c 4 ^ 2 * PM.det ^ 3) • PM.adjugateᵀ.mulVec
        (abfhHomogTangentLine (EuclideanGeometry.veronese (s 0) (t 0))
          (EuclideanGeometry.veronese (s 1) (t 1)) (EuclideanGeometry.veronese (s 2) (t 2))
          (EuclideanGeometry.veronese (s 3) (t 3)) (EuclideanGeometry.veronese (s 4) (t 4))) := by
    rw [abfhTangentLine_eq_homog]
    change abfhHomogTangentLine (Q 0) (Q 1) (Q 2) (Q 3) (Q 4) = _
    rw [hQ 0, hQ 1, hQ 2, hQ 3, hQ 4, abfhHomogTangentLine_smul, abfhHomogTangentLine_mulVec,
      smul_smul]
  rw [abfhHomogTangentLine_veronese s t, mulVec_smul, smul_smul] at habfh
  have htan : PM.adjugateᵀ.mulVec
      (EuclideanGeometry.veroneseConicMatrix.mulVec (EuclideanGeometry.veronese (s 2) (t 2))) =
      (μ⁻¹ * PM.det * (c 2)⁻¹) • M.mulVec (Q 2) := by
    have h1 : μ • PM.adjugateᵀ.mulVec (EuclideanGeometry.veroneseConicMatrix.mulVec
        (EuclideanGeometry.veronese (s 2) (t 2))) =
        PM.det • M.mulVec (PM.mulVec (EuclideanGeometry.veronese (s 2) (t 2))) := by
      rw [← mulVec_smul, ← smul_mulVec, ← hPM, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, Matrix.adjugate_transpose, Matrix.adjugate_mul, Matrix.det_transpose,
        Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, smul_mulVec]
    have h2 : PM.mulVec (EuclideanGeometry.veronese (s 2) (t 2)) = (c 2)⁻¹ • Q 2 := by
      rw [hQ 2, smul_smul, inv_mul_cancel₀ (hc_ne 2), one_smul]
    rw [h2, mulVec_smul, smul_smul] at h1
    calc PM.adjugateᵀ.mulVec
          (EuclideanGeometry.veroneseConicMatrix.mulVec (EuclideanGeometry.veronese (s 2) (t 2)))
        = μ⁻¹ • (μ • PM.adjugateᵀ.mulVec (EuclideanGeometry.veroneseConicMatrix.mulVec
            (EuclideanGeometry.veronese (s 2) (t 2)))) := by
            rw [smul_smul, inv_mul_cancel₀ hμ, one_smul]
      _ = (μ⁻¹ * PM.det * (c 2)⁻¹) • M.mulVec (Q 2) := by rw [h1, smul_smul]; congr 1; ring
  rw [htan, smul_smul] at habfh
  refine ⟨_, ?_, habfh⟩
  refine mul_ne_zero (mul_ne_zero ?_ (neg_ne_zero.mpr ?_))
    (mul_ne_zero (mul_ne_zero (inv_ne_zero hμ) hPMdet) (inv_ne_zero (hc_ne 2)))
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero 2 (hc_ne 0)) (pow_ne_zero 2 (hc_ne 1))) (pow_ne_zero 3 (hc_ne 2)))
      (pow_ne_zero 2 (hc_ne 3))) (pow_ne_zero 2 (hc_ne 4))) (pow_ne_zero 3 hPMdet)
  · repeat' refine mul_ne_zero ?_ (hd_ne (by decide))
    exact hd_ne (by decide)

/-- Under the hypotheses of `abfhTangentLine_eq_smul_mulVec_of_isOnConic`, the ABFH tangent
line vector is nonzero. -/
theorem abfhTangentLine_ne_zero_of_isOnConic {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hMsym : M.IsSymm) (hMdet : M.det ≠ 0) {P : Fin 5 → EuclideanSpace ℝ (Fin 2)}
    (hP : Function.Injective P)
    (hOn : ∀ k : Fin 5, EuclideanGeometry.IsOnConic M (EuclideanGeometry.affineToProj (P k))) :
    abfhTangentLine (P 0) (P 1) (P 2) (P 3) (P 4) ≠ 0 := by
  obtain ⟨c, hc, hEq⟩ := abfhTangentLine_eq_smul_mulVec_of_isOnConic hMsym hMdet hP hOn
  rw [hEq]
  refine smul_ne_zero hc fun hMv ↦ EuclideanGeometry.affineToProj_ne_zero (P 2) ?_
  have h := congrArg M⁻¹.mulVec hMv
  rw [mulVec_mulVec, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hMdet), one_mulVec,
    mulVec_zero] at h
  exact h

/-- **Exact conic tangency of ABFH**: if five pairwise distinct affine points lie on a
nonsingular symmetric conic `M`, then `abfhTangentLine` produces a tangent line to `M` at `P 2`.
-/
theorem abfhTangentLine_isTangentToConic_of_isOnConic {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hMsym : M.IsSymm) (hMdet : M.det ≠ 0) {P : Fin 5 → EuclideanSpace ℝ (Fin 2)}
    (hP : Function.Injective P)
    (hOn : ∀ k : Fin 5, EuclideanGeometry.IsOnConic M (EuclideanGeometry.affineToProj (P k))) :
    EuclideanGeometry.IsTangentToConic M (abfhTangentLine (P 0) (P 1) (P 2) (P 3) (P 4)) := by
  obtain ⟨c, _, hEq⟩ := abfhTangentLine_eq_smul_mulVec_of_isOnConic hMsym hMdet hP hOn
  rw [hEq]
  exact EuclideanGeometry.isTangentToConic_smul c (isTangentToConic_mulVec_of_isOnConic (hOn 2))

/-- Closed-polygon ABFH tangent line at vertex `i : Fin n` using cyclic neighbors
`i - 2, i - 1, i, i + 1, i + 2`. -/
def abfhClosedPolygonTangentLines {n : ℕ} [NeZero n]
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) (i : Fin n) : Fin 3 → ℝ :=
  abfhTangentLine (P (i - 2)) (P (i - 1)) (P i) (P (i + 1)) (P (i + 2))

/-- Definitional unfolding of `abfhClosedPolygonTangentLines`. -/
theorem abfhClosedPolygonTangentLines_def {n : ℕ} [NeZero n]
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) (i : Fin n) :
    abfhClosedPolygonTangentLines P i =
      abfhTangentLine (P (i - 2)) (P (i - 1)) (P i) (P (i + 1)) (P (i + 2)) := rfl

/-- The closed-polygon ABFH tangent line at `P i` passes through `P i`. -/
@[simp, grind =]
theorem abfhClosedPolygonTangentLines_passes_center {n : ℕ} [NeZero n]
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) (i : Fin n) :
    dotProduct (abfhClosedPolygonTangentLines P i) (EuclideanGeometry.affineToProj (P i)) = 0 :=
  abfhTangentLine_passes_center _ _ _ _ _

/-- For a closed polygon with `5 ≤ n` distinct vertices inscribed in a nonsingular symmetric conic
`M`, every `abfhClosedPolygonTangentLines P i` is tangent to `M`. -/
theorem abfhClosedPolygonTangentLines_isTangentToConic_of_isOnConic {n : ℕ} [NeZero n] (hn : 5 ≤ n)
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hMsym : M.IsSymm) (hMdet : M.det ≠ 0)
    {P : Fin n → EuclideanSpace ℝ (Fin 2)} (hP : Function.Injective P)
    (hOn : ∀ k : Fin n, EuclideanGeometry.IsOnConic M (EuclideanGeometry.affineToProj (P k)))
    (i : Fin n) :
    EuclideanGeometry.IsTangentToConic M (abfhClosedPolygonTangentLines P i) := by
  let idx : Fin 5 → Fin n := fun k ↦ (i - 2) + Fin.castLE hn k
  have hidx : Function.Injective idx := (add_right_injective _).comp (Fin.castLE_injective hn)
  have hc : ∀ (k : Fin 5) (m : Fin n), k.val = m.val → Fin.castLE hn k = m :=
    fun _ _ h ↦ Fin.ext h
  have h1n : (1 : Fin n).val = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
  have h2n : (2 : Fin n).val = 2 := by change 2 % n = 2; exact Nat.mod_eq_of_lt (by omega)
  have h3n : (3 : Fin n).val = 3 := by change 3 % n = 3; exact Nat.mod_eq_of_lt (by omega)
  have h4n : (4 : Fin n).val = 4 := by change 4 % n = 4; exact Nat.mod_eq_of_lt (by omega)
  have h2eq : (2 : Fin n) = 1 + 1 := Fin.ext (by
    change (2 : Fin n).val = ((1 : Fin n).val + (1 : Fin n).val) % n
    rw [h2n, h1n]; exact (Nat.mod_eq_of_lt (by omega)).symm)
  have h3eq : (3 : Fin n) = (1 + 1) + 1 := Fin.ext (by
    change (3 : Fin n).val = ((1 + 1 : Fin n).val + (1 : Fin n).val) % n
    rw [← h2eq, h3n, h2n, h1n]; exact (Nat.mod_eq_of_lt (by omega)).symm)
  have h4eq : (4 : Fin n) = (1 + 1) + (1 + 1) := Fin.ext (by
    change (4 : Fin n).val = ((1 + 1 : Fin n).val + (1 + 1 : Fin n).val) % n
    rw [← h2eq, h4n, h2n]; exact (Nat.mod_eq_of_lt (by omega)).symm)
  have h0 : idx 0 = i - 2 := by simp [idx, hc 0 0 rfl]
  have h1 : idx 1 = i - 1 := by dsimp only [idx]; rw [hc 1 1 h1n.symm, h2eq]; abel
  have h2 : idx 2 = i := by dsimp only [idx]; rw [hc 2 2 h2n.symm]; abel
  have h3 : idx 3 = i + 1 := by dsimp only [idx]; rw [hc 3 3 h3n.symm, h3eq, h2eq]; abel
  have h4 : idx 4 = i + 2 := by dsimp only [idx]; rw [hc 4 4 h4n.symm, h4eq, h2eq]; abel
  have heq : abfhClosedPolygonTangentLines P i =
      abfhTangentLine (P (idx 0)) (P (idx 1)) (P (idx 2)) (P (idx 3)) (P (idx 4)) := by
    rw [abfhClosedPolygonTangentLines_def, h0, h1, h2, h3, h4]
  rw [heq]
  exact abfhTangentLine_isTangentToConic_of_isOnConic (P := fun k ↦ P (idx k))
    hMsym hMdet (hP.comp hidx) fun k ↦ hOn (idx k)

/-- Five-point boundary-shifted index window for open polygons of length `n ≥ 5`, placing `i` at
slot `2`. -/
def openPolygonWindow {n : ℕ} (hn : 5 ≤ n) (i : Fin n) (k : Fin 5) : Fin n :=
  ⟨(if i.val ≤ 1 then 0 else if n - 2 ≤ i.val then n - 5 else i.val - 2) +
    (k + (if i.val = 0 then 3 else if i.val = 1 then 4
      else if i.val = n - 2 then 1 else if i.val = n - 1 then 2 else 0)).val,
    by split_ifs <;> omega⟩

/-- Definitional unfolding of `openPolygonWindow`. -/
theorem openPolygonWindow_def {n : ℕ} (hn : 5 ≤ n) (i : Fin n) (k : Fin 5) :
    openPolygonWindow hn i k =
      ⟨(if i.val ≤ 1 then 0 else if n - 2 ≤ i.val then n - 5 else i.val - 2) +
        (k + (if i.val = 0 then 3 else if i.val = 1 then 4
          else if i.val = n - 2 then 1 else if i.val = n - 1 then 2 else 0)).val,
        by split_ifs <;> omega⟩ := rfl

private lemma openPolygonWindow_two {n : ℕ} (hn : 5 ≤ n) (i : Fin n) :
    openPolygonWindow hn i 2 = i := by
  apply Fin.ext
  dsimp only [openPolygonWindow]
  split_ifs <;> (norm_num; omega)

private lemma openPolygonWindow_injective {n : ℕ} (hn : 5 ≤ n) (i : Fin n) :
    Function.Injective (openPolygonWindow hn i) := by
  intro a b hab
  have hval := congrArg Fin.val hab
  dsimp only [openPolygonWindow] at hval
  exact add_right_cancel (Fin.val_injective (Nat.add_left_cancel hval))

/-- Open-polygon ABFH tangent line at vertex `i : Fin n` (`5 ≤ n`), using cyclically shifted
boundary windows at the endpoints `i = 0, 1, n - 2, n - 1`. -/
def abfhOpenPolygonTangentLines {n : ℕ} (hn : 5 ≤ n)
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) (i : Fin n) : Fin 3 → ℝ :=
  abfhTangentLine (P (openPolygonWindow hn i 0)) (P (openPolygonWindow hn i 1))
    (P (openPolygonWindow hn i 2)) (P (openPolygonWindow hn i 3))
    (P (openPolygonWindow hn i 4))

/-- Definitional unfolding of `abfhOpenPolygonTangentLines`. -/
theorem abfhOpenPolygonTangentLines_def {n : ℕ} (hn : 5 ≤ n)
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) (i : Fin n) :
    abfhOpenPolygonTangentLines hn P i =
      abfhTangentLine (P (openPolygonWindow hn i 0)) (P (openPolygonWindow hn i 1))
        (P (openPolygonWindow hn i 2)) (P (openPolygonWindow hn i 3))
        (P (openPolygonWindow hn i 4)) := rfl

/-- The open-polygon ABFH tangent line at `P i` always passes through `P i`. -/
@[simp, grind =]
theorem abfhOpenPolygonTangentLines_passes_center {n : ℕ} (hn : 5 ≤ n)
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) (i : Fin n) :
    dotProduct (abfhOpenPolygonTangentLines hn P i) (EuclideanGeometry.affineToProj (P i)) = 0 := by
  rw [abfhOpenPolygonTangentLines_def, openPolygonWindow_two]
  exact abfhTangentLine_passes_center _ _ _ _ _

/-- For an open polygon with `5 ≤ n` distinct vertices inscribed in a nonsingular symmetric conic
`M`, every `abfhOpenPolygonTangentLines hn P i` is tangent to `M`. -/
theorem abfhOpenPolygonTangentLines_isTangentToConic_of_isOnConic {n : ℕ} (hn : 5 ≤ n)
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hMsym : M.IsSymm) (hMdet : M.det ≠ 0)
    {P : Fin n → EuclideanSpace ℝ (Fin 2)} (hP : Function.Injective P)
    (hOn : ∀ k : Fin n, EuclideanGeometry.IsOnConic M (EuclideanGeometry.affineToProj (P k)))
    (i : Fin n) :
    EuclideanGeometry.IsTangentToConic M (abfhOpenPolygonTangentLines hn P i) := by
  rw [abfhOpenPolygonTangentLines_def]
  exact abfhTangentLine_isTangentToConic_of_isOnConic
    (P := fun k ↦ P (openPolygonWindow hn i k)) hMsym hMdet
    (hP.comp (openPolygonWindow_injective hn i)) fun k ↦ hOn (openPolygonWindow hn i k)

end AffineABFH

end ABFHTangent

end Papers.arxiv_2503_20938
