module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wagner da Rocha, Carlile Lavor, Leo
   Liberti, Leticia de Melo Costa, Leonardo D. Secchin, Therese E. Malliavin, "An Angle-Based
   Algorithmic Framework for the Interval Discretizable Distance Geometry Problem",
   arXiv:2508.09143 (v3), https://arxiv.org/abs/2508.09143. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_09143.Defs
public import Papers.arxiv_2508_09143.TorsionFrame

/-!
# Orthonormal Torsion Frame Geometry and Parametric Circle Identities

Cross-product vector identities in `EuclideanSpace ℝ (Fin 3)`, non-collinearity characterization,
right-handed orthonormal basis properties of `(frameAxisE, frameInPlaneY, frameNormalZ)`, Heron
factorization of `radialDist`, parameter inequalities `0 < 2 q ≤ p`, exact sphere-distance
identities for `torsionCirclePoint`, and signed dihedral characterization of `torsionAngle`.

## Main declarations

* `Papers.arxiv_2508_09143.inner_eucCross_perm`,
  `Papers.arxiv_2508_09143.inner_eucCross_eucCross`,
  `Papers.arxiv_2508_09143.eucCross_eucCross_left`,
  `Papers.arxiv_2508_09143.eucCross_eucCross_right`,
  `Papers.arxiv_2508_09143.eucCross_four`,
  `Papers.arxiv_2508_09143.eucCross_sub_ne_zero_iff_not_collinear`: scalar/vector triple and
  quadruple cross-product identities and non-collinearity criterion in `ℝ³`.
* `Papers.arxiv_2508_09143.norm_frameAxisE`, `Papers.arxiv_2508_09143.norm_frameUnitV`,
  `Papers.arxiv_2508_09143.norm_frameNormalZ`, `Papers.arxiv_2508_09143.norm_frameInPlaneY`,
  `Papers.arxiv_2508_09143.eucCross_frameAxisE_frameInPlaneY`,
  `Papers.arxiv_2508_09143.frame_basis_expansion`,
  `Papers.arxiv_2508_09143.sub_eq_axialProj_add_radialDist`: orthonormal right-handed frame API
  and half-plane decomposition of `xu - xv`.
* `Papers.arxiv_2508_09143.radialDist_pos_iff`,
  `Papers.arxiv_2508_09143.two_mul_torsionParamQ_pos`,
  `Papers.arxiv_2508_09143.two_mul_torsionParamQ_le_torsionParamP`: strict triangle inequality
  equivalence and distance-parameter bounds.
* `Papers.arxiv_2508_09143.norm_torsionCirclePoint_sub_xv`,
  `Papers.arxiv_2508_09143.norm_torsionCirclePoint_sub_xw`,
  `Papers.arxiv_2508_09143.norm_torsionCirclePoint_sub_xu_sq`,
  `Papers.arxiv_2508_09143.torsionCirclePoint_torsionAngle`,
  `Papers.arxiv_2508_09143.cos_torsionAngle_eq_torsionCosFromDist`,
  `Papers.arxiv_2508_09143.torsionAngle_torsionCirclePoint`: parametric circle distance formulas
  and torsion-angle inversion identities under standard Lean axioms.

## Source correspondence

* `arXiv:2508.09143v3`, `2026_jogo.tex`:
  * Section 2 orthonormal frame `(ê, ŷ, ẑ)`, parametric circle `torsionCirclePoint`, and
    distance-based torsion cosine formula `cos_torsionAngle_eq_torsionCosFromDist`.
  * Proof of Proposition 2 (Section 2): `two_mul_torsionParamQ_pos`,
    `two_mul_torsionParamQ_le_torsionParamP`.
  * Cross-product identities `(P1)–(P7)` in the proof of Proposition 6 (Section 3):
    `inner_eucCross_perm`, `eucCross_four`, `inner_eucCross_eucCross`,
    `eq_of_norm_eq_of_inner_eq_self`.
-/

public section

namespace Papers.arxiv_2508_09143

open scoped RealInnerProductSpace Matrix

private abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-! ### Cross-Product Inner and Triple Identities -/

private lemma inner_eq_dotProduct (x y : Vec3) : ⟪x, y⟫ = WithLp.ofLp x ⬝ᵥ WithLp.ofLp y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma norm_sub_ne_zero_of_ne {x y : Vec3} (h : x ≠ y) : ‖x - y‖ ≠ 0 :=
  norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)

/-- A vector in `ℝ³` is orthogonal to its cross product on the left. -/
@[simp]
theorem inner_eucCross_left (x y : EuclideanSpace ℝ (Fin 3)) : ⟪x, eucCross x y⟫ = 0 := by
  rw [inner_eq_dotProduct, ofLp_eucCross, dot_self_cross]

/-- A vector in `ℝ³` is orthogonal to its cross product on the right. -/
@[simp]
theorem inner_eucCross_right (x y : EuclideanSpace ℝ (Fin 3)) : ⟪y, eucCross x y⟫ = 0 := by
  rw [inner_eq_dotProduct, ofLp_eucCross, dot_cross_self]

@[simp]
theorem inner_eucCross_self_left (x y : EuclideanSpace ℝ (Fin 3)) : ⟪eucCross x y, x⟫ = 0 := by
  rw [real_inner_comm, inner_eucCross_left]

@[simp]
theorem inner_eucCross_self_right (x y : EuclideanSpace ℝ (Fin 3)) : ⟪eucCross x y, y⟫ = 0 := by
  rw [real_inner_comm, inner_eucCross_right]

/-- Cyclic permutation invariance of the scalar triple product in `ℝ³`. -/
theorem inner_eucCross_perm (x y z : EuclideanSpace ℝ (Fin 3)) :
    ⟪x, eucCross y z⟫ = ⟪z, eucCross x y⟫ := by
  simp only [inner_eq_dotProduct, ofLp_eucCross]
  rw [triple_product_permutation, triple_product_permutation]

/-- Binet-Cauchy scalar quadruple product identity for cross products in `ℝ³`. -/
theorem inner_eucCross_eucCross (u v w x : EuclideanSpace ℝ (Fin 3)) :
    ⟪eucCross u v, eucCross w x⟫ = ⟪u, w⟫ * ⟪v, x⟫ - ⟪u, x⟫ * ⟪v, w⟫ := by
  simp only [inner_eq_dotProduct, ofLp_eucCross, cross_dot_cross]

/-- Lagrange norm identity `‖u × v‖² = ‖u‖² ‖v‖² - ⟪u, v⟫²` in `ℝ³`. -/
theorem norm_eucCross_sq (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖eucCross u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eucCross_eucCross, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm v u]; ring

/-- Left-associated vector triple product expansion `(u × v) × w = ⟪u, w⟫ • v - ⟪v, w⟫ • u`. -/
theorem eucCross_eucCross_left (u v w : EuclideanSpace ℝ (Fin 3)) :
    eucCross (eucCross u v) w = ⟪u, w⟫ • v - ⟪v, w⟫ • u := by
  apply WithLp.ofLp_injective 2
  simp [inner_eq_dotProduct, ofLp_eucCross, cross_cross_eq_smul_sub_smul]

/-- Right-associated vector triple product expansion `u × (v × w) = ⟪u, w⟫ • v - ⟪u, v⟫ • w`. -/
theorem eucCross_eucCross_right (u v w : EuclideanSpace ℝ (Fin 3)) :
    eucCross u (eucCross v w) = ⟪u, w⟫ • v - ⟪u, v⟫ • w := by
  apply WithLp.ofLp_injective 2
  simp [inner_eq_dotProduct, ofLp_eucCross, cross_cross_eq_smul_sub_smul', dotProduct_comm]

/-- Vector quadruple product expansion `(u × v) × (w × x) = ⟪u × v, x⟫ • w - ⟪u × v, w⟫ • x`. -/
theorem eucCross_four (u v w x : EuclideanSpace ℝ (Fin 3)) :
    eucCross (eucCross u v) (eucCross w x) = ⟪eucCross u v, x⟫ • w - ⟪eucCross u v, w⟫ • x :=
  eucCross_eucCross_right (eucCross u v) w x

/-- Two vectors of equal Euclidean norm whose inner product equals their squared norm are equal. -/
theorem eq_of_norm_eq_of_inner_eq_self {u v : EuclideanSpace ℝ (Fin 3)}
    (hn : ‖u‖ = ‖v‖) (hi : ⟪u, v⟫ = ⟪u, u⟫) : u = v := by
  have hsq : ‖u - v‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, ← hn, hi, real_inner_self_eq_norm_sq]; ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- For three points `xu, xv, xw ∈ ℝ³`, the cross product `(xw - xv) × (xu - xv)` is nonzero if
and only if `{xu, xv, xw}` is not collinear. -/
theorem eucCross_sub_ne_zero_iff_not_collinear (xu xv xw : EuclideanSpace ℝ (Fin 3)) :
    eucCross (xw - xv) (xu - xv) ≠ 0 ↔
      ¬ Collinear ℝ ({xu, xv, xw} : Set (EuclideanSpace ℝ (Fin 3))) := by
  have hSet : ({xu, xv, xw} : Set Vec3) = {xv, xw, xu} := by ext p; simp [or_left_comm, or_comm]
  rw [hSet, ← affineIndependent_iff_not_collinear_set,
    affineIndependent_iff_linearIndependent_vsub ℝ ![xv, xw, xu] 0,
    ← (WithLp.ofLp_injective 2).ne_iff, ofLp_eucCross, WithLp.ofLp_zero,
    crossProduct_ne_zero_iff_linearIndependent,
    ← LinearMap.linearIndependent_iff (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.ker]
  let e : Fin 2 ≃ {i : Fin 3 // i ≠ 0} :=
    { toFun := fun j ↦ if j = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩
      invFun := fun i ↦ if i.1 = 1 then 0 else 1
      left_inv := fun j ↦ by fin_cases j <;> rfl
      right_inv := fun ⟨i, hi⟩ ↦ by fin_cases i <;> first | exact (hi rfl).elim | rfl }
  have heq : ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap ∘
        ![WithLp.ofLp (xw - xv), WithLp.ofLp (xu - xv)]) =
      ((fun i : {i : Fin 3 // i ≠ 0} ↦ ![xv, xw, xu] i -ᵥ ![xv, xw, xu] 0) ∘ e) := by
    funext j; fin_cases j <;> rfl
  rw [heq, linearIndependent_equiv e]

/-! ### Orthonormal Right-Handed Reference Frame -/

section OrthonormalFrame

variable {xu xv xw : EuclideanSpace ℝ (Fin 3)}

/-- Unit norm of `frameAxisE xv xw` whenever `xw ≠ xv`. -/
theorem norm_frameAxisE_of_ne (h : xw ≠ xv) : ‖frameAxisE xv xw‖ = 1 := by
  rw [frameAxisE_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_sub_ne_zero_of_ne h)]

/-- Unit norm of `frameAxisE xv xw` for non-collinear `{xu, xv, xw}`. -/
theorem norm_frameAxisE (hnc : ¬ Collinear ℝ ({xu, xv, xw} : Set (EuclideanSpace ℝ (Fin 3)))) :
    ‖frameAxisE xv xw‖ = 1 :=
  norm_frameAxisE_of_ne (ne₂₃_of_not_collinear hnc).symm

/-- Unit norm of `frameUnitV xu xv` whenever `xu ≠ xv`. -/
theorem norm_frameUnitV_of_ne (h : xu ≠ xv) : ‖frameUnitV xu xv‖ = 1 := by
  rw [frameUnitV_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_sub_ne_zero_of_ne h)]

/-- Unit norm of `frameUnitV xu xv` for non-collinear `{xu, xv, xw}`. -/
theorem norm_frameUnitV (hnc : ¬ Collinear ℝ ({xu, xv, xw} : Set (EuclideanSpace ℝ (Fin 3)))) :
    ‖frameUnitV xu xv‖ = 1 :=
  norm_frameUnitV_of_ne (ne₁₂_of_not_collinear hnc)

/-- Positive-scalar proportionality between `frameNormalZ xu xv xw` and `(xw - xv) × (xu - xv)`
for non-collinear `{xu, xv, xw}`. -/
theorem frameNormalZ_eq_norm_inv_smul_eucCross
    (hnc : ¬ Collinear ℝ ({xu, xv, xw} : Set (EuclideanSpace ℝ (Fin 3)))) :
    frameNormalZ xu xv xw =
      ‖eucCross (xw - xv) (xu - xv)‖⁻¹ • eucCross (xw - xv) (xu - xv) := by
  have hxw : 0 < ‖xw - xv‖ := norm_sub_pos_iff.mpr (ne₂₃_of_not_collinear hnc).symm
  have hxu : 0 < ‖xu - xv‖ := norm_sub_pos_iff.mpr (ne₁₂_of_not_collinear hnc)
  have hc : 0 < ‖xw - xv‖⁻¹ * ‖xu - xv‖⁻¹ := by positivity
  have hcrEq : eucCross (frameAxisE xv xw) (frameUnitV xu xv) =
      (‖xw - xv‖⁻¹ * ‖xu - xv‖⁻¹) • eucCross (xw - xv) (xu - xv) := by
    rw [frameAxisE_def, frameUnitV_def, eucCross_smul_left, eucCross_smul_right, smul_smul]
  rw [frameNormalZ_def, hcrEq, norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_inv, smul_smul]
  congr 1; field_simp

/-- Unit norm of the plane normal `frameNormalZ xu xv xw` for non-collinear `{xu, xv, xw}`. -/
theorem norm_frameNormalZ (hnc : ¬ Collinear ℝ ({xu, xv, xw} : Set (EuclideanSpace ℝ (Fin 3)))) :
    ‖frameNormalZ xu xv xw‖ = 1 := by
  have hcr := (eucCross_sub_ne_zero_iff_not_collinear xu xv xw).mpr hnc
  rw [frameNormalZ_eq_norm_inv_smul_eucCross hnc, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hcr)]

/-- Orthogonality of `frameAxisE` and `frameNormalZ`. -/
@[simp]
theorem inner_frameAxisE_frameNormalZ (xu xv xw : EuclideanSpace ℝ (Fin 3)) :
    ⟪frameAxisE xv xw, frameNormalZ xu xv xw⟫ = 0 := by
  rw [frameNormalZ_def, inner_smul_right, inner_eucCross_left, mul_zero]

@[simp]
theorem inner_frameNormalZ_frameAxisE (xu xv xw : EuclideanSpace ℝ (Fin 3)) :
    ⟪frameNormalZ xu xv xw, frameAxisE xv xw⟫ = 0 := by
  rw [real_inner_comm, inner_frameAxisE_frameNormalZ]

/-- Orthogonality of `frameAxisE` and `frameInPlaneY`. -/
@[simp]
theorem inner_frameAxisE_frameInPlaneY (xu xv xw : EuclideanSpace ℝ (Fin 3)) :
    ⟪frameAxisE xv xw, frameInPlaneY xu xv xw⟫ = 0 := by
  rw [frameInPlaneY_def, inner_smul_right, inner_eucCross_right, mul_zero]

@[simp]
theorem inner_frameInPlaneY_frameAxisE (xu xv xw : EuclideanSpace ℝ (Fin 3)) :
    ⟪frameInPlaneY xu xv xw, frameAxisE xv xw⟫ = 0 := by
  rw [real_inner_comm, inner_frameAxisE_frameInPlaneY]

/-- Orthogonality of `frameInPlaneY` and `frameNormalZ`. -/
@[simp]
theorem inner_frameInPlaneY_frameNormalZ (xu xv xw : EuclideanSpace ℝ (Fin 3)) :
    ⟪frameInPlaneY xu xv xw, frameNormalZ xu xv xw⟫ = 0 := by
  rw [frameInPlaneY_def, inner_smul_left, RCLike.conj_to_real, inner_eucCross_self_left, mul_zero]

@[simp]
theorem inner_frameNormalZ_frameInPlaneY (xu xv xw : EuclideanSpace ℝ (Fin 3)) :
    ⟪frameNormalZ xu xv xw, frameInPlaneY xu xv xw⟫ = 0 := by
  rw [real_inner_comm, inner_frameInPlaneY_frameNormalZ]

/-- Right-handed cross-product relation `ẑ × ê = ŷ` for non-collinear `{xu, xv, xw}`. -/
theorem eucCross_frameNormalZ_frameAxisE
    (hnc : ¬ Collinear ℝ ({xu, xv, xw} : Set (EuclideanSpace ℝ (Fin 3)))) :
    eucCross (frameNormalZ xu xv xw) (frameAxisE xv xw) = frameInPlaneY xu xv xw := by
  have hsq : ‖eucCross (frameNormalZ xu xv xw) (frameAxisE xv xw)‖ ^ 2 = 1 := by
    rw [norm_eucCross_sq, norm_frameNormalZ hnc, norm_frameAxisE hnc,
      inner_frameNormalZ_frameAxisE]; ring
  have hn : ‖eucCross (frameNormalZ xu xv xw) (frameAxisE xv xw)‖ = 1 := by
    nlinarith [norm_nonneg (eucCross (frameNormalZ xu xv xw) (frameAxisE xv xw))]
  rw [frameInPlaneY_def, hn, inv_one, one_smul]

/-- Unit norm of `frameInPlaneY xu xv xw` for non-collinear `{xu, xv, xw}`. -/
theorem norm_frameInPlaneY (hnc : ¬ Collinear ℝ ({xu, xv, xw} : Set (EuclideanSpace ℝ (Fin 3)))) :
    ‖frameInPlaneY xu xv xw‖ = 1 := by
  have hsq : ‖frameInPlaneY xu xv xw‖ ^ 2 = 1 := by
    rw [← eucCross_frameNormalZ_frameAxisE hnc, norm_eucCross_sq, norm_frameNormalZ hnc,
      norm_frameAxisE hnc, inner_frameNormalZ_frameAxisE]; ring
  nlinarith [norm_nonneg (frameInPlaneY xu xv xw)]

/-- Right-handed cross-product relation `ê × ŷ = ẑ` for non-collinear `{xu, xv, xw}`. -/
theorem eucCross_frameAxisE_frameInPlaneY
    (hnc : ¬ Collinear ℝ ({xu, xv, xw} : Set (EuclideanSpace ℝ (Fin 3)))) :
    eucCross (frameAxisE xv xw) (frameInPlaneY xu xv xw) = frameNormalZ xu xv xw := by
  rw [← eucCross_frameNormalZ_frameAxisE hnc, eucCross_eucCross_right,
    real_inner_self_eq_norm_sq, norm_frameAxisE hnc, inner_frameAxisE_frameNormalZ]; simp

/-- Right-handed cross-product relation `ŷ × ẑ = ê` for non-collinear `{xu, xv, xw}`. -/
theorem eucCross_frameInPlaneY_frameNormalZ
    (hnc : ¬ Collinear ℝ ({xu, xv, xw} : Set (EuclideanSpace ℝ (Fin 3)))) :
    eucCross (frameInPlaneY xu xv xw) (frameNormalZ xu xv xw) = frameAxisE xv xw := by
  rw [← eucCross_frameNormalZ_frameAxisE hnc, eucCross_eucCross_left,
    real_inner_self_eq_norm_sq, norm_frameNormalZ hnc, inner_frameAxisE_frameNormalZ]; simp

/-- Cross-product relation `c(u, v, w, z) = ê × b(u, v, w, z)` for non-collinear `{xu, xv, xw}`. -/
theorem circleAxisC_eq_eucCross_circleAxisB
    (hnc : ¬ Collinear ℝ ({xu, xv, xw} : Set (EuclideanSpace ℝ (Fin 3)))) (dzv dzw : ℝ) :
    circleAxisC xu xv xw dzv dzw =
      eucCross (frameAxisE xv xw) (circleAxisB xu xv xw dzv dzw) := by
  rw [circleAxisB_def, circleAxisC_def, eucCross_smul_right,
    eucCross_frameAxisE_frameInPlaneY hnc]

/-- Norm of `circleAxisB` equals `radialDist ‖xw - xv‖ dzv dzw` for non-collinear `{xu, xv, xw}`. -/
theorem norm_circleAxisB (hnc : ¬ Collinear ℝ ({xu, xv, xw} : Set (EuclideanSpace ℝ (Fin 3))))
    (dzv dzw : ℝ) : ‖circleAxisB xu xv xw dzv dzw‖ = radialDist ‖xw - xv‖ dzv dzw := by
  rw [circleAxisB_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (radialDist_nonneg _ _ _),
    norm_frameInPlaneY hnc, mul_one]

/-- Norm of `circleAxisC` equals `radialDist ‖xw - xv‖ dzv dzw` for non-collinear `{xu, xv, xw}`. -/
theorem norm_circleAxisC (hnc : ¬ Collinear ℝ ({xu, xv, xw} : Set (EuclideanSpace ℝ (Fin 3))))
    (dzv dzw : ℝ) : ‖circleAxisC xu xv xw dzv dzw‖ = radialDist ‖xw - xv‖ dzv dzw := by
  rw [circleAxisC_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (radialDist_nonneg _ _ _),
    norm_frameNormalZ hnc, mul_one]

/-- Orthonormal basis expansion of any vector `v ∈ ℝ³` in `(ê, ŷ, ẑ)` for non-collinear
`{xu, xv, xw}`. -/
theorem frame_basis_expansion
    (hnc : ¬ Collinear ℝ ({xu, xv, xw} : Set (EuclideanSpace ℝ (Fin 3))))
    (v : EuclideanSpace ℝ (Fin 3)) :
    v = ⟪v, frameAxisE xv xw⟫ • frameAxisE xv xw +
        ⟪v, frameInPlaneY xu xv xw⟫ • frameInPlaneY xu xv xw +
        ⟪v, frameNormalZ xu xv xw⟫ • frameNormalZ xu xv xw := by
  set eHat := frameAxisE xv xw
  set yHat := frameInPlaneY xu xv xw
  set zHat := frameNormalZ xu xv xw
  set w := v - (⟪v, eHat⟫ • eHat + ⟪v, yHat⟫ • yHat + ⟪v, zHat⟫ • zHat)
  have hwE : ⟪w, eHat⟫ = 0 := by
    simp [w, inner_sub_left, inner_add_left, inner_smul_left, norm_frameAxisE hnc, eHat, yHat, zHat]
  have hwY : ⟪w, yHat⟫ = 0 := by
    simp [w, inner_sub_left, inner_add_left, inner_smul_left, norm_frameInPlaneY hnc, eHat, yHat,
      zHat]
  have hwZ : ⟪w, zHat⟫ = 0 := by
    simp [w, inner_sub_left, inner_add_left, inner_smul_left, norm_frameNormalZ hnc, eHat, yHat,
      zHat]
  have hcr : eucCross w zHat = 0 := by
    rw [show zHat = eucCross eHat yHat from (eucCross_frameAxisE_frameInPlaneY hnc).symm,
      eucCross_eucCross_right, hwY, hwE]; simp
  have hLag := norm_eucCross_sq w zHat
  rw [hcr, norm_zero, norm_frameNormalZ hnc, hwZ] at hLag
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))

/-- Parseval identity `‖v‖² = ⟪v, ê⟫² + ⟪v, ŷ⟫² + ⟪v, ẑ⟫²` for non-collinear `{xu, xv, xw}`. -/
theorem norm_sq_eq_frame_coords
    (hnc : ¬ Collinear ℝ ({xu, xv, xw} : Set (EuclideanSpace ℝ (Fin 3))))
    (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = ⟪v, frameAxisE xv xw⟫ ^ 2 + ⟪v, frameInPlaneY xu xv xw⟫ ^ 2 +
      ⟪v, frameNormalZ xu xv xw⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  nth_rw 2 [frame_basis_expansion hnc v]
  simp only [inner_add_right, inner_smul_right]; ring

private lemma norm_frame_comb_sq (hnc : ¬ Collinear ℝ ({xu, xv, xw} : Set Vec3)) (α β γ : ℝ) :
    ‖α • frameAxisE xv xw + β • frameInPlaneY xu xv xw + γ • frameNormalZ xu xv xw‖ ^ 2 =
      α ^ 2 + β ^ 2 + γ ^ 2 := by
  set u := α • frameAxisE xv xw + β • frameInPlaneY xu xv xw + γ • frameNormalZ xu xv xw
  rw [norm_sq_eq_frame_coords hnc u]
  have h1 : ⟪u, frameAxisE xv xw⟫ = α := by
    simp [u, inner_add_left, inner_smul_left, norm_frameAxisE hnc]
  have h2 : ⟪u, frameInPlaneY xu xv xw⟫ = β := by
    simp [u, inner_add_left, inner_smul_left, norm_frameInPlaneY hnc]
  have h3 : ⟪u, frameNormalZ xu xv xw⟫ = γ := by
    simp [u, inner_add_left, inner_smul_left, norm_frameNormalZ hnc]
  rw [h1, h2, h3]

/-- Axial projection formula `⟪xz - xv, ê⟫ = axialProj ‖xw - xv‖ ‖xz - xv‖ ‖xz - xw‖` whenever
`xw ≠ xv`. -/
theorem inner_sub_frameAxisE (h : xw ≠ xv) (xz : EuclideanSpace ℝ (Fin 3)) :
    ⟪xz - xv, frameAxisE xv xw⟫ = axialProj ‖xw - xv‖ ‖xz - xv‖ ‖xz - xw‖ := by
  have hd : ‖xw - xv‖ ≠ 0 := norm_sub_ne_zero_of_ne h
  have hsub : ‖xz - xw‖ ^ 2 = ‖xz - xv‖ ^ 2 - 2 * ⟪xz - xv, xw - xv⟫ + ‖xw - xv‖ ^ 2 := by
    rw [show xz - xw = (xz - xv) - (xw - xv) by abel, norm_sub_sq_real]
  rw [frameAxisE_def, inner_smul_right, axialProj_def]; field_simp [hd]; linarith

private lemma radialDist_eq_sqrt_coords (hnc : ¬ Collinear ℝ ({xu, xv, xw} : Set Vec3))
    (xz : Vec3) :
    radialDist ‖xw - xv‖ ‖xz - xv‖ ‖xz - xw‖ =
      Real.sqrt (⟪xz - xv, frameInPlaneY xu xv xw⟫ ^ 2 +
        ⟪xz - xv, frameNormalZ xu xv xw⟫ ^ 2) := by
  have hp := norm_sq_eq_frame_coords hnc (xz - xv)
  rw [inner_sub_frameAxisE (ne₂₃_of_not_collinear hnc).symm xz] at hp
  rw [radialDist_def]; congr 1; linarith

private lemma inner_sub_frameInPlaneY_pos (hnc : ¬ Collinear ℝ ({xu, xv, xw} : Set Vec3)) :
    0 < ⟪xu - xv, frameInPlaneY xu xv xw⟫ := by
  have hcr := (eucCross_sub_ne_zero_iff_not_collinear xu xv xw).mpr hnc
  have hxw : 0 < ‖xw - xv‖ := norm_sub_pos_iff.mpr (ne₂₃_of_not_collinear hnc).symm
  have hpos : 0 < ‖eucCross (xw - xv) (xu - xv)‖ := norm_pos_iff.mpr hcr
  rw [← eucCross_frameNormalZ_frameAxisE hnc, inner_eucCross_perm, inner_eucCross_perm,
    frameAxisE_def, eucCross_smul_left, frameNormalZ_eq_norm_inv_smul_eucCross hnc,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  have hval : ‖eucCross (xw - xv) (xu - xv)‖⁻¹ *
      (‖xw - xv‖⁻¹ * ‖eucCross (xw - xv) (xu - xv)‖ ^ 2) =
      ‖xw - xv‖⁻¹ * ‖eucCross (xw - xv) (xu - xv)‖ := by field_simp [hpos.ne']
  rw [hval]; positivity

/-- Strict positivity of the reference radial distance `radialDist ‖xw - xv‖ ‖xu - xv‖ ‖xu - xw‖`
for non-collinear `{xu, xv, xw}`. -/
theorem radialDist_ref_pos (hnc : ¬ Collinear ℝ ({xu, xv, xw} : Set (EuclideanSpace ℝ (Fin 3)))) :
    0 < radialDist ‖xw - xv‖ ‖xu - xv‖ ‖xu - xw‖ := by
  have hyPos := inner_sub_frameInPlaneY_pos hnc
  rw [radialDist_eq_sqrt_coords hnc xu]
  exact Real.sqrt_pos_of_pos (by nlinarith [sq_nonneg ⟪xu - xv, frameNormalZ xu xv xw⟫])

/-- Half-plane decomposition `xu - xv = λ(v, w, u) ê + ρ(v, w, u) ŷ` for non-collinear
`{xu, xv, xw}`. -/
theorem sub_eq_axialProj_add_radialDist
    (hnc : ¬ Collinear ℝ ({xu, xv, xw} : Set (EuclideanSpace ℝ (Fin 3)))) :
    xu - xv = axialProj ‖xw - xv‖ ‖xu - xv‖ ‖xu - xw‖ • frameAxisE xv xw +
      radialDist ‖xw - xv‖ ‖xu - xv‖ ‖xu - xw‖ • frameInPlaneY xu xv xw := by
  have hzZero : ⟪xu - xv, frameNormalZ xu xv xw⟫ = 0 := by
    rw [frameNormalZ_eq_norm_inv_smul_eucCross hnc, inner_smul_right, inner_eucCross_right,
      mul_zero]
  have hyEq : ⟪xu - xv, frameInPlaneY xu xv xw⟫ = radialDist ‖xw - xv‖ ‖xu - xv‖ ‖xu - xw‖ := by
    rw [radialDist_eq_sqrt_coords hnc xu, hzZero, zero_pow two_ne_zero, add_zero,
      Real.sqrt_sq (inner_sub_frameInPlaneY_pos hnc).le]
  conv_lhs => rw [frame_basis_expansion hnc (xu - xv)]
  rw [inner_sub_frameAxisE (ne₂₃_of_not_collinear hnc).symm xu, hyEq, hzZero, zero_smul, add_zero]

end OrthonormalFrame

/-! ### Heron Factorization, Strict Triangle Inequalities, and Parameter Bounds -/

/-- Heron factorization of `dzv² - axialProj dwv dzv dzw²` whenever `dwv ≠ 0`. -/
theorem sub_axialProj_sq_mul_four_sq {dwv : ℝ} (hdwv : dwv ≠ 0) (dzv dzw : ℝ) :
    (dzv ^ 2 - axialProj dwv dzv dzw ^ 2) * (4 * dwv ^ 2) =
      (dwv + dzv + dzw) * (dwv + dzv - dzw) * (dzw + dwv - dzv) * (dzw + dzv - dwv) := by
  rw [axialProj_def]; field_simp [hdwv]; ring

/-- Nonnegativity criterion `0 ≤ dzv² - axialProj dwv dzv dzw²` in terms of triangle inequalities
when `0 < dwv`, `0 ≤ dzv`, and `0 ≤ dzw`. -/
theorem sub_axialProj_sq_nonneg_iff {dwv dzv dzw : ℝ} (hdwv : 0 < dwv) (hdzv : 0 ≤ dzv)
    (hdzw : 0 ≤ dzw) :
    0 ≤ dzv ^ 2 - axialProj dwv dzv dzw ^ 2 ↔ |dwv - dzv| ≤ dzw ∧ dzw ≤ dwv + dzv := by
  have hfac : (dzv ^ 2 - axialProj dwv dzv dzw ^ 2) * (4 * dwv ^ 2) =
      ((dwv + dzv) ^ 2 - dzw ^ 2) * (dzw ^ 2 - (dwv - dzv) ^ 2) := by
    rw [sub_axialProj_sq_mul_four_sq hdwv.ne']; ring
  have hpos4 : 0 < 4 * dwv ^ 2 := by positivity
  constructor
  · intro hnn
    have hprod := hfac ▸ mul_nonneg hnn hpos4.le
    have hsum : (dwv - dzv) ^ 2 ≤ (dwv + dzv) ^ 2 := by nlinarith
    have hA : 0 ≤ (dwv + dzv) ^ 2 - dzw ^ 2 := by
      by_contra hlt; push Not at hlt; nlinarith [show 0 < dzw ^ 2 - (dwv - dzv) ^ 2 by linarith]
    have hB : 0 ≤ dzw ^ 2 - (dwv - dzv) ^ 2 := by
      by_contra hlt; push Not at hlt; nlinarith [show 0 < (dwv + dzv) ^ 2 - dzw ^ 2 by linarith]
    have h1 : |dwv - dzv| ≤ dzw := by
      have hsq : |dwv - dzv| ^ 2 ≤ dzw ^ 2 := by rw [sq_abs]; linarith
      nlinarith [abs_nonneg (dwv - dzv)]
    exact ⟨h1, by nlinarith⟩
  · rintro ⟨h1, h2⟩
    have hB : 0 ≤ dzw ^ 2 - (dwv - dzv) ^ 2 := by
      have hsq : (dwv - dzv) ^ 2 ≤ dzw ^ 2 := by
        rw [← sq_abs (dwv - dzv)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      linarith
    exact nonneg_of_mul_nonneg_left (hfac.symm ▸ mul_nonneg (by nlinarith) hB) hpos4

/-- For positive side lengths `dwv, dzv, dzw`, `0 < radialDist dwv dzv dzw` holds if and only if
`StrictTriangleInequalities dwv dzv dzw` holds. -/
theorem radialDist_pos_iff {dwv dzv dzw : ℝ} (hdwv : 0 < dwv) (hdzv : 0 < dzv)
    (hdzw : 0 < dzw) :
    0 < radialDist dwv dzv dzw ↔ StrictTriangleInequalities dwv dzv dzw := by
  rw [radialDist_def, Real.sqrt_pos, strictTriangleInequalities_iff]
  have hfac : (dzv ^ 2 - axialProj dwv dzv dzw ^ 2) * (4 * dwv ^ 2) =
      ((dwv + dzv) ^ 2 - dzw ^ 2) * (dzw ^ 2 - (dwv - dzv) ^ 2) := by
    rw [sub_axialProj_sq_mul_four_sq hdwv.ne']; ring
  have hpos4 : 0 < 4 * dwv ^ 2 := by positivity
  constructor
  · intro hpos
    have hprod := hfac ▸ mul_pos hpos hpos4
    have hsum : (dwv - dzv) ^ 2 < (dwv + dzv) ^ 2 := by nlinarith
    have hA : 0 < (dwv + dzv) ^ 2 - dzw ^ 2 := by
      by_contra hle; push Not at hle; nlinarith [show 0 < dzw ^ 2 - (dwv - dzv) ^ 2 by linarith]
    have hB : 0 < dzw ^ 2 - (dwv - dzv) ^ 2 := by
      by_contra hle; push Not at hle; nlinarith [show 0 < (dwv + dzv) ^ 2 - dzw ^ 2 by linarith]
    refine ⟨?_, ?_, ?_⟩ <;> (by_contra hle; push Not at hle; nlinarith)
  · rintro ⟨h1, h2, h3⟩
    exact pos_of_mul_pos_left (hfac.symm ▸ mul_pos (by nlinarith) (by nlinarith)) hpos4.le

/-- For `xw ≠ xv`, `0 < radialDist ‖xw - xv‖ ‖xz - xv‖ ‖xz - xw‖` holds if and only if
`{xv, xw, xz}` is not collinear. -/
theorem radialDist_norm_pos_iff_not_collinear {xv xw : EuclideanSpace ℝ (Fin 3)} (h : xw ≠ xv)
    (xz : EuclideanSpace ℝ (Fin 3)) :
    0 < radialDist ‖xw - xv‖ ‖xz - xv‖ ‖xz - xw‖ ↔
      ¬ Collinear ℝ ({xv, xw, xz} : Set (EuclideanSpace ℝ (Fin 3))) := by
  have hSet : ({xz, xv, xw} : Set Vec3) = {xv, xw, xz} := by ext p; simp [or_left_comm, or_comm]
  constructor
  · intro hr hcol
    have hmem : (xz -ᵥ xv) +ᵥ xv ∈ line[ℝ, xv, xw] :=
      (vsub_vadd xz xv).symm ▸ hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) h.symm
    rcases vadd_left_mem_affineSpan_pair.mp hmem with ⟨r, hrEq⟩
    have hsubV : xz - xv = r • (xw - xv) := hrEq.symm
    have hsubW : xz - xw = (r - 1) • (xw - xv) := by
      rw [show xz - xw = (xz - xv) - (xw - xv) by abel, hsubV, sub_smul, one_smul]
    have hd : ‖xw - xv‖ ≠ 0 := norm_sub_ne_zero_of_ne h
    have hnormV : ‖xz - xv‖ ^ 2 = r ^ 2 * ‖xw - xv‖ ^ 2 := by
      rw [hsubV, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hnormW : ‖xz - xw‖ ^ 2 = (r - 1) ^ 2 * ‖xw - xv‖ ^ 2 := by
      rw [hsubW, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hzero : ‖xz - xv‖ ^ 2 - axialProj ‖xw - xv‖ ‖xz - xv‖ ‖xz - xw‖ ^ 2 = 0 := by
      rw [axialProj_def, hnormV, hnormW]; field_simp [hd]; ring
    rw [radialDist_def, hzero, Real.sqrt_zero] at hr
    exact lt_irrefl 0 hr
  · exact fun hnc ↦ radialDist_ref_pos (hSet ▸ hnc)

/-- Positivity `0 < 2 * torsionParamQ dwv dvu dwu dzv dzw` when both radial distances are
positive. -/
theorem two_mul_torsionParamQ_pos {dwv dvu dwu dzv dzw : ℝ}
    (hρu : 0 < radialDist dwv dvu dwu) (hρz : 0 < radialDist dwv dzv dzw) :
    0 < 2 * torsionParamQ dwv dvu dwu dzv dzw := by
  rw [torsionParamQ_def]; positivity

/-- Universal inequality `2 * torsionParamQ dwv dvu dwu dzv dzw ≤ torsionParamP dwv dvu dwu dzv dzw`
from completing squares. -/
theorem two_mul_torsionParamQ_le_torsionParamP (dwv dvu dwu dzv dzw : ℝ) :
    2 * torsionParamQ dwv dvu dwu dzv dzw ≤ torsionParamP dwv dvu dwu dzv dzw := by
  rw [torsionParamQ_def, torsionParamP_def]
  nlinarith [sq_nonneg (axialProj dwv dzv dzw - axialProj dwv dvu dwu),
    sq_nonneg (radialDist dwv dzv dzw - radialDist dwv dvu dwu)]

/-! ### Parametric Circle Distance Identities and Torsion Angle Inversion -/

section ParametricCircle

variable {xu xv xw : EuclideanSpace ℝ (Fin 3)}

private lemma torsionCirclePoint_sub_xv (dzv dzw τ : ℝ) :
    torsionCirclePoint xu xv xw dzv dzw τ - xv =
      axialProj ‖xw - xv‖ dzv dzw • frameAxisE xv xw +
        (radialDist ‖xw - xv‖ dzv dzw * Real.cos τ) • frameInPlaneY xu xv xw +
        (radialDist ‖xw - xv‖ dzv dzw * Real.sin τ) • frameNormalZ xu xv xw := by
  rw [torsionCirclePoint_def, circleCenterA_def, circleAxisB_def, circleAxisC_def,
    smul_smul, smul_smul, mul_comm (Real.cos τ), mul_comm (Real.sin τ)]; abel

/-- Every point on `torsionCirclePoint xu xv xw dzv dzw` lies at distance `dzv` from `xv` when
`0 ≤ dzv` and `axialProj ‖xw - xv‖ dzv dzw ^ 2 ≤ dzv ^ 2`. -/
theorem norm_torsionCirclePoint_sub_xv
    (hnc : ¬ Collinear ℝ ({xu, xv, xw} : Set (EuclideanSpace ℝ (Fin 3))))
    {dzv dzw : ℝ} (hdzv : 0 ≤ dzv) (hax : axialProj ‖xw - xv‖ dzv dzw ^ 2 ≤ dzv ^ 2) (τ : ℝ) :
    ‖torsionCirclePoint xu xv xw dzv dzw τ - xv‖ = dzv := by
  have hρ : radialDist ‖xw - xv‖ dzv dzw ^ 2 = dzv ^ 2 - axialProj ‖xw - xv‖ dzv dzw ^ 2 := by
    rw [radialDist_def, Real.sq_sqrt (sub_nonneg.mpr hax)]
  have hsq : ‖torsionCirclePoint xu xv xw dzv dzw τ - xv‖ ^ 2 = dzv ^ 2 := by
    rw [torsionCirclePoint_sub_xv, norm_frame_comb_sq hnc]
    calc _ = axialProj ‖xw - xv‖ dzv dzw ^ 2 +
            radialDist ‖xw - xv‖ dzv dzw ^ 2 * (Real.cos τ ^ 2 + Real.sin τ ^ 2) := by ring
      _ = dzv ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one, hρ]; ring
  nlinarith [norm_nonneg (torsionCirclePoint xu xv xw dzv dzw τ - xv)]

/-- Every point on `torsionCirclePoint xu xv xw dzv dzw` lies at distance `dzw` from `xw` when
`0 ≤ dzw` and `axialProj ‖xw - xv‖ dzv dzw ^ 2 ≤ dzv ^ 2`. -/
theorem norm_torsionCirclePoint_sub_xw
    (hnc : ¬ Collinear ℝ ({xu, xv, xw} : Set (EuclideanSpace ℝ (Fin 3))))
    {dzv dzw : ℝ} (hdzw : 0 ≤ dzw) (hax : axialProj ‖xw - xv‖ dzv dzw ^ 2 ≤ dzv ^ 2) (τ : ℝ) :
    ‖torsionCirclePoint xu xv xw dzv dzw τ - xw‖ = dzw := by
  set d := ‖xw - xv‖
  have hd : d ≠ 0 := norm_sub_ne_zero_of_ne (ne₂₃_of_not_collinear hnc).symm
  have hxwEq : xw - xv = d • frameAxisE xv xw := by
    rw [frameAxisE_def, smul_smul, mul_inv_cancel₀ hd, one_smul]
  have hdiff : torsionCirclePoint xu xv xw dzv dzw τ - xw =
      (axialProj d dzv dzw - d) • frameAxisE xv xw +
        (radialDist d dzv dzw * Real.cos τ) • frameInPlaneY xu xv xw +
        (radialDist d dzv dzw * Real.sin τ) • frameNormalZ xu xv xw := by
    rw [show torsionCirclePoint xu xv xw dzv dzw τ - xw =
        (torsionCirclePoint xu xv xw dzv dzw τ - xv) - d • frameAxisE xv xw by rw [← hxwEq]; abel,
      torsionCirclePoint_sub_xv, sub_smul]; abel
  have hρ : radialDist d dzv dzw ^ 2 = dzv ^ 2 - axialProj d dzv dzw ^ 2 := by
    rw [radialDist_def, Real.sq_sqrt (sub_nonneg.mpr hax)]
  have hsq : ‖torsionCirclePoint xu xv xw dzv dzw τ - xw‖ ^ 2 = dzw ^ 2 := by
    rw [hdiff, norm_frame_comb_sq hnc]
    calc _ = (axialProj d dzv dzw - d) ^ 2 +
            radialDist d dzv dzw ^ 2 * (Real.cos τ ^ 2 + Real.sin τ ^ 2) := by ring
      _ = dzv ^ 2 + d ^ 2 - 2 * d * axialProj d dzv dzw := by
        rw [Real.cos_sq_add_sin_sq, mul_one, hρ]; ring
      _ = dzw ^ 2 := by rw [axialProj_def]; field_simp [hd]; ring
  nlinarith [norm_nonneg (torsionCirclePoint xu xv xw dzv dzw τ - xw)]

/-- Squared distance identity `‖x_z(τ) - xu‖² = p - 2 q cos τ` for non-collinear `{xu, xv, xw}`. -/
theorem norm_torsionCirclePoint_sub_xu_sq
    (hnc : ¬ Collinear ℝ ({xu, xv, xw} : Set (EuclideanSpace ℝ (Fin 3)))) (dzv dzw τ : ℝ) :
    ‖torsionCirclePoint xu xv xw dzv dzw τ - xu‖ ^ 2 =
      torsionParamP ‖xw - xv‖ ‖xu - xv‖ ‖xu - xw‖ dzv dzw -
        2 * torsionParamQ ‖xw - xv‖ ‖xu - xv‖ ‖xu - xw‖ dzv dzw * Real.cos τ := by
  set lamU := axialProj ‖xw - xv‖ ‖xu - xv‖ ‖xu - xw‖
  set rhoU := radialDist ‖xw - xv‖ ‖xu - xv‖ ‖xu - xw‖
  set lamZ := axialProj ‖xw - xv‖ dzv dzw
  set rhoZ := radialDist ‖xw - xv‖ dzv dzw
  have hxuEq : xu - xv = lamU • frameAxisE xv xw + rhoU • frameInPlaneY xu xv xw :=
    sub_eq_axialProj_add_radialDist hnc
  have hdiff : torsionCirclePoint xu xv xw dzv dzw τ - xu =
      (lamZ - lamU) • frameAxisE xv xw + (rhoZ * Real.cos τ - rhoU) • frameInPlaneY xu xv xw +
        (rhoZ * Real.sin τ) • frameNormalZ xu xv xw := by
    rw [show torsionCirclePoint xu xv xw dzv dzw τ - xu =
        (torsionCirclePoint xu xv xw dzv dzw τ - xv) -
          (lamU • frameAxisE xv xw + rhoU • frameInPlaneY xu xv xw) by rw [← hxuEq]; abel,
      torsionCirclePoint_sub_xv, sub_smul, sub_smul]; abel
  rw [hdiff, norm_frame_comb_sq hnc, torsionParamP_def, torsionParamQ_def]
  calc _ = (lamZ - lamU) ^ 2 + rhoZ ^ 2 * (Real.cos τ ^ 2 + Real.sin τ ^ 2) + rhoU ^ 2 -
          2 * (rhoZ * rhoU) * Real.cos τ := by ring
    _ = _ := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Cosine of `torsionAngle xu xv xw xz` as the normalized `ŷ`-component when `{xu, xv, xw}` is
not collinear and `0 < radialDist ‖xw - xv‖ ‖xz - xv‖ ‖xz - xw‖`. -/
theorem cos_torsionAngle_eq_inner {xz : EuclideanSpace ℝ (Fin 3)}
    (hnc : ¬ Collinear ℝ ({xu, xv, xw} : Set (EuclideanSpace ℝ (Fin 3))))
    (hr : 0 < radialDist ‖xw - xv‖ ‖xz - xv‖ ‖xz - xw‖) :
    Real.cos (torsionAngle xu xv xw xz) =
      ⟪xz - xv, frameInPlaneY xu xv xw⟫ / radialDist ‖xw - xv‖ ‖xz - xv‖ ‖xz - xw‖ := by
  set yComp := ⟪xz - xv, frameInPlaneY xu xv xw⟫
  set zComp := ⟪xz - xv, frameNormalZ xu xv xw⟫
  set r := radialDist ‖xw - xv‖ ‖xz - xv‖ ‖xz - xw‖
  have hrEq : Real.sqrt (yComp ^ 2 + zComp ^ 2) = r := (radialDist_eq_sqrt_coords hnc xz).symm
  have hrSq : r ^ 2 = yComp ^ 2 + zComp ^ 2 := by rw [← hrEq, Real.sq_sqrt (by positivity)]
  have habs : |yComp| ≤ r := by
    have hsq : |yComp| ^ 2 ≤ r ^ 2 := by rw [sq_abs, hrSq]; nlinarith [sq_nonneg zComp]
    nlinarith [abs_nonneg yComp, hr]
  have hlo : -1 ≤ yComp / r := by rw [le_div_iff₀ hr]; linarith [(abs_le.mp habs).1]
  have hhi : yComp / r ≤ 1 := by rw [div_le_iff₀ hr]; linarith [(abs_le.mp habs).2]
  rw [torsionAngle_def]
  change Real.cos (if 0 ≤ zComp then Real.arccos (yComp / Real.sqrt (yComp ^ 2 + zComp ^ 2))
    else -Real.arccos (yComp / Real.sqrt (yComp ^ 2 + zComp ^ 2))) = yComp / r
  rw [hrEq]; split_ifs
  · exact Real.cos_arccos hlo hhi
  · rw [Real.cos_neg, Real.cos_arccos hlo hhi]

/-- Sine of `torsionAngle xu xv xw xz` as the normalized `ẑ`-component when `{xu, xv, xw}` is
not collinear and `0 < radialDist ‖xw - xv‖ ‖xz - xv‖ ‖xz - xw‖`. -/
theorem sin_torsionAngle_eq_inner {xz : EuclideanSpace ℝ (Fin 3)}
    (hnc : ¬ Collinear ℝ ({xu, xv, xw} : Set (EuclideanSpace ℝ (Fin 3))))
    (hr : 0 < radialDist ‖xw - xv‖ ‖xz - xv‖ ‖xz - xw‖) :
    Real.sin (torsionAngle xu xv xw xz) =
      ⟪xz - xv, frameNormalZ xu xv xw⟫ / radialDist ‖xw - xv‖ ‖xz - xv‖ ‖xz - xw‖ := by
  set yComp := ⟪xz - xv, frameInPlaneY xu xv xw⟫
  set zComp := ⟪xz - xv, frameNormalZ xu xv xw⟫
  set r := radialDist ‖xw - xv‖ ‖xz - xv‖ ‖xz - xw‖
  have hrEq : Real.sqrt (yComp ^ 2 + zComp ^ 2) = r := (radialDist_eq_sqrt_coords hnc xz).symm
  have hrSq : r ^ 2 = yComp ^ 2 + zComp ^ 2 := by rw [← hrEq, Real.sq_sqrt (by positivity)]
  have hsinSq : 1 - (yComp / r) ^ 2 = (zComp / r) ^ 2 := by field_simp [hr.ne']; linarith
  rw [torsionAngle_def]
  change Real.sin (if 0 ≤ zComp then Real.arccos (yComp / Real.sqrt (yComp ^ 2 + zComp ^ 2))
    else -Real.arccos (yComp / Real.sqrt (yComp ^ 2 + zComp ^ 2))) = zComp / r
  rw [hrEq]; split_ifs with hz
  · rw [Real.sin_arccos, hsinSq, Real.sqrt_sq (div_nonneg hz hr.le)]
  · push Not at hz
    rw [Real.sin_neg, Real.sin_arccos, hsinSq, Real.sqrt_sq_eq_abs,
      abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg hz.le hr.le), neg_neg]

/-- Reconstruction of any point `xz ∈ ℝ³` on the parametric circle from its distances to `xv, xw`
and its signed torsion angle `torsionAngle xu xv xw xz`. -/
theorem torsionCirclePoint_torsionAngle
    (hnc : ¬ Collinear ℝ ({xu, xv, xw} : Set (EuclideanSpace ℝ (Fin 3))))
    (xz : EuclideanSpace ℝ (Fin 3)) :
    torsionCirclePoint xu xv xw ‖xz - xv‖ ‖xz - xw‖ (torsionAngle xu xv xw xz) = xz := by
  have hsub : torsionCirclePoint xu xv xw ‖xz - xv‖ ‖xz - xw‖ (torsionAngle xu xv xw xz) - xv =
      xz - xv := by
    rw [torsionCirclePoint_sub_xv, ← inner_sub_frameAxisE (ne₂₃_of_not_collinear hnc).symm xz]
    rcases (radialDist_nonneg ‖xw - xv‖ ‖xz - xv‖ ‖xz - xw‖).eq_or_lt with hrZero | hrPos
    · have hcoords : ⟪xz - xv, frameInPlaneY xu xv xw⟫ ^ 2 +
          ⟪xz - xv, frameNormalZ xu xv xw⟫ ^ 2 = 0 := by
        have hsq : Real.sqrt (⟪xz - xv, frameInPlaneY xu xv xw⟫ ^ 2 +
            ⟪xz - xv, frameNormalZ xu xv xw⟫ ^ 2) ^ 2 = 0 := by
          rw [← radialDist_eq_sqrt_coords hnc xz, ← hrZero, zero_pow two_ne_zero]
        rwa [Real.sq_sqrt (by positivity)] at hsq
      have hy0 : ⟪xz - xv, frameInPlaneY xu xv xw⟫ = 0 := by
        nlinarith [sq_nonneg ⟪xz - xv, frameNormalZ xu xv xw⟫]
      have hz0 : ⟪xz - xv, frameNormalZ xu xv xw⟫ = 0 := by
        nlinarith [sq_nonneg ⟪xz - xv, frameInPlaneY xu xv xw⟫]
      conv_rhs => rw [frame_basis_expansion hnc (xz - xv)]
      simp [← hrZero, hy0, hz0]
    · rw [cos_torsionAngle_eq_inner hnc hrPos, sin_torsionAngle_eq_inner hnc hrPos,
        mul_div_cancel₀ _ hrPos.ne', mul_div_cancel₀ _ hrPos.ne']
      exact (frame_basis_expansion hnc (xz - xv)).symm
  exact sub_left_inj.mp hsub

/-- Distance-based torsion cosine formula `cos τ_{u,v,w,z} = (p - d_{z,u}²) / (2 q)` for
non-collinear `{xu, xv, xw}` and `0 < radialDist ‖xw - xv‖ ‖xz - xv‖ ‖xz - xw‖`. -/
theorem cos_torsionAngle_eq_torsionCosFromDist {xz : EuclideanSpace ℝ (Fin 3)}
    (hnc : ¬ Collinear ℝ ({xu, xv, xw} : Set (EuclideanSpace ℝ (Fin 3))))
    (hr : 0 < radialDist ‖xw - xv‖ ‖xz - xv‖ ‖xz - xw‖) :
    Real.cos (torsionAngle xu xv xw xz) =
      torsionCosFromDist ‖xw - xv‖ ‖xu - xv‖ ‖xu - xw‖ ‖xz - xv‖ ‖xz - xw‖ ‖xz - xu‖ := by
  have h2q := two_mul_torsionParamQ_pos (radialDist_ref_pos hnc) hr
  have hsq := norm_torsionCirclePoint_sub_xu_sq hnc ‖xz - xv‖ ‖xz - xw‖ (torsionAngle xu xv xw xz)
  rw [torsionCirclePoint_torsionAngle hnc xz] at hsq
  rw [torsionCosFromDist_def, eq_div_iff h2q.ne']; linarith

/-- Left-inverse property `torsionAngle xu xv xw (torsionCirclePoint xu xv xw dzv dzw τ) = τ` for
`τ ∈ (-π, π]` when `{xu, xv, xw}` is not collinear and `0 < radialDist ‖xw - xv‖ dzv dzw`. -/
theorem torsionAngle_torsionCirclePoint {dzv dzw τ : ℝ}
    (hnc : ¬ Collinear ℝ ({xu, xv, xw} : Set (EuclideanSpace ℝ (Fin 3))))
    (hr : 0 < radialDist ‖xw - xv‖ dzv dzw) (hτ : τ ∈ Set.Ioc (-Real.pi) Real.pi) :
    torsionAngle xu xv xw (torsionCirclePoint xu xv xw dzv dzw τ) = τ := by
  set xz := torsionCirclePoint xu xv xw dzv dzw τ
  set r := radialDist ‖xw - xv‖ dzv dzw
  have hy : ⟪xz - xv, frameInPlaneY xu xv xw⟫ = r * Real.cos τ := by
    rw [torsionCirclePoint_sub_xv]
    simp [r, inner_add_left, inner_smul_left, norm_frameInPlaneY hnc]
  have hz : ⟪xz - xv, frameNormalZ xu xv xw⟫ = r * Real.sin τ := by
    rw [torsionCirclePoint_sub_xv]
    simp [r, inner_add_left, inner_smul_left, norm_frameNormalZ hnc]
  have hsqrt : Real.sqrt (⟪xz - xv, frameInPlaneY xu xv xw⟫ ^ 2 +
      ⟪xz - xv, frameNormalZ xu xv xw⟫ ^ 2) = r := by
    rw [hy, hz, show (r * Real.cos τ) ^ 2 + (r * Real.sin τ) ^ 2 = r ^ 2 by
      calc _ = r ^ 2 * (Real.cos τ ^ 2 + Real.sin τ ^ 2) := by ring
        _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one], Real.sqrt_sq hr.le]
  rw [torsionAngle_def, hsqrt, hy, hz, mul_div_cancel_left₀ _ hr.ne']
  split_ifs with hcond
  · have hτ0 : 0 ≤ τ := by
      by_contra hneg; push Not at hneg
      have hsinPos := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -τ) (by linarith [hτ.1])
      linarith [mul_neg_of_pos_of_neg hr (by simpa [Real.sin_neg] using hsinPos : Real.sin τ < 0)]
    exact Real.arccos_cos hτ0 hτ.2
  · push Not at hcond
    have hτNeg : τ < 0 := by
      by_contra hnn; push Not at hnn
      linarith [mul_nonneg hr.le (Real.sin_nonneg_of_nonneg_of_le_pi hnn hτ.2)]
    rw [← Real.cos_neg τ, Real.arccos_cos (by linarith) (by linarith [hτ.1]), neg_neg]

end ParametricCircle

end Papers.arxiv_2508_09143
