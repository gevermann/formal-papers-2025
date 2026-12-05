module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lael Edwards-Costa, "Outer length billiards
   on polygons", arXiv:2510.11869, https://arxiv.org/abs/2510.11869. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_11869.PolygonalVirtual

/-!
# Setup and Vertex Attainment for Verified Open-Box Counterexamples

This module provides the shared test tables and vertex-maximization formula used by the
exact-integer affine-form box certificates in
`Papers/arxiv-2510.11869/OrbitErrataCounterexamples.lean` for Lael Edwards-Costa,
*Outer length billiards on polygons* (`arXiv:2510.11869v1`), proved under standard Lean axioms:

* **Open boxes**: `openBox`, `openBox_def`, `mem_openBox_iff`.
* **Test triangle `smallTri`**: vertices `(1, 0), (-1, 1), (-1, -1)` and
  `isStrictlyPosConvex_smallTri`.
* **Polygonal vertex attainment**: `outerLengthBilliard_eq_vertex_max`, showing that whenever one
  vertex maximizes `supportHalfTanScale` among all vertices, `outerLengthBilliard (Q.hull ℝ) x`
  equals that vertex's candidate step.
-/

public section

namespace Papers.arxiv_2510_11869

open Affine EuclideanGeometry Set
open scoped Affine EuclideanGeometry Pointwise Real RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "areaForm" => stdPlaneOrientation.areaForm

/-! ### Open Boxes and Test Triangle `smallTri` -/

section Setup

/-- Open axis-aligned box `(a₀, b₀) × (a₁, b₁)` in `Plane`. -/
def openBox (a₀ b₀ a₁ b₁ : ℝ) : Set Plane :=
  {x | a₀ < x 0 ∧ x 0 < b₀ ∧ a₁ < x 1 ∧ x 1 < b₁}

/-- Definitional expansion of `openBox`. -/
theorem openBox_def (a₀ b₀ a₁ b₁ : ℝ) :
    openBox a₀ b₀ a₁ b₁ = {x | a₀ < x 0 ∧ x 0 < b₀ ∧ a₁ < x 1 ∧ x 1 < b₁} := by rfl

/-- Membership characterization of `openBox`. -/
@[simp] theorem mem_openBox_iff {a₀ b₀ a₁ b₁ : ℝ} {x : Plane} :
    x ∈ openBox a₀ b₀ a₁ b₁ ↔ a₀ < x 0 ∧ x 0 < b₀ ∧ a₁ < x 1 ∧ x 1 < b₁ := by rfl

/-- Explicit triangle table `smallTri` with vertices `(1, 0), (-1, 1), (-1, -1)`. -/
noncomputable def smallTri : Polygon Plane 3 :=
  ⟨![!₂[1, 0], !₂[-1, 1], !₂[-1, -1]]⟩

/-- Definitional expansion of `smallTri`. -/
theorem smallTri_def : smallTri = ⟨![!₂[1, 0], !₂[-1, 1], !₂[-1, -1]]⟩ := by rfl

/-- Vertex `0` of `smallTri` is `(1, 0)`. -/
@[simp] theorem smallTri_zero : smallTri 0 = !₂[1, 0] := by rfl

/-- Vertex `1` of `smallTri` is `(-1, 1)`. -/
@[simp] theorem smallTri_one : smallTri 1 = !₂[-1, 1] := by rfl

/-- Vertex `2` of `smallTri` is `(-1, -1)`. -/
@[simp] theorem smallTri_two : smallTri 2 = !₂[-1, -1] := by rfl

/-- `smallTri` is strictly positively convex with respect to `stdPlaneOrientation`. -/
theorem isStrictlyPosConvex_smallTri : smallTri.IsStrictlyPosConvex stdPlaneOrientation := by
  refine ⟨by decide, fun i k hki hkr ↦ ?_⟩
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub,
    stdPlaneOrientation_areaForm_apply]
  fin_cases i <;> fin_cases k <;>
    simp_all only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, finRotate_apply,
      Fin.reduceAdd, ne_eq, not_true_eq_false, smallTri_zero, smallTri_one, smallTri_two,
      PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num

end Setup

/-! ### Polygonal Vertex Attainment Formula -/

section VertexAttainment

/-- Strict upper-bound characterization of `supportHalfTanScale ρ X Y < s₀` for positive
radius `ρ`, nonnegative transverse coordinate `Y`, and positive scale `s₀`. -/
theorem supportHalfTanScale_lt_iff {ρ X Y s₀ : ℝ} (hρ : 0 < ρ) (hY : 0 ≤ Y) (hs₀ : 0 < s₀) :
    supportHalfTanScale ρ X Y < s₀ ↔
      0 < (2 * ρ + Y) * s₀ ^ 2 - 2 * ρ * X * s₀ - ρ ^ 2 * Y := by
  have hden : 0 < 2 * ρ + Y := by linarith
  set D := 2 * ρ * Y + X ^ 2 + Y ^ 2
  have hD : X ^ 2 ≤ D := by dsimp [D]; nlinarith
  have hX_le : X ≤ √D :=
    (le_abs_self X).trans ((Real.sqrt_sq_eq_abs X).symm ▸ Real.sqrt_le_sqrt hD)
  set A := (2 * ρ + Y) * s₀ - ρ * X; set B := ρ * √D
  have hAB_pos : 0 < A + B := by dsimp [A, B]; nlinarith [mul_pos hden hs₀]
  have hsq : (A - B) * (A + B) =
      (2 * ρ + Y) * ((2 * ρ + Y) * s₀ ^ 2 - 2 * ρ * X * s₀ - ρ ^ 2 * Y) := by
    dsimp [A, B]; have hB2 : (ρ * √D) ^ 2 = ρ ^ 2 * D := by
      rw [mul_pow, Real.sq_sqrt (le_trans (sq_nonneg X) hD)]
    dsimp [D] at hB2; linear_combination -hB2
  have hAB_eq : A - B = (2 * ρ + Y) * s₀ - ρ * (X + √D) := by dsimp [A, B]; ring
  rw [supportHalfTanScale_def, div_lt_iff₀ hden]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- For any strictly positively convex polygon `Q` and `x` with `rightVertex Q x = r`, if a vertex
`Q k₀` maximizes the vertex `supportHalfTanScale` values, then `outerLengthBilliard (Q.hull ℝ) x`
equals `Q r + s(Q k₀) • u₂` exactly. -/
theorem outerLengthBilliard_eq_vertex_max {n : ℕ} [NeZero n] {Q : Polygon Plane n}
    (hQ : Q.IsStrictlyPosConvex stdPlaneOrientation) {x : Plane}
    (hx : IsOneStepNonsingular (Q.hull ℝ) x) (k₀ : Fin n)
    (hk₀_pos : 0 < let p := Q (rightVertex Q x); let u₂ := (dist x p)⁻¹ • (p - x)
      let ρ := auxRadius (Q.hull ℝ) x
      supportHalfTanScale ρ (inner ℝ u₂ (Q k₀ - p)) (areaForm u₂ (Q k₀ - p)))
    (hk₀_max : ∀ k : Fin n,
      let p := Q (rightVertex Q x); let u₂ := (dist x p)⁻¹ • (p - x)
      let ρ := auxRadius (Q.hull ℝ) x
      supportHalfTanScale ρ (inner ℝ u₂ (Q k - p)) (areaForm u₂ (Q k - p)) ≤
        supportHalfTanScale ρ (inner ℝ u₂ (Q k₀ - p)) (areaForm u₂ (Q k₀ - p))) :
    let p := Q (rightVertex Q x); let u₂ := (dist x p)⁻¹ • (p - x)
    let ρ := auxRadius (Q.hull ℝ) x
    outerLengthBilliard (Q.hull ℝ) x =
      p + supportHalfTanScale ρ (inner ℝ u₂ (Q k₀ - p)) (areaForm u₂ (Q k₀ - p)) • u₂ := by
  set p := Q (rightVertex Q x); set u₂ := (dist x p)⁻¹ • (p - x)
  set ρ := auxRadius (Q.hull ℝ) x
  let f : Plane → ℝ := fun z ↦ supportHalfTanScale ρ (inner ℝ u₂ (z - p)) (areaForm u₂ (z - p))
  have hp_eq : rightTouchPoint (Q.hull ℝ) x = p :=
    (apply_rightVertex_eq_rightTouchPoint hQ hx).symm
  have hxp_ne : x ≠ p := fun h ↦ hx.notMem (h ▸ Q.apply_mem_hull ℝ _)
  have hL : 0 < dist x p := dist_pos.mpr hxp_ne
  have hρ : 0 < ρ := auxRadius_pos Q.isCompact_hull (Q.convex_hull ℝ) (hull_nonempty hQ)
    hx.notMem hx.not_collinear
  have hY_nn : ∀ z ∈ Q.hull ℝ, 0 ≤ areaForm u₂ (z - p) := fun z hzK ↦ by
    have hr := (isRightSupportLineThrough_iff.mp (rightSupportLine_spec Q.isCompact_hull
      (Q.convex_hull ℝ) (hull_nonempty hQ) hx.notMem)).2.2.2
      p ⟨Q.apply_mem_hull ℝ _, apply_rightVertex_mem_rightSupportLine hQ hx.notMem⟩ z hzK
    rw [show x - p = (-dist x p) • u₂ by dsimp [u₂]; rw [neg_smul, smul_smul,
      mul_inv_cancel₀ hL.ne', one_smul, neg_sub], map_smul, LinearMap.smul_apply, smul_eq_mul]
      at hr
    nlinarith
  have hcomp : IsCompact (f '' Q.hull ℝ) := Q.isCompact_hull.image_of_continuousOn (by
    have := (areaForm u₂).continuous_of_finiteDimensional
    simp only [f, supportHalfTanScale_def]
    fun_prop (disch := intro z hz; linarith [hY_nn z hz]))
  have hs_ge : f (Q k₀) ≤ sSup (f '' Q.hull ℝ) :=
    le_csSup hcomp.bddAbove ⟨Q k₀, Q.apply_mem_hull ℝ k₀, rfl⟩
  have hs_le : sSup (f '' Q.hull ℝ) ≤ f (Q k₀) := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set s₀ := f (Q k₀) + ε
    have hs₀_pos : 0 < s₀ := add_pos hk₀_pos hε
    let φ : Plane →ᵃ[ℝ] ℝ :=
      { toFun := fun z ↦ (2 * ρ + areaForm u₂ (z - p)) * s₀ ^ 2 -
          2 * ρ * inner ℝ u₂ (z - p) * s₀ - ρ ^ 2 * areaForm u₂ (z - p)
        linear := ((s₀ ^ 2 - ρ ^ 2) • (areaForm u₂)) -
          (2 * ρ * s₀) • (innerSL ℝ u₂ : Plane →ₗ[ℝ] ℝ)
        map_vadd' := fun z v ↦ by
          simp only [vadd_eq_add, LinearMap.sub_apply, LinearMap.smul_apply,
            ContinuousLinearMap.coe_coe, innerSL_apply_apply, smul_eq_mul]
          rw [show v + z - p = v + (z - p) by abel, map_add, inner_add_right]
          ring }
    have hφ_pos : ∀ k : Fin n, 0 < φ (Q k) := fun k ↦
      (supportHalfTanScale_lt_iff hρ (hY_nn (Q k) (Q.apply_mem_hull ℝ k)) hs₀_pos).mp
        ((hk₀_max k).trans_lt (lt_add_of_pos_right _ hε))
    have hφ_hull : ∀ z ∈ Q.hull ℝ, 0 < φ z := fun z hz ↦ by
      obtain ⟨m₀, -, hm₀⟩ := Finset.exists_min_image Finset.univ (fun k ↦ φ (Q k))
        Finset.univ_nonempty
      have hsub : Q.hull ℝ ⊆ {w : Plane | φ (Q m₀) ≤ φ w} := by
        rw [Polygon.hull_def]
        exact convexHull_min (by rintro _ ⟨k, rfl⟩; exact hm₀ k (Finset.mem_univ k))
          ((convex_Ici (φ (Q m₀))).affine_preimage φ)
      exact (hφ_pos m₀).trans_le (hsub hz)
    obtain ⟨q, hqK, hq_eq⟩ := hcomp.sSup_mem ((hull_nonempty hQ).image f)
    rw [← hq_eq]
    exact ((supportHalfTanScale_lt_iff hρ (hY_nn q hqK) hs₀_pos).mpr (hφ_hull q hqK)).le
  have hs_eq : sSup (f '' Q.hull ℝ) = f (Q k₀) := le_antisymm hs_le hs_ge
  rw [outerLengthBilliard_def, hp_eq]
  change p + sSup (f '' Q.hull ℝ) • u₂ = p + f (Q k₀) • u₂
  rw [hs_eq]

end VertexAttainment

end Papers.arxiv_2510_11869
