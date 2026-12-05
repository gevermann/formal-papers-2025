module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Nivasch, "On the complexity of the
   free space of a translating box in R^3", arXiv:2510.22386, https://arxiv.org/abs/2510.22386.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22386.Cube
public import Papers.arxiv_2510_22386.SquareAndPolygon
public import Papers.arxiv_2510_22386.Tetrahedron

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Non-Degenerate Witness Tetrahedron Scene and Integer Geometry Helpers

This module constructs the concrete single-tetrahedron obstacle scene `witnessTetScene` in `ℝ³`
(`4` vertices, `6` edges, `4` faces, diameter `< 1/10`, planar-`K₄` projection along all four
directions `(1,0,0)`, `(0,1,0)`, `(0,0,1)`, and `(1,0,1)`) together with exact integer-arithmetic
lifting lemmas and Cramer uniqueness (`tripleSys_unique_of_okZ`) shared by all witness modules.
-/

namespace Papers.arxiv_2510_22386

open Set Finset

public section

/-- Integer 3-vector used for exact kernel-decidable geometry checks. -/
abbrev Vec3Z := ℤ × ℤ × ℤ

/-- Embed an integer 3-vector directly into `Point3`. -/
@[expose] noncomputable def intPt (v : Vec3Z) : Point3 :=
  mkPoint3 (v.1 : ℝ) (v.2.1 : ℝ) (v.2.2 : ℝ)

@[simp] theorem intPt_zero (v : Vec3Z) : intPt v 0 = (v.1 : ℝ) := by simp [intPt]
@[simp] theorem intPt_one (v : Vec3Z) : intPt v 1 = (v.2.1 : ℝ) := by simp [intPt]
@[simp] theorem intPt_two (v : Vec3Z) : intPt v 2 = (v.2.2 : ℝ) := by simp [intPt]

/-- Embed an integer 3-vector scaled by `1/1000` into `Point3`. -/
@[expose] noncomputable def ptOfZ (v : Vec3Z) : Point3 :=
  mkPoint3 ((v.1 : ℝ) / 1000) ((v.2.1 : ℝ) / 1000) ((v.2.2 : ℝ) / 1000)

@[simp] theorem ptOfZ_zero (v : Vec3Z) : ptOfZ v 0 = (v.1 : ℝ) / 1000 := by simp [ptOfZ]
@[simp] theorem ptOfZ_one (v : Vec3Z) : ptOfZ v 1 = (v.2.1 : ℝ) / 1000 := by simp [ptOfZ]
@[simp] theorem ptOfZ_two (v : Vec3Z) : ptOfZ v 2 = (v.2.2 : ℝ) / 1000 := by simp [ptOfZ]

/-- Integer vector subtraction. -/
@[expose] def subZ (a b : Vec3Z) : Vec3Z :=
  (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)

theorem subZ_eq (a b : Vec3Z) : subZ a b = (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2) := rfl

/-- Integer dot product. -/
@[expose] def dotZ (a b : Vec3Z) : ℤ :=
  a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

theorem dotZ_eq (a b : Vec3Z) : dotZ a b = a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2 := rfl

/-- Integer cross product. -/
@[expose] def crossZ (a b : Vec3Z) : Vec3Z :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1,
   a.2.2 * b.1 - a.1 * b.2.2,
   a.1 * b.2.1 - a.2.1 * b.1)

theorem crossZ_eq (a b : Vec3Z) :
    crossZ a b =
      (a.2.1 * b.2.2 - a.2.2 * b.2.1,
       a.2.2 * b.1 - a.1 * b.2.2,
       a.1 * b.2.1 - a.2.1 * b.1) := rfl

/-- Integer 3×3 determinant `det3Z a b c = dotZ (crossZ a b) c`. -/
@[expose] def det3Z (a b c : Vec3Z) : ℤ :=
  dotZ (crossZ a b) c

theorem det3Z_eq (a b c : Vec3Z) : det3Z a b c = dotZ (crossZ a b) c := rfl

/-- Exact integer test certifying that a `3×3` linear system `inner (intPt n_i) u = r_i` has either
nonzero determinant or an inconsistent augmented `3×3` minor. -/
@[expose] def tripleSysOkZ (n₁ n₂ n₃ : Vec3Z) (r₁ r₂ r₃ : ℤ) : Bool :=
  det3Z n₁ n₂ n₃ != 0 ||
  det3Z (n₁.1, n₁.2.1, r₁) (n₂.1, n₂.2.1, r₂) (n₃.1, n₃.2.1, r₃) != 0 ||
  det3Z (n₁.1, n₁.2.2, r₁) (n₂.1, n₂.2.2, r₂) (n₃.1, n₃.2.2, r₃) != 0 ||
  det3Z (n₁.2.1, n₁.2.2, r₁) (n₂.2.1, n₂.2.2, r₂) (n₃.2.1, n₃.2.2, r₃) != 0

theorem tripleSysOkZ_of_det_ne_zero {n₁ n₂ n₃ : Vec3Z} {r₁ r₂ r₃ : ℤ} (hD : det3Z n₁ n₂ n₃ ≠ 0) :
    tripleSysOkZ n₁ n₂ n₃ r₁ r₂ r₃ = true := by
  simp only [tripleSysOkZ, Bool.or_eq_true, bne_iff_ne]
  exact Or.inl (Or.inl (Or.inl hD))

/-- The four integer-scaled vertices of the witness tetrahedron (`scale = 1/1000`). -/
@[expose] def wVertZ : Fin 4 → Vec3Z
  | 0 => (0, 0, 0)
  | 1 => (-4, 19, -10)
  | 2 => (-15, -25, 2)
  | 3 => (24, -20, 13)

/-- The four vertices of the concrete witness tetrahedron in `ℝ³`. -/
@[expose] noncomputable def wVert (i : Fin 4) : Point3 :=
  ptOfZ (wVertZ i)

theorem wVert_eq_ptOfZ (i : Fin 4) : wVert i = ptOfZ (wVertZ i) := rfl

theorem wVert_eq_smul_intPt (i : Fin 4) : wVert i = ((1000 : ℝ)⁻¹) • intPt (wVertZ i) := by
  apply point3_ext <;> simp [wVert, ptOfZ, intPt, div_eq_inv_mul]

/-- The first endpoint index of the `ei`-th tetrahedron edge (`0 ≤ a < b ≤ 3`). -/
@[expose] def wEdgeA : Fin 6 → Fin 4
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 1 | 5 => 2

/-- The second endpoint index of the `ei`-th tetrahedron edge (`0 ≤ a < b ≤ 3`). -/
@[expose] def wEdgeB : Fin 6 → Fin 4
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 2 | 4 => 3 | 5 => 3

/-- Integer direction vector of the `ei`-th tetrahedron edge. -/
@[expose] def wEdgeDirZ (ei : Fin 6) : Vec3Z :=
  subZ (wVertZ (wEdgeB ei)) (wVertZ (wEdgeA ei))

theorem wEdgeDirZ_eq (ei : Fin 6) :
    wEdgeDirZ ei = subZ (wVertZ (wEdgeB ei)) (wVertZ (wEdgeA ei)) := rfl

/-- Integer vertices `(a, b, c)` of the `fi`-th tetrahedron face (opposite vertex `fi`). -/
@[expose] def wFaceVerts : Fin 4 → Fin 4 × Fin 4 × Fin 4
  | 0 => (1, 2, 3)
  | 1 => (0, 2, 3)
  | 2 => (0, 1, 3)
  | 3 => (0, 1, 2)

/-- Integer normal vector `crossZ (v_b - v_a) (v_c - v_a)` of the `fi`-th tetrahedron face. -/
@[expose] def wFaceNormZ (fi : Fin 4) : Vec3Z :=
  let (a, b, c) := wFaceVerts fi
  crossZ (subZ (wVertZ b) (wVertZ a)) (subZ (wVertZ c) (wVertZ a))

theorem wFaceNormZ_eq (fi : Fin 4) :
    wFaceNormZ fi =
      crossZ (subZ (wVertZ (wFaceVerts fi).2.1) (wVertZ (wFaceVerts fi).1))
        (subZ (wVertZ (wFaceVerts fi).2.2) (wVertZ (wFaceVerts fi).1)) := rfl

theorem wFace_edge_sub_verts :
    ∀ fi : Fin 4, ∀ ei : Fin 6, dotZ (wFaceNormZ fi) (wEdgeDirZ ei) = 0 →
      (wEdgeA ei = (wFaceVerts fi).1 ∨ wEdgeA ei = (wFaceVerts fi).2.1 ∨
        wEdgeA ei = (wFaceVerts fi).2.2) ∧
      (wEdgeB ei = (wFaceVerts fi).1 ∨ wEdgeB ei = (wFaceVerts fi).2.1 ∨
        wEdgeB ei = (wFaceVerts fi).2.2) := by
  decide

/-- Standard basis integer vector along axis `ax : Fin 3`. -/
@[expose] def axisZ : Fin 3 → Vec3Z
  | 0 => (1, 0, 0)
  | 1 => (0, 1, 0)
  | 2 => (0, 0, 1)

@[simp] theorem axisZ_zero : axisZ 0 = (1, 0, 0) := rfl
@[simp] theorem axisZ_one : axisZ 1 = (0, 1, 0) := rfl
@[simp] theorem axisZ_two : axisZ 2 = (0, 0, 1) := rfl

theorem ptOfZ_eq_smul_intPt (v : Vec3Z) : ptOfZ v = ((1000 : ℝ)⁻¹) • intPt v := by
  apply point3_ext <;> simp [ptOfZ, intPt, div_eq_inv_mul]

theorem ptOfZ_sub (a b : Vec3Z) : ptOfZ a - ptOfZ b = ptOfZ (subZ a b) := by
  apply point3_ext <;> simp only [ptOfZ, subZ, PiLp.sub_apply, mkPoint3_zero, mkPoint3_one,
    mkPoint3_two, Int.cast_sub] <;> ring

theorem ptOfZ_sub_eq (a b : Vec3Z) : ptOfZ a - ptOfZ b = ((1000 : ℝ)⁻¹) • intPt (subZ a b) := by
  rw [ptOfZ_sub, ptOfZ_eq_smul_intPt]

theorem intPt_sub (a b : Vec3Z) : intPt a - intPt b = intPt (subZ a b) := by
  apply point3_ext <;> simp [intPt, subZ]

theorem inner_intPt (a b : Vec3Z) : inner ℝ (intPt a) (intPt b) = (dotZ a b : ℝ) := by
  simp only [inner_point3, intPt, dotZ, mkPoint3_zero, mkPoint3_one, mkPoint3_two,
    Int.cast_add, Int.cast_mul]

theorem cross3_intPt (a b : Vec3Z) : cross3 (intPt a) (intPt b) = intPt (crossZ a b) := by
  apply point3_ext <;> simp [intPt, crossZ]

theorem det3_intPt (a b c : Vec3Z) : det3 (intPt a) (intPt b) (intPt c) = (det3Z a b c : ℝ) := by
  rw [det3_eq_inner, cross3_intPt, inner_intPt]; rfl

theorem w_det3_smul_left (c : ℝ) (a b d : Point3) : det3 (c • a) b d = c * det3 a b d := by
  simp only [det3_eq_coords, PiLp.smul_apply, smul_eq_mul]; ring

theorem w_det3_smul_mid (c : ℝ) (a b d : Point3) : det3 a (c • b) d = c * det3 a b d := by
  simp only [det3_eq_coords, PiLp.smul_apply, smul_eq_mul]; ring

theorem w_det3_smul_right (c : ℝ) (a b d : Point3) : det3 a b (c • d) = c * det3 a b d := by
  simp only [det3_eq_coords, PiLp.smul_apply, smul_eq_mul]; ring

theorem w_det3_neg_right (a b d : Point3) : det3 a b (-d) = -det3 a b d := by
  simp only [det3_eq_coords, PiLp.neg_apply]; ring

theorem w_cross3_smul_left (c : ℝ) (a b : Point3) : cross3 (c • a) b = c • cross3 a b := by
  apply point3_ext <;>
    simp only [cross3_zero, cross3_one, cross3_two, PiLp.smul_apply, smul_eq_mul] <;> ring

theorem w_cross3_smul_right (c : ℝ) (a b : Point3) : cross3 a (c • b) = c • cross3 a b := by
  apply point3_ext <;>
    simp only [cross3_zero, cross3_one, cross3_two, PiLp.smul_apply, smul_eq_mul] <;> ring

theorem w_cross3_neg_left (a b : Point3) : cross3 (-a) b = -cross3 a b := by
  apply point3_ext <;> simp only [cross3_zero, cross3_one, cross3_two, PiLp.neg_apply] <;> ring

theorem w_cross3_neg_right (a b : Point3) : cross3 a (-b) = -cross3 a b := by
  apply point3_ext <;> simp only [cross3_zero, cross3_one, cross3_two, PiLp.neg_apply] <;> ring

theorem w_cross3_zero_right (a : Point3) : cross3 a 0 = 0 := by
  apply point3_ext <;> simp

theorem w_cross3_add_right (a b c : Point3) : cross3 a (b + c) = cross3 a b + cross3 a c := by
  apply point3_ext <;> simp only [cross3_zero, cross3_one, cross3_two, PiLp.add_apply] <;> ring

theorem w_cross3_self (a : Point3) : cross3 a a = 0 := by
  apply point3_ext <;> simp only [cross3_zero, cross3_one, cross3_two, PiLp.zero_apply] <;> ring

theorem intPt_ne_zero_of_ne {a : Vec3Z} (h : a ≠ (0, 0, 0)) : intPt a ≠ 0 := by
  intro h0
  apply h
  have h1 : (a.1 : ℝ) = 0 := by simpa [intPt] using congrArg (fun p : Point3 => p 0) h0
  have h2 : (a.2.1 : ℝ) = 0 := by simpa [intPt] using congrArg (fun p : Point3 => p 1) h0
  have h3 : (a.2.2 : ℝ) = 0 := by simpa [intPt] using congrArg (fun p : Point3 => p 2) h0
  exact Prod.ext (Int.cast_eq_zero.mp h1)
    (Prod.ext (Int.cast_eq_zero.mp h2) (Int.cast_eq_zero.mp h3))

theorem wVert_injective : Function.Injective wVert := by
  intro i j hij
  have := congrArg (fun p : Point3 => (p 0, p 1, p 2)) hij
  fin_cases i <;> fin_cases j <;> simp [wVert, ptOfZ, wVertZ] at this ⊢ <;> norm_num at this

theorem cubeAxisVec_eq_intPt (ax : Fin 3) : cubeAxisVec ax = intPt (axisZ ax) := by
  fin_cases ax <;> apply point3_ext <;> simp [intPt, axisZ]

theorem witnessTet_det_ne_zero :
    det3 (wVert 1 - wVert 0) (wVert 2 - wVert 0) (wVert 3 - wVert 0) ≠ 0 := by
  simp only [wVert, ptOfZ_sub_eq]
  rw [w_det3_smul_left, w_det3_smul_mid, w_det3_smul_right, det3_intPt]
  have hd : det3Z (subZ (wVertZ 1) (wVertZ 0)) (subZ (wVertZ 2) (wVertZ 0))
      (subZ (wVertZ 3) (wVertZ 0)) ≠ 0 := by decide
  exact mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num)
    (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hd)))

/-- The concrete non-degenerate witness tetrahedron obstacle in `ℝ³`. -/
noncomputable def witnessTet : PolyhedralObstacle :=
  PolyhedralObstacle.ofTetrahedron (wVert 0) (wVert 1) (wVert 2) (wVert 3) witnessTet_det_ne_zero

/-- The concrete single-tetrahedron obstacle scene (`4` vertices, `6` edges, `4` faces). -/
noncomputable def witnessTetScene : ObstacleScene where
  numObstacles := 1
  obstacles := fun _ => witnessTet
  pairwiseDisjoint := fun i j hij => absurd (Subsingleton.elim i j) hij

theorem witnessTetScene_allVertices :
    witnessTetScene.allVertices = {wVert 0, wVert 1, wVert 2, wVert 3} := by
  ext x
  simp [ObstacleScene.mem_allVertices_iff, witnessTetScene, witnessTet,
    PolyhedralObstacle.ofTetrahedron_vertices]

theorem witnessTetScene_mem_allVertices (q : Point3) :
    q ∈ witnessTetScene.allVertices ↔ ∃ i : Fin 4, wVert i = q := by
  rw [witnessTetScene_allVertices]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp

theorem witnessTetScene_mem_allEdges (e : ObstacleEdge) :
    e ∈ witnessTetScene.allEdges ↔
      ∃ ei : Fin 6, e.a = wVert (wEdgeA ei) ∧ e.b = wVert (wEdgeB ei) := by
  have hmem : e ∈ witnessTetScene.allEdges ↔ e ∈ witnessTet.edges := by
    simp [ObstacleScene.mem_allEdges_iff, witnessTetScene]
  rw [hmem, witnessTet, PolyhedralObstacle.ofTetrahedron_mem_edges]
  constructor
  · rintro (h | h | h | h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
    · exact ⟨5, h⟩
  · rintro ⟨ei, ha, hb⟩
    fin_cases ei
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr (Or.inl ⟨ha, hb⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨ha, hb⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hb⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hb⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, hb⟩))))

theorem witnessTetScene_mem_allFaces (T : ObstacleTriangle) :
    T ∈ witnessTetScene.allFaces ↔
      ∃ fi : Fin 4,
        T.a = wVert (wFaceVerts fi).1 ∧
        T.b = wVert (wFaceVerts fi).2.1 ∧
        T.c = wVert (wFaceVerts fi).2.2 := by
  have hmem : T ∈ witnessTetScene.allFaces ↔ T ∈ witnessTet.faces := by
    simp [ObstacleScene.mem_allFaces_iff, witnessTetScene]
  rw [hmem, witnessTet, PolyhedralObstacle.ofTetrahedron_mem_faces]
  constructor
  · rintro (h | h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
  · rintro ⟨fi, ha, hb, hc⟩
    fin_cases fi
    · exact Or.inl ⟨ha, hb, hc⟩
    · exact Or.inr (Or.inl ⟨ha, hb, hc⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨ha, hb, hc⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨ha, hb, hc⟩))

theorem witnessTetScene_vertexCount : witnessTetScene.vertexCount = 4 := by
  rw [ObstacleScene.vertexCount_eq_ncard]
  have hEq : witnessTetScene.allVertices = (witnessTet.vertices : Set Point3) := by
    ext x; simp [ObstacleScene.mem_allVertices_iff, witnessTetScene]
  rw [hEq, Set.ncard_coe_finset, witnessTet, PolyhedralObstacle.ofTetrahedron_vertices_card]

theorem witnessTetScene_edgeCount_le : witnessTetScene.edgeCount ≤ 6 := by
  rw [ObstacleScene.edgeCount_eq_ncard]
  have hEq : witnessTetScene.allEdges = (witnessTet.edges : Set ObstacleEdge) := by
    ext x; simp [ObstacleScene.mem_allEdges_iff, witnessTetScene]
  rw [hEq, Set.ncard_coe_finset]
  exact PolyhedralObstacle.ofTetrahedron_edges_card _ _ _ _ _

theorem witnessTetScene_faceCount_le : witnessTetScene.faceCount ≤ 4 := by
  rw [ObstacleScene.faceCount_eq_ncard]
  have hEq : witnessTetScene.allFaces = (witnessTet.faces : Set ObstacleTriangle) := by
    ext x; simp [ObstacleScene.mem_allFaces_iff, witnessTetScene]
  rw [hEq, Set.ncard_coe_finset]
  exact PolyhedralObstacle.ofTetrahedron_faces_card _ _ _ _ _

theorem witnessTetScene_hasLinearFeatureComplexity :
    witnessTetScene.HasLinearFeatureComplexity 2 1 := by
  refine ⟨?_, ?_⟩
  · rw [witnessTetScene_vertexCount]; exact witnessTetScene_edgeCount_le.trans (by norm_num)
  · rw [witnessTetScene_vertexCount]; exact witnessTetScene_faceCount_le.trans (by norm_num)

theorem wVert_norm_lt (i : Fin 4) : ‖wVert i‖ < (1 : ℝ) / 20 := by
  have hsq : ‖wVert i‖ ^ 2 < ((1 : ℝ) / 20) ^ 2 := by
    rw [norm_sq_point3]
    fin_cases i <;> simp [wVert, ptOfZ, wVertZ] <;> norm_num
  nlinarith [norm_nonneg (wVert i)]

theorem witnessTet_body_norm_lt {x : Point3} (hx : x ∈ witnessTet.body) : ‖x‖ < (1 : ℝ) / 20 := by
  have hbody : witnessTet.body = convexHull ℝ ({wVert 0, wVert 1, wVert 2, wVert 3} : Set Point3) :=
    PolyhedralObstacle.ofTetrahedron_body _ _ _ _ _
  rw [hbody] at hx
  have hsub : ({wVert 0, wVert 1, wVert 2, wVert 3} : Set Point3) ⊆
      Metric.ball (0 : Point3) ((1 : ℝ) / 20) := by
    rintro y (rfl | rfl | rfl | rfl) <;>
      simpa [Metric.mem_ball, dist_zero_right] using wVert_norm_lt _
  have hmem := convexHull_min hsub (convex_ball (0 : Point3) ((1 : ℝ) / 20)) hx
  simpa [Metric.mem_ball, dist_zero_right] using hmem

theorem witnessTet_dist_lt {x y : Point3} (hx : x ∈ witnessTet.body) (hy : y ∈ witnessTet.body) :
    ‖x - y‖ < (1 : ℝ) / 10 := by
  have h1 := witnessTet_body_norm_lt hx
  have h2 := witnessTet_body_norm_lt hy
  have htri : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := by
    simpa [sub_eq_add_neg, norm_neg] using norm_add_le x (-y)
  linarith

theorem witnessTetScene_mem_body_of_vert {q : Point3} (hq : q ∈ witnessTetScene.allVertices) :
    q ∈ witnessTet.body := by
  rcases (witnessTetScene_mem_allVertices q).mp hq with ⟨i, rfl⟩
  have hmem : wVert i ∈ witnessTet.vertices := by
    rw [witnessTet, PolyhedralObstacle.ofTetrahedron_vertices]; fin_cases i <;> simp
  exact witnessTet.isCompact.isClosed.closure_eq ▸ frontier_subset_closure
    (witnessTet.vertices_subset (wVert i) hmem)

theorem witnessTetScene_mem_body_of_edge {e : ObstacleEdge} (he : e ∈ witnessTetScene.allEdges)
    {x : Point3} (hx : x ∈ e.toSet) : x ∈ witnessTet.body := by
  have he' : e ∈ witnessTet.edges := by
    simpa [ObstacleScene.mem_allEdges_iff, witnessTetScene] using he
  exact witnessTet.isCompact.isClosed.closure_eq ▸ frontier_subset_closure
    (witnessTet.edges_subset e he' hx)

theorem witnessTetScene_mem_body_of_face {T : ObstacleTriangle} (hT : T ∈ witnessTetScene.allFaces)
    {x : Point3} (hx : x ∈ T.toSet) : x ∈ witnessTet.body := by
  have hT' : T ∈ witnessTet.faces := by
    simpa [ObstacleScene.mem_allFaces_iff, witnessTetScene] using hT
  exact witnessTet.isCompact.isClosed.closure_eq ▸ frontier_subset_closure
    (witnessTet.faces_subset T hT' hx)

/-- **Planar-`K₄` projection disjointness lemma**: If vertex `k` projects strictly inside the
triangle `(a, b, c)` along integer direction `uZ` and no two distinct edges of `witnessTet` have
parallel projection along `uZ`, then no line in direction `intPt uZ` meets the open interiors of
two distinct edges of `witnessTetScene`. -/
theorem witnessTet_no_line_two_openEdges (uZ : Vec3Z)
    (k a b c : Fin 4) (hka : k ≠ a) (hkb : k ≠ b) (hkc : k ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hsign :
      (0 < det3Z (subZ (wVertZ a) (wVertZ k)) (subZ (wVertZ b) (wVertZ k)) uZ ∧
       0 < det3Z (subZ (wVertZ b) (wVertZ k)) (subZ (wVertZ c) (wVertZ k)) uZ ∧
       0 < det3Z (subZ (wVertZ c) (wVertZ k)) (subZ (wVertZ a) (wVertZ k)) uZ) ∨
      (det3Z (subZ (wVertZ a) (wVertZ k)) (subZ (wVertZ b) (wVertZ k)) uZ < 0 ∧
       det3Z (subZ (wVertZ b) (wVertZ k)) (subZ (wVertZ c) (wVertZ k)) uZ < 0 ∧
       det3Z (subZ (wVertZ c) (wVertZ k)) (subZ (wVertZ a) (wVertZ k)) uZ < 0))
    (hnonpar : ∀ ei₁ ei₂ : Fin 6, ei₁ ≠ ei₂ → det3Z (wEdgeDirZ ei₁) (wEdgeDirZ ei₂) uZ ≠ 0)
    {e₁ e₂ : ObstacleEdge} (he₁ : e₁ ∈ witnessTetScene.allEdges)
    (he₂ : e₂ ∈ witnessTetScene.allEdges) (hne : e₁ ≠ e₂)
    {x₁ x₂ : Point3} (hx₁ : x₁ ∈ e₁.openSet) (hx₂ : x₂ ∈ e₂.openSet)
    {t : ℝ} (hdiff : x₁ - x₂ = t • intPt uZ) : False := by
  rcases (witnessTetScene_mem_allEdges e₁).mp he₁ with ⟨ei₁, he1a, he1b⟩
  rcases (witnessTetScene_mem_allEdges e₂).mp he₂ with ⟨ei₂, he2a, he2b⟩
  have hei_ne : ei₁ ≠ ei₂ := fun h => hne (by
    subst h
    exact ObstacleEdge.ext (he1a.trans he2a.symm) (he1b.trans he2b.symm))
  rw [ObstacleEdge.openSet_eq_openSegment, openSegment_eq_image'] at hx₁ hx₂
  rcases hx₁ with ⟨s₁, hs₁, hx₁_eq⟩
  rcases hx₂ with ⟨s₂, hs₂, hx₂_eq⟩
  have hshared : ∀ (m p q : Fin 4) (sp sq : ℝ), 0 < sp → sp < 1 → 0 < sq → sq < 1 →
      ∀ (t' : ℝ), (wVert m + sp • (wVert p - wVert m)) - (wVert m + sq • (wVert q - wVert m)) =
        t' • intPt uZ →
      det3 (wVert p - wVert m) (wVert q - wVert m) (intPt uZ) = 0 := by
    intro m p q sp sq _ _ hsq0 _ t' hsub
    have h1 : det3 (wVert p - wVert m)
        ((wVert m + sp • (wVert p - wVert m)) - (wVert m + sq • (wVert q - wVert m)))
        (intPt uZ) = 0 := by
      rw [hsub, w_det3_smul_mid]
      have h0 : det3 (wVert p - wVert m) (intPt uZ) (intPt uZ) = 0 := by
        simp only [det3_eq_coords]; ring
      rw [h0, mul_zero]
    have h2 : det3 (wVert p - wVert m)
        ((wVert m + sp • (wVert p - wVert m)) - (wVert m + sq • (wVert q - wVert m)))
        (intPt uZ) = (-sq) * det3 (wVert p - wVert m) (wVert q - wVert m) (intPt uZ) := by
      simp only [det3_eq_coords, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [h2] at h1
    exact (mul_eq_zero.mp h1).resolve_left (by linarith)
  have hopp : ∀ (p q r : Fin 4) (s1 s2 t' : ℝ), 0 < s1 → s1 < 1 → 0 < s2 → s2 < 1 →
      ((1 - s1) • wVert k + s1 • wVert p) - ((1 - s2) • wVert q + s2 • wVert r) =
        t' • intPt uZ →
      ((0 < det3Z (subZ (wVertZ p) (wVertZ k)) (subZ (wVertZ q) (wVertZ k)) uZ ∧
        0 < det3Z (subZ (wVertZ q) (wVertZ k)) (subZ (wVertZ r) (wVertZ k)) uZ ∧
        0 < det3Z (subZ (wVertZ r) (wVertZ k)) (subZ (wVertZ p) (wVertZ k)) uZ) ∨
       (det3Z (subZ (wVertZ p) (wVertZ k)) (subZ (wVertZ q) (wVertZ k)) uZ < 0 ∧
        det3Z (subZ (wVertZ q) (wVertZ k)) (subZ (wVertZ r) (wVertZ k)) uZ < 0 ∧
        det3Z (subZ (wVertZ r) (wVertZ k)) (subZ (wVertZ p) (wVertZ k)) uZ < 0)) → False := by
    intro p q r s1 s2 t' hs10 _ _ _ hsub hcyc
    set d1 := det3 (wVert p - wVert k) (wVert q - wVert k) (intPt uZ)
    set d2 := det3 (wVert q - wVert k) (wVert r - wVert k) (intPt uZ)
    set d3 := det3 (wVert r - wVert k) (wVert p - wVert k) (intPt uZ)
    have h0 : det3
        (((1 - s1) • wVert k + s1 • wVert p) - ((1 - s2) • wVert q + s2 • wVert r))
        (wVert r - wVert q) (intPt uZ) = 0 := by
      rw [hsub, w_det3_smul_left]
      have hz : det3 (intPt uZ) (wVert r - wVert q) (intPt uZ) = 0 := by
        simp only [det3_eq_coords]; ring
      rw [hz, mul_zero]
    have halg : det3
        (((1 - s1) • wVert k + s1 • wVert p) - ((1 - s2) • wVert q + s2 • wVert r))
        (wVert r - wVert q) (intPt uZ) = -(d2 + s1 * (d1 + d3)) := by
      simp only [d1, d2, d3, det3_eq_coords, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul]; ring
    rw [halg] at h0
    have hd_eq : ∀ i j : Fin 4, det3 (wVert i - wVert k) (wVert j - wVert k) (intPt uZ) =
        ((1000 : ℝ)⁻¹ * (1000 : ℝ)⁻¹) *
          (det3Z (subZ (wVertZ i) (wVertZ k)) (subZ (wVertZ j) (wVertZ k)) uZ : ℝ) := fun i j => by
      simp only [wVert, ptOfZ_sub_eq, w_det3_smul_left, w_det3_smul_mid, det3_intPt]; ring
    have hsc : (0 : ℝ) < (1000 : ℝ)⁻¹ * (1000 : ℝ)⁻¹ := by positivity
    rcases hcyc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have hd1 : 0 < d1 := by dsimp only [d1]; rw [hd_eq]; exact mul_pos hsc (Int.cast_pos.mpr h1)
      have hd2 : 0 < d2 := by dsimp only [d2]; rw [hd_eq]; exact mul_pos hsc (Int.cast_pos.mpr h2)
      have hd3 : 0 < d3 := by dsimp only [d3]; rw [hd_eq]; exact mul_pos hsc (Int.cast_pos.mpr h3)
      nlinarith
    · have hd1 : d1 < 0 := by
        dsimp only [d1]; rw [hd_eq]; exact mul_neg_of_pos_of_neg hsc (Int.cast_lt_zero.mpr h1)
      have hd2 : d2 < 0 := by
        dsimp only [d2]; rw [hd_eq]; exact mul_neg_of_pos_of_neg hsc (Int.cast_lt_zero.mpr h2)
      have hd3 : d3 < 0 := by
        dsimp only [d3]; rw [hd_eq]; exact mul_neg_of_pos_of_neg hsc (Int.cast_lt_zero.mpr h3)
      nlinarith
  have hseg1 : x₁ = wVert (wEdgeA ei₁) + s₁ • (wVert (wEdgeB ei₁) - wVert (wEdgeA ei₁)) := by
    rw [← hx₁_eq, he1a, he1b]
  have hseg2 : x₂ = wVert (wEdgeA ei₂) + s₂ • (wVert (wEdgeB ei₂) - wVert (wEdgeA ei₂)) := by
    rw [← hx₂_eq, he2a, he2b]
  have hflip : ∀ (u v : Point3) (s : ℝ), u + s • (v - u) = v + (1 - s) • (u - v) := by
    intro u v s; module
  have haff : ∀ (u v : Point3) (s : ℝ), u + s • (v - u) = (1 - s) • u + s • v := by
    intro u v s; module
  have hdet_ne : det3 (wVert (wEdgeB ei₁) - wVert (wEdgeA ei₁))
      (wVert (wEdgeB ei₂) - wVert (wEdgeA ei₂)) (intPt uZ) ≠ 0 := by
    simp only [wVert, ptOfZ_sub_eq, w_det3_smul_left, w_det3_smul_mid, det3_intPt]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num)
      (Int.cast_ne_zero.mpr (hnonpar ei₁ ei₂ hei_ne)))
  by_cases haa : wEdgeA ei₁ = wEdgeA ei₂
  · have := hshared (wEdgeA ei₁) (wEdgeB ei₁) (wEdgeB ei₂) s₁ s₂ hs₁.1 hs₁.2 hs₂.1 hs₂.2 t
      (by rw [← hseg1, haa, ← hseg2, hdiff])
    rw [haa] at hdet_ne this; exact hdet_ne this
  · by_cases hab' : wEdgeA ei₁ = wEdgeB ei₂
    · have := hshared (wEdgeA ei₁) (wEdgeB ei₁) (wEdgeA ei₂) s₁ (1 - s₂) hs₁.1 hs₁.2
        (by linarith [hs₂.2]) (by linarith [hs₂.1]) t
        (by rw [← hseg1, hab', ← hflip, ← hseg2, hdiff])
      apply hdet_ne
      have hneg : det3 (wVert (wEdgeB ei₁) - wVert (wEdgeA ei₁))
          (wVert (wEdgeB ei₂) - wVert (wEdgeA ei₂)) (intPt uZ) =
          -det3 (wVert (wEdgeB ei₁) - wVert (wEdgeA ei₁))
            (wVert (wEdgeA ei₂) - wVert (wEdgeA ei₁)) (intPt uZ) := by
        rw [hab']; simp only [det3_eq_coords, PiLp.sub_apply]; ring
      rw [hneg, this, neg_zero]
    · by_cases hba' : wEdgeB ei₁ = wEdgeA ei₂
      · have := hshared (wEdgeB ei₁) (wEdgeA ei₁) (wEdgeB ei₂) (1 - s₁) s₂
          (by linarith [hs₁.2]) (by linarith [hs₁.1]) hs₂.1 hs₂.2 t
          (by rw [← hflip, ← hseg1, hba', ← hseg2, hdiff])
        apply hdet_ne
        have hneg : det3 (wVert (wEdgeB ei₁) - wVert (wEdgeA ei₁))
            (wVert (wEdgeB ei₂) - wVert (wEdgeA ei₂)) (intPt uZ) =
            -det3 (wVert (wEdgeA ei₁) - wVert (wEdgeB ei₁))
              (wVert (wEdgeB ei₂) - wVert (wEdgeB ei₁)) (intPt uZ) := by
          rw [hba']; simp only [det3_eq_coords, PiLp.sub_apply]; ring
        rw [hneg, this, neg_zero]
      · by_cases hbb' : wEdgeB ei₁ = wEdgeB ei₂
        · have := hshared (wEdgeB ei₁) (wEdgeA ei₁) (wEdgeA ei₂) (1 - s₁) (1 - s₂)
            (by linarith [hs₁.2]) (by linarith [hs₁.1]) (by linarith [hs₂.2])
            (by linarith [hs₂.1]) t
            (by rw [← hflip, ← hseg1, hbb', ← hflip, ← hseg2, hdiff])
          apply hdet_ne
          have hpos : det3 (wVert (wEdgeB ei₁) - wVert (wEdgeA ei₁))
              (wVert (wEdgeB ei₂) - wVert (wEdgeA ei₂)) (intPt uZ) =
              det3 (wVert (wEdgeA ei₁) - wVert (wEdgeB ei₁))
                (wVert (wEdgeA ei₂) - wVert (wEdgeB ei₁)) (intPt uZ) := by
            rw [hbb']; simp only [det3_eq_coords, PiLp.sub_apply]; ring
          rw [hpos]; exact this
        · have hall4 : ∀ i : Fin 4, i = k ∨ i = a ∨ i = b ∨ i = c := by
            intro i
            have huniv : ({k, a, b, c} : Finset (Fin 4)) = Finset.univ := by
              apply Finset.eq_univ_of_card
              rw [Finset.card_insert_of_notMem (by simp [hka, hkb, hkc]),
                Finset.card_insert_of_notMem (by simp [hab, hac]),
                Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]; rfl
            have hi : i ∈ ({k, a, b, c} : Finset (Fin 4)) := huniv.symm ▸ Finset.mem_univ i
            simpa using hi
          have h1 : wEdgeA ei₁ ≠ wEdgeB ei₁ := by fin_cases ei₁ <;> decide
          have h2 : wEdgeA ei₂ ≠ wEdgeB ei₂ := by fin_cases ei₂ <;> decide
          have hdisj : ({wEdgeA ei₁, wEdgeB ei₁, wEdgeA ei₂, wEdgeB ei₂} : Finset (Fin 4)) =
              Finset.univ := by
            apply Finset.eq_univ_of_card
            rw [Finset.card_insert_of_notMem (by simp [h1, haa, hab']),
              Finset.card_insert_of_notMem (by simp [hba', hbb']),
              Finset.card_insert_of_notMem (by simp [h2]), Finset.card_singleton]; rfl
          have hk_mem : k ∈ ({wEdgeA ei₁, wEdgeB ei₁, wEdgeA ei₂, wEdgeB ei₂} : Finset (Fin 4)) :=
            hdisj.symm ▸ Finset.mem_univ k
          have hcyc_ab : ∀ (p q r : Fin 4) (s1 s2 t' : ℝ), 0 < s1 → s1 < 1 → 0 < s2 → s2 < 1 →
              ((1 - s1) • wVert k + s1 • wVert p) - ((1 - s2) • wVert q + s2 • wVert r) =
                t' • intPt uZ →
              p ≠ k → q ≠ k → r ≠ k → p ≠ q → p ≠ r → q ≠ r → False := by
            intro p q r s1 s2 t' hs10 hs11 hs20 hs21 heq hpk hqk hrk hpq hpr hqr
            have hsw : ((1 - s1) • wVert k + s1 • wVert p) -
                ((1 - (1 - s2)) • wVert r + (1 - s2) • wVert q) = t' • intPt uZ := by
              simpa [sub_sub_cancel, add_comm] using heq
            rcases hall4 p with hp | hp | hp | hp
            · exact absurd hp hpk
            · rcases hall4 q with hq | hq | hq | hq
              · exact absurd hq hqk
              · exact absurd (hp.trans hq.symm) hpq
              · rcases hall4 r with hr | hr | hr | hr
                · exact absurd hr hrk
                · exact absurd (hp.trans hr.symm) hpr
                · exact absurd (hq.trans hr.symm) hqr
                · exact hopp a b c s1 s2 t' hs10 hs11 hs20 hs21
                    (by rwa [hp, hq, hr] at heq) hsign
              · rcases hall4 r with hr | hr | hr | hr
                · exact absurd hr hrk
                · exact absurd (hp.trans hr.symm) hpr
                · exact hopp a b c s1 (1 - s2) t' hs10 hs11 (by linarith) (by linarith)
                    (by rwa [hp, hq, hr] at hsw) hsign
                · exact absurd (hq.trans hr.symm) hqr
            · rcases hall4 q with hq | hq | hq | hq
              · exact absurd hq hqk
              · rcases hall4 r with hr | hr | hr | hr
                · exact absurd hr hrk
                · exact absurd (hq.trans hr.symm) hqr
                · exact absurd (hp.trans hr.symm) hpr
                · exact hopp b c a s1 (1 - s2) t' hs10 hs11 (by linarith) (by linarith)
                    (by rwa [hp, hq, hr] at hsw)
                    (hsign.imp (fun h => ⟨h.2.1, h.2.2, h.1⟩) (fun h => ⟨h.2.1, h.2.2, h.1⟩))
              · exact absurd (hp.trans hq.symm) hpq
              · rcases hall4 r with hr | hr | hr | hr
                · exact absurd hr hrk
                · exact hopp b c a s1 s2 t' hs10 hs11 hs20 hs21 (by rwa [hp, hq, hr] at heq)
                    (hsign.imp (fun h => ⟨h.2.1, h.2.2, h.1⟩) (fun h => ⟨h.2.1, h.2.2, h.1⟩))
                · exact absurd (hp.trans hr.symm) hpr
                · exact absurd (hq.trans hr.symm) hqr
            · rcases hall4 q with hq | hq | hq | hq
              · exact absurd hq hqk
              · rcases hall4 r with hr | hr | hr | hr
                · exact absurd hr hrk
                · exact absurd (hq.trans hr.symm) hqr
                · exact hopp c a b s1 s2 t' hs10 hs11 hs20 hs21 (by rwa [hp, hq, hr] at heq)
                    (hsign.imp (fun h => ⟨h.2.2, h.1, h.2.1⟩) (fun h => ⟨h.2.2, h.1, h.2.1⟩))
                · exact absurd (hp.trans hr.symm) hpr
              · rcases hall4 r with hr | hr | hr | hr
                · exact absurd hr hrk
                · exact hopp c a b s1 (1 - s2) t' hs10 hs11 (by linarith) (by linarith)
                    (by rwa [hp, hq, hr] at hsw)
                    (hsign.imp (fun h => ⟨h.2.2, h.1, h.2.1⟩) (fun h => ⟨h.2.2, h.1, h.2.1⟩))
                · exact absurd (hq.trans hr.symm) hqr
                · exact absurd (hp.trans hr.symm) hpr
              · exact absurd (hp.trans hq.symm) hpq
          have hseg1' : x₁ = (1 - s₁) • wVert (wEdgeA ei₁) + s₁ • wVert (wEdgeB ei₁) := by
            rw [hseg1, haff]
          have hseg2' : x₂ = (1 - s₂) • wVert (wEdgeA ei₂) + s₂ • wVert (wEdgeB ei₂) := by
            rw [hseg2, haff]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk_mem
          rcases hk_mem with hk1 | hk2 | hk3 | hk4
          · rw [← hk1] at hseg1'
            exact hcyc_ab (wEdgeB ei₁) (wEdgeA ei₂) (wEdgeB ei₂) s₁ s₂ t hs₁.1 hs₁.2 hs₂.1 hs₂.2
              (by rw [← hseg1', ← hseg2', hdiff]) (hk1 ▸ Ne.symm h1) (hk1 ▸ Ne.symm haa)
              (hk1 ▸ Ne.symm hab') hba' hbb' h2
          · rw [← hk2] at hseg1'
            have h1f : x₁ = (1 - (1 - s₁)) • wVert k + (1 - s₁) • wVert (wEdgeA ei₁) := by
              simpa [sub_sub_cancel, add_comm] using hseg1'
            exact hcyc_ab (wEdgeA ei₁) (wEdgeA ei₂) (wEdgeB ei₂) (1 - s₁) s₂ t
              (by linarith [hs₁.2]) (by linarith [hs₁.1]) hs₂.1 hs₂.2
              (by rw [← h1f, ← hseg2', hdiff]) (hk2 ▸ h1) (hk2 ▸ Ne.symm hba')
              (hk2 ▸ Ne.symm hbb') haa hab' h2
          · rw [← hk3] at hseg2'
            have hdiff' : x₂ - x₁ = (-t) • intPt uZ := by rw [neg_smul, ← hdiff]; abel
            exact hcyc_ab (wEdgeB ei₂) (wEdgeA ei₁) (wEdgeB ei₁) s₂ s₁ (-t) hs₂.1 hs₂.2 hs₁.1 hs₁.2
              (by rw [← hseg2', ← hseg1', hdiff']) (hk3 ▸ Ne.symm h2) (hk3 ▸ haa)
              (hk3 ▸ hba') (Ne.symm hab') (Ne.symm hbb') h1
          · rw [← hk4] at hseg2'
            have h2f : x₂ = (1 - (1 - s₂)) • wVert k + (1 - s₂) • wVert (wEdgeA ei₂) := by
              simpa [sub_sub_cancel, add_comm] using hseg2'
            have hdiff' : x₂ - x₁ = (-t) • intPt uZ := by rw [neg_smul, ← hdiff]; abel
            exact hcyc_ab (wEdgeA ei₂) (wEdgeA ei₁) (wEdgeB ei₁) (1 - s₂) s₁ (-t)
              (by linarith [hs₂.2]) (by linarith [hs₂.1]) hs₁.1 hs₁.2
              (by rw [← h2f, ← hseg1', hdiff']) (hk4 ▸ h2) (hk4 ▸ hab')
              (hk4 ▸ hbb') (Ne.symm haa) (Ne.symm hba') h1

/-- If a `3×3` integer linear system `inner (intPt n_i) u = r_i` (`i = 1, 2, 3`) satisfies
`tripleSysOkZ n₁ n₂ n₃ r₁ r₂ r₃ = true` and admits a real solution `u`, then `det3Z n₁ n₂ n₃ ≠ 0`
and `u` is uniquely determined by Cramer's rule. -/
theorem tripleSys_unique_of_okZ {n₁ n₂ n₃ : Vec3Z} {r₁ r₂ r₃ : ℤ}
    (hok : tripleSysOkZ n₁ n₂ n₃ r₁ r₂ r₃ = true) {u : Point3}
    (h1 : inner ℝ (intPt n₁) u = (r₁ : ℝ))
    (h2 : inner ℝ (intPt n₂) u = (r₂ : ℝ))
    (h3 : inner ℝ (intPt n₃) u = (r₃ : ℝ)) :
    det3Z n₁ n₂ n₃ ≠ 0 ∧
    (det3Z n₁ n₂ n₃ : ℝ) • u = intPt
      (det3Z (r₁, n₁.2.1, n₁.2.2) (r₂, n₂.2.1, n₂.2.2) (r₃, n₃.2.1, n₃.2.2),
       det3Z (n₁.1, r₁, n₁.2.2) (n₂.1, r₂, n₂.2.2) (n₃.1, r₃, n₃.2.2),
       det3Z (n₁.1, n₁.2.1, r₁) (n₂.1, n₂.2.1, r₂) (n₃.1, n₃.2.1, r₃)) := by
  simp only [inner_point3, intPt, mkPoint3_zero, mkPoint3_one, mkPoint3_two] at h1 h2 h3
  have hc0 : (det3Z n₁ n₂ n₃ : ℝ) * u 0 =
      (det3Z (r₁, n₁.2.1, n₁.2.2) (r₂, n₂.2.1, n₂.2.2) (r₃, n₃.2.1, n₃.2.2) : ℝ) := by
    simp only [det3Z, dotZ, crossZ, Int.cast_add, Int.cast_sub, Int.cast_mul]
    rw [← h1, ← h2, ← h3]; ring
  have hc1 : (det3Z n₁ n₂ n₃ : ℝ) * u 1 =
      (det3Z (n₁.1, r₁, n₁.2.2) (n₂.1, r₂, n₂.2.2) (n₃.1, r₃, n₃.2.2) : ℝ) := by
    simp only [det3Z, dotZ, crossZ, Int.cast_add, Int.cast_sub, Int.cast_mul]
    rw [← h1, ← h2, ← h3]; ring
  have hc2 : (det3Z n₁ n₂ n₃ : ℝ) * u 2 =
      (det3Z (n₁.1, n₁.2.1, r₁) (n₂.1, n₂.2.1, r₂) (n₃.1, n₃.2.1, r₃) : ℝ) := by
    simp only [det3Z, dotZ, crossZ, Int.cast_add, Int.cast_sub, Int.cast_mul]
    rw [← h1, ← h2, ← h3]; ring
  have hd : det3Z n₁ n₂ n₃ ≠ 0 := by
    intro h0
    have h0r : (det3Z n₁ n₂ n₃ : ℝ) = 0 := by exact_mod_cast h0
    rw [h0r, zero_mul] at hc0 hc1 hc2
    have hz0 : det3Z (r₁, n₁.2.1, n₁.2.2) (r₂, n₂.2.1, n₂.2.2) (r₃, n₃.2.1, n₃.2.2) = 0 := by
      exact_mod_cast hc0.symm
    have hz1 : det3Z (n₁.1, r₁, n₁.2.2) (n₂.1, r₂, n₂.2.2) (n₃.1, r₃, n₃.2.2) = 0 := by
      exact_mod_cast hc1.symm
    have hz2 : det3Z (n₁.1, n₁.2.1, r₁) (n₂.1, n₂.2.1, r₂) (n₃.1, n₃.2.1, r₃) = 0 := by
      exact_mod_cast hc2.symm
    have hz0' : det3Z (n₁.2.1, n₁.2.2, r₁) (n₂.2.1, n₂.2.2, r₂) (n₃.2.1, n₃.2.2, r₃) = 0 := by
      have heq : det3Z (n₁.2.1, n₁.2.2, r₁) (n₂.2.1, n₂.2.2, r₂) (n₃.2.1, n₃.2.2, r₃) =
          det3Z (r₁, n₁.2.1, n₁.2.2) (r₂, n₂.2.1, n₂.2.2) (r₃, n₃.2.1, n₃.2.2) := by
        simp only [det3Z, dotZ, crossZ]; ring
      rw [heq, hz0]
    have hz1' : det3Z (n₁.1, n₁.2.2, r₁) (n₂.1, n₂.2.2, r₂) (n₃.1, n₃.2.2, r₃) = 0 := by
      have heq : det3Z (n₁.1, n₁.2.2, r₁) (n₂.1, n₂.2.2, r₂) (n₃.1, n₃.2.2, r₃) =
          -det3Z (n₁.1, r₁, n₁.2.2) (n₂.1, r₂, n₂.2.2) (n₃.1, r₃, n₃.2.2) := by
        simp only [det3Z, dotZ, crossZ]; ring
      rw [heq, hz1, neg_zero]
    simp [tripleSysOkZ, h0, hz2, hz1', hz0'] at hok
  refine ⟨hd, point3_ext ?_ ?_ ?_⟩
  · simpa [intPt] using hc0
  · simpa [intPt] using hc1
  · simpa [intPt] using hc2

/-- No vertex `wVert m` of `witnessTet` lies in the open relative interior of any face `T`. -/
theorem wVert_notMem_face_relint (fi m : Fin 4) {T : ObstacleTriangle}
    (ha : T.a = wVert (wFaceVerts fi).1) (hb : T.b = wVert (wFaceVerts fi).2.1)
    (hc : T.c = wVert (wFaceVerts fi).2.2) : wVert m ∉ T.relint := by
  rintro ⟨u, v, r, hu, hv, hr, hsum, hEq⟩
  have hnorm_eq : inner ℝ T.normal (wVert m - T.a) = 0 := by
    have : wVert m - T.a = v • (T.b - T.a) + r • (T.c - T.a) := by
      rw [hEq, show u = 1 - v - r by linarith]; module
    rw [this, inner_add_right, inner_smul_right, inner_smul_right,
      ObstacleTriangle.normal_eq_cross3,
      inner_cross3_left, inner_cross3_right]; ring
  by_cases hmk : m = fi
  · subst hmk
    have hd_ne : dotZ (wFaceNormZ m) (subZ (wVertZ m) (wVertZ (wFaceVerts m).1)) ≠ 0 := by
      fin_cases m <;> decide
    have hcalc : inner ℝ T.normal (wVert m - T.a) =
        ((1000 : ℝ)⁻¹ ^ 3) *
          (dotZ (wFaceNormZ m) (subZ (wVertZ m) (wVertZ (wFaceVerts m).1)) : ℝ) := by
      rw [ObstacleTriangle.normal_eq_cross3, ha, hb, hc]
      simp only [wFaceNormZ, wVert, ptOfZ_sub_eq, w_cross3_smul_left, w_cross3_smul_right,
        cross3_intPt, real_inner_smul_left, real_inner_smul_right, inner_intPt]
      ring
    rw [hcalc] at hnorm_eq
    exact mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hd_ne) hnorm_eq
  · have hmem : wVert m = T.a ∨ wVert m = T.b ∨ wVert m = T.c := by
      rw [ha, hb, hc]
      fin_cases fi <;> fin_cases m <;> (try exact absurd rfl hmk) <;> simp [wFaceVerts]
    have hnc : cross3 (T.b - T.a) (T.c - T.a) ≠ 0 := T.hnoncol
    rcases hmem with h | h | h
    · have h0 : v • (T.b - T.a) + r • (T.c - T.a) = 0 := by
        have : wVert m - T.a = v • (T.b - T.a) + r • (T.c - T.a) := by
          rw [hEq, show u = 1 - v - r by linarith]; module
        rw [h, sub_self] at this; exact this.symm
      have : r • cross3 (T.b - T.a) (T.c - T.a) = 0 := by
        have := congrArg (cross3 (T.b - T.a)) h0
        rw [w_cross3_zero_right, w_cross3_add_right, w_cross3_smul_right, w_cross3_smul_right,
          w_cross3_self, smul_zero, zero_add] at this
        exact this
      exact hnc ((smul_eq_zero.mp this).resolve_left hr.ne')
    · have h0 : u • (T.a - T.b) + r • (T.c - T.b) = 0 := by
        have : wVert m - T.b = u • (T.a - T.b) + r • (T.c - T.b) := by
          rw [hEq, show v = 1 - u - r by linarith]; module
        rw [h, sub_self] at this; exact this.symm
      have : r • cross3 (T.b - T.a) (T.c - T.a) = 0 := by
        have := congrArg (cross3 (T.b - T.a)) h0
        have heq1 : cross3 (T.b - T.a) (T.a - T.b) = 0 := by
          apply point3_ext <;> simp ; all_goals ring
        have heq2 : cross3 (T.b - T.a) (T.c - T.b) = cross3 (T.b - T.a) (T.c - T.a) := by
          apply point3_ext <;> simp ; all_goals ring
        rw [w_cross3_zero_right, w_cross3_add_right, w_cross3_smul_right, w_cross3_smul_right,
          heq1, heq2, smul_zero, zero_add] at this
        exact this
      exact hnc ((smul_eq_zero.mp this).resolve_left hr.ne')
    · have h0 : u • (T.a - T.c) + v • (T.b - T.c) = 0 := by
        have : wVert m - T.c = u • (T.a - T.c) + v • (T.b - T.c) := by
          rw [hEq, show r = 1 - u - v by linarith]; module
        rw [h, sub_self] at this; exact this.symm
      have : v • cross3 (T.b - T.a) (T.c - T.a) = 0 := by
        have := congrArg (cross3 (T.c - T.a)) h0
        have heq1 : cross3 (T.c - T.a) (T.a - T.c) = 0 := by
          apply point3_ext <;> simp ; all_goals ring
        have heq2 : cross3 (T.c - T.a) (T.b - T.c) = -cross3 (T.b - T.a) (T.c - T.a) := by
          apply point3_ext <;> simp ; all_goals ring
        rw [w_cross3_zero_right, w_cross3_add_right, w_cross3_smul_right, w_cross3_smul_right,
          heq1, heq2, smul_zero, zero_add, smul_neg, neg_eq_zero] at this
        exact this
      exact hnc ((smul_eq_zero.mp this).resolve_left hv.ne')

/-! ### Exact Integer General-Position Certificates for Axis-Aligned Features -/

theorem wVert_k4_axis (ax : Fin 3) :
    ∃ k a b c : Fin 4, k ≠ a ∧ k ≠ b ∧ k ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ((0 < det3Z (subZ (wVertZ a) (wVertZ k)) (subZ (wVertZ b) (wVertZ k)) (axisZ ax) ∧
        0 < det3Z (subZ (wVertZ b) (wVertZ k)) (subZ (wVertZ c) (wVertZ k)) (axisZ ax) ∧
        0 < det3Z (subZ (wVertZ c) (wVertZ k)) (subZ (wVertZ a) (wVertZ k)) (axisZ ax)) ∨
       (det3Z (subZ (wVertZ a) (wVertZ k)) (subZ (wVertZ b) (wVertZ k)) (axisZ ax) < 0 ∧
        det3Z (subZ (wVertZ b) (wVertZ k)) (subZ (wVertZ c) (wVertZ k)) (axisZ ax) < 0 ∧
        det3Z (subZ (wVertZ c) (wVertZ k)) (subZ (wVertZ a) (wVertZ k)) (axisZ ax) < 0)) := by
  fin_cases ax <;> decide

theorem cube_cert_fn_ax : ∀ fi : Fin 4, ∀ ax : Fin 3, dotZ (wFaceNormZ fi) (axisZ ax) ≠ 0 := by
  decide

theorem cube_cert_ed_ax :
    ∀ ei : Fin 6, ∀ ax : Fin 3, crossZ (wEdgeDirZ ei) (axisZ ax) ≠ (0, 0, 0) := by
  decide

theorem cube_cert_ax_ed : ∀ ei : Fin 6, ∀ ax : Fin 3, dotZ (axisZ ax) (wEdgeDirZ ei) ≠ 0 := by
  decide

theorem cube_cert_fn_cross_ax :
    ∀ fi : Fin 4, ∀ ax : Fin 3, crossZ (wFaceNormZ fi) (axisZ ax) ≠ (0, 0, 0) := by
  decide

theorem cube_cert_chord_fn :
    ∀ fi : Fin 4, ∀ i₁ j₁ k₁ i₂ j₂ k₂ : Fin 2, (i₁, j₁, k₁) ≠ (i₂, j₂, k₂) →
      dotZ (wFaceNormZ fi) (subZ (i₂.val, j₂.val, k₂.val) (i₁.val, j₁.val, k₁.val)) ≠ 0 := by
  decide

theorem cube_cert_face_slices :
    ∀ ax : Fin 3, ∀ f₁ f₂ : Fin 4, f₁ ≠ f₂ →
      det3Z (wFaceNormZ f₁) (wFaceNormZ f₂) (axisZ ax) ≠ 0 := by
  decide

theorem cube_cert_vert_height :
    ∀ ax : Fin 3, ∀ q₁ q₂ : Fin 4, q₁ ≠ q₂ →
      dotZ (axisZ ax) (wVertZ q₁) ≠ dotZ (axisZ ax) (wVertZ q₂) := by
  decide

theorem cube_cert_edge_proj :
    ∀ ax : Fin 3, ∀ e₁ e₂ : Fin 6, e₁ ≠ e₂ →
      det3Z (wEdgeDirZ e₁) (wEdgeDirZ e₂) (axisZ ax) ≠ 0 := by
  decide

theorem cube_cert_face_plane :
    ∀ ax : Fin 3, ∀ s₁ s₂ : Fin 2, ∀ q₁ q₂ : Fin 4, q₁ ≠ q₂ →
      dotZ (axisZ ax) (wVertZ q₁) - 1000 * (s₁.val : ℤ) ≠
      dotZ (axisZ ax) (wVertZ q₂) - 1000 * (s₂.val : ℤ) := by
  decide

theorem cube_cert_par_edges :
    ∀ ax : Fin 3, ∀ u₁ v₁ u₂ v₂ : Fin 2, (u₁, v₁) ≠ (u₂, v₂) → ∀ ei : Fin 6,
      det3Z
        (subZ
          (if ax = 0 then (0, u₂.val, v₂.val) else if ax = 1 then (v₂.val, 0, u₂.val)
            else (u₂.val, v₂.val, 0))
          (if ax = 0 then (0, u₁.val, v₁.val) else if ax = 1 then (v₁.val, 0, u₁.val)
            else (u₁.val, v₁.val, 0)))
        (axisZ ax) (wEdgeDirZ ei) ≠ 0 := by
  decide

theorem cube_cert_nonpar_edge_planes :
    ∀ ax₁ ax₂ : Fin 3, ax₁ ≠ ax₂ → ∀ e₁ e₂ : Fin 6,
      crossZ (crossZ (wEdgeDirZ e₁) (axisZ ax₁)) (crossZ (wEdgeDirZ e₂) (axisZ ax₂)) ≠ (0, 0, 0) :=
  by decide

theorem cube_cert_vert_edge_axis :
    ∀ ei : Fin 6, ∀ q : Fin 4, q ≠ wEdgeA ei → q ≠ wEdgeB ei → ∀ ax : Fin 3,
      det3Z (subZ (wVertZ q) (wVertZ (wEdgeA ei))) (wEdgeDirZ ei) (axisZ ax) ≠ 0 := by
  decide

theorem cube_three_vert_certs :
    ∀ (i₀ j₀ k₀ i₁ j₁ k₁ i₂ j₂ k₂ : Fin 2),
      (i₀, j₀, k₀) ≠ (i₁, j₁, k₁) → (i₀, j₀, k₀) ≠ (i₂, j₂, k₂) → (i₁, j₁, k₁) ≠ (i₂, j₂, k₂) →
      let nB := crossZ (subZ (i₁.val, j₁.val, k₁.val) (i₀.val, j₀.val, k₀.val))
        (subZ (i₂.val, j₂.val, k₂.val) (i₀.val, j₀.val, k₀.val))
      (∀ fi : Fin 4, crossZ (wFaceNormZ fi) nB ≠ (0, 0, 0)) ∧
      (∀ f₁ f₂ : Fin 4, f₁ ≠ f₂ → det3Z (wFaceNormZ f₁) (wFaceNormZ f₂) nB ≠ 0) ∧
      (∀ q₁ q₂ : Fin 4, q₁ ≠ q₂ → dotZ nB (wVertZ q₁) ≠ dotZ nB (wVertZ q₂)) := by
  decide

end

end Papers.arxiv_2510_22386
