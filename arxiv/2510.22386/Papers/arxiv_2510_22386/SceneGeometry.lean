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

public import Papers.arxiv_2510_22386.Defs

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.Basic

/-!
# Affine Transformations, Tetrahedral Obstacles, and Free-Space Combinatorial Complexity

This module provides:
* Pushforward of `PolyhedralObstacle` and `ObstacleScene` under invertible affine transformations
  `Point3 ≃ᵃ[ℝ] Point3`, establishing affine invariance of free space and contact counts
  (`main.tex:70, 198, 284, 344`).
* An unconditional constructor `PolyhedralObstacle.ofTetrahedron` for concrete 3-simplices.
* Explicit affine reductions (`triangleToHorizontal`, `horizontalShear`) used in Section 4.
* Genuine topological definitions of `freeSpaceVertices`, `freeSpaceEdges`, `freeSpaceFaces`, and
  `freeSpaceComplexity`, together with the Section 2 reduction bounding total free-space complexity
  by `O(n²)` once triple generic contacts are bounded by `O(n²)` (`main.tex:51, 125–136`).
-/

public section

namespace Papers.arxiv_2510_22386

open Set Finset

section LinearDetAndAffine

/-- Standard basis vectors of `Point3`. -/
@[expose] noncomputable def e0 : Point3 := mkPoint3 1 0 0
/-- Second standard basis vector of `Point3`. -/
@[expose] noncomputable def e1 : Point3 := mkPoint3 0 1 0
/-- Third standard basis vector of `Point3`. -/
@[expose] noncomputable def e2 : Point3 := mkPoint3 0 0 1

@[simp] theorem e0_zero : e0 0 = 1 := by simp [e0]
@[simp] theorem e0_one : e0 1 = 0 := by simp [e0]
@[simp] theorem e0_two : e0 2 = 0 := by simp [e0]
@[simp] theorem e1_zero : e1 0 = 0 := by simp [e1]
@[simp] theorem e1_one : e1 1 = 1 := by simp [e1]
@[simp] theorem e1_two : e1 2 = 0 := by simp [e1]
@[simp] theorem e2_zero : e2 0 = 0 := by simp [e2]
@[simp] theorem e2_one : e2 1 = 0 := by simp [e2]
@[simp] theorem e2_two : e2 2 = 1 := by simp [e2]

theorem point3_decomp (u : Point3) : u = u 0 • e0 + u 1 • e1 + u 2 • e2 := by
  apply point3_ext <;>
    simp only [e0, e1, e2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      mkPoint3_zero, mkPoint3_one, mkPoint3_two] <;> ring

/-- Determinant of a linear map `L : Point3 →ₗ[ℝ] Point3` computed via `det3`. -/
@[expose] noncomputable def linearDet3 (L : Point3 →ₗ[ℝ] Point3) : ℝ :=
  det3 (L e0) (L e1) (L e2)

/-- `det3` scales by `linearDet3 L` under any linear map `L : Point3 →ₗ[ℝ] Point3`. -/
theorem det3_map_linear (L : Point3 →ₗ[ℝ] Point3) (u v w : Point3) :
    det3 (L u) (L v) (L w) = linearDet3 L * det3 u v w := by
  have hu : L u = u 0 • L e0 + u 1 • L e1 + u 2 • L e2 := by
    conv_lhs => rw [point3_decomp u]
    simp only [map_add, map_smul]
  have hv : L v = v 0 • L e0 + v 1 • L e1 + v 2 • L e2 := by
    conv_lhs => rw [point3_decomp v]
    simp only [map_add, map_smul]
  have hw : L w = w 0 • L e0 + w 1 • L e1 + w 2 • L e2 := by
    conv_lhs => rw [point3_decomp w]
    simp only [map_add, map_smul]
  rw [hu, hv, hw]
  simp only [linearDet3, det3_eq_coords, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem linearDet3_comp (L₁ L₂ : Point3 →ₗ[ℝ] Point3) :
    linearDet3 (L₁.comp L₂) = linearDet3 L₁ * linearDet3 L₂ := by
  simp only [linearDet3, LinearMap.comp_apply]
  exact det3_map_linear L₁ (L₂ e0) (L₂ e1) (L₂ e2)

theorem linearDet3_id : linearDet3 LinearMap.id = 1 := by
  simp only [linearDet3, LinearMap.id_coe, id_eq, det3_eq_coords, e0, e1, e2,
    mkPoint3_zero, mkPoint3_one, mkPoint3_two]
  ring

theorem linearDet3_ne_zero (L : Point3 ≃ₗ[ℝ] Point3) : linearDet3 L.toLinearMap ≠ 0 := by
  intro h0
  have h1 : linearDet3 (L.symm.toLinearMap.comp L.toLinearMap) = 1 := by
    have hcomp : L.symm.toLinearMap.comp L.toLinearMap = LinearMap.id := by
      ext x; simp
    rw [hcomp, linearDet3_id]
  rw [linearDet3_comp, h0, mul_zero] at h1
  exact zero_ne_one h1

theorem ObstacleEdge.toSet_mapAffine (φ : Point3 ≃ᵃ[ℝ] Point3) (e : ObstacleEdge) :
    (e.mapAffine φ).toSet = φ '' e.toSet := by
  simp only [toSet, mapAffine_a, mapAffine_b]
  exact (image_segment (𝕜 := ℝ) φ.toAffineMap e.a e.b).symm

theorem ObstacleEdge.openSet_mapAffine (φ : Point3 ≃ᵃ[ℝ] Point3) (e : ObstacleEdge) :
    (e.mapAffine φ).openSet = φ '' e.openSet := by
  simp only [openSet, mapAffine_a, mapAffine_b]
  exact (image_openSegment (𝕜 := ℝ) φ.toAffineMap e.a e.b).symm

theorem ObstacleEdge.mapAffine_injective (φ : Point3 ≃ᵃ[ℝ] Point3) :
    Function.Injective (ObstacleEdge.mapAffine φ) := by
  intro e₁ e₂ h
  have ha : φ e₁.a = φ e₂.a := by simpa using congrArg ObstacleEdge.a h
  have hb : φ e₁.b = φ e₂.b := by simpa using congrArg ObstacleEdge.b h
  exact ObstacleEdge.ext (φ.injective ha) (φ.injective hb)

theorem ObstacleTriangle.toSet_mapAffine (φ : Point3 ≃ᵃ[ℝ] Point3) (T : ObstacleTriangle) :
    (T.mapAffine φ).toSet = φ '' T.toSet := by
  simp only [toSet, mapAffine_a, mapAffine_b, mapAffine_c]
  rw [show ({φ T.a, φ T.b, φ T.c} : Set Point3) = φ.toAffineMap '' {T.a, T.b, T.c} by
    simp [Set.image_insert_eq]]
  exact (φ.toAffineMap.image_convexHull _).symm

theorem ObstacleTriangle.relint_mapAffine (φ : Point3 ≃ᵃ[ℝ] Point3) (T : ObstacleTriangle) :
    (T.mapAffine φ).relint = φ '' T.relint := by
  have hmap : ∀ u v w : ℝ, u + v + w = 1 →
      φ (u • T.a + v • T.b + w • T.c) = u • φ T.a + v • φ T.b + w • φ T.c := by
    intro u v w hsum
    have hsub : u • T.a + v • T.b + w • T.c =
        (v • (T.b - T.a) + w • (T.c - T.a)) + T.a := by
      have : u = 1 - v - w := by linarith
      subst this; module
    rw [hsub]
    have h1 := φ.map_vadd T.a (v • (T.b - T.a) + w • (T.c - T.a))
    simp only [vadd_eq_add, map_add, map_smul] at h1
    rw [h1, ← affineEquiv_sub φ T.b T.a, ← affineEquiv_sub φ T.c T.a]
    have : u = 1 - v - w := by linarith
    subst this; module
  ext y
  simp only [relint, mapAffine_a, mapAffine_b, mapAffine_c, mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨u, v, w, hu, hv, hw, hsum, rfl⟩
    exact ⟨u • T.a + v • T.b + w • T.c, ⟨u, v, w, hu, hv, hw, hsum, rfl⟩, hmap u v w hsum⟩
  · rintro ⟨_, ⟨u, v, w, hu, hv, hw, hsum, rfl⟩, rfl⟩
    exact ⟨u, v, w, hu, hv, hw, hsum, hmap u v w hsum⟩

theorem ObstacleTriangle.mapAffine_injective (φ : Point3 ≃ᵃ[ℝ] Point3) :
    Function.Injective (ObstacleTriangle.mapAffine φ) := by
  intro T₁ T₂ h
  exact ObstacleTriangle.ext
    (φ.injective (by simpa using congrArg ObstacleTriangle.a h))
    (φ.injective (by simpa using congrArg ObstacleTriangle.b h))
    (φ.injective (by simpa using congrArg ObstacleTriangle.c h))

/-- Push a `PolyhedralObstacle` forward by an affine equivalence `φ : Point3 ≃ᵃ[ℝ] Point3`. -/
noncomputable def PolyhedralObstacle.mapAffine (φ : Point3 ≃ᵃ[ℝ] Point3)
    (C : PolyhedralObstacle) : PolyhedralObstacle := by
  classical
  let h := affineEquivHomeomorph φ
  have hfn : (h : Point3 → Point3) = φ := funext (affineEquivHomeomorph_apply φ)
  have hint : interior (φ '' C.body) = φ '' interior C.body := by
    rw [← hfn]; exact (h.image_interior C.body).symm
  have hcl : closure (φ '' interior C.body) = φ '' closure (interior C.body) := by
    rw [← hfn]; exact (h.image_closure (interior C.body)).symm
  have hfr : frontier (φ '' C.body) = φ '' frontier C.body := by
    rw [← hfn]; exact (h.image_frontier C.body).symm
  refine
    { body := φ '' C.body
      isCompact := C.isCompact.image (hfn ▸ h.continuous)
      isRegularClosed := by rw [hint, hcl, C.isRegularClosed]
      vertices := C.vertices.image φ
      edges := C.edges.image (ObstacleEdge.mapAffine φ)
      faces := C.faces.image (ObstacleTriangle.mapAffine φ)
      vertices_subset := ?_
      edges_subset := ?_
      faces_subset := ?_
      frontier_eq_biUnion_faces := ?_
      faces_relint_disjoint := ?_
      edges_openSet_disjoint := ?_
      edge_verts_mem := ?_
      face_verts_mem := ?_
      face_inward_halfBall := ?_
      edge_inward_wedge := ?_
      face_edges_mem := ?_
      face_local_shift := ?_
      edge_local_shift := ?_ }
  · intro v hv
    rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
    rw [hfr]
    exact ⟨w, C.vertices_subset w hw, rfl⟩
  · intro e he
    rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
    rw [hfr, ObstacleEdge.toSet_mapAffine]
    exact Set.image_mono (C.edges_subset e₀ he₀)
  · intro T hT
    rcases Finset.mem_image.mp hT with ⟨T₀, hT₀, rfl⟩
    rw [hfr, ObstacleTriangle.toSet_mapAffine]
    exact Set.image_mono (C.faces_subset T₀ hT₀)
  · rw [hfr, C.frontier_eq_biUnion_faces]
    ext y
    simp only [Set.mem_image, Set.mem_iUnion, exists_prop, Finset.mem_image]
    constructor
    · rintro ⟨x, ⟨T₀, hT₀, hx⟩, rfl⟩
      exact ⟨T₀.mapAffine φ, ⟨T₀, hT₀, rfl⟩,
        by rw [ObstacleTriangle.toSet_mapAffine]; exact ⟨x, hx, rfl⟩⟩
    · rintro ⟨_, ⟨T₀, hT₀, rfl⟩, hy⟩
      rw [ObstacleTriangle.toSet_mapAffine] at hy
      rcases hy with ⟨x, hx, rfl⟩
      exact ⟨x, ⟨T₀, hT₀, hx⟩, rfl⟩
  · intro T₁ hT₁ T₂ hT₂ hne
    rcases Finset.mem_image.mp hT₁ with ⟨S₁, hS₁, rfl⟩
    rcases Finset.mem_image.mp hT₂ with ⟨S₂, hS₂, rfl⟩
    have hSne : S₁ ≠ S₂ := fun heq => hne (by rw [heq])
    rw [ObstacleTriangle.relint_mapAffine, ObstacleTriangle.relint_mapAffine]
    exact (Set.disjoint_image_iff φ.injective).mpr (C.faces_relint_disjoint S₁ hS₁ S₂ hS₂ hSne)
  · intro e₁ he₁ e₂ he₂ hne
    rcases Finset.mem_image.mp he₁ with ⟨d₁, hd₁, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨d₂, hd₂, rfl⟩
    have hdne : d₁ ≠ d₂ := fun heq => hne (by rw [heq])
    rw [ObstacleEdge.openSet_mapAffine, ObstacleEdge.openSet_mapAffine]
    exact (Set.disjoint_image_iff φ.injective).mpr (C.edges_openSet_disjoint d₁ hd₁ d₂ hd₂ hdne)
  · intro e he
    rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
    have hv := C.edge_verts_mem e₀ he₀
    simp only [ObstacleEdge.mapAffine_a, ObstacleEdge.mapAffine_b]
    exact ⟨Finset.mem_image_of_mem _ hv.1, Finset.mem_image_of_mem _ hv.2⟩
  · intro T hT
    rcases Finset.mem_image.mp hT with ⟨T₀, hT₀, rfl⟩
    have hv := C.face_verts_mem T₀ hT₀
    simp only [ObstacleTriangle.mapAffine_a, ObstacleTriangle.mapAffine_b,
      ObstacleTriangle.mapAffine_c]
    exact ⟨Finset.mem_image_of_mem _ hv.1, Finset.mem_image_of_mem _ hv.2.1,
      Finset.mem_image_of_mem _ hv.2.2⟩
  · intro T hT q hq
    rcases Finset.mem_image.mp hT with ⟨T₀, hT₀, rfl⟩
    rw [ObstacleTriangle.relint_mapAffine] at hq
    rcases hq with ⟨q₀, hq₀, rfl⟩
    rcases C.face_inward_halfBall T₀ hT₀ q₀ hq₀ with ⟨s, hs, ε, hε, hball⟩
    have hdet_ne : linearDet3 φ.linear.toLinearMap ≠ 0 := linearDet3_ne_zero φ.linear
    let sgn : ℝ := if 0 < linearDet3 φ.linear.toLinearMap then 1 else -1
    have hsgn_mul : 0 < sgn * linearDet3 φ.linear.toLinearMap := by
      dsimp only [sgn]
      split_ifs with hpos
      · linarith
      · have : linearDet3 φ.linear.toLinearMap < 0 :=
          lt_of_le_of_ne (not_lt.mp hpos) hdet_ne
        linarith
    have hs' : s * sgn = 1 ∨ s * sgn = -1 := by
      rcases hs with rfl | rfl <;> dsimp only [sgn] <;> split_ifs <;> norm_num
    let L_inv_clm : Point3 →L[ℝ] Point3 :=
      LinearMap.toContinuousLinearMap φ.symm.linear.toLinearMap
    let ε' : ℝ := ε / (‖L_inv_clm‖ + 1)
    have hε' : 0 < ε' := by positivity
    refine ⟨s * sgn, hs', ε', hε', fun x hx hside => ?_⟩
    rw [hint]
    refine ⟨φ.symm x, ?_, φ.apply_symm_apply x⟩
    have hsub_eq : φ.symm x - q₀ = φ.symm.linear (x - φ q₀) := by
      simpa [φ.symm_apply_apply] using affineEquiv_sub φ.symm x (φ q₀)
    have hnorm_lt : ‖φ.symm x - q₀‖ < ε := by
      rw [hsub_eq]
      have hle : ‖L_inv_clm (x - φ q₀)‖ ≤ ‖L_inv_clm‖ * ‖x - φ q₀‖ := L_inv_clm.le_opNorm _
      have hlt : ‖L_inv_clm‖ * ‖x - φ q₀‖ < (‖L_inv_clm‖ + 1) * ε' := by
        have h1 : ‖L_inv_clm‖ * ‖x - φ q₀‖ ≤ (‖L_inv_clm‖ + 1) * ‖x - φ q₀‖ := by
          nlinarith [norm_nonneg (x - φ q₀)]
        have h2 : (‖L_inv_clm‖ + 1) * ‖x - φ q₀‖ < (‖L_inv_clm‖ + 1) * ε' :=
          mul_lt_mul_of_pos_left hx (by positivity)
        linarith
      have hsimp : (‖L_inv_clm‖ + 1) * ε' = ε := by
        dsimp only [ε']
        field_simp [(show 0 < ‖L_inv_clm‖ + 1 by positivity).ne']
      exact lt_of_le_of_lt hle (hsimp ▸ hlt)
    have hinner_eq : inner ℝ (T₀.mapAffine φ).normal (x - φ q₀) =
        linearDet3 φ.linear.toLinearMap * inner ℝ T₀.normal (φ.symm x - q₀) := by
      have h1 : (T₀.mapAffine φ).b - (T₀.mapAffine φ).a = φ.linear (T₀.b - T₀.a) := by
        simp only [ObstacleTriangle.mapAffine_a, ObstacleTriangle.mapAffine_b]
        exact affineEquiv_sub φ T₀.b T₀.a
      have h2 : (T₀.mapAffine φ).c - (T₀.mapAffine φ).a = φ.linear (T₀.c - T₀.a) := by
        simp only [ObstacleTriangle.mapAffine_a, ObstacleTriangle.mapAffine_c]
        exact affineEquiv_sub φ T₀.c T₀.a
      have h3 : x - φ q₀ = φ.linear (φ.symm x - q₀) := by
        rw [hsub_eq]; simp
      rw [ObstacleTriangle.normal_eq_cross3, h1, h2, h3]
      exact det3_map_linear φ.linear.toLinearMap (T₀.b - T₀.a) (T₀.c - T₀.a) (φ.symm x - q₀)
    have hside0 : 0 < s * inner ℝ T₀.normal (φ.symm x - q₀) := by
      rw [hinner_eq] at hside
      have hprod : (s * sgn) * (linearDet3 φ.linear.toLinearMap *
          inner ℝ T₀.normal (φ.symm x - q₀)) =
          (sgn * linearDet3 φ.linear.toLinearMap) * (s * inner ℝ T₀.normal (φ.symm x - q₀)) := by
        ring
      rw [hprod] at hside
      exact (pos_iff_pos_of_mul_pos hside).mp hsgn_mul
    exact hball (φ.symm x) hnorm_lt hside0
  · intro e he q hq
    rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
    rw [ObstacleEdge.openSet_mapAffine] at hq
    rcases hq with ⟨q₀, hq₀, rfl⟩
    rcases C.edge_inward_wedge e₀ he₀ q₀ hq₀ with ⟨w₀, ε, hε, hwedge⟩
    refine ⟨φ.linear w₀, ε, hε, fun s t hs ht0 ht1 => ?_⟩
    rw [hint]
    refine ⟨q₀ + s • e₀.dir + t • w₀, hwedge s t hs ht0 ht1, ?_⟩
    have hdir : (e₀.mapAffine φ).dir = φ.linear e₀.dir := by
      simp only [ObstacleEdge.dir_eq_sub, ObstacleEdge.mapAffine_a, ObstacleEdge.mapAffine_b]
      exact affineEquiv_sub φ e₀.b e₀.a
    have hmap := φ.map_vadd q₀ (s • e₀.dir + t • w₀)
    simp only [vadd_eq_add, map_add, map_smul] at hmap
    rw [add_assoc, add_comm q₀, hmap, hdir]
    abel
  · intro T hT y hy
    rcases Finset.mem_image.mp hT with ⟨T₀, hT₀, rfl⟩
    rw [ObstacleTriangle.toSet_mapAffine, ObstacleTriangle.relint_mapAffine] at hy
    rcases hy.1 with ⟨x, hx, rfl⟩
    have hx_nrel : x ∉ T₀.relint := fun h => hy.2 ⟨x, h, rfl⟩
    rcases Set.mem_iUnion₂.mp (C.face_edges_mem T₀ hT₀ ⟨hx, hx_nrel⟩) with ⟨e₀, he₀, hxe⟩
    exact Set.mem_iUnion₂.mpr ⟨e₀.mapAffine φ, Finset.mem_image_of_mem _ he₀,
      by rw [ObstacleEdge.toSet_mapAffine]; exact ⟨x, hxe, rfl⟩⟩
  · intro T hT q hq
    rcases Finset.mem_image.mp hT with ⟨T₀, hT₀, rfl⟩
    rw [ObstacleTriangle.relint_mapAffine] at hq
    rcases hq with ⟨q₀, hq₀, rfl⟩
    rcases C.face_local_shift T₀ hT₀ q₀ hq₀ with ⟨r, hr, hshift⟩
    let L_inv_clm : Point3 →L[ℝ] Point3 :=
      LinearMap.toContinuousLinearMap φ.symm.linear.toLinearMap
    let r' : ℝ := r / (‖L_inv_clm‖ + 1)
    have hr' : 0 < r' := by positivity
    refine ⟨r', hr', fun x u hxq hu_orth hu_norm hxint => ?_⟩
    rw [hint] at hxint ⊢
    rcases hxint with ⟨x₀, hx₀, rfl⟩
    have hnorm_bound : ∀ z : Point3, ‖z‖ < r' → ‖φ.symm.linear z‖ < r := fun z hz => by
      have hle : ‖L_inv_clm z‖ ≤ ‖L_inv_clm‖ * ‖z‖ := L_inv_clm.le_opNorm z
      have h1 : ‖L_inv_clm‖ * ‖z‖ ≤ (‖L_inv_clm‖ + 1) * ‖z‖ := by nlinarith [norm_nonneg z]
      have h2 : (‖L_inv_clm‖ + 1) * ‖z‖ < (‖L_inv_clm‖ + 1) * r' :=
        mul_lt_mul_of_pos_left hz (by positivity)
      have hsimp : (‖L_inv_clm‖ + 1) * r' = r := by
        dsimp only [r']; field_simp [(show 0 < ‖L_inv_clm‖ + 1 by positivity).ne']
      exact lt_of_le_of_lt hle (hsimp ▸ lt_of_le_of_lt h1 h2)
    have hx₀q₀ : ‖x₀ - q₀‖ < r := by
      have hsub : x₀ - q₀ = φ.symm.linear (φ x₀ - φ q₀) := by
        simpa [φ.symm_apply_apply] using affineEquiv_sub φ.symm (φ x₀) (φ q₀)
      rw [hsub]; exact hnorm_bound _ hxq
    have hu₀_norm : ‖φ.symm.linear u‖ < r := hnorm_bound u hu_norm
    have hu₀_orth : inner ℝ T₀.normal (φ.symm.linear u) = 0 := by
      have h1 : (T₀.mapAffine φ).b - (T₀.mapAffine φ).a = φ.linear (T₀.b - T₀.a) := by
        simp only [ObstacleTriangle.mapAffine_a, ObstacleTriangle.mapAffine_b]
        exact affineEquiv_sub φ T₀.b T₀.a
      have h2 : (T₀.mapAffine φ).c - (T₀.mapAffine φ).a = φ.linear (T₀.c - T₀.a) := by
        simp only [ObstacleTriangle.mapAffine_a, ObstacleTriangle.mapAffine_c]
        exact affineEquiv_sub φ T₀.c T₀.a
      have hu_eq : u = φ.linear (φ.symm.linear u) := by simp
      rw [ObstacleTriangle.normal_eq_cross3, h1, h2, hu_eq] at hu_orth
      have hdet_eq := det3_map_linear φ.linear.toLinearMap (T₀.b - T₀.a) (T₀.c - T₀.a)
        (φ.symm.linear u)
      have hzero : linearDet3 φ.linear.toLinearMap * inner ℝ T₀.normal (φ.symm.linear u) = 0 := by
        simpa [ObstacleTriangle.normal_eq_cross3, det3_eq_inner] using hdet_eq.symm.trans hu_orth
      exact (mul_eq_zero.mp hzero).resolve_left (linearDet3_ne_zero φ.linear)
    refine ⟨x₀ + φ.symm.linear u, hshift x₀ (φ.symm.linear u) hx₀q₀ hu₀_orth hu₀_norm hx₀, ?_⟩
    have hmap := φ.map_vadd x₀ (φ.symm.linear u)
    simpa [vadd_eq_add, add_comm] using hmap
  · intro e he q hq
    rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
    rw [ObstacleEdge.openSet_mapAffine] at hq
    rcases hq with ⟨q₀, hq₀, rfl⟩
    rcases C.edge_local_shift e₀ he₀ q₀ hq₀ with ⟨r, hr, hshift⟩
    let L_inv_clm : Point3 →L[ℝ] Point3 :=
      LinearMap.toContinuousLinearMap φ.symm.linear.toLinearMap
    let r' : ℝ := min r (r / (‖L_inv_clm‖ + 1))
    have hr' : 0 < r' := lt_min hr (by positivity)
    refine ⟨r', hr', fun x s hxq hs hxint => ?_⟩
    rw [hint] at hxint ⊢
    rcases hxint with ⟨x₀, hx₀, rfl⟩
    have hx₀q₀ : ‖x₀ - q₀‖ < r := by
      have hsub : x₀ - q₀ = φ.symm.linear (φ x₀ - φ q₀) := by
        simpa [φ.symm_apply_apply] using affineEquiv_sub φ.symm (φ x₀) (φ q₀)
      rw [hsub]
      have hle : ‖L_inv_clm (φ x₀ - φ q₀)‖ ≤ ‖L_inv_clm‖ * ‖φ x₀ - φ q₀‖ := L_inv_clm.le_opNorm _
      have hr2 : ‖φ x₀ - φ q₀‖ < r / (‖L_inv_clm‖ + 1) := lt_of_lt_of_le hxq (min_le_right _ _)
      have h1 : ‖L_inv_clm‖ * ‖φ x₀ - φ q₀‖ ≤ (‖L_inv_clm‖ + 1) * ‖φ x₀ - φ q₀‖ := by
        nlinarith [norm_nonneg (φ x₀ - φ q₀)]
      have h2 : (‖L_inv_clm‖ + 1) * ‖φ x₀ - φ q₀‖ <
          (‖L_inv_clm‖ + 1) * (r / (‖L_inv_clm‖ + 1)) :=
        mul_lt_mul_of_pos_left hr2 (by positivity)
      have hsimp : (‖L_inv_clm‖ + 1) * (r / (‖L_inv_clm‖ + 1)) = r := by
        field_simp [(show 0 < ‖L_inv_clm‖ + 1 by positivity).ne']
      exact lt_of_le_of_lt hle (hsimp ▸ lt_of_le_of_lt h1 h2)
    have hs' : |s| < r := lt_of_lt_of_le hs (min_le_left _ _)
    refine ⟨x₀ + s • e₀.dir, hshift x₀ s hx₀q₀ hs' hx₀, ?_⟩
    have hdir : (e₀.mapAffine φ).dir = φ.linear e₀.dir := by
      simp only [ObstacleEdge.dir_eq_sub, ObstacleEdge.mapAffine_a, ObstacleEdge.mapAffine_b]
      exact affineEquiv_sub φ e₀.b e₀.a
    have hmap := φ.map_vadd x₀ (s • e₀.dir)
    simpa [vadd_eq_add, add_comm, hdir, map_smul] using hmap

@[simp]
theorem PolyhedralObstacle.mapAffine_body (φ : Point3 ≃ᵃ[ℝ] Point3) (C : PolyhedralObstacle) :
    (C.mapAffine φ).body = φ '' C.body := by
  simp [PolyhedralObstacle.mapAffine]

/-- Push an `ObstacleScene` forward by an affine equivalence `φ : Point3 ≃ᵃ[ℝ] Point3`. -/
noncomputable def ObstacleScene.mapAffine (φ : Point3 ≃ᵃ[ℝ] Point3)
    (scene : ObstacleScene) : ObstacleScene where
  numObstacles := scene.numObstacles
  obstacles i := (scene.obstacles i).mapAffine φ
  pairwiseDisjoint i j hij := by
    simp only [PolyhedralObstacle.mapAffine_body]
    exact (Set.disjoint_image_iff φ.injective).mpr (scene.pairwiseDisjoint i j hij)

theorem ObstacleScene.isFreePlacement_mapAffine_iff (φ : Point3 ≃ᵃ[ℝ] Point3)
    (B : Set Point3) (scene : ObstacleScene) (v : Point3) :
    IsFreePlacement (φ '' B) (scene.mapAffine φ) (φ.linear v) ↔
      IsFreePlacement B scene v := by
  refine ⟨fun h i => ?_, fun h i => ?_⟩
  · have hi := h i
    simp only [ObstacleScene.mapAffine, PolyhedralObstacle.mapAffine_body] at hi
    exact (disjoint_translate_interior_affineEquiv_iff φ B (scene.obstacles i).body v).mpr hi
  · simp only [ObstacleScene.mapAffine, PolyhedralObstacle.mapAffine_body]
    exact (disjoint_translate_interior_affineEquiv_iff φ B (scene.obstacles i).body v).mp (h i)

theorem ObstacleScene.allVertices_mapAffine (φ : Point3 ≃ᵃ[ℝ] Point3) (scene : ObstacleScene) :
    (scene.mapAffine φ).allVertices = φ '' scene.allVertices := by
  classical
  ext y
  simp only [allVertices, mapAffine, PolyhedralObstacle.mapAffine, Set.mem_iUnion, Finset.mem_coe,
    Finset.mem_image, Set.mem_image]
  constructor
  · rintro ⟨i, x, hx, rfl⟩
    exact ⟨x, ⟨i, hx⟩, rfl⟩
  · rintro ⟨x, ⟨i, hx⟩, rfl⟩
    exact ⟨i, x, hx, rfl⟩

theorem ObstacleScene.allEdges_mapAffine (φ : Point3 ≃ᵃ[ℝ] Point3) (scene : ObstacleScene) :
    (scene.mapAffine φ).allEdges = ObstacleEdge.mapAffine φ '' scene.allEdges := by
  classical
  ext y
  simp only [allEdges, mapAffine, PolyhedralObstacle.mapAffine, Set.mem_iUnion, Finset.mem_coe,
    Finset.mem_image, Set.mem_image]
  constructor
  · rintro ⟨i, e, he, rfl⟩
    exact ⟨e, ⟨i, he⟩, rfl⟩
  · rintro ⟨e, ⟨i, he⟩, rfl⟩
    exact ⟨i, e, he, rfl⟩

theorem ObstacleScene.allFaces_mapAffine (φ : Point3 ≃ᵃ[ℝ] Point3) (scene : ObstacleScene) :
    (scene.mapAffine φ).allFaces = ObstacleTriangle.mapAffine φ '' scene.allFaces := by
  classical
  ext y
  simp only [allFaces, mapAffine, PolyhedralObstacle.mapAffine, Set.mem_iUnion, Finset.mem_coe,
    Finset.mem_image, Set.mem_image]
  constructor
  · rintro ⟨i, T, hT, rfl⟩
    exact ⟨T, ⟨i, hT⟩, rfl⟩
  · rintro ⟨T, ⟨i, hT⟩, rfl⟩
    exact ⟨i, T, hT, rfl⟩

theorem ObstacleScene.vertexCount_mapAffine (φ : Point3 ≃ᵃ[ℝ] Point3) (scene : ObstacleScene) :
    (scene.mapAffine φ).vertexCount = scene.vertexCount := by
  rw [vertexCount, allVertices_mapAffine, Set.ncard_image_of_injective _ φ.injective, vertexCount]

theorem ObstacleScene.edgeCount_mapAffine (φ : Point3 ≃ᵃ[ℝ] Point3) (scene : ObstacleScene) :
    (scene.mapAffine φ).edgeCount = scene.edgeCount := by
  rw [edgeCount, allEdges_mapAffine,
    Set.ncard_image_of_injective _ (ObstacleEdge.mapAffine_injective φ), edgeCount]

theorem ObstacleScene.faceCount_mapAffine (φ : Point3 ≃ᵃ[ℝ] Point3) (scene : ObstacleScene) :
    (scene.mapAffine φ).faceCount = scene.faceCount := by
  rw [faceCount, allFaces_mapAffine,
    Set.ncard_image_of_injective _ (ObstacleTriangle.mapAffine_injective φ), faceCount]

/-- Explicit linear equivalence sending a basis `(u, v, w)` (`det3 u v w ≠ 0`) to `(e0, e1, e2)`. -/
noncomputable def linearEquivToStdBasis {u v w : Point3} (hdet : det3 u v w ≠ 0) :
    Point3 ≃ₗ[ℝ] Point3 :=
  LinearEquiv.ofLinearMap
    { toFun := fun r =>
        mkPoint3 (det3 r v w / det3 u v w) (det3 u r w / det3 u v w) (det3 u v r / det3 u v w)
      map_add' := fun x y => by
        apply point3_ext <;>
        · apply mul_left_cancel₀ hdet
          simp only [PiLp.add_apply, mkPoint3_zero, mkPoint3_one, mkPoint3_two, mul_add,
            mul_div_cancel₀ _ hdet]
          simp only [det3_eq_coords, PiLp.add_apply]; ring
      map_smul' := fun c x => by
        have hmul : ∀ a : ℝ, det3 u v w * (c * (a / det3 u v w)) = c * a := fun a => by
          rw [mul_left_comm, mul_div_cancel₀ _ hdet]
        apply point3_ext <;>
        · apply mul_left_cancel₀ hdet
          simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
            mkPoint3_zero, mkPoint3_one, mkPoint3_two, mul_div_cancel₀ _ hdet, hmul]
          simp only [det3_eq_coords, PiLp.smul_apply, smul_eq_mul]; ring }
    { toFun := fun c => c 0 • u + c 1 • v + c 2 • w
      map_add' := fun x y => by
        apply point3_ext <;>
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
      map_smul' := fun c x => by
        apply point3_ext <;>
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring }
    (LinearMap.ext fun x => by
      apply point3_ext <;>
      · apply mul_left_cancel₀ hdet
        simp only [LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
          LinearMap.id_coe, id_eq, mkPoint3_zero, mkPoint3_one, mkPoint3_two,
          mul_div_cancel₀ _ hdet]
        simp only [det3_eq_coords, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
    (LinearMap.ext fun x => by
      simp only [LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
        LinearMap.id_coe, id_eq, mkPoint3_zero, mkPoint3_one, mkPoint3_two]
      exact cramer3_eq hdet)

@[simp]
theorem linearEquivToStdBasis_symm_apply {u v w : Point3} (hdet : det3 u v w ≠ 0) (c : Point3) :
    (linearEquivToStdBasis hdet).symm c = c 0 • u + c 1 • v + c 2 • w := by
  simp [linearEquivToStdBasis]

/-- Horizontal shear `(x, y, z) ↦ (x + k * y, y, z)` as an affine equivalence preserving `z`. -/
noncomputable def horizontalShear (k : ℝ) : Point3 ≃ᵃ[ℝ] Point3 :=
  (LinearEquiv.ofLinearMap
    { toFun := fun p => mkPoint3 (p 0 + k * p 1) (p 1) (p 2)
      map_add' := fun x y => by
        apply point3_ext <;>
          simp only [PiLp.add_apply, mkPoint3_zero, mkPoint3_one, mkPoint3_two]
        ring
      map_smul' := fun c x => by
        apply point3_ext <;>
          simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
            mkPoint3_zero, mkPoint3_one, mkPoint3_two]
        ring }
    { toFun := fun p => mkPoint3 (p 0 - k * p 1) (p 1) (p 2)
      map_add' := fun x y => by
        apply point3_ext <;>
          simp only [PiLp.add_apply, mkPoint3_zero, mkPoint3_one, mkPoint3_two]
        ring
      map_smul' := fun c x => by
        apply point3_ext <;>
          simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
            mkPoint3_zero, mkPoint3_one, mkPoint3_two]
        ring }
    (LinearMap.ext fun x => by
      apply point3_ext <;>
        simp only [LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
          LinearMap.id_coe, id_eq, mkPoint3_zero, mkPoint3_one, mkPoint3_two]
      ring)
    (LinearMap.ext fun x => by
      apply point3_ext <;>
        simp only [LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
          LinearMap.id_coe, id_eq, mkPoint3_zero, mkPoint3_one, mkPoint3_two]
      ring)).toAffineEquiv

@[simp]
theorem horizontalShear_apply (k : ℝ) (p : Point3) :
    horizontalShear k p = mkPoint3 (p 0 + k * p 1) (p 1) (p 2) := by
  simp [horizontalShear]

/-- Any flat parallelogram (square or rectangle) robot in `Point3` is the image of `unitSquareBody`
under an affine equivalence (`main.tex:70, 284`). -/
@[expose] def IsParallelogramRobot (B : Set Point3) : Prop :=
  ∃ φ : Point3 ≃ᵃ[ℝ] Point3, B = φ '' unitSquareBody

/-- Any parallelepiped (cube or box) robot in `Point3` is the image of `unitCubeBody`
under an affine equivalence (`main.tex:70, 344`). -/
@[expose] def IsParallelepipedRobot (B : Set Point3) : Prop :=
  ∃ φ : Point3 ≃ᵃ[ℝ] Point3, B = φ '' unitCubeBody

end LinearDetAndAffine

section FreeSpaceComplexity

/-- A contact patch `P_O = {v | RealizesClosedContact O v}` for a generic contact specification. -/
@[expose] def contactPatch {B : ConvexPolyhedralRobot} {scene : ObstacleScene}
    (O : GenericContactSpec B scene) : Set Point3 :=
  {v | RealizesClosedContact O v}

theorem mem_contactPatch_iff {B : ConvexPolyhedralRobot} {scene : ObstacleScene}
    (O : GenericContactSpec B scene) {v : Point3} :
    v ∈ contactPatch O ↔ RealizesClosedContact O v := Iff.rfl

/-- The 1D locus `{v | RealizesClosedSinglyDeg D v}` for a singly-degenerate contact spec. -/
@[expose] def singlyDegPatch {B : ConvexPolyhedralRobot} {scene : ObstacleScene}
    (D : SinglyDegenerateSpec B scene) : Set Point3 :=
  {v | RealizesClosedSinglyDeg D v}

theorem mem_singlyDegPatch_iff {B : ConvexPolyhedralRobot} {scene : ObstacleScene}
    (D : SinglyDegenerateSpec B scene) {v : Point3} :
    v ∈ singlyDegPatch D ↔ RealizesClosedSinglyDeg D v := Iff.rfl

/-- **Vertices of the free space** `ℱ` (`main.tex:129`): free placements realizing either
(a) three distinct strict generic contact specifications, (b) a singly-degenerate and a strict
generic contact specification, or (c) a doubly-degenerate contact specification. -/
@[expose] def freeSpaceVertices (B : ConvexPolyhedralRobot) (scene : ObstacleScene) : Set Point3 :=
  TripleContactPlacements B scene ∪
  {v | IsFreePlacement B.body scene v ∧
    ∃ (D : SinglyDegenerateSpec B scene) (O : GenericContactSpec B scene),
      RealizesClosedSinglyDeg D v ∧ RealizesStrictContact O v} ∪
  {v | IsFreePlacement B.body scene v ∧
    ∃ D : DoublyDegenerateSpec B scene, RealizesDoublyDeg D v}

theorem mem_freeSpaceVertices_iff (B : ConvexPolyhedralRobot) (scene : ObstacleScene)
    {v : Point3} :
    v ∈ freeSpaceVertices B scene ↔
      v ∈ TripleContactPlacements B scene ∨
      (IsFreePlacement B.body scene v ∧
        ∃ (D : SinglyDegenerateSpec B scene) (O : GenericContactSpec B scene),
          RealizesClosedSinglyDeg D v ∧ RealizesStrictContact O v) ∨
      (IsFreePlacement B.body scene v ∧
        ∃ D : DoublyDegenerateSpec B scene, RealizesDoublyDeg D v) := by
  simp [freeSpaceVertices, or_assoc]

/-- **Edges of the free space** `ℱ` (`main.tex:127`): nonempty connected components of the
1-dimensional free contact strata (either along a singly-degenerate patch `singlyDegPatch D` or
along a strict double generic contact intersection `O₁ ≠ O₂`) after removing `freeSpaceVertices`. -/
@[expose] def freeSpaceEdges (B : ConvexPolyhedralRobot) (scene : ObstacleScene) :
    Set (Set Point3) :=
  {E | E.Nonempty ∧
    ((∃ D : SinglyDegenerateSpec B scene,
      ∃ x ∈ (freeSpace B.body scene ∩ singlyDegPatch D) \ freeSpaceVertices B scene,
        E = connectedComponentIn
          ((freeSpace B.body scene ∩ singlyDegPatch D) \ freeSpaceVertices B scene) x) ∨
     (∃ (O₁ O₂ : GenericContactSpec B scene), O₁ ≠ O₂ ∧
      ∃ x ∈ (freeSpace B.body scene ∩
          {v | RealizesStrictContact O₁ v ∧ RealizesStrictContact O₂ v}) \
          freeSpaceVertices B scene,
        E = connectedComponentIn
          ((freeSpace B.body scene ∩
            {v | RealizesStrictContact O₁ v ∧ RealizesStrictContact O₂ v}) \
            freeSpaceVertices B scene) x))}

/-- **Faces of the free space** `ℱ` (`main.tex:125`): nonempty connected components of the
2-dimensional free contact strata on each generic contact patch `contactPatch O` after removing
all double-contact and degenerate boundary curves. -/
@[expose] def freeSpaceFaces (B : ConvexPolyhedralRobot) (scene : ObstacleScene) :
    Set (Set Point3) :=
  {F | F.Nonempty ∧
    ∃ O : GenericContactSpec B scene,
      let S := (freeSpace B.body scene ∩ {v | RealizesStrictContact O v}) \
        ((⋃ (O' : GenericContactSpec B scene) (_ : O' ≠ O), contactPatch O') ∪
         (⋃ D : SinglyDegenerateSpec B scene, singlyDegPatch D))
      ∃ x ∈ S, F = connectedComponentIn S x}

/-- Total **combinatorial complexity** of the free space `ℱ`: total number of vertices, edges,
and faces in the boundary of `ℱ` (`main.tex:51`). -/
@[expose] noncomputable def freeSpaceComplexity (B : ConvexPolyhedralRobot)
    (scene : ObstacleScene) : ℕ :=
  (freeSpaceVertices B scene).ncard +
  (freeSpaceEdges B scene).ncard +
  (freeSpaceFaces B scene).ncard

theorem freeSpaceComplexity_eq_add (B : ConvexPolyhedralRobot) (scene : ObstacleScene) :
    freeSpaceComplexity B scene =
      (freeSpaceVertices B scene).ncard +
      (freeSpaceEdges B scene).ncard +
      (freeSpaceFaces B scene).ncard := rfl

/-- Counting the finite sets of generic, singly-degenerate, and doubly-degenerate contact
specifications in terms of robot complexity and scene feature counts. -/
theorem finite_genericContactSpec (B : ConvexPolyhedralRobot) (scene : ObstacleScene) :
    (Set.univ : Set (GenericContactSpec B scene)).Finite := by
  classical
  let hV := scene.finite_allVertices
  let hE := scene.finite_allEdges
  let hF := scene.finite_allFaces
  let S : Set (GenericContactSpec B scene) :=
    (⋃ p ∈ (B.vertices : Set Point3), ⋃ T ∈ scene.allFaces,
      {O : GenericContactSpec B scene |
        ∃ (hp : p ∈ B.vertices) (hT : T ∈ scene.allFaces), O = .vertex p hp T hT}) ∪
    (⋃ eB ∈ (B.edges : Set RobotEdge), ⋃ eC ∈ scene.allEdges,
      {O : GenericContactSpec B scene |
        ∃ (heB : eB ∈ B.edges) (heC : eC ∈ scene.allEdges), O = .edge eB heB eC heC}) ∪
    (⋃ F ∈ (B.faces : Set RobotFace), ⋃ q ∈ scene.allVertices,
      {O : GenericContactSpec B scene |
        ∃ (hF : F ∈ B.faces) (hq : q ∈ scene.allVertices), O = .face F hF q hq})
  have hSfin : S.Finite := by
    refine ((B.vertices.finite_toSet.biUnion fun p _ => hF.biUnion fun T _ => ?_).union
      (B.edges.finite_toSet.biUnion fun eB _ => hE.biUnion fun eC _ => ?_)).union
      (B.faces.finite_toSet.biUnion fun F _ => hV.biUnion fun q _ => ?_)
    · exact Set.Subsingleton.finite fun _ ⟨_, _, h1⟩ _ ⟨_, _, h2⟩ => h1.trans h2.symm
    · exact Set.Subsingleton.finite fun _ ⟨_, _, h1⟩ _ ⟨_, _, h2⟩ => h1.trans h2.symm
    · exact Set.Subsingleton.finite fun _ ⟨_, _, h1⟩ _ ⟨_, _, h2⟩ => h1.trans h2.symm
  refine hSfin.subset fun O _ => ?_
  cases O with
  | vertex p hp T hT =>
      exact Or.inl (Or.inl (Set.mem_biUnion hp (Set.mem_biUnion hT ⟨hp, hT, rfl⟩)))
  | edge eB heB eC heC =>
      exact Or.inl (Or.inr (Set.mem_biUnion heB (Set.mem_biUnion heC ⟨heB, heC, rfl⟩)))
  | face F hF q hq =>
      exact Or.inr (Set.mem_biUnion hF (Set.mem_biUnion hq ⟨hF, hq, rfl⟩))

theorem card_genericContactSpec_le (B : ConvexPolyhedralRobot) (scene : ObstacleScene) :
    (Set.univ : Set (GenericContactSpec B scene)).ncard ≤
      B.vertices.card * scene.faceCount +
      B.edges.card * scene.edgeCount +
      B.faces.card * scene.vertexCount := by
  classical
  let hV := scene.finite_allVertices
  let hE := scene.finite_allEdges
  let hF := scene.finite_allFaces
  let hG := finite_genericContactSpec B scene
  rw [Set.ncard_eq_toFinset_card _ hG]
  let fV : (Point3 × ObstacleTriangle) → Option (GenericContactSpec B scene) := fun x =>
    if h : x.1 ∈ B.vertices ∧ x.2 ∈ scene.allFaces then some (.vertex x.1 h.1 x.2 h.2) else none
  let fE : (RobotEdge × ObstacleEdge) → Option (GenericContactSpec B scene) := fun x =>
    if h : x.1 ∈ B.edges ∧ x.2 ∈ scene.allEdges then some (.edge x.1 h.1 x.2 h.2) else none
  let fF : (RobotFace × Point3) → Option (GenericContactSpec B scene) := fun x =>
    if h : x.1 ∈ B.faces ∧ x.2 ∈ scene.allVertices then some (.face x.1 h.1 x.2 h.2) else none
  let imgV := (B.vertices ×ˢ hF.toFinset).image fV
  let imgE := (B.edges ×ˢ hE.toFinset).image fE
  let imgF := (B.faces ×ˢ hV.toFinset).image fF
  have hsub : hG.toFinset.image some ⊆ imgV ∪ imgE ∪ imgF := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨O, _, rfl⟩
    cases O with
    | vertex p hp T hT =>
        refine Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨(p, T), Finset.mem_product.mpr ⟨hp, hF.mem_toFinset.mpr hT⟩, ?_⟩))
        simp [fV, hp, hT]
    | edge eB heB eC heC =>
        refine Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(eB, eC),
            Finset.mem_product.mpr ⟨heB, hE.mem_toFinset.mpr heC⟩, ?_⟩))
        simp [fE, heB, heC]
    | face F hF' q hq =>
        refine Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(F, q), Finset.mem_product.mpr ⟨hF', hV.mem_toFinset.mpr hq⟩, ?_⟩)
        simp [fF, hF', hq]
  have hcard_eq : hG.toFinset.card = (hG.toFinset.image some).card :=
    (Finset.card_image_of_injective _ (Option.some_injective _)).symm
  rw [hcard_eq]
  have h1 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hV' : imgV.card ≤ B.vertices.card * scene.faceCount := by
    rw [ObstacleScene.faceCount_eq_ncard, Set.ncard_eq_toFinset_card _ hF]
    exact Finset.card_image_le.trans (by rw [Finset.card_product])
  have hE' : imgE.card ≤ B.edges.card * scene.edgeCount := by
    rw [ObstacleScene.edgeCount_eq_ncard, Set.ncard_eq_toFinset_card _ hE]
    exact Finset.card_image_le.trans (by rw [Finset.card_product])
  have hF' : imgF.card ≤ B.faces.card * scene.vertexCount := by
    rw [ObstacleScene.vertexCount_eq_ncard, Set.ncard_eq_toFinset_card _ hV]
    exact Finset.card_image_le.trans (by rw [Finset.card_product])
  omega

/-- Bounding degenerate vertices of the free space (`main.tex:136`): doubly-degenerate vertices
number at most `|V(B)| * |V(scene)| = O(n)`, and singly-degenerate + generic vertices number at
most `(|V(B)| * |E(scene)| + |E(B)| * |V(scene)|) * |Generic| = O(n²)`. -/
theorem card_freeSpaceVertices_le (B : ConvexPolyhedralRobot) (scene : ObstacleScene)
    (hgp : InGeneralPosition B scene)
    (htriple_fin : (TripleContactPlacements B scene).Finite) :
    (freeSpaceVertices B scene).Finite ∧
    (freeSpaceVertices B scene).ncard ≤
      (TripleContactPlacements B scene).ncard +
      (B.vertices.card * scene.edgeCount + B.edges.card * scene.vertexCount) *
        (B.vertices.card * scene.faceCount + B.edges.card * scene.edgeCount +
          B.faces.card * scene.vertexCount) +
      B.vertices.card * scene.vertexCount := by
  classical
  let hV := scene.finite_allVertices
  let hE := scene.finite_allEdges
  let hG := finite_genericContactSpec B scene
  -- Bound singly-degenerate specs.
  let fVE : (Point3 × ObstacleEdge) → Option (SinglyDegenerateSpec B scene) := fun x =>
    if h : x.1 ∈ B.vertices ∧ x.2 ∈ scene.allEdges then some (.vertexEdge x.1 h.1 x.2 h.2) else none
  let fEV : (RobotEdge × Point3) → Option (SinglyDegenerateSpec B scene) := fun x =>
    if h : x.1 ∈ B.edges ∧ x.2 ∈ scene.allVertices then some (.edgeVertex x.1 h.1 x.2 h.2) else none
  let S_sing_opt : Finset (Option (SinglyDegenerateSpec B scene)) :=
    (B.vertices ×ˢ hE.toFinset).image fVE ∪ (B.edges ×ˢ hV.toFinset).image fEV
  let S_sing : Finset (SinglyDegenerateSpec B scene) := S_sing_opt.biUnion Option.toFinset
  have hS_sing_all : ∀ D : SinglyDegenerateSpec B scene, D ∈ S_sing := by
    intro D
    rw [Finset.mem_biUnion]
    refine ⟨some D, ?_, by simp⟩
    cases D with
    | vertexEdge p hp eC heC =>
        refine Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨(p, eC), Finset.mem_product.mpr ⟨hp, hE.mem_toFinset.mpr heC⟩, by simp [fVE, hp, heC]⟩)
    | edgeVertex eB heB q hq =>
        refine Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(eB, q), Finset.mem_product.mpr ⟨heB, hV.mem_toFinset.mpr hq⟩, by simp [fEV, heB, hq]⟩)
  have hS_sing_card : S_sing.card ≤
      B.vertices.card * scene.edgeCount + B.edges.card * scene.vertexCount := by
    have h1 : S_sing.card ≤ S_sing_opt.card := by
      calc S_sing.card
          ≤ ∑ o ∈ S_sing_opt, o.toFinset.card := Finset.card_biUnion_le
        _ ≤ ∑ _o ∈ S_sing_opt, 1 := Finset.sum_le_sum fun o _ => by cases o <;> simp
        _ = S_sing_opt.card := by simp
    have h2 : S_sing_opt.card ≤
        B.vertices.card * scene.edgeCount + B.edges.card * scene.vertexCount := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
      · rw [ObstacleScene.edgeCount_eq_ncard, Set.ncard_eq_toFinset_card _ hE]
        exact Finset.card_image_le.trans (by rw [Finset.card_product])
      · rw [ObstacleScene.vertexCount_eq_ncard, Set.ncard_eq_toFinset_card _ hV]
        exact Finset.card_image_le.trans (by rw [Finset.card_product])
    exact h1.trans h2
  -- Bound singly-degenerate + generic placements.
  let SingSet : Set Point3 :=
    {v | IsFreePlacement B.body scene v ∧
      ∃ (D : SinglyDegenerateSpec B scene) (O : GenericContactSpec B scene),
        RealizesClosedSinglyDeg D v ∧ RealizesStrictContact O v}
  let P : Finset (SinglyDegenerateSpec B scene × GenericContactSpec B scene) :=
    S_sing ×ˢ hG.toFinset
  have hSing_sub : SingSet ⊆
      ⋃ p ∈ (P : Set (SinglyDegenerateSpec B scene × GenericContactSpec B scene)),
        {v : Point3 | IsFreePlacement B.body scene v ∧
          RealizesClosedSinglyDeg p.1 v ∧ RealizesStrictContact p.2 v} := by
    rintro v ⟨hfree, D, O, hD, hO⟩
    exact Set.mem_iUnion₂.mpr ⟨(D, O),
      Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hS_sing_all D, hG.mem_toFinset.mpr trivial⟩),
      hfree, hD, hO⟩
  have hSing_fin : SingSet.Finite := by
    refine Set.Finite.subset ?_ hSing_sub
    exact P.finite_toSet.biUnion fun p _ => (hgp.singly_deg_generic_unique p.1 p.2).finite
  have hSing_card : SingSet.ncard ≤ S_sing.card * hG.toFinset.card := by
    have hfinU : (⋃ p ∈ (P : Set (SinglyDegenerateSpec B scene × GenericContactSpec B scene)),
        {v : Point3 | IsFreePlacement B.body scene v ∧
          RealizesClosedSinglyDeg p.1 v ∧ RealizesStrictContact p.2 v}).Finite :=
      P.finite_toSet.biUnion fun p _ => (hgp.singly_deg_generic_unique p.1 p.2).finite
    have h1 := Set.ncard_le_ncard hSing_sub hfinU
    have h2 : (⋃ p ∈ (P : Set (SinglyDegenerateSpec B scene × GenericContactSpec B scene)),
        {v : Point3 | IsFreePlacement B.body scene v ∧
          RealizesClosedSinglyDeg p.1 v ∧ RealizesStrictContact p.2 v}).ncard ≤
        P.card := by
      -- Map each element to one witnessing pair in `P`.
      rw [Set.ncard_eq_toFinset_card _ hfinU]
      have hw : ∀ v ∈ hfinU.toFinset, ∃ p ∈ P,
          IsFreePlacement B.body scene v ∧
          RealizesClosedSinglyDeg p.1 v ∧ RealizesStrictContact p.2 v := by
        intro v hv
        rcases Set.mem_iUnion₂.mp (hfinU.mem_toFinset.mp hv) with ⟨p, hp, hrel⟩
        exact ⟨p, hp, hrel⟩
      by_cases hPne : P.Nonempty
      · rcases hPne with ⟨p₀, _⟩
        let pick : Point3 → SinglyDegenerateSpec B scene × GenericContactSpec B scene := fun v =>
          if hv : v ∈ hfinU.toFinset then (hw v hv).choose else p₀
        refine Finset.card_le_card_of_injOn pick ?_ ?_
        · intro v hv
          have hv' : v ∈ hfinU.toFinset := Finset.mem_coe.mp hv
          dsimp only [pick]
          split_ifs
          exact Finset.mem_coe.mpr (hw v hv').choose_spec.1
        · intro v₁ hv₁ v₂ hv₂ heq
          have hv₁' : v₁ ∈ hfinU.toFinset := Finset.mem_coe.mp hv₁
          have hv₂' : v₂ ∈ hfinU.toFinset := Finset.mem_coe.mp hv₂
          have h1' := (hw v₁ hv₁').choose_spec.2
          have h2' := (hw v₂ hv₂').choose_spec.2
          have hpeq : (hw v₁ hv₁').choose = (hw v₂ hv₂').choose := by
            dsimp only [pick] at heq
            split_ifs at heq
            exact heq
          rw [← hpeq] at h2'
          exact hgp.singly_deg_generic_unique _ _ h1' h2'
      · have hemp : hfinU.toFinset = ∅ := by
          ext x
          simp only [Finset.notMem_empty, iff_false]
          intro hx
          rcases hw x hx with ⟨p, hp, _⟩
          exact hPne ⟨p, hp⟩
        simp [hemp]
    exact h1.trans (h2.trans (by rw [Finset.card_product]))
  -- Bound doubly-degenerate placements.
  let DoubSet : Set Point3 :=
    {v | IsFreePlacement B.body scene v ∧
      ∃ D : DoublyDegenerateSpec B scene, RealizesDoublyDeg D v}
  let DoubImg : Finset Point3 := (B.vertices ×ˢ hV.toFinset).image fun x => x.2 - x.1
  have hDoub_sub : DoubSet ⊆ (DoubImg : Set Point3) := by
    rintro v ⟨_, D, hD⟩
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨(D.p, D.q), Finset.mem_product.mpr ⟨D.hp, hV.mem_toFinset.mpr D.hq⟩, ?_⟩)
    have hEq : D.p + v = D.q := hD
    change D.q - D.p = v
    rw [← hEq]; abel
  have hDoub_fin : DoubSet.Finite := DoubImg.finite_toSet.subset hDoub_sub
  have hDoub_card : DoubSet.ncard ≤ B.vertices.card * scene.vertexCount := by
    have h1 := Set.ncard_le_ncard hDoub_sub DoubImg.finite_toSet
    rw [Set.ncard_coe_finset] at h1
    rw [ObstacleScene.vertexCount_eq_ncard, Set.ncard_eq_toFinset_card _ hV]
    exact h1.trans (Finset.card_image_le.trans (by rw [Finset.card_product]))
  -- Combine all three strata.
  have hVfin : (freeSpaceVertices B scene).Finite :=
    (htriple_fin.union hSing_fin).union hDoub_fin
  refine ⟨hVfin, ?_⟩
  have hGcard : hG.toFinset.card ≤
      B.vertices.card * scene.faceCount + B.edges.card * scene.edgeCount +
        B.faces.card * scene.vertexCount := by
    rw [← Set.ncard_eq_toFinset_card _ hG]
    exact card_genericContactSpec_le B scene
  have hmul : S_sing.card * hG.toFinset.card ≤
      (B.vertices.card * scene.edgeCount + B.edges.card * scene.vertexCount) *
        (B.vertices.card * scene.faceCount + B.edges.card * scene.edgeCount +
          B.faces.card * scene.vertexCount) :=
    Nat.mul_le_mul hS_sing_card hGcard
  have hu1 := Set.ncard_union_le (TripleContactPlacements B scene ∪ SingSet) DoubSet
  have hu2 := Set.ncard_union_le (TripleContactPlacements B scene) SingSet
  change (TripleContactPlacements B scene ∪ SingSet ∪ DoubSet).ncard ≤ _
  omega

end FreeSpaceComplexity

end Papers.arxiv_2510_22386
