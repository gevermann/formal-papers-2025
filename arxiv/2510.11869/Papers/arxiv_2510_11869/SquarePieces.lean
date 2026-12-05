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

public import Papers.arxiv_2510_11869.PolygonalVertices

/-!
# The Square Table and Its 16 Outer Length Billiard Pieces

This module formalizes the standard square $Q = [-1, 1]^2$, its $90^\circ$ counterclockwise
rotational symmetry `rot90`, and the 16-piece outer length billiard decomposition
`squarePieceDomain` from Section 5.2 (`fourth_polygons.tex:1144-1189`) of Lael Edwards-Costa,
*Outer length billiards on polygons* (`arXiv:2510.11869v1`), proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2510_11869

open Affine EuclideanGeometry Set
open scoped Affine EuclideanGeometry Pointwise Real RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "areaForm" => stdPlaneOrientation.areaForm

private lemma inner_fin2 (u v : Plane) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring
private lemma norm_sq_fin2 (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin2]; ring
private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp
private lemma unit_smul_sub_norm {a b : Plane} (hab : a ≠ b) : ‖(dist a b)⁻¹ • (b - a)‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr dist_nonneg), dist_comm a b, dist_eq_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab.symm))]
private lemma dist_fin2_eq (x p : Plane) :
    dist x p = √((p 0 - x 0) ^ 2 + (p 1 - x 1) ^ 2) := by
  rw [dist_comm, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sq_fin2, PiLp.sub_apply,
    PiLp.sub_apply]

/-! ### Section 1: The Standard Square `stdSquare` -/

section StdSquare

/-- The standard square $Q = [-1, 1]^2$ with vertices `v₀ = (1, 1)`, `v₁ = (-1, 1)`,
`v₂ = (-1, -1)`, `v₃ = (1, -1)` ordered counterclockwise in quadrants `1, 2, 3, 4`. -/
noncomputable def stdSquare : Polygon Plane 4 :=
  ⟨![!₂[1, 1], !₂[-1, 1], !₂[-1, -1], !₂[1, -1]]⟩
/-- Definitional expansion of `stdSquare`. -/
theorem stdSquare_def : stdSquare = ⟨![!₂[1, 1], !₂[-1, 1], !₂[-1, -1], !₂[1, -1]]⟩ := by rfl
/-- Vertex `0` of `stdSquare` is `(1, 1)`. -/
@[simp] theorem stdSquare_zero : stdSquare 0 = !₂[1, 1] := by rfl
/-- Vertex `1` of `stdSquare` is `(-1, 1)`. -/
@[simp] theorem stdSquare_one : stdSquare 1 = !₂[-1, 1] := by rfl
/-- Vertex `2` of `stdSquare` is `(-1, -1)`. -/
@[simp] theorem stdSquare_two : stdSquare 2 = !₂[-1, -1] := by rfl
/-- Vertex `3` of `stdSquare` is `(1, -1)`. -/
@[simp] theorem stdSquare_three : stdSquare 3 = !₂[1, -1] := by rfl

/-- `stdSquare` is strictly positively convex with respect to `stdPlaneOrientation`. -/
theorem isStrictlyPosConvex_stdSquare : stdSquare.IsStrictlyPosConvex stdPlaneOrientation := by
  refine ⟨by decide, fun i k hki hkr ↦ ?_⟩
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub,
    stdPlaneOrientation_areaForm_apply]
  fin_cases i <;> fin_cases k <;>
    simp_all only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, finRotate_apply,
      Fin.reduceAdd, ne_eq, not_true_eq_false, stdSquare_zero, stdSquare_one, stdSquare_two,
      stdSquare_three, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num

/-- Convex hull of `stdSquare` equals the closed unit square `[-1, 1]^2`. -/
theorem hull_stdSquare : stdSquare.hull ℝ = {z : Plane | |z 0| ≤ 1 ∧ |z 1| ≤ 1} := by
  refine Subset.antisymm ?_ ?_
  · rw [Polygon.hull_def]
    refine convexHull_min (by rintro _ ⟨i, rfl⟩; fin_cases i <;> simp)
      fun x hx y hy a b ha hb hab ↦ ⟨?_, ?_⟩ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · calc |a * x 0 + b * y 0| ≤ |a * x 0| + |b * y 0| := abs_add_le _ _
        _ = a * |x 0| + b * |y 0| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := by nlinarith [hx.1, hy.1]
        _ = 1 := by linarith
    · calc |a * x 1 + b * y 1| ≤ |a * x 1| + |b * y 1| := abs_add_le _ _
        _ = a * |x 1| + b * |y 1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := by nlinarith [hx.2, hy.2]
        _ = 1 := by linarith
  · intro z ⟨hz0, hz1⟩
    have hα0 : 0 ≤ (1 + z 0) / 2 := by linarith [(abs_le.mp hz0).1]
    have hα1 : 0 ≤ (1 - z 0) / 2 := by linarith [(abs_le.mp hz0).2]
    have hβ0 : 0 ≤ (1 + z 1) / 2 := by linarith [(abs_le.mp hz1).1]
    have hβ1 : 0 ≤ (1 - z 1) / 2 := by linarith [(abs_le.mp hz1).2]
    have htop : !₂[z 0, (1 : ℝ)] ∈ stdSquare.hull ℝ := by
      convert (stdSquare.convex_hull ℝ) (stdSquare.apply_mem_hull ℝ 0)
        (stdSquare.apply_mem_hull ℝ 1) hα0 hα1 (by ring) using 1
      ext i; fin_cases i <;> simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
    have hbot : !₂[z 0, (-1 : ℝ)] ∈ stdSquare.hull ℝ := by
      convert (stdSquare.convex_hull ℝ) (stdSquare.apply_mem_hull ℝ 3)
        (stdSquare.apply_mem_hull ℝ 2) hα0 hα1 (by ring) using 1
      ext i; fin_cases i <;> simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
    convert (stdSquare.convex_hull ℝ) htop hbot hβ0 hβ1 (by ring) using 1
    ext i; fin_cases i <;> simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

/-- Membership characterization for `stdSquare.hull ℝ`. -/
theorem mem_hull_stdSquare_iff {z : Plane} : z ∈ stdSquare.hull ℝ ↔ |z 0| ≤ 1 ∧ |z 1| ≤ 1 := by
  rw [hull_stdSquare, mem_ofPred_eq]
/-- The origin `(0 : Plane)` lies in the interior of `stdSquare.hull ℝ`. -/
theorem zero_mem_interior_stdSquare_hull : (0 : Plane) ∈ interior (stdSquare.hull ℝ) := by
  refine mem_interior.mpr ⟨Metric.ball 0 1, fun z hz ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self one_pos⟩
  rw [Metric.mem_ball, dist_zero_right] at hz; rw [mem_hull_stdSquare_iff]
  exact ⟨(Real.norm_eq_abs (z 0) ▸ PiLp.norm_apply_le z 0).trans hz.le,
    (Real.norm_eq_abs (z 1) ▸ PiLp.norm_apply_le z 1).trans hz.le⟩
/-- The diameter of `stdSquare.hull ℝ` is `2 * √2`. -/
theorem diam_stdSquare_hull : Metric.diam (stdSquare.hull ℝ) = 2 * √2 := by
  refine le_antisymm (Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_) ?_
  · rw [mem_hull_stdSquare_iff] at hx hy
    exact (sq_le_sq₀ dist_nonneg (by positivity)).mp (by
      rw [dist_eq_norm, norm_sq_fin2, mul_pow, Real.sq_sqrt (by positivity),
        PiLp.sub_apply, PiLp.sub_apply]
      nlinarith [abs_le.mp hx.1, abs_le.mp hx.2, abs_le.mp hy.1, abs_le.mp hy.2])
  · have hd : dist (stdSquare 0) (stdSquare 2) = 2 * √2 :=
      (sq_eq_sq₀ dist_nonneg (by positivity)).mp (by
        rw [dist_eq_norm, norm_sq_fin2, mul_pow, Real.sq_sqrt (by positivity)]; simp; norm_num)
    exact hd ▸ Metric.dist_le_diam_of_mem stdSquare.isBounded_hull
      (stdSquare.apply_mem_hull ℝ 0) (stdSquare.apply_mem_hull ℝ 2)

end StdSquare

/-! ### Section 2: 90-Degree Counterclockwise Rotation Symmetry `rot90` -/

section Rot90

/-- Counterclockwise $90^\circ$ rotation `(x, y) ↦ (-y, x)` as a linear isometry equivalence of
`Plane`. -/
noncomputable def rot90 : Plane ≃ₗᵢ[ℝ] Plane where
  toFun u := !₂[-u 1, u 0]
  invFun u := !₂[u 1, -u 0]
  left_inv u := by ext i; fin_cases i <;> simp
  right_inv u := by ext i; fin_cases i <;> simp
  map_add' u v := by ext i; fin_cases i <;> simp; ring
  map_smul' c u := by ext i; fin_cases i <;> simp [mul_neg]
  norm_map' u := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [norm_sq_fin2, norm_sq_fin2]; simp; ring)

/-- Coordinate evaluation of `rot90`. -/
theorem rot90_apply (u : Plane) : rot90 u = !₂[-u 1, u 0] := by rfl
/-- Coordinate evaluation of `rot90.symm`. -/
theorem rot90_symm_apply (u : Plane) : rot90.symm u = !₂[u 1, -u 0] := by rfl
/-- First coordinate of `rot90 u`. -/
@[simp] theorem rot90_apply_zero (u : Plane) : rot90 u 0 = -u 1 := by rfl
/-- Second coordinate of `rot90 u`. -/
@[simp] theorem rot90_apply_one (u : Plane) : rot90 u 1 = u 0 := by rfl
/-- First coordinate of `rot90.symm u`. -/
@[simp] theorem rot90_symm_apply_zero (u : Plane) : rot90.symm u 0 = u 1 := by rfl
/-- Second coordinate of `rot90.symm u`. -/
@[simp] theorem rot90_symm_apply_one (u : Plane) : rot90.symm u 1 = -u 0 := by rfl

/-- `rot90` preserves `stdPlaneOrientation.areaForm`. -/
theorem areaForm_rot90 (u v : Plane) : areaForm (rot90 u) (rot90 v) = areaForm u v := by
  rw [stdPlaneOrientation_areaForm_apply, stdPlaneOrientation_areaForm_apply,
    rot90_apply_zero, rot90_apply_one, rot90_apply_zero, rot90_apply_one]; ring
/-- `rot90` cyclically advances the vertices of `stdSquare`. -/
theorem stdSquare_add_one (i : Fin 4) : stdSquare (i + 1) = rot90 (stdSquare i) := by
  fin_cases i <;> ext m <;> fin_cases m <;> simp [rot90_apply]
/-- `rot90` commutes with `finRotate 4` on `stdSquare`. -/
theorem stdSquare_finRotate (i : Fin 4) : stdSquare (finRotate 4 i) = rot90 (stdSquare i) := by
  simpa [finRotate_apply] using stdSquare_add_one i
/-- `rot90` preserves membership in `stdSquare.hull ℝ`. -/
@[simp] theorem rot90_mem_stdSquare_hull_iff {x : Plane} :
    rot90 x ∈ stdSquare.hull ℝ ↔ x ∈ stdSquare.hull ℝ := by
  simp only [mem_hull_stdSquare_iff, rot90_apply_zero, rot90_apply_one, abs_neg, and_comm]
/-- `rot90.symm` preserves membership in `stdSquare.hull ℝ`. -/
@[simp] theorem rot90_symm_mem_stdSquare_hull_iff {x : Plane} :
    rot90.symm x ∈ stdSquare.hull ℝ ↔ x ∈ stdSquare.hull ℝ := by
  simp only [mem_hull_stdSquare_iff, rot90_symm_apply_zero, rot90_symm_apply_one, abs_neg,
    and_comm]
/-- `stdSquare.hull ℝ` is invariant under `rot90`. -/
theorem rot90_image_stdSquare_hull : rot90 '' stdSquare.hull ℝ = stdSquare.hull ℝ := by
  ext y; exact ⟨by rintro ⟨x, hx, rfl⟩; exact rot90_mem_stdSquare_hull_iff.mpr hx,
    fun hy ↦ ⟨rot90.symm y, rot90_symm_mem_stdSquare_hull_iff.mpr hy, rot90.apply_symm_apply y⟩⟩

private lemma sbtw_rot90_iff {a b c : Plane} :
    Sbtw ℝ (rot90 a) (rot90 b) (rot90 c) ↔ Sbtw ℝ a b c := by
  rw [sbtw_iff_mem_image_Ioo_and_ne, sbtw_iff_mem_image_Ioo_and_ne]
  refine and_congr ⟨?_, ?_⟩ rot90.injective.ne_iff
  · rintro ⟨θ, hθ, hm⟩; refine ⟨θ, hθ, rot90.injective ?_⟩
    rw [← hm, AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module', map_add,
      map_smul, map_sub]
  · rintro ⟨θ, hθ, hm⟩; refine ⟨θ, hθ, ?_⟩
    rw [AffineMap.lineMap_apply_module'] at hm ⊢; rw [← map_sub, ← map_smul, ← map_add, hm]

private lemma liesOnClockwiseBoundaryExtension_rot90_iff {K : Set Plane} (hK : rot90 '' K = K)
    {x : Plane} :
    LiesOnClockwiseBoundaryExtension K (rot90 x) ↔ LiesOnClockwiseBoundaryExtension K x := by
  have hfr : rot90 '' frontier K = frontier K := by
    have h1 := rot90.toHomeomorph.image_frontier K
    change rot90 '' frontier K = frontier (rot90 '' K) at h1; rw [h1, hK]
  have hmem_fr (p : Plane) : rot90 p ∈ frontier K ↔ p ∈ frontier K :=
    ⟨fun hp ↦ by obtain ⟨q, hq, hqp⟩ := hfr.symm ▸ hp; exact rot90.injective hqp ▸ hq,
      fun hp ↦ hfr ▸ ⟨p, hp, rfl⟩⟩
  have hmem_K (p : Plane) : rot90 p ∈ K ↔ p ∈ K :=
    ⟨fun hp ↦ by obtain ⟨q, hq, hqp⟩ := hK.symm ▸ hp; exact rot90.injective hqp ▸ hq,
      fun hp ↦ hK ▸ ⟨p, hp, rfl⟩⟩
  have hseg (a b : Plane) :
      segment ℝ (rot90 a) (rot90 b) ⊆ frontier K ↔ segment ℝ a b ⊆ frontier K := by
    have himg : rot90 '' segment ℝ a b = segment ℝ (rot90 a) (rot90 b) := by
      simpa using image_segment ℝ rot90.toLinearEquiv.toAffineMap a b
    rw [← himg]; exact ⟨fun h z hz ↦ (hmem_fr z).mp (h ⟨z, hz, rfl⟩),
      fun h _ ⟨z, hz, hw⟩ ↦ hw ▸ (hmem_fr z).mpr (h hz)⟩
  rw [liesOnClockwiseBoundaryExtension_iff, liesOnClockwiseBoundaryExtension_iff]
  constructor
  · rintro ⟨a, ha, b, hb, hs, hor, hsbtw⟩
    refine ⟨rot90.symm a, (hmem_fr _).mp (by simpa), rot90.symm b, (hmem_fr _).mp (by simpa),
      (hseg _ _).mp (by simpa), fun z hz ↦ ?_, sbtw_rot90_iff.mp (by simpa)⟩
    have h1 := hor (rot90 z) ((hmem_K z).mpr hz)
    rw [← areaForm_rot90, show rot90 (rot90.symm b - rot90.symm a) = b - a by
        rw [map_sub, rot90.apply_symm_apply, rot90.apply_symm_apply],
      show rot90 (z - rot90.symm a) = rot90 z - a by rw [map_sub, rot90.apply_symm_apply]]
    exact h1
  · rintro ⟨a, ha, b, hb, hs, hor, hsbtw⟩
    refine ⟨rot90 a, (hmem_fr a).mpr ha, rot90 b, (hmem_fr b).mpr hb, (hseg a b).mpr hs,
      fun z hz ↦ ?_, sbtw_rot90_iff.mpr hsbtw⟩
    have h1 := hor (rot90.symm z) ((hmem_K (rot90.symm z)).mp (by simpa))
    rwa [← areaForm_rot90, map_sub, show rot90 (rot90.symm z - a) = z - rot90 a by
      rw [map_sub, rot90.apply_symm_apply]] at h1

private lemma collinear_insert_rot90_iff {K : Set Plane} (hK : rot90 '' K = K) {x : Plane} :
    Collinear ℝ (insert (rot90 x) K) ↔ Collinear ℝ (insert x K) := by
  have himg : insert (rot90 x) K = rot90 '' insert x K := by rw [image_insert_eq, hK]
  rw [himg, collinear_iff_exists_forall_eq_smul_vadd, collinear_iff_exists_forall_eq_smul_vadd]
  constructor
  · rintro ⟨p₀, v, hp⟩; refine ⟨rot90.symm p₀, rot90.symm v, fun p hp_mem ↦ ?_⟩
    obtain ⟨r, hr⟩ := hp (rot90 p) ⟨p, hp_mem, rfl⟩
    exact ⟨r, rot90.injective (by simpa [vadd_eq_add] using hr)⟩
  · rintro ⟨p₀, v, hp⟩; refine ⟨rot90 p₀, rot90 v, ?_⟩
    rintro _ ⟨p, hp_mem, rfl⟩; obtain ⟨r, rfl⟩ := hp p hp_mem; exact ⟨r, by simp [vadd_eq_add]⟩

/-- `IsOneStepNonsingular (stdSquare.hull ℝ)` is `rot90`-invariant. -/
theorem isOneStepNonsingular_rot90_iff {x : Plane} :
    IsOneStepNonsingular (stdSquare.hull ℝ) (rot90 x) ↔
      IsOneStepNonsingular (stdSquare.hull ℝ) x := by
  rw [isOneStepNonsingular_iff, isOneStepNonsingular_iff, rot90_mem_stdSquare_hull_iff,
    collinear_insert_rot90_iff rot90_image_stdSquare_hull,
    liesOnClockwiseBoundaryExtension_rot90_iff rot90_image_stdSquare_hull]

private theorem rightSupportLine_rot90 {x : Plane} (hx : x ∉ stdSquare.hull ℝ) :
    rightSupportLine (stdSquare.hull ℝ) (rot90 x) =
      (rightSupportLine (stdSquare.hull ℝ) x).map rot90.toLinearEquiv.toAffineMap := by
  have hx' : rot90 x ∉ stdSquare.hull ℝ := by simpa using hx
  refine ((eq_rightSupportLine_iff stdSquare.isCompact_hull (stdSquare.convex_hull ℝ)
    (hull_nonempty isStrictlyPosConvex_stdSquare) hx').mpr ?_).symm
  obtain ⟨hfr, hxℓ, ⟨q₀, hq₀K, hq₀ℓ⟩, hr⟩ := isRightSupportLineThrough_iff.mp
    (rightSupportLine_spec stdSquare.isCompact_hull (stdSquare.convex_hull ℝ)
      (hull_nonempty isStrictlyPosConvex_stdSquare) hx)
  refine isRightSupportLineThrough_iff.mpr ⟨?_, AffineSubspace.mem_map_of_mem _ hxℓ,
    ⟨rot90 q₀, rot90_mem_stdSquare_hull_iff.mpr hq₀K, AffineSubspace.mem_map_of_mem _ hq₀ℓ⟩, ?_⟩
  · rw [AffineSubspace.map_direction]
    exact (Submodule.equivMapOfInjective _ rot90.injective _).finrank_eq.symm.trans hfr
  · rintro q ⟨hqK, w, hqℓ, rfl⟩ z hzK
    have hle := hr w ⟨rot90_mem_stdSquare_hull_iff.mp hqK, hqℓ⟩ (rot90.symm z)
      (rot90_symm_mem_stdSquare_hull_iff.mpr hzK)
    rw [← areaForm_rot90, map_sub, show rot90 (rot90.symm z - w) = z - rot90 w by
      rw [map_sub, rot90.apply_symm_apply]] at hle; exact hle

private theorem leftSupportLine_rot90 {x : Plane} (hx : x ∉ stdSquare.hull ℝ) :
    leftSupportLine (stdSquare.hull ℝ) (rot90 x) =
      (leftSupportLine (stdSquare.hull ℝ) x).map rot90.toLinearEquiv.toAffineMap := by
  have hx' : rot90 x ∉ stdSquare.hull ℝ := by simpa using hx
  refine ((eq_leftSupportLine_iff stdSquare.isCompact_hull (stdSquare.convex_hull ℝ)
    (hull_nonempty isStrictlyPosConvex_stdSquare) hx').mpr ?_).symm
  obtain ⟨hfr, hxℓ, ⟨q₀, hq₀K, hq₀ℓ⟩, hl⟩ := isLeftSupportLineThrough_iff.mp
    (leftSupportLine_spec stdSquare.isCompact_hull (stdSquare.convex_hull ℝ)
      (hull_nonempty isStrictlyPosConvex_stdSquare) hx)
  refine isLeftSupportLineThrough_iff.mpr ⟨?_, AffineSubspace.mem_map_of_mem _ hxℓ,
    ⟨rot90 q₀, rot90_mem_stdSquare_hull_iff.mpr hq₀K, AffineSubspace.mem_map_of_mem _ hq₀ℓ⟩, ?_⟩
  · rw [AffineSubspace.map_direction]
    exact (Submodule.equivMapOfInjective _ rot90.injective _).finrank_eq.symm.trans hfr
  · rintro q ⟨hqK, w, hqℓ, rfl⟩ z hzK
    have hle := hl w ⟨rot90_mem_stdSquare_hull_iff.mp hqK, hqℓ⟩ (rot90.symm z)
      (rot90_symm_mem_stdSquare_hull_iff.mpr hzK)
    rw [← areaForm_rot90, map_sub, show rot90 (rot90.symm z - w) = z - rot90 w by
      rw [map_sub, rot90.apply_symm_apply]] at hle; exact hle

/-- `rightTouchPoint` for `stdSquare.hull ℝ` is `rot90`-equivariant on one-step non-singular
points. -/
theorem rightTouchPoint_rot90 {x : Plane}
    (hx : IsOneStepNonsingular (stdSquare.hull ℝ) x) :
    rightTouchPoint (stdSquare.hull ℝ) (rot90 x) =
      rot90 (rightTouchPoint (stdSquare.hull ℝ) x) :=
  (eq_rightTouchPoint_of_mem stdSquare.isCompact_hull (stdSquare.convex_hull ℝ)
    (hull_nonempty isStrictlyPosConvex_stdSquare) (isOneStepNonsingular_rot90_iff.mpr hx)
    ⟨rot90_mem_stdSquare_hull_iff.mpr (rightTouchPoint_mem_K stdSquare.isCompact_hull
      (stdSquare.convex_hull ℝ) (hull_nonempty isStrictlyPosConvex_stdSquare) hx.notMem),
      rightSupportLine_rot90 hx.notMem ▸ AffineSubspace.mem_map_of_mem _
        (rightTouchPoint_mem_rightSupportLine stdSquare.isCompact_hull (stdSquare.convex_hull ℝ)
          (hull_nonempty isStrictlyPosConvex_stdSquare) hx.notMem)⟩).symm

/-- `auxRadius` for `stdSquare.hull ℝ` is `rot90`-invariant on one-step non-singular points. -/
theorem auxRadius_rot90 {x : Plane} (hx : IsOneStepNonsingular (stdSquare.hull ℝ) x) :
    auxRadius (stdSquare.hull ℝ) (rot90 x) = auxRadius (stdSquare.hull ℝ) x := by
  have hx' := isOneStepNonsingular_rot90_iff.mpr hx
  obtain ⟨q₁, hq₁K, hq₁ℓ⟩ := (isLeftSupportLineThrough_iff.mp (leftSupportLine_spec
    stdSquare.isCompact_hull (stdSquare.convex_hull ℝ)
    (hull_nonempty isStrictlyPosConvex_stdSquare) hx.notMem)).2.2.1
  have hq₁' : rot90 q₁ ∈ stdSquare.hull ℝ ∩
      (leftSupportLine (stdSquare.hull ℝ) (rot90 x) : Set Plane) :=
    ⟨rot90_mem_stdSquare_hull_iff.mpr hq₁K,
      leftSupportLine_rot90 hx.notMem ▸ AffineSubspace.mem_map_of_mem _ hq₁ℓ⟩
  rw [auxRadius_eq stdSquare.isCompact_hull (stdSquare.convex_hull ℝ)
      (hull_nonempty isStrictlyPosConvex_stdSquare) hx'.notMem hq₁',
    auxRadius_eq stdSquare.isCompact_hull (stdSquare.convex_hull ℝ)
      (hull_nonempty isStrictlyPosConvex_stdSquare) hx.notMem ⟨hq₁K, hq₁ℓ⟩,
    rightTouchPoint_rot90 hx,
    show dist (rot90 x) (rot90 (rightTouchPoint (stdSquare.hull ℝ) x)) =
        dist x (rightTouchPoint (stdSquare.hull ℝ) x) from rot90.dist_map _ _,
    show dist (rot90 x) (rot90 q₁) = dist x q₁ from rot90.dist_map _ _,
    ← map_sub, ← map_smul, ← map_sub, ← map_smul, rot90.inner_map_map, areaForm_rot90]

/-- `outerLengthBilliard (stdSquare.hull ℝ)` is `rot90`-equivariant on one-step non-singular
points. -/
theorem outerLengthBilliard_rot90 {x : Plane}
    (hx : IsOneStepNonsingular (stdSquare.hull ℝ) x) :
    outerLengthBilliard (stdSquare.hull ℝ) (rot90 x) =
      rot90 (outerLengthBilliard (stdSquare.hull ℝ) x) := by
  rw [outerLengthBilliard_def, outerLengthBilliard_def]; dsimp only
  set p := rightTouchPoint (stdSquare.hull ℝ) x; set u₂ := (dist x p)⁻¹ • (p - x)
  set ρ := auxRadius (stdSquare.hull ℝ) x
  have hu₂' : (dist (rot90 x) (rot90 p))⁻¹ • (rot90 p - rot90 x) = rot90 u₂ := by
    rw [rot90.dist_map, ← map_sub, ← map_smul]
  have hs : (fun z ↦ supportHalfTanScale ρ
      (inner ℝ ((dist (rot90 x) (rot90 p))⁻¹ • (rot90 p - rot90 x)) (z - rot90 p))
      (areaForm ((dist (rot90 x) (rot90 p))⁻¹ • (rot90 p - rot90 x))
        (z - rot90 p))) '' stdSquare.hull ℝ =
      (fun z ↦ supportHalfTanScale ρ (inner ℝ u₂ (z - p))
        (areaForm u₂ (z - p))) '' stdSquare.hull ℝ := by
    rw [hu₂']; ext r; constructor
    · rintro ⟨z, hzK, rfl⟩
      refine ⟨rot90.symm z, rot90_symm_mem_stdSquare_hull_iff.mpr hzK, ?_⟩
      dsimp only; rw [show z - rot90 p = rot90 (rot90.symm z - p) by
        rw [map_sub, rot90.apply_symm_apply], rot90.inner_map_map, areaForm_rot90]
    · rintro ⟨z, hzK, rfl⟩
      refine ⟨rot90 z, rot90_mem_stdSquare_hull_iff.mpr hzK, ?_⟩
      dsimp only; rw [← map_sub, rot90.inner_map_map, areaForm_rot90]
  rw [rightTouchPoint_rot90 hx, auxRadius_rot90 hx]
  change rot90 p + sSup ((fun z ↦ supportHalfTanScale ρ
      (inner ℝ ((dist (rot90 x) (rot90 p))⁻¹ • (rot90 p - rot90 x)) (z - rot90 p))
      (areaForm ((dist (rot90 x) (rot90 p))⁻¹ • (rot90 p - rot90 x))
        (z - rot90 p))) '' stdSquare.hull ℝ) •
      ((dist (rot90 x) (rot90 p))⁻¹ • (rot90 p - rot90 x)) =
    rot90 (p + sSup ((fun z ↦ supportHalfTanScale ρ (inner ℝ u₂ (z - p))
      (areaForm u₂ (z - p))) '' stdSquare.hull ℝ) • u₂)
  rw [hs, hu₂']
  exact (congrArg (rot90 p + ·) (rot90.map_smul _ u₂).symm).trans (rot90.map_add _ _).symm

private lemma stdSquare_edgeFrame_rot90 (k : Fin 4) :
    (stdSquare (k + 1) - stdSquare ((finRotate 4).symm (k + 1)) =
      rot90 (stdSquare k - stdSquare ((finRotate 4).symm k))) ∧
    (stdSquare (finRotate 4 (k + 1)) - stdSquare (k + 1) =
      rot90 (stdSquare (finRotate 4 k) - stdSquare k)) := by
  have h1 : (finRotate 4).symm (k + 1) = k := by fin_cases k <;> decide
  have h2 : finRotate 4 (k + 1) = finRotate 4 k + 1 := by fin_cases k <;> decide
  have h3 : (finRotate 4).symm k + 1 = k := by fin_cases k <;> decide
  have hk : stdSquare k = rot90 (stdSquare ((finRotate 4).symm k)) := by
    have h := stdSquare_add_one ((finRotate 4).symm k); rwa [h3] at h
  exact ⟨by rw [h1, stdSquare_add_one k, hk, map_sub],
    by rw [h2, stdSquare_add_one (finRotate 4 k), stdSquare_add_one k, map_sub]⟩

/-- `leftVertex stdSquare` shifts by `+ 1` under `rot90` outside `stdSquare.hull ℝ`. -/
theorem leftVertex_rot90 {x : Plane} (hxo : x ∉ stdSquare.hull ℝ) :
    leftVertex stdSquare (rot90 x) = leftVertex stdSquare x + 1 := by
  have hw := (mem_leftVertexWedge_iff_leftVertex_eq isStrictlyPosConvex_stdSquare).mpr ⟨hxo, rfl⟩
  generalize leftVertex stdSquare x = k at hw ⊢; obtain ⟨h1, h3⟩ := stdSquare_edgeFrame_rot90 k
  refine ((mem_leftVertexWedge_iff_leftVertex_eq isStrictlyPosConvex_stdSquare).mp ?_).2
  rw [mem_leftVertexWedge_iff, h1, h3, show rot90 x - stdSquare (k + 1) = rot90 (x - stdSquare k)
    by rw [stdSquare_add_one k, map_sub], areaForm_rot90, areaForm_rot90]
  exact mem_leftVertexWedge_iff.mp hw

/-- `rightVertex stdSquare` shifts by `+ 1` under `rot90` on one-step non-singular points. -/
theorem rightVertex_rot90 {x : Plane} (hx : IsOneStepNonsingular (stdSquare.hull ℝ) x) :
    rightVertex stdSquare (rot90 x) = rightVertex stdSquare x + 1 := by
  have hw := (mem_rightVertexWedge_iff_rightVertex_eq isStrictlyPosConvex_stdSquare).mpr ⟨hx, rfl⟩
  generalize rightVertex stdSquare x = k at hw ⊢; obtain ⟨h1, h3⟩ := stdSquare_edgeFrame_rot90 k
  refine ((mem_rightVertexWedge_iff_rightVertex_eq isStrictlyPosConvex_stdSquare).mp ?_).2
  rw [mem_rightVertexWedge_iff, h1, h3, show rot90 x - stdSquare (k + 1) = rot90 (x - stdSquare k)
    by rw [stdSquare_add_one k, map_sub], areaForm_rot90, areaForm_rot90]
  exact mem_rightVertexWedge_iff.mp hw

/-- `counterclockwiseSideRay stdSquare` shifts by `+ 1` under `rot90`. -/
theorem mem_counterclockwiseSideRay_rot90_iff {m : Fin 4} {x : Plane} :
    rot90 x ∈ counterclockwiseSideRay stdSquare (m + 1) ↔
      x ∈ counterclockwiseSideRay stdSquare m := by
  rw [mem_counterclockwiseSideRay_iff, mem_counterclockwiseSideRay_iff,
    show finRotate 4 (m + 1) = finRotate 4 m + 1 by fin_cases m <;> decide,
    stdSquare_add_one m, stdSquare_add_one (finRotate 4 m), sbtw_rot90_iff]

end Rot90

/-! ### Section 3: Pieces, Wedges, and Exhaustiveness (`fourth_polygons.tex:1144-1189`) -/

section Pieces

/-- A point `x` is single-vertex non-singular for `stdSquare` if `x` and `T(x)` are one-step
non-singular and `x` lies off all four counterclockwise side-extension rays of `stdSquare`. -/
def SingleVertexNonsingular (x : Plane) : Prop :=
  IsOneStepNonsingular (stdSquare.hull ℝ) x ∧
    IsOneStepNonsingular (stdSquare.hull ℝ) (outerLengthBilliard (stdSquare.hull ℝ) x) ∧
    ∀ m : Fin 4, x ∉ counterclockwiseSideRay stdSquare m
/-- Definitional expansion of `SingleVertexNonsingular`. -/
theorem singleVertexNonsingular_def (x : Plane) :
    SingleVertexNonsingular x = (IsOneStepNonsingular (stdSquare.hull ℝ) x ∧
      IsOneStepNonsingular (stdSquare.hull ℝ) (outerLengthBilliard (stdSquare.hull ℝ) x) ∧
      ∀ m : Fin 4, x ∉ counterclockwiseSideRay stdSquare m) := by rfl
/-- Characterization of `SingleVertexNonsingular`. -/
@[simp] theorem singleVertexNonsingular_iff {x : Plane} :
    SingleVertexNonsingular x ↔ IsOneStepNonsingular (stdSquare.hull ℝ) x ∧
      IsOneStepNonsingular (stdSquare.hull ℝ) (outerLengthBilliard (stdSquare.hull ℝ) x) ∧
      ∀ m : Fin 4, x ∉ counterclockwiseSideRay stdSquare m := by rfl
/-- `SingleVertexNonsingular` is invariant under `rot90`. -/
theorem singleVertexNonsingular_rot90_iff {x : Plane} :
    SingleVertexNonsingular (rot90 x) ↔ SingleVertexNonsingular x := by
  simp only [singleVertexNonsingular_iff, isOneStepNonsingular_rot90_iff]
  refine and_congr_right fun hx ↦ ?_
  rw [outerLengthBilliard_rot90 hx, isOneStepNonsingular_rot90_iff]
  refine and_congr_right fun _ ↦ ⟨fun h m ↦ ?_, fun h m ↦ ?_⟩
  · simpa only [mem_counterclockwiseSideRay_rot90_iff] using h (m + 1)
  · rw [show m = (m - 1) + 1 from (sub_add_cancel m 1).symm,
      mem_counterclockwiseSideRay_rot90_iff]; exact h (m - 1)

/-- The domain of piece `T_{i j k}` around `stdSquare` (paper indices `v_{i+1}, v_{j+1}, v_{k+1}`):
single-vertex non-singular points with `L(x) = i`, `R(x) = j`, and `R(T x) = k`. -/
def squarePieceDomain (i j k : Fin 4) : Set Plane :=
  {x | SingleVertexNonsingular x ∧ leftVertex stdSquare x = i ∧
    rightVertex stdSquare x = j ∧
    rightVertex stdSquare (outerLengthBilliard (stdSquare.hull ℝ) x) = k}
/-- Definitional expansion of `squarePieceDomain`. -/
theorem squarePieceDomain_def (i j k : Fin 4) :
    squarePieceDomain i j k = {x | SingleVertexNonsingular x ∧ leftVertex stdSquare x = i ∧
      rightVertex stdSquare x = j ∧
      rightVertex stdSquare (outerLengthBilliard (stdSquare.hull ℝ) x) = k} := by rfl
/-- Membership characterization of `squarePieceDomain`. -/
@[simp] theorem mem_squarePieceDomain_iff {i j k : Fin 4} {x : Plane} :
    x ∈ squarePieceDomain i j k ↔ SingleVertexNonsingular x ∧ leftVertex stdSquare x = i ∧
      rightVertex stdSquare x = j ∧
      rightVertex stdSquare (outerLengthBilliard (stdSquare.hull ℝ) x) = k := by rfl
/-- `rot90` maps `squarePieceDomain i j k` to `squarePieceDomain (i + 1) (j + 1) (k + 1)`. -/
theorem rot90_mem_squarePieceDomain_iff {i j k : Fin 4} {x : Plane} :
    rot90 x ∈ squarePieceDomain (i + 1) (j + 1) (k + 1) ↔ x ∈ squarePieceDomain i j k := by
  simp only [mem_squarePieceDomain_iff, singleVertexNonsingular_rot90_iff]
  refine and_congr_right fun hx ↦ ?_
  rw [leftVertex_rot90 hx.1.notMem, rightVertex_rot90 hx.1, outerLengthBilliard_rot90 hx.1,
    rightVertex_rot90 hx.2.1]; simp
/-- Image law `squarePieceDomain (i + 1) (j + 1) (k + 1) = rot90 '' squarePieceDomain i j k`. -/
theorem squarePieceDomain_add_one (i j k : Fin 4) :
    squarePieceDomain (i + 1) (j + 1) (k + 1) = rot90 '' squarePieceDomain i j k := by
  ext y
  refine ⟨fun hy ↦ ⟨rot90.symm y, rot90_mem_squarePieceDomain_iff.mp ?_,
    rot90.apply_symm_apply y⟩, ?_⟩
  · simpa only [LinearIsometryEquiv.apply_symm_apply] using hy
  · rintro ⟨x, hx, rfl⟩; exact rot90_mem_squarePieceDomain_iff.mpr hx

/-- On `squarePieceDomain i j k`, each of `ℓ₁, ℓ₂, ℓ₃` meets `stdSquare.hull ℝ` at the single
corresponding vertex `stdSquare i`, `stdSquare j`, `stdSquare k`. -/
theorem supportLines_inter_stdSquare_eq_singletons {i j k : Fin 4} {x : Plane}
    (hx : x ∈ squarePieceDomain i j k) :
    stdSquare.hull ℝ ∩ (leftSupportLine (stdSquare.hull ℝ) x : Set Plane) = {stdSquare i} ∧
      stdSquare.hull ℝ ∩ (rightSupportLine (stdSquare.hull ℝ) x : Set Plane) = {stdSquare j} ∧
      stdSquare.hull ℝ ∩ (thirdSupportLine (stdSquare.hull ℝ) x : Set Plane) = {stdSquare k} := by
  rcases mem_squarePieceDomain_iff.mp hx with ⟨⟨hx1, hx2, hccw⟩, rfl, rfl, rfl⟩
  refine ⟨hull_inter_leftSupportLine_eq_singleton isStrictlyPosConvex_stdSquare hx1.notMem hccw,
    hull_inter_rightSupportLine_eq_singleton isStrictlyPosConvex_stdSquare hx1, ?_⟩
  rw [← rightSupportLine_outerLengthBilliard stdSquare.isCompact_hull (stdSquare.convex_hull ℝ)
    (hull_nonempty isStrictlyPosConvex_stdSquare) hx1]
  exact hull_inter_rightSupportLine_eq_singleton isStrictlyPosConvex_stdSquare hx2

/-- The `Finset` of the 16 realized piece triples `(i, j, k)`. -/
def realizedSquareTriples : Finset (Fin 4 × Fin 4 × Fin 4) :=
  Finset.univ.biUnion fun s : Fin 4 ↦
    {(0 + s, 1 + s, 2 + s), (0 + s, 1 + s, 3 + s), (0 + s, 2 + s, 0 + s), (0 + s, 2 + s, 3 + s)}
/-- Definitional expansion of `realizedSquareTriples`. -/
theorem realizedSquareTriples_def :
    realizedSquareTriples = Finset.univ.biUnion fun s : Fin 4 ↦
      {(0 + s, 1 + s, 2 + s), (0 + s, 1 + s, 3 + s),
        (0 + s, 2 + s, 0 + s), (0 + s, 2 + s, 3 + s)} := by rfl
/-- `realizedSquareTriples` has cardinality 16. -/
theorem card_realizedSquareTriples : realizedSquareTriples.card = 16 := by decide
/-- Shift invariance of `realizedSquareTriples`. -/
theorem add_one_mem_realizedSquareTriples_iff (t : Fin 4 × Fin 4 × Fin 4) :
    (t.1 + 1, t.2.1 + 1, t.2.2 + 1) ∈ realizedSquareTriples ↔ t ∈ realizedSquareTriples := by
  rcases t with ⟨i, j, k⟩; fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

/-- The 4 bounded pieces `(0,1,2), (1,2,3), (2,3,0), (3,0,1)` (`T₁₂₃, T₂₃₄, T₃₄₁, T₄₁₂`). -/
def boundedSquareTriples : Finset (Fin 4 × Fin 4 × Fin 4) :=
  {(0, 1, 2), (1, 2, 3), (2, 3, 0), (3, 0, 1)}
/-- Definitional expansion of `boundedSquareTriples`. -/
theorem boundedSquareTriples_def :
    boundedSquareTriples = {(0, 1, 2), (1, 2, 3), (2, 3, 0), (3, 0, 1)} := by rfl
/-- `boundedSquareTriples` has cardinality 4. -/
theorem card_boundedSquareTriples : boundedSquareTriples.card = 4 := by decide
/-- Every bounded square piece triple lies in `realizedSquareTriples`. -/
theorem boundedSquareTriples_subset : boundedSquareTriples ⊆ realizedSquareTriples := by decide
/-- Exactly 12 realized triples lie outside `boundedSquareTriples`. -/
theorem card_realized_sdiff_bounded :
    (realizedSquareTriples \ boundedSquareTriples).card = 12 := by decide

/-- Coordinate characterization of `leftVertexWedge stdSquare 0`. -/
theorem mem_leftVertexWedge_stdSquare_zero_iff {x : Plane} :
    x ∈ leftVertexWedge stdSquare 0 ↔ x 0 ≤ 1 ∧ 1 < x 1 := by
  rw [mem_leftVertexWedge_iff, show (finRotate 4).symm 0 = (3 : Fin 4) by decide,
    show finRotate 4 0 = (1 : Fin 4) by decide, stdSquare_zero, stdSquare_one, stdSquare_three,
    stdPlaneOrientation_areaForm_apply, stdPlaneOrientation_areaForm_apply]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Coordinate characterization of `rightVertexWedge stdSquare` on `0, 1, 2, 3`. -/
theorem mem_rightVertexWedge_stdSquare_iff (j : Fin 4) (x : Plane) :
    x ∈ rightVertexWedge stdSquare j ↔
      ![1 < x 0 ∧ x 1 < 1, -1 < x 0 ∧ 1 < x 1, x 0 < -1 ∧ -1 < x 1, x 0 < 1 ∧ x 1 < -1] j := by
  rw [mem_rightVertexWedge_iff]
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      show (finRotate 4).symm 0 = (3 : Fin 4) by decide,
      show finRotate 4 0 = (1 : Fin 4) by decide,
      show (finRotate 4).symm 1 = (0 : Fin 4) by decide,
      show finRotate 4 1 = (2 : Fin 4) by decide,
      show (finRotate 4).symm 2 = (1 : Fin 4) by decide,
      show finRotate 4 2 = (3 : Fin 4) by decide,
      show (finRotate 4).symm 3 = (2 : Fin 4) by decide,
      show finRotate 4 3 = (0 : Fin 4) by decide,
      stdSquare_zero, stdSquare_one, stdSquare_two, stdSquare_three,
      stdPlaneOrientation_areaForm_apply, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Coordinate characterization of `counterclockwiseSideRay stdSquare 3`. -/
theorem mem_counterclockwiseSideRay_stdSquare_three_iff {x : Plane} :
    x ∈ counterclockwiseSideRay stdSquare 3 ↔ x 0 = 1 ∧ 1 < x 1 := by
  rw [mem_counterclockwiseSideRay_iff, show finRotate 4 3 = (0 : Fin 4) by decide,
    stdSquare_three, stdSquare_zero, sbtw_iff_mem_image_Ioo_and_ne]
  constructor
  · rintro ⟨⟨θ, ⟨h0, h1⟩, hm⟩, -⟩; rw [AffineMap.lineMap_apply_module'] at hm
    have h0' := congrArg (fun v : Plane ↦ v 0) hm; have h1' := congrArg (fun v : Plane ↦ v 1) hm
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0' h1'
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : θ * (x 0 - 1) = 0)).resolve_left h0.ne'),
      by nlinarith⟩
  · rintro ⟨hx0, hx1⟩; have hden : 0 < x 1 + 1 := by linarith
    refine ⟨⟨2 / (x 1 + 1), ⟨div_pos two_pos hden, (div_lt_one hden).mpr (by linarith)⟩, ?_⟩,
      fun h ↦ by have := congrArg (fun v : Plane ↦ v 1) h; simp at this; linarith⟩
    rw [AffineMap.lineMap_apply_module']
    ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    · rw [hx0]; ring
    · field_simp [hden.ne']; ring

/-- Points in the open top strip `-1 < x 0 < 1, 1 < x 1` are one-step non-singular with
`leftVertex = 0`, `rightVertex = 1`, and off all counterclockwise side-extension rays. -/
theorem topStrip_props {x : Plane} (hx0_lo : -1 < x 0) (hx0_hi : x 0 < 1) (hx1 : 1 < x 1) :
    IsOneStepNonsingular (stdSquare.hull ℝ) x ∧ leftVertex stdSquare x = 0 ∧
      rightVertex stdSquare x = 1 ∧ ∀ m : Fin 4, x ∉ counterclockwiseSideRay stdSquare m := by
  have hr := (mem_rightVertexWedge_iff_rightVertex_eq isStrictlyPosConvex_stdSquare).mp
    ((mem_rightVertexWedge_stdSquare_iff 1 x).mpr ⟨hx0_lo, hx1⟩)
  have hl := (mem_leftVertexWedge_iff_leftVertex_eq isStrictlyPosConvex_stdSquare).mp
    (mem_leftVertexWedge_stdSquare_zero_iff.mpr ⟨hx0_hi.le, hx1⟩)
  refine ⟨hr.1, hl.2, hr.2, fun m hccw ↦ ?_⟩
  have hfe := hl.2.symm.trans (leftVertex_eq_finRotate_of_mem_counterclockwiseSideRay
    isStrictlyPosConvex_stdSquare hccw)
  have hm3 : m = 3 := by fin_cases m <;> revert hfe <;> decide
  subst hm3; exact hx0_hi.ne (mem_counterclockwiseSideRay_stdSquare_three_iff.mp hccw).1

/-- Points in the open upper-left quadrant `x 0 < -1, 1 < x 1` are one-step non-singular with
`leftVertex = 0`, `rightVertex = 2`, and off all counterclockwise side-extension rays. -/
theorem upperLeft_props {x : Plane} (hx0 : x 0 < -1) (hx1 : 1 < x 1) :
    IsOneStepNonsingular (stdSquare.hull ℝ) x ∧ leftVertex stdSquare x = 0 ∧
      rightVertex stdSquare x = 2 ∧ ∀ m : Fin 4, x ∉ counterclockwiseSideRay stdSquare m := by
  have hr := (mem_rightVertexWedge_iff_rightVertex_eq isStrictlyPosConvex_stdSquare).mp
    ((mem_rightVertexWedge_stdSquare_iff 2 x).mpr ⟨hx0, by linarith⟩)
  have hl := (mem_leftVertexWedge_iff_leftVertex_eq isStrictlyPosConvex_stdSquare).mp
    (mem_leftVertexWedge_stdSquare_zero_iff.mpr ⟨by linarith, hx1⟩)
  refine ⟨hr.1, hl.2, hr.2, fun m hccw ↦ ?_⟩
  have hfe := hl.2.symm.trans (leftVertex_eq_finRotate_of_mem_counterclockwiseSideRay
    isStrictlyPosConvex_stdSquare hccw)
  have hm3 : m = 3 := by fin_cases m <;> revert hfe <;> decide
  subst hm3; linarith [(mem_counterclockwiseSideRay_stdSquare_three_iff.mp hccw).1]

private lemma sbtw_sub_pos_mul {a b c : Plane} (h : Sbtw ℝ a b c) :
    ∃ t : ℝ, 0 < t ∧ c - b = t • (b - a) := by
  obtain ⟨⟨θ, ⟨h0, h1⟩, hθ⟩, _⟩ := sbtw_iff_mem_image_Ioo_and_ne.mp h
  rw [AffineMap.lineMap_apply_module'] at hθ; refine ⟨(1 - θ) / θ, div_pos (sub_pos.mpr h1) h0, ?_⟩
  ext i; have hi := congrArg (fun v : Plane ↦ v i) hθ
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
  field_simp [h0.ne']; linear_combination hi

private lemma exhaustive_of_leftVertex_zero {x : Plane} (hx : SingleVertexNonsingular x)
    (hl : leftVertex stdSquare x = 0) :
    (leftVertex stdSquare x, rightVertex stdSquare x,
        rightVertex stdSquare (outerLengthBilliard (stdSquare.hull ℝ) x)) ∈
      realizedSquareTriples := by
  rcases hx with ⟨hx1, hx2, hccw⟩
  obtain ⟨hx0_le, hx1_gt⟩ := mem_leftVertexWedge_stdSquare_zero_iff.mp
    ((mem_leftVertexWedge_iff_leftVertex_eq isStrictlyPosConvex_stdSquare).mpr ⟨hx1.notMem, hl⟩)
  have hrw := (mem_rightVertexWedge_iff_rightVertex_eq isStrictlyPosConvex_stdSquare).mpr ⟨hx1, rfl⟩
  generalize hj_eq : rightVertex stdSquare x = j at hrw ⊢
  set y := outerLengthBilliard (stdSquare.hull ℝ) x
  have hyw := (mem_rightVertexWedge_iff_rightVertex_eq isStrictlyPosConvex_stdSquare).mpr ⟨hx2, rfl⟩
  generalize hk_eq : rightVertex stdSquare y = k at hyw ⊢
  have hsbtw : Sbtw ℝ x (stdSquare j) y := by
    rw [← hj_eq, apply_rightVertex_eq_rightTouchPoint isStrictlyPosConvex_stdSquare hx1]
    exact sbtw_outerLengthBilliard stdSquare.isCompact_hull (stdSquare.convex_hull ℝ)
      (hull_nonempty isStrictlyPosConvex_stdSquare) hx1
  obtain ⟨t, ht, hy_vec⟩ := sbtw_sub_pos_mul hsbtw
  rw [mem_rightVertexWedge_stdSquare_iff] at hrw hyw
  rcases fin4_cases j with rfl | rfl | rfl | rfl
  · simp only [Matrix.cons_val_zero] at hrw; exfalso; linarith [hrw.1]
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hrw
    have hx0_lt : x 0 < 1 := hx0_le.lt_of_ne fun heq ↦
      hccw 3 (mem_counterclockwiseSideRay_stdSquare_three_iff.mpr ⟨heq, hx1_gt⟩)
    have h0 := congrArg (fun v : Plane ↦ v 0) hy_vec
    have h1 := congrArg (fun v : Plane ↦ v 1) hy_vec
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, stdSquare_one,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hy0_lt : y 0 < -1 := by nlinarith [hrw.1]
    have hy1_lt : y 1 < 1 := by nlinarith
    rcases fin4_cases k with rfl | rfl | rfl | rfl
    · simp only [Matrix.cons_val_zero] at hyw; exfalso; linarith [hyw.1]
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hyw; exfalso; linarith [hyw.2]
    · rw [hl]; decide
    · rw [hl]; decide
  · simp only [Matrix.cons_val_two] at hrw
    have h0 := congrArg (fun v : Plane ↦ v 0) hy_vec
    have h1 := congrArg (fun v : Plane ↦ v 1) hy_vec
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, stdSquare_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hy0_gt : -1 < y 0 := by nlinarith [hrw.1]
    have hy1_lt : y 1 < -1 := by nlinarith
    rcases fin4_cases k with rfl | rfl | rfl | rfl
    · rw [hl]; decide
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hyw; exfalso; linarith [hyw.2]
    · simp only [Matrix.cons_val_two] at hyw; exfalso; linarith [hyw.1]
    · rw [hl]; decide
  · simp only [Matrix.cons_val_three] at hrw; exfalso; linarith [hrw.2]

/-- **Exhaustiveness (`fourth_polygons.tex:1150-1153`)**: every single-vertex non-singular point
for `stdSquare` belongs to one of the 16 triples in `realizedSquareTriples`. -/
theorem squarePiece_exhaustive {x : Plane} (hx : SingleVertexNonsingular x) :
    (leftVertex stdSquare x, rightVertex stdSquare x,
        rightVertex stdSquare (outerLengthBilliard (stdSquare.hull ℝ) x)) ∈
      realizedSquareTriples := by
  have step (y : Plane) (hy : SingleVertexNonsingular y)
      (h : (leftVertex stdSquare (rot90 y), rightVertex stdSquare (rot90 y),
          rightVertex stdSquare (outerLengthBilliard (stdSquare.hull ℝ) (rot90 y))) ∈
        realizedSquareTriples) :
      (leftVertex stdSquare y, rightVertex stdSquare y,
          rightVertex stdSquare (outerLengthBilliard (stdSquare.hull ℝ) y)) ∈
        realizedSquareTriples := by
    rw [leftVertex_rot90 hy.1.notMem, rightVertex_rot90 hy.1, outerLengthBilliard_rot90 hy.1,
      rightVertex_rot90 hy.2.1] at h; exact (add_one_mem_realizedSquareTriples_iff _).mp h
  have hsv := fun {y} (hy : SingleVertexNonsingular y) ↦ singleVertexNonsingular_rot90_iff.mpr hy
  have hns := fun {y} (hy : IsOneStepNonsingular (stdSquare.hull ℝ) y) ↦
    isOneStepNonsingular_rot90_iff.mpr hy
  generalize hl : leftVertex stdSquare x = l
  rcases fin4_cases l with rfl | rfl | rfl | rfl <;> rw [← hl]
  · exact exhaustive_of_leftVertex_zero hx hl
  · refine step x hx (step (rot90 x) (hsv hx) (step (rot90 (rot90 x)) (hsv (hsv hx))
      (exhaustive_of_leftVertex_zero (hsv (hsv (hsv hx))) ?_)))
    rw [leftVertex_rot90 (hns (hns hx.1)).notMem, leftVertex_rot90 (hns hx.1).notMem,
      leftVertex_rot90 hx.1.notMem, hl]; decide
  · refine step x hx (step (rot90 x) (hsv hx) (exhaustive_of_leftVertex_zero (hsv (hsv hx)) ?_))
    rw [leftVertex_rot90 (hns hx.1).notMem, leftVertex_rot90 hx.1.notMem, hl]; decide
  · refine step x hx (exhaustive_of_leftVertex_zero (hsv hx) ?_)
    rw [leftVertex_rot90 hx.1.notMem, hl]; decide

end Pieces

/-! ### Section 4: Quantitative Step Lengths, Boundedness, and Realizability -/

section Classification

private lemma supportHalfTanScale_lt_iff {ρ X Y s₀ : ℝ}
    (hρ : 0 < ρ) (hY : 0 ≤ Y) (hs₀ : 0 < s₀) :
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

private lemma stdSquare_step_bounds {x : Plane} (hx : IsOneStepNonsingular (stdSquare.hull ℝ) x) :
    let p := rightTouchPoint (stdSquare.hull ℝ) x; let u₂ := (dist x p)⁻¹ • (p - x)
    let ρ := auxRadius (stdSquare.hull ℝ) x
    let s := dist p (outerLengthBilliard (stdSquare.hull ℝ) x)
    0 < s ∧ outerLengthBilliard (stdSquare.hull ℝ) x = p + s • u₂ ∧
      |dist x p - s| ≤ 2 * √2 ∧
      (∀ s₀ : ℝ, 0 < s₀ →
        (∀ z ∈ stdSquare.hull ℝ, 0 < (2 * ρ + areaForm u₂ (z - p)) * s₀ ^ 2 -
          2 * ρ * inner ℝ u₂ (z - p) * s₀ - ρ ^ 2 * areaForm u₂ (z - p)) → s < s₀) := by
  set p := rightTouchPoint (stdSquare.hull ℝ) x; set u₂ := (dist x p)⁻¹ • (p - x)
  set ρ := auxRadius (stdSquare.hull ℝ) x; set y := outerLengthBilliard (stdSquare.hull ℝ) x
  let f : Plane → ℝ := fun z ↦ supportHalfTanScale ρ (inner ℝ u₂ (z - p)) (areaForm u₂ (z - p))
  have hy_eq : y = p + sSup (f '' stdSquare.hull ℝ) • u₂ :=
    outerLengthBilliard_def (stdSquare.hull ℝ) x
  have hxp_ne : x ≠ p := fun h ↦ hx.notMem (h ▸ rightTouchPoint_mem_K stdSquare.isCompact_hull
    (stdSquare.convex_hull ℝ) (hull_nonempty isStrictlyPosConvex_stdSquare) hx.notMem)
  have hL : 0 < dist x p := dist_pos.mpr hxp_ne
  obtain ⟨t, ht_pos, hyp⟩ := sbtw_sub_pos_mul (sbtw_outerLengthBilliard stdSquare.isCompact_hull
    (stdSquare.convex_hull ℝ) (hull_nonempty isStrictlyPosConvex_stdSquare) hx)
  have hr_sub : y - p = (sSup (f '' stdSquare.hull ℝ) / dist x p) • (p - x) := by
    rw [hy_eq, add_sub_cancel_left]; dsimp [u₂]; rw [smul_smul, div_eq_mul_inv]
  have hr_pos : 0 < sSup (f '' stdSquare.hull ℝ) := by
    rw [(div_eq_iff hL.ne').mp (smul_left_injective ℝ (sub_ne_zero.mpr hxp_ne.symm)
      (hr_sub.symm.trans hyp))]
    exact mul_pos ht_pos hL
  have hs_eq : dist p y = sSup (f '' stdSquare.hull ℝ) := by
    rw [dist_comm, dist_eq_norm, hy_eq, add_sub_cancel_left, norm_smul,
      unit_smul_sub_norm hxp_ne, mul_one, Real.norm_of_nonneg hr_pos.le]
  have hρ : 0 < ρ := auxRadius_pos stdSquare.isCompact_hull (stdSquare.convex_hull ℝ)
    (hull_nonempty isStrictlyPosConvex_stdSquare) hx.notMem hx.not_collinear
  have hY_nn : ∀ z ∈ stdSquare.hull ℝ, 0 ≤ areaForm u₂ (z - p) := fun z hzK ↦ by
    have hr := (isRightSupportLineThrough_iff.mp (rightSupportLine_spec stdSquare.isCompact_hull
      (stdSquare.convex_hull ℝ) (hull_nonempty isStrictlyPosConvex_stdSquare) hx.notMem)).2.2.2
      p ⟨rightTouchPoint_mem_K stdSquare.isCompact_hull (stdSquare.convex_hull ℝ)
          (hull_nonempty isStrictlyPosConvex_stdSquare) hx.notMem,
        rightTouchPoint_mem_rightSupportLine stdSquare.isCompact_hull (stdSquare.convex_hull ℝ)
          (hull_nonempty isStrictlyPosConvex_stdSquare) hx.notMem⟩ z hzK
    rw [show x - p = (-dist x p) • u₂ by dsimp [u₂]; rw [neg_smul, smul_smul,
      mul_inv_cancel₀ hL.ne', one_smul, neg_sub], map_smul, LinearMap.smul_apply, smul_eq_mul] at hr
    nlinarith
  have hcomp : IsCompact (f '' stdSquare.hull ℝ) := stdSquare.isCompact_hull.image_of_continuousOn
    (by have := (areaForm u₂).continuous_of_finiteDimensional
        simp only [f, supportHalfTanScale_def]
        fun_prop (disch := intro z hz; linarith [hY_nn z hz]))
  have hdiam := diam_stdSquare_hull ▸ abs_dist_sub_dist_le_diam stdSquare.isCompact_hull
    (stdSquare.convex_hull ℝ) (hull_nonempty isStrictlyPosConvex_stdSquare) hx
  refine ⟨hs_eq.symm ▸ hr_pos, hs_eq.symm ▸ hy_eq, hdiam, fun s₀ hs₀ hQ ↦ ?_⟩
  obtain ⟨q, hqK, hq_eq⟩ := hcomp.sSup_mem ((hull_nonempty isStrictlyPosConvex_stdSquare).image f)
  rw [hs_eq, ← hq_eq]
  exact (supportHalfTanScale_lt_iff hρ (hY_nn q hqK) hs₀).mpr (hQ q hqK)

/-- Explicit formulas on the top strip `-1 < x 0 < 1, 1 < x 1`. -/
theorem topStrip_outerLengthBilliard {x : Plane}
    (hx0_lo : -1 < x 0) (hx0_hi : x 0 < 1) (hx1 : 1 < x 1) :
    let a := x 0 + 1; let b := 1 - x 0; let h := x 1 - 1
    let L₁ := √(b ^ 2 + h ^ 2); let L₂ := √(a ^ 2 + h ^ 2)
    let ρ := L₂ * (L₁ * L₂ + h ^ 2 - a * b) / (2 * h)
    let s := dist (stdSquare 1) (outerLengthBilliard (stdSquare.hull ℝ) x)
    IsOneStepNonsingular (stdSquare.hull ℝ) x ∧ leftVertex stdSquare x = 0 ∧
      rightVertex stdSquare x = 1 ∧ (∀ m : Fin 4, x ∉ counterclockwiseSideRay stdSquare m) ∧
      rightTouchPoint (stdSquare.hull ℝ) x = stdSquare 1 ∧
      dist x (stdSquare 1) = L₂ ∧ dist x (stdSquare 0) = L₁ ∧
      auxRadius (stdSquare.hull ℝ) x = ρ ∧ 0 < s ∧ |L₂ - s| ≤ 2 * √2 ∧
      (outerLengthBilliard (stdSquare.hull ℝ) x) 0 = -1 - s * a / L₂ ∧
      (outerLengthBilliard (stdSquare.hull ℝ) x) 1 = 1 - s * h / L₂ := by
  obtain ⟨hx1_ns, hl, hr, hccw⟩ := topStrip_props hx0_lo hx0_hi hx1
  have hp : rightTouchPoint (stdSquare.hull ℝ) x = stdSquare 1 := by
    rw [← apply_rightVertex_eq_rightTouchPoint isStrictlyPosConvex_stdSquare hx1_ns, hr]
  set a := x 0 + 1; set b := 1 - x 0; set h := x 1 - 1
  set L₁ := √(b ^ 2 + h ^ 2); set L₂ := √(a ^ 2 + h ^ 2)
  have hL₂ : dist x (stdSquare 1) = L₂ := by
    rw [dist_fin2_eq]; simp only [stdSquare_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1; ring
  have hL₁ : dist x (stdSquare 0) = L₁ := by
    rw [dist_fin2_eq]; simp only [stdSquare_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1; ring
  have hL₂_pos : 0 < L₂ := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _)
    (sq_pos_of_pos (by linarith)))
  have hL₁_pos : 0 < L₁ := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _)
    (sq_pos_of_pos (by linarith)))
  have hq₁ : stdSquare 0 ∈ stdSquare.hull ℝ ∩ (leftSupportLine (stdSquare.hull ℝ) x : Set Plane) :=
    ⟨stdSquare.apply_mem_hull ℝ 0, hl ▸ apply_leftVertex_mem_leftSupportLine
      isStrictlyPosConvex_stdSquare hx1_ns.notMem⟩
  have hρ_eq : auxRadius (stdSquare.hull ℝ) x = L₂ * (L₁ * L₂ + h ^ 2 - a * b) / (2 * h) := by
    rw [auxRadius_eq stdSquare.isCompact_hull (stdSquare.convex_hull ℝ)
      (hull_nonempty isStrictlyPosConvex_stdSquare) hx1_ns.notMem hq₁, hp, hL₂, hL₁]
    set u₁ := L₁⁻¹ • (stdSquare 0 - x); set u₂ := L₂⁻¹ • (stdSquare 1 - x)
    have hin : inner ℝ u₁ u₂ = (h ^ 2 - a * b) / (L₁ * L₂) := by
      rw [inner_fin2]; simp only [u₁, u₂, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        stdSquare_zero, stdSquare_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hL₁_pos.ne', hL₂_pos.ne']; ring
    have har : areaForm u₂ u₁ = 2 * h / (L₁ * L₂) := by
      rw [stdPlaneOrientation_areaForm_apply]; simp only [u₁, u₂, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul, stdSquare_zero, stdSquare_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hL₁_pos.ne', hL₂_pos.ne']; ring
    rw [hin, har]; field_simp [hL₁_pos.ne', hL₂_pos.ne', (by linarith : h ≠ 0)]; ring
  obtain ⟨hs_pos, hy_eq, hdiam, -⟩ := stdSquare_step_bounds hx1_ns
  rw [hp] at hs_pos hy_eq hdiam; rw [hL₂] at hdiam
  have hy0 : (outerLengthBilliard (stdSquare.hull ℝ) x) 0 =
      -1 - dist (stdSquare 1) (outerLengthBilliard (stdSquare.hull ℝ) x) * a / L₂ := by
    conv_lhs => rw [hy_eq]
    rw [hL₂]; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      stdSquare_one, Matrix.cons_val_zero]; ring
  have hy1 : (outerLengthBilliard (stdSquare.hull ℝ) x) 1 =
      1 - dist (stdSquare 1) (outerLengthBilliard (stdSquare.hull ℝ) x) * h / L₂ := by
    conv_lhs => rw [hy_eq]
    rw [hL₂]; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      stdSquare_one, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  exact ⟨hx1_ns, hl, hr, hccw, hp, hL₂, hL₁, hρ_eq, hs_pos, hdiam, hy0, hy1⟩

/-- Explicit formulas on the upper-left quadrant `x 0 < -1, 1 < x 1`. -/
theorem upperLeft_outerLengthBilliard {x : Plane} (hx0 : x 0 < -1) (hx1 : 1 < x 1) :
    let α := -1 - x 0; let β := x 1 - 1
    let L₁ := √((α + 2) ^ 2 + β ^ 2); let L₂ := √(α ^ 2 + (β + 2) ^ 2)
    let ρ := L₂ * (L₁ * L₂ + α * (α + 2) + β * (β + 2)) / (2 * (α + β + 2))
    let s := dist (stdSquare 2) (outerLengthBilliard (stdSquare.hull ℝ) x)
    IsOneStepNonsingular (stdSquare.hull ℝ) x ∧ leftVertex stdSquare x = 0 ∧
      rightVertex stdSquare x = 2 ∧ (∀ m : Fin 4, x ∉ counterclockwiseSideRay stdSquare m) ∧
      rightTouchPoint (stdSquare.hull ℝ) x = stdSquare 2 ∧
      dist x (stdSquare 2) = L₂ ∧ dist x (stdSquare 0) = L₁ ∧
      auxRadius (stdSquare.hull ℝ) x = ρ ∧ 0 < s ∧ |L₂ - s| ≤ 2 * √2 ∧
      (outerLengthBilliard (stdSquare.hull ℝ) x) 0 = -1 + s * α / L₂ ∧
      (outerLengthBilliard (stdSquare.hull ℝ) x) 1 = -1 - s * (β + 2) / L₂ := by
  obtain ⟨hx1_ns, hl, hr, hccw⟩ := upperLeft_props hx0 hx1
  have hp : rightTouchPoint (stdSquare.hull ℝ) x = stdSquare 2 := by
    rw [← apply_rightVertex_eq_rightTouchPoint isStrictlyPosConvex_stdSquare hx1_ns, hr]
  set α := -1 - x 0; set β := x 1 - 1
  set L₁ := √((α + 2) ^ 2 + β ^ 2); set L₂ := √(α ^ 2 + (β + 2) ^ 2)
  have hL₂ : dist x (stdSquare 2) = L₂ := by
    rw [dist_fin2_eq]; simp only [stdSquare_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1; ring
  have hL₁ : dist x (stdSquare 0) = L₁ := by
    rw [dist_fin2_eq]; simp only [stdSquare_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1; ring
  have hL₂_pos : 0 < L₂ := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _)
    (sq_pos_of_pos (by linarith)))
  have hL₁_pos : 0 < L₁ := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos (by linarith))
    (sq_nonneg _))
  have hq₁ : stdSquare 0 ∈ stdSquare.hull ℝ ∩ (leftSupportLine (stdSquare.hull ℝ) x : Set Plane) :=
    ⟨stdSquare.apply_mem_hull ℝ 0, hl ▸ apply_leftVertex_mem_leftSupportLine
      isStrictlyPosConvex_stdSquare hx1_ns.notMem⟩
  have hρ_eq : auxRadius (stdSquare.hull ℝ) x =
      L₂ * (L₁ * L₂ + α * (α + 2) + β * (β + 2)) / (2 * (α + β + 2)) := by
    rw [auxRadius_eq stdSquare.isCompact_hull (stdSquare.convex_hull ℝ)
      (hull_nonempty isStrictlyPosConvex_stdSquare) hx1_ns.notMem hq₁, hp, hL₂, hL₁]
    set u₁ := L₁⁻¹ • (stdSquare 0 - x); set u₂ := L₂⁻¹ • (stdSquare 2 - x)
    have hin : inner ℝ u₁ u₂ = (α * (α + 2) + β * (β + 2)) / (L₁ * L₂) := by
      rw [inner_fin2]; simp only [u₁, u₂, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        stdSquare_zero, stdSquare_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hL₁_pos.ne', hL₂_pos.ne']; ring
    have har : areaForm u₂ u₁ = 2 * (α + β + 2) / (L₁ * L₂) := by
      rw [stdPlaneOrientation_areaForm_apply]; simp only [u₁, u₂, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul, stdSquare_zero, stdSquare_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hL₁_pos.ne', hL₂_pos.ne']; ring
    rw [hin, har]; field_simp [hL₁_pos.ne', hL₂_pos.ne', (by linarith : α + β + 2 ≠ 0)]; ring
  obtain ⟨hs_pos, hy_eq, hdiam, -⟩ := stdSquare_step_bounds hx1_ns
  rw [hp] at hs_pos hy_eq hdiam; rw [hL₂] at hdiam
  have hy0 : (outerLengthBilliard (stdSquare.hull ℝ) x) 0 =
      -1 + dist (stdSquare 2) (outerLengthBilliard (stdSquare.hull ℝ) x) * α / L₂ := by
    conv_lhs => rw [hy_eq]
    rw [hL₂]; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      stdSquare_two, Matrix.cons_val_zero]; ring
  have hy1 : (outerLengthBilliard (stdSquare.hull ℝ) x) 1 =
      -1 - dist (stdSquare 2) (outerLengthBilliard (stdSquare.hull ℝ) x) * (β + 2) / L₂ := by
    conv_lhs => rw [hy_eq]
    rw [hL₂]; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      stdSquare_two, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  exact ⟨hx1_ns, hl, hr, hccw, hp, hL₂, hL₁, hρ_eq, hs_pos, hdiam, hy0, hy1⟩

private lemma bounded_base_012 : squarePieceDomain 0 1 2 ⊆ Metric.ball 0 9 := by
  intro x hx; rcases mem_squarePieceDomain_iff.mp hx with ⟨⟨hx1, hx2, hccw⟩, hl, hr, hk⟩
  have hlw := mem_leftVertexWedge_stdSquare_zero_iff.mp
    ((mem_leftVertexWedge_iff_leftVertex_eq isStrictlyPosConvex_stdSquare).mpr ⟨hx1.notMem, hl⟩)
  have hrw := (mem_rightVertexWedge_stdSquare_iff 1 x).mp
    ((mem_rightVertexWedge_iff_rightVertex_eq isStrictlyPosConvex_stdSquare).mpr ⟨hx1, hr⟩)
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hrw
  have hx0_lt : x 0 < 1 := hlw.1.lt_of_ne fun heq ↦
    hccw 3 (mem_counterclockwiseSideRay_stdSquare_three_iff.mpr ⟨heq, hrw.2⟩)
  have hx1_lt : x 1 < 8 := by
    by_contra hge; push Not at hge
    obtain ⟨_, _, _, _, _, _, _, _, _, hdiam, _, hy1⟩ :=
      topStrip_outerLengthBilliard hrw.1 hx0_lt hrw.2
    set a := x 0 + 1; set h := x 1 - 1; set L₂ := √(a ^ 2 + h ^ 2)
    set s := dist (stdSquare 1) (outerLengthBilliard (stdSquare.hull ℝ) x)
    have hL₂_pos : 0 < L₂ := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _)
      (sq_pos_of_pos (by linarith)))
    have hL₂_ge : h ≤ L₂ := (sq_le_sq₀ (by linarith) hL₂_pos.le).mp
      (by rw [Real.sq_sqrt (by positivity)]; nlinarith [sq_nonneg a])
    have hL₂_lt : L₂ < h + 1 := (sq_lt_sq₀ hL₂_pos.le (by linarith)).mp
      (by rw [Real.sq_sqrt (by positivity)]; nlinarith)
    have h3 : 2 * √2 < 3 := (sq_lt_sq₀ (by positivity) (by norm_num)).mp
      (by rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num)
    have hs_gt : h - 3 < s := by linarith [(abs_sub_le_iff.mp hdiam).1]
    have hyw := (mem_rightVertexWedge_stdSquare_iff 2
      (outerLengthBilliard (stdSquare.hull ℝ) x)).mp
      ((mem_rightVertexWedge_iff_rightVertex_eq isStrictlyPosConvex_stdSquare).mpr ⟨hx2, hk⟩)
    simp only [Matrix.cons_val_two] at hyw
    have hsh : s * h < 2 * L₂ := (div_lt_iff₀ hL₂_pos).mp (by linarith [hy1, hyw.2])
    nlinarith [mul_lt_mul_of_pos_right hs_gt (by linarith : 0 < h)]
  rw [Metric.mem_ball, dist_zero_right]
  exact (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp (by
    rw [norm_sq_fin2]; nlinarith [hrw.1, hrw.2])

private lemma isBounded_rot90_image_iff {S : Set Plane} :
    Bornology.IsBounded (rot90 '' S) ↔ Bornology.IsBounded S := by
  rw [Metric.isBounded_image_iff, Metric.isBounded_iff]; simp only [rot90.dist_map]

/-- All 4 pieces in `boundedSquareTriples` (`T₁₂₃, T₂₃₄, T₃₄₁, T₄₁₂`) are bounded. -/
theorem isBounded_squarePieceDomain_of_mem_bounded {t : Fin 4 × Fin 4 × Fin 4}
    (ht : t ∈ boundedSquareTriples) : Bornology.IsBounded (squarePieceDomain t.1 t.2.1 t.2.2) := by
  have hb0 : Bornology.IsBounded (squarePieceDomain 0 1 2) :=
    Metric.isBounded_ball.subset bounded_base_012
  have step : ∀ a b c, Bornology.IsBounded (squarePieceDomain a b c) →
      Bornology.IsBounded (squarePieceDomain (a + 1) (b + 1) (c + 1)) := fun a b c h ↦ by
    rw [squarePieceDomain_add_one]; exact isBounded_rot90_image_iff.mpr h
  have hb1 := step 0 1 2 hb0; have hb2 := step 1 2 3 hb1
  have hb3 : Bornology.IsBounded (squarePieceDomain 3 0 1) := by
    have h := step 2 3 0 hb2
    rwa [show (2 : Fin 4) + 1 = 3 by decide, show (3 : Fin 4) + 1 = 0 by decide,
      show (0 : Fin 4) + 1 = 1 by decide] at h
  fin_cases ht <;> assumption

private lemma witness_012 : !₂[(-1 / 2 : ℝ), 3 / 2] ∈ squarePieceDomain 0 1 2 := by
  set x : Plane := !₂[(-1 / 2 : ℝ), 3 / 2]
  have hx0_lo : -1 < x 0 := by simp [x]; norm_num
  have hx0_hi : x 0 < 1 := by simp [x]; norm_num
  have hx1 : 1 < x 1 := by simp [x]; norm_num
  obtain ⟨hx1_ns, hl, hr, hccw, hp, hL₂, _, hρ, hs_pos, _, hy0, hy1⟩ :=
    topStrip_outerLengthBilliard hx0_lo hx0_hi hx1
  set L₁ := √((1 - x 0) ^ 2 + (x 1 - 1) ^ 2); set L₂ := √((x 0 + 1) ^ 2 + (x 1 - 1) ^ 2)
  have hL₂_val : L₂ ^ 2 = 1 / 2 := by rw [Real.sq_sqrt (by positivity)]; simp [x]; norm_num
  have hL₁_val : L₁ ^ 2 = 5 / 2 := by rw [Real.sq_sqrt (by positivity)]; simp [x]; norm_num
  have hL₂_pos : 0 < L₂ := Real.sqrt_pos.mpr (by positivity)
  have hρ_pos : 0 < auxRadius (stdSquare.hull ℝ) x :=
    auxRadius_pos stdSquare.isCompact_hull (stdSquare.convex_hull ℝ)
      (hull_nonempty isStrictlyPosConvex_stdSquare) hx1_ns.notMem hx1_ns.not_collinear
  have hρ_lt : auxRadius (stdSquare.hull ℝ) x < L₂ := by
    rw [hρ]; have hprod : L₁ * L₂ < 3 / 2 := (sq_lt_sq₀ (mul_nonneg (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)) (by norm_num)).mp (by rw [mul_pow, hL₁_val, hL₂_val]; norm_num)
    rw [show x 0 = -1 / 2 by simp [x], show x 1 = 3 / 2 by simp [x]] at *
    have hden : 2 * ((3 / 2 : ℝ) - 1) = 1 := by norm_num
    rw [hden, div_one]; nlinarith
  obtain ⟨_, _, _, hlt⟩ := stdSquare_step_bounds hx1_ns
  have hs_lt : dist (stdSquare 1) (outerLengthBilliard (stdSquare.hull ℝ) x) < 4 * L₂ := by
    rw [← hp]; refine hlt (4 * L₂) (by positivity) fun z hz ↦ ?_
    rw [mem_hull_stdSquare_iff] at hz
    set ρ := auxRadius (stdSquare.hull ℝ) x; set u := z 0 + 1; set v := 1 - z 1
    have hu : 0 ≤ u := by linarith [(abs_le.mp hz.1).1]
    have hv : 0 ≤ v := by linarith [(abs_le.mp hz.2).2]
    have hin : inner ℝ ((dist x (stdSquare 1))⁻¹ • (stdSquare 1 - x)) (z - stdSquare 1) =
        (v - u) / (2 * L₂) := by
      rw [hL₂, inner_fin2]; simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        stdSquare_one, Matrix.cons_val_zero, Matrix.cons_val_one, show x 0 = -1 / 2 by simp [x],
        show x 1 = 3 / 2 by simp [x], show z 0 = u - 1 by dsimp [u]; ring,
        show z 1 = 1 - v by dsimp [v]; ring]
      field_simp [hL₂_pos.ne']; ring
    have har : areaForm ((dist x (stdSquare 1))⁻¹ • (stdSquare 1 - x)) (z - stdSquare 1) =
        (u + v) / (2 * L₂) := by
      rw [hL₂, stdPlaneOrientation_areaForm_apply]; simp only [PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul, stdSquare_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        show x 0 = -1 / 2 by simp [x], show x 1 = 3 / 2 by simp [x],
        show z 0 = u - 1 by dsimp [u]; ring, show z 1 = 1 - v by dsimp [v]; ring]
      field_simp [hL₂_pos.ne']; ring
    rw [hp, hin, har]; refine (mul_pos_iff_of_pos_left (by positivity : 0 < 2 * L₂)).mp ?_
    have hid : 2 * L₂ * ((2 * ρ + (u + v) / (2 * L₂)) * (4 * L₂) ^ 2 -
        2 * ρ * ((v - u) / (2 * L₂)) * (4 * L₂) - ρ ^ 2 * ((u + v) / (2 * L₂))) =
        64 * ρ * L₂ * L₂ ^ 2 + u * (16 * L₂ ^ 2 + 8 * ρ * L₂ - ρ ^ 2) +
          v * (16 * L₂ ^ 2 - 8 * ρ * L₂ - ρ ^ 2) := by
      field_simp [hL₂_pos.ne']; ring
    rw [hid, hL₂_val]
    have hρL : ρ * L₂ < 1 / 2 := by
      rw [← hL₂_val, sq]; exact mul_lt_mul_of_pos_right hρ_lt hL₂_pos
    have hρ2 : ρ ^ 2 < 1 / 2 := by
      rw [← hL₂_val]; exact (sq_lt_sq₀ hρ_pos.le hL₂_pos.le).mpr hρ_lt
    have h1 : 0 < 64 * ρ * L₂ * (1 / 2) :=
      mul_pos (mul_pos (mul_pos (by norm_num) hρ_pos) hL₂_pos) (by norm_num)
    have h2 : 0 ≤ u * (16 * (1 / 2) + 8 * ρ * L₂ - ρ ^ 2) :=
      mul_nonneg hu (by have := mul_pos hρ_pos hL₂_pos; linarith)
    have h3 : 0 ≤ v * (16 * (1 / 2) - 8 * ρ * L₂ - ρ ^ 2) := mul_nonneg hv (by linarith)
    linarith
  set y := outerLengthBilliard (stdSquare.hull ℝ) x
  have hy0_lt : y 0 < -1 := by
    rw [hy0]; have : 0 < dist (stdSquare 1) y * (x 0 + 1) / L₂ :=
      div_pos (mul_pos hs_pos (by linarith)) hL₂_pos
    linarith
  have hy1_gt : -1 < y 1 := by
    rw [hy1]; have hxv : x 1 - 1 = 1 / 2 := by simp [x]; norm_num
    have hfrac : dist (stdSquare 1) y * (x 1 - 1) / L₂ < 2 := by
      rw [div_lt_iff₀ hL₂_pos, hxv]; linarith
    linarith
  have hyw := (mem_rightVertexWedge_iff_rightVertex_eq isStrictlyPosConvex_stdSquare).mp
    ((mem_rightVertexWedge_stdSquare_iff 2 y).mpr ⟨hy0_lt, hy1_gt⟩)
  exact ⟨⟨hx1_ns, hyw.1, hccw⟩, hl, hr, hyw.2⟩

private lemma ray_013 {t : ℝ} (ht : 10 ≤ t) : !₂[(0 : ℝ), t] ∈ squarePieceDomain 0 1 3 := by
  set x : Plane := !₂[(0 : ℝ), t]
  have hx0_lo : -1 < x 0 := by simp [x]
  have hx0_hi : x 0 < 1 := by simp [x]
  have hx1 : 1 < x 1 := by simp [x]; linarith
  obtain ⟨hx1_ns, hl, hr, hccw, _, _, _, _, hs_pos, hdiam, hy0, hy1⟩ :=
    topStrip_outerLengthBilliard hx0_lo hx0_hi hx1
  set h := x 1 - 1; set L₂ := √((x 0 + 1) ^ 2 + h ^ 2)
  set s := dist (stdSquare 1) (outerLengthBilliard (stdSquare.hull ℝ) x)
  have hh : 9 ≤ h := by simp [h, x]; linarith
  have hL₂_pos : 0 < L₂ := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _)
    (sq_pos_of_pos (by linarith)))
  have hL₂_ge : h ≤ L₂ := (sq_le_sq₀ (by linarith) hL₂_pos.le).mp
    (by rw [Real.sq_sqrt (by positivity)]; nlinarith [sq_nonneg (x 0 + 1)])
  have hL₂_lt : L₂ < h + 1 := (sq_lt_sq₀ hL₂_pos.le (by linarith)).mp
    (by rw [Real.sq_sqrt (by positivity), show x 0 = 0 by simp [x]]; nlinarith)
  have h3 : 2 * √2 < 3 := (sq_lt_sq₀ (by positivity) (by norm_num)).mp
    (by rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num)
  have hs_gt : h - 3 < s := by linarith [(abs_sub_le_iff.mp hdiam).1]
  have hy0_lt : (outerLengthBilliard (stdSquare.hull ℝ) x) 0 < 1 := by
    rw [hy0]; have : 0 < s * (x 0 + 1) / L₂ := div_pos (mul_pos hs_pos (by linarith)) hL₂_pos
    linarith
  have hy1_lt : (outerLengthBilliard (stdSquare.hull ℝ) x) 1 < -1 := by
    rw [hy1]; have hsh : 2 * L₂ < s * h := by
      nlinarith [mul_lt_mul_of_pos_right hs_gt (by linarith : 0 < h)]
    linarith [(lt_div_iff₀ hL₂_pos).mpr hsh]
  have hyw := (mem_rightVertexWedge_iff_rightVertex_eq isStrictlyPosConvex_stdSquare).mp
    ((mem_rightVertexWedge_stdSquare_iff 3 (outerLengthBilliard (stdSquare.hull ℝ) x)).mpr
      ⟨hy0_lt, hy1_lt⟩)
  exact ⟨⟨hx1_ns, hyw.1, hccw⟩, hl, hr, hyw.2⟩

private lemma ray_020 {t : ℝ} (ht : 10 ≤ t) : !₂[-t, (3 / 2 : ℝ)] ∈ squarePieceDomain 0 2 0 := by
  set x : Plane := !₂[-t, (3 / 2 : ℝ)]
  have hx0 : x 0 < -1 := by simp [x]; linarith
  have hx1 : 1 < x 1 := by simp [x]; norm_num
  obtain ⟨hx1_ns, hl, hr, hccw, _, _, _, _, hs_pos, hdiam, hy0, hy1⟩ :=
    upperLeft_outerLengthBilliard hx0 hx1
  set α := -1 - x 0; set β := x 1 - 1; set L₂ := √(α ^ 2 + (β + 2) ^ 2)
  set s := dist (stdSquare 2) (outerLengthBilliard (stdSquare.hull ℝ) x)
  have hα : 9 ≤ α := by simp [α, x]; linarith
  have hβ : β = 1 / 2 := by simp [β, x]; norm_num
  have hL₂_pos : 0 < L₂ := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos (by linarith))
    (sq_nonneg _))
  have hL₂_ge : α ≤ L₂ := (sq_le_sq₀ (by linarith) hL₂_pos.le).mp
    (by rw [Real.sq_sqrt (by positivity)]; nlinarith [sq_nonneg (β + 2)])
  have hL₂_lt : L₂ < α + 1 := (sq_lt_sq₀ hL₂_pos.le (by linarith)).mp
    (by rw [Real.sq_sqrt (by positivity), hβ]; nlinarith)
  have h3 : 2 * √2 < 3 := (sq_lt_sq₀ (by positivity) (by norm_num)).mp
    (by rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num)
  have hs_gt : α - 3 < s := by linarith [(abs_sub_le_iff.mp hdiam).1]
  have hy0_gt : 1 < (outerLengthBilliard (stdSquare.hull ℝ) x) 0 := by
    rw [hy0]; have hsα : 2 * L₂ < s * α := by
      nlinarith [mul_lt_mul_of_pos_right hs_gt (by linarith : 0 < α)]
    linarith [(lt_div_iff₀ hL₂_pos).mpr hsα]
  have hy1_lt : (outerLengthBilliard (stdSquare.hull ℝ) x) 1 < 1 := by
    rw [hy1]; have : 0 < s * (β + 2) / L₂ := div_pos (mul_pos hs_pos (by linarith)) hL₂_pos
    linarith
  have hyw := (mem_rightVertexWedge_iff_rightVertex_eq isStrictlyPosConvex_stdSquare).mp
    ((mem_rightVertexWedge_stdSquare_iff 0 (outerLengthBilliard (stdSquare.hull ℝ) x)).mpr
      ⟨hy0_gt, hy1_lt⟩)
  exact ⟨⟨hx1_ns, hyw.1, hccw⟩, hl, hr, hyw.2⟩

private lemma ray_023 {t : ℝ} (ht : 3 / 2 ≤ t) : !₂[(-3 : ℝ), t] ∈ squarePieceDomain 0 2 3 := by
  set x : Plane := !₂[(-3 : ℝ), t]
  have hx0 : x 0 < -1 := by simp [x]
  have hx1 : 1 < x 1 := by simp [x]; linarith
  obtain ⟨hx1_ns, hl, hr, hccw, hp, hL₂, _, hρ, hs_pos, _, hy0, hy1⟩ :=
    upperLeft_outerLengthBilliard hx0 hx1
  set α := -1 - x 0; set β := x 1 - 1; set γ := β + 2
  set L₁ := √((α + 2) ^ 2 + β ^ 2); set L₂ := √(α ^ 2 + γ ^ 2)
  have hα : α = 2 := by simp [α, x]; norm_num
  have hγ : 5 / 2 ≤ γ := by simp [γ, β, x]; linarith
  have hL₂_pos : 0 < L₂ := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos (by linarith))
    (sq_nonneg _))
  have hL₂_sq : L₂ ^ 2 = 4 + γ ^ 2 := by
    dsimp only [L₂]; rw [Real.sq_sqrt (by positivity), hα]; ring
  have hρ_pos : 0 < auxRadius (stdSquare.hull ℝ) x :=
    auxRadius_pos stdSquare.isCompact_hull (stdSquare.convex_hull ℝ)
      (hull_nonempty isStrictlyPosConvex_stdSquare) hx1_ns.notMem hx1_ns.not_collinear
  have hρ_lt : auxRadius (stdSquare.hull ℝ) x < γ * L₂ := by
    rw [hρ]; have hprod : L₁ * L₂ < γ ^ 2 + 6 * γ - 8 := (sq_lt_sq₀ (mul_nonneg (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)) (by nlinarith)).mp (by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hα,
        show β = γ - 2 by ring]
      have : 0 < 4 * γ ^ 2 - γ - 20 := by nlinarith
      nlinarith)
    refine (div_lt_iff₀ (by linarith : 0 < 2 * (α + β + 2))).mpr ?_
    rw [hα, show β = γ - 2 by ring]; nlinarith
  obtain ⟨_, _, _, hlt⟩ := stdSquare_step_bounds hx1_ns
  have hs_lt : dist (stdSquare 2) (outerLengthBilliard (stdSquare.hull ℝ) x) < L₂ := by
    rw [← hp]; refine hlt L₂ hL₂_pos fun z hz ↦ ?_
    rw [mem_hull_stdSquare_iff] at hz
    set ρ := auxRadius (stdSquare.hull ℝ) x; set u := z 0 + 1; set v := z 1 + 1
    have hu0 : 0 ≤ u := by linarith [(abs_le.mp hz.1).1]
    have hu2 : u ≤ 2 := by linarith [(abs_le.mp hz.1).2]
    have hv0 : 0 ≤ v := by linarith [(abs_le.mp hz.2).1]
    have hin : inner ℝ ((dist x (stdSquare 2))⁻¹ • (stdSquare 2 - x)) (z - stdSquare 2) =
        (2 * u - γ * v) / L₂ := by
      rw [hL₂, inner_fin2]; simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        stdSquare_two, Matrix.cons_val_zero, Matrix.cons_val_one, show x 0 = -3 by simp [x],
        show z 0 = u - 1 by dsimp [u]; ring, show z 1 = v - 1 by dsimp [v]; ring]
      dsimp only [γ, β]; field_simp [hL₂_pos.ne']; ring
    have har : areaForm ((dist x (stdSquare 2))⁻¹ • (stdSquare 2 - x)) (z - stdSquare 2) =
        (2 * v + γ * u) / L₂ := by
      rw [hL₂, stdPlaneOrientation_areaForm_apply]; simp only [PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul, stdSquare_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        show x 0 = -3 by simp [x], show z 0 = u - 1 by dsimp [u]; ring,
        show z 1 = v - 1 by dsimp [v]; ring]
      dsimp only [γ, β]; field_simp [hL₂_pos.ne']; ring
    rw [hp, hin, har]; refine (mul_pos_iff_of_pos_left hL₂_pos).mp ?_
    set G := ρ * (γ * L₂ - ρ) + L₂ ^ 2
    have hG : 0 < G := add_pos (mul_pos hρ_pos (sub_pos.mpr hρ_lt)) (sq_pos_of_pos hL₂_pos)
    have hid : L₂ * ((2 * ρ + (2 * v + γ * u) / L₂) * L₂ ^ 2 -
        2 * ρ * ((2 * u - γ * v) / L₂) * L₂ - ρ ^ 2 * ((2 * v + γ * u) / L₂)) =
        2 * v * G + (2 - u) * (ρ * L₂ ^ 3) + u * γ * G + u * ρ * L₂ * (L₂ ^ 2 - (4 + γ ^ 2)) := by
      dsimp [G]; field_simp [hL₂_pos.ne']; ring
    rw [hid, sub_eq_zero.mpr hL₂_sq, mul_zero, add_zero]
    have hρL3 : 0 < ρ * L₂ ^ 3 := mul_pos hρ_pos (pow_pos hL₂_pos 3)
    have hvG : 0 ≤ 2 * v * G := mul_nonneg (mul_nonneg (by norm_num) hv0) hG.le
    rcases le_or_gt u 1 with hu1 | hu1
    · have hA : 0 < (2 - u) * (ρ * L₂ ^ 3) := mul_pos (by linarith) hρL3
      have hB : 0 ≤ u * γ * G := mul_nonneg (mul_nonneg hu0 (by linarith)) hG.le
      linarith
    · have hA : 0 ≤ (2 - u) * (ρ * L₂ ^ 3) := mul_nonneg (by linarith) hρL3.le
      have hB : 0 < u * γ * G := mul_pos (mul_pos (by linarith) (by linarith)) hG
      linarith
  set y := outerLengthBilliard (stdSquare.hull ℝ) x
  have hy0_lt : y 0 < 1 := by
    rw [hy0]; have : dist (stdSquare 2) y * α / L₂ < 2 := by
      rw [div_lt_iff₀ hL₂_pos, hα]
      have hlt2 := mul_lt_mul_of_pos_right hs_lt (by norm_num : (0 : ℝ) < 2)
      linarith
    linarith
  have hy1_lt : y 1 < -1 := by
    rw [hy1]; have : 0 < dist (stdSquare 2) y * γ / L₂ :=
      div_pos (mul_pos hs_pos (by linarith)) hL₂_pos
    linarith
  have hyw := (mem_rightVertexWedge_iff_rightVertex_eq isStrictlyPosConvex_stdSquare).mp
    ((mem_rightVertexWedge_stdSquare_iff 3 y).mpr ⟨hy0_lt, hy1_lt⟩)
  exact ⟨⟨hx1_ns, hyw.1, hccw⟩, hl, hr, hyw.2⟩

/-- All 16 pieces in `realizedSquareTriples` are nonempty. -/
theorem nonempty_squarePieceDomain_of_mem_realized {t : Fin 4 × Fin 4 × Fin 4}
    (ht : t ∈ realizedSquareTriples) : (squarePieceDomain t.1 t.2.1 t.2.2).Nonempty := by
  have step : ∀ a b c : Fin 4, (squarePieceDomain a b c).Nonempty →
      (squarePieceDomain (a + 1) (b + 1) (c + 1)).Nonempty := by
    rintro a b c ⟨x, hx⟩; exact ⟨rot90 x, rot90_mem_squarePieceDomain_iff.mpr hx⟩
  have shift : ∀ (s a b c : Fin 4), (squarePieceDomain a b c).Nonempty →
      (squarePieceDomain (a + s) (b + s) (c + s)).Nonempty := fun s a b c h ↦ by
    fin_cases s
    · simpa using h
    · simpa using step _ _ _ h
    · simpa [add_assoc] using step _ _ _ (step _ _ _ h)
    · simpa [add_assoc] using step _ _ _ (step _ _ _ (step _ _ _ h))
  rcases Finset.mem_biUnion.mp ht with ⟨s, -, hs⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact shift s 0 1 2 ⟨_, witness_012⟩
  · exact shift s 0 1 3 ⟨_, ray_013 le_rfl⟩
  · exact shift s 0 2 0 ⟨_, ray_020 le_rfl⟩
  · exact shift s 0 2 3 ⟨_, ray_023 le_rfl⟩

private lemma not_isBounded_of_coord_ray {S : Set Plane} {i : Fin 2}
    (hray : ∀ C : ℝ, ∃ x ∈ S, C < |x i|) : ¬ Bornology.IsBounded S := by
  intro hb; obtain ⟨R, hR⟩ := hb.exists_norm_le; obtain ⟨x, hxS, hxR⟩ := hray R
  linarith [(Real.norm_eq_abs (x i) ▸ PiLp.norm_apply_le x i).trans (hR x hxS)]

/-- All 12 pieces in `realizedSquareTriples \ boundedSquareTriples` are unbounded. -/
theorem not_isBounded_squarePieceDomain_of_mem_sdiff {t : Fin 4 × Fin 4 × Fin 4}
    (ht : t ∈ realizedSquareTriples \ boundedSquareTriples) :
    ¬ Bornology.IsBounded (squarePieceDomain t.1 t.2.1 t.2.2) := by
  have step : ∀ a b c : Fin 4, ¬ Bornology.IsBounded (squarePieceDomain a b c) →
      ¬ Bornology.IsBounded (squarePieceDomain (a + 1) (b + 1) (c + 1)) := fun a b c hnu hb ↦ by
    rw [squarePieceDomain_add_one] at hb; exact hnu (isBounded_rot90_image_iff.mp hb)
  have shift : ∀ (s a b c : Fin 4), ¬ Bornology.IsBounded (squarePieceDomain a b c) →
      ¬ Bornology.IsBounded (squarePieceDomain (a + s) (b + s) (c + s)) := fun s a b c h ↦ by
    fin_cases s
    · simpa using h
    · simpa using step _ _ _ h
    · simpa [add_assoc] using step _ _ _ (step _ _ _ h)
    · simpa [add_assoc] using step _ _ _ (step _ _ _ (step _ _ _ h))
  have hu013 : ¬ Bornology.IsBounded (squarePieceDomain 0 1 3) :=
    not_isBounded_of_coord_ray (i := 1) fun C ↦
      ⟨!₂[(0 : ℝ), max 10 (C + 1)], ray_013 (le_max_left _ _), by
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [abs_of_pos (by positivity)]; exact lt_of_lt_of_le (lt_add_one C) (le_max_right _ _)⟩
  have hu020 : ¬ Bornology.IsBounded (squarePieceDomain 0 2 0) :=
    not_isBounded_of_coord_ray (i := 0) fun C ↦
      ⟨!₂[-max 10 (C + 1), (3 / 2 : ℝ)], ray_020 (le_max_left _ _), by
        simp only [Matrix.cons_val_zero, abs_neg]
        rw [abs_of_pos (by positivity)]; exact lt_of_lt_of_le (lt_add_one C) (le_max_right _ _)⟩
  have hu023 : ¬ Bornology.IsBounded (squarePieceDomain 0 2 3) :=
    not_isBounded_of_coord_ray (i := 1) fun C ↦
      ⟨!₂[(-3 : ℝ), max (3 / 2) (C + 1)], ray_023 (le_max_left _ _), by
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [abs_of_pos (by positivity)]; exact lt_of_lt_of_le (lt_add_one C) (le_max_right _ _)⟩
  rcases Finset.mem_sdiff.mp ht with ⟨htR, htB⟩; rcases Finset.mem_biUnion.mp htR with ⟨s, -, hs⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exfalso; fin_cases s <;> simp [boundedSquareTriples] at htB
  · exact shift s 0 1 3 hu013
  · exact shift s 0 2 0 hu020
  · exact shift s 0 2 3 hu023

end Classification

end Papers.arxiv_2510_11869
