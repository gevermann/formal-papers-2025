module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Jeneva Clark, "Grationality, With a
   Spoon", arXiv:2508.08267 (v1), https://arxiv.org/abs/2508.08267. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.Regular.Inradius
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

import Mathlib.Analysis.Normed.Affine.Isometry

/-!
# Triangular Tiling of Congruent Isosceles Triangles

Complete geometric formalization of Lemma 2.2 (Subsection 2.6, `\label{lem:J1}`, Figures 31–32)
from L. Jeneva Clark, *Grationality, With a Spoon* (`arXiv:2508.08267v1`): `k²` (`k ≥ 1`) congruent
copies of an isosceles triangle tile a larger isosceles triangle (exact union cover and pairwise
disjoint open interiors) with the same angles and base scaled by `k`.

## Main declarations

* `Papers.«arxiv-2508.08267».affineIndependent_isosceles_verts`, `isoscelesUnitTriangle`,
  `isoscelesLargeTriangle`, `isoscelesRowTile`, `isosceles_tiling_card_eq_sq`,
  `isoscelesRowTile_congruent_unit`, `isoscelesUnitTriangle_isIsosceles`,
  `isoscelesLargeTriangle_isIsosceles`, `isoscelesLargeTriangle_base_eq`,
  `isoscelesLargeTriangle_angles_eq`, `volume_real_isoscelesLargeTriangle`: standard model.
* `Papers.«arxiv-2508.08267».isoscelesRowTile_subset_large`, `iUnion_isoscelesRowTile_eq_large`,
  `isoscelesRowTile_pairwise_disjoint_interior`, `lemma_J1_isosceles_tiling`, `lemma_J1_witness`:
  exact geometric tiling, disjoint open interiors, general Lemma 2.2, and witness.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_08267

open MeasureTheory Set
open scoped Real EuclideanGeometry

/-- Three non-collinear vertices `(0, h)`, `(-b₀ / 2, 0)`, `(b₀ / 2, 0)` with `b₀ > 0` and `h > 0`
are affinely independent in `EuclideanSpace ℝ (Fin 2)`. -/
theorem affineIndependent_isosceles_verts {b₀ h : ℝ} (hb₀ : 0 < b₀) (hh : 0 < h)
    (apex bl br : EuclideanSpace ℝ (Fin 2))
    (hap : apex = !₂[0, h]) (hbl : bl = !₂[-b₀ / 2, 0]) (hbr : br = !₂[b₀ / 2, 0]) :
    AffineIndependent ℝ ![apex, bl, br] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3), Fintype.linearIndependent_iff]
  intro g hg
  rw [show (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {⟨1, by decide⟩, ⟨2, by decide⟩} by decide,
    Finset.sum_pair (by decide)] at hg
  simp only [Matrix.cons_val_one, Matrix.cons_val_two, vsub_eq_sub, hap, hbl, hbr] at hg
  have h0 : g ⟨1, by decide⟩ * (-b₀ / 2) + g ⟨2, by decide⟩ * (b₀ / 2) = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg
  have h1 : g ⟨1, by decide⟩ * (-h) + g ⟨2, by decide⟩ * (-h) = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg
  have hg12 : g ⟨1, by decide⟩ + g ⟨2, by decide⟩ = 0 := by nlinarith
  have hg1 : g ⟨1, by decide⟩ = 0 := by nlinarith
  have hg2 : g ⟨2, by decide⟩ = 0 := by linarith
  rintro ⟨i, hi⟩; fin_cases i
  · exact absurd rfl hi
  · exact hg1
  · exact hg2

/-- Standard upright isosceles triangle in `EuclideanSpace ℝ (Fin 2)` with base `b₀ > 0` along
`y = 0` and apex `(0, h)` (`h > 0`). -/
noncomputable def isoscelesUnitTriangle {b₀ h : ℝ} (hb₀ : 0 < b₀) (hh : 0 < h) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) where
  points := ![!₂[0, h], !₂[-b₀ / 2, 0], !₂[b₀ / 2, 0]]
  independent := affineIndependent_isosceles_verts hb₀ hh _ _ _ rfl rfl rfl

/-- The vertices of `isoscelesUnitTriangle hb₀ hh`. -/
@[simp] theorem isoscelesUnitTriangle_points {b₀ h : ℝ} (hb₀ : 0 < b₀) (hh : 0 < h) :
    (isoscelesUnitTriangle hb₀ hh).points = ![!₂[0, h], !₂[-b₀ / 2, 0], !₂[b₀ / 2, 0]] := by rfl

/-- Scaled upright isosceles triangle with base `k * b₀` and height `k * h` (`k ≥ 1`). -/
noncomputable def isoscelesLargeTriangle {b₀ h : ℝ} (hb₀ : 0 < b₀) (hh : 0 < h)
    {k : ℕ} (hk : 1 ≤ k) : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  { points := ![!₂[0, (k : ℝ) * h], !₂[-((k : ℝ) * b₀) / 2, 0], !₂[((k : ℝ) * b₀) / 2, 0]]
    independent := affineIndependent_isosceles_verts
      (mul_pos hk_pos hb₀) (mul_pos hk_pos hh) _ _ _ rfl rfl rfl }

/-- The vertices of `isoscelesLargeTriangle hb₀ hh hk`. -/
@[simp] theorem isoscelesLargeTriangle_points {b₀ h : ℝ} (hb₀ : 0 < b₀) (hh : 0 < h)
    {k : ℕ} (hk : 1 ≤ k) :
    (isoscelesLargeTriangle hb₀ hh hk).points =
      ![!₂[0, (k : ℝ) * h], !₂[-((k : ℝ) * b₀) / 2, 0], !₂[((k : ℝ) * b₀) / 2, 0]] := by rfl

/-- The `(r, j)`-th congruent isosceles tile (`r < k`, `j < 2 * r + 1`) in row `r` of the
`k`-row triangular tiling of `isoscelesLargeTriangle hb₀ hh hk` (Figure 32). Even `j = 2m` gives
an upright copy of `isoscelesUnitTriangle hb₀ hh`, and odd `j = 2m + 1` gives an inverted copy. -/
noncomputable def isoscelesRowTile {b₀ h : ℝ} (hb₀ : 0 < b₀) (hh : 0 < h) (k r j : ℕ) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  if Even j then
    let e := AffineIsometryEquiv.vaddConst ℝ
      !₂[(2 * ((j / 2 : ℕ) : ℝ) - (r : ℝ)) * (b₀ / 2), ((k - r - 1 : ℕ) : ℝ) * h]
    (isoscelesUnitTriangle hb₀ hh).map e.toAffineMap e.injective
  else
    let rot := (AffineIsometryEquiv.pointReflection ℝ (0 : EuclideanSpace ℝ (Fin 2))).trans
      (AffineIsometryEquiv.vaddConst ℝ
        !₂[(2 * ((j / 2 : ℕ) : ℝ) - (r : ℝ) + 1) * (b₀ / 2), ((k - r : ℕ) : ℝ) * h])
    (isoscelesUnitTriangle hb₀ hh).map rot.toAffineMap rot.injective

/-- Unfolding identity for `isoscelesRowTile`. -/
theorem isoscelesRowTile_def {b₀ h : ℝ} (hb₀ : 0 < b₀) (hh : 0 < h) (k r j : ℕ) :
    isoscelesRowTile hb₀ hh k r j =
      if Even j then
        let e := AffineIsometryEquiv.vaddConst ℝ
          !₂[(2 * ((j / 2 : ℕ) : ℝ) - (r : ℝ)) * (b₀ / 2), ((k - r - 1 : ℕ) : ℝ) * h]
        (isoscelesUnitTriangle hb₀ hh).map e.toAffineMap e.injective
      else
        let rot := (AffineIsometryEquiv.pointReflection ℝ (0 : EuclideanSpace ℝ (Fin 2))).trans
          (AffineIsometryEquiv.vaddConst ℝ
            !₂[(2 * ((j / 2 : ℕ) : ℝ) - (r : ℝ) + 1) * (b₀ / 2), ((k - r : ℕ) : ℝ) * h])
        (isoscelesUnitTriangle hb₀ hh).map rot.toAffineMap rot.injective := by rfl

/-- **Row-Sum Identity** (Lemma 2.2, `\label{lem:J1}`, Figures 31–32): arranging `k²` items into
`k` rows of lengths `1, 3, ..., 2k - 1` accounts for `∑ r ∈ range k, (2 * r + 1) = k²` tiles. -/
theorem isosceles_tiling_card_eq_sq (k : ℕ) : ∑ r ∈ Finset.range k, (2 * r + 1) = k ^ 2 := by
  induction k with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih]; ring

/-- **Congruence of Tiles** (Lemma 2.2, `\label{lem:J1}`): every tile
`isoscelesRowTile hb₀ hh k r j` is congruent to `isoscelesUnitTriangle hb₀ hh`. -/
theorem isoscelesRowTile_congruent_unit {b₀ h : ℝ} (hb₀ : 0 < b₀) (hh : 0 < h) (k r j : ℕ) :
    ∃ e : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2),
      isoscelesRowTile hb₀ hh k r j =
        (isoscelesUnitTriangle hb₀ hh).map e.toAffineMap e.injective := by
  dsimp only [isoscelesRowTile]; split_ifs <;> exact ⟨_, rfl⟩

/-- `isoscelesUnitTriangle hb₀ hh` is isosceles with equal legs from apex `0`. -/
theorem isoscelesUnitTriangle_isIsosceles {b₀ h : ℝ} (hb₀ : 0 < b₀) (hh : 0 < h) :
    dist ((isoscelesUnitTriangle hb₀ hh).points 0) ((isoscelesUnitTriangle hb₀ hh).points 1) =
      dist ((isoscelesUnitTriangle hb₀ hh).points 0) ((isoscelesUnitTriangle hb₀ hh).points 2) := by
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
  rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]; simp [isoscelesUnitTriangle_points]; ring

/-- `isoscelesLargeTriangle hb₀ hh hk` is isosceles with equal legs from apex `0`. -/
theorem isoscelesLargeTriangle_isIsosceles {b₀ h : ℝ} (hb₀ : 0 < b₀) (hh : 0 < h)
    {k : ℕ} (hk : 1 ≤ k) :
    dist ((isoscelesLargeTriangle hb₀ hh hk).points 0)
        ((isoscelesLargeTriangle hb₀ hh hk).points 1) =
      dist ((isoscelesLargeTriangle hb₀ hh hk).points 0)
        ((isoscelesLargeTriangle hb₀ hh hk).points 2) :=
  isoscelesUnitTriangle_isIsosceles (mul_pos (Nat.cast_pos.mpr (by omega)) hb₀)
    (mul_pos (Nat.cast_pos.mpr (by omega)) hh)

/-- **Base Scaling Property** (Lemma 2.2(b), `\label{lem:J1}`): the base of
`isoscelesLargeTriangle hb₀ hh hk` has length `k` times that of `isoscelesUnitTriangle hb₀ hh`. -/
theorem isoscelesLargeTriangle_base_eq {b₀ h : ℝ} (hb₀ : 0 < b₀) (hh : 0 < h)
    {k : ℕ} (hk : 1 ≤ k) :
    dist ((isoscelesLargeTriangle hb₀ hh hk).points 1)
        ((isoscelesLargeTriangle hb₀ hh hk).points 2) =
      (k : ℝ) * dist ((isoscelesUnitTriangle hb₀ hh).points 1)
        ((isoscelesUnitTriangle hb₀ hh).points 2) := by
  have hbase : ∀ {a c : ℝ} (ha : 0 < a) (hc : 0 < c),
      dist ((isoscelesUnitTriangle ha hc).points 1) ((isoscelesUnitTriangle ha hc).points 2) = a :=
    fun {a c} ha hc ↦ (sq_eq_sq₀ dist_nonneg ha.le).mp (by
      rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [isoscelesUnitTriangle_points]; ring)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [hbase hb₀ hh]; exact hbase (mul_pos hk_pos hb₀) (mul_pos hk_pos hh)

private lemma angle_homothety_of_pos {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (c : V) {r : ℝ} (hr : 0 < r) (p₁ p₂ p₃ : V) :
    ∠ (AffineMap.homothety c r p₁) (AffineMap.homothety c r p₂) (AffineMap.homothety c r p₃) =
      ∠ p₁ p₂ p₃ := by
  have hv : ∀ x y : V, AffineMap.homothety c r x -ᵥ AffineMap.homothety c r y = r • (x -ᵥ y) :=
    fun _ _ ↦ by simp [AffineMap.homothety_apply, vsub_eq_sub, smul_sub]
  rw [EuclideanGeometry.angle, EuclideanGeometry.angle, hv, hv, InnerProductGeometry.angle,
    InnerProductGeometry.angle, inner_smul_left, inner_smul_right, norm_smul, norm_smul,
    Real.norm_of_nonneg hr.le, RCLike.conj_to_real]; congr 1
  have hr2 : r * r ≠ 0 := mul_ne_zero hr.ne' hr.ne'
  rw [show r * (r * inner ℝ (p₁ -ᵥ p₂) (p₃ -ᵥ p₂)) = (r * r) * inner ℝ (p₁ -ᵥ p₂) (p₃ -ᵥ p₂)
    by ring, show r * ‖p₁ -ᵥ p₂‖ * (r * ‖p₃ -ᵥ p₂‖) = (r * r) * (‖p₁ -ᵥ p₂‖ * ‖p₃ -ᵥ p₂‖) by ring,
    mul_div_mul_left _ _ hr2]

/-- **Angle Preservation Property** (Lemma 2.2(a), `\label{lem:J1}`): `isoscelesLargeTriangle`
has the exact same apex and base angles as `isoscelesUnitTriangle`. -/
theorem isoscelesLargeTriangle_angles_eq {b₀ h : ℝ} (hb₀ : 0 < b₀) (hh : 0 < h)
    {k : ℕ} (hk : 1 ≤ k) :
    ∠ ((isoscelesLargeTriangle hb₀ hh hk).points 1) ((isoscelesLargeTriangle hb₀ hh hk).points 0)
        ((isoscelesLargeTriangle hb₀ hh hk).points 2) =
      ∠ ((isoscelesUnitTriangle hb₀ hh).points 1) ((isoscelesUnitTriangle hb₀ hh).points 0)
        ((isoscelesUnitTriangle hb₀ hh).points 2) ∧
    ∠ ((isoscelesLargeTriangle hb₀ hh hk).points 0) ((isoscelesLargeTriangle hb₀ hh hk).points 1)
        ((isoscelesLargeTriangle hb₀ hh hk).points 2) =
      ∠ ((isoscelesUnitTriangle hb₀ hh).points 0) ((isoscelesUnitTriangle hb₀ hh).points 1)
        ((isoscelesUnitTriangle hb₀ hh).points 2) ∧
    ∠ ((isoscelesLargeTriangle hb₀ hh hk).points 0) ((isoscelesLargeTriangle hb₀ hh hk).points 2)
        ((isoscelesLargeTriangle hb₀ hh hk).points 1) =
      ∠ ((isoscelesUnitTriangle hb₀ hh).points 0) ((isoscelesUnitTriangle hb₀ hh).points 2)
        ((isoscelesUnitTriangle hb₀ hh).points 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hhom : ∀ i : Fin 3, (isoscelesLargeTriangle hb₀ hh hk).points i =
      AffineMap.homothety (0 : EuclideanSpace ℝ (Fin 2)) (k : ℝ)
        ((isoscelesUnitTriangle hb₀ hh).points i) := fun i ↦ by
    fin_cases i <;> ext j <;> fin_cases j <;>
      simp [isoscelesLargeTriangle_points, isoscelesUnitTriangle_points,
        AffineMap.homothety_apply] <;> ring
  rw [hhom 0, hhom 1, hhom 2]
  exact ⟨angle_homothety_of_pos _ hk_pos _ _ _, angle_homothety_of_pos _ hk_pos _ _ _,
    angle_homothety_of_pos _ hk_pos _ _ _⟩

/-- **Area Scaling of Tiled Triangle** (Lemma 2.2, `\label{lem:J1}`): the area of
`isoscelesLargeTriangle hb₀ hh hk` equals `k²` times the area of `isoscelesUnitTriangle hb₀ hh`. -/
theorem volume_real_isoscelesLargeTriangle {b₀ h : ℝ} (hb₀ : 0 < b₀) (hh : 0 < h)
    {k : ℕ} (hk : 1 ≤ k) :
    volume.real (isoscelesLargeTriangle hb₀ hh hk).closedInterior =
      (k : ℝ) ^ 2 * volume.real (isoscelesUnitTriangle hb₀ hh).closedInterior := by
  have harea : ∀ {a c : ℝ} (ha : 0 < a) (hc : 0 < c),
      volume.real (isoscelesUnitTriangle ha hc).closedInterior = a * c / 2 := fun {a c} ha hc ↦ by
    have hdet : (isoscelesUnitTriangle ha hc).toPolygon.signedArea
        EuclideanGeometry.stdPlaneOrientation = a * c / 2 := by
      rw [Polygon.signedArea_three, EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
      simp [isoscelesUnitTriangle_points]; ring
    rw [← Affine.Triangle.toPolygon_hull_eq_closedInterior,
      Polygon.IsStrictlyPosConvex.measureReal_hull_eq_signedArea, hdet]
    rw [Affine.Triangle.toPolygon_isStrictlyPosConvex_iff, hdet]; positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [harea hb₀ hh, show isoscelesLargeTriangle hb₀ hh hk =
    isoscelesUnitTriangle (mul_pos hk_pos hb₀) (mul_pos hk_pos hh) from rfl,
    harea (mul_pos hk_pos hb₀) (mul_pos hk_pos hh)]; ring

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private noncomputable def slantU (h : ℝ) (p : E2) : ℝ := p 1 / h
private noncomputable def slantW₁ (b₀ h : ℝ) (k : ℕ) (p : E2) : ℝ :=
  p 0 / b₀ + ((k : ℝ) - p 1 / h) / 2
private noncomputable def slantW₂ (b₀ h : ℝ) (k : ℕ) (p : E2) : ℝ :=
  -p 0 / b₀ + ((k : ℝ) - p 1 / h) / 2

private lemma slant_sum (b₀ h : ℝ) (k : ℕ) (p : E2) :
    slantU h p + slantW₁ b₀ h k p + slantW₂ b₀ h k p = (k : ℝ) := by
  dsimp only [slantU, slantW₁, slantW₂]; ring

private lemma map_points_eq (T : Affine.Triangle ℝ E2) (e : E2 ≃ᵃⁱ[ℝ] E2) (i : Fin 3) :
    (T.map e.toAffineMap e.injective).points i = e (T.points i) := rfl

private lemma closedInterior_map_eq (T : Affine.Triangle ℝ E2) (e : E2 ≃ᵃⁱ[ℝ] E2) :
    (T.map e.toAffineMap e.injective).closedInterior = e '' T.closedInterior := by
  convert Affine.Simplex.closedInterior_map T (f := e.toAffineMap) e.injective; rfl

private lemma mem_map_iff (T : Affine.Triangle ℝ E2) (e : E2 ≃ᵃⁱ[ℝ] E2) (p : E2) :
    (p ∈ (T.map e.toAffineMap e.injective).closedInterior ↔ e.symm p ∈ T.closedInterior) ∧
    (p ∈ interior (T.map e.toAffineMap e.injective).closedInterior ↔
      e.symm p ∈ interior T.closedInterior) := by
  rw [closedInterior_map_eq]
  refine ⟨⟨fun ⟨_, h, hq⟩ ↦ by simpa [← hq] using h, fun h ↦ ⟨_, h, e.apply_symm_apply p⟩⟩, ?_⟩
  change p ∈ interior (e.toHomeomorph '' T.closedInterior) ↔ _
  rw [← e.toHomeomorph.image_interior]
  exact ⟨fun ⟨_, h, hq⟩ ↦ by simpa [← hq] using h, fun h ↦ ⟨_, h, e.apply_symm_apply p⟩⟩

private lemma mem_unit_closedInterior_iff {b₀ h : ℝ} (hb₀ : 0 < b₀) (hh : 0 < h) {p : E2} :
    p ∈ (isoscelesUnitTriangle hb₀ hh).closedInterior ↔
      0 ≤ p 1 / h ∧ 0 ≤ p 0 / b₀ + (1 - p 1 / h) / 2 ∧ 0 ≤ -p 0 / b₀ + (1 - p 1 / h) / 2 := by
  have hb₀_ne : b₀ ≠ 0 := hb₀.ne'; have hh_ne : h ≠ 0 := hh.ne'
  rw [← Affine.Simplex.convexHull_eq_closedInterior, convexHull_range_eq_exists_affineCombination]
  constructor
  · rintro ⟨s, w, hwn, hws, hcomb⟩
    let c : Fin 3 → ℝ := fun i ↦ if i ∈ s then w i else 0
    have hc : ∀ i, 0 ≤ c i := fun i ↦ by dsimp [c]; split_ifs with hi; exacts [hwn i hi, le_rfl]
    have hsum : c 0 + c 1 + c 2 = 1 := by
      rw [← Fin.sum_univ_three]; dsimp [c]
      rwa [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hpt : ∑ i : Fin 3, c i • (isoscelesUnitTriangle hb₀ hh).points i = p := by
      rw [← hcomb, Finset.affineCombination_eq_linear_combination s _ w hws,
        show ∑ i : Fin 3, c i • (isoscelesUnitTriangle hb₀ hh).points i =
          ∑ i : Fin 3, if i ∈ s then w i • (isoscelesUnitTriangle hb₀ hh).points i else 0 from
          Finset.sum_congr rfl fun i _ ↦ by dsimp [c]; split_ifs <;> simp,
        ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [Fin.sum_univ_three] at hpt
    have hp0 : p 0 = (c 2 - c 1) * (b₀ / 2) := by
      have := congrArg (fun v : E2 ↦ v 0) hpt; simp [isoscelesUnitTriangle_points] at this; linarith
    have hp1 : p 1 = c 0 * h := by
      have := congrArg (fun v : E2 ↦ v 1) hpt; simp [isoscelesUnitTriangle_points] at this; linarith
    rw [show p 0 / b₀ + (1 - p 1 / h) / 2 = c 2 by rw [hp0, hp1]; field_simp; linarith,
      show -p 0 / b₀ + (1 - p 1 / h) / 2 = c 1 by rw [hp0, hp1]; field_simp; linarith,
      show p 1 / h = c 0 by rw [hp1]; field_simp]; exact ⟨hc 0, hc 2, hc 1⟩
  · rintro ⟨hu, hw1, hw2⟩
    let w : Fin 3 → ℝ := ![p 1 / h, -p 0 / b₀ + (1 - p 1 / h) / 2, p 0 / b₀ + (1 - p 1 / h) / 2]
    have hws : ∑ i : Fin 3, w i = 1 := by simp [w, Fin.sum_univ_three]; ring
    refine ⟨Finset.univ, w, fun i _ ↦ by fin_cases i <;> assumption, hws, ?_⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hws, Fin.sum_univ_three]
    ext i; fin_cases i
    · simp [w, isoscelesUnitTriangle_points]; field_simp; ring
    · simp [w, isoscelesUnitTriangle_points]; field_simp

private lemma mem_large_closedInterior_iff {b₀ h : ℝ} (hb₀ : 0 < b₀) (hh : 0 < h)
    {k : ℕ} (hk : 1 ≤ k) {p : E2} :
    p ∈ (isoscelesLargeTriangle hb₀ hh hk).closedInterior ↔
      0 ≤ slantU h p ∧ 0 ≤ slantW₁ b₀ h k p ∧ 0 ≤ slantW₂ b₀ h k p := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb₀_ne := hb₀.ne'; have hh_ne := hh.ne'; have hk_ne := hk_pos.ne'
  rw [show isoscelesLargeTriangle hb₀ hh hk =
    isoscelesUnitTriangle (mul_pos hk_pos hb₀) (mul_pos hk_pos hh) from rfl,
    mem_unit_closedInterior_iff (mul_pos hk_pos hb₀) (mul_pos hk_pos hh),
    show p 0 / ((k : ℝ) * b₀) + (1 - p 1 / ((k : ℝ) * h)) / 2 = slantW₁ b₀ h k p / (k : ℝ) by
      dsimp [slantW₁]; field_simp,
    show -p 0 / ((k : ℝ) * b₀) + (1 - p 1 / ((k : ℝ) * h)) / 2 = slantW₂ b₀ h k p / (k : ℝ) by
      dsimp [slantW₂]; field_simp,
    show p 1 / ((k : ℝ) * h) = slantU h p / (k : ℝ) by dsimp [slantU]; field_simp,
    div_nonneg_iff, div_nonneg_iff, div_nonneg_iff]
  exact ⟨by rintro ⟨ha | ha, hb | hb, hc | hc⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩,
    fun ⟨ha, hb, hc⟩ ↦ ⟨Or.inl ⟨ha, hk_pos.le⟩, Or.inl ⟨hb, hk_pos.le⟩, Or.inl ⟨hc, hk_pos.le⟩⟩⟩

private lemma slant_even_coords {b₀ h : ℝ} (hb₀ : 0 < b₀) (hh : 0 < h)
    {k r j : ℕ} (hr : r < k) (p : E2) :
    let q := (AffineIsometryEquiv.vaddConst ℝ
      !₂[(2 * ((j / 2 : ℕ) : ℝ) - (r : ℝ)) * (b₀ / 2), ((k - r - 1 : ℕ) : ℝ) * h]).symm p
    q 1 / h = slantU h p - ((k : ℝ) - (r : ℝ) - 1) ∧
    q 0 / b₀ + (1 - q 1 / h) / 2 = slantW₁ b₀ h k p - ((j / 2 : ℕ) : ℝ) ∧
    -q 0 / b₀ + (1 - q 1 / h) / 2 = slantW₂ b₀ h k p - ((r : ℝ) - ((j / 2 : ℕ) : ℝ)) := by
  have hb₀_ne : b₀ ≠ 0 := hb₀.ne'; have hh_ne : h ≠ 0 := hh.ne'; have hr1 : r + 1 ≤ k := hr
  have hkr : ((k - r - 1 : ℕ) : ℝ) = (k : ℝ) - (r : ℝ) - 1 := by
    rw [Nat.sub_sub, Nat.cast_sub hr1, Nat.cast_add, Nat.cast_one]; ring
  dsimp only [slantU, slantW₁, slantW₂]
  simp only [AffineIsometryEquiv.coe_vaddConst_symm, vsub_eq_sub, PiLp.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, hkr]
  exact ⟨by field_simp, by field_simp; ring, by field_simp; ring⟩

private lemma slant_odd_coords {b₀ h : ℝ} (hb₀ : 0 < b₀) (hh : 0 < h)
    {k r j : ℕ} (hr : r < k) (p : E2) :
    let q := ((AffineIsometryEquiv.pointReflection ℝ (0 : E2)).trans
      (AffineIsometryEquiv.vaddConst ℝ
        !₂[(2 * ((j / 2 : ℕ) : ℝ) - (r : ℝ) + 1) * (b₀ / 2), ((k - r : ℕ) : ℝ) * h])).symm p
    q 1 / h = ((k : ℝ) - (r : ℝ)) - slantU h p ∧
    q 0 / b₀ + (1 - q 1 / h) / 2 = (((j / 2 : ℕ) : ℝ) + 1) - slantW₁ b₀ h k p ∧
    -q 0 / b₀ + (1 - q 1 / h) / 2 = ((r : ℝ) - ((j / 2 : ℕ) : ℝ)) - slantW₂ b₀ h k p := by
  intro q; have hb₀_ne : b₀ ≠ 0 := hb₀.ne'; have hh_ne : h ≠ 0 := hh.ne'
  have hkr : ((k - r : ℕ) : ℝ) = (k : ℝ) - (r : ℝ) := Nat.cast_sub hr.le
  set s : E2 := !₂[(2 * ((j / 2 : ℕ) : ℝ) - (r : ℝ) + 1) * (b₀ / 2), ((k - r : ℕ) : ℝ) * h]
  have hq : q = s - p := by
    change (AffineIsometryEquiv.pointReflection ℝ (0 : E2)).symm
      ((AffineIsometryEquiv.vaddConst ℝ s).symm p) = s - p
    rw [AffineIsometryEquiv.coe_vaddConst_symm, AffineIsometryEquiv.pointReflection_symm,
      AffineIsometryEquiv.pointReflection_apply]; simp [vsub_eq_sub, vadd_eq_add]
  rw [hq]; dsimp only [s, slantU, slantW₁, slantW₂]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hkr]
  exact ⟨by field_simp, by field_simp; ring, by field_simp; ring⟩

private lemma mem_rowTile_even_iff {b₀ h : ℝ} (hb₀ : 0 < b₀) (hh : 0 < h)
    {k r j : ℕ} (hr : r < k) (hev : Even j) {p : E2} :
    p ∈ (isoscelesRowTile hb₀ hh k r j).closedInterior ↔
      (k : ℝ) - (r : ℝ) - 1 ≤ slantU h p ∧ ((j / 2 : ℕ) : ℝ) ≤ slantW₁ b₀ h k p ∧
      (r : ℝ) - ((j / 2 : ℕ) : ℝ) ≤ slantW₂ b₀ h k p := by
  rw [isoscelesRowTile_def, ite_eq_left_iff.mpr fun h' ↦ absurd hev h', (mem_map_iff _ _ p).1,
    mem_unit_closedInterior_iff hb₀ hh]
  rcases slant_even_coords hb₀ hh hr p with ⟨h1, h2, h3⟩; rw [h2, h3, h1]; simp only [sub_nonneg]

private lemma mem_rowTile_odd_iff {b₀ h : ℝ} (hb₀ : 0 < b₀) (hh : 0 < h)
    {k r j : ℕ} (hr : r < k) (hodd : ¬ Even j) {p : E2} :
    p ∈ (isoscelesRowTile hb₀ hh k r j).closedInterior ↔
      slantU h p ≤ (k : ℝ) - (r : ℝ) ∧ slantW₁ b₀ h k p ≤ ((j / 2 : ℕ) : ℝ) + 1 ∧
      slantW₂ b₀ h k p ≤ (r : ℝ) - ((j / 2 : ℕ) : ℝ) := by
  rw [isoscelesRowTile_def, ite_eq_right_iff.mpr fun h' ↦ absurd h' hodd, (mem_map_iff _ _ p).1,
    mem_unit_closedInterior_iff hb₀ hh]
  rcases slant_odd_coords hb₀ hh hr p with ⟨h1, h2, h3⟩; rw [h2, h3, h1]; simp only [sub_nonneg]

/-- Every tile in the `k`-row triangular tiling lies inside `isoscelesLargeTriangle hb₀ hh hk`. -/
theorem isoscelesRowTile_subset_large {b₀ h : ℝ} (hb₀ : 0 < b₀) (hh : 0 < h)
    {k : ℕ} (hk : 1 ≤ k) {r j : ℕ} (hr : r < k) (hj : j < 2 * r + 1) :
    (isoscelesRowTile hb₀ hh k r j).closedInterior ⊆
      (isoscelesLargeTriangle hb₀ hh hk).closedInterior := by
  intro p hp; rw [mem_large_closedInterior_iff hb₀ hh hk]
  have hrk : (r : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hr
  have hm0 : (0 : ℝ) ≤ ((j / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  by_cases hev : Even j
  · rw [mem_rowTile_even_iff hb₀ hh hr hev] at hp
    have hmr : ((j / 2 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show j / 2 ≤ r by omega)
    exact ⟨by linarith, by linarith, by linarith⟩
  · rw [mem_rowTile_odd_iff hb₀ hh hr hev] at hp
    have hmr : ((j / 2 : ℕ) : ℝ) + 1 ≤ (r : ℝ) := by
      rcases Nat.even_or_odd j with h1 | ⟨_, rfl⟩
      · exact absurd h1 hev
      · exact_mod_cast (show _ / 2 + 1 ≤ r by omega)
    have hs := slant_sum b₀ h k p; exact ⟨by linarith, by linarith, by linarith⟩

private lemma floor_min_bounds {N : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hxN : x ≤ (N : ℝ) + 1) :
    min N ⌊x⌋₊ ≤ N ∧ ((min N ⌊x⌋₊ : ℕ) : ℝ) ≤ x ∧ x ≤ ((min N ⌊x⌋₊ : ℕ) : ℝ) + 1 := by
  refine ⟨min_le_left _ _, ?_, ?_⟩ <;> by_cases h : ⌊x⌋₊ ≤ N
  · rw [min_eq_right h]; exact Nat.floor_le hx0
  · rw [min_eq_left (by omega)]
    have : ((N + 1 : ℕ) : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast (show N + 1 ≤ ⌊x⌋₊ by omega)
    linarith [Nat.floor_le hx0, Nat.cast_add (R := ℝ) N 1, Nat.cast_one (R := ℝ)]
  · rw [min_eq_right h]; exact (Nat.lt_floor_add_one x).le
  · rw [min_eq_left (by omega)]; exact hxN

/-- **Exact Geometric Cover** (Lemma 2.2, `\label{lem:J1}`, Figure 32): the union of the `k²`
congruent tiles `isoscelesRowTile hb₀ hh k r j` (`r < k`, `j < 2 * r + 1`) equals
`(isoscelesLargeTriangle hb₀ hh hk).closedInterior`. -/
theorem iUnion_isoscelesRowTile_eq_large {b₀ h : ℝ} (hb₀ : 0 < b₀) (hh : 0 < h)
    {k : ℕ} (hk : 1 ≤ k) :
    (⋃ (p : Σ r : Fin k, Fin (2 * r.1 + 1)),
      (isoscelesRowTile hb₀ hh k p.1.1 p.2.1).closedInterior) =
      (isoscelesLargeTriangle hb₀ hh hk).closedInterior := by
  refine Set.Subset.antisymm
    (Set.iUnion_subset fun q ↦ isoscelesRowTile_subset_large hb₀ hh hk q.1.2 q.2.2) fun p hp ↦ ?_
  rw [mem_large_closedInterior_iff hb₀ hh hk] at hp; rcases hp with ⟨hu, hw1, hw2⟩
  have hs := slant_sum b₀ h k p
  have hk1 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by rw [Nat.cast_sub hk, Nat.cast_one]; ring
  set r : ℕ := min (k - 1) ⌊(k : ℝ) - slantU h p⌋₊
  rcases floor_min_bounds (N := k - 1) (x := (k : ℝ) - slantU h p) (by linarith) (by linarith)
    with ⟨hr_le, hr_lo, hr_hi⟩
  have hr_lt : r < k := by omega
  set m : ℕ := min r ⌊slantW₁ b₀ h k p⌋₊
  rcases floor_min_bounds (N := r) (x := slantW₁ b₀ h k p) hw1 (by linarith)
    with ⟨hm_le, hm_lo, hm_hi⟩
  by_cases hcase : (r : ℝ) - (m : ℝ) ≤ slantW₂ b₀ h k p
  · refine Set.mem_iUnion.mpr ⟨⟨⟨r, hr_lt⟩, ⟨2 * m, by dsimp; omega⟩⟩, ?_⟩
    rw [mem_rowTile_even_iff hb₀ hh hr_lt (even_two_mul m), Nat.mul_div_right m two_pos]
    exact ⟨by linarith, hm_lo, hcase⟩
  · push Not at hcase
    have hm_lt_r : m < r := by exact_mod_cast (show (m : ℝ) < (r : ℝ) by linarith)
    refine Set.mem_iUnion.mpr ⟨⟨⟨r, hr_lt⟩, ⟨2 * m + 1, by dsimp; omega⟩⟩, ?_⟩
    rw [mem_rowTile_odd_iff hb₀ hh hr_lt (Nat.not_even_iff_odd.mpr ⟨m, rfl⟩),
      show (2 * m + 1) / 2 = m by omega]; exact ⟨by linarith, hm_hi, hcase.le⟩

private lemma lt_of_mem_interior_of_subset_le {S : Set E2} {p : E2} (hp : p ∈ interior S)
    {f : E2 → ℝ} {c : ℝ} (hS : ∀ q ∈ S, c ≤ f q)
    (hdir : ∃ v : E2, ∀ t : ℝ, 0 < t → f (p + t • v) < f p) : c < f p := by
  by_contra hle; push Not at hle
  rcases Metric.isOpen_iff.mp isOpen_interior p hp with ⟨ε, hε, hball⟩
  rcases hdir with ⟨v, hv⟩; set t := ε / (2 * (‖v‖ + 1)); have ht : 0 < t := by positivity
  have hmem : p + t • v ∈ Metric.ball p ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    have h2 : 0 < ‖v‖ + 1 := by positivity
    calc t * ‖v‖ < t * (‖v‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one ‖v‖) ht
      _ = ε / 2 := by dsimp only [t]; field_simp
      _ < ε := half_lt_self hε
  linarith [hS _ (interior_subset (hball hmem)), hv t ht]

private lemma mem_interior_unit_strict {b₀ h : ℝ} (hb₀ : 0 < b₀) (hh : 0 < h) {p : E2}
    (hp : p ∈ interior (isoscelesUnitTriangle hb₀ hh).closedInterior) :
    0 < p 1 / h ∧ 0 < p 0 / b₀ + (1 - p 1 / h) / 2 ∧ 0 < -p 0 / b₀ + (1 - p 1 / h) / 2 := by
  have hS := fun q hq ↦ (mem_unit_closedInterior_iff hb₀ hh (p := q)).mp hq
  refine ⟨lt_of_mem_interior_of_subset_le hp (fun _ hq ↦ (hS _ hq).1) ⟨!₂[0, -1], fun t ht ↦ by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_zero]; linarith [div_pos ht hh, show (p 1 + t * -1) / h = p 1 / h - t / h
          by ring]⟩,
    lt_of_mem_interior_of_subset_le hp (fun _ hq ↦ (hS _ hq).2.1) ⟨!₂[-1, 0], fun t ht ↦ by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_zero, mul_zero, add_zero]
      linarith [div_pos ht hb₀, show (p 0 + t * -1) / b₀ = p 0 / b₀ - t / b₀ by ring]⟩,
    lt_of_mem_interior_of_subset_le hp (fun _ hq ↦ (hS _ hq).2.2) ⟨!₂[1, 0], fun t ht ↦ by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_zero, mul_zero, add_zero, mul_one]
      linarith [div_pos ht hb₀, show -(p 0 + t) / b₀ = -p 0 / b₀ - t / b₀ by ring]⟩⟩

private lemma slant_strict_of_mem_interior {b₀ h : ℝ} (hb₀ : 0 < b₀) (hh : 0 < h)
    {k r j : ℕ} (hr : r < k) {p : E2}
    (hp : p ∈ interior (isoscelesRowTile hb₀ hh k r j).closedInterior) :
    ((k : ℝ) - (r : ℝ) - 1 < slantU h p ∧ slantU h p < (k : ℝ) - (r : ℝ)) ∧
    (((j / 2 : ℕ) : ℝ) < slantW₁ b₀ h k p ∧ slantW₁ b₀ h k p < ((j / 2 : ℕ) : ℝ) + 1) ∧
    (Even j → (r : ℝ) - ((j / 2 : ℕ) : ℝ) < slantW₂ b₀ h k p) ∧
    (¬ Even j → slantW₂ b₀ h k p < (r : ℝ) - ((j / 2 : ℕ) : ℝ)) := by
  have hs := slant_sum b₀ h k p
  by_cases hev : Even j
  · rw [isoscelesRowTile_def, ite_eq_left_iff.mpr fun h' ↦ absurd hev h', (mem_map_iff _ _ p).2]
      at hp
    have hst := mem_interior_unit_strict hb₀ hh hp
    rcases slant_even_coords hb₀ hh hr p with ⟨h1, h2, h3⟩
    rw [h2, h3, h1, sub_pos, sub_pos, sub_pos] at hst
    exact ⟨⟨hst.1, by linarith⟩, ⟨hst.2.1, by linarith⟩, fun _ ↦ hst.2.2, fun h' ↦ absurd hev h'⟩
  · rw [isoscelesRowTile_def, ite_eq_right_iff.mpr fun h' ↦ absurd h' hev, (mem_map_iff _ _ p).2]
      at hp
    have hst := mem_interior_unit_strict hb₀ hh hp
    rcases slant_odd_coords hb₀ hh hr p with ⟨h1, h2, h3⟩
    rw [h2, h3, h1, sub_pos, sub_pos, sub_pos] at hst
    exact ⟨⟨by linarith, hst.1⟩, ⟨by linarith, hst.2.1⟩, fun h' ↦ absurd h' hev, fun _ ↦ hst.2.2⟩

/-- **Pairwise Disjoint Open Interiors** (Lemma 2.2, `\label{lem:J1}`, Figure 32): distinct tiles
in the `k`-row triangular tiling have disjoint open interiors. -/
theorem isoscelesRowTile_pairwise_disjoint_interior {b₀ h : ℝ} (hb₀ : 0 < b₀) (hh : 0 < h)
    {k : ℕ} {p q : Σ r : Fin k, Fin (2 * r.1 + 1)} (hpq : p ≠ q) :
    Disjoint (interior (isoscelesRowTile hb₀ hh k p.1.1 p.2.1).closedInterior)
      (interior (isoscelesRowTile hb₀ hh k q.1.1 q.2.1).closedInterior) := by
  rw [Set.disjoint_left]; intro x hxp hxq
  rcases slant_strict_of_mem_interior hb₀ hh p.1.2 hxp with ⟨⟨hpu1, hpu2⟩, ⟨hpw1, hpw2⟩, hpe, hpo⟩
  rcases slant_strict_of_mem_interior hb₀ hh q.1.2 hxq with ⟨⟨hqu1, hqu2⟩, ⟨hqw1, hqw2⟩, hqe, hqo⟩
  have hnat : ∀ {a b : ℕ}, (a : ℝ) < (b : ℝ) + 1 → (b : ℝ) < (a : ℝ) + 1 → a = b :=
    fun {a b} h1 h2 ↦ by
      have : a < b + 1 := by exact_mod_cast h1
      have : b < a + 1 := by exact_mod_cast h2
      omega
  have hr_eq : p.1.1 = q.1.1 := hnat (by linarith) (by linarith)
  have hm_eq : p.2.1 / 2 = q.2.1 / 2 := hnat (by linarith) (by linarith)
  have hrc : (p.1.1 : ℝ) = (q.1.1 : ℝ) := congrArg Nat.cast hr_eq
  have hmc : ((p.2.1 / 2 : ℕ) : ℝ) = ((q.2.1 / 2 : ℕ) : ℝ) := congrArg Nat.cast hm_eq
  have hev : Even p.2.1 ↔ Even q.2.1 :=
    ⟨fun h ↦ by by_contra h'; linarith [hpe h, hqo h'],
     fun h ↦ by by_contra h'; linarith [hqe h, hpo h']⟩
  have hj_eq : p.2.1 = q.2.1 := by
    rcases Nat.even_or_odd p.2.1 with ⟨a, ha⟩ | ⟨a, ha⟩
    · rcases hev.mp ⟨a, ha⟩ with ⟨b, hb⟩; omega
    · rcases Nat.not_even_iff_odd.mp fun h ↦
        (Nat.not_even_iff_odd.mpr ⟨a, ha⟩) (hev.mpr h) with ⟨b, hb⟩; omega
  apply hpq; rcases p with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rcases q with ⟨⟨_, _⟩, ⟨_, _⟩⟩
  dsimp only at hr_eq hj_eq; subst hr_eq; subst hj_eq; rfl

private lemma angle_map_affineIsometryEquiv (e : E2 ≃ᵃⁱ[ℝ] E2) (p₁ p₂ p₃ : E2) :
    ∠ (e p₁) (e p₂) (e p₃) = ∠ p₁ p₂ p₃ := by
  rw [EuclideanGeometry.angle, EuclideanGeometry.angle, InnerProductGeometry.angle,
    InnerProductGeometry.angle, ← e.map_vsub p₁ p₂, ← e.map_vsub p₃ p₂,
    LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]

private lemma exists_iso_from_unit (T : Affine.Triangle ℝ E2)
    (hiso : dist (T.points 0) (T.points 1) = dist (T.points 0) (T.points 2)) :
    ∃ (b₀ h : ℝ) (hb₀ : 0 < b₀) (hh : 0 < h) (e : E2 ≃ᵃⁱ[ℝ] E2),
      T = (isoscelesUnitTriangle hb₀ hh).map e.toAffineMap e.injective := by
  set M := midpoint ℝ (T.points 1) (T.points 2)
  set b₀ := dist (T.points 1) (T.points 2); set h := dist (T.points 0) M
  have hb₀ : 0 < b₀ := dist_pos.mpr (T.independent.injective.ne (by decide : (1 : Fin 3) ≠ 2))
  have hM : M = (1 / 2 : ℝ) • T.points 1 + (1 / 2 : ℝ) • T.points 2 := by
    simp [M, midpoint_eq_smul_add, smul_add]
  have hh : 0 < h := dist_pos.mpr fun h0M ↦ by
    have hind := Fintype.linearIndependent_iff.mp
      ((affineIndependent_iff_linearIndependent_vsub ℝ T.points (1 : Fin 3)).mp T.independent)
    have hsum : ∑ i : {x : Fin 3 // x ≠ 1},
        (if i.1 = 0 then (1 : ℝ) else -(1 / 2 : ℝ)) • (T.points i.1 -ᵥ T.points 1) = 0 := by
      rw [show (Finset.univ : Finset {x : Fin 3 // x ≠ 1}) = {⟨0, by decide⟩, ⟨2, by decide⟩}
          by decide, Finset.sum_pair (by decide)]
      simp only [ite_true, show ¬((2 : Fin 3) = 0) by decide, ite_false, vsub_eq_sub, h0M, hM]
      module
    have hzero := hind _ hsum ⟨0, by decide⟩; norm_num at hzero
  set e₀ := b₀⁻¹ • (T.points 2 - T.points 1); set e₁ := h⁻¹ • (T.points 0 - M)
  have he₀ : ‖e₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb₀.le), ← dist_eq_norm, dist_comm]
    exact inv_mul_cancel₀ hb₀.ne'
  have he₁ : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le), ← dist_eq_norm]
    exact inv_mul_cancel₀ hh.ne'
  have horth : inner ℝ e₀ e₁ = 0 := by
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    suffices h0 : inner ℝ (T.points 2 - T.points 1) (T.points 0 - M) = 0 by simp [h0]
    set u := T.points 0 - T.points 1; set v := T.points 0 - T.points 2
    rw [show T.points 2 - T.points 1 = u - v by dsimp [u, v]; abel,
      show T.points 0 - M = (1 / 2 : ℝ) • (u + v) by rw [hM]; dsimp [u, v]; module,
      inner_smul_right, inner_sub_left, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm v u,
      show ‖u‖ = ‖v‖ by dsimp [u, v]; rw [← dist_eq_norm, ← dist_eq_norm]; exact hiso]; ring
  let f : E2 →ₗ[ℝ] E2 := ⟨⟨fun x ↦ x 0 • e₀ + x 1 • e₁, fun _ _ ↦ by
      simp only [PiLp.add_apply, add_smul]; abel⟩, fun _ _ ↦ by
      simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul]⟩
  have hnorm : ∀ x : E2, ‖f x‖ = ‖x‖ := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    have h0 : ‖x 0 • e₀‖ = |x 0| := by rw [norm_smul, he₀, mul_one, Real.norm_eq_abs]
    have h1 : ‖x 1 • e₁‖ = |x 1| := by rw [norm_smul, he₁, mul_one, Real.norm_eq_abs]
    dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
    rw [norm_add_sq_real, h0, h1, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, horth, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; ring)
  have hf_inj : Function.Injective f := fun x y hxy ↦ by
    have h0 : ‖f (x - y)‖ = 0 := by rw [map_sub, hxy, sub_self, norm_zero]
    rw [hnorm, norm_eq_zero, sub_eq_zero] at h0; exact h0
  let fIso : E2 ≃ₗᵢ[ℝ] E2 :=
    ⟨LinearEquiv.ofBijective f ⟨hf_inj, LinearMap.injective_iff_surjective.mp hf_inj⟩, hnorm⟩
  let e := fIso.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ M)
  refine ⟨b₀, h, hb₀, hh, e, Affine.Simplex.ext fun i ↦ ?_⟩; rw [map_points_eq]
  have hb₀_ne := hb₀.ne'; have hh_ne := hh.ne'
  have he_apply : ∀ x : E2, e x = x 0 • e₀ + x 1 • e₁ + M := fun _ ↦ rfl
  fin_cases i
  · change T.points 0 = e !₂[0, h]; rw [he_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul, zero_add, e₁]
    rw [smul_smul, mul_inv_cancel₀ hh_ne, one_smul]; abel
  · change T.points 1 = e !₂[-b₀ / 2, 0]; rw [he_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul, add_zero, e₀]
    rw [smul_smul, show (-b₀ / 2) * b₀⁻¹ = -(1 / 2 : ℝ) by field_simp, hM]; module
  · change T.points 2 = e !₂[b₀ / 2, 0]; rw [he_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul, add_zero, e₀]
    rw [smul_smul, show (b₀ / 2) * b₀⁻¹ = (1 / 2 : ℝ) by field_simp, hM]; module

/-- **Lemma 2.2** (`\label{lem:J1}`, Figures 31–32): for any isosceles triangle `T` in
`EuclideanSpace ℝ (Fin 2)` (with equal legs from apex `0`) and any integer `k ≥ 1`, there exist
a larger isosceles triangle `L` and `k²` triangles congruent to `T` whose closed interiors cover
`L.closedInterior` with pairwise disjoint open interiors, such that (a) `L` has the same three
angle measures as `T`, and (b) the base of `L` has length `k` times the base of `T`. -/
theorem lemma_J1_isosceles_tiling (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hiso : dist (T.points 0) (T.points 1) = dist (T.points 0) (T.points 2)) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (L : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
      (tiles : Fin (k ^ 2) → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))),
      dist (L.points 0) (L.points 1) = dist (L.points 0) (L.points 2) ∧
      (∀ i, ∃ e : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2),
        tiles i = T.map e.toAffineMap e.injective) ∧
      (⋃ i : Fin (k ^ 2), (tiles i).closedInterior) = L.closedInterior ∧
      (∀ i j, i ≠ j →
        Disjoint (interior (tiles i).closedInterior) (interior (tiles j).closedInterior)) ∧
      (∠ (L.points 1) (L.points 0) (L.points 2) = ∠ (T.points 1) (T.points 0) (T.points 2) ∧
       ∠ (L.points 0) (L.points 1) (L.points 2) = ∠ (T.points 0) (T.points 1) (T.points 2) ∧
       ∠ (L.points 0) (L.points 2) (L.points 1) = ∠ (T.points 0) (T.points 2) (T.points 1)) ∧
      dist (L.points 1) (L.points 2) = (k : ℝ) * dist (T.points 1) (T.points 2) := by
  rcases exists_iso_from_unit T hiso with ⟨b₀, h, hb₀, hh, e, hT⟩
  have hcard : Fintype.card (Σ r : Fin k, Fin (2 * r.1 + 1)) = k ^ 2 := by
    rw [Fintype.card_sigma]; simp only [Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ 2 * r + 1) k]; exact isosceles_tiling_card_eq_sq k
  let eqv : Fin (k ^ 2) ≃ Σ r : Fin k, Fin (2 * r.1 + 1) := (Fintype.equivFinOfCardEq hcard).symm
  let L := (isoscelesLargeTriangle hb₀ hh hk).map e.toAffineMap e.injective
  let tiles : Fin (k ^ 2) → Affine.Triangle ℝ E2 :=
    fun i ↦ (isoscelesRowTile hb₀ hh k (eqv i).1.1 (eqv i).2.1).map e.toAffineMap e.injective
  refine ⟨L, tiles, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [L, map_points_eq, AffineIsometryEquiv.dist_map]
    exact isoscelesLargeTriangle_isIsosceles hb₀ hh hk
  · intro i; rcases isoscelesRowTile_congruent_unit hb₀ hh k (eqv i).1.1 (eqv i).2.1 with ⟨f, hf⟩
    refine ⟨(e.symm.trans f).trans e, Affine.Simplex.ext fun a ↦ ?_⟩
    simp only [tiles, hf, hT, map_points_eq]
    change e (f _) = e (f (e.symm (e _))); rw [e.symm_apply_apply]
  · rw [Set.iUnion_congr fun i ↦ closedInterior_map_eq _ e, ← Set.image_iUnion,
      eqv.surjective.iUnion_comp fun p : Σ r : Fin k, Fin (2 * r.1 + 1) ↦
        (isoscelesRowTile hb₀ hh k p.1.1 p.2.1).closedInterior,
      iUnion_isoscelesRowTile_eq_large hb₀ hh hk, closedInterior_map_eq _ e]
  · intro i j hij; rw [closedInterior_map_eq _ e, closedInterior_map_eq _ e]
    change Disjoint (interior (e.toHomeomorph '' _)) (interior (e.toHomeomorph '' _))
    rw [← e.toHomeomorph.image_interior, ← e.toHomeomorph.image_interior]
    exact Set.disjoint_image_of_injective e.toHomeomorph.injective
      (isoscelesRowTile_pairwise_disjoint_interior hb₀ hh (eqv.injective.ne hij))
  · simp only [L, hT, map_points_eq, angle_map_affineIsometryEquiv]
    exact isoscelesLargeTriangle_angles_eq hb₀ hh hk
  · simp only [L, hT, map_points_eq, AffineIsometryEquiv.dist_map]
    exact isoscelesLargeTriangle_base_eq hb₀ hh hk

/-- Concrete non-vacuity witness for `lemma_J1_isosceles_tiling` applied to the unit isosceles
triangle (`b₀ = 1`, `h = 1`) with `k = 2` (`4` congruent tiles). -/
theorem lemma_J1_witness :
    let U := isoscelesUnitTriangle zero_lt_one zero_lt_one
    ∃ (L : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
      (tiles : Fin (2 ^ 2) → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))),
      dist (L.points 0) (L.points 1) = dist (L.points 0) (L.points 2) ∧
      (∀ i, ∃ e : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2),
        tiles i = U.map e.toAffineMap e.injective) ∧
      (⋃ i : Fin (2 ^ 2), (tiles i).closedInterior) = L.closedInterior ∧
      (∀ i j, i ≠ j →
        Disjoint (interior (tiles i).closedInterior) (interior (tiles j).closedInterior)) ∧
      (∠ (L.points 1) (L.points 0) (L.points 2) = ∠ (U.points 1) (U.points 0) (U.points 2) ∧
       ∠ (L.points 0) (L.points 1) (L.points 2) = ∠ (U.points 0) (U.points 1) (U.points 2) ∧
       ∠ (L.points 0) (L.points 2) (L.points 1) = ∠ (U.points 0) (U.points 2) (U.points 1)) ∧
      dist (L.points 1) (L.points 2) = (2 : ℝ) * dist (U.points 1) (U.points 2) :=
  lemma_J1_isosceles_tiling (isoscelesUnitTriangle zero_lt_one zero_lt_one)
    (isoscelesUnitTriangle_isIsosceles zero_lt_one zero_lt_one) (by omega)

end Papers.arxiv_2508_08267
