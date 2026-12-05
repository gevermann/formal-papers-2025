module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Mućka, A. B. Romanowska, "Geometry of
   dyadic polygons I: the structure of dyadic triangles", arXiv:2510.05467v1,
   https://arxiv.org/abs/2510.05467v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05467.Rigidity1D
public import Mathlib.Geometry.Euclidean.Volume.Triangle

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic Triangles, Boundary Types, and 2D Algebraic-to-Affine Rigidity

This module defines non-degenerate dyadic triangles (`DyadicTriangle`), proves the Euclidean
volume bridge `euclidVolume_eq_area`, introduces cyclic and dihedral boundary-type equivalences
(`CyclicBoundaryEq`, `DihedralBoundaryEq`), proves the extreme-point characterization of vertices,
and establishes 2-dimensional algebraic-to-affine rigidity (`dyadicTriangle_rigidity`) together
with its area-ratio and boundary-type invariants under standard Lean axioms.

## Main declarations

- `DyadicTriangle`, `DyadicTriangle.toEuclidTriangle`, `DyadicTriangle.signedArea`,
  `DyadicTriangle.area`, `DyadicTriangle.euclidVolume_eq_area`, `DyadicTriangle.boundaryType`,
  `DyadicTriangle.map`, `DyadicTriangle.exists_two_zpow_area_map`, `DyadicTriangle.std`:
  non-degenerate dyadic triangles, Euclidean volume bridge (`volume = area`), boundary types, and
  affine images.
- `CyclicBoundaryEq`, `DihedralBoundaryEq`, `dihedralBoundaryEq_iff_multiset`: cyclic and dihedral
  equivalence relations on triangle boundary types.
- `mem_verts_iff_extreme_dyadicTriangle`, `dyadicTriangle_equiv_maps_verts`: extreme-point
  characterization of triangle vertices and vertex preservation under $\circ$-isomorphisms.
- `dyadicTriangle_rigidity`, `dyadicTriangle_area_ratio_of_equiv`,
  `dyadicTriangle_dihedralBoundaryEq_of_equiv`, `dyadicTriangle_cyclicBoundaryEq_of_same_orient`:
  2D algebraic-to-affine rigidity extending any $\circ$-isomorphism to $\mathrm{GA}(2, \mathbb{D})$,
  area ratio $2^k$, dihedral boundary invariance, and cyclic boundary invariance under same
  orientation.

## Source correspondence

- `AMAR1_GDPI_ArXiv.tex` (`S:Triangles`, `P:area`, `R:orient`):
  dyadic triangles, boundary types, area-ratio invariant $2^k$, and 2D affine rigidity.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_05467

open scoped Papers.arxiv_2510_05467

/-! ## Dyadic Triangles, Euclidean Area Bridge, and Boundary Types -/

/-- A non-degenerate dyadic triangle $ABC$ in $\mathbb{D}^2$. -/
@[ext] structure DyadicTriangle where
  /-- First vertex $A \in \mathbb{D}^2$. -/
  A : DyadicPlane
  /-- Second vertex $B \in \mathbb{D}^2$. -/
  B : DyadicPlane
  /-- Third vertex $C \in \mathbb{D}^2$. -/
  C : DyadicPlane
  /-- Non-collinearity condition $\det(B - A, C - A) \neq 0$. -/
  noncollinear : det2 (embedReal 2 B - embedReal 2 A) (embedReal 2 C - embedReal 2 A) ≠ 0

namespace DyadicTriangle

/-- The finite vertex set $\{A, B, C\} \subseteq \mathbb{D}^2$ of a dyadic triangle. -/
def verts (T : DyadicTriangle) : Finset DyadicPlane := {T.A, T.B, T.C}
theorem verts_def (T : DyadicTriangle) : T.verts = {T.A, T.B, T.C} := rfl
@[simp] theorem A_mem_verts (T : DyadicTriangle) : T.A ∈ T.verts := by simp [verts_def]
@[simp] theorem B_mem_verts (T : DyadicTriangle) : T.B ∈ T.verts := by simp [verts_def]
@[simp] theorem C_mem_verts (T : DyadicTriangle) : T.C ∈ T.verts := by simp [verts_def]

/-- The carrier set $\mathrm{conv}_{\mathbb{D}}\{A, B, C\} \subseteq \mathbb{D}^2$ of a dyadic
triangle. -/
noncomputable def carrier (T : DyadicTriangle) : Set DyadicPlane := dyadicPolytope T.verts
theorem carrier_def (T : DyadicTriangle) : T.carrier = dyadicPolytope T.verts := rfl
theorem A_mem_carrier (T : DyadicTriangle) : T.A ∈ T.carrier :=
  subset_dyadicPolytope T.verts (by simp)
theorem B_mem_carrier (T : DyadicTriangle) : T.B ∈ T.carrier :=
  subset_dyadicPolytope T.verts (by simp)
theorem C_mem_carrier (T : DyadicTriangle) : T.C ∈ T.carrier :=
  subset_dyadicPolytope T.verts (by simp)
theorem isDyadicConvex_carrier (T : DyadicTriangle) : IsDyadicConvex T.carrier :=
  isDyadicConvex_dyadicPolytope T.verts
theorem isGeometricDyadicConvex_carrier (T : DyadicTriangle) : IsGeometricDyadicConvex T.carrier :=
  isGeometricDyadicConvex_dyadicPolytope T.verts
theorem A_ne_B (T : DyadicTriangle) : T.A ≠ T.B := fun h ↦ T.noncollinear (by simp [h, det2_def])
theorem A_ne_C (T : DyadicTriangle) : T.A ≠ T.C := fun h ↦ T.noncollinear (by simp [h, det2_def])
theorem B_ne_C (T : DyadicTriangle) : T.B ≠ T.C :=
  fun h ↦ T.noncollinear (by simp [h, det2_def]; ring)

/-- The real $2$-simplex in $\mathbb{R}^2$ determined by a dyadic triangle. -/
noncomputable def toRealSimplex (T : DyadicTriangle) : Affine.Triangle ℝ (Fin 2 → ℝ) where
  points := ![embedReal 2 T.A, embedReal 2 T.B, embedReal 2 T.C]
  independent := (affineIndependent_real_triangle_iff_det2_ne_zero _ _ _).mpr T.noncollinear

/-- The Euclidean $2$-simplex in `EuclideanSpace ℝ (Fin 2)` determined by a dyadic triangle. -/
noncomputable def toEuclidTriangle (T : DyadicTriangle) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) where
  points := ![embedEuclid T.A, embedEuclid T.B, embedEuclid T.C]
  independent := by
    let e : (Fin 2 → ℝ) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toAffineEquiv
    have hpts : ![embedEuclid T.A, embedEuclid T.B, embedEuclid T.C] =
        e ∘ T.toRealSimplex.points := by
      ext i j; fin_cases i <;> rfl
    rw [hpts]; exact e.affineIndependent_iff.mpr T.toRealSimplex.independent

/-- The signed area $\frac{1}{2} \det(B - A, C - A)$ of a dyadic triangle. -/
noncomputable def signedArea (T : DyadicTriangle) : ℝ :=
  (1 / 2 : ℝ) * det2 (embedReal 2 T.B - embedReal 2 T.A) (embedReal 2 T.C - embedReal 2 T.A)

theorem signedArea_def (T : DyadicTriangle) :
    T.signedArea =
      (1 / 2 : ℝ) * det2 (embedReal 2 T.B - embedReal 2 T.A) (embedReal 2 T.C - embedReal 2 T.A) :=
  rfl

/-- The unsigned Euclidean area $|T.\mathrm{signedArea}|$ of a dyadic triangle. -/
noncomputable def area (T : DyadicTriangle) : ℝ := |T.signedArea|
theorem area_def (T : DyadicTriangle) : T.area = |T.signedArea| := rfl
theorem signedArea_ne_zero (T : DyadicTriangle) : T.signedArea ≠ 0 := by
  rw [signedArea_def]; exact mul_ne_zero (by norm_num) T.noncollinear
theorem area_pos (T : DyadicTriangle) : 0 < T.area := abs_pos.mpr T.signedArea_ne_zero

/-- Predicate indicating clockwise vertex orientation (`signedArea < 0`). -/
def IsClockwise (T : DyadicTriangle) : Prop := T.signedArea < 0
theorem isClockwise_def (T : DyadicTriangle) : T.IsClockwise ↔ T.signedArea < 0 := Iff.rfl

/-- Euclidean volume bridge: `T.toEuclidTriangle.volume` equals `T.area`. -/
theorem euclidVolume_eq_area (T : DyadicTriangle) : T.toEuclidTriangle.volume = T.area := by
  rw [Affine.Triangle.volume_eq_mul_sin T.toEuclidTriangle (by decide : (1 : Fin 3) ≠ 0)
    (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2)]
  let u : EuclideanSpace ℝ (Fin 2) := embedEuclid T.B - embedEuclid T.A
  let v : EuclideanSpace ℝ (Fin 2) := embedEuclid T.C - embedEuclid T.A
  have hp0 : T.toEuclidTriangle.points 0 = embedEuclid T.A := rfl
  have hp1 : T.toEuclidTriangle.points 1 = embedEuclid T.B := rfl
  have hp2 : T.toEuclidTriangle.points 2 = embedEuclid T.C := rfl
  have hdist1 : dist (T.toEuclidTriangle.points 1) (T.toEuclidTriangle.points 0) = ‖u‖ := by
    rw [hp1, hp0, dist_eq_norm]
  have hdist2 : dist (T.toEuclidTriangle.points 0) (T.toEuclidTriangle.points 2) = ‖v‖ := by
    rw [hp0, hp2, dist_comm, dist_eq_norm]
  have hang : EuclideanGeometry.angle (T.toEuclidTriangle.points 1)
      (T.toEuclidTriangle.points 0) (T.toEuclidTriangle.points 2) =
      InnerProductGeometry.angle u v := rfl
  have hinner : ∀ x y : EuclideanSpace ℝ (Fin 2), @inner ℝ _ _ x y = x 0 * y 0 + x 1 * y 1 := by
    intro x y; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [mul_comm]
  have hdet_sq : @inner ℝ _ _ u u * @inner ℝ _ _ v v - @inner ℝ _ _ u v * @inner ℝ _ _ u v =
      (det2 (embedReal 2 T.B - embedReal 2 T.A) (embedReal 2 T.C - embedReal 2 T.A)) ^ 2 := by
    rw [hinner u u, hinner v v, hinner u v, det2_def]
    have hu0 : u 0 = embedReal 2 T.B 0 - embedReal 2 T.A 0 := rfl
    have hu1 : u 1 = embedReal 2 T.B 1 - embedReal 2 T.A 1 := rfl
    have hv0 : v 0 = embedReal 2 T.C 0 - embedReal 2 T.A 0 := rfl
    have hv1 : v 1 = embedReal 2 T.C 1 - embedReal 2 T.A 1 := rfl
    rw [hu0, hu1, hv0, hv1]; simp only [Pi.sub_apply]; ring
  rw [hdist1, hdist2, hang, mul_assoc (2⁻¹ : ℝ) ‖u‖ ‖v‖, mul_assoc (2⁻¹ : ℝ) (‖u‖ * ‖v‖),
    mul_comm (‖u‖ * ‖v‖) (Real.sin (InnerProductGeometry.angle u v)),
    InnerProductGeometry.sin_angle_mul_norm_mul_norm u v, hdet_sq, Real.sqrt_sq_eq_abs,
    area_def, signedArea_def, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), one_div]

private theorem det2_vecMul (u v : Fin 2 → ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    det2 (Matrix.vecMul u M) (Matrix.vecMul v M) = det2 u v * M.det := by
  simp only [det2_def, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]; ring

theorem embedReal_dyadicAffineOfMatrix_sub (M : GL (Fin 2) DyadicRat) (b P Q : DyadicPlane) :
    embedReal 2 (dyadicAffineOfMatrix M b Q) - embedReal 2 (dyadicAffineOfMatrix M b P) =
      Matrix.vecMul (embedReal 2 Q - embedReal 2 P)
        (toRealHom.mapMatrix (M : Matrix (Fin 2) (Fin 2) DyadicRat)) := by
  simp only [dyadicAffineOfMatrix_apply, embedReal_add, embedReal_vecMul,
    add_sub_add_right_eq_sub, Matrix.sub_vecMul]

/-- Image of a `DyadicTriangle` under an affine equivalence
$\varphi \in \mathrm{GA}(2, \mathbb{D})$. -/
noncomputable def map (φ : DyadicPlane ≃ᵃ[DyadicRat] DyadicPlane) (T : DyadicTriangle) :
    DyadicTriangle where
  A := φ T.A
  B := φ T.B
  C := φ T.C
  noncollinear := by
    obtain ⟨M, b, rfl⟩ := exists_gl_add_of_affineEquiv φ
    rw [embedReal_dyadicAffineOfMatrix_sub, embedReal_dyadicAffineOfMatrix_sub, det2_vecMul,
      ← RingHom.map_det]
    refine mul_ne_zero T.noncollinear fun h0 ↦ (one_ne_zero : (1 : DyadicRat) ≠ 0) ?_
    have hd0 : (M : Matrix (Fin 2) (Fin 2) DyadicRat).det = 0 :=
      toRealHom_injective (by simpa using h0)
    simpa [hd0] using M.det.mul_inv

@[simp] theorem map_A (φ : DyadicPlane ≃ᵃ[DyadicRat] DyadicPlane) (T : DyadicTriangle) :
    (T.map φ).A = φ T.A := rfl
@[simp] theorem map_B (φ : DyadicPlane ≃ᵃ[DyadicRat] DyadicPlane) (T : DyadicTriangle) :
    (T.map φ).B = φ T.B := rfl
@[simp] theorem map_C (φ : DyadicPlane ≃ᵃ[DyadicRat] DyadicPlane) (T : DyadicTriangle) :
    (T.map φ).C = φ T.C := rfl

theorem carrier_map (φ : DyadicPlane ≃ᵃ[DyadicRat] DyadicPlane) (T : DyadicTriangle) :
    (T.map φ).carrier = φ '' T.carrier := by
  rw [carrier_def, carrier_def, verts_def, verts_def, image_dyadicPolytope_of_affineEquiv,
    Finset.image_insert, Finset.image_insert, Finset.image_singleton]; rfl

/-- Canonical $\circ$-isomorphism between `T.carrier` and `(T.map φ).carrier`. -/
noncomputable def carrierEquivMap (φ : DyadicPlane ≃ᵃ[DyadicRat] DyadicPlane)
    (T : DyadicTriangle) : T.carrier ≃∘ (T.map φ).carrier :=
  DyadicMidEquiv.equivOfAffineEquiv φ (T.carrier_map φ).symm

theorem signedArea_map_of_matrix (M : GL (Fin 2) DyadicRat) (b : DyadicPlane)
    (T : DyadicTriangle) :
    (T.map (dyadicAffineOfMatrix M b)).signedArea =
      T.signedArea * toRealHom ((M : Matrix (Fin 2) (Fin 2) DyadicRat).det) := by
  rw [signedArea_def, signedArea_def, map_A, map_B, map_C, embedReal_dyadicAffineOfMatrix_sub,
    embedReal_dyadicAffineOfMatrix_sub, det2_vecMul, ← RingHom.map_det]; ring

/-- Under any $\varphi \in \mathrm{GA}(2, \mathbb{D})$, the area changes by a factor $2^k$
($k \in \mathbb{Z}$). -/
theorem exists_two_zpow_area_map (φ : DyadicPlane ≃ᵃ[DyadicRat] DyadicPlane) (T : DyadicTriangle) :
    ∃ k : ℤ, (T.map φ).area = (2 : ℝ) ^ k * T.area := by
  obtain ⟨M, b, rfl⟩ := exists_gl_add_of_affineEquiv φ
  obtain ⟨k, hk | hk⟩ := gl_det_eq_pm_two_zpow M
  · refine ⟨k, ?_⟩
    rw [area_def, area_def, signedArea_map_of_matrix, abs_mul, toRealHom_apply, hk]
    rw [show |(((2 : ℚ) ^ k : ℚ) : ℝ)| = (2 : ℝ) ^ k by
      push_cast; exact abs_of_pos (zpow_pos (by norm_num) k), mul_comm]
  · refine ⟨k, ?_⟩
    rw [area_def, area_def, signedArea_map_of_matrix, abs_mul, toRealHom_apply, hk]
    rw [show |((-((2 : ℚ) ^ k) : ℚ) : ℝ)| = (2 : ℝ) ^ k by
      push_cast; rw [abs_neg]; exact abs_of_pos (zpow_pos (by norm_num) k), mul_comm]

/-- The ordered triple of segment types `(segmentType A B, segmentType B C, segmentType C A)`
of a dyadic triangle. -/
noncomputable def boundaryType (T : DyadicTriangle) : Fin 3 → ℕ :=
  ![segmentType T.A T.B, segmentType T.B T.C, segmentType T.C T.A]

@[simp] theorem boundaryType_zero (T : DyadicTriangle) :
    T.boundaryType 0 = segmentType T.A T.B := rfl
@[simp] theorem boundaryType_one (T : DyadicTriangle) :
    T.boundaryType 1 = segmentType T.B T.C := rfl
@[simp] theorem boundaryType_two (T : DyadicTriangle) :
    T.boundaryType 2 = segmentType T.C T.A := rfl

@[simp] theorem boundaryType_map (φ : DyadicPlane ≃ᵃ[DyadicRat] DyadicPlane) (T : DyadicTriangle) :
    (T.map φ).boundaryType = T.boundaryType := by ext i; fin_cases i <;> simp

/-- The standard right dyadic triangle with vertices $(0, 0), (1, 0), (0, 1)$. -/
def std : DyadicTriangle where
  A := mkVec2 0 0; B := mkVec2 1 0; C := mkVec2 0 1
  noncollinear := by simp [det2_def, toRealHom_apply]

theorem std_carrier : DyadicTriangle.std.carrier = stdDyadicSimplex2 := rfl

end DyadicTriangle

/-- Equivalence up to cyclic shifts of a triple of boundary types. -/
def CyclicBoundaryEq (r s : Fin 3 → ℕ) : Prop :=
  (r 0 = s 0 ∧ r 1 = s 1 ∧ r 2 = s 2) ∨
  (r 0 = s 1 ∧ r 1 = s 2 ∧ r 2 = s 0) ∨
  (r 0 = s 2 ∧ r 1 = s 0 ∧ r 2 = s 1)

/-- Equivalence up to cyclic shifts and orientation reversal (dihedral $D_3$) of boundary types. -/
def DihedralBoundaryEq (r s : Fin 3 → ℕ) : Prop :=
  CyclicBoundaryEq r s ∨ CyclicBoundaryEq r ![s 2, s 1, s 0]

theorem cyclicBoundaryEq_refl (r : Fin 3 → ℕ) : CyclicBoundaryEq r r := Or.inl ⟨rfl, rfl, rfl⟩

theorem cyclicBoundaryEq_symm {r s : Fin 3 → ℕ} (h : CyclicBoundaryEq r s) :
    CyclicBoundaryEq s r := by
  rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · exact Or.inl ⟨h0.symm, h1.symm, h2.symm⟩
  · exact Or.inr (Or.inr ⟨h2.symm, h0.symm, h1.symm⟩)
  · exact Or.inr (Or.inl ⟨h1.symm, h2.symm, h0.symm⟩)

theorem cyclicBoundaryEq_trans {r s t : Fin 3 → ℕ} (hrs : CyclicBoundaryEq r s)
    (hst : CyclicBoundaryEq s t) : CyclicBoundaryEq r t := by
  rcases hrs with ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ <;>
    rcases hst with ⟨b0, b1, b2⟩ | ⟨b0, b1, b2⟩ | ⟨b0, b1, b2⟩ <;>
    simp_all [CyclicBoundaryEq]

theorem dihedralBoundaryEq_refl (r : Fin 3 → ℕ) : DihedralBoundaryEq r r :=
  Or.inl (cyclicBoundaryEq_refl r)

private theorem list_perm_pair_iff {α : Type*} {x y a b : α} :
    List.Perm [x, y] [a, b] ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  constructor
  · intro hp
    have hm : x = a ∨ x = b := by
      have := hp.mem_iff (a := x)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      exact this.mp (Or.inl trivial)
    rcases hm with rfl | rfl
    · exact Or.inl ⟨rfl, (List.cons.inj (List.perm_singleton.mp ((List.perm_cons _).mp hp))).1⟩
    · have hp' := hp.trans (List.Perm.swap x a [])
      exact Or.inr ⟨rfl, (List.cons.inj (List.perm_singleton.mp ((List.perm_cons _).mp hp'))).1⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact List.Perm.refl _
    · exact List.Perm.swap _ _ _

theorem dihedralBoundaryEq_iff_multiset (r s : Fin 3 → ℕ) :
    DihedralBoundaryEq r s ↔
      Multiset.ofList [r 0, r 1, r 2] = Multiset.ofList [s 0, s 1, s 2] := by
  constructor
  · rintro (h | h)
    · rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · rw [h0, h1, h2]
      · rw [h0, h1, h2]
        exact Quot.sound ((List.Perm.cons (s 1) (List.Perm.swap (s 0) (s 2) [])).trans
          (List.Perm.swap (s 0) (s 1) [s 2]))
      · rw [h0, h1, h2]
        exact Quot.sound ((List.Perm.swap (s 0) (s 2) [s 1]).trans
          (List.Perm.cons (s 0) (List.Perm.swap (s 1) (s 2) [])))
    · change (r 0 = s 2 ∧ r 1 = s 1 ∧ r 2 = s 0) ∨ (r 0 = s 1 ∧ r 1 = s 0 ∧ r 2 = s 2) ∨
        (r 0 = s 0 ∧ r 1 = s 2 ∧ r 2 = s 1) at h
      rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · rw [h0, h1, h2]
        exact Quot.sound ((List.Perm.swap (s 1) (s 2) [s 0]).trans
          ((List.Perm.cons (s 1) (List.Perm.swap (s 0) (s 2) [])).trans
            (List.Perm.swap (s 0) (s 1) [s 2])))
      · rw [h0, h1, h2]; exact Quot.sound (List.Perm.swap (s 0) (s 1) [s 2])
      · rw [h0, h1, h2]; exact Quot.sound (List.Perm.cons (s 0) (List.Perm.swap (s 1) (s 2) []))
  · intro hm
    have hperm : List.Perm [r 0, r 1, r 2] [s 0, s 1, s 2] := Quotient.exact hm
    have hr0 : r 0 = s 0 ∨ r 0 = s 1 ∨ r 0 = s 2 := by
      have := hperm.mem_iff (a := r 0)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      exact this.mp (Or.inl trivial)
    rcases hr0 with h0 | h0 | h0
    · rcases list_perm_pair_iff.mp ((List.perm_cons _).mp (h0 ▸ hperm)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (Or.inl ⟨h0, h1, h2⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨h0, h1, h2⟩))
    · rcases list_perm_pair_iff.mp
        ((List.perm_cons _).mp ((h0 ▸ hperm).trans (List.Perm.swap _ _ _))) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inr (Or.inl ⟨h0, h1, h2⟩))
      · exact Or.inl (Or.inr (Or.inl ⟨h0, h1, h2⟩))
    · rcases list_perm_pair_iff.mp ((List.perm_cons _).mp ((h0 ▸ hperm).trans
        ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)))) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (Or.inr (Or.inr ⟨h0, h1, h2⟩))
      · exact Or.inr (Or.inl ⟨h0, h1, h2⟩)

/-! ## Vertex Extreme Points and 2D Algebraic-to-Affine Rigidity -/

private theorem bary1_affine' (v₀ v₁ v₂ x y : Fin 2 → ℝ) {a b : ℝ} (hab : a + b = 1) :
    bary1 v₀ v₁ v₂ (a • x + b • y) = a * bary1 v₀ v₁ v₂ x + b * bary1 v₀ v₁ v₂ y := by
  have hb : b = 1 - a := eq_sub_of_add_eq' hab; subst hb
  change det2 (a • x + (1 - a) • y - v₀) (v₂ - v₀) / det2 (v₁ - v₀) (v₂ - v₀) =
    a * (det2 (x - v₀) (v₂ - v₀) / det2 (v₁ - v₀) (v₂ - v₀)) +
    (1 - a) * (det2 (y - v₀) (v₂ - v₀) / det2 (v₁ - v₀) (v₂ - v₀))
  simp only [det2_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private theorem bary2_affine' (v₀ v₁ v₂ x y : Fin 2 → ℝ) {a b : ℝ} (hab : a + b = 1) :
    bary2 v₀ v₁ v₂ (a • x + b • y) = a * bary2 v₀ v₁ v₂ x + b * bary2 v₀ v₁ v₂ y := by
  have hb : b = 1 - a := eq_sub_of_add_eq' hab; subst hb
  change det2 (v₁ - v₀) (a • x + (1 - a) • y - v₀) / det2 (v₁ - v₀) (v₂ - v₀) =
    a * (det2 (v₁ - v₀) (x - v₀) / det2 (v₁ - v₀) (v₂ - v₀)) +
    (1 - a) * (det2 (v₁ - v₀) (y - v₀) / det2 (v₁ - v₀) (v₂ - v₀))
  simp only [det2_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private theorem bary0_affine' (v₀ v₁ v₂ x y : Fin 2 → ℝ) {a b : ℝ} (hab : a + b = 1) :
    bary0 v₀ v₁ v₂ (a • x + b • y) = a * bary0 v₀ v₁ v₂ x + b * bary0 v₀ v₁ v₂ y := by
  have h0 : ∀ z, bary0 v₀ v₁ v₂ z = 1 - bary1 v₀ v₁ v₂ z - bary2 v₀ v₁ v₂ z := fun _ ↦ rfl
  simp only [h0, bary1_affine' v₀ v₁ v₂ x y hab, bary2_affine' v₀ v₁ v₂ x y hab]
  have hb : b = 1 - a := eq_sub_of_add_eq' hab; subst hb; ring

private theorem bary_combo_unique {v₀ v₁ v₂ : Fin 2 → ℝ} (hdet : det2 (v₁ - v₀) (v₂ - v₀) ≠ 0)
    {t₀ t₁ t₂ : ℝ} (ht : t₀ + t₁ + t₂ = 1) (x : Fin 2 → ℝ)
    (hx : x = t₀ • v₀ + t₁ • v₁ + t₂ • v₂) :
    bary0 v₀ v₁ v₂ x = t₀ ∧ bary1 v₀ v₁ v₂ x = t₁ ∧ bary2 v₀ v₁ v₂ x = t₂ := by
  have ht0 : t₀ = 1 - t₁ - t₂ := by linarith
  have hsub : ((1 - t₁ - t₂) • v₀ + t₁ • v₁ + t₂ • v₂) - v₀ =
      t₁ • (v₁ - v₀) + t₂ • (v₂ - v₀) := by
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hb1 : bary1 v₀ v₁ v₂ x = t₁ := by
    change det2 (x - v₀) (v₂ - v₀) / det2 (v₁ - v₀) (v₂ - v₀) = t₁
    rw [hx, ht0, hsub, show det2 (t₁ • (v₁ - v₀) + t₂ • (v₂ - v₀)) (v₂ - v₀) =
      t₁ * det2 (v₁ - v₀) (v₂ - v₀) by
        simp only [det2_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring,
      mul_div_cancel_right₀ _ hdet]
  have hb2 : bary2 v₀ v₁ v₂ x = t₂ := by
    change det2 (v₁ - v₀) (x - v₀) / det2 (v₁ - v₀) (v₂ - v₀) = t₂
    rw [hx, ht0, hsub, show det2 (v₁ - v₀) (t₁ • (v₁ - v₀) + t₂ • (v₂ - v₀)) =
      t₂ * det2 (v₁ - v₀) (v₂ - v₀) by
        simp only [det2_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring,
      mul_div_cancel_right₀ _ hdet]
  exact ⟨by linarith [bary_sum_eq_one v₀ v₁ v₂ x], hb1, hb2⟩

/-- Extreme-point characterization of the vertices $\{A, B, C\}$ of a dyadic triangle. -/
theorem mem_verts_iff_extreme_dyadicTriangle (T : DyadicTriangle) (p : DyadicPlane) :
    p ∈ ({T.A, T.B, T.C} : Set DyadicPlane) ↔
      p ∈ T.carrier ∧
        ∀ x ∈ T.carrier, ∀ y ∈ T.carrier, dyadicMid x y = p → x = p ∧ y = p := by
  let v₀ := embedReal 2 T.A; let v₁ := embedReal 2 T.B; let v₂ := embedReal 2 T.C
  have hmem_iff := mem_dyadicPolytope_triangle_iff_bary T.noncollinear
  have h_ext_of : ∀ (q : DyadicPlane), q ∈ T.carrier →
      (∀ x y : DyadicPlane, x ∈ T.carrier → y ∈ T.carrier →
        embedReal 2 q = (1 / 2 : ℝ) • embedReal 2 x + (1 / 2 : ℝ) • embedReal 2 y →
        bary0 v₀ v₁ v₂ (embedReal 2 x) = bary0 v₀ v₁ v₂ (embedReal 2 q) ∧
        bary1 v₀ v₁ v₂ (embedReal 2 x) = bary1 v₀ v₁ v₂ (embedReal 2 q) ∧
        bary2 v₀ v₁ v₂ (embedReal 2 x) = bary2 v₀ v₁ v₂ (embedReal 2 q)) →
      ∀ x ∈ T.carrier, ∀ y ∈ T.carrier, dyadicMid x y = q → x = q ∧ y = q := by
    intro q _ hcoord x hx y hy hxy
    have hmid : embedReal 2 q = (1 / 2 : ℝ) • embedReal 2 x + (1 / 2 : ℝ) • embedReal 2 y := by
      rw [← hxy, embedReal_dyadicMid, midpoint_eq_smul_add, invOf_eq_inv, smul_add]; norm_num
    obtain ⟨hx0, hx1, hx2⟩ := hcoord x y hx hy hmid
    have hx_eq : embedReal 2 x = embedReal 2 q := by
      rw [← bary_combo_eq T.noncollinear (embedReal 2 x),
        ← bary_combo_eq T.noncollinear (embedReal 2 q), hx0, hx1, hx2]
    have hy_eq : embedReal 2 y = embedReal 2 q := by
      have hsum := congrArg (fun v : Fin 2 → ℝ ↦ (2 : ℝ) • v - embedReal 2 x) hmid
      rw [hx_eq] at hsum
      ext i; have hi := congrFun hsum i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi; linarith
    exact ⟨embedReal_injective 2 hx_eq, embedReal_injective 2 hy_eq⟩
  constructor
  · rintro (rfl | rfl | rfl)
    · refine ⟨T.A_mem_carrier, h_ext_of _ T.A_mem_carrier fun x y hx hy hmid ↦ ?_⟩
      obtain ⟨_, hx1, hx2⟩ := (hmem_iff x).mp hx; obtain ⟨_, hy1, hy2⟩ := (hmem_iff y).mp hy
      have hp := bary_combo_unique T.noncollinear (by norm_num : (1 : ℝ) + 0 + 0 = 1) v₀
        (by simp [v₀])
      have hb1 : bary1 v₀ v₁ v₂
          ((1 / 2 : ℝ) • embedReal 2 x + (1 / 2 : ℝ) • embedReal 2 y) = 0 := by
        change bary1 (embedReal 2 T.A) (embedReal 2 T.B) (embedReal 2 T.C) _ = 0
        rw [← hmid]; exact hp.2.1
      have hb2 : bary2 v₀ v₁ v₂
          ((1 / 2 : ℝ) • embedReal 2 x + (1 / 2 : ℝ) • embedReal 2 y) = 0 := by
        change bary2 (embedReal 2 T.A) (embedReal 2 T.B) (embedReal 2 T.C) _ = 0
        rw [← hmid]; exact hp.2.2
      rw [bary1_affine' v₀ v₁ v₂ _ _ (by norm_num)] at hb1
      rw [bary2_affine' v₀ v₁ v₂ _ _ (by norm_num)] at hb2
      dsimp only [v₀, v₁, v₂] at hb1 hb2
      have h10 : bary1 (embedReal 2 T.A) (embedReal 2 T.B) (embedReal 2 T.C) (embedReal 2 x) = 0 :=
        by linarith
      have h20 : bary2 (embedReal 2 T.A) (embedReal 2 T.B) (embedReal 2 T.C) (embedReal 2 x) = 0 :=
        by linarith
      have hsx := bary_sum_eq_one v₀ v₁ v₂ (embedReal 2 x)
      have hp0 := hp.1
      dsimp only [v₀, v₁, v₂] at hsx hp0 ⊢
      exact ⟨by linarith, h10.trans hp.2.1.symm, h20.trans hp.2.2.symm⟩
    · refine ⟨T.B_mem_carrier, h_ext_of _ T.B_mem_carrier fun x y hx hy hmid ↦ ?_⟩
      obtain ⟨hx0, _, hx2⟩ := (hmem_iff x).mp hx; obtain ⟨hy0, _, hy2⟩ := (hmem_iff y).mp hy
      have hp := bary_combo_unique T.noncollinear (by norm_num : (0 : ℝ) + 1 + 0 = 1) v₁
        (by simp [v₁])
      have hb0 : bary0 v₀ v₁ v₂
          ((1 / 2 : ℝ) • embedReal 2 x + (1 / 2 : ℝ) • embedReal 2 y) = 0 := by
        change bary0 (embedReal 2 T.A) (embedReal 2 T.B) (embedReal 2 T.C) _ = 0
        rw [← hmid]; exact hp.1
      have hb2 : bary2 v₀ v₁ v₂
          ((1 / 2 : ℝ) • embedReal 2 x + (1 / 2 : ℝ) • embedReal 2 y) = 0 := by
        change bary2 (embedReal 2 T.A) (embedReal 2 T.B) (embedReal 2 T.C) _ = 0
        rw [← hmid]; exact hp.2.2
      rw [bary0_affine' v₀ v₁ v₂ _ _ (by norm_num)] at hb0
      rw [bary2_affine' v₀ v₁ v₂ _ _ (by norm_num)] at hb2
      dsimp only [v₀, v₁, v₂] at hb0 hb2
      have h00 : bary0 (embedReal 2 T.A) (embedReal 2 T.B) (embedReal 2 T.C) (embedReal 2 x) = 0 :=
        by linarith
      have h20 : bary2 (embedReal 2 T.A) (embedReal 2 T.B) (embedReal 2 T.C) (embedReal 2 x) = 0 :=
        by linarith
      have hsx := bary_sum_eq_one v₀ v₁ v₂ (embedReal 2 x)
      have hp1 := hp.2.1
      dsimp only [v₀, v₁, v₂] at hsx hp1 ⊢
      exact ⟨h00.trans hp.1.symm, by linarith, h20.trans hp.2.2.symm⟩
    · refine ⟨T.C_mem_carrier, h_ext_of _ T.C_mem_carrier fun x y hx hy hmid ↦ ?_⟩
      obtain ⟨hx0, hx1, _⟩ := (hmem_iff x).mp hx; obtain ⟨hy0, hy1, _⟩ := (hmem_iff y).mp hy
      have hp := bary_combo_unique T.noncollinear (by norm_num : (0 : ℝ) + 0 + 1 = 1) v₂
        (by simp [v₂])
      have hb0 : bary0 v₀ v₁ v₂
          ((1 / 2 : ℝ) • embedReal 2 x + (1 / 2 : ℝ) • embedReal 2 y) = 0 := by
        change bary0 (embedReal 2 T.A) (embedReal 2 T.B) (embedReal 2 T.C) _ = 0
        rw [← hmid]; exact hp.1
      have hb1 : bary1 v₀ v₁ v₂
          ((1 / 2 : ℝ) • embedReal 2 x + (1 / 2 : ℝ) • embedReal 2 y) = 0 := by
        change bary1 (embedReal 2 T.A) (embedReal 2 T.B) (embedReal 2 T.C) _ = 0
        rw [← hmid]; exact hp.2.1
      rw [bary0_affine' v₀ v₁ v₂ _ _ (by norm_num)] at hb0
      rw [bary1_affine' v₀ v₁ v₂ _ _ (by norm_num)] at hb1
      dsimp only [v₀, v₁, v₂] at hb0 hb1
      have h00 : bary0 (embedReal 2 T.A) (embedReal 2 T.B) (embedReal 2 T.C) (embedReal 2 x) = 0 :=
        by linarith
      have h10 : bary1 (embedReal 2 T.A) (embedReal 2 T.B) (embedReal 2 T.C) (embedReal 2 x) = 0 :=
        by linarith
      have hsx := bary_sum_eq_one v₀ v₁ v₂ (embedReal 2 x)
      have hp2 := hp.2.2
      dsimp only [v₀, v₁, v₂] at hsx hp2 ⊢
      exact ⟨h00.trans hp.1.symm, h10.trans hp.2.1.symm, by linarith⟩
  · rintro ⟨hp, hext⟩; by_contra hnot
    have hpA : p ≠ T.A := fun h ↦ hnot (by simp [h])
    have hpB : p ≠ T.B := fun h ↦ hnot (by simp [h])
    have hpC : p ≠ T.C := fun h ↦ hnot (by simp [h])
    obtain ⟨ht0, ht1, ht2⟩ := (hmem_iff p).mp hp
    let t₀ := bary0 v₀ v₁ v₂ (embedReal 2 p); let t₁ := bary1 v₀ v₁ v₂ (embedReal 2 p)
    let t₂ := bary2 v₀ v₁ v₂ (embedReal 2 p)
    have hsum : t₀ + t₁ + t₂ = 1 := bary_sum_eq_one v₀ v₁ v₂ (embedReal 2 p)
    have hp_eq := (bary_combo_eq T.noncollinear (embedReal 2 p)).symm
    have h_two_pos : (0 < t₀ ∧ 0 < t₁) ∨ (0 < t₀ ∧ 0 < t₂) ∨ (0 < t₁ ∧ 0 < t₂) := by
      rcases eq_or_lt_of_le ht0 with h0 | h0 <;> rcases eq_or_lt_of_le ht1 with h1 | h1 <;>
        rcases eq_or_lt_of_le ht2 with h2 | h2
      · linarith
      · exact absurd (embedReal_injective 2 (by
          change embedReal 2 p = t₀ • v₀ + t₁ • v₁ + t₂ • v₂ at hp_eq
          dsimp [t₀, t₁, t₂] at hp_eq ⊢
          rw [← h0, ← h1, show bary2 v₀ v₁ v₂ (embedReal 2 p) = 1 by linarith] at hp_eq
          simpa [v₂] using hp_eq)) hpC
      · exact absurd (embedReal_injective 2 (by
          change embedReal 2 p = t₀ • v₀ + t₁ • v₁ + t₂ • v₂ at hp_eq
          dsimp [t₀, t₁, t₂] at hp_eq ⊢
          rw [← h0, ← h2, show bary1 v₀ v₁ v₂ (embedReal 2 p) = 1 by linarith] at hp_eq
          simpa [v₁] using hp_eq)) hpB
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
      · exact absurd (embedReal_injective 2 (by
          change embedReal 2 p = t₀ • v₀ + t₁ • v₁ + t₂ • v₂ at hp_eq
          dsimp [t₀, t₁, t₂] at hp_eq ⊢
          rw [← h1, ← h2, show bary0 v₀ v₁ v₂ (embedReal 2 p) = 1 by linarith] at hp_eq
          simpa [v₀] using hp_eq)) hpA
      · exact Or.inr (Or.inl ⟨h0, h2⟩)
      · exact Or.inl ⟨h0, h1⟩
      · exact Or.inl ⟨h0, h1⟩
    have perturb : ∀ (U V : DyadicPlane) (hUV : U ≠ V) (m : ℝ) (hm : 0 < m)
        (h_in : ∀ s : ℝ, |s| ≤ m →
          (embedReal 2 p + s • (embedReal 2 V - embedReal 2 U)) ∈
            convexHull ℝ ({v₀, v₁, v₂} : Set (Fin 2 → ℝ))), False := by
      intro U V hUV m hm h_in
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hm (by norm_num : (1 / 2 : ℝ) < 1)
      let δ := (half ^ k) • (V - U)
      have hk_r : toRealHom (half ^ k) ≤ m := by simpa [toRealHom_apply, half_coe] using hk.le
      have hhk_nn : 0 ≤ toRealHom (half ^ k) := by
        change 0 ≤ (((half ^ k : DyadicRat) : ℚ) : ℝ); push_cast; rw [half_coe]; positivity
      have hconv_img : embedReal 2 '' (({T.A, T.B, T.C} : Finset _) : Set _) = {v₀, v₁, v₂} := by
        simp [v₀, v₁, v₂, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
          Set.image_singleton]
      have hm_mem : p - δ ∈ T.carrier := by
        rw [DyadicTriangle.carrier_def, DyadicTriangle.verts_def, mem_dyadicPolytope_iff, hconv_img]
        convert h_in (-toRealHom (half ^ k)) (by rw [abs_neg, abs_of_nonneg hhk_nn]; exact hk_r)
          using 1
        simp only [δ, embedReal_sub, embedReal_smul]; module
      have hp_mem : p + δ ∈ T.carrier := by
        rw [DyadicTriangle.carrier_def, DyadicTriangle.verts_def, mem_dyadicPolytope_iff, hconv_img]
        simpa [δ, embedReal_add, embedReal_sub, embedReal_smul] using
          h_in (toRealHom (half ^ k)) (by rw [abs_of_nonneg hhk_nn]; exact hk_r)
      have hmid : dyadicMid (p - δ) (p + δ) = p := by
        rw [dyadicMid_module]; funext i
        simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
        calc half * (p i - δ i + (p i + δ i)) = half * 2 * p i := by ring
          _ = p i := by rw [half_mul_two, one_mul]
      have hδ0 : δ = 0 := by
        have hsub := sub_eq_zero.mpr (hext (p - δ) hm_mem (p + δ) hp_mem hmid).1
        simpa [sub_sub_cancel_left] using hsub
      have hhalf_ne : half ^ k ≠ 0 := fun h0 ↦ by
        have hq : ((1 / 2 : ℚ) ^ k) = 0 := by
          simpa [half_coe] using congrArg (fun d : DyadicRat ↦ (d : ℚ)) h0
        have hq_pos : (0 : ℚ) < (1 / 2 : ℚ) ^ k := by positivity
        linarith
      exact hUV (sub_eq_zero.mp ((smul_eq_zero.mp hδ0).resolve_left hhalf_ne)).symm
    have hshift : ∀ (a₀ a₁ a₂ : ℝ), a₀ + a₁ + a₂ = 1 → 0 ≤ a₀ → 0 ≤ a₁ →
        0 ≤ a₂ → ∀ {x : Fin 2 → ℝ}, x = a₀ • v₀ + a₁ • v₁ + a₂ • v₂ →
        x ∈ convexHull ℝ ({v₀, v₁, v₂} : Set (Fin 2 → ℝ)) := by
      intro a₀ a₁ a₂ hs ha0 ha1 ha2 x hx
      rw [mem_convexHull_triangle_iff_bary T.noncollinear]
      obtain ⟨hb0, hb1, hb2⟩ := bary_combo_unique T.noncollinear hs x hx
      rw [hb0, hb1, hb2]; exact ⟨ha0, ha1, ha2⟩
    change 0 ≤ t₀ at ht0; change 0 ≤ t₁ at ht1; change 0 ≤ t₂ at ht2
    rcases h_two_pos with ⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩
    · refine perturb T.A T.B T.A_ne_B (min t₀ t₁) (lt_min h0 h1) fun s hs ↦ ?_
      have hs' := abs_le.mp hs
      refine hshift (t₀ - s) (t₁ + s) t₂ (by linarith)
        (by linarith [hs'.2, min_le_left t₀ t₁])
        (by linarith [hs'.1, min_le_right t₀ t₁]) ht2 (by
        change embedReal 2 p = t₀ • v₀ + t₁ • v₁ + t₂ • v₂ at hp_eq
        dsimp [v₀, v₁, v₂] at hp_eq ⊢; rw [hp_eq]; ext i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring)
    · refine perturb T.A T.C T.A_ne_C (min t₀ t₂) (lt_min h0 h2) fun s hs ↦ ?_
      have hs' := abs_le.mp hs
      refine hshift (t₀ - s) t₁ (t₂ + s) (by linarith)
        (by linarith [hs'.2, min_le_left t₀ t₂]) ht1
        (by linarith [hs'.1, min_le_right t₀ t₂]) (by
        change embedReal 2 p = t₀ • v₀ + t₁ • v₁ + t₂ • v₂ at hp_eq
        dsimp [v₀, v₁, v₂] at hp_eq ⊢; rw [hp_eq]; ext i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring)
    · refine perturb T.B T.C T.B_ne_C (min t₁ t₂) (lt_min h1 h2) fun s hs ↦ ?_
      have hs' := abs_le.mp hs
      refine hshift t₀ (t₁ - s) (t₂ + s) (by linarith) ht0
        (by linarith [hs'.2, min_le_left t₁ t₂])
        (by linarith [hs'.1, min_le_right t₁ t₂]) (by
        change embedReal 2 p = t₀ • v₀ + t₁ • v₁ + t₂ • v₂ at hp_eq
        dsimp [v₀, v₁, v₂] at hp_eq ⊢; rw [hp_eq]; ext i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring)

/-- Any $\circ$-isomorphism between dyadic triangles maps vertices bijectively to vertices. -/
theorem dyadicTriangle_equiv_maps_verts {T₁ T₂ : DyadicTriangle}
    (ι : T₁.carrier ≃∘ T₂.carrier) (p : T₁.carrier) :
    p.1 ∈ ({T₁.A, T₁.B, T₁.C} : Set DyadicPlane) ↔
      (ι p).1 ∈ ({T₂.A, T₂.B, T₂.C} : Set DyadicPlane) := by
  rw [mem_verts_iff_extreme_dyadicTriangle, mem_verts_iff_extreme_dyadicTriangle]
  refine ⟨fun ⟨_, hext⟩ ↦ ⟨(ι p).2, fun x' hx' y' hy' hxy' ↦ ?_⟩,
    fun ⟨_, hext⟩ ↦ ⟨p.2, fun x hx y hy hxy ↦ ?_⟩⟩
  · let x := ι.symm ⟨x', hx'⟩; let y := ι.symm ⟨y', hy'⟩
    have hmid_inv : dyadicMid x.1 y.1 = p.1 := by
      have h1 : dyadicMid x.1 y.1 = (ι.symm ⟨dyadicMid x' y',
          T₂.isDyadicConvex_carrier hx' hy'⟩ : DyadicPlane) :=
        congrArg Subtype.val (ι.symm.map_mid T₂.isDyadicConvex_carrier
          T₁.isDyadicConvex_carrier ⟨x', hx'⟩ ⟨y', hy'⟩).symm
      have h2 : (⟨dyadicMid x' y', T₂.isDyadicConvex_carrier hx' hy'⟩ : T₂.carrier) = ι p :=
        Subtype.ext hxy'
      rw [h1, h2, ι.symm_apply_apply]
    obtain ⟨hx_eq, hy_eq⟩ := hext x.1 x.2 y.1 y.2 hmid_inv
    have hxe : ⟨x', hx'⟩ = ι p := by
      simpa [x] using congrArg (fun z : T₁.carrier ↦ ι z) (Subtype.ext hx_eq : x = p)
    have hye : ⟨y', hy'⟩ = ι p := by
      simpa [y] using congrArg (fun z : T₁.carrier ↦ ι z) (Subtype.ext hy_eq : y = p)
    exact ⟨congrArg Subtype.val hxe, congrArg Subtype.val hye⟩
  · have hmid_fwd : dyadicMid (ι ⟨x, hx⟩).1 (ι ⟨y, hy⟩).1 = (ι p).1 := by
      have h1 : dyadicMid (ι ⟨x, hx⟩).1 (ι ⟨y, hy⟩).1 =
          (ι ⟨dyadicMid x y, T₁.isDyadicConvex_carrier hx hy⟩).1 :=
        congrArg Subtype.val (ι.map_mid T₁.isDyadicConvex_carrier
          T₂.isDyadicConvex_carrier ⟨x, hx⟩ ⟨y, hy⟩).symm
      rw [h1]; exact congrArg (fun z : T₁.carrier ↦ (ι z).1) (Subtype.ext hxy)
    obtain ⟨hx_eq, hy_eq⟩ := hext _ (ι ⟨x, hx⟩).2 _ (ι ⟨y, hy⟩).2 hmid_fwd
    exact ⟨congrArg Subtype.val (ι.injective (Subtype.ext hx_eq)),
      congrArg Subtype.val (ι.injective (Subtype.ext hy_eq))⟩

private theorem triangle_verts_perm_cases {T : DyadicTriangle} {w₀ w₁ w₂ : DyadicPlane}
    (hw0 : w₀ ∈ ({T.A, T.B, T.C} : Set DyadicPlane))
    (hw1 : w₁ ∈ ({T.A, T.B, T.C} : Set DyadicPlane))
    (hw2 : w₂ ∈ ({T.A, T.B, T.C} : Set DyadicPlane))
    (h01 : w₀ ≠ w₁) (h02 : w₀ ≠ w₂) (h12 : w₁ ≠ w₂) :
    (w₀ = T.A ∧ w₁ = T.B ∧ w₂ = T.C) ∨ (w₀ = T.B ∧ w₁ = T.C ∧ w₂ = T.A) ∨
    (w₀ = T.C ∧ w₁ = T.A ∧ w₂ = T.B) ∨ (w₀ = T.A ∧ w₁ = T.C ∧ w₂ = T.B) ∨
    (w₀ = T.B ∧ w₁ = T.A ∧ w₂ = T.C) ∨ (w₀ = T.C ∧ w₁ = T.B ∧ w₂ = T.A) := by
  rcases hw0 with rfl | rfl | rfl <;> rcases hw1 with rfl | rfl | rfl <;>
    rcases hw2 with rfl | rfl | rfl <;> simp_all

private def det2Q (u v : Fin 2 → ℚ) : ℚ := u 0 * v 1 - u 1 * v 0

private theorem det2Q_real (u v : Fin 2 → ℚ) :
    ((det2Q u v : ℚ) : ℝ) = det2 (fun i ↦ (u i : ℝ)) (fun i ↦ (v i : ℝ)) := by
  simp [det2Q, det2_def]

private theorem det2Q_ne_zero_of_det2 {u v : DyadicPlane}
    (h : det2 (embedReal 2 u) (embedReal 2 v) ≠ 0) :
    det2Q (embedRat 2 u) (embedRat 2 v) ≠ 0 := by
  intro h0; apply h
  have hreal : ((det2Q (embedRat 2 u) (embedRat 2 v) : ℚ) : ℝ) =
      det2 (embedReal 2 u) (embedReal 2 v) := by rw [det2Q_real]; rfl
  rw [← hreal, h0, Rat.cast_zero]

private def ratAffineOfTriangles (v₀ v₁ v₂ w₀ w₁ w₂ : Fin 2 → ℚ)
    (hv : det2Q (v₁ - v₀) (v₂ - v₀) ≠ 0) (hw : det2Q (w₁ - w₀) (w₂ - w₀) ≠ 0) :
    (Fin 2 → ℚ) ≃ᵃ[ℚ] (Fin 2 → ℚ) :=
  let D := det2Q (v₁ - v₀) (v₂ - v₀); let E := det2Q (w₁ - w₀) (w₂ - w₀)
  let L : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun := fun x ↦ (det2Q x (v₂ - v₀) / D) • (w₁ - w₀) + (det2Q (v₁ - v₀) x / D) • (w₂ - w₀)
      map_add' := fun _ _ ↦ by
        ext i; simp only [det2Q, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      map_smul' := fun _ _ ↦ by
        ext i; simp only [det2Q, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]; ring }
  let Linv : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun := fun y ↦ (det2Q y (w₂ - w₀) / E) • (v₁ - v₀) + (det2Q (w₁ - w₀) y / E) • (v₂ - v₀)
      map_add' := fun _ _ ↦ by
        ext i; simp only [det2Q, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      map_smul' := fun _ _ ↦ by
        ext i; simp only [det2Q, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]; ring }
  have hleft : ∀ x, Linv (L x) = x := fun x ↦ by
    have h0f : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
    have h1f : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
    ext i; simp only [L, Linv, LinearMap.coe_mk, AddHom.coe_mk, det2Q, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> [rw [h0f]; rw [h1f]] <;>
      field_simp [show D ≠ 0 from hv, show E ≠ 0 from hw] <;>
      simp only [D, E, det2Q, Pi.sub_apply] <;> ring
  have hright : ∀ y, L (Linv y) = y := fun y ↦ by
    have h0f : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
    have h1f : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
    ext i; simp only [L, Linv, LinearMap.coe_mk, AddHom.coe_mk, det2Q, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> [rw [h0f]; rw [h1f]] <;>
      field_simp [show D ≠ 0 from hv, show E ≠ 0 from hw] <;>
      simp only [D, E, det2Q, Pi.sub_apply] <;> ring
  { toFun := fun x ↦ w₀ + L (x - v₀), invFun := fun y ↦ v₀ + Linv (y - w₀)
    left_inv := fun x ↦ by dsimp only; rw [add_sub_cancel_left, hleft, add_sub_cancel]
    right_inv := fun y ↦ by dsimp only; rw [add_sub_cancel_left, hright, add_sub_cancel]
    linear := { toLinearMap := L, invFun := Linv, left_inv := hleft, right_inv := hright }
    map_vadd' := fun p x ↦ by
      change w₀ + L ((x + p) - v₀) = L x + (w₀ + L (p - v₀))
      rw [show (x + p) - v₀ = x + (p - v₀) by abel, L.map_add]; abel }

private theorem ratAffineOfTriangles_combo {v₀ v₁ v₂ w₀ w₁ w₂ : Fin 2 → ℚ}
    (hv : det2Q (v₁ - v₀) (v₂ - v₀) ≠ 0) (hw : det2Q (w₁ - w₀) (w₂ - w₀) ≠ 0)
    {t₀ t₁ t₂ : ℚ} (ht : t₀ + t₁ + t₂ = 1) :
    ratAffineOfTriangles v₀ v₁ v₂ w₀ w₁ w₂ hv hw (t₀ • v₀ + t₁ • v₁ + t₂ • v₂) =
      t₀ • w₀ + t₁ • w₁ + t₂ • w₂ := by
  have ht0 : t₀ = 1 - t₁ - t₂ := by linarith
  let φ := ratAffineOfTriangles v₀ v₁ v₂ w₀ w₁ w₂ hv hw
  have h1 : φ.linear (v₁ - v₀) = w₁ - w₀ := by
    change (det2Q (v₁ - v₀) (v₂ - v₀) / det2Q (v₁ - v₀) (v₂ - v₀)) • (w₁ - w₀) +
      (det2Q (v₁ - v₀) (v₁ - v₀) / det2Q (v₁ - v₀) (v₂ - v₀)) • (w₂ - w₀) = w₁ - w₀
    rw [div_self hv, show det2Q (v₁ - v₀) (v₁ - v₀) = 0 by simp [det2Q]; ring, zero_div,
      one_smul, zero_smul, add_zero]
  have h2 : φ.linear (v₂ - v₀) = w₂ - w₀ := by
    change (det2Q (v₂ - v₀) (v₂ - v₀) / det2Q (v₁ - v₀) (v₂ - v₀)) • (w₁ - w₀) +
      (det2Q (v₁ - v₀) (v₂ - v₀) / det2Q (v₁ - v₀) (v₂ - v₀)) • (w₂ - w₀) = w₂ - w₀
    rw [div_self hv, show det2Q (v₂ - v₀) (v₂ - v₀) = 0 by simp [det2Q]; ring, zero_div,
      zero_smul, one_smul, zero_add]
  have hdiff : (t₀ • v₀ + t₁ • v₁ + t₂ • v₂) - v₀ = t₁ • (v₁ - v₀) + t₂ • (v₂ - v₀) := by
    rw [ht0]; ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hφ_def : φ (t₀ • v₀ + t₁ • v₁ + t₂ • v₂) =
      w₀ + φ.linear ((t₀ • v₀ + t₁ • v₁ + t₂ • v₂) - v₀) := rfl
  rw [hφ_def, hdiff, LinearEquiv.map_add, LinearEquiv.map_smul, LinearEquiv.map_smul, h1, h2, ht0]
  ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private theorem baryQ_combo_mem_carrier {T : DyadicTriangle} {t₀ t₁ t₂ : ℚ}
    (ht0 : 0 ≤ t₀) (ht1 : 0 ≤ t₁) (ht2 : 0 ≤ t₂) (hsum : t₀ + t₁ + t₂ = 1)
    {x : DyadicPlane}
    (hx : embedRat 2 x = t₀ • embedRat 2 T.A + t₁ • embedRat 2 T.B + t₂ • embedRat 2 T.C) :
    x ∈ T.carrier := by
  rw [DyadicTriangle.carrier_def, DyadicTriangle.verts_def, mem_dyadicPolytope_triangle_iff_bary
    T.noncollinear]
  have hx_real : embedReal 2 x =
      (t₀ : ℝ) • embedReal 2 T.A + (t₁ : ℝ) • embedReal 2 T.B + (t₂ : ℝ) • embedReal 2 T.C := by
    ext i; have hq := congrFun hx i
    simp only [embedRat_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hq
    simp only [embedReal_apply, toRealHom_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact_mod_cast hq
  obtain ⟨hb0, hb1, hb2⟩ := bary_combo_unique T.noncollinear (by exact_mod_cast hsum)
    (embedReal 2 x) hx_real
  rw [hb0, hb1, hb2]; exact ⟨by exact_mod_cast ht0, by exact_mod_cast ht1, by exact_mod_cast ht2⟩

private theorem baryQ_of_mem_carrier {T : DyadicTriangle} {x : DyadicPlane} (hx : x ∈ T.carrier) :
    ∃ t₀ t₁ t₂ : ℚ, 0 ≤ t₀ ∧ 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ t₀ + t₁ + t₂ = 1 ∧
      embedRat 2 x = t₀ • embedRat 2 T.A + t₁ • embedRat 2 T.B + t₂ • embedRat 2 T.C := by
  rw [DyadicTriangle.carrier_def, DyadicTriangle.verts_def, mem_dyadicPolytope_triangle_iff_bary
    T.noncollinear] at hx
  have hD := det2Q_ne_zero_of_det2 (u := T.B - T.A) (v := T.C - T.A)
    (by rw [embedReal_sub, embedReal_sub]; exact T.noncollinear)
  let D := det2Q (embedRat 2 T.B - embedRat 2 T.A) (embedRat 2 T.C - embedRat 2 T.A)
  let t₁ := det2Q (embedRat 2 x - embedRat 2 T.A) (embedRat 2 T.C - embedRat 2 T.A) / D
  let t₂ := det2Q (embedRat 2 T.B - embedRat 2 T.A) (embedRat 2 x - embedRat 2 T.A) / D
  let t₀ := 1 - t₁ - t₂
  have hb1_cast : ((t₁ : ℚ) : ℝ) =
      bary1 (embedReal 2 T.A) (embedReal 2 T.B) (embedReal 2 T.C) (embedReal 2 x) := by
    change ((det2Q (embedRat 2 x - embedRat 2 T.A) (embedRat 2 T.C - embedRat 2 T.A) / D : ℚ) :
      ℝ) = det2 (embedReal 2 x - embedReal 2 T.A) (embedReal 2 T.C - embedReal 2 T.A) /
        det2 (embedReal 2 T.B - embedReal 2 T.A) (embedReal 2 T.C - embedReal 2 T.A)
    rw [Rat.cast_div]; congr 1 <;> [rw [det2Q_real]; rw [det2Q_real]] <;>
      simp [det2_def, Rat.cast_sub, embedReal_apply, toRealHom_apply]
  have hb2_cast : ((t₂ : ℚ) : ℝ) =
      bary2 (embedReal 2 T.A) (embedReal 2 T.B) (embedReal 2 T.C) (embedReal 2 x) := by
    change ((det2Q (embedRat 2 T.B - embedRat 2 T.A) (embedRat 2 x - embedRat 2 T.A) / D : ℚ) :
      ℝ) = det2 (embedReal 2 T.B - embedReal 2 T.A) (embedReal 2 x - embedReal 2 T.A) /
        det2 (embedReal 2 T.B - embedReal 2 T.A) (embedReal 2 T.C - embedReal 2 T.A)
    rw [Rat.cast_div]; congr 1 <;> [rw [det2Q_real]; rw [det2Q_real]] <;>
      simp [det2_def, Rat.cast_sub, embedReal_apply, toRealHom_apply]
  have hb0_cast : ((t₀ : ℚ) : ℝ) =
      bary0 (embedReal 2 T.A) (embedReal 2 T.B) (embedReal 2 T.C) (embedReal 2 x) := by
    change ((1 - t₁ - t₂ : ℚ) : ℝ) =
      1 - bary1 (embedReal 2 T.A) (embedReal 2 T.B) (embedReal 2 T.C) (embedReal 2 x) -
        bary2 (embedReal 2 T.A) (embedReal 2 T.B) (embedReal 2 T.C) (embedReal 2 x)
    push_cast; rw [hb1_cast, hb2_cast]
  refine ⟨t₀, t₁, t₂, by exact_mod_cast (hb0_cast ▸ hx.1),
    by exact_mod_cast (hb1_cast ▸ hx.2.1), by exact_mod_cast (hb2_cast ▸ hx.2.2),
    by dsimp [t₀]; ring, ?_⟩
  have h0f : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
  have h1f : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
  ext i; simp only [t₀, t₁, t₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases i <;> [rw [h0f]; rw [h1f]] <;> field_simp [show D ≠ 0 from hD] <;>
    simp only [D, det2Q, Pi.sub_apply] <;> ring

private theorem abs_bary_combo_le {t₀ t₁ t₂ p₀ p₁ p₂ : ℚ}
    (ht0 : 0 ≤ t₀) (ht1 : 0 ≤ t₁) (ht2 : 0 ≤ t₂) (hsum : t₀ + t₁ + t₂ = 1) :
    |t₀ * p₀ + t₁ * p₁ + t₂ * p₂| ≤ max |p₀| (max |p₁| |p₂|) := by
  let M := max |p₀| (max |p₁| |p₂|)
  have hm0 := le_max_left |p₀| (max |p₁| |p₂|)
  have hm1 := le_trans (le_max_left |p₁| |p₂|) (le_max_right |p₀| _)
  have hm2 := le_trans (le_max_right |p₁| |p₂|) (le_max_right |p₀| _)
  calc |t₀ * p₀ + t₁ * p₁ + t₂ * p₂|
      ≤ |t₀ * p₀| + |t₁ * p₁| + |t₂ * p₂| := by
        linarith [abs_add_le (t₀ * p₀ + t₁ * p₁) (t₂ * p₂), abs_add_le (t₀ * p₀) (t₁ * p₁)]
    _ = t₀ * |p₀| + t₁ * |p₁| + t₂ * |p₂| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg ht1, abs_of_nonneg ht2]
    _ ≤ t₀ * M + t₁ * M + t₂ * M := by nlinarith
    _ = M := by rw [show t₀ * M + t₁ * M + t₂ * M = (t₀ + t₁ + t₂) * M by ring, hsum, one_mul]

private theorem exists_dyadic_bary_approx {t₀ t₁ t₂ : ℚ} (ht0 : 0 ≤ t₀) (ht1 : 0 ≤ t₁)
    (ht2 : 0 ≤ t₂) (hsum : t₀ + t₁ + t₂ = 1) {n : ℕ} (hn : 1 ≤ n) :
    ∃ (m a₀ a₁ a₂ : ℕ), a₀ + a₁ + a₂ = 2 ^ m ∧
      (a₀ : ℚ) / (2 : ℚ) ^ m ≤ (2 : ℚ) ^ n / ((2 : ℚ) ^ n - 1) * t₀ ∧
      (a₁ : ℚ) / (2 : ℚ) ^ m ≤ (2 : ℚ) ^ n / ((2 : ℚ) ^ n - 1) * t₁ ∧
      (a₂ : ℚ) / (2 : ℚ) ^ m ≤ (2 : ℚ) ^ n / ((2 : ℚ) ^ n - 1) * t₂ := by
  have h2n_gt1 : (1 : ℚ) < (2 : ℚ) ^ n := by
    exact_mod_cast (by have := Nat.le_self_pow (Nat.ne_of_gt hn) 2; omega : 1 < 2 ^ n)
  have hden_pos : (0 : ℚ) < (2 : ℚ) ^ n - 1 := sub_pos.mpr h2n_gt1
  let α := (2 : ℚ) ^ n / ((2 : ℚ) ^ n - 1); let m := 3 * (2 ^ n - 1)
  have hα_pos : 0 < α := div_pos (by positivity) hden_pos
  have hm_ge : (3 * ((2 : ℚ) ^ n - 1) : ℚ) ≤ (2 : ℚ) ^ m := by
    have hq : ((3 * (2 ^ n - 1) : ℕ) : ℚ) ≤ ((2 ^ m : ℕ) : ℚ) :=
      Nat.cast_le.mpr (Nat.lt_two_pow_self (n := m)).le
    push_cast [Nat.cast_sub (Nat.one_le_two_pow : 1 ≤ 2 ^ n)] at hq
    exact hq
  let f₀ := Nat.floor ((2 : ℚ) ^ m * (α * t₀)); let f₁ := Nat.floor ((2 : ℚ) ^ m * (α * t₁))
  let f₂ := Nat.floor ((2 : ℚ) ^ m * (α * t₂))
  have hf0 := Nat.lt_floor_add_one ((2 : ℚ) ^ m * (α * t₀))
  have hf1 := Nat.lt_floor_add_one ((2 : ℚ) ^ m * (α * t₁))
  have hf2 := Nat.lt_floor_add_one ((2 : ℚ) ^ m * (α * t₂))
  have hα_sum : α * (t₀ + t₁ + t₂) = 1 + 1 / ((2 : ℚ) ^ n - 1) := by
    dsimp [α]; rw [hsum]; field_simp [hden_pos.ne']; ring
  have h3_le : 3 ≤ (2 : ℚ) ^ m / ((2 : ℚ) ^ n - 1) := (le_div_iff₀ hden_pos).mpr hm_ge
  have hsum_gt : (2 : ℚ) ^ m < (f₀ : ℚ) + (f₁ : ℚ) + (f₂ : ℚ) := by
    calc (2 : ℚ) ^ m ≤ (2 : ℚ) ^ m + ((2 : ℚ) ^ m / ((2 : ℚ) ^ n - 1) - 3) := by linarith
      _ = (2 : ℚ) ^ m * (α * (t₀ + t₁ + t₂)) - 3 := by rw [hα_sum]; ring
      _ < (f₀ : ℚ) + (f₁ : ℚ) + (f₂ : ℚ) := by linarith
  have hsum_nat : 2 ^ m ≤ f₀ + f₁ + f₂ := by exact_mod_cast hsum_gt.le
  let a₀ := min f₀ (2 ^ m); let a₁ := min f₁ (2 ^ m - a₀); let a₂ := 2 ^ m - a₀ - a₁
  have ha0_le := min_le_left f₀ (2 ^ m); have ha1_le := min_le_left f₁ (2 ^ m - a₀)
  have ha2_le : a₂ ≤ f₂ := by
    by_cases h0 : a₀ + a₁ = 2 ^ m
    · omega
    · have := min_le_right f₀ (2 ^ m); have := min_le_right f₁ (2 ^ m - a₀)
      have := (min_choice f₁ (2 ^ m - a₀)).resolve_right (by omega)
      have := (min_choice f₀ (2 ^ m)).resolve_right (by omega); omega
  refine ⟨m, a₀, a₁, a₂,
    by have := min_le_right f₀ (2 ^ m); have := min_le_right f₁ (2 ^ m - a₀); omega, ?_, ?_, ?_⟩
  · exact (div_le_iff₀ (by positivity)).mpr
      (le_trans ((Nat.cast_le (α := ℚ)).mpr ha0_le)
        (by rw [mul_comm]; exact Nat.floor_le (by positivity)))
  · exact (div_le_iff₀ (by positivity)).mpr
      (le_trans ((Nat.cast_le (α := ℚ)).mpr ha1_le)
        (by rw [mul_comm]; exact Nat.floor_le (by positivity)))
  · exact (div_le_iff₀ (by positivity)).mpr
      (le_trans ((Nat.cast_le (α := ℚ)).mpr ha2_le)
        (by rw [mul_comm]; exact Nat.floor_le (by positivity)))

private theorem det2_perm_ne_zero {T : DyadicTriangle} {w₀ w₁ w₂ : DyadicPlane}
    (h0 : w₀ ∈ ({T.A, T.B, T.C} : Set DyadicPlane))
    (h1 : w₁ ∈ ({T.A, T.B, T.C} : Set DyadicPlane))
    (h2 : w₂ ∈ ({T.A, T.B, T.C} : Set DyadicPlane))
    (h01 : w₀ ≠ w₁) (h02 : w₀ ≠ w₂) (h12 : w₁ ≠ w₂) :
    det2 (embedReal 2 w₁ - embedReal 2 w₀) (embedReal 2 w₂ - embedReal 2 w₀) ≠ 0 := by
  have hcyc : ∀ u v w : Fin 2 → ℝ, det2 (w - v) (u - v) = det2 (v - u) (w - u) := fun _ _ _ ↦ by
    simp only [det2_def, Pi.sub_apply]; ring
  have hswap : ∀ u v w : Fin 2 → ℝ, det2 (w - u) (v - u) = -det2 (v - u) (w - u) := fun _ _ _ ↦ by
    simp only [det2_def, Pi.sub_apply]; ring
  rcases triangle_verts_perm_cases h0 h1 h2 h01 h02 h12 with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact T.noncollinear
  · rw [hcyc]; exact T.noncollinear
  · rw [hcyc, hcyc]; exact T.noncollinear
  · rw [hswap]; exact neg_ne_zero.mpr T.noncollinear
  · rw [hswap, hcyc]; exact neg_ne_zero.mpr T.noncollinear
  · rw [hswap, hcyc, hcyc]; exact neg_ne_zero.mpr T.noncollinear

private theorem ratAffine_eq_of_eq_on_triangle {v₀ v₁ v₂ : Fin 2 → ℚ}
    (hv : det2Q (v₁ - v₀) (v₂ - v₀) ≠ 0) (ψ₁ ψ₂ : (Fin 2 → ℚ) →ᵃ[ℚ] (Fin 2 → ℚ))
    (h0 : ψ₁ v₀ = ψ₂ v₀) (h1 : ψ₁ v₁ = ψ₂ v₁) (h2 : ψ₁ v₂ = ψ₂ v₂) : ψ₁ = ψ₂ := by
  apply AffineMap.ext; intro x
  let D := det2Q (v₁ - v₀) (v₂ - v₀)
  let t₁ := det2Q (x - v₀) (v₂ - v₀) / D; let t₂ := det2Q (v₁ - v₀) (x - v₀) / D
  have hx : x = (t₁ • (v₁ - v₀) + t₂ • (v₂ - v₀)) +ᵥ v₀ := by
    have h0f : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
    have h1f : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
    ext i; simp only [t₁, t₂, vadd_eq_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> [rw [h0f]; rw [h1f]] <;> field_simp [show D ≠ 0 from hv] <;>
      simp only [D, det2Q, Pi.sub_apply] <;> ring
  have hlin : ∀ w, ψ₁ w = ψ₂ w → ψ₁.linear (w - v₀) = ψ₂.linear (w - v₀) := fun w hw ↦ by
    have a1 := ψ₁.map_vadd v₀ (w - v₀); have a2 := ψ₂.map_vadd v₀ (w - v₀)
    simp only [vadd_eq_add, sub_add_cancel] at a1 a2
    exact add_right_cancel (by rw [← a1, h0, ← a2, hw])
  conv_lhs => rw [hx]
  conv_rhs => rw [hx]
  rw [ψ₁.map_vadd, ψ₂.map_vadd, LinearMap.map_add, LinearMap.map_add,
    LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul,
    hlin v₁ h1, hlin v₂ h2, h0]

private theorem dyadicTriangle_rigidity_rat_aux (T₁ T₂ : DyadicTriangle)
    (ι : T₁.carrier ≃∘ T₂.carrier) (w₀ w₁ w₂ : DyadicPlane)
    (hw0 : (ι ⟨T₁.A, T₁.A_mem_carrier⟩).1 = w₀)
    (hw1 : (ι ⟨T₁.B, T₁.B_mem_carrier⟩).1 = w₁)
    (hw2 : (ι ⟨T₁.C, T₁.C_mem_carrier⟩).1 = w₂)
    (hv : det2Q (embedRat 2 T₁.B - embedRat 2 T₁.A) (embedRat 2 T₁.C - embedRat 2 T₁.A) ≠ 0)
    (hw : det2Q (embedRat 2 w₁ - embedRat 2 w₀) (embedRat 2 w₂ - embedRat 2 w₀) ≠ 0) :
    ∀ x : T₁.carrier, embedRat 2 (ι x).1 =
      ratAffineOfTriangles (embedRat 2 T₁.A) (embedRat 2 T₁.B) (embedRat 2 T₁.C)
        (embedRat 2 w₀) (embedRat 2 w₁) (embedRat 2 w₂) hv hw (embedRat 2 x.1) := by
  let ψ := ratAffineOfTriangles (embedRat 2 T₁.A) (embedRat 2 T₁.B) (embedRat 2 T₁.C)
    (embedRat 2 w₀) (embedRat 2 w₁) (embedRat 2 w₂) hv hw
  have hstep1 : ∀ (k a b c : ℕ), a + b + c = 2 ^ k →
      let d := ((a : DyadicRat) * half ^ k) • T₁.A +
        ((b : DyadicRat) * half ^ k) • T₁.B + ((c : DyadicRat) * half ^ k) • T₁.C
      ∃ hd : d ∈ T₁.carrier, (ι ⟨d, hd⟩).1 = ((a : DyadicRat) * half ^ k) • w₀ +
          ((b : DyadicRat) * half ^ k) • w₁ + ((c : DyadicRat) * half ^ k) • w₂ := by
    intro k; induction k with
    | zero =>
      intro a b c hab; rw [pow_zero] at hab
      rcases (by omega :
          (a = 1 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 1)) with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨by simpa using T₁.A_mem_carrier, by simpa using hw0⟩
      · exact ⟨by simpa using T₁.B_mem_carrier, by simpa using hw1⟩
      · exact ⟨by simpa using T₁.C_mem_carrier, by simpa using hw2⟩
    | succ k ih =>
      intro a b c hab
      let a₁ := min a (2 ^ k); let b₁ := min b (2 ^ k - a₁); let c₁ := 2 ^ k - a₁ - b₁
      let a₂ := a - a₁; let b₂ := b - b₁; let c₂ := c - c₁
      have ha1_le := min_le_left a (2 ^ k); have hb1_le := min_le_left b (2 ^ k - a₁)
      have hc1_le : c₁ ≤ c := by
        by_cases h0 : a₁ + b₁ = 2 ^ k
        · omega
        · have := min_le_right a (2 ^ k); have := min_le_right b (2 ^ k - a₁)
          have := (min_choice b (2 ^ k - a₁)).resolve_right (by omega)
          have := (min_choice a (2 ^ k)).resolve_right (by omega)
          have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ']; ring
          omega
      have hsum1 : a₁ + b₁ + c₁ = 2 ^ k := by
        have := min_le_right a (2 ^ k); have := min_le_right b (2 ^ k - a₁); omega
      have hsum2 : a₂ + b₂ + c₂ = 2 ^ k := by
        have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ']; ring
        omega
      obtain ⟨hd1, hι1⟩ := ih a₁ b₁ c₁ hsum1; obtain ⟨hd2, hι2⟩ := ih a₂ b₂ c₂ hsum2
      let d₁ := ((a₁ : DyadicRat) * half ^ k) • T₁.A +
        ((b₁ : DyadicRat) * half ^ k) • T₁.B + ((c₁ : DyadicRat) * half ^ k) • T₁.C
      let d₂ := ((a₂ : DyadicRat) * half ^ k) • T₁.A +
        ((b₂ : DyadicRat) * half ^ k) • T₁.B + ((c₂ : DyadicRat) * half ^ k) • T₁.C
      let d := ((a : DyadicRat) * half ^ (k + 1)) • T₁.A +
        ((b : DyadicRat) * half ^ (k + 1)) • T₁.B + ((c : DyadicRat) * half ^ (k + 1)) • T₁.C
      have ha_c : (a : DyadicRat) = (a₁ : DyadicRat) + a₂ := by
        exact_mod_cast (by omega : a = a₁ + a₂)
      have hb_c : (b : DyadicRat) = (b₁ : DyadicRat) + b₂ := by
        exact_mod_cast (by omega : b = b₁ + b₂)
      have hc_c : (c : DyadicRat) = (c₁ : DyadicRat) + c₂ := by
        exact_mod_cast (by omega : c = c₁ + c₂)
      have hmid_d : dyadicMid d₁ d₂ = d := by
        rw [dyadicMid_module]; funext i
        simp only [d₁, d₂, d, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha_c, hb_c, hc_c,
          pow_succ']; ring
      have hd_mem : d ∈ T₁.carrier := hmid_d ▸ T₁.isDyadicConvex_carrier hd1 hd2
      refine ⟨hd_mem, ?_⟩
      have hmid_ι := congrArg Subtype.val
        (ι.map_mid T₁.isDyadicConvex_carrier T₂.isDyadicConvex_carrier ⟨d₁, hd1⟩ ⟨d₂, hd2⟩)
      have hsub_d : (⟨dyadicMid d₁ d₂, T₁.isDyadicConvex_carrier hd1 hd2⟩ : T₁.carrier) =
          ⟨d, hd_mem⟩ := Subtype.ext hmid_d
      rw [hsub_d] at hmid_ι
      change (ι ⟨d, hd_mem⟩).1 = dyadicMid (ι ⟨d₁, hd1⟩).1 (ι ⟨d₂, hd2⟩).1 at hmid_ι
      rw [hmid_ι, hι1, hι2, dyadicMid_module]
      funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha_c, hb_c, hc_c, pow_succ']
      ring
  intro x
  obtain ⟨t₀, t₁, t₂, ht0, ht1, ht2, hsum, hx_bary⟩ := baryQ_of_mem_carrier x.2
  have hw0_m : w₀ ∈ ({T₂.A, T₂.B, T₂.C} : Set DyadicPlane) :=
    hw0 ▸ (dyadicTriangle_equiv_maps_verts ι ⟨T₁.A, T₁.A_mem_carrier⟩).mp (Or.inl rfl)
  have hw1_m : w₁ ∈ ({T₂.A, T₂.B, T₂.C} : Set DyadicPlane) :=
    hw1 ▸ (dyadicTriangle_equiv_maps_verts ι ⟨T₁.B, T₁.B_mem_carrier⟩).mp (Or.inr (Or.inl rfl))
  have hw2_m : w₂ ∈ ({T₂.A, T₂.B, T₂.C} : Set DyadicPlane) :=
    hw2 ▸ (dyadicTriangle_equiv_maps_verts ι ⟨T₁.C, T₁.C_mem_carrier⟩).mp (Or.inr (Or.inr rfl))
  ext j
  refine sub_eq_zero.mp (eq_zero_of_two_pow_mul_abs_le
    (C := 2 * max |(T₂.A j : ℚ)| (max |(T₂.B j : ℚ)| |(T₂.C j : ℚ)|)) fun n hn ↦ ?_)
  obtain ⟨m, a₀, a₁, a₂, ha_sum, ha0, ha1, ha2⟩ := exists_dyadic_bary_approx ht0 ht1 ht2 hsum hn
  let d := ((a₀ : DyadicRat) * half ^ m) • T₁.A +
    ((a₁ : DyadicRat) * half ^ m) • T₁.B + ((a₂ : DyadicRat) * half ^ m) • T₁.C
  obtain ⟨hd_mem, hι_d⟩ := hstep1 m a₀ a₁ a₂ ha_sum
  let y : DyadicPlane := (2 : DyadicRat) ^ n • (x.1 - (1 - half ^ n) • d)
  have hxy : x.1 = dyadicAffOp (half ^ n) d y := by
    rw [dyadicAffOp_module]; funext i
    simp only [y, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    calc x.1 i = (1 - half ^ n) * d i + (half ^ n * (2 : DyadicRat) ^ n) *
          (x.1 i - (1 - half ^ n) * d i) := by
            rw [mul_comm (half ^ n), two_pow_mul_half_pow, one_mul]; ring
      _ = (1 - half ^ n) * d i +
          half ^ n * ((2 : DyadicRat) ^ n * (x.1 i - (1 - half ^ n) * d i)) := by ring
  have h2n_ne : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have h2n_sub_pos : (0 : ℚ) < (2 : ℚ) ^ n - 1 := by
    have h1lt : 1 < 2 ^ n := by have := Nat.le_self_pow (Nat.ne_of_gt hn) 2; omega
    have h1ltq : (1 : ℚ) < (2 : ℚ) ^ n := by exact_mod_cast h1lt
    linarith
  let s₀ := (2 : ℚ) ^ n * t₀ - ((2 : ℚ) ^ n - 1) * ((a₀ : ℚ) / (2 : ℚ) ^ m)
  let s₁ := (2 : ℚ) ^ n * t₁ - ((2 : ℚ) ^ n - 1) * ((a₁ : ℚ) / (2 : ℚ) ^ m)
  let s₂ := (2 : ℚ) ^ n * t₂ - ((2 : ℚ) ^ n - 1) * ((a₂ : ℚ) / (2 : ℚ) ^ m)
  have s_nn : ∀ (ti ai : ℚ), ai ≤ (2 : ℚ) ^ n / ((2 : ℚ) ^ n - 1) * ti →
      0 ≤ (2 : ℚ) ^ n * ti - ((2 : ℚ) ^ n - 1) * ai := fun ti ai hai ↦ by
    have h1 := (mul_le_mul_iff_of_pos_left h2n_sub_pos).mpr hai
    rw [show ((2 : ℚ) ^ n - 1) * ((2 : ℚ) ^ n / ((2 : ℚ) ^ n - 1) * ti) = (2 : ℚ) ^ n * ti by
      field_simp [h2n_sub_pos.ne']] at h1
    linarith
  have ha_rat_sum : (a₀ : ℚ) / (2 : ℚ) ^ m + (a₁ : ℚ) / (2 : ℚ) ^ m +
      (a₂ : ℚ) / (2 : ℚ) ^ m = 1 := by
    have hnat : (a₀ : ℚ) + a₁ + a₂ = (2 : ℚ) ^ m := by exact_mod_cast ha_sum
    rw [← add_div, ← add_div, hnat, div_self (pow_ne_zero m (by norm_num))]
  have hs_sum : s₀ + s₁ + s₂ = 1 := by
    dsimp [s₀, s₁, s₂]
    calc _ = (2 : ℚ) ^ n * (t₀ + t₁ + t₂) - ((2 : ℚ) ^ n - 1) *
          ((a₀ : ℚ) / (2 : ℚ) ^ m + a₁ / (2 : ℚ) ^ m + a₂ / (2 : ℚ) ^ m) := by ring
      _ = 1 := by rw [hsum, ha_rat_sum]; ring
  have hdiv : ∀ k₀ : ℕ, (((k₀ : DyadicRat) * half ^ m : DyadicRat) : ℚ) = (k₀ : ℚ) / (2 : ℚ) ^ m :=
    fun k₀ ↦ by
      change (k₀ : ℚ) * (half : ℚ) ^ m = _
      rw [half_coe, one_div, inv_pow, div_eq_mul_inv]
  have hd_rat : embedRat 2 d = ((a₀ : ℚ) / (2 : ℚ) ^ m) • embedRat 2 T₁.A +
      ((a₁ : ℚ) / (2 : ℚ) ^ m) • embedRat 2 T₁.B +
      ((a₂ : ℚ) / (2 : ℚ) ^ m) • embedRat 2 T₁.C := by
    ext i; simp only [d, embedRat_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    change (((a₀ : DyadicRat) * half ^ m : DyadicRat) : ℚ) * (T₁.A i : ℚ) +
      (((a₁ : DyadicRat) * half ^ m : DyadicRat) : ℚ) * (T₁.B i : ℚ) +
      (((a₂ : DyadicRat) * half ^ m : DyadicRat) : ℚ) * (T₁.C i : ℚ) = _
    rw [hdiv a₀, hdiv a₁, hdiv a₂]
  have hy_rat : embedRat 2 y = s₀ • embedRat 2 T₁.A + s₁ • embedRat 2 T₁.B +
      s₂ • embedRat 2 T₁.C := by
    ext i; have hx_i := congrFun hx_bary i; have hd_i := congrFun hd_rat i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx_i hd_i ⊢
    have hy_i : embedRat 2 y i = (2 : ℚ) ^ n *
        (embedRat 2 x.1 i - (1 - (1 / 2 : ℚ) ^ n) * embedRat 2 d i) := by
      change ((2 : ℚ) ^ n) * ((x.1 i : ℚ) - (1 - (half : ℚ) ^ n) * (d i : ℚ)) = _
      rw [half_coe]; rfl
    rw [hy_i, hx_i, hd_i, one_div_pow]; dsimp [s₀, s₁, s₂]; field_simp [h2n_ne]; ring
  have hy_mem : y ∈ T₁.carrier :=
    baryQ_combo_mem_carrier (s_nn _ _ ha0) (s_nn _ _ ha1) (s_nn _ _ ha2) hs_sum hy_rat
  have hhn0 : (0 : DyadicRat) ≤ half ^ n := by
    change (0 : ℚ) ≤ (half : ℚ) ^ n; rw [half_coe]; positivity
  have hhn1 : half ^ n ≤ 1 := by
    change (half : ℚ) ^ n ≤ 1; rw [half_coe]; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hx_sub : (⟨dyadicAffOp (half ^ n) d y,
      dyadicAffOp_mem_of_isDyadicConvex T₁.isDyadicConvex_carrier hd_mem hy_mem hhn0 hhn1⟩ :
      T₁.carrier) = x := Subtype.ext hxy.symm
  have hιx_rat : embedRat 2 (ι x).1 = (1 - (1 / 2 : ℚ) ^ n) • embedRat 2 (ι ⟨d, hd_mem⟩).1 +
      (1 / 2 : ℚ) ^ n • embedRat 2 (ι ⟨y, hy_mem⟩).1 := by
    have hιx_dy : (ι x : DyadicPlane) =
        dyadicAffOp (half ^ n) (ι ⟨d, hd_mem⟩).1 (ι ⟨y, hy_mem⟩).1 := by
      have h := ι.map_dyadicAffOp T₁.isDyadicConvex_carrier ⟨d, hd_mem⟩ ⟨y, hy_mem⟩ hhn0 hhn1
      rwa [hx_sub] at h
    have hq := congrArg (embedRat 2) hιx_dy
    simpa [embedRat_dyadicAffOp, AffineMap.lineMap_apply_module, half_coe] using hq
  have hιd_rat : embedRat 2 (ι ⟨d, hd_mem⟩).1 = ψ (embedRat 2 d) := by
    have hψd : ψ (embedRat 2 d) = ((a₀ : ℚ) / (2 : ℚ) ^ m) • embedRat 2 w₀ +
        ((a₁ : ℚ) / (2 : ℚ) ^ m) • embedRat 2 w₁ +
        ((a₂ : ℚ) / (2 : ℚ) ^ m) • embedRat 2 w₂ := by
      rw [hd_rat]; exact ratAffineOfTriangles_combo hv hw ha_rat_sum
    rw [hψd]; ext i
    rw [congrFun (congrArg (embedRat 2) hι_d) i]
    simp only [embedRat_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    change (((a₀ : DyadicRat) * half ^ m : DyadicRat) : ℚ) * (w₀ i : ℚ) +
      (((a₁ : DyadicRat) * half ^ m : DyadicRat) : ℚ) * (w₁ i : ℚ) +
      (((a₂ : DyadicRat) * half ^ m : DyadicRat) : ℚ) * (w₂ i : ℚ) = _
    rw [hdiv a₀, hdiv a₁, hdiv a₂]
  have hψ_x : ψ (embedRat 2 x.1) =
      (1 - (1 / 2 : ℚ) ^ n) • ψ (embedRat 2 d) + (1 / 2 : ℚ) ^ n • ψ (embedRat 2 y) := by
    have hxq : embedRat 2 x.1 =
        AffineMap.lineMap (embedRat 2 d) (embedRat 2 y) ((1 / 2 : ℚ) ^ n) := by
      simpa [embedRat_dyadicAffOp, half_coe] using congrArg (embedRat 2) hxy
    rw [hxq, ψ.apply_lineMap, AffineMap.lineMap_apply_module]
  have hdiff : embedRat 2 (ι x).1 j - ψ (embedRat 2 x.1) j =
      (1 / 2 : ℚ) ^ n * (embedRat 2 (ι ⟨y, hy_mem⟩).1 j - ψ (embedRat 2 y) j) := by
    have h1 := congrFun hιx_rat j; have h2 := congrFun hψ_x j; have h3 := congrFun hιd_rat j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2; rw [h1, h2, h3]; ring
  have h_iy_b : |embedRat 2 (ι ⟨y, hy_mem⟩).1 j| ≤
      max |(T₂.A j : ℚ)| (max |(T₂.B j : ℚ)| |(T₂.C j : ℚ)|) := by
    obtain ⟨r₀, r₁, r₂, hr0, hr1, hr2, hr_sum, hry⟩ := baryQ_of_mem_carrier (ι ⟨y, hy_mem⟩).2
    have h := congrFun hry j
    change embedRat 2 (ι ⟨y, hy_mem⟩).1 j = r₀ * (T₂.A j : ℚ) + r₁ * (T₂.B j : ℚ) +
      r₂ * (T₂.C j : ℚ) at h
    rw [h]; exact abs_bary_combo_le hr0 hr1 hr2 hr_sum
  have h_ψy_b : |ψ (embedRat 2 y) j| ≤
      max |(T₂.A j : ℚ)| (max |(T₂.B j : ℚ)| |(T₂.C j : ℚ)|) := by
    have hψy : ψ (embedRat 2 y) =
        s₀ • embedRat 2 w₀ + s₁ • embedRat 2 w₁ + s₂ • embedRat 2 w₂ := by
      rw [hy_rat]; exact ratAffineOfTriangles_combo hv hw hs_sum
    have hψy_j : ψ (embedRat 2 y) j =
        s₀ * (w₀ j : ℚ) + s₁ * (w₁ j : ℚ) + s₂ * (w₂ j : ℚ) := congrFun hψy j
    have hwb : ∀ w ∈ ({T₂.A, T₂.B, T₂.C} : Set DyadicPlane),
        |(w j : ℚ)| ≤ max |(T₂.A j : ℚ)| (max |(T₂.B j : ℚ)| |(T₂.C j : ℚ)|) := by
      rintro w (rfl | rfl | rfl)
      · exact le_max_iff.mpr (Or.inl le_rfl)
      · exact le_max_iff.mpr (Or.inr (le_max_iff.mpr (Or.inl le_rfl)))
      · exact le_max_iff.mpr (Or.inr (le_max_iff.mpr (Or.inr le_rfl)))
    have hs0 : 0 ≤ s₀ := s_nn _ _ ha0
    have hs1 : 0 ≤ s₁ := s_nn _ _ ha1
    have hs2 : 0 ≤ s₂ := s_nn _ _ ha2
    have hm0 := hwb w₀ hw0_m; have hm1 := hwb w₁ hw1_m; have hm2 := hwb w₂ hw2_m
    rw [hψy_j]
    exact le_trans (abs_bary_combo_le hs0 hs1 hs2 hs_sum) (max_le hm0 (max_le hm1 hm2))
  calc (2 : ℚ) ^ n * |embedRat 2 (ι x).1 j - ψ (embedRat 2 x.1) j|
      = ((2 : ℚ) ^ n * (1 / 2 : ℚ) ^ n) *
          |embedRat 2 (ι ⟨y, hy_mem⟩).1 j - ψ (embedRat 2 y) j| := by
        rw [hdiff, abs_mul, abs_of_nonneg (by positivity), mul_assoc]
    _ ≤ 2 * max |(T₂.A j : ℚ)| (max |(T₂.B j : ℚ)| |(T₂.C j : ℚ)|) := by
        rw [one_div_pow, mul_one_div_cancel h2n_ne, one_mul]
        linarith [abs_sub_le (embedRat 2 (ι ⟨y, hy_mem⟩).1 j) 0 (ψ (embedRat 2 y) j),
          abs_sub (embedRat 2 (ι ⟨y, hy_mem⟩).1 j) (ψ (embedRat 2 y) j)]

private theorem ratAffine_preserves_dyadicRat (T : DyadicTriangle) (f : T.carrier → DyadicPlane)
    (ψ : (Fin 2 → ℚ) →ᵃ[ℚ] (Fin 2 → ℚ))
    (hf : ∀ x : T.carrier, embedRat 2 (f x) = ψ (embedRat 2 x.1)) (v : DyadicPlane) (i : Fin 2) :
    ψ (embedRat 2 v) i ∈ Rat.subringInvPrime 2 := by
  let q := (half ^ 2) • T.A + (half ^ 2) • T.B + half • T.C
  have hq_rat : embedRat 2 q = (1 / 4 : ℚ) • embedRat 2 T.A +
      (1 / 4 : ℚ) • embedRat 2 T.B + (1 / 2 : ℚ) • embedRat 2 T.C := by
    ext j; simp only [q, embedRat_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    change (half : ℚ) ^ 2 * (T.A j : ℚ) + (half : ℚ) ^ 2 * (T.B j : ℚ) +
      (half : ℚ) * (T.C j : ℚ) = _; rw [half_coe]; ring
  have hq_mem : q ∈ T.carrier :=
    baryQ_combo_mem_carrier (by norm_num) (by norm_num) (by norm_num) (by norm_num) hq_rat
  have hD := det2Q_ne_zero_of_det2 (u := T.B - T.A) (v := T.C - T.A)
    (by rw [embedReal_sub, embedReal_sub]; exact T.noncollinear)
  let D := det2Q (embedRat 2 T.B - embedRat 2 T.A) (embedRat 2 T.C - embedRat 2 T.A)
  have hbasis : ∀ j m : Fin 2,
      ψ.linear (embedRat 2 (fun l ↦ if l = j then (1 : DyadicRat) else 0)) m ∈
        Rat.subringInvPrime 2 := by
    intro j m
    let ej : DyadicPlane := fun l ↦ if l = j then 1 else 0
    let δ₁ := det2Q (embedRat 2 ej) (embedRat 2 T.C - embedRat 2 T.A) / D
    let δ₂ := det2Q (embedRat 2 T.B - embedRat 2 T.A) (embedRat 2 ej) / D
    let δ₀ := -δ₁ - δ₂
    obtain ⟨k, hk⟩ := exists_nat_gt (4 * max |δ₀| (max |δ₁| |δ₂|) + 1)
    have h2k_pos : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
    have h2k_ge : 4 * max |δ₀| (max |δ₁| |δ₂|) + 1 < (2 : ℚ) ^ k :=
      lt_trans hk (two_pow_gt_rat k)
    have h_small : ∀ d : ℚ, |d| ≤ max |δ₀| (max |δ₁| |δ₂|) → |d / (2 : ℚ) ^ k| ≤ 1 / 4 :=
      fun d hd ↦ by
        rw [abs_div, abs_of_pos h2k_pos, div_le_div_iff₀ h2k_pos (by norm_num)]; nlinarith
    let qj := q + (half ^ k) • ej
    have hqj_rat : embedRat 2 qj = ((1 / 4 : ℚ) + δ₀ / (2 : ℚ) ^ k) • embedRat 2 T.A +
        ((1 / 4 : ℚ) + δ₁ / (2 : ℚ) ^ k) • embedRat 2 T.B +
        ((1 / 2 : ℚ) + δ₂ / (2 : ℚ) ^ k) • embedRat 2 T.C := by
      have hej_bary : embedRat 2 ej =
          δ₀ • embedRat 2 T.A + δ₁ • embedRat 2 T.B + δ₂ • embedRat 2 T.C := by
        have h0f : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
        have h1f : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
        ext l; simp only [δ₀, δ₁, δ₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        fin_cases l <;> [rw [h0f]; rw [h1f]] <;> field_simp [show D ≠ 0 from hD] <;>
          simp only [D, det2Q, Pi.sub_apply] <;> ring
      ext l; have hq_l := congrFun hq_rat l; have he_l := congrFun hej_bary l
      simp only [qj, embedRat_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hq_l he_l ⊢
      change (q l : ℚ) + (half : ℚ) ^ k * (ej l : ℚ) = _
      rw [half_coe, one_div_pow]
      change embedRat 2 q l + (1 / (2 : ℚ) ^ k) * embedRat 2 ej l = _
      change embedRat 2 q l = _ at hq_l; change embedRat 2 ej l = _ at he_l
      rw [hq_l, he_l]; ring
    have hqj_mem : qj ∈ T.carrier := baryQ_combo_mem_carrier
      (by linarith [abs_le.mp (h_small δ₀ (le_max_left _ _))])
      (by linarith [abs_le.mp (h_small δ₁ (le_trans (le_max_left _ _) (le_max_right _ _)))])
      (by linarith [abs_le.mp (h_small δ₂ (le_trans (le_max_right _ _) (le_max_right _ _)))])
      (by dsimp [δ₀]; ring) hqj_rat
    have hdiff : ψ.linear (embedRat 2 ej) =
        (2 : ℚ) ^ k • (embedRat 2 (f ⟨qj, hqj_mem⟩) - embedRat 2 (f ⟨q, hq_mem⟩)) := by
      rw [hf ⟨qj, hqj_mem⟩, hf ⟨q, hq_mem⟩]
      have hqj_vadd : embedRat 2 qj = ((1 / 2 : ℚ) ^ k • embedRat 2 ej) +ᵥ embedRat 2 q := by
        ext l; simp only [qj, vadd_eq_add, embedRat_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        change (q l : ℚ) + (half : ℚ) ^ k * (ej l : ℚ) = _; rw [half_coe]; ring
      rw [hqj_vadd, ψ.map_vadd, vadd_eq_add, add_sub_cancel_right, LinearMap.map_smul, smul_smul,
        one_div_pow, mul_one_div_cancel h2k_pos.ne', one_smul]
    rw [hdiff]
    change (2 : ℚ) ^ k * (((f ⟨qj, hqj_mem⟩) m : ℚ) - ((f ⟨q, hq_mem⟩) m : ℚ)) ∈
      Rat.subringInvPrime 2
    exact (Rat.subringInvPrime 2).mul_mem
      ((Rat.subringInvPrime 2).pow_mem (natCast_mem (Rat.subringInvPrime 2) 2) k)
      ((Rat.subringInvPrime 2).sub_mem (f ⟨qj, hqj_mem⟩ m).2 (f ⟨q, hq_mem⟩ m).2)
  let e₀ : DyadicPlane := fun l ↦ if l = 0 then 1 else 0
  let e₁ : DyadicPlane := fun l ↦ if l = 1 then 1 else 0
  have hdecomp : ∀ u : DyadicPlane,
      embedRat 2 u = (u 0 : ℚ) • embedRat 2 e₀ + (u 1 : ℚ) • embedRat 2 e₁ :=
    fun u ↦ by ext l; fin_cases l <;> simp [e₀, e₁]
  have hψ0 : ψ 0 i ∈ Rat.subringInvPrime 2 := by
    have hq_vadd : ψ (embedRat 2 q) = ψ.linear (embedRat 2 q) + ψ 0 := by
      simpa [vadd_eq_add] using ψ.map_vadd 0 (embedRat 2 q)
    rw [show ψ 0 = embedRat 2 (f ⟨q, hq_mem⟩) -
      ((q 0 : ℚ) • ψ.linear (embedRat 2 e₀) + (q 1 : ℚ) • ψ.linear (embedRat 2 e₁)) by
        rw [hf ⟨q, hq_mem⟩, hq_vadd, hdecomp q, LinearMap.map_add, LinearMap.map_smul,
          LinearMap.map_smul]; abel]
    exact (Rat.subringInvPrime 2).sub_mem (f ⟨q, hq_mem⟩ i).2
      ((Rat.subringInvPrime 2).add_mem ((Rat.subringInvPrime 2).mul_mem (q 0).2 (hbasis 0 i))
        ((Rat.subringInvPrime 2).mul_mem (q 1).2 (hbasis 1 i)))
  have hv_vadd : ψ (embedRat 2 v) = ψ 0 + ψ.linear (embedRat 2 v) := by
    simpa [vadd_eq_add, add_comm] using ψ.map_vadd 0 (embedRat 2 v)
  rw [hv_vadd, hdecomp v, LinearMap.map_add, LinearMap.map_smul, LinearMap.map_smul]
  exact (Rat.subringInvPrime 2).add_mem hψ0
    ((Rat.subringInvPrime 2).add_mem ((Rat.subringInvPrime 2).mul_mem (v 0).2 (hbasis 0 i))
      ((Rat.subringInvPrime 2).mul_mem (v 1).2 (hbasis 1 i)))

/-- **2D Algebraic-to-Affine Rigidity**: every $\circ$-isomorphism $\iota : T_1 \simeq_\circ T_2$
between dyadic triangles extends uniquely to an affine automorphism
$\varphi \in \mathrm{GA}(2, \mathbb{D})$. -/
theorem dyadicTriangle_rigidity (T₁ T₂ : DyadicTriangle) (ι : T₁.carrier ≃∘ T₂.carrier) :
    ∃! φ : DyadicPlane ≃ᵃ[DyadicRat] DyadicPlane,
      φ '' T₁.carrier = T₂.carrier ∧
      (∀ x : T₁.carrier, (ι x : DyadicPlane) = φ x.1) ∧
      (∀ p ∈ T₁.verts, φ p ∈ T₂.verts) := by
  let w₀ := (ι ⟨T₁.A, T₁.A_mem_carrier⟩).1
  let w₁ := (ι ⟨T₁.B, T₁.B_mem_carrier⟩).1
  let w₂ := (ι ⟨T₁.C, T₁.C_mem_carrier⟩).1
  have hm0 := (dyadicTriangle_equiv_maps_verts ι ⟨T₁.A, T₁.A_mem_carrier⟩).mp (Or.inl rfl)
  have hm1 := (dyadicTriangle_equiv_maps_verts ι ⟨T₁.B, T₁.B_mem_carrier⟩).mp (Or.inr (Or.inl rfl))
  have hm2 := (dyadicTriangle_equiv_maps_verts ι ⟨T₁.C, T₁.C_mem_carrier⟩).mp (Or.inr (Or.inr rfl))
  have hw_det := det2_perm_ne_zero hm0 hm1 hm2
    (fun h ↦ T₁.A_ne_B (congrArg Subtype.val (ι.injective (Subtype.ext h))))
    (fun h ↦ T₁.A_ne_C (congrArg Subtype.val (ι.injective (Subtype.ext h))))
    (fun h ↦ T₁.B_ne_C (congrArg Subtype.val (ι.injective (Subtype.ext h))))
  have hvQ := det2Q_ne_zero_of_det2 (u := T₁.B - T₁.A) (v := T₁.C - T₁.A)
    (by rw [embedReal_sub, embedReal_sub]; exact T₁.noncollinear)
  have hwQ := det2Q_ne_zero_of_det2 (u := w₁ - w₀) (v := w₂ - w₀)
    (by rw [embedReal_sub, embedReal_sub]; exact hw_det)
  let ψ := ratAffineOfTriangles (embedRat 2 T₁.A) (embedRat 2 T₁.B) (embedRat 2 T₁.C)
    (embedRat 2 w₀) (embedRat 2 w₁) (embedRat 2 w₂) hvQ hwQ
  have hψ_ι := dyadicTriangle_rigidity_rat_aux T₁ T₂ ι w₀ w₁ w₂ rfl rfl rfl hvQ hwQ
  have hψ_symm_ι : ∀ y : T₂.carrier, embedRat 2 (ι.symm y).1 = ψ.symm (embedRat 2 y.1) := by
    intro y; have h := hψ_ι (ι.symm y); rw [ι.apply_symm_apply] at h
    exact (ψ.symm_apply_eq.mpr h).symm
  have hf_mem := ratAffine_preserves_dyadicRat T₁ (fun x ↦ (ι x).1) ψ.toAffineMap hψ_ι
  have hb_mem :=
    ratAffine_preserves_dyadicRat T₂ (fun y ↦ (ι.symm y).1) ψ.symm.toAffineMap hψ_symm_ι
  have hl_mem : ∀ v i, ψ.linear (embedRat 2 v) i ∈ Rat.subringInvPrime 2 := fun v i ↦ by
    have h := ψ.map_vadd 0 (embedRat 2 v); simp only [vadd_eq_add, add_zero] at h
    have h0 : embedRat 2 (0 : DyadicPlane) = 0 := by ext j; simp
    have hlin : ψ.linear (embedRat 2 v) i = ψ (embedRat 2 v) i - ψ (embedRat 2 0) i := by
      rw [h0, h]; change ψ.linear (embedRat 2 v) i = ψ.linear (embedRat 2 v) i + ψ 0 i - ψ 0 i
      ring
    rw [hlin]; exact (Rat.subringInvPrime 2).sub_mem (hf_mem v i) (hf_mem 0 i)
  have hlinv_mem : ∀ w i, ψ.symm.linear (embedRat 2 w) i ∈ Rat.subringInvPrime 2 := fun w i ↦ by
    have h := ψ.symm.map_vadd 0 (embedRat 2 w); simp only [vadd_eq_add, add_zero] at h
    have h0 : embedRat 2 (0 : DyadicPlane) = 0 := by ext j; simp
    have hlin : ψ.symm.linear (embedRat 2 w) i =
        ψ.symm (embedRat 2 w) i - ψ.symm (embedRat 2 0) i := by
      rw [h0, h]; change ψ.symm.linear (embedRat 2 w) i =
        ψ.symm.linear (embedRat 2 w) i + ψ.symm 0 i - ψ.symm 0 i; ring
    rw [hlin]; exact (Rat.subringInvPrime 2).sub_mem (hb_mem w i) (hb_mem 0 i)
  let toF : DyadicPlane → DyadicPlane := fun v i ↦ ⟨ψ (embedRat 2 v) i, hf_mem v i⟩
  let invF : DyadicPlane → DyadicPlane := fun w i ↦ ⟨ψ.symm (embedRat 2 w) i, hb_mem w i⟩
  let toL : DyadicPlane → DyadicPlane := fun v i ↦ ⟨ψ.linear (embedRat 2 v) i, hl_mem v i⟩
  let invL : DyadicPlane → DyadicPlane := fun w i ↦ ⟨ψ.symm.linear (embedRat 2 w) i, hlinv_mem w i⟩
  have htoF : ∀ v, embedRat 2 (toF v) = ψ (embedRat 2 v) := fun _ ↦ rfl
  have hinvF : ∀ w, embedRat 2 (invF w) = ψ.symm (embedRat 2 w) := fun _ ↦ rfl
  have htoL : ∀ v, embedRat 2 (toL v) = ψ.linear (embedRat 2 v) := fun _ ↦ rfl
  have hinvL : ∀ w, embedRat 2 (invL w) = ψ.symm.linear (embedRat 2 w) := fun _ ↦ rfl
  let L : DyadicPlane ≃ₗ[DyadicRat] DyadicPlane :=
    { toFun := toL, invFun := invL
      left_inv := fun v ↦ embedRat_injective 2 (by
        rw [hinvL, htoL]; exact ψ.linear.symm_apply_apply _)
      right_inv := fun w ↦ embedRat_injective 2 (by
        rw [htoL, hinvL]; exact ψ.linear.apply_symm_apply _)
      map_add' := fun u v ↦ embedRat_injective 2 (by
        rw [embedRat_add, htoL, htoL, htoL, embedRat_add, LinearEquiv.map_add])
      map_smul' := fun r v ↦ embedRat_injective 2 (by
        change embedRat 2 (toL (r • v)) = embedRat 2 (r • toL v)
        rw [htoL, show embedRat 2 (r • v) = (r : ℚ) • embedRat 2 v by ext j; simp,
          LinearEquiv.map_smul, ← htoL]; ext j; simp) }
  let φ : DyadicPlane ≃ᵃ[DyadicRat] DyadicPlane :=
    { toFun := toF, invFun := invF
      left_inv := fun v ↦ embedRat_injective 2 (by rw [hinvF, htoF, ψ.symm_apply_apply])
      right_inv := fun w ↦ embedRat_injective 2 (by rw [htoF, hinvF, ψ.apply_symm_apply])
      linear := L
      map_vadd' := fun p v ↦ embedRat_injective 2 (by
        change embedRat 2 (toF (v + p)) = embedRat 2 (toL v + toF p)
        rw [htoF, embedRat_add, embedRat_add, htoL, htoF, ← vadd_eq_add (embedRat 2 v),
          ψ.map_vadd, vadd_eq_add]) }
  have hφ_ι : ∀ x : T₁.carrier, (ι x : DyadicPlane) = φ x.1 := fun x ↦
    embedRat_injective 2 ((hψ_ι x).trans (htoF x.1).symm)
  have hφ_img : φ '' T₁.carrier = T₂.carrier := by
    ext y; refine ⟨?_, fun hy ↦ ⟨(ι.symm ⟨y, hy⟩).1, (ι.symm ⟨y, hy⟩).2, ?_⟩⟩
    · rintro ⟨x, hx, rfl⟩; rw [← hφ_ι ⟨x, hx⟩]; exact (ι ⟨x, hx⟩).2
    · rw [← hφ_ι (ι.symm ⟨y, hy⟩), ι.apply_symm_apply]
  have hφ_verts : ∀ p ∈ T₁.verts, φ p ∈ T₂.verts := by
    intro p hp
    have hp_c : p ∈ T₁.carrier := subset_dyadicPolytope T₁.verts hp
    rw [DyadicTriangle.verts_def] at hp ⊢
    have hp' : (ι ⟨p, hp_c⟩).1 ∈ ({T₂.A, T₂.B, T₂.C} : Set DyadicPlane) :=
      (dyadicTriangle_equiv_maps_verts ι ⟨p, hp_c⟩).mp (by simpa using hp)
    rw [hφ_ι ⟨p, hp_c⟩] at hp'; simpa using hp'
  refine ⟨φ, ⟨hφ_img, hφ_ι, hφ_verts⟩, fun φ' ⟨_, hφ'_ι, _⟩ ↦ ?_⟩
  obtain ⟨M, b, rfl⟩ := exists_gl_add_of_affineEquiv φ'
  let ψ' : (Fin 2 → ℚ) →ᵃ[ℚ] (Fin 2 → ℚ) :=
    { toFun := fun y ↦ Matrix.vecMul y (toRatHom.mapMatrix (M : Matrix (Fin 2) (Fin 2) DyadicRat)) +
        embedRat 2 b
      linear :=
        { toFun := fun v ↦
            Matrix.vecMul v (toRatHom.mapMatrix (M : Matrix (Fin 2) (Fin 2) DyadicRat))
          map_add' := fun u v ↦ by
            ext j; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring
          map_smul' := fun r v ↦ by
            ext j; simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
              smul_eq_mul, RingHom.id_apply]; ring }
      map_vadd' := fun p v ↦ by
        ext j; simp only [vadd_eq_add, Pi.add_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
          LinearMap.coe_mk, AddHom.coe_mk]; ring }
  have hψ'_apply : ∀ z : DyadicPlane, embedRat 2 (dyadicAffineOfMatrix M b z) = ψ' (embedRat 2 z) :=
    fun z ↦ by
      ext j; simp only [ψ', dyadicAffineOfMatrix_apply, embedRat_apply, Pi.add_apply, Matrix.vecMul,
        dotProduct, Fin.sum_univ_two, Matrix.map_apply, RingHom.mapMatrix_apply, coe_toRatHom,
        AffineMap.coe_mk]
      change ((z 0 * M 0 j + z 1 * M 1 j + b j : DyadicRat) : ℚ) = _
      push_cast; ring
  have hψ'_eq : ψ' = ψ.toAffineMap := by
    refine ratAffine_eq_of_eq_on_triangle hvQ ψ' ψ.toAffineMap ?_ ?_ ?_
    · change ψ' (embedRat 2 T₁.A) = ψ.toAffineMap (embedRat 2 T₁.A)
      rw [← hψ'_apply T₁.A, ← hφ'_ι ⟨T₁.A, T₁.A_mem_carrier⟩, hψ_ι]; rfl
    · change ψ' (embedRat 2 T₁.B) = ψ.toAffineMap (embedRat 2 T₁.B)
      rw [← hψ'_apply T₁.B, ← hφ'_ι ⟨T₁.B, T₁.B_mem_carrier⟩, hψ_ι]; rfl
    · change ψ' (embedRat 2 T₁.C) = ψ.toAffineMap (embedRat 2 T₁.C)
      rw [← hψ'_apply T₁.C, ← hφ'_ι ⟨T₁.C, T₁.C_mem_carrier⟩, hψ_ι]; rfl
  apply AffineEquiv.ext; intro z; apply embedRat_injective 2
  rw [hψ'_apply z, hψ'_eq]; exact (htoF z).symm

/-- If two dyadic triangles are $\circ$-isomorphic, their areas differ by a power of $2$. -/
theorem dyadicTriangle_area_ratio_of_equiv {T₁ T₂ : DyadicTriangle}
    (h : Nonempty (T₁.carrier ≃∘ T₂.carrier)) : ∃ k : ℤ, T₂.area = (2 : ℝ) ^ k * T₁.area := by
  obtain ⟨ι⟩ := h
  obtain ⟨φ, -, -, hverts⟩ := (dyadicTriangle_rigidity T₁ T₂ ι).exists
  obtain ⟨k, hk⟩ := T₁.exists_two_zpow_area_map φ
  have hw0 : φ T₁.A ∈ ({T₂.A, T₂.B, T₂.C} : Set DyadicPlane) := by
    simpa [DyadicTriangle.verts_def] using hverts T₁.A T₁.A_mem_verts
  have hw1 : φ T₁.B ∈ ({T₂.A, T₂.B, T₂.C} : Set DyadicPlane) := by
    simpa [DyadicTriangle.verts_def] using hverts T₁.B T₁.B_mem_verts
  have hw2 : φ T₁.C ∈ ({T₂.A, T₂.B, T₂.C} : Set DyadicPlane) := by
    simpa [DyadicTriangle.verts_def] using hverts T₁.C T₁.C_mem_verts
  have h01 : φ T₁.A ≠ φ T₁.B := fun he ↦ T₁.A_ne_B (φ.injective he)
  have h02 : φ T₁.A ≠ φ T₁.C := fun he ↦ T₁.A_ne_C (φ.injective he)
  have h12 : φ T₁.B ≠ φ T₁.C := fun he ↦ T₁.B_ne_C (φ.injective he)
  have hcyc : ∀ u v w : Fin 2 → ℝ, det2 (w - v) (u - v) = det2 (v - u) (w - u) := fun _ _ _ ↦ by
    simp only [det2_def, Pi.sub_apply]; ring
  have hswap : ∀ u v w : Fin 2 → ℝ, det2 (w - u) (v - u) = -det2 (v - u) (w - u) := fun _ _ _ ↦ by
    simp only [det2_def, Pi.sub_apply]; ring
  have hdet_abs : |det2 (embedReal 2 (φ T₁.B) - embedReal 2 (φ T₁.A))
      (embedReal 2 (φ T₁.C) - embedReal 2 (φ T₁.A))| =
      |det2 (embedReal 2 T₂.B - embedReal 2 T₂.A) (embedReal 2 T₂.C - embedReal 2 T₂.A)| := by
    rcases triangle_verts_perm_cases hw0 hw1 hw2 h01 h02 h12 with
      ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · rw [h0, h1, h2]
    · rw [h0, h1, h2, hcyc]
    · rw [h0, h1, h2, hcyc, hcyc]
    · rw [h0, h1, h2, hswap, abs_neg]
    · rw [h0, h1, h2, hswap, hcyc, abs_neg]
    · rw [h0, h1, h2, hswap, hcyc, hcyc, abs_neg]
  have harea_eq : (T₁.map φ).area = T₂.area := by
    rw [DyadicTriangle.area_def, DyadicTriangle.area_def, DyadicTriangle.signedArea_def,
      DyadicTriangle.signedArea_def, DyadicTriangle.map_A, DyadicTriangle.map_B,
      DyadicTriangle.map_C, abs_mul, abs_mul, hdet_abs]
  exact ⟨k, harea_eq.symm.trans hk⟩

/-- If two dyadic triangles are $\circ$-isomorphic, their boundary types agree up to cyclic shifts
and orientation reversal (`DihedralBoundaryEq`). -/
theorem dyadicTriangle_dihedralBoundaryEq_of_equiv {T₁ T₂ : DyadicTriangle}
    (h : Nonempty (T₁.carrier ≃∘ T₂.carrier)) :
    DihedralBoundaryEq T₁.boundaryType T₂.boundaryType := by
  obtain ⟨ι⟩ := h
  obtain ⟨φ, -, -, hverts⟩ := (dyadicTriangle_rigidity T₁ T₂ ι).exists
  have hw0 : φ T₁.A ∈ ({T₂.A, T₂.B, T₂.C} : Set DyadicPlane) := by
    simpa [DyadicTriangle.verts_def] using hverts T₁.A T₁.A_mem_verts
  have hw1 : φ T₁.B ∈ ({T₂.A, T₂.B, T₂.C} : Set DyadicPlane) := by
    simpa [DyadicTriangle.verts_def] using hverts T₁.B T₁.B_mem_verts
  have hw2 : φ T₁.C ∈ ({T₂.A, T₂.B, T₂.C} : Set DyadicPlane) := by
    simpa [DyadicTriangle.verts_def] using hverts T₁.C T₁.C_mem_verts
  have h01 : φ T₁.A ≠ φ T₁.B := fun he ↦ T₁.A_ne_B (φ.injective he)
  have h02 : φ T₁.A ≠ φ T₁.C := fun he ↦ T₁.A_ne_C (φ.injective he)
  have h12 : φ T₁.B ≠ φ T₁.C := fun he ↦ T₁.B_ne_C (φ.injective he)
  rw [← DyadicTriangle.boundaryType_map φ T₁, dihedralBoundaryEq_iff_multiset]
  simp only [DyadicTriangle.boundaryType_zero, DyadicTriangle.boundaryType_one,
    DyadicTriangle.boundaryType_two, DyadicTriangle.map_A, DyadicTriangle.map_B,
    DyadicTriangle.map_C]
  rcases triangle_verts_perm_cases hw0 hw1 hw2 h01 h02 h12 with
    ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · rw [h0, h1, h2]
  · rw [h0, h1, h2]
    exact Quot.sound ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _))
  · rw [h0, h1, h2]
    exact Quot.sound ((List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _)))
  · rw [h0, h1, h2, segmentType_symm T₂.A T₂.C, segmentType_symm T₂.C T₂.B,
      segmentType_symm T₂.B T₂.A]
    exact Quot.sound ((List.Perm.swap _ _ _).trans
      ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)))
  · rw [h0, h1, h2, segmentType_symm T₂.B T₂.A, segmentType_symm T₂.A T₂.C,
      segmentType_symm T₂.C T₂.B]
    exact Quot.sound (List.Perm.cons _ (List.Perm.swap _ _ _))
  · rw [h0, h1, h2, segmentType_symm T₂.C T₂.B, segmentType_symm T₂.B T₂.A,
      segmentType_symm T₂.A T₂.C]
    exact Quot.sound (List.Perm.swap _ _ _)

/-- When an affine equivalence mapping $T_1$ onto $T_2$ has positive determinant and both triangles
have the same vertex orientation, their boundary types are cyclically equal (`CyclicBoundaryEq`). -/
theorem dyadicTriangle_cyclicBoundaryEq_of_same_orient {T₁ T₂ : DyadicTriangle}
    {M : GL (Fin 2) DyadicRat} {b : DyadicPlane}
    (himg : dyadicAffineOfMatrix M b '' T₁.carrier = T₂.carrier)
    (hdet : 0 < (M : Matrix (Fin 2) (Fin 2) DyadicRat).det)
    (horient : T₁.IsClockwise ↔ T₂.IsClockwise) :
    CyclicBoundaryEq T₁.boundaryType T₂.boundaryType := by
  let φ := dyadicAffineOfMatrix M b
  let ι : T₁.carrier ≃∘ T₂.carrier := DyadicMidEquiv.equivOfAffineEquiv φ himg
  have hmaps : ∀ p : T₁.carrier, (ι p).1 = φ p.1 := fun _ ↦ rfl
  have hw0 := (dyadicTriangle_equiv_maps_verts ι ⟨T₁.A, T₁.A_mem_carrier⟩).mp (Or.inl rfl)
  have hw1 := (dyadicTriangle_equiv_maps_verts ι ⟨T₁.B, T₁.B_mem_carrier⟩).mp (Or.inr (Or.inl rfl))
  have hw2 := (dyadicTriangle_equiv_maps_verts ι ⟨T₁.C, T₁.C_mem_carrier⟩).mp (Or.inr (Or.inr rfl))
  rw [hmaps] at hw0 hw1 hw2
  have h01 : φ T₁.A ≠ φ T₁.B := fun he ↦ T₁.A_ne_B (φ.injective he)
  have h02 : φ T₁.A ≠ φ T₁.C := fun he ↦ T₁.A_ne_C (φ.injective he)
  have h12 : φ T₁.B ≠ φ T₁.C := fun he ↦ T₁.B_ne_C (φ.injective he)
  have hdet_r : 0 < toRealHom ((M : Matrix (Fin 2) (Fin 2) DyadicRat).det) := by
    rw [← map_zero toRealHom]; exact toRealHom_strictMono hdet
  have hsign : (T₁.map φ).signedArea < 0 ↔ T₂.signedArea < 0 := by
    have hmul : (T₁.map φ).signedArea =
        T₁.signedArea * toRealHom ((M : Matrix (Fin 2) (Fin 2) DyadicRat).det) := by
      dsimp [φ]; exact T₁.signedArea_map_of_matrix M b
    rw [hmul, mul_neg_iff, or_iff_right (fun h ↦ absurd h.2 (not_lt.mpr hdet_r.le)),
      and_iff_left hdet_r]
    exact horient
  have h_opp_absurd : ∀ s : ℝ, s ≠ 0 → (s < 0 ↔ -s < 0) → False := by
    intro s hs hiff; rcases lt_trichotomy s 0 with h | rfl | h
    · linarith [hiff.mp h]
    · exact hs rfl
    · exact h.not_gt (hiff.mpr (by linarith))
  rw [← DyadicTriangle.boundaryType_map φ T₁]
  simp only [DyadicTriangle.boundaryType, DyadicTriangle.map_A, DyadicTriangle.map_B,
    DyadicTriangle.map_C]
  rcases triangle_verts_perm_cases hw0 hw1 hw2 h01 h02 h12 with
    ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
    rw [h0, h1, h2]
  · exact Or.inl ⟨rfl, rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
  · exfalso; apply h_opp_absurd T₂.signedArea T₂.signedArea_ne_zero
    have hrev : (T₁.map φ).signedArea = -T₂.signedArea := by
      simp only [DyadicTriangle.signedArea_def, DyadicTriangle.map_A, DyadicTriangle.map_B,
        DyadicTriangle.map_C, h0, h1, h2, det2_def, Pi.sub_apply]; ring
    exact (hrev ▸ hsign).symm
  · exfalso; apply h_opp_absurd T₂.signedArea T₂.signedArea_ne_zero
    have hrev : (T₁.map φ).signedArea = -T₂.signedArea := by
      simp only [DyadicTriangle.signedArea_def, DyadicTriangle.map_A, DyadicTriangle.map_B,
        DyadicTriangle.map_C, h0, h1, h2, det2_def, Pi.sub_apply]; ring
    exact (hrev ▸ hsign).symm
  · exfalso; apply h_opp_absurd T₂.signedArea T₂.signedArea_ne_zero
    have hrev : (T₁.map φ).signedArea = -T₂.signedArea := by
      simp only [DyadicTriangle.signedArea_def, DyadicTriangle.map_A, DyadicTriangle.map_B,
        DyadicTriangle.map_C, h0, h1, h2, det2_def, Pi.sub_apply]; ring
    exact (hrev ▸ hsign).symm

end Papers.arxiv_2510_05467
