module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan X Zhang, "Tiling Triangles with $2π/3$
   Angles", arXiv:2512.22696, https://arxiv.org/abs/2512.22696v4. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.Equidissection
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.Geometry.Euclidean.Volume.Triangle
public import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
public import Mathlib.Data.Nat.Squarefree

/-!
# Core Definitions and Geometric Dissection Infrastructure for `arXiv:2512.22696v4`

This module formalizes the foundational geometric and arithmetic definitions for Yan X Zhang,
*Tiling Triangles With $2\pi/3$ Angles* (`arXiv:2512.22696v4`), on canonical `Mathlib` and
`PaperLib` carriers in `EuclideanSpace ℝ (Fin 2)`.
-/

public section

open MeasureTheory Module Set EuclideanGeometry
open scoped EuclideanGeometry Real Matrix

namespace Papers.arxiv_2512_22696

/-- Canonical 2-dimensional Euclidean plane carrier `EuclideanSpace ℝ (Fin 2)`. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-! ### Section 1: Oblique $\pi/3$ Coordinate System in `EuclideanSpace ℝ (Fin 2)` -/

/-- The oblique $\pi/3$ coordinate embedding
$(\xi, \eta) \mapsto (\xi + \eta/2, \frac{\sqrt{3}}{2}\eta) \in \mathbb{R}^2$ with unit basis
vectors at angles $0$ and $\pi/3$. -/
noncomputable def oblique (ξ η : ℝ) : Plane :=
  !₂[ξ + η / 2, Real.sqrt 3 / 2 * η]

theorem oblique_def (ξ η : ℝ) :
    oblique ξ η = !₂[ξ + η / 2, Real.sqrt 3 / 2 * η] := by rfl

@[simp]
theorem oblique_apply_zero (ξ η : ℝ) : oblique ξ η 0 = ξ + η / 2 := by rfl

@[simp]
theorem oblique_apply_one (ξ η : ℝ) : oblique ξ η 1 = Real.sqrt 3 / 2 * η := by rfl

@[simp]
theorem oblique_zero_zero : oblique 0 0 = 0 := by
  ext i; fin_cases i <;> simp [oblique]

theorem oblique_add (ξ₁ η₁ ξ₂ η₂ : ℝ) :
    oblique (ξ₁ + ξ₂) (η₁ + η₂) = oblique ξ₁ η₁ + oblique ξ₂ η₂ := by
  ext i; fin_cases i <;> simp [oblique] <;> ring

theorem oblique_sub (ξ₁ η₁ ξ₂ η₂ : ℝ) :
    oblique (ξ₁ - ξ₂) (η₁ - η₂) = oblique ξ₁ η₁ - oblique ξ₂ η₂ := by
  ext i; fin_cases i <;> simp [oblique] <;> ring

theorem oblique_smul (c ξ η : ℝ) :
    oblique (c * ξ) (c * η) = c • oblique ξ η := by
  ext i; fin_cases i <;> simp [oblique, smul_eq_mul] <;> ring

theorem oblique_inj {ξ₁ η₁ ξ₂ η₂ : ℝ} (h : oblique ξ₁ η₁ = oblique ξ₂ η₂) :
    ξ₁ = ξ₂ ∧ η₁ = η₂ := by
  have h0 : ξ₁ + η₁ / 2 = ξ₂ + η₂ / 2 := by
    simpa using congr_fun (congr_arg WithLp.ofLp h) 0
  have h1 : Real.sqrt 3 / 2 * η₁ = Real.sqrt 3 / 2 * η₂ := by
    simpa using congr_fun (congr_arg WithLp.ofLp h) 1
  have hsqrt : Real.sqrt 3 / 2 ≠ 0 := by positivity
  have hη : η₁ = η₂ := mul_left_cancel₀ hsqrt h1
  exact ⟨by linarith, hη⟩

/-- First oblique coordinate functional $\xi(x, y) = x - \frac{1}{\sqrt{3}} y$. -/
noncomputable def obliqueXi (p : Plane) : ℝ :=
  p 0 - (Real.sqrt 3)⁻¹ * p 1

/-- Second oblique coordinate functional $\eta(x, y) = \frac{2}{\sqrt{3}} y$. -/
noncomputable def obliqueEta (p : Plane) : ℝ :=
  2 * (Real.sqrt 3)⁻¹ * p 1

@[simp]
theorem obliqueXi_oblique (ξ η : ℝ) : obliqueXi (oblique ξ η) = ξ := by
  dsimp [obliqueXi, oblique]
  have h3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp
  ring

@[simp]
theorem obliqueEta_oblique (ξ η : ℝ) : obliqueEta (oblique ξ η) = η := by
  dsimp [obliqueEta, oblique]
  have h3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp

@[simp]
theorem oblique_obliqueXi_obliqueEta (p : Plane) :
    oblique (obliqueXi p) (obliqueEta p) = p := by
  have h3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  ext i; fin_cases i
  · change obliqueXi p + obliqueEta p / 2 = p 0
    dsimp [obliqueXi, obliqueEta]; field_simp; ring
  · change Real.sqrt 3 / 2 * obliqueEta p = p 1
    dsimp [obliqueEta]; field_simp

/-- Linear/affine functional $p \mapsto \alpha \xi(p) + \beta \eta(p)$ on `Plane`. -/
noncomputable def obliqueForm (α β : ℝ) : Plane →ᵃ[ℝ] ℝ :=
  let L : Plane →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ α * obliqueXi p + β * obliqueEta p
      map_add' := fun p q ↦ by
        change α * ((p + q) 0 - (Real.sqrt 3)⁻¹ * (p + q) 1) +
          β * (2 * (Real.sqrt 3)⁻¹ * (p + q) 1) =
          (α * (p 0 - (Real.sqrt 3)⁻¹ * p 1) + β * (2 * (Real.sqrt 3)⁻¹ * p 1)) +
          (α * (q 0 - (Real.sqrt 3)⁻¹ * q 1) + β * (2 * (Real.sqrt 3)⁻¹ * q 1))
        have h0 : (p + q) 0 = p 0 + q 0 := rfl
        have h1 : (p + q) 1 = p 1 + q 1 := rfl
        rw [h0, h1]; ring
      map_smul' := fun c p ↦ by
        change α * ((c • p) 0 - (Real.sqrt 3)⁻¹ * (c • p) 1) +
          β * (2 * (Real.sqrt 3)⁻¹ * (c • p) 1) =
          c * (α * (p 0 - (Real.sqrt 3)⁻¹ * p 1) + β * (2 * (Real.sqrt 3)⁻¹ * p 1))
        have h0 : (c • p) 0 = c * p 0 := rfl
        have h1 : (c • p) 1 = c * p 1 := rfl
        rw [h0, h1]; ring }
  L.toAffineMap

@[simp]
theorem obliqueForm_oblique (α β ξ η : ℝ) :
    obliqueForm α β (oblique ξ η) = α * ξ + β * η := by
  change α * obliqueXi (oblique ξ η) + β * obliqueEta (oblique ξ η) = α * ξ + β * η
  rw [obliqueXi_oblique, obliqueEta_oblique]

theorem obliqueForm_apply (α β : ℝ) (p : Plane) :
    obliqueForm α β p = α * obliqueXi p + β * obliqueEta p := by rfl

/-- The $2 \times 2$ area form in oblique coordinates satisfies
`areaForm (oblique ξ₁ η₁) (oblique ξ₂ η₂) = (√3 / 2) * (ξ₁ * η₂ - η₁ * ξ₂)`. -/
theorem areaForm_oblique (ξ₁ η₁ ξ₂ η₂ : ℝ) :
    stdPlaneOrientation.areaForm (oblique ξ₁ η₁) (oblique ξ₂ η₂) =
      Real.sqrt 3 / 2 * (ξ₁ * η₂ - η₁ * ξ₂) := by
  rw [stdPlaneOrientation_areaForm_apply]
  simp only [oblique_apply_zero, oblique_apply_one]
  ring

/-- Squared Euclidean distance in oblique $\pi/3$ coordinates:
$\mathrm{dist}((\xi_1, \eta_1), (\xi_2, \eta_2))^2 =
(\xi_1 - \xi_2)^2 + (\xi_1 - \xi_2)(\eta_1 - \eta_2) + (\eta_1 - \eta_2)^2$. -/
theorem dist_oblique_sq (ξ₁ η₁ ξ₂ η₂ : ℝ) :
    dist (oblique ξ₁ η₁) (oblique ξ₂ η₂) ^ 2 =
      (ξ₁ - ξ₂) ^ 2 + (ξ₁ - ξ₂) * (η₁ - η₂) + (η₁ - η₂) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs, oblique_apply_zero, oblique_apply_one]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc
    (ξ₁ + η₁ / 2 - (ξ₂ + η₂ / 2)) ^ 2 + (Real.sqrt 3 / 2 * η₁ - Real.sqrt 3 / 2 * η₂) ^ 2
        = (ξ₁ - ξ₂ + (η₁ - η₂) / 2) ^ 2 + Real.sqrt 3 ^ 2 * ((η₁ - η₂) / 2) ^ 2 := by ring
    _ = (ξ₁ - ξ₂) ^ 2 + (ξ₁ - ξ₂) * (η₁ - η₂) + (η₁ - η₂) ^ 2 := by rw [hsq]; ring

/-- Distance formula in oblique $\pi/3$ coordinates from a nonnegativity and square witness. -/
theorem dist_oblique_eq_of_sq {ξ₁ η₁ ξ₂ η₂ L : ℝ} (hL : 0 ≤ L)
    (hsq : (ξ₁ - ξ₂) ^ 2 + (ξ₁ - ξ₂) * (η₁ - η₂) + (η₁ - η₂) ^ 2 = L ^ 2) :
    dist (oblique ξ₁ η₁) (oblique ξ₂ η₂) = L := by
  have hd : dist (oblique ξ₁ η₁) (oblique ξ₂ η₂) ^ 2 = L ^ 2 := by
    rw [dist_oblique_sq, hsq]
  nlinarith [dist_nonneg (x := oblique ξ₁ η₁) (y := oblique ξ₂ η₂)]

/-- Three points in oblique $\pi/3$ coordinates are affinely independent if and only if their
$2 \times 2$ oblique coordinate determinant is nonzero. -/
theorem affineIndependent_oblique_iff (ξ₀ η₀ ξ₁ η₁ ξ₂ η₂ : ℝ) :
    AffineIndependent ℝ ![oblique ξ₀ η₀, oblique ξ₁ η₁, oblique ξ₂ η₂] ↔
      (ξ₁ - ξ₀) * (η₂ - η₀) - (η₁ - η₀) * (ξ₂ - ξ₀) ≠ 0 := by
  rw [← stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent]
  change stdPlaneOrientation.areaForm (oblique ξ₁ η₁ - oblique ξ₀ η₀)
    (oblique ξ₂ η₂ - oblique ξ₀ η₀) ≠ 0 ↔ _
  rw [← oblique_sub, ← oblique_sub, areaForm_oblique]
  have hsqrt : Real.sqrt 3 / 2 ≠ 0 := by positivity
  exact mul_ne_zero_iff_left hsqrt

/-- Construct an `Affine.Triangle ℝ Plane` from three noncollinear oblique coordinate pairs. -/
noncomputable def obliqueTriangle (ξ₀ η₀ ξ₁ η₁ ξ₂ η₂ : ℝ)
    (h : (ξ₁ - ξ₀) * (η₂ - η₀) - (η₁ - η₀) * (ξ₂ - ξ₀) ≠ 0) :
    Affine.Triangle ℝ Plane :=
  ⟨![oblique ξ₀ η₀, oblique ξ₁ η₁, oblique ξ₂ η₂],
    (affineIndependent_oblique_iff ξ₀ η₀ ξ₁ η₁ ξ₂ η₂).mpr h⟩

@[simp]
theorem obliqueTriangle_points_zero (ξ₀ η₀ ξ₁ η₁ ξ₂ η₂ : ℝ)
    (h : (ξ₁ - ξ₀) * (η₂ - η₀) - (η₁ - η₀) * (ξ₂ - ξ₀) ≠ 0) :
    (obliqueTriangle ξ₀ η₀ ξ₁ η₁ ξ₂ η₂ h).points 0 = oblique ξ₀ η₀ := by rfl

@[simp]
theorem obliqueTriangle_points_one (ξ₀ η₀ ξ₁ η₁ ξ₂ η₂ : ℝ)
    (h : (ξ₁ - ξ₀) * (η₂ - η₀) - (η₁ - η₀) * (ξ₂ - ξ₀) ≠ 0) :
    (obliqueTriangle ξ₀ η₀ ξ₁ η₁ ξ₂ η₂ h).points 1 = oblique ξ₁ η₁ := by rfl

@[simp]
theorem obliqueTriangle_points_two (ξ₀ η₀ ξ₁ η₁ ξ₂ η₂ : ℝ)
    (h : (ξ₁ - ξ₀) * (η₂ - η₀) - (η₁ - η₀) * (ξ₂ - ξ₀) ≠ 0) :
    (obliqueTriangle ξ₀ η₀ ξ₁ η₁ ξ₂ η₂ h).points 2 = oblique ξ₂ η₂ := by rfl

/-- Exact Euclidean volume of a triangle given in oblique $\pi/3$ coordinates:
$\mathrm{volume} = \frac{\sqrt{3}}{4} |(\xi_1 - \xi_0)(\eta_2 - \eta_0) -
(\eta_1 - \eta_0)(\xi_2 - \xi_0)|$. -/
theorem volume_obliqueTriangle (ξ₀ η₀ ξ₁ η₁ ξ₂ η₂ : ℝ)
    (h : (ξ₁ - ξ₀) * (η₂ - η₀) - (η₁ - η₀) * (ξ₂ - ξ₀) ≠ 0) :
    (obliqueTriangle ξ₀ η₀ ξ₁ η₁ ξ₂ η₂ h).volume =
      Real.sqrt 3 / 4 * |(ξ₁ - ξ₀) * (η₂ - η₀) - (η₁ - η₀) * (ξ₂ - ξ₀)| := by
  rw [← (obliqueTriangle ξ₀ η₀ ξ₁ η₁ ξ₂ η₂ h).abs_signedArea_toPolygon_eq_volume
    stdPlaneOrientation, Polygon.signedArea_three]
  change |2⁻¹ * stdPlaneOrientation.areaForm (oblique ξ₁ η₁ - oblique ξ₀ η₀)
    (oblique ξ₂ η₂ - oblique ξ₀ η₀)| = _
  rw [← oblique_sub, ← oblique_sub, areaForm_oblique,
    show (2⁻¹ : ℝ) * (Real.sqrt 3 / 2 * ((ξ₁ - ξ₀) * (η₂ - η₀) - (η₁ - η₀) * (ξ₂ - ξ₀))) =
      Real.sqrt 3 / 4 * ((ξ₁ - ξ₀) * (η₂ - η₀) - (η₁ - η₀) * (ξ₂ - ξ₀)) by ring,
    abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.sqrt 3 / 4)]

/-! ### Section 2: Triangle Side Lengths, Interior Angles, and Law of Cosines -/

/-- A planar triangle `t` has side lengths `(a, b, c)` if for some permutation `σ` of its three
vertices, the opposite edges have Euclidean lengths `a`, `b`, and `c`. -/
def HasSideLengths (t : Affine.Triangle ℝ Plane) (a b c : ℝ) : Prop :=
  ∃ σ : Equiv.Perm (Fin 3),
    dist (t.points (σ 1)) (t.points (σ 2)) = a ∧
    dist (t.points (σ 2)) (t.points (σ 0)) = b ∧
    dist (t.points (σ 0)) (t.points (σ 1)) = c

theorem hasSideLengths_def (t : Affine.Triangle ℝ Plane) (a b c : ℝ) :
    HasSideLengths t a b c =
      (∃ σ : Equiv.Perm (Fin 3),
        dist (t.points (σ 1)) (t.points (σ 2)) = a ∧
        dist (t.points (σ 2)) (t.points (σ 0)) = b ∧
        dist (t.points (σ 0)) (t.points (σ 1)) = c) := by rfl

@[simp]
theorem hasSideLengths_iff {t : Affine.Triangle ℝ Plane} {a b c : ℝ} :
    HasSideLengths t a b c ↔
      ∃ σ : Equiv.Perm (Fin 3),
        dist (t.points (σ 1)) (t.points (σ 2)) = a ∧
        dist (t.points (σ 2)) (t.points (σ 0)) = b ∧
        dist (t.points (σ 0)) (t.points (σ 1)) = c := by rfl

theorem HasSideLengths.of_id {t : Affine.Triangle ℝ Plane} {a b c : ℝ}
    (ha : dist (t.points 1) (t.points 2) = a)
    (hb : dist (t.points 2) (t.points 0) = b)
    (hc : dist (t.points 0) (t.points 1) = c) :
    HasSideLengths t a b c :=
  ⟨1, ha, hb, hc⟩

/-- A planar triangle `t` has interior angles `(α, β, γ)` if for some permutation `σ` of its three
vertices, the Euclidean interior angles at `σ 0`, `σ 1`, `σ 2` are `α`, `β`, `γ`. -/
def HasAngles (t : Affine.Triangle ℝ Plane) (α β γ : ℝ) : Prop :=
  ∃ σ : Equiv.Perm (Fin 3),
    ∠ (t.points (σ 1)) (t.points (σ 0)) (t.points (σ 2)) = α ∧
    ∠ (t.points (σ 2)) (t.points (σ 1)) (t.points (σ 0)) = β ∧
    ∠ (t.points (σ 0)) (t.points (σ 2)) (t.points (σ 1)) = γ

theorem hasAngles_def (t : Affine.Triangle ℝ Plane) (α β γ : ℝ) :
    HasAngles t α β γ =
      (∃ σ : Equiv.Perm (Fin 3),
        ∠ (t.points (σ 1)) (t.points (σ 0)) (t.points (σ 2)) = α ∧
        ∠ (t.points (σ 2)) (t.points (σ 1)) (t.points (σ 0)) = β ∧
        ∠ (t.points (σ 0)) (t.points (σ 2)) (t.points (σ 1)) = γ) := by rfl

@[simp]
theorem hasAngles_iff {t : Affine.Triangle ℝ Plane} {α β γ : ℝ} :
    HasAngles t α β γ ↔
      ∃ σ : Equiv.Perm (Fin 3),
        ∠ (t.points (σ 1)) (t.points (σ 0)) (t.points (σ 2)) = α ∧
        ∠ (t.points (σ 2)) (t.points (σ 1)) (t.points (σ 0)) = β ∧
        ∠ (t.points (σ 0)) (t.points (σ 2)) (t.points (σ 1)) = γ := by rfl

/-- A planar triangle `t` has side lengths `(a, b, c)` facing interior angles `(α, β, γ)`
respectively. -/
def HasSidesAndAngles (t : Affine.Triangle ℝ Plane) (a b c α β γ : ℝ) : Prop :=
  ∃ σ : Equiv.Perm (Fin 3),
    dist (t.points (σ 1)) (t.points (σ 2)) = a ∧
    dist (t.points (σ 2)) (t.points (σ 0)) = b ∧
    dist (t.points (σ 0)) (t.points (σ 1)) = c ∧
    ∠ (t.points (σ 1)) (t.points (σ 0)) (t.points (σ 2)) = α ∧
    ∠ (t.points (σ 2)) (t.points (σ 1)) (t.points (σ 0)) = β ∧
    ∠ (t.points (σ 0)) (t.points (σ 2)) (t.points (σ 1)) = γ

theorem hasSidesAndAngles_def (t : Affine.Triangle ℝ Plane) (a b c α β γ : ℝ) :
    HasSidesAndAngles t a b c α β γ =
      (∃ σ : Equiv.Perm (Fin 3),
        dist (t.points (σ 1)) (t.points (σ 2)) = a ∧
        dist (t.points (σ 2)) (t.points (σ 0)) = b ∧
        dist (t.points (σ 0)) (t.points (σ 1)) = c ∧
        ∠ (t.points (σ 1)) (t.points (σ 0)) (t.points (σ 2)) = α ∧
        ∠ (t.points (σ 2)) (t.points (σ 1)) (t.points (σ 0)) = β ∧
        ∠ (t.points (σ 0)) (t.points (σ 2)) (t.points (σ 1)) = γ) := by rfl

@[simp]
theorem hasSidesAndAngles_iff {t : Affine.Triangle ℝ Plane} {a b c α β γ : ℝ} :
    HasSidesAndAngles t a b c α β γ ↔
      ∃ σ : Equiv.Perm (Fin 3),
        dist (t.points (σ 1)) (t.points (σ 2)) = a ∧
        dist (t.points (σ 2)) (t.points (σ 0)) = b ∧
        dist (t.points (σ 0)) (t.points (σ 1)) = c ∧
        ∠ (t.points (σ 1)) (t.points (σ 0)) (t.points (σ 2)) = α ∧
        ∠ (t.points (σ 2)) (t.points (σ 1)) (t.points (σ 0)) = β ∧
        ∠ (t.points (σ 0)) (t.points (σ 2)) (t.points (σ 1)) = γ := by rfl

theorem HasSidesAndAngles.hasSideLengths {t : Affine.Triangle ℝ Plane} {a b c α β γ : ℝ}
    (h : HasSidesAndAngles t a b c α β γ) : HasSideLengths t a b c := by
  rcases h with ⟨σ, ha, hb, hc, _, _, _⟩
  exact ⟨σ, ha, hb, hc⟩

theorem HasSidesAndAngles.hasAngles {t : Affine.Triangle ℝ Plane} {a b c α β γ : ℝ}
    (h : HasSidesAndAngles t a b c α β γ) : HasAngles t α β γ := by
  rcases h with ⟨σ, _, _, _, hα, hβ, hγ⟩
  exact ⟨σ, hα, hβ, hγ⟩

/-- **Law of Cosines angle determination**: if the sides meeting at `p₂` have positive lengths
`d₁₂ = dist p₁ p₂` and `d₃₂ = dist p₃ p₂`, the opposite side has length `d₁₃ = dist p₁ p₃`, and
`d₁₂ ^ 2 + d₃₂ ^ 2 - d₁₃ ^ 2 = 2 * d₁₂ * d₃₂ * Real.cos θ` for `θ ∈ [0, π]`, then
`∠ p₁ p₂ p₃ = θ`. -/
theorem angle_eq_of_dist_sq {p₁ p₂ p₃ : Plane} {d₁₂ d₃₂ d₁₃ θ : ℝ}
    (hd₁₂ : dist p₁ p₂ = d₁₂) (hd₃₂ : dist p₃ p₂ = d₃₂) (hd₁₃ : dist p₁ p₃ = d₁₃)
    (h₁₂_pos : 0 < d₁₂) (h₃₂_pos : 0 < d₃₂) (hθ₀ : 0 ≤ θ) (hθπ : θ ≤ Real.pi)
    (hcos : d₁₂ ^ 2 + d₃₂ ^ 2 - d₁₃ ^ 2 = 2 * d₁₂ * d₃₂ * Real.cos θ) :
    ∠ p₁ p₂ p₃ = θ := by
  have hlaw := dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle p₁ p₂ p₃
  rw [hd₁₂, hd₃₂, hd₁₃] at hlaw
  have h2pos : 2 * d₁₂ * d₃₂ ≠ 0 := by positivity
  have hcos_eq : Real.cos (∠ p₁ p₂ p₃) = Real.cos θ := by
    apply mul_left_cancel₀ h2pos
    linarith
  exact Real.injOn_cos ⟨angle_nonneg p₁ p₂ p₃, angle_le_pi p₁ p₂ p₃⟩ ⟨hθ₀, hθπ⟩ hcos_eq

/-- If `HasSideLengths t a b c` with `0 < a`, `0 < b` and `c ^ 2 = a ^ 2 + b ^ 2 + a * b`, then
the angle opposite `c` is `2 * π / 3` and `t.volume = √3 / 4 * (a * b)`. -/
theorem HasSideLengths.volume_eq_of_two_pi_div_three {t : Affine.Triangle ℝ Plane} {a b c : ℝ}
    (ht : HasSideLengths t a b c) (ha : 0 < a) (hb : 0 < b)
    (hc : c ^ 2 = a ^ 2 + b ^ 2 + a * b) :
    t.volume = Real.sqrt 3 / 4 * (a * b) := by
  rcases ht with ⟨σ, h12, h20, h01⟩
  have h02 : dist (t.points (σ 0)) (t.points (σ 2)) = b := by rw [dist_comm, h20]
  have hcos_2pi3 : Real.cos (2 * Real.pi / 3) = -2⁻¹ := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    ring
  have hang : ∠ (t.points (σ 0)) (t.points (σ 2)) (t.points (σ 1)) = 2 * Real.pi / 3 := by
    refine angle_eq_of_dist_sq h02 h12 h01 hb ha (by positivity) (by linarith [Real.pi_pos]) ?_
    rw [hcos_2pi3]; linarith
  have hsin_2pi3 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hne02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have hne01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have hne21 : σ 2 ≠ σ 1 := σ.injective.ne (by decide)
  rw [t.volume_eq_mul_sin hne02 hne01 hne21, hang, hsin_2pi3, h02, dist_comm (t.points (σ 2)), h12]
  ring

/-- If `HasSideLengths t a b c` with `0 < a`, `0 < b` and `c ^ 2 = a ^ 2 + b ^ 2 - a * b`, then
the angle opposite `c` is `π / 3` and `t.volume = √3 / 4 * (a * b)`. -/
theorem HasSideLengths.volume_eq_of_pi_div_three {t : Affine.Triangle ℝ Plane} {a b c : ℝ}
    (ht : HasSideLengths t a b c) (ha : 0 < a) (hb : 0 < b)
    (hc : c ^ 2 = a ^ 2 + b ^ 2 - a * b) :
    t.volume = Real.sqrt 3 / 4 * (a * b) := by
  rcases ht with ⟨σ, h12, h20, h01⟩
  have h02 : dist (t.points (σ 0)) (t.points (σ 2)) = b := by rw [dist_comm, h20]
  have hang : ∠ (t.points (σ 0)) (t.points (σ 2)) (t.points (σ 1)) = Real.pi / 3 := by
    refine angle_eq_of_dist_sq h02 h12 h01 hb ha (by positivity) (by linarith [Real.pi_pos]) ?_
    rw [Real.cos_pi_div_three]; linarith
  have hne02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have hne01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have hne21 : σ 2 ≠ σ 1 := σ.injective.ne (by decide)
  rw [t.volume_eq_mul_sin hne02 hne01 hne21, hang, Real.sin_pi_div_three, h02,
    dist_comm (t.points (σ 2)), h12]
  ring

/-! ### Section 3: Canonical Tile Setups ($\gamma = 2\pi/3$ and $\gamma = \pi/3$) -/

/-- Standing integer-sided tile setup of Section 2 (`\label{sec:prelims}`, `main.tex:89–94`):
positive coprime integers $(a, b, c)$ satisfying the Law of Cosines $c^2 = a^2 + b^2 + ab$ for
$\gamma = 2\pi/3$. -/
structure TileSetup where
  /-- First integer side length adjacent to the $2\pi/3$ angle. -/
  a : ℕ
  /-- Second integer side length adjacent to the $2\pi/3$ angle. -/
  b : ℕ
  /-- Integer side length opposite the $2\pi/3$ angle. -/
  c : ℕ
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  coprime_ab : Nat.Coprime a b
  law_of_cosines : c ^ 2 = a ^ 2 + b ^ 2 + a * b

namespace TileSetup

variable (R : TileSetup)

theorem a_pos_real : (0 : ℝ) < R.a := Nat.cast_pos.mpr R.ha
theorem b_pos_real : (0 : ℝ) < R.b := Nat.cast_pos.mpr R.hb
theorem c_pos_real : (0 : ℝ) < R.c := Nat.cast_pos.mpr R.hc

theorem law_of_cosines_real :
    (R.c : ℝ) ^ 2 = (R.a : ℝ) ^ 2 + (R.b : ℝ) ^ 2 + (R.a : ℝ) * (R.b : ℝ) := by
  exact_mod_cast R.law_of_cosines

theorem coprime_bc : Nat.Coprime R.b R.c := by
  rw [← Nat.coprime_pow_right_iff (by decide : 0 < 2), R.law_of_cosines,
    show R.a ^ 2 + R.b ^ 2 + R.a * R.b = R.a ^ 2 + (R.b + R.a) * R.b by ring,
    Nat.coprime_add_mul_right_right, Nat.coprime_pow_right_iff (by decide : 0 < 2)]
  exact R.coprime_ab.symm

theorem coprime_ac : Nat.Coprime R.a R.c := by
  rw [← Nat.coprime_pow_right_iff (by decide : 0 < 2), R.law_of_cosines,
    show R.a ^ 2 + R.b ^ 2 + R.a * R.b = R.b ^ 2 + (R.a + R.b) * R.a by ring,
    Nat.coprime_add_mul_right_right, Nat.coprime_pow_right_iff (by decide : 0 < 2)]
  exact R.coprime_ab

/-- No positive integer $b$ satisfies $c^2 = 1 + b^2 + b$, so $a \ge 2$ and $b \ge 2$ in any
`TileSetup`. -/
theorem two_le_a : 2 ≤ R.a := by
  by_contra hlt
  have ha1 : R.a = 1 := by linarith [R.ha]
  have hlaw := R.law_of_cosines
  rw [ha1] at hlaw
  rcases le_or_gt R.c R.b with hcb | hbc
  · nlinarith [R.hb]
  · have hbc1 : R.b + 1 ≤ R.c := hbc
    nlinarith [R.hb]

theorem two_le_b : 2 ≤ R.b := by
  by_contra hlt
  have hb1 : R.b = 1 := by linarith [R.hb]
  have hlaw := R.law_of_cosines
  rw [hb1] at hlaw
  rcases le_or_gt R.c R.a with hca | hac
  · nlinarith [R.ha]
  · have hac1 : R.a + 1 ≤ R.c := hac
    nlinarith [R.ha]

theorem a_ne_b : R.a ≠ R.b := by
  intro heq
  have hcop := R.coprime_ab
  rw [heq, Nat.coprime_self] at hcop
  have := R.two_le_b
  omega

/-- Canonical reference tile triangle in `Plane` with vertices
`0 ↦ oblique 0 (-b)`, `1 ↦ oblique a 0`, `2 ↦ oblique 0 0`, so side `a` is opposite vertex `0`,
side `b` is opposite vertex `1`, and side `c` is opposite vertex `2`. -/
noncomputable def refTriangle : Affine.Triangle ℝ Plane :=
  obliqueTriangle 0 (-(R.b : ℝ)) R.a 0 0 0 (by
    have ha := R.a_pos_real
    have hb := R.b_pos_real
    nlinarith)

/-- The angle $\alpha$ of tile $R$ opposite side $a$ (at vertex `0` of `refTriangle`). -/
noncomputable def alpha : ℝ :=
  ∠ (R.refTriangle.points 1) (R.refTriangle.points 0) (R.refTriangle.points 2)

/-- The angle $\beta$ of tile $R$ opposite side $b$ (at vertex `1` of `refTriangle`). -/
noncomputable def beta : ℝ :=
  ∠ (R.refTriangle.points 2) (R.refTriangle.points 1) (R.refTriangle.points 0)

/-- The angle $\gamma = 2\pi/3$ of tile $R$ opposite side $c$ (at vertex `2` of `refTriangle`). -/
noncomputable def gamma : ℝ := 2 * Real.pi / 3

theorem dist_refTriangle_12 :
    dist (R.refTriangle.points 1) (R.refTriangle.points 2) = R.a := by
  change dist (oblique R.a 0) (oblique 0 0) = R.a
  exact dist_oblique_eq_of_sq R.a_pos_real.le (by ring)

theorem dist_refTriangle_20 :
    dist (R.refTriangle.points 2) (R.refTriangle.points 0) = R.b := by
  change dist (oblique 0 0) (oblique 0 (-(R.b : ℝ))) = R.b
  exact dist_oblique_eq_of_sq R.b_pos_real.le (by ring)

theorem dist_refTriangle_01 :
    dist (R.refTriangle.points 0) (R.refTriangle.points 1) = R.c := by
  change dist (oblique 0 (-(R.b : ℝ))) (oblique R.a 0) = R.c
  refine dist_oblique_eq_of_sq R.c_pos_real.le ?_
  linarith [R.law_of_cosines_real]

theorem angle_refTriangle_2 :
    ∠ (R.refTriangle.points 0) (R.refTriangle.points 2) (R.refTriangle.points 1) =
      2 * Real.pi / 3 := by
  have hcos_2pi3 : Real.cos (2 * Real.pi / 3) = -2⁻¹ := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    ring
  have h02 : dist (R.refTriangle.points 0) (R.refTriangle.points 2) = R.b := by
    rw [dist_comm, R.dist_refTriangle_20]
  refine angle_eq_of_dist_sq h02 R.dist_refTriangle_12 R.dist_refTriangle_01
    R.b_pos_real R.a_pos_real (by positivity) (by linarith [Real.pi_pos]) ?_
  rw [hcos_2pi3]; linarith [R.law_of_cosines_real]

theorem hasSidesAndAngles_refTriangle :
    HasSidesAndAngles R.refTriangle R.a R.b R.c R.alpha R.beta (2 * Real.pi / 3) :=
  ⟨1, R.dist_refTriangle_12, R.dist_refTriangle_20, R.dist_refTriangle_01,
    rfl, rfl, R.angle_refTriangle_2⟩

theorem alpha_add_beta : R.alpha + R.beta = Real.pi / 3 := by
  have hne10 : R.refTriangle.points 0 ≠ R.refTriangle.points 1 :=
    R.refTriangle.independent.injective.ne (by decide)
  have hsum := angle_add_angle_add_angle_eq_pi (R.refTriangle.points 2) hne10
  have h1 : ∠ (R.refTriangle.points 1) (R.refTriangle.points 0) (R.refTriangle.points 2) =
      R.alpha := rfl
  have h2 : ∠ (R.refTriangle.points 2) (R.refTriangle.points 1) (R.refTriangle.points 0) =
      R.beta := rfl
  rw [h1, h2, R.angle_refTriangle_2] at hsum
  linarith

theorem cos_alpha :
    Real.cos R.alpha = ((R.a : ℝ) + 2 * R.b) / (2 * R.c) := by
  have hlaw := dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
    (R.refTriangle.points 1) (R.refTriangle.points 0) (R.refTriangle.points 2)
  have h10 : dist (R.refTriangle.points 1) (R.refTriangle.points 0) = R.c := by
    rw [dist_comm, R.dist_refTriangle_01]
  rw [h10, R.dist_refTriangle_20, R.dist_refTriangle_12] at hlaw
  have hb : (R.b : ℝ) ≠ 0 := R.b_pos_real.ne'
  have hc2 : (2 : ℝ) * R.c ≠ 0 := by linarith [R.c_pos_real]
  rw [eq_div_iff hc2]
  apply mul_left_cancel₀ hb
  change (R.b : ℝ) * (Real.cos R.alpha * (2 * R.c)) = R.b * (R.a + 2 * R.b)
  have hlaw' : (R.a : ℝ) * R.a = R.c * R.c + R.b * R.b - 2 * R.c * R.b * Real.cos R.alpha := hlaw
  linarith [R.law_of_cosines_real]

theorem cos_beta :
    Real.cos R.beta = ((R.b : ℝ) + 2 * R.a) / (2 * R.c) := by
  have hlaw := dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
    (R.refTriangle.points 2) (R.refTriangle.points 1) (R.refTriangle.points 0)
  have h21 : dist (R.refTriangle.points 2) (R.refTriangle.points 1) = R.a := by
    rw [dist_comm, R.dist_refTriangle_12]
  rw [h21, R.dist_refTriangle_01, R.dist_refTriangle_20] at hlaw
  have ha : (R.a : ℝ) ≠ 0 := R.a_pos_real.ne'
  have hc2 : (2 : ℝ) * R.c ≠ 0 := by linarith [R.c_pos_real]
  rw [eq_div_iff hc2]
  apply mul_left_cancel₀ ha
  change (R.a : ℝ) * (Real.cos R.beta * (2 * R.c)) = R.a * (R.b + 2 * R.a)
  have hlaw' : (R.b : ℝ) * R.b = R.a * R.a + R.c * R.c - 2 * R.a * R.c * Real.cos R.beta := hlaw
  linarith [R.law_of_cosines_real]

theorem alpha_pos : 0 < R.alpha := by
  have h0 : 0 ≤ R.alpha := angle_nonneg _ _ _
  refine lt_of_le_of_ne h0 (fun heq ↦ ?_)
  have hcos := R.cos_alpha
  rw [← heq, Real.cos_zero] at hcos
  have hc2 : (2 : ℝ) * R.c ≠ 0 := by linarith [R.c_pos_real]
  have h1 : (1 : ℝ) * (2 * R.c) = (R.a : ℝ) + 2 * R.b := (eq_div_iff hc2).mp hcos
  have h2 : (2 * (R.c : ℝ)) ^ 2 = ((R.a : ℝ) + 2 * R.b) ^ 2 := by
    have h1' : (2 : ℝ) * R.c = (R.a : ℝ) + 2 * R.b := by linarith
    rw [h1']
  nlinarith [R.law_of_cosines_real, R.a_pos_real, R.b_pos_real]

theorem beta_pos : 0 < R.beta := by
  have h0 : 0 ≤ R.beta := angle_nonneg _ _ _
  refine lt_of_le_of_ne h0 (fun heq ↦ ?_)
  have hcos := R.cos_beta
  rw [← heq, Real.cos_zero] at hcos
  have hc2 : (2 : ℝ) * R.c ≠ 0 := by linarith [R.c_pos_real]
  have h1 : (1 : ℝ) * (2 * R.c) = (R.b : ℝ) + 2 * R.a := (eq_div_iff hc2).mp hcos
  have h2 : (2 * (R.c : ℝ)) ^ 2 = ((R.b : ℝ) + 2 * R.a) ^ 2 := by
    have h1' : (2 : ℝ) * R.c = (R.b : ℝ) + 2 * R.a := by linarith
    rw [h1']
  nlinarith [R.law_of_cosines_real, R.a_pos_real, R.b_pos_real]

theorem alpha_lt_pi_div_three : R.alpha < Real.pi / 3 := by
  linarith [R.alpha_add_beta, R.beta_pos]

theorem beta_lt_pi_div_three : R.beta < Real.pi / 3 := by
  linarith [R.alpha_add_beta, R.alpha_pos]

theorem sin_alpha : Real.sin R.alpha = Real.sqrt 3 * R.a / (2 * R.c) := by
  have hnonneg : 0 ≤ Real.sin R.alpha :=
    Real.sin_nonneg_of_nonneg_of_le_pi R.alpha_pos.le
      (by linarith [R.alpha_lt_pi_div_three, Real.pi_pos])
  have hrhs_nonneg : 0 ≤ Real.sqrt 3 * R.a / (2 * R.c) := by
    have := R.a_pos_real; have := R.c_pos_real; positivity
  have hsq : Real.sin R.alpha ^ 2 = (Real.sqrt 3 * R.a / (2 * R.c)) ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq R.alpha
    have hcos := R.cos_alpha
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hc : (R.c : ℝ) ≠ 0 := R.c_pos_real.ne'
    calc
      Real.sin R.alpha ^ 2 = 1 - Real.cos R.alpha ^ 2 := by linarith
      _ = 1 - (((R.a : ℝ) + 2 * R.b) / (2 * R.c)) ^ 2 := by rw [hcos]
      _ = (4 * (R.c : ℝ) ^ 2 - ((R.a : ℝ) + 2 * R.b) ^ 2) / (2 * R.c) ^ 2 := by
        field_simp; ring
      _ = (Real.sqrt 3 ^ 2 * (R.a : ℝ) ^ 2) / (2 * R.c) ^ 2 := by
        rw [h3, R.law_of_cosines_real]; ring
      _ = (Real.sqrt 3 * R.a / (2 * R.c)) ^ 2 := by ring
  nlinarith

theorem sin_beta : Real.sin R.beta = Real.sqrt 3 * R.b / (2 * R.c) := by
  have hnonneg : 0 ≤ Real.sin R.beta :=
    Real.sin_nonneg_of_nonneg_of_le_pi R.beta_pos.le
      (by linarith [R.beta_lt_pi_div_three, Real.pi_pos])
  have hrhs_nonneg : 0 ≤ Real.sqrt 3 * R.b / (2 * R.c) := by
    have := R.b_pos_real; have := R.c_pos_real; positivity
  have hsq : Real.sin R.beta ^ 2 = (Real.sqrt 3 * R.b / (2 * R.c)) ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq R.beta
    have hcos := R.cos_beta
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hc : (R.c : ℝ) ≠ 0 := R.c_pos_real.ne'
    calc
      Real.sin R.beta ^ 2 = 1 - Real.cos R.beta ^ 2 := by linarith
      _ = 1 - (((R.b : ℝ) + 2 * R.a) / (2 * R.c)) ^ 2 := by rw [hcos]
      _ = (4 * (R.c : ℝ) ^ 2 - ((R.b : ℝ) + 2 * R.a) ^ 2) / (2 * R.c) ^ 2 := by
        field_simp; ring
      _ = (Real.sqrt 3 ^ 2 * (R.b : ℝ) ^ 2) / (2 * R.c) ^ 2 := by
        rw [h3, R.law_of_cosines_real]; ring
      _ = (Real.sqrt 3 * R.b / (2 * R.c)) ^ 2 := by ring
  nlinarith

/-- Any triangle in `Plane` with side lengths `(k * a, k * b, k * c)` ($k > 0$) has angles
`(α, β, 2π/3)`. -/
theorem hasSidesAndAngles_of_scaled {t : Affine.Triangle ℝ Plane} {k : ℝ} (hk : 0 < k)
    (h12 : dist (t.points 1) (t.points 2) = k * R.a)
    (h20 : dist (t.points 2) (t.points 0) = k * R.b)
    (h01 : dist (t.points 0) (t.points 1) = k * R.c) :
    HasSidesAndAngles t (k * R.a) (k * R.b) (k * R.c) R.alpha R.beta (2 * Real.pi / 3) := by
  have ha := R.a_pos_real; have hb := R.b_pos_real; have hc := R.c_pos_real
  have h10 : dist (t.points 1) (t.points 0) = k * R.c := by rw [dist_comm, h01]
  have h21' : dist (t.points 2) (t.points 1) = k * R.a := by rw [dist_comm, h12]
  have h02 : dist (t.points 0) (t.points 2) = k * R.b := by rw [dist_comm, h20]
  have hcos_2pi3 : Real.cos (2 * Real.pi / 3) = -2⁻¹ := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; ring
  refine ⟨1, h12, h20, h01, ?_, ?_, ?_⟩
  · refine angle_eq_of_dist_sq h10 h20 h12 (by positivity) (by positivity) R.alpha_pos.le
      (by linarith [R.alpha_lt_pi_div_three, Real.pi_pos]) ?_
    rw [R.cos_alpha]
    have hc_ne : (R.c : ℝ) ≠ 0 := hc.ne'
    field_simp
    linarith [R.law_of_cosines_real]
  · refine angle_eq_of_dist_sq h21' h01 h20 (by positivity) (by positivity) R.beta_pos.le
      (by linarith [R.beta_lt_pi_div_three, Real.pi_pos]) ?_
    rw [R.cos_beta]
    have hc_ne : (R.c : ℝ) ≠ 0 := hc.ne'
    field_simp
    linarith [R.law_of_cosines_real]
  · refine angle_eq_of_dist_sq h02 h12 h01 (by positivity) (by positivity) (by positivity)
      (by linarith [Real.pi_pos]) ?_
    rw [hcos_2pi3]
    calc
      (k * R.b) ^ 2 + (k * R.a) ^ 2 - (k * R.c) ^ 2
          = k ^ 2 * (R.a ^ 2 + R.b ^ 2 - R.c ^ 2) := by ring
      _ = 2 * (k * R.b) * (k * R.a) * -2⁻¹ := by
        rw [R.law_of_cosines_real]; ring

end TileSetup

/-- Alternative integer-sided tile setup of Section 3.2 (`main.tex:265–267`):
positive coprime integers $(a, b, c)$ with $a \neq b$ (non-equilateral, incommensurable-angle tile)
satisfying the Law of Cosines $c^2 = a^2 + b^2 - ab$ for $\gamma = \pi/3$. -/
structure AltTileSetup where
  /-- First integer side length adjacent to the $\pi/3$ angle. -/
  a : ℕ
  /-- Second integer side length adjacent to the $\pi/3$ angle. -/
  b : ℕ
  /-- Integer side length opposite the $\pi/3$ angle. -/
  c : ℕ
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  a_ne_b : a ≠ b
  coprime_ab : Nat.Coprime a b
  law_of_cosines : (c : ℤ) ^ 2 = (a : ℤ) ^ 2 + (b : ℤ) ^ 2 - (a : ℤ) * (b : ℤ)

namespace AltTileSetup

variable (R : AltTileSetup)

theorem a_pos_real : (0 : ℝ) < R.a := Nat.cast_pos.mpr R.ha
theorem b_pos_real : (0 : ℝ) < R.b := Nat.cast_pos.mpr R.hb
theorem c_pos_real : (0 : ℝ) < R.c := Nat.cast_pos.mpr R.hc

theorem law_of_cosines_real :
    (R.c : ℝ) ^ 2 = (R.a : ℝ) ^ 2 + (R.b : ℝ) ^ 2 - (R.a : ℝ) * (R.b : ℝ) := by
  exact_mod_cast R.law_of_cosines

end AltTileSetup

/-! ### Section 4: Planar Tilings (`TilesInto`), Measure Coverage, and $k^2$-Subdivision -/

/-- A planar region $S \subseteq \mathbb{R}^2$ **tiles into** $N$ copies of the triangle with side
lengths $(a, b, c)$ (`main.tex:49`) if there exists a finite triangle dissection `D` of `S`
(`EuclideanGeometry.IsTriangleDissection S D`) of cardinality `N` such that every triangle
`t ∈ D` has Euclidean side lengths `(a, b, c)`. -/
def TilesInto (S : Set Plane) (N : ℕ) (a b c : ℝ) : Prop :=
  ∃ D : Finset (Affine.Triangle ℝ Plane),
    IsTriangleDissection S D ∧ D.card = N ∧ ∀ t ∈ D, HasSideLengths t a b c

theorem tilesInto_def (S : Set Plane) (N : ℕ) (a b c : ℝ) :
    TilesInto S N a b c =
      (∃ D : Finset (Affine.Triangle ℝ Plane),
        IsTriangleDissection S D ∧ D.card = N ∧ ∀ t ∈ D, HasSideLengths t a b c) := by rfl

@[simp]
theorem tilesInto_iff {S : Set Plane} {N : ℕ} {a b c : ℝ} :
    TilesInto S N a b c ↔
      ∃ D : Finset (Affine.Triangle ℝ Plane),
        IsTriangleDissection S D ∧ D.card = N ∧ ∀ t ∈ D, HasSideLengths t a b c := by rfl

/-- **Area conservation for $\gamma = 2\pi/3$ tilings**: if `TilesInto S N a b c` with
$c^2 = a^2 + b^2 + ab$, then $\mathrm{volume.real}(S) = N \cdot \frac{\sqrt{3}}{4} ab$. -/
theorem TilesInto.measureReal_eq_of_two_pi_div_three {S : Set Plane} {N : ℕ} {a b c : ℝ}
    (h : TilesInto S N a b c) (ha : 0 < a) (hb : 0 < b) (hc : c ^ 2 = a ^ 2 + b ^ 2 + a * b) :
    volume.real S = (N : ℝ) * (Real.sqrt 3 / 4 * (a * b)) := by
  rcases h with ⟨D, hD, hcard, hside⟩
  rw [← hD.sum_volume_eq_measureReal,
    Finset.sum_congr rfl (fun t ht ↦ (hside t ht).volume_eq_of_two_pi_div_three ha hb hc),
    Finset.sum_const, hcard, nsmul_eq_mul]

/-- **Area conservation for $\gamma = \pi/3$ tilings**: if `TilesInto S N a b c` with
$c^2 = a^2 + b^2 - ab$, then $\mathrm{volume.real}(S) = N \cdot \frac{\sqrt{3}}{4} ab$. -/
theorem TilesInto.measureReal_eq_of_pi_div_three {S : Set Plane} {N : ℕ} {a b c : ℝ}
    (h : TilesInto S N a b c) (ha : 0 < a) (hb : 0 < b) (hc : c ^ 2 = a ^ 2 + b ^ 2 - a * b) :
    volume.real S = (N : ℝ) * (Real.sqrt 3 / 4 * (a * b)) := by
  rcases h with ⟨D, hD, hcard, hside⟩
  rw [← hD.sum_volume_eq_measureReal,
    Finset.sum_congr rfl (fun t ht ↦ (hside t ht).volume_eq_of_pi_div_three ha hb hc),
    Finset.sum_const, hcard, nsmul_eq_mul]

end Papers.arxiv_2512_22696
