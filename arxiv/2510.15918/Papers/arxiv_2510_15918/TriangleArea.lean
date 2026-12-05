module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathew Miltonhardy, "The One-Seventh Area
   Triangle in the Complex Plane: Proving the Proportionality Using Features of the Complex
   Number System", arXiv:2510.15918 (v1), https://arxiv.org/abs/2510.15918. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import PaperLib.Geometry.Polygon.SignedArea

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.TwoDim

/-!
# Complex-Plane Triangle Area and Rigid-Motion Reduction

This module formalizes the complex-plane triangle area formulas, the argument/altitude derivation,
the $3 \times 3$ determinant area formula, and the translation-and-rotation reduction to standard
position from Sections 1, 2, and 5 of `arXiv:2510.15918v1`.

## Main declarations

- `Papers.«arxiv-2510.15918».standardTriangle` and
  `Papers.«arxiv-2510.15918».standardAffineTriangle`: vertices `(0, b, x + i y)` in `ℂ` and
  canonical `Affine.Triangle ℝ ℂ`.
- `Papers.«arxiv-2510.15918».areaDetMatrix`: $3 \times 3$ real matrix with rows `(Re z, Im z, 1)`.
- `Papers.«arxiv-2510.15918».signedTriangleArea` and `Papers.«arxiv-2510.15918».triangleArea`:
  signed and unsigned complex-plane triangle areas via the $3 \times 3$ determinant.
- `Papers.«arxiv-2510.15918».signedTriangleArea_eq_polygon_signedArea`,
  `Papers.«arxiv-2510.15918».signedTriangleArea_eq_triangle_signedArea`, and
  `Papers.«arxiv-2510.15918».triangleArea_eq_triangle_volume`: agreement with
  `Polygon.signedArea` and Mathlib's `Affine.Triangle.volume`.
- `Papers.«arxiv-2510.15918».arg_sub_sub_arg_sub_eq_arg_div`,
  `Papers.«arxiv-2510.15918».arg_sub_div_sub_eq_arctan`,
  `Papers.«arxiv-2510.15918».norm_mul_sin_arctan_eq_of_pos`,
  `Papers.«arxiv-2510.15918».half_base_mul_altitude_eq_signedTriangleArea`,
  `Papers.«arxiv-2510.15918».half_base_mul_abs_altitude_eq_triangleArea`,
  `Papers.«arxiv-2510.15918».half_base_mul_sin_arg_sub_eq_signedTriangleArea`, and
  `Papers.«arxiv-2510.15918».half_base_mul_abs_sin_arg_sub_eq_triangleArea`: argument and
  altitude derivations of the signed and unsigned determinant area formulas.
- `Papers.«arxiv-2510.15918».exists_rigidMotion_to_standardTriangle` and
  `Papers.«arxiv-2510.15918».exists_translate_rotate_to_standardTriangle`: reduction of any three
  non-collinear points in `ℂ` to `standardTriangle` via translation and rotation.

## Source correspondence

- `main.tex:39-47`, `main.tex:53-60`: standard-position triangle `p = 0`, `q = b`, `r = x + i y`
  and area `(1 / 2) * b * y` (`half_base_mul_height_standard`,
  `half_base_mul_abs_height_standard`).
- `main.tex:70-124` (`eqn:areaDetForm`): derivation of the height `h` via `Arg((r - p)/(q - p))`
  and the $3 \times 3$ determinant area formula (`triangleArea_eq_triangle_volume`).
- `main.tex:342-345`: translation and rotation invariance reducing any non-collinear triangle in
  `ℂ` to standard position (`exists_translate_rotate_to_standardTriangle`).

## Formalization notes

- Section 2 (`main.tex:82-97`) presents the trigonometric altitude derivation for the positively
  oriented, acute-angle configuration (`Arg(r - p) - Arg(q - p) ∈ (-π, π]` and `0 < D`, where
  `D = (r.re - p.re) * (q.re - p.re) + (q.im - p.im) * (r.im - p.im)`). Here
  `arg_sub_sub_arg_sub_eq_arg_div`, `arg_sub_div_sub_eq_arctan`, `sin_arctan_div_eq_of_pos`, and
  `norm_mul_sin_arctan_eq_of_pos` formalize those intermediate `Arg` and `arctan` steps under their
  explicit sharp principal-branch and acute-angle hypotheses, whereas
  `half_base_mul_sin_arg_sub_eq_signedTriangleArea`,
  `half_base_mul_abs_sin_arg_sub_eq_triangleArea`, `half_base_mul_altitude_eq_signedTriangleArea`,
  `half_base_mul_abs_altitude_eq_triangleArea`, and `triangleArea_eq_triangle_volume` establish
  the trigonometric area and $3 \times 3$ determinant area formulas unconditionally for all vertices
  in `ℂ` (with `signedTriangleArea` giving the oriented signed area and
  `triangleArea = |signedTriangleArea|` giving the unsigned geometric area).
-/

public section

namespace Papers.arxiv_2510_15918

open Complex Real

/-- Standard-position triangle vertices `(0, b, x + i y)` in the complex plane. -/
@[expose] def standardTriangle (b x y : ℝ) : Fin 3 → ℂ :=
  ![0, (b : ℂ), (x : ℂ) + (y : ℂ) * I]

theorem standardTriangle_def (b x y : ℝ) :
    standardTriangle b x y = ![0, (b : ℂ), (x : ℂ) + (y : ℂ) * I] := rfl

@[simp]
theorem standardTriangle_zero (b x y : ℝ) : standardTriangle b x y 0 = 0 := rfl

@[simp]
theorem standardTriangle_one (b x y : ℝ) : standardTriangle b x y 1 = (b : ℂ) := rfl

@[simp]
theorem standardTriangle_two (b x y : ℝ) :
    standardTriangle b x y 2 = (x : ℂ) + (y : ℂ) * I := rfl

/-- The $3 \times 3$ real matrix whose rows are `(Re z, Im z, 1)` for three complex vertices
`p`, `q`, `r`, used in the determinant area formula. -/
@[expose] def areaDetMatrix (p q r : ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![p.re, p.im, 1], ![q.re, q.im, 1], ![r.re, r.im, 1]]

theorem areaDetMatrix_def (p q r : ℂ) :
    areaDetMatrix p q r = Matrix.of ![![p.re, p.im, 1], ![q.re, q.im, 1], ![r.re, r.im, 1]] := rfl

@[simp]
theorem areaDetMatrix_zero_zero (p q r : ℂ) : areaDetMatrix p q r 0 0 = p.re := rfl

@[simp]
theorem areaDetMatrix_zero_one (p q r : ℂ) : areaDetMatrix p q r 0 1 = p.im := rfl

@[simp]
theorem areaDetMatrix_zero_two (p q r : ℂ) : areaDetMatrix p q r 0 2 = 1 := rfl

@[simp]
theorem areaDetMatrix_one_zero (p q r : ℂ) : areaDetMatrix p q r 1 0 = q.re := rfl

@[simp]
theorem areaDetMatrix_one_one (p q r : ℂ) : areaDetMatrix p q r 1 1 = q.im := rfl

@[simp]
theorem areaDetMatrix_one_two (p q r : ℂ) : areaDetMatrix p q r 1 2 = 1 := rfl

@[simp]
theorem areaDetMatrix_two_zero (p q r : ℂ) : areaDetMatrix p q r 2 0 = r.re := rfl

@[simp]
theorem areaDetMatrix_two_one (p q r : ℂ) : areaDetMatrix p q r 2 1 = r.im := rfl

@[simp]
theorem areaDetMatrix_two_two (p q r : ℂ) : areaDetMatrix p q r 2 2 = 1 := rfl

/-- Signed area `(1 / 2) * det (areaDetMatrix p q r)` of the triangle `(p, q, r)` in `ℂ`. -/
@[expose] noncomputable def signedTriangleArea (p q r : ℂ) : ℝ :=
  (1 / 2 : ℝ) * (areaDetMatrix p q r).det

theorem signedTriangleArea_def (p q r : ℂ) :
    signedTriangleArea p q r = (1 / 2 : ℝ) * (areaDetMatrix p q r).det := rfl

/-- Unsigned area `|signedTriangleArea p q r|` of the triangle `(p, q, r)` in `ℂ`. -/
@[expose] noncomputable def triangleArea (p q r : ℂ) : ℝ :=
  |signedTriangleArea p q r|

theorem triangleArea_def (p q r : ℂ) :
    triangleArea p q r = |signedTriangleArea p q r| := rfl

/-- Expansion of the $3 \times 3$ determinant area into real and imaginary components. -/
theorem signedTriangleArea_eq_expand (p q r : ℂ) :
    signedTriangleArea p q r =
      (1 / 2 : ℝ) * ((q.re - p.re) * (r.im - p.im) - (q.im - p.im) * (r.re - p.re)) := by
  rw [signedTriangleArea_def, areaDetMatrix_def, Matrix.det_fin_three]
  simp [Matrix.of_apply]
  ring

/-- Expression of the signed triangle area via the imaginary part of `(r - p) * conj (q - p)`. -/
theorem signedTriangleArea_eq_half_im (p q r : ℂ) :
    signedTriangleArea p q r = (1 / 2 : ℝ) * ((r - p) * starRingEnd ℂ (q - p)).im := by
  rw [signedTriangleArea_eq_expand]
  simp [Complex.mul_im, Complex.sub_re, Complex.sub_im]
  ring

/-- Area of the standard-position triangle `(0, b, x + i y)` is `(1 / 2) * b * y`. -/
theorem signedTriangleArea_standardTriangle (b x y : ℝ) :
    signedTriangleArea 0 (b : ℂ) ((x : ℂ) + (y : ℂ) * I) = (1 / 2 : ℝ) * b * y := by
  rw [signedTriangleArea_eq_expand]
  simp
  ring

/-- Unsigned area of the standard-position triangle `(0, b, x + i y)` is `(1 / 2) * |b| * |y|`. -/
theorem triangleArea_standardTriangle (b x y : ℝ) :
    triangleArea 0 (b : ℂ) ((x : ℂ) + (y : ℂ) * I) = (1 / 2 : ℝ) * |b| * |y| := by
  rw [triangleArea_def, signedTriangleArea_standardTriangle, abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-- Signed area `(1 / 2) * ‖b - 0‖ * Im (x + i y)` of the standard-position triangle
`(0, b, x + i y)` for `0 ≤ b` (`main.tex:58-59`). -/
theorem half_base_mul_height_standard {b : ℝ} (hb : 0 ≤ b) (x y : ℝ) :
    (1 / 2 : ℝ) * ‖(b : ℂ) - 0‖ * ((x : ℂ) + (y : ℂ) * I).im = (1 / 2 : ℝ) * b * y := by
  rw [sub_zero, Complex.norm_real, Real.norm_of_nonneg hb]
  simp

/-- Unsigned area `(1 / 2) * ‖b - 0‖ * |Im (x + i y)|` of the standard-position triangle
`(0, b, x + i y)` (`main.tex:58-59`). -/
theorem half_base_mul_abs_height_standard (b x y : ℝ) :
    (1 / 2 : ℝ) * ‖(b : ℂ) - 0‖ * |((x : ℂ) + (y : ℂ) * I).im| =
      triangleArea 0 (b : ℂ) ((x : ℂ) + (y : ℂ) * I) := by
  rw [sub_zero, Complex.norm_real, Real.norm_eq_abs, triangleArea_standardTriangle]
  simp

local instance instFactFinrankRealComplex : Fact (Module.finrank ℝ ℂ = 2) :=
  ⟨Complex.finrank_real_complex⟩

/-- `signedTriangleArea` agrees with `Polygon.signedArea` for 3-vertex polygons in `ℂ`. -/
theorem signedTriangleArea_eq_polygon_signedArea (p q r : ℂ) :
    signedTriangleArea p q r =
      (⟨![p, q, r]⟩ : Polygon ℂ 3).signedArea Complex.orientation := by
  rw [Polygon.signedArea_three, Complex.areaForm, signedTriangleArea_eq_half_im]
  simp [mul_comm]

/-- `signedTriangleArea` agrees with `Polygon.signedArea` on `Affine.Triangle ℝ ℂ`. -/
theorem signedTriangleArea_eq_triangle_signedArea (t : Affine.Triangle ℝ ℂ) :
    signedTriangleArea (t.points 0) (t.points 1) (t.points 2) =
      t.toPolygon.signedArea Complex.orientation := by
  rw [signedTriangleArea_eq_polygon_signedArea]
  congr 1
  exact congrArg Polygon.mk (funext fun j ↦ by fin_cases j <;> rfl)

/-- `triangleArea` agrees with Mathlib's Euclidean triangle volume `Affine.Triangle.volume`
(`eqn:areaDetForm`). -/
theorem triangleArea_eq_triangle_volume (t : Affine.Triangle ℝ ℂ) :
    triangleArea (t.points 0) (t.points 1) (t.points 2) = t.volume := by
  rw [triangleArea_def, signedTriangleArea_eq_triangle_signedArea,
    Affine.Triangle.abs_signedArea_toPolygon_eq_volume]

/-- Three points in `ℂ` are affinely independent over `ℝ` iff their signed area is nonzero. -/
theorem affineIndependent_iff_signedTriangleArea_ne_zero (p q r : ℂ) :
    AffineIndependent ℝ ![p, q, r] ↔ signedTriangleArea p q r ≠ 0 := by
  rw [signedTriangleArea_eq_polygon_signedArea,
    Polygon.signedArea_three_ne_zero_iff_hasNondegenerateVertices]
  constructor
  · intro hind i
    fin_cases i
    · simpa using hind
    · have hperm : ![q, r, p] = ![p, q, r] ∘ finRotate 3 := by
        ext j
        fin_cases j <;> rfl
      simpa [hperm] using hind.comp_embedding (finRotate 3).toEmbedding
    · have hperm : ![r, p, q] = ![p, q, r] ∘ (finRotate 3 * finRotate 3) := by
        ext j
        fin_cases j <;> rfl
      simpa [hperm] using hind.comp_embedding (finRotate 3 * finRotate 3).toEmbedding
  · intro hnd
    simpa using hnd 0

/-- The standard-position vertices `(0, b, x + i y)` are affinely independent iff `b ≠ 0` and
`y ≠ 0`. -/
theorem standardTriangle_affineIndependent_iff (b x y : ℝ) :
    AffineIndependent ℝ (standardTriangle b x y) ↔ b ≠ 0 ∧ y ≠ 0 := by
  rw [standardTriangle_def, affineIndependent_iff_signedTriangleArea_ne_zero,
    signedTriangleArea_standardTriangle]
  simp [mul_eq_zero]

/-- Canonical `Affine.Triangle ℝ ℂ` in standard position `(0, b, x + i y)` for `b ≠ 0` and
`y ≠ 0`. -/
@[expose] noncomputable def standardAffineTriangle {b x y : ℝ} (hb : b ≠ 0) (hy : y ≠ 0) :
    Affine.Triangle ℝ ℂ :=
  ⟨standardTriangle b x y, (standardTriangle_affineIndependent_iff b x y).mpr ⟨hb, hy⟩⟩

/-- Vertex family of `standardAffineTriangle`. -/
@[simp] theorem standardAffineTriangle_points {b x y : ℝ} (hb : b ≠ 0) (hy : y ≠ 0) :
    (standardAffineTriangle (x := x) hb hy).points = standardTriangle b x y := rfl

/-- Real and imaginary parts of `(r - p) / (q - p)`. -/
theorem sub_div_sub_re_im (p q r : ℂ) :
    ((r - p) / (q - p)).re =
        ((r.re - p.re) * (q.re - p.re) + (q.im - p.im) * (r.im - p.im)) /
          ((q.re - p.re) ^ 2 + (q.im - p.im) ^ 2) ∧
      ((r - p) / (q - p)).im =
        ((q.re - p.re) * (r.im - p.im) - (q.im - p.im) * (r.re - p.re)) /
          ((q.re - p.re) ^ 2 + (q.im - p.im) ^ 2) := by
  rw [Complex.div_re, Complex.div_im, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im]
  constructor
  · ring
  · ring

/-- Difference of principal arguments equals the principal argument of the quotient whenever the
difference lies in `(-π, π]` (`main.tex:82-83`). -/
theorem arg_sub_sub_arg_sub_eq_arg_div {p q r : ℂ} (hpq : q ≠ p) (hrp : r ≠ p)
    (hbranch : Complex.arg (r - p) - Complex.arg (q - p) ∈ Set.Ioc (-π) π) :
    Complex.arg (r - p) - Complex.arg (q - p) = Complex.arg ((r - p) / (q - p)) := by
  have hpos : 0 < ‖r - p‖ / ‖q - p‖ :=
    div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hrp)) (norm_pos_iff.mpr (sub_ne_zero.mpr hpq))
  have hdiv : (r - p) / (q - p) =
      ↑(‖r - p‖ / ‖q - p‖) *
        (Complex.cos ↑((r - p).arg - (q - p).arg) +
          Complex.sin ↑((r - p).arg - (q - p).arg) * I) := by
    calc
      (r - p) / (q - p)
          = (↑‖r - p‖ * Complex.exp (↑(r - p).arg * I)) /
              (↑‖q - p‖ * Complex.exp (↑(q - p).arg * I)) := by
          conv_lhs =>
            rw [← Complex.norm_mul_exp_arg_mul_I (r - p),
              ← Complex.norm_mul_exp_arg_mul_I (q - p)]
      _ = ↑(‖r - p‖ / ‖q - p‖) *
            Complex.exp (↑((r - p).arg - (q - p).arg) * I) := by
          rw [mul_div_mul_comm, ← Complex.exp_sub, ← Complex.ofReal_div]
          congr 2
          push_cast
          ring
      _ = ↑(‖r - p‖ / ‖q - p‖) *
            (Complex.cos ↑((r - p).arg - (q - p).arg) +
              Complex.sin ↑((r - p).arg - (q - p).arg) * I) := by
          rw [Complex.exp_mul_I]
  rw [hdiv, Complex.arg_mul_cos_add_sin_mul_I hpos hbranch]

/-- When the angle at `p` is acute, the principal argument of `(r - p) / (q - p)` equals the
arctangent of the ratio of imaginary to real parts. -/
theorem arg_sub_div_sub_eq_arctan {p q r : ℂ}
    (hacute : 0 < (r.re - p.re) * (q.re - p.re) + (q.im - p.im) * (r.im - p.im)) :
    Complex.arg ((r - p) / (q - p)) =
      Real.arctan
        (((q.re - p.re) * (r.im - p.im) - (q.im - p.im) * (r.re - p.re)) /
          ((r.re - p.re) * (q.re - p.re) + (q.im - p.im) * (r.im - p.im))) := by
  have hpq : q ≠ p := by
    intro h
    subst h
    simp at hacute
  obtain ⟨hre, him⟩ := sub_div_sub_re_im p q r
  have hden_pos : 0 < (q.re - p.re) ^ 2 + (q.im - p.im) ^ 2 := by
    have hne : q.re - p.re ≠ 0 ∨ q.im - p.im ≠ 0 := by
      by_contra h
      push Not at h
      exact hpq (Complex.ext (by linarith) (by linarith))
    rcases hne with h1 | h2
    · positivity
    · positivity
  set z : ℂ := (r - p) / (q - p)
  have hz_re : 0 < z.re := by
    rw [hre]
    exact div_pos hacute hden_pos
  have hz_ne : z ≠ 0 := by
    intro hz0
    rw [hz0] at hz_re
    simp at hz_re
  have harg_bounds : z.arg ∈ Set.Ioo (-(π / 2)) (π / 2) :=
    ⟨Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hz_re),
      Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hz_re)⟩
  have hznorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr (by simpa [z] using hz_ne)
  have htan : Real.tan z.arg = z.im / z.re := by
    rw [Real.tan_eq_sin_div_cos, Complex.sin_arg, Complex.cos_arg hz_ne,
      div_div_div_cancel_right₀ hznorm]
  rw [← Real.arctan_tan harg_bounds.1 harg_bounds.2, htan, him, hre,
    div_div_div_cancel_right₀ hden_pos.ne']

/-- Trigonometric identity from `main.tex:93-97`: when `0 < D`, `sin (arctan (N / D))` simplifies
to `N / √(N ^ 2 + D ^ 2)`. -/
theorem sin_arctan_div_eq_of_pos {N D : ℝ} (hD : 0 < D) :
    Real.sin (Real.arctan (N / D)) = N / Real.sqrt (N ^ 2 + D ^ 2) := by
  rw [Real.sin_arctan, div_pow, one_add_div (pow_ne_zero 2 hD.ne'),
    Real.sqrt_div (by positivity), Real.sqrt_sq hD.le, div_div_div_cancel_right₀ hD.ne',
    add_comm (D ^ 2)]

/-- Simplification of the altitude `‖r - p‖ * sin θ` via `arctan` under the acute-angle
condition `0 < (r.re - p.re) * (q.re - p.re) + (q.im - p.im) * (r.im - p.im)`
(`main.tex:92-97`). -/
theorem norm_mul_sin_arctan_eq_of_pos {p q r : ℂ}
    (hacute : 0 < (r.re - p.re) * (q.re - p.re) + (q.im - p.im) * (r.im - p.im)) :
    ‖r - p‖ *
        Real.sin
          (Real.arctan
            (((q.re - p.re) * (r.im - p.im) - (q.im - p.im) * (r.re - p.re)) /
              ((r.re - p.re) * (q.re - p.re) + (q.im - p.im) * (r.im - p.im)))) =
      ((q.re - p.re) * (r.im - p.im) - (q.im - p.im) * (r.re - p.re)) /
        Real.sqrt ((q.re - p.re) ^ 2 + (q.im - p.im) ^ 2) := by
  set N : ℝ := (q.re - p.re) * (r.im - p.im) - (q.im - p.im) * (r.re - p.re)
  set D : ℝ := (r.re - p.re) * (q.re - p.re) + (q.im - p.im) * (r.im - p.im)
  set Q2 : ℝ := (q.re - p.re) ^ 2 + (q.im - p.im) ^ 2
  set R2 : ℝ := (r.re - p.re) ^ 2 + (r.im - p.im) ^ 2
  rw [sin_arctan_div_eq_of_pos hacute]
  have hlag : N ^ 2 + D ^ 2 = Q2 * R2 := by
    dsimp [N, D, Q2, R2]
    ring
  have hnorm_r : ‖r - p‖ = Real.sqrt R2 := by
    rw [← Real.sqrt_sq (norm_nonneg (r - p)), Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, R2, sq]
  have hQ_pos : 0 < Q2 := by
    by_contra hQ
    push Not at hQ
    have hQ0 : Q2 = 0 := le_antisymm hQ (by positivity)
    have hqre : q.re - p.re = 0 := by nlinarith [sq_nonneg (q.re - p.re), sq_nonneg (q.im - p.im)]
    have hqim : q.im - p.im = 0 := by nlinarith [sq_nonneg (q.re - p.re), sq_nonneg (q.im - p.im)]
    have hD0 : D = 0 := by
      dsimp [D]
      rw [hqre, hqim]
      ring
    linarith
  have hR_pos : 0 < R2 := by
    by_contra hR
    push Not at hR
    have hR0 : R2 = 0 := le_antisymm hR (by positivity)
    have hrre : r.re - p.re = 0 := by nlinarith [sq_nonneg (r.re - p.re), sq_nonneg (r.im - p.im)]
    have hrim : r.im - p.im = 0 := by nlinarith [sq_nonneg (r.re - p.re), sq_nonneg (r.im - p.im)]
    have hD0 : D = 0 := by
      dsimp [D]
      rw [hrre, hrim]
      ring
    linarith
  rw [hlag, Real.sqrt_mul hQ_pos.le, hnorm_r]
  have hsqQ : Real.sqrt Q2 ≠ 0 := (Real.sqrt_pos.mpr hQ_pos).ne'
  have hsqR : Real.sqrt R2 ≠ 0 := (Real.sqrt_pos.mpr hR_pos).ne'
  field_simp [hsqQ, hsqR]

/-- Signed altitude `‖r - p‖ * sin (arg ((r - p) / (q - p)))` expressed directly in terms of the
vertices `p, q, r ∈ ℂ`. -/
theorem norm_mul_sin_arg_sub_div_sub (p q r : ℂ) :
    ‖r - p‖ * Real.sin (Complex.arg ((r - p) / (q - p))) =
      ((q.re - p.re) * (r.im - p.im) - (q.im - p.im) * (r.re - p.re)) / ‖q - p‖ := by
  by_cases hpq : q = p
  · subst hpq
    simp
  have hpq_sub : q - p ≠ 0 := sub_ne_zero.mpr hpq
  by_cases hrp : r = p
  · subst hrp
    simp
  have hrp_sub : r - p ≠ 0 := sub_ne_zero.mpr hrp
  rw [Complex.sin_arg, norm_div]
  obtain ⟨_, him⟩ := sub_div_sub_re_im p q r
  rw [him]
  have hnorm_sq : (q.re - p.re) ^ 2 + (q.im - p.im) ^ 2 = ‖q - p‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [sq]
  rw [hnorm_sq]
  have hnq : ‖q - p‖ ≠ 0 := norm_ne_zero_iff.mpr hpq_sub
  have hnr : ‖r - p‖ ≠ 0 := norm_ne_zero_iff.mpr hrp_sub
  field_simp [hnq, hnr]

/-- Derivation of the determinant area formula from `(1 / 2) * base * altitude`
(`main.tex:102-113`). -/
theorem half_base_mul_altitude_eq_signedTriangleArea (p q r : ℂ) :
    (1 / 2 : ℝ) * ‖q - p‖ * (‖r - p‖ * Real.sin (Complex.arg ((r - p) / (q - p)))) =
      signedTriangleArea p q r := by
  by_cases hpq : q = p
  · subst hpq
    rw [signedTriangleArea_eq_expand]
    simp
  have hnq : ‖q - p‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpq)
  rw [norm_mul_sin_arg_sub_div_sub, signedTriangleArea_eq_expand]
  field_simp [hnq]

/-- Unconditional trigonometric area formula
`(1 / 2) * ‖q - p‖ * (‖r - p‖ * sin (arg (r - p) - arg (q - p))) = signedTriangleArea p q r`
(`main.tex:82-113`). -/
theorem half_base_mul_sin_arg_sub_eq_signedTriangleArea (p q r : ℂ) :
    (1 / 2 : ℝ) * ‖q - p‖ *
        (‖r - p‖ * Real.sin (Complex.arg (r - p) - Complex.arg (q - p))) =
      signedTriangleArea p q r := by
  by_cases hpq : q = p
  · subst hpq
    rw [signedTriangleArea_eq_expand]
    simp
  have hpq_sub : q - p ≠ 0 := sub_ne_zero.mpr hpq
  by_cases hrp : r = p
  · subst hrp
    rw [signedTriangleArea_eq_expand]
    simp
  have hrp_sub : r - p ≠ 0 := sub_ne_zero.mpr hrp
  have hnq : ‖q - p‖ ≠ 0 := norm_ne_zero_iff.mpr hpq_sub
  have hnr : ‖r - p‖ ≠ 0 := norm_ne_zero_iff.mpr hrp_sub
  rw [Real.sin_sub, Complex.sin_arg, Complex.cos_arg hrp_sub, Complex.sin_arg,
    Complex.cos_arg hpq_sub, signedTriangleArea_eq_expand]
  simp only [Complex.sub_re, Complex.sub_im]
  field_simp [hnq, hnr]

/-- Unsigned geometric area formula
`(1 / 2) * ‖q - p‖ * (‖r - p‖ * |sin (arg ((r - p) / (q - p)))|)` for any triangle `(p, q, r)`
in `ℂ` (`main.tex:102-113`). -/
theorem half_base_mul_abs_altitude_eq_triangleArea (p q r : ℂ) :
    (1 / 2 : ℝ) * ‖q - p‖ * (‖r - p‖ * |Real.sin (Complex.arg ((r - p) / (q - p)))|) =
      triangleArea p q r := by
  rw [triangleArea_def, ← half_base_mul_altitude_eq_signedTriangleArea p q r, abs_mul, abs_mul,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]

/-- Unconditional unsigned area formula
`(1 / 2) * ‖q - p‖ * (‖r - p‖ * |sin (arg (r - p) - arg (q - p))|) = triangleArea p q r`
(`main.tex:82-113`). -/
theorem half_base_mul_abs_sin_arg_sub_eq_triangleArea (p q r : ℂ) :
    (1 / 2 : ℝ) * ‖q - p‖ *
        (‖r - p‖ * |Real.sin (Complex.arg (r - p) - Complex.arg (q - p))|) =
      triangleArea p q r := by
  rw [triangleArea_def, ← half_base_mul_sin_arg_sub_eq_signedTriangleArea p q r, abs_mul,
    abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]

/-- Translation invariance of `signedTriangleArea` (`main.tex:47, 342-345`). -/
theorem signedTriangleArea_translate (w p q r : ℂ) :
    signedTriangleArea (p + w) (q + w) (r + w) = signedTriangleArea p q r := by
  rw [signedTriangleArea_eq_expand, signedTriangleArea_eq_expand]
  simp only [Complex.add_re, Complex.add_im]
  ring

/-- Translation invariance of `triangleArea`. -/
theorem triangleArea_translate (w p q r : ℂ) :
    triangleArea (p + w) (q + w) (r + w) = triangleArea p q r := by
  rw [triangleArea_def, triangleArea_def, signedTriangleArea_translate]

/-- Invariance of `signedTriangleArea` under multiplication by any unit complex number `u`
(`‖u‖ = 1`), in particular rotations `u = exp (φ * I)`. -/
theorem signedTriangleArea_unit_mul {u : ℂ} (hu : ‖u‖ = 1) (p q r : ℂ) :
    signedTriangleArea (u * p) (u * q) (u * r) = signedTriangleArea p q r := by
  rw [signedTriangleArea_eq_half_im, signedTriangleArea_eq_half_im]
  have h1 : u * r - u * p = u * (r - p) := by ring
  have h2 : starRingEnd ℂ (u * q - u * p) = starRingEnd ℂ u * starRingEnd ℂ (q - p) := by
    rw [← mul_sub, map_mul]
  rw [h1, h2]
  have h3 : u * (r - p) * (starRingEnd ℂ u * starRingEnd ℂ (q - p)) =
      (u * starRingEnd ℂ u) * ((r - p) * starRingEnd ℂ (q - p)) := by ring
  have h4 : u * starRingEnd ℂ u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
    norm_num
  rw [h3, h4, one_mul]

/-- Rotation invariance of `signedTriangleArea` (`main.tex:47, 342-345`). -/
theorem signedTriangleArea_rotate (φ : ℝ) (p q r : ℂ) :
    signedTriangleArea (Complex.exp ((φ : ℂ) * I) * p)
      (Complex.exp ((φ : ℂ) * I) * q) (Complex.exp ((φ : ℂ) * I) * r) =
      signedTriangleArea p q r :=
  signedTriangleArea_unit_mul (Complex.norm_exp_ofReal_mul_I φ) p q r

/-- Rotation invariance of `triangleArea`. -/
theorem triangleArea_rotate (φ : ℝ) (p q r : ℂ) :
    triangleArea (Complex.exp ((φ : ℂ) * I) * p)
      (Complex.exp ((φ : ℂ) * I) * q) (Complex.exp ((φ : ℂ) * I) * r) =
      triangleArea p q r := by
  rw [triangleArea_def, triangleArea_def, signedTriangleArea_rotate]

/-- Any three non-collinear vertices `(p, q, r)` in `ℂ` can be translated so that `p` lies at
the origin and rotated about the origin so that `q` lies on the positive real axis (`0 < b`),
carrying `(p, q, r)` to `standardTriangle b x y` with `b ≠ 0` and `y ≠ 0` (`main.tex:344`). -/
theorem exists_rigidMotion_to_standardTriangle {p q r : ℂ}
    (hind : AffineIndependent ℝ ![p, q, r]) :
    ∃ (w u : ℂ) (b x y : ℝ), ‖u‖ = 1 ∧ 0 < b ∧ y ≠ 0 ∧
      u * (p + w) = standardTriangle b x y 0 ∧
      u * (q + w) = standardTriangle b x y 1 ∧
      u * (r + w) = standardTriangle b x y 2 := by
  have harea : signedTriangleArea p q r ≠ 0 :=
    (affineIndependent_iff_signedTriangleArea_ne_zero p q r).mp hind
  have hpq : q - p ≠ 0 := by
    intro h
    apply harea
    rw [signedTriangleArea_eq_half_im, h]
    simp
  let b : ℝ := ‖q - p‖
  have hb : 0 < b := norm_pos_iff.mpr hpq
  let u : ℂ := (b : ℂ) / (q - p)
  have hu : ‖u‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hb.le, div_self hb.ne']
  let r' : ℂ := u * (r - p)
  refine ⟨-p, u, b, r'.re, r'.im, hu, hb, ?_, ?_, ?_, ?_⟩
  · intro hy0
    apply harea
    rw [← signedTriangleArea_translate (-p) p q r, ← signedTriangleArea_unit_mul hu]
    have hp0 : u * (p + -p) = 0 := by simp
    have hq0 : u * (q + -p) = (b : ℂ) := by
      dsimp [u]
      rw [← sub_eq_add_neg, div_mul_cancel₀ _ hpq]
    have hr0 : u * (r + -p) = (r'.re : ℂ) + (r'.im : ℂ) * I := by
      dsimp [r']
      rw [← sub_eq_add_neg, Complex.re_add_im]
    rw [hp0, hq0, hr0, signedTriangleArea_standardTriangle, hy0]
    ring
  · simp
  · dsimp [u]
    rw [← sub_eq_add_neg, div_mul_cancel₀ _ hpq]
  · dsimp [r']
    rw [← sub_eq_add_neg, Complex.re_add_im]

/-- Explicit-angle version of `exists_rigidMotion_to_standardTriangle`: any three non-collinear
vertices `(p, q, r)` in `ℂ` can be translated by `w : ℂ` and rotated by an explicit angle
`φ : ℝ` via `exp (φ * I)` to `standardTriangle b x y` with `0 < b` and `y ≠ 0` (`main.tex:344`). -/
theorem exists_translate_rotate_to_standardTriangle {p q r : ℂ}
    (hind : AffineIndependent ℝ ![p, q, r]) :
    ∃ (w : ℂ) (φ b x y : ℝ), 0 < b ∧ y ≠ 0 ∧
      Complex.exp ((φ : ℂ) * I) * (p + w) = standardTriangle b x y 0 ∧
      Complex.exp ((φ : ℂ) * I) * (q + w) = standardTriangle b x y 1 ∧
      Complex.exp ((φ : ℂ) * I) * (r + w) = standardTriangle b x y 2 := by
  obtain ⟨w, u, b, x, y, hu, hb, hy, hp, hq, hr⟩ :=
    exists_rigidMotion_to_standardTriangle hind
  have hφ : Complex.exp ((u.arg : ℂ) * I) = u := by
    simpa [hu] using Complex.norm_mul_exp_arg_mul_I u
  refine ⟨w, u.arg, b, x, y, hb, hy, ?_, ?_, ?_⟩
  · rw [hφ]
    exact hp
  · rw [hφ]
    exact hq
  · rw [hφ]
    exact hr

end Papers.arxiv_2510_15918
