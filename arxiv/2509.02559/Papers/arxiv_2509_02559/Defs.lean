module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aguinaldo Fraddosio, Celeste Lasorella,
   Mario Daniele Piccioni, Elio Sacco, "Limit Analysis Approach for Optimal Reinforcement Design
   of Masonry Structures: the Weak Reinforcement Concept", arXiv:2509.02559,
   https://arxiv.org/abs/2509.02559v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.SignedArea

/-!
# Foundations of 2D Polygonal Masonry Blocks, Interfaces, and Assemblies

This module defines the foundational geometric carriers for two-dimensional blocky masonry
assemblies reinforced at interface extremities, following Section 2 of Fraddosio, Lasorella,
Piccioni, and Sacco (*Limit Analysis Approach for Optimal Reinforcement Design of Masonry
Structures:
the Weak Reinforcement Concept*, `arXiv:2509.02559`):

* **Polygonal blocks and centroids**: `Papers.arxiv_2509_02559.areaCentroid` via the Gauss–Green
  first-moment integral over `EuclideanSpace ℝ (Fin 2)`, `rectPolygon`, `quadPolygon`,
  `signedArea_rectPolygon`, `signedArea_quadPolygon`, and `areaCentroid_rectPolygon`.
* **Masonry geometry**: `Papers.arxiv_2509_02559.Extremity`,
  `Papers.arxiv_2509_02559.MasonryBlock` (`rect`, `quad`, `area`, `centroid`),
  `Papers.arxiv_2509_02559.MasonryInterface` (`length`, `halfLength`, `midpoint`, `tangent`,
  `normal`, `extremityPos`, `rotMatrix`), `Papers.arxiv_2509_02559.Reinforcement`, and
  `Papers.arxiv_2509_02559.MasonryAssembly` (`addReinforcement`, `withConstraintMat`).

## Main declarations

* `Papers.arxiv_2509_02559.areaCentroid`, `Papers.arxiv_2509_02559.rectPolygon`,
  `Papers.arxiv_2509_02559.quadPolygon`, `Papers.arxiv_2509_02559.signedArea_rectPolygon`,
  `Papers.arxiv_2509_02559.signedArea_quadPolygon`,
  `Papers.arxiv_2509_02559.areaCentroid_rectPolygon`.
* `Papers.arxiv_2509_02559.Extremity`, `Papers.arxiv_2509_02559.MasonryBlock` (`rect`, `quad`),
  `Papers.arxiv_2509_02559.MasonryInterface`, `Papers.arxiv_2509_02559.Reinforcement`,
  `Papers.arxiv_2509_02559.MasonryAssembly` (`addReinforcement`, `withConstraintMat`).

## Source correspondence

* `paper_05.tex` (`arXiv:2509.02559`), Section 2:
  Polygonal rigid blocks $b_j$, zero-thickness interfaces $\Im_i$, local frames
  $(\mathbf{t}^i, \mathbf{n}^i)$, orthogonal rotation matrices $\mathbf{Q}_i \in SO(3)$,
  extremity selectors $p \in \{1, 2\}$, and reinforced masonry assemblies.

## Formalization notes

None for the geometric definitions covered in this module.
-/

public section

namespace Papers.arxiv_2509_02559

open EuclideanGeometry Matrix
open scoped EuclideanGeometry Matrix

/-! ### Polygonal Area Centroids and Axis-Aligned Rectangles -/

/-- Planar area centroid of a polygon `poly : Polygon (EuclideanSpace ℝ (Fin 2)) n` computed via
the Gauss–Green first-moment shoelace integral `(6 * signedArea poly)⁻¹ • ∑ i, areaForm pᵢ pᵢ₊₁ •
(pᵢ + pᵢ₊₁)`. Requires `poly.signedArea stdPlaneOrientation ≠ 0` (such as `0 < signedArea`) for
geometric validity. -/
noncomputable def areaCentroid {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    EuclideanSpace ℝ (Fin 2) :=
  (6 * poly.signedArea stdPlaneOrientation)⁻¹ •
    ∑ i : Fin n,
      stdPlaneOrientation.areaForm (poly i) (poly (finRotate n i)) •
        (poly i + poly (finRotate n i))

/-- Definitional expansion of `areaCentroid`. -/
theorem areaCentroid_def {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    areaCentroid poly =
      (6 * poly.signedArea stdPlaneOrientation)⁻¹ •
        ∑ i : Fin n,
          stdPlaneOrientation.areaForm (poly i) (poly (finRotate n i)) •
            (poly i + poly (finRotate n i)) := by
  rfl

private theorem euclideanSpace_sum_apply {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin 2)) (c : Fin 2) :
    (∑ i ∈ s, f i) c = ∑ i ∈ s, f i c := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [ha, PiLp.add_apply, ih]

/-- Coordinate evaluation of `areaCentroid`. -/
@[simp, grind =]
theorem areaCentroid_apply {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (c : Fin 2) :
    areaCentroid poly c =
      (6 * poly.signedArea stdPlaneOrientation)⁻¹ *
        ∑ i : Fin n,
          (poly i 0 * poly (finRotate n i) 1 - poly i 1 * poly (finRotate n i) 0) *
            (poly i c + poly (finRotate n i) c) := by
  rw [areaCentroid_def, PiLp.smul_apply, smul_eq_mul, euclideanSpace_sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.smul_apply, smul_eq_mul, stdPlaneOrientation_areaForm_apply, PiLp.add_apply]

/-- Counterclockwise axis-aligned rectangle polygon `[x₀, x₁] × [y₀, y₁]`. -/
noncomputable def rectPolygon (x₀ x₁ y₀ y₁ : ℝ) : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[x₀, y₀], !₂[x₁, y₀], !₂[x₁, y₁], !₂[x₀, y₁]]⟩

section RectQuad
variable (x₀ x₁ y₀ y₁ : ℝ)

/-- Definitional expansion of `rectPolygon`. -/
theorem rectPolygon_def :
    rectPolygon x₀ x₁ y₀ y₁ = ⟨![!₂[x₀, y₀], !₂[x₁, y₀], !₂[x₁, y₁], !₂[x₀, y₁]]⟩ := by
  rfl

@[simp, grind =] theorem rectPolygon_zero : rectPolygon x₀ x₁ y₀ y₁ 0 = !₂[x₀, y₀] := by rfl
@[simp, grind =] theorem rectPolygon_one : rectPolygon x₀ x₁ y₀ y₁ 1 = !₂[x₁, y₀] := by rfl
@[simp, grind =] theorem rectPolygon_two : rectPolygon x₀ x₁ y₀ y₁ 2 = !₂[x₁, y₁] := by rfl
@[simp, grind =] theorem rectPolygon_three : rectPolygon x₀ x₁ y₀ y₁ 3 = !₂[x₀, y₁] := by rfl

/-- Oriented signed area of `rectPolygon x₀ x₁ y₀ y₁` equals `(x₁ - x₀) * (y₁ - y₀)`. -/
@[simp, grind =] theorem signedArea_rectPolygon :
    (rectPolygon x₀ x₁ y₀ y₁).signedArea stdPlaneOrientation = (x₁ - x₀) * (y₁ - y₀) := by
  rw [Polygon.signedArea_four_eq_diag]
  simp only [rectPolygon_two, rectPolygon_zero, rectPolygon_three, rectPolygon_one,
    stdPlaneOrientation_areaForm_apply, vsub_eq_sub, PiLp.sub_apply]
  norm_num; ring

end RectQuad

/-- A nondegenerate rectangle `[x₀, x₁] × [y₀, y₁]` (`x₀ < x₁`, `y₀ < y₁`) has positive area. -/
theorem signedArea_rectPolygon_pos {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁) :
    0 < (rectPolygon x₀ x₁ y₀ y₁).signedArea stdPlaneOrientation := by
  rw [signedArea_rectPolygon]; exact mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy)

/-- The Gauss–Green area centroid of `[x₀, x₁] × [y₀, y₁]` (`x₀ ≠ x₁`, `y₀ ≠ y₁`) equals its
geometric midpoint `!₂[(x₀ + x₁) / 2, (y₀ + y₁) / 2]`. -/
@[simp, grind =] theorem areaCentroid_rectPolygon {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≠ x₁)
    (hy : y₀ ≠ y₁) :
    areaCentroid (rectPolygon x₀ x₁ y₀ y₁) = !₂[(x₀ + x₁) / 2, (y₀ + y₁) / 2] := by
  ext c
  have hdx : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hx.symm
  have hdy : y₁ - y₀ ≠ 0 := sub_ne_zero.mpr hy.symm
  rw [areaCentroid_apply, signedArea_rectPolygon, Fin.sum_univ_four]
  fin_cases c <;>
    simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      finRotate_apply, Fin.reduceAdd, rectPolygon_zero, rectPolygon_one, rectPolygon_two,
      rectPolygon_three] <;>
    · field_simp [hdx, hdy]; ring

/-- General oriented quadrilateral polygon `(p₀, p₁, p₂, p₃)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def quadPolygon (p₀ p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)) :
    Polygon (EuclideanSpace ℝ (Fin 2)) 4 := ⟨![p₀, p₁, p₂, p₃]⟩

section QuadPoly
variable (p₀ p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2))

/-- Definitional expansion of `quadPolygon`. -/
theorem quadPolygon_def : quadPolygon p₀ p₁ p₂ p₃ = ⟨![p₀, p₁, p₂, p₃]⟩ := by rfl

@[simp, grind =] theorem quadPolygon_zero : quadPolygon p₀ p₁ p₂ p₃ 0 = p₀ := by rfl
@[simp, grind =] theorem quadPolygon_one : quadPolygon p₀ p₁ p₂ p₃ 1 = p₁ := by rfl
@[simp, grind =] theorem quadPolygon_two : quadPolygon p₀ p₁ p₂ p₃ 2 = p₂ := by rfl
@[simp, grind =] theorem quadPolygon_three : quadPolygon p₀ p₁ p₂ p₃ 3 = p₃ := by rfl

/-- Oriented signed area of `quadPolygon p₀ p₁ p₂ p₃` via the Varignon formula. -/
@[simp, grind =] theorem signedArea_quadPolygon :
    (quadPolygon p₀ p₁ p₂ p₃).signedArea stdPlaneOrientation =
      ((p₂ 0 - p₀ 0) * (p₃ 1 - p₁ 1) - (p₂ 1 - p₀ 1) * (p₃ 0 - p₁ 0)) / 2 := by
  rw [Polygon.signedArea_four_eq_diag]
  simp only [quadPolygon_two, quadPolygon_zero, quadPolygon_three, quadPolygon_one,
    stdPlaneOrientation_areaForm_apply, vsub_eq_sub, PiLp.sub_apply]; ring

end QuadPoly

/-! ### Rigid Blocks, Interfaces, and Reinforcements -/

/-- Endpoint selector `p ∈ {1, 2}` of a rectilinear masonry interface: `left` denotes
$\xi = -L_i/2$ (`p = 1`), and `right` denotes $\xi = +L_i/2$ (`p = 2`). -/
inductive Extremity : Type
  | left
  | right
  deriving DecidableEq

namespace Extremity

instance : Fintype Extremity where
  elems := {.left, .right}
  complete x := by cases x <;> simp

/-- Sign coefficient `-1` at the left extremity (`p = 1`, $\xi = -L_i/2$) and `+1` at the
right extremity (`p = 2`, $\xi = +L_i/2$). -/
@[expose] def sign : Extremity → ℝ
  | .left => -1
  | .right => 1

/-- Definitional expansion of `Extremity.sign`. -/
theorem sign_def (p : Extremity) :
    p.sign = match p with | .left => -1 | .right => 1 :=
  rfl

@[simp, grind =] theorem sign_left : Extremity.left.sign = -1 := rfl
@[simp, grind =] theorem sign_right : Extremity.right.sign = 1 := rfl

/-- The square of `Extremity.sign` is `1`. -/
@[simp, grind =] theorem sq_sign (p : Extremity) : p.sign ^ 2 = 1 := by
  cases p <;> norm_num

end Extremity

/-- A rigid two-dimensional masonry block modeled as a nondegenerate oriented polygon in
`EuclideanSpace ℝ (Fin 2)` with strictly positive area. -/
@[ext]
structure MasonryBlock where
  /-- Number of polygon vertices. -/
  nv : ℕ
  /-- Counterclockwise polygonal boundary in `(O, x, y)`. -/
  polygon : Polygon (EuclideanSpace ℝ (Fin 2)) nv
  /-- Nondegeneracy: positive enclosed signed area. -/
  signedArea_pos : 0 < polygon.signedArea stdPlaneOrientation

namespace MasonryBlock

/-- Construct a rectangular masonry block `[x₀, x₁] × [y₀, y₁]` with `x₀ < x₁` and `y₀ < y₁`. -/
@[expose] noncomputable def rect (x₀ x₁ y₀ y₁ : ℝ) (hx : x₀ < x₁) (hy : y₀ < y₁)
  : MasonryBlock where
  nv := 4
  polygon := rectPolygon x₀ x₁ y₀ y₁
  signedArea_pos := signedArea_rectPolygon_pos hx hy

/-- Construct a quadrilateral masonry block `(p₀, p₁, p₂, p₃)` with positive oriented area
`hpos`. -/
@[expose] noncomputable def quad (p₀ p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2))
    (hpos : 0 < (quadPolygon p₀ p₁ p₂ p₃).signedArea stdPlaneOrientation) :
    MasonryBlock where
  nv := 4
  polygon := quadPolygon p₀ p₁ p₂ p₃
  signedArea_pos := hpos

/-- Polygonal area of a masonry block. -/
@[expose] noncomputable def area (b : MasonryBlock) : ℝ :=
  b.polygon.signedArea stdPlaneOrientation

/-- Definitional expansion of `MasonryBlock.area`. -/
theorem area_def (b : MasonryBlock) : b.area = b.polygon.signedArea stdPlaneOrientation := rfl

/-- Area of a masonry block is strictly positive. -/
theorem area_pos (b : MasonryBlock) : 0 < b.area := b.signedArea_pos

/-- Gauss–Green area centroid $G_j = (x_j^G, y_j^G)$ of a masonry block. -/
@[expose] noncomputable def centroid (b : MasonryBlock) : EuclideanSpace ℝ (Fin 2) :=
  areaCentroid b.polygon

/-- Definitional expansion of `MasonryBlock.centroid`. -/
theorem centroid_def (b : MasonryBlock) : b.centroid = areaCentroid b.polygon := rfl

/-- Polygon boundary of `MasonryBlock.rect`. -/
theorem rect_polygon {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁) :
    (MasonryBlock.rect x₀ x₁ y₀ y₁ hx hy).polygon = rectPolygon x₀ x₁ y₀ y₁ :=
  rfl

@[simp, grind =]
theorem rect_area {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁) :
    (MasonryBlock.rect x₀ x₁ y₀ y₁ hx hy).area = (x₁ - x₀) * (y₁ - y₀) :=
  signedArea_rectPolygon x₀ x₁ y₀ y₁

@[simp, grind =]
theorem rect_centroid {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁) :
    (MasonryBlock.rect x₀ x₁ y₀ y₁ hx hy).centroid = !₂[(x₀ + x₁) / 2, (y₀ + y₁) / 2] :=
  areaCentroid_rectPolygon hx.ne hy.ne

section QuadBlock
variable (p₀ p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2))
  (hpos : 0 < (quadPolygon p₀ p₁ p₂ p₃).signedArea stdPlaneOrientation)

/-- Polygon boundary of `MasonryBlock.quad`. -/
theorem quad_polygon :
    (MasonryBlock.quad p₀ p₁ p₂ p₃ hpos).polygon = quadPolygon p₀ p₁ p₂ p₃ := rfl

@[simp, grind =] theorem quad_area :
    (MasonryBlock.quad p₀ p₁ p₂ p₃ hpos).area =
      ((p₂ 0 - p₀ 0) * (p₃ 1 - p₁ 1) - (p₂ 1 - p₀ 1) * (p₃ 0 - p₁ 0)) / 2 :=
  signedArea_quadPolygon p₀ p₁ p₂ p₃

/-- Area centroid of `MasonryBlock.quad`. -/
theorem quad_centroid :
    (MasonryBlock.quad p₀ p₁ p₂ p₃ hpos).centroid =
      areaCentroid (quadPolygon p₀ p₁ p₂ p₃) := rfl

end QuadBlock

end MasonryBlock

/-- Zero-thickness rectilinear interface $\Im_i$ joining two distinct blocks `minusBlock` ($b_j$)
and `plusBlock` ($b_k$) between endpoints `p1` ($\xi = -L_i/2$) and `p2` ($\xi = +L_i/2$). -/
@[ext]
structure MasonryInterface (nb : ℕ) where
  /-- Negative-side block index $b_j$. -/
  minusBlock : Fin nb
  /-- Positive-side block index $b_k$. -/
  plusBlock : Fin nb
  /-- Connected blocks are distinct. -/
  blocks_ne : minusBlock ≠ plusBlock
  /-- Left extremity coordinates $P_i^{(1)}$ ($\xi = -L_i/2$). -/
  p1 : EuclideanSpace ℝ (Fin 2)
  /-- Right extremity coordinates $P_i^{(2)}$ ($\xi = +L_i/2$). -/
  p2 : EuclideanSpace ℝ (Fin 2)
  /-- Interface has positive length. -/
  p1_ne_p2 : p1 ≠ p2

namespace MasonryInterface

variable {nb : ℕ} (I : MasonryInterface nb)

/-- Interface length $L_i = \|P_i^{(2)} - P_i^{(1)}\|$. -/
noncomputable def length : ℝ := dist I.p1 I.p2

/-- Definitional expansion of `MasonryInterface.length`. -/
theorem length_def : I.length = dist I.p1 I.p2 := by rfl

/-- Interface length is strictly positive. -/
theorem length_pos : 0 < I.length := dist_pos.mpr I.p1_ne_p2

/-- Interface length is nonzero. -/
theorem length_ne_zero : I.length ≠ 0 := I.length_pos.ne'

/-- Half-length $\rho_i = L_i / 2 > 0$ of the interface. -/
noncomputable def halfLength : ℝ := I.length / 2

/-- Definitional expansion of `MasonryInterface.halfLength`. -/
theorem halfLength_def : I.halfLength = I.length / 2 := by rfl

/-- Interface half-length $\rho_i$ is strictly positive. -/
theorem halfLength_pos : 0 < I.halfLength := half_pos I.length_pos

/-- Twice `halfLength` equals `length`. -/
@[simp, grind =] theorem two_mul_halfLength : 2 * I.halfLength = I.length := by
  rw [halfLength_def]; ring

/-- Interface midpoint $C_i = (x_i^C, y_i^C)$. -/
noncomputable def midpoint : EuclideanSpace ℝ (Fin 2) := (2⁻¹ : ℝ) • (I.p1 + I.p2)

/-- Definitional expansion of `MasonryInterface.midpoint`. -/
theorem midpoint_def : I.midpoint = (2⁻¹ : ℝ) • (I.p1 + I.p2) := by rfl

/-- Coordinatewise formula for `MasonryInterface.midpoint`. -/
@[simp, grind =] theorem midpoint_apply (c : Fin 2) : I.midpoint c = (I.p1 c + I.p2 c) / 2 := by
  rw [midpoint_def, PiLp.smul_apply, smul_eq_mul, PiLp.add_apply]; ring

/-- Unit tangential vector $\mathbf{t}^i = L_i^{-1} (P_i^{(2)} - P_i^{(1)})$. -/
noncomputable def tangent : EuclideanSpace ℝ (Fin 2) := I.length⁻¹ • (I.p2 - I.p1)

/-- Definitional expansion of `MasonryInterface.tangent`. -/
theorem tangent_def : I.tangent = I.length⁻¹ • (I.p2 - I.p1) := by rfl

/-- Coordinatewise formula for `MasonryInterface.tangent`. -/
@[simp, grind =] theorem tangent_apply (c : Fin 2) :
    I.tangent c = I.length⁻¹ * (I.p2 c - I.p1 c) := by
  rw [tangent_def, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]

/-- The tangential vector $\mathbf{t}^i$ has unit Euclidean norm. -/
@[simp, grind =] theorem norm_tangent : ‖I.tangent‖ = 1 := by
  rw [tangent_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr I.length_pos.le),
    ← dist_eq_norm', ← length_def, inv_mul_cancel₀ I.length_ne_zero]

/-- Sum of squares of coordinates of $\mathbf{t}^i$ is `1`. -/
theorem tangent_sq_sum : I.tangent 0 ^ 2 + I.tangent 1 ^ 2 = 1 := by
  have hn : ‖I.tangent‖ ^ 2 = 1 := by rw [I.norm_tangent, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hn
  simpa only [Real.norm_eq_abs, sq_abs] using hn

/-- Unit normal vector $\mathbf{n}^i = (-t_{iy}, t_{ix})$ obtained by $+\pi/2$ rotation of
$\mathbf{t}^i$. -/
noncomputable def normal : EuclideanSpace ℝ (Fin 2) := !₂[-I.tangent 1, I.tangent 0]

/-- Definitional expansion of `MasonryInterface.normal`. -/
theorem normal_def : I.normal = !₂[-I.tangent 1, I.tangent 0] := by rfl

@[simp, grind =] theorem normal_zero : I.normal 0 = -I.tangent 1 := by rfl
@[simp, grind =] theorem normal_one : I.normal 1 = I.tangent 0 := by rfl

/-- Sum of squares of coordinates of $\mathbf{n}^i$ is `1`. -/
theorem normal_sq_sum : I.normal 0 ^ 2 + I.normal 1 ^ 2 = 1 := by
  rw [normal_zero, normal_one]; linarith [I.tangent_sq_sum]

/-- The normal vector $\mathbf{n}^i$ has unit Euclidean norm. -/
@[simp, grind =] theorem norm_normal : ‖I.normal‖ = 1 := by
  have hn : ‖I.normal‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simpa only [Real.norm_eq_abs, sq_abs] using I.normal_sq_sum
  nlinarith [norm_nonneg I.normal]

/-- $\mathbf{t}^i$ and $\mathbf{n}^i$ are orthogonal. -/
@[simp, grind =] theorem inner_tangent_normal : inner ℝ I.tangent I.normal = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, normal_zero, normal_one]; ring

/-- $(\mathbf{t}^i, \mathbf{n}^i)$ is positively oriented with determinant `1`. -/
@[grind =] theorem areaForm_tangent_normal :
    stdPlaneOrientation.areaForm I.tangent I.normal = 1 := by
  rw [stdPlaneOrientation_areaForm_apply, normal_zero, normal_one]; linarith [I.tangent_sq_sum]

/-- Endpoint coordinates $P_i^{(p)}$ selected by `Extremity`. -/
@[expose] def extremityPos (p : Extremity) : EuclideanSpace ℝ (Fin 2) :=
  match p with | .left => I.p1 | .right => I.p2

/-- Definitional expansion of `MasonryInterface.extremityPos`. -/
theorem extremityPos_def (p : Extremity) :
    I.extremityPos p = match p with | .left => I.p1 | .right => I.p2 := rfl

@[simp, grind =] theorem extremityPos_left : I.extremityPos .left = I.p1 := rfl
@[simp, grind =] theorem extremityPos_right : I.extremityPos .right = I.p2 := rfl

/-- Every extremity equals `midpoint + (p.sign * halfLength) • tangent`. -/
theorem extremityPos_eq_midpoint_add (p : Extremity) :
    I.extremityPos p = I.midpoint + (p.sign * I.halfLength) • I.tangent := by
  ext c
  have hL : I.length ≠ 0 := I.length_ne_zero
  cases p <;>
    simp only [extremityPos_left, extremityPos_right, Extremity.sign_left,
      Extremity.sign_right, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      midpoint_apply, tangent_apply, halfLength_def] <;>
    · field_simp [hL]; ring

/-- Orthogonal transformation matrix $\mathbf{Q}_i \in SO(3)$ mapping global `(dx, dy, dΦ)` to
interface local `(η_t, η_n, η_Θ)` coordinates. -/
noncomputable def rotMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | 0, 0 => I.tangent 0 | 0, 1 => I.tangent 1
    | 1, 0 => I.normal 0  | 1, 1 => I.normal 1 | 2, 2 => 1 | _, _ => 0

/-- Definitional expansion of `MasonryInterface.rotMatrix`. -/
theorem rotMatrix_def :
    I.rotMatrix = Matrix.of fun r c ↦ match r, c with
      | 0, 0 => I.tangent 0 | 0, 1 => I.tangent 1
      | 1, 0 => I.normal 0  | 1, 1 => I.normal 1 | 2, 2 => 1 | _, _ => 0 := by rfl

@[simp, grind =] theorem rotMatrix_00 : I.rotMatrix 0 0 = I.tangent 0 := by rfl
@[simp, grind =] theorem rotMatrix_01 : I.rotMatrix 0 1 = I.tangent 1 := by rfl
@[simp, grind =] theorem rotMatrix_02 : I.rotMatrix 0 2 = 0 := by rfl
@[simp, grind =] theorem rotMatrix_10 : I.rotMatrix 1 0 = I.normal 0 := by rfl
@[simp, grind =] theorem rotMatrix_11 : I.rotMatrix 1 1 = I.normal 1 := by rfl
@[simp, grind =] theorem rotMatrix_12 : I.rotMatrix 1 2 = 0 := by rfl
@[simp, grind =] theorem rotMatrix_20 : I.rotMatrix 2 0 = 0 := by rfl
@[simp, grind =] theorem rotMatrix_21 : I.rotMatrix 2 1 = 0 := by rfl
@[simp, grind =] theorem rotMatrix_22 : I.rotMatrix 2 2 = 1 := by rfl

/-- `I.rotMatrix` is orthogonal: $\mathbf{Q}_i \mathbf{Q}_i^{\mathrm{T}} = \mathbf{I}_3$. -/
@[simp, grind =] theorem rotMatrix_mul_transpose : I.rotMatrix * I.rotMatrixᵀ = 1 := by
  ext r c; rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases r <;> fin_cases c <;>
    simp only [Fin.isValue, Fin.reduceFinMk, Matrix.transpose_apply,
      rotMatrix_00, rotMatrix_01, rotMatrix_02, rotMatrix_10, rotMatrix_11, rotMatrix_12,
      rotMatrix_20, rotMatrix_21, rotMatrix_22, normal_zero, normal_one] <;>
    first
    | (rw [Matrix.one_apply_eq]; linear_combination I.tangent_sq_sum)
    | (rw [Matrix.one_apply_eq]; ring)
    | (rw [Matrix.one_apply_ne (by decide)]; ring)

/-- `I.rotMatrix` has determinant `+1`, so $\mathbf{Q}_i \in SO(3)$. -/
@[simp, grind =] theorem rotMatrix_det : I.rotMatrix.det = 1 := by
  rw [Matrix.det_fin_three]
  simp only [rotMatrix_00, rotMatrix_01, rotMatrix_02, rotMatrix_10, rotMatrix_11, rotMatrix_12,
    rotMatrix_20, rotMatrix_21, rotMatrix_22, normal_zero, normal_one]
  linarith [I.tangent_sq_sum]

end MasonryInterface

/-- Reinforcement attachment specifying the interface `interface` and extremity `side` where a
tensile reinforcement acts orthogonal to the interface. -/
@[ext]
structure Reinforcement (ni : ℕ) where
  /-- Index of the reinforced interface $\Im_i$. -/
  interface : Fin ni
  /-- Extremity `left` ($p=1$) or `right` ($p=2$) where the reinforcement is placed. -/
  side : Extremity
  deriving DecidableEq

/-- Complete 2D polygonal masonry structural assembly with `nb` blocks, `ni` interfaces,
`nr` reinforcements, `nc` scalar support constraints, friction $\mu$, dilatancy $\widetilde{\mu}$,
and reinforcement tensile yield limit $R_y$. -/
@[ext]
structure MasonryAssembly (nb ni nr nc : ℕ) where
  /-- Indexed family of polygonal masonry blocks. -/
  blocks : Fin nb → MasonryBlock
  /-- Indexed family of rectilinear interfaces joining blocks. -/
  interfaces : Fin ni → MasonryInterface nb
  /-- Indexed family of extremity reinforcements. -/
  reinforcements : Fin nr → Reinforcement ni
  /-- Constraint selector matrix $\mathbf{D}$. -/
  constraintMat : Matrix (Fin nc) (Fin nb × Fin 3) ℝ
  /-- Coulomb friction coefficient $\mu$. -/
  frictionCoeff : ℝ
  /-- Dilatancy coefficient $\widetilde{\mu}$ governing the flow rule. -/
  dilatancyCoeff : ℝ
  /-- Reinforcement tensile yield limit force $R_y$. -/
  reinforcementYield : ℝ

namespace MasonryAssembly

/-- Append reinforcement `r` to a masonry assembly. -/
@[expose] def addReinforcement {nb ni nr nc : ℕ} (M : MasonryAssembly nb ni nr nc)
    (r : Reinforcement ni) : MasonryAssembly nb ni (nr + 1) nc where
  blocks := M.blocks
  interfaces := M.interfaces
  reinforcements := Fin.snoc (α := fun _ ↦ Reinforcement ni) M.reinforcements r
  constraintMat := M.constraintMat
  frictionCoeff := M.frictionCoeff
  dilatancyCoeff := M.dilatancyCoeff
  reinforcementYield := M.reinforcementYield

section AddReinf
variable {nb ni nr nc : ℕ} (M : MasonryAssembly nb ni nr nc) (r : Reinforcement ni)

@[simp, grind =] theorem addReinforcement_blocks : (M.addReinforcement r).blocks = M.blocks := rfl
@[simp, grind =] theorem addReinforcement_interfaces :
    (M.addReinforcement r).interfaces = M.interfaces := rfl
@[simp, grind =] theorem addReinforcement_constraintMat :
    (M.addReinforcement r).constraintMat = M.constraintMat := rfl
@[simp, grind =] theorem addReinforcement_frictionCoeff :
    (M.addReinforcement r).frictionCoeff = M.frictionCoeff := rfl
@[simp, grind =] theorem addReinforcement_dilatancyCoeff :
    (M.addReinforcement r).dilatancyCoeff = M.dilatancyCoeff := rfl
@[simp, grind =] theorem addReinforcement_reinforcementYield :
    (M.addReinforcement r).reinforcementYield = M.reinforcementYield := rfl

/-- Evaluation of the reinforcement family after `addReinforcement` on old indices. -/
@[simp, grind =] theorem addReinforcement_reinforcements_castSucc (k : Fin nr) :
    (M.addReinforcement r).reinforcements k.castSucc = M.reinforcements k := by
  simp [addReinforcement]

/-- Evaluation of the reinforcement family after `addReinforcement` at the appended index. -/
@[simp, grind =] theorem addReinforcement_reinforcements_last :
    (M.addReinforcement r).reinforcements (Fin.last nr) = r := by simp [addReinforcement]

end AddReinf

/-- Replace the constraint selector matrix of a masonry assembly while preserving blocks,
interfaces, reinforcements, and material parameters. -/
@[expose] def withConstraintMat {nb ni nr nc nc' : ℕ} (M : MasonryAssembly nb ni nr nc)
    (D' : Matrix (Fin nc') (Fin nb × Fin 3) ℝ) : MasonryAssembly nb ni nr nc' where
  blocks := M.blocks; interfaces := M.interfaces; reinforcements := M.reinforcements
  constraintMat := D'; frictionCoeff := M.frictionCoeff; dilatancyCoeff := M.dilatancyCoeff
  reinforcementYield := M.reinforcementYield

section WithCMat
variable {nb ni nr nc nc' : ℕ} (M : MasonryAssembly nb ni nr nc)
  (D' : Matrix (Fin nc') (Fin nb × Fin 3) ℝ)

@[simp, grind =] theorem withConstraintMat_blocks : (M.withConstraintMat D').blocks = M.blocks :=
  rfl
@[simp, grind =] theorem withConstraintMat_interfaces :
    (M.withConstraintMat D').interfaces = M.interfaces := rfl
@[simp, grind =] theorem withConstraintMat_reinforcements :
    (M.withConstraintMat D').reinforcements = M.reinforcements := rfl
@[simp, grind =] theorem withConstraintMat_constraintMat :
    (M.withConstraintMat D').constraintMat = D' := rfl
@[simp, grind =] theorem withConstraintMat_frictionCoeff :
    (M.withConstraintMat D').frictionCoeff = M.frictionCoeff := rfl
@[simp, grind =] theorem withConstraintMat_dilatancyCoeff :
    (M.withConstraintMat D').dilatancyCoeff = M.dilatancyCoeff := rfl
@[simp, grind =] theorem withConstraintMat_reinforcementYield :
    (M.withConstraintMat D').reinforcementYield = M.reinforcementYield := rfl

end WithCMat

/-- Replace the dilatancy coefficient of a masonry assembly while preserving blocks, interfaces,
reinforcements, constraints, friction, and yield limit. -/
@[expose] def withDilatancyCoeff {nb ni nr nc : ℕ} (M : MasonryAssembly nb ni nr nc)
    (muTilde' : ℝ) : MasonryAssembly nb ni nr nc where
  blocks := M.blocks; interfaces := M.interfaces; reinforcements := M.reinforcements
  constraintMat := M.constraintMat; frictionCoeff := M.frictionCoeff
  dilatancyCoeff := muTilde'; reinforcementYield := M.reinforcementYield

section WithDil
variable {nb ni nr nc : ℕ} (M : MasonryAssembly nb ni nr nc) (muTilde' : ℝ)

@[simp, grind =] theorem withDilatancyCoeff_blocks :
    (M.withDilatancyCoeff muTilde').blocks = M.blocks := rfl
@[simp, grind =] theorem withDilatancyCoeff_interfaces :
    (M.withDilatancyCoeff muTilde').interfaces = M.interfaces := rfl
@[simp, grind =] theorem withDilatancyCoeff_reinforcements :
    (M.withDilatancyCoeff muTilde').reinforcements = M.reinforcements := rfl
@[simp, grind =] theorem withDilatancyCoeff_constraintMat :
    (M.withDilatancyCoeff muTilde').constraintMat = M.constraintMat := rfl
@[simp, grind =] theorem withDilatancyCoeff_frictionCoeff :
    (M.withDilatancyCoeff muTilde').frictionCoeff = M.frictionCoeff := rfl
@[simp, grind =] theorem withDilatancyCoeff_dilatancyCoeff :
    (M.withDilatancyCoeff muTilde').dilatancyCoeff = muTilde' := rfl
@[simp, grind =] theorem withDilatancyCoeff_reinforcementYield :
    (M.withDilatancyCoeff muTilde').reinforcementYield = M.reinforcementYield := rfl

end WithDil

/-- Replace the reinforcement tensile yield limit of a masonry assembly while preserving all
other fields. -/
@[expose] def withReinforcementYield {nb ni nr nc : ℕ} (M : MasonryAssembly nb ni nr nc)
    (Ry' : ℝ) : MasonryAssembly nb ni nr nc where
  blocks := M.blocks; interfaces := M.interfaces; reinforcements := M.reinforcements
  constraintMat := M.constraintMat; frictionCoeff := M.frictionCoeff
  dilatancyCoeff := M.dilatancyCoeff; reinforcementYield := Ry'

section WithYield
variable {nb ni nr nc : ℕ} (M : MasonryAssembly nb ni nr nc) (Ry' : ℝ)

@[simp, grind =] theorem withReinforcementYield_blocks :
    (M.withReinforcementYield Ry').blocks = M.blocks := rfl
@[simp, grind =] theorem withReinforcementYield_interfaces :
    (M.withReinforcementYield Ry').interfaces = M.interfaces := rfl
@[simp, grind =] theorem withReinforcementYield_reinforcements :
    (M.withReinforcementYield Ry').reinforcements = M.reinforcements := rfl
@[simp, grind =] theorem withReinforcementYield_constraintMat :
    (M.withReinforcementYield Ry').constraintMat = M.constraintMat := rfl
@[simp, grind =] theorem withReinforcementYield_frictionCoeff :
    (M.withReinforcementYield Ry').frictionCoeff = M.frictionCoeff := rfl
@[simp, grind =] theorem withReinforcementYield_dilatancyCoeff :
    (M.withReinforcementYield Ry').dilatancyCoeff = M.dilatancyCoeff := rfl
@[simp, grind =] theorem withReinforcementYield_reinforcementYield :
    (M.withReinforcementYield Ry').reinforcementYield = Ry' := rfl

end WithYield

end MasonryAssembly

end Papers.arxiv_2509_02559
