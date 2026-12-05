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

public import Papers.arxiv_2510_15918.CevianVertices

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# One-Seventh Area Ratio for Feynman's Triangle in the Complex Plane

This module formalizes Sections 4 and 5 of `arXiv:2510.15918v1`, establishing via the
$3 \times 3$ determinant area formula that the inner triangle `(α, β, γ)` formed by cevians
one-third along each edge in clockwise order has area equal to one-seventh of the outer
triangle `(p, q, r)`—first in standard position `(0, b, x + i y)` and then for all three
non-collinear vertices in `ℂ` via translation and rotation invariance.

## Main declarations

- `Papers.«arxiv-2510.15918».signedTriangleArea_inner_standard` and
  `Papers.«arxiv-2510.15918».triangleArea_inner_standard`: `1 / 7` area ratio in standard
  position (`main.tex:325-338`).
- `Papers.«arxiv-2510.15918».signedTriangleArea_inner_eq_one_seventh` and
  `Papers.«arxiv-2510.15918».triangleArea_inner_eq_one_seventh`: `1 / 7` area ratio for every
  non-collinear triangle `(p, q, r)` in `ℂ` via translation and rotation reduction
  (`main.tex:342-347`).
- `Papers.«arxiv-2510.15918».innerTriangle_affineIndependent`: non-collinearity of `(α, β, γ)`.
- `Papers.«arxiv-2510.15918».innerTriangle`,
  `Papers.«arxiv-2510.15918».innerTriangle_eq_feynmanTriangle`,
  `Papers.«arxiv-2510.15918».innerTriangle_signedArea`, and
  `Papers.«arxiv-2510.15918».innerTriangle_volume`: canonical `Affine.Triangle ℝ ℂ`
  constructions and `1 / 7` area/volume theorems.
- `Papers.«arxiv-2510.15918».witness_one_seventh_area`,
  `Papers.«arxiv-2510.15918».witness_innerTriangle_volume`, and
  `Papers.«arxiv-2510.15918».witness_one_seventh_area_general`: concrete non-degenerate domain
  witnesses in standard and general position.
- `Papers.«arxiv-2510.15918».obtuse_arg_arctan_counterexample`,
  `Papers.«arxiv-2510.15918».arg_sub_branch_cut_counterexample`, and
  `Papers.«arxiv-2510.15918».clockwise_signedArea_neg_counterexample`: compiling
  counterexamples for intermediate steps in `main.tex:58-59,82-86,93-96,103-124`.

## Source correspondence

- `main.tex:308-321`: determinant check of `A_{pqr} = (1 / 2) * b * y`.
- `main.tex:325-338`: determinant computation of `A_{αβγ} = (1 / 7) * A_{pqr}` in standard
  position.
- `main.tex:342-347` (Section 5): extension to any three non-collinear points in `ℂ` by
  translation and rotation invariance.

## Formalization notes

- See `Papers/arxiv-2510.15918/README.md` (`## Formalization Notes`),
  `obtuse_arg_arctan_counterexample`, `arg_sub_branch_cut_counterexample`,
  and `clockwise_signedArea_neg_counterexample`.
-/

public section

namespace Papers.arxiv_2510_15918

open Complex Real

local instance instFactFinrankRealComplexOneSeventh : Fact (Module.finrank ℝ ℂ = 2) :=
  ⟨Complex.finrank_real_complex⟩

/-- Determinant verification of `A_{pqr} = (1 / 2) * b * y` in standard position
(`main.tex:310-319`). -/
theorem signedTriangleArea_standard_det (b x y : ℝ) :
    signedTriangleArea (standardTriangle b x y 0) (standardTriangle b x y 1)
      (standardTriangle b x y 2) = (1 / 2 : ℝ) * b * y := by
  rw [standardTriangle_zero, standardTriangle_one, standardTriangle_two,
    signedTriangleArea_standardTriangle]

/-- Signed area of the inner cevian triangle `(α, β, γ)` in standard position equals `(1 / 7)`
times the signed area of the outer triangle `(0, b, x + i y)` (`main.tex:325-338`). -/
theorem signedTriangleArea_inner_standard (b x y : ℝ) :
    signedTriangleArea (innerVertexAlpha 0 (b : ℂ) ((x : ℂ) + (y : ℂ) * I))
      (innerVertexBeta 0 (b : ℂ) ((x : ℂ) + (y : ℂ) * I))
      (innerVertexGamma 0 (b : ℂ) ((x : ℂ) + (y : ℂ) * I)) =
      (1 / 7 : ℝ) * signedTriangleArea 0 (b : ℂ) ((x : ℂ) + (y : ℂ) * I) := by
  rw [innerVertexAlpha_standard, innerVertexBeta_standard, innerVertexGamma_standard,
    signedTriangleArea_eq_expand, signedTriangleArea_standardTriangle]
  simp
  ring

/-- Unsigned area of the inner cevian triangle `(α, β, γ)` in standard position equals `(1 / 7)`
times the unsigned area of `(0, b, x + i y)`. -/
theorem triangleArea_inner_standard (b x y : ℝ) :
    triangleArea (innerVertexAlpha 0 (b : ℂ) ((x : ℂ) + (y : ℂ) * I))
      (innerVertexBeta 0 (b : ℂ) ((x : ℂ) + (y : ℂ) * I))
      (innerVertexGamma 0 (b : ℂ) ((x : ℂ) + (y : ℂ) * I)) =
      (1 / 7 : ℝ) * triangleArea 0 (b : ℂ) ((x : ℂ) + (y : ℂ) * I) := by
  rw [triangleArea_def, triangleArea_def, signedTriangleArea_inner_standard, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 7)]

/-- Main theorem (`main.tex:342-347`): for any three non-collinear vertices `(p, q, r)` in the
complex plane, the signed area of the inner triangle `(α, β, γ)` formed by cevians one-third
along each edge in clockwise order is one-seventh the signed area of `(p, q, r)`. -/
theorem signedTriangleArea_inner_eq_one_seventh {p q r : ℂ}
    (hind : AffineIndependent ℝ ![p, q, r]) :
    signedTriangleArea (innerVertexAlpha p q r) (innerVertexBeta p q r)
      (innerVertexGamma p q r) =
      (1 / 7 : ℝ) * signedTriangleArea p q r := by
  obtain ⟨w, φ, b, x, y, _, _, hp, hq, hr⟩ := exists_translate_rotate_to_standardTriangle hind
  rw [← signedTriangleArea_translate w p q r,
    ← signedTriangleArea_rotate φ (p + w) (q + w) (r + w)]
  rw [← signedTriangleArea_translate w (innerVertexAlpha p q r) (innerVertexBeta p q r)
    (innerVertexGamma p q r)]
  rw [← signedTriangleArea_rotate φ (innerVertexAlpha p q r + w)
    (innerVertexBeta p q r + w) (innerVertexGamma p q r + w)]
  rw [← innerVertexAlpha_rigidMotion, ← innerVertexBeta_rigidMotion,
    ← innerVertexGamma_rigidMotion]
  rw [hp, hq, hr, standardTriangle_zero, standardTriangle_one, standardTriangle_two]
  exact signedTriangleArea_inner_standard b x y

/-- Main theorem (`main.tex:342-347`, unsigned area): for any three non-collinear vertices
`(p, q, r)` in `ℂ`, the area of the inner cevian triangle `(α, β, γ)` is one-seventh the area
of `(p, q, r)`. -/
theorem triangleArea_inner_eq_one_seventh {p q r : ℂ}
    (hind : AffineIndependent ℝ ![p, q, r]) :
    triangleArea (innerVertexAlpha p q r) (innerVertexBeta p q r) (innerVertexGamma p q r) =
      (1 / 7 : ℝ) * triangleArea p q r := by
  rw [triangleArea_def, triangleArea_def, signedTriangleArea_inner_eq_one_seventh hind, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 7)]

/-- Non-degeneracy of the inner cevian triangle `(α, β, γ)` whenever `(p, q, r)` are
non-collinear. -/
theorem innerTriangle_affineIndependent {p q r : ℂ}
    (hind : AffineIndependent ℝ ![p, q, r]) :
    AffineIndependent ℝ
      ![innerVertexAlpha p q r, innerVertexBeta p q r, innerVertexGamma p q r] := by
  have h17 := signedTriangleArea_inner_eq_one_seventh hind
  rw [affineIndependent_iff_signedTriangleArea_ne_zero] at hind ⊢
  rw [h17]
  exact mul_ne_zero (by norm_num) hind

/-! ### Canonical `Affine.Triangle ℝ ℂ` Constructions and Area Theorems -/

/-- Non-degeneracy of the three inner cevian vertices of `t : Affine.Triangle ℝ ℂ`. -/
theorem innerTriangle_points_affineIndependent (t : Affine.Triangle ℝ ℂ) :
    AffineIndependent ℝ
      ![innerVertexAlpha (t.points 0) (t.points 1) (t.points 2),
        innerVertexBeta (t.points 0) (t.points 1) (t.points 2),
        innerVertexGamma (t.points 0) (t.points 1) (t.points 2)] := by
  have hpts : ![t.points 0, t.points 1, t.points 2] = t.points := by
    ext i
    fin_cases i <;> rfl
  exact innerTriangle_affineIndependent (hpts ▸ t.independent)

/-- Canonical inner cevian triangle `(α, β, γ)` as an `Affine.Triangle ℝ ℂ`. -/
@[expose] noncomputable def innerTriangle (t : Affine.Triangle ℝ ℂ) :
    Affine.Triangle ℝ ℂ :=
  ⟨![innerVertexAlpha (t.points 0) (t.points 1) (t.points 2),
      innerVertexBeta (t.points 0) (t.points 1) (t.points 2),
      innerVertexGamma (t.points 0) (t.points 1) (t.points 2)],
    innerTriangle_points_affineIndependent t⟩

/-- Definitional expansion of `innerTriangle`. -/
theorem innerTriangle_def (t : Affine.Triangle ℝ ℂ) :
    innerTriangle t =
      ⟨![innerVertexAlpha (t.points 0) (t.points 1) (t.points 2),
          innerVertexBeta (t.points 0) (t.points 1) (t.points 2),
          innerVertexGamma (t.points 0) (t.points 1) (t.points 2)],
        innerTriangle_points_affineIndependent t⟩ :=
  rfl

/-- First vertex of `innerTriangle t` is `innerVertexAlpha`. -/
@[simp]
theorem innerTriangle_zero (t : Affine.Triangle ℝ ℂ) :
    (innerTriangle t).points 0 = innerVertexAlpha (t.points 0) (t.points 1) (t.points 2) :=
  rfl

/-- Second vertex of `innerTriangle t` is `innerVertexBeta`. -/
@[simp]
theorem innerTriangle_one (t : Affine.Triangle ℝ ℂ) :
    (innerTriangle t).points 1 = innerVertexBeta (t.points 0) (t.points 1) (t.points 2) :=
  rfl

/-- Third vertex of `innerTriangle t` is `innerVertexGamma`. -/
@[simp]
theorem innerTriangle_two (t : Affine.Triangle ℝ ℂ) :
    (innerTriangle t).points 2 = innerVertexGamma (t.points 0) (t.points 1) (t.points 2) :=
  rfl

/-- Identification of `innerTriangle t` with `Affine.Triangle.feynmanTriangle t`. -/
theorem innerTriangle_eq_feynmanTriangle (t : Affine.Triangle ℝ ℂ) :
    innerTriangle t = t.feynmanTriangle := by
  apply Affine.Simplex.ext
  intro i
  fin_cases i
  · simp [feynmanVertex_zero_eq_alpha]
  · simp [feynmanVertex_one_eq_beta]
  · simp [feynmanVertex_two_eq_gamma]

/-- Oriented planar signed area of `innerTriangle t` is one-seventh that of `t`. -/
theorem innerTriangle_signedArea (t : Affine.Triangle ℝ ℂ) :
    (innerTriangle t).toPolygon.signedArea Complex.orientation =
      (1 / 7 : ℝ) * t.toPolygon.signedArea Complex.orientation := by
  rw [innerTriangle_eq_feynmanTriangle, Affine.Triangle.feynmanTriangle_signedArea]

/-- Euclidean area (`Affine.Triangle.volume`) of `innerTriangle t` is one-seventh that of `t`. -/
theorem innerTriangle_volume (t : Affine.Triangle ℝ ℂ) :
    (innerTriangle t).volume = (1 / 7 : ℝ) * t.volume := by
  rw [innerTriangle_eq_feynmanTriangle, Affine.Triangle.feynmanTriangle_volume]

/-! ### Non-Degenerate Domain Witnesses and Section 2 Counterexamples -/

/-- Concrete non-degenerate domain witness `(p, q, r) = (0, 7, 7 i)` showing joint satisfiability
of the hypotheses and concrete outer/inner areas `49 / 2` and `7 / 2`. -/
theorem witness_one_seventh_area :
    AffineIndependent ℝ ![0, (7 : ℂ), (7 : ℂ) * I] ∧
      triangleArea 0 (7 : ℂ) ((7 : ℂ) * I) = 49 / 2 ∧
      triangleArea (innerVertexAlpha 0 (7 : ℂ) ((7 : ℂ) * I))
        (innerVertexBeta 0 (7 : ℂ) ((7 : ℂ) * I))
        (innerVertexGamma 0 (7 : ℂ) ((7 : ℂ) * I)) = 7 / 2 := by
  have hb7 : (7 : ℂ) = ((7 : ℝ) : ℂ) := by norm_num
  have hr7 : ((7 : ℝ) : ℂ) * I = ((0 : ℝ) : ℂ) + ((7 : ℝ) : ℂ) * I := by simp
  have hind : AffineIndependent ℝ ![0, (7 : ℂ), (7 : ℂ) * I] := by
    rw [affineIndependent_iff_signedTriangleArea_ne_zero, hb7, hr7,
      signedTriangleArea_standardTriangle]
    norm_num
  have houter : triangleArea 0 (7 : ℂ) ((7 : ℂ) * I) = 49 / 2 := by
    rw [hb7, hr7, triangleArea_standardTriangle]
    norm_num
  refine ⟨hind, houter, ?_⟩
  rw [triangleArea_inner_eq_one_seventh hind, houter]
  norm_num

/-- Concrete `Affine.Triangle ℝ ℂ` witness in standard position `(0, 7, 7 i)` with outer volume
`49 / 2` and inner volume `7 / 2`. -/
theorem witness_innerTriangle_volume :
    ∃ t : Affine.Triangle ℝ ℂ, t.points = standardTriangle 7 0 7 ∧
      t.volume = 49 / 2 ∧ (innerTriangle t).volume = 7 / 2 := by
  let t : Affine.Triangle ℝ ℂ :=
    standardAffineTriangle (b := 7) (x := 0) (y := 7) (by norm_num) (by norm_num)
  have hvol : t.volume = 49 / 2 := by
    rw [← triangleArea_eq_triangle_volume, standardAffineTriangle_points,
      standardTriangle_zero, standardTriangle_one, standardTriangle_two,
      triangleArea_standardTriangle]
    norm_num
  refine ⟨t, rfl, hvol, ?_⟩
  rw [innerTriangle_volume, hvol]
  norm_num

/-- Concrete non-degenerate domain witness in general position `(p, q, r) = (1 + i, 8 + i, 3 + 8 i)`
(neither `p = 0` nor `q` on the real axis) with outer area `49 / 2` and inner area `7 / 2`. -/
theorem witness_one_seventh_area_general :
    let p : ℂ := 1 + I
    let q : ℂ := 8 + I
    let r : ℂ := 3 + 8 * I
    AffineIndependent ℝ ![p, q, r] ∧
      triangleArea p q r = 49 / 2 ∧
      triangleArea (innerVertexAlpha p q r) (innerVertexBeta p q r)
        (innerVertexGamma p q r) = 7 / 2 := by
  dsimp only
  have hsigned : signedTriangleArea (1 + I) (8 + I) (3 + 8 * I) = 49 / 2 := by
    rw [signedTriangleArea_eq_expand]
    norm_num
  have hind : AffineIndependent ℝ ![(1 + I : ℂ), 8 + I, 3 + 8 * I] := by
    rw [affineIndependent_iff_signedTriangleArea_ne_zero, hsigned]
    norm_num
  have houter : triangleArea (1 + I) (8 + I) (3 + 8 * I) = 49 / 2 := by
    rw [triangleArea_def, hsigned]
    norm_num
  refine ⟨hind, houter, ?_⟩
  rw [triangleArea_inner_eq_one_seventh hind, houter]
  norm_num

/-- Concrete non-degenerate domain witness `(p, q, r) = (1 + i, 8 + i, 4 + 8 i)` simultaneously
satisfying affine independence, the principal-argument branch condition `(-π, π]`, the strict
acute-angle condition `0 < D`, and outer/inner areas `49 / 2` and `7 / 2`. -/
theorem witness_one_seventh_area_acute :
    let p : ℂ := 1 + I
    let q : ℂ := 8 + I
    let r : ℂ := 4 + 8 * I
    AffineIndependent ℝ ![p, q, r] ∧
      Complex.arg (r - p) - Complex.arg (q - p) ∈ Set.Ioc (-π) π ∧
      0 < (r.re - p.re) * (q.re - p.re) + (q.im - p.im) * (r.im - p.im) ∧
      triangleArea p q r = 49 / 2 ∧
      triangleArea (innerVertexAlpha p q r) (innerVertexBeta p q r)
        (innerVertexGamma p q r) = 7 / 2 := by
  dsimp only
  have hsigned : signedTriangleArea (1 + I) (8 + I) (4 + 8 * I) = 49 / 2 := by
    rw [signedTriangleArea_eq_expand]
    norm_num
  have hind : AffineIndependent ℝ ![(1 + I : ℂ), 8 + I, 4 + 8 * I] := by
    rw [affineIndependent_iff_signedTriangleArea_ne_zero, hsigned]
    norm_num
  have hqsub : (8 + I : ℂ) - (1 + I) = ((7 : ℝ) : ℂ) := by
    push_cast
    ring
  have hrsub : (4 + 8 * I : ℂ) - (1 + I) = 3 + 7 * I := by ring
  have harg_q : Complex.arg ((8 + I : ℂ) - (1 + I)) = 0 := by
    rw [hqsub]
    exact Complex.arg_ofReal_of_nonneg (by norm_num)
  have harg_r_gt : -(π / 2) < Complex.arg ((4 + 8 * I : ℂ) - (1 + I)) := by
    rw [hrsub]
    exact Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl (by simp))
  have harg_r_lt : Complex.arg ((4 + 8 * I : ℂ) - (1 + I)) < π / 2 := by
    rw [hrsub]
    exact Complex.arg_lt_pi_div_two_iff.mpr (Or.inl (by simp))
  have hbranch : Complex.arg ((4 + 8 * I : ℂ) - (1 + I)) -
      Complex.arg ((8 + I : ℂ) - (1 + I)) ∈ Set.Ioc (-π) π := by
    rw [harg_q, sub_zero]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hacute : 0 < ((4 + 8 * I : ℂ).re - (1 + I : ℂ).re) *
      ((8 + I : ℂ).re - (1 + I : ℂ).re) +
      ((8 + I : ℂ).im - (1 + I : ℂ).im) * ((4 + 8 * I : ℂ).im - (1 + I : ℂ).im) := by
    norm_num
  have houter : triangleArea (1 + I) (8 + I) (4 + 8 * I) = 49 / 2 := by
    rw [triangleArea_def, hsigned]
    norm_num
  refine ⟨hind, hbranch, hacute, houter, ?_⟩
  rw [triangleArea_inner_eq_one_seventh hind, houter]
  norm_num

/-- Counterexample for the intermediate obtuse-angle `arctan` step (`main.tex:86,93-96`): for the
obtuse non-collinear triangle `(p, q, r) = (0, 1, -1 + i)`, `arg ((r - p) / (q - p)) = 3 * π / 4`
differs from `arctan (N / D) = arctan (-1) = -π / 4`, and
`sin (arctan (N / D)) < 0 < N / √(N ^ 2 + D ^ 2)`. -/
theorem obtuse_arg_arctan_counterexample :
    let p : ℂ := 0
    let q : ℂ := 1
    let r : ℂ := -1 + I
    let N : ℝ := (q.re - p.re) * (r.im - p.im) - (q.im - p.im) * (r.re - p.re)
    let D : ℝ := (r.re - p.re) * (q.re - p.re) + (q.im - p.im) * (r.im - p.im)
    AffineIndependent ℝ ![p, q, r] ∧
      Complex.arg ((r - p) / (q - p)) ≠ Real.arctan (N / D) ∧
      Real.sin (Real.arctan (N / D)) ≠ N / Real.sqrt (N ^ 2 + D ^ 2) := by
  dsimp only
  have hind : AffineIndependent ℝ ![(0 : ℂ), 1, -1 + I] := by
    rw [affineIndependent_iff_signedTriangleArea_ne_zero, signedTriangleArea_eq_expand]
    norm_num
  have hN : ((1 : ℂ).re - (0 : ℂ).re) * ((-1 + I : ℂ).im - (0 : ℂ).im) -
      ((1 : ℂ).im - (0 : ℂ).im) * ((-1 + I : ℂ).re - (0 : ℂ).re) = 1 := by norm_num
  have hD : ((-1 + I : ℂ).re - (0 : ℂ).re) * ((1 : ℂ).re - (0 : ℂ).re) +
      ((1 : ℂ).im - (0 : ℂ).im) * ((-1 + I : ℂ).im - (0 : ℂ).im) = -1 := by norm_num
  have hsin_neg : Real.sin (Real.arctan ((1 : ℝ) / -1)) < 0 := by
    rw [Real.sin_arctan_lt_zero]
    norm_num
  refine ⟨hind, ?_, ?_⟩
  · rw [hN, hD]
    intro heq
    have hsin_eq := congrArg Real.sin heq
    rw [Complex.sin_arg] at hsin_eq
    have hsin_pos : 0 < (((-1 + I : ℂ) - 0) / (1 - 0)).im / ‖((-1 + I : ℂ) - 0) / (1 - 0)‖ := by
      have hval : (((-1 + I : ℂ) - 0) / (1 - 0)) = -1 + I := by simp
      rw [hval]
      have him : (-1 + I : ℂ).im = 1 := by simp
      have hne : (-1 + I : ℂ) ≠ 0 := by
        intro h0
        have := congrArg Complex.im h0
        simp at this
      rw [him]
      exact div_pos zero_lt_one (norm_pos_iff.mpr hne)
    linarith
  · rw [hN, hD]
    have h2 : (0 : ℝ) < 1 / Real.sqrt (1 ^ 2 + (-1) ^ 2) := by positivity
    linarith

/-- Counterexample for the principal-argument difference branch cut (`main.tex:82-83`): even when
the interior angle at `p` is acute (`0 < D`), the principal argument difference
`arg (r - p) - arg (q - p)` can exceed `π` across the negative real branch cut
(`p = 0`, `q = -2 - i`, `r = -2 + i`), whereas `arg ((r - p) / (q - p)) ≤ π`. -/
theorem arg_sub_branch_cut_counterexample :
    let p : ℂ := 0
    let q : ℂ := -2 - I
    let r : ℂ := -2 + I
    AffineIndependent ℝ ![p, q, r] ∧
      0 < (r.re - p.re) * (q.re - p.re) + (q.im - p.im) * (r.im - p.im) ∧
      Complex.arg (r - p) - Complex.arg (q - p) ≠ Complex.arg ((r - p) / (q - p)) := by
  dsimp only
  have hind : AffineIndependent ℝ ![(0 : ℂ), -2 - I, -2 + I] := by
    rw [affineIndependent_iff_signedTriangleArea_ne_zero, signedTriangleArea_eq_expand]
    norm_num
  have hacute :
      0 < ((-2 + I : ℂ).re - (0 : ℂ).re) * ((-2 - I : ℂ).re - (0 : ℂ).re) +
        ((-2 - I : ℂ).im - (0 : ℂ).im) * ((-2 + I : ℂ).im - (0 : ℂ).im) := by
    norm_num
  have hr_eq : (-2 + I : ℂ) - 0 = -(2 - I) := by ring
  have hq_eq : (-2 - I : ℂ) - 0 = -(2 + I) := by ring
  have hr_arg : Complex.arg ((-2 + I : ℂ) - 0) = Complex.arg (2 - I) + π := by
    rw [hr_eq]
    exact Complex.arg_neg_eq_arg_add_pi_of_im_neg (by simp)
  have hq_arg : Complex.arg ((-2 - I : ℂ) - 0) = Complex.arg (2 + I) - π := by
    rw [hq_eq]
    exact Complex.arg_neg_eq_arg_sub_pi_of_im_pos (by simp)
  have h1 : -(π / 2) < Complex.arg (2 - I) :=
    Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl (by simp))
  have h2 : Complex.arg (2 + I) < π / 2 :=
    Complex.arg_lt_pi_div_two_iff.mpr (Or.inl (by simp))
  have hle : Complex.arg (((-2 + I : ℂ) - 0) / ((-2 - I : ℂ) - 0)) ≤ π :=
    Complex.arg_le_pi _
  refine ⟨hind, hacute, ?_⟩
  linarith

/-- Counterexample for clockwise-oriented triangles (`main.tex:58-59,103-124`): for the
non-collinear clockwise triangle `(p, q, r) = (0, 1, -i)`, the signed determinant area is
`-1 / 2`, whereas the unsigned area is `1 / 2`, so
`signedTriangleArea 0 1 (-I) ≠ triangleArea 0 1 (-I)`. -/
theorem clockwise_signedArea_neg_counterexample :
    AffineIndependent ℝ ![(0 : ℂ), 1, -I] ∧
      signedTriangleArea 0 1 (-I) = -(1 / 2 : ℝ) ∧
      triangleArea 0 1 (-I) = 1 / 2 ∧
      signedTriangleArea 0 1 (-I) ≠ triangleArea 0 1 (-I) := by
  have hsigned : signedTriangleArea 0 (1 : ℂ) (-I) = -(1 / 2 : ℝ) := by
    rw [signedTriangleArea_eq_expand]
    norm_num
  have hind : AffineIndependent ℝ ![(0 : ℂ), 1, -I] := by
    rw [affineIndependent_iff_signedTriangleArea_ne_zero, hsigned]
    norm_num
  have harea : triangleArea 0 (1 : ℂ) (-I) = 1 / 2 := by
    rw [triangleArea_def, hsigned]
    norm_num
  refine ⟨hind, hsigned, harea, ?_⟩
  rw [hsigned, harea]
  norm_num

end Papers.arxiv_2510_15918
