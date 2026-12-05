module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Kettinger, Shahriyar Roshan-Zamir, "On
   the algebraic properties of the Böröczky configuration", arXiv:2510.17029,
   https://arxiv.org/abs/2510.17029. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2510.17029/README.md.
-/

public import PaperLib.AlgebraicGeometry.ProjectiveSpectrum.ZeroDimPoints
public import PaperLib.RingTheory.Ideal.Waldschmidt
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Shared Definitions for the Böröczky Configuration and the $D_6$ Action on $\mathbb{P}^2$

This module sets up the shared canonical carriers and core algebraic-geometric definitions for
`arXiv:2510.17029`:

* The homogeneous coordinate ring `CoordRing = MvPolynomial (Fin 3) ℂ` with standard grading
  `stdGrading = MvPolynomial.homogeneousSubmodule (Fin 3) ℂ`, variables `xPoly`, `yPoly`, `zPoly`,
  and projective plane `ProjPlane = Projectivization ℂ (Fin 3 → ℂ)`.
* The matrix representation `d6Mat : DihedralGroup 3 →* GL (Fin 3) ℂ` of $D_6$ (dihedral group of
  order $6$), sign character `d6Sign : DihedralGroup 3 →* ℤˣ`, induced linear action `d6VecEquiv`,
  projective action `d6ProjEquiv`, orbit set `d6ProjOrbit`, affine chart $U_2$ embedding
  `affineEmbed`, and contragredient polynomial action `d6PolyEquiv` on `CoordRing` (plus scoped
  `MulAction` / `MulSemiringAction` instances inside `namespace Papers.«arxiv-2510.17029»`).
* Reflection linear forms `reflLine0`, `reflLine1`, `reflLine2`, the skew-invariant cubic `pPoly`,
  invariant generators `uPoly`, `vPoly`, the invariant subalgebra `invariantSubalgebra`, its graded
  pieces `invariantGrade d`, and the alternating-sign skew-invariant predicate `IsSkewInvariant`.
* Weighted projective space `WeightedProjectiveSpace k a` (`Proj` of the weighted polynomial ring)
  and weights `weights123 = ![1, 2, 3]`.
* Projective vanishing (`vanishesAt`), homogeneous point ideals (`pointIdeal`), set ideals
  (`setIdeal`), and the planar Böröczky lines `boroczkyLine n j`, line product
  `boroczkyLineProduct n`, triple intersection points `boroczkyTriplePoints n`, and defining ideal
  `boroczkyIdeal n`.

## Main declarations

* `CoordRing`, `stdGrading`, `ProjPlane`, `xPoly`, `yPoly`, `zPoly`.
* `d6RotMat`, `d6ReflMat`, `d6Mat`, `d6Sign`, `d6VecEquiv`, `d6ProjEquiv`, `d6ProjOrbit`,
  `d6AffineEquiv`, `affineEmbed`, `affineChartU2`, `d6PolyEquiv`.
* `reflLine0`, `reflLine1`, `reflLine2`, `pPoly`, `uPoly`, `vPoly`, `invariantSubalgebra`,
  `invariantGrade`, `IsSkewInvariant`.
* `WeightedProjectiveSpace`, `weights123`.
* `vanishesAt`, `pointIdeal`, `setIdeal`, `circlePoint`, `boroczkyLineForm`, `boroczkyLine`,
  `boroczkyLineProduct`, `lineMultiplicity`, `boroczkyTriplePoints`, `boroczkyIdeal`.

## Source correspondence

Corresponds to the setup in `main.tex` (`arXiv:2510.17029`):
* Section 2 (`\label{sec: Action}`, lines 296–379): `d6Mat`, `affineEmbed`, `d6ProjEquiv`,
  `d6PolyEquiv`, `reflLine0`, `reflLine1`, `reflLine2`, `pPoly`, `uPoly`, `vPoly`,
  `invariantSubalgebra`, `IsSkewInvariant`, `WeightedProjectiveSpace`.
* Section 3 (`\label{sec: borocky construction}`, lines 417–427): `circlePoint`,
  `boroczkyLineForm`, `boroczkyLine`, `boroczkyTriplePoints`, `boroczkyIdeal`.
-/

public section

namespace Papers.arxiv_2510_17029

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

/-! ### 1. Coordinate ring, variables, and projective plane -/

/-- The homogeneous coordinate ring $\mathbb{C}[x, y, z]$ of $\mathbb{P}^2_{\mathbb{C}}$. -/
abbrev CoordRing : Type := MvPolynomial (Fin 3) ℂ

/-- The standard $\mathbb{N}$-grading on $\mathbb{C}[x, y, z]$. -/
abbrev stdGrading : ℕ → Submodule ℂ CoordRing :=
  MvPolynomial.homogeneousSubmodule (Fin 3) ℂ

/-- The complex projective plane $\mathbb{P}^2_{\mathbb{C}}$. -/
abbrev ProjPlane : Type := Projectivization ℂ (Fin 3 → ℂ)

/-- The homogeneous coordinate $x = X_0$ in $\mathbb{C}[x, y, z]$. -/
noncomputable def xPoly : CoordRing := MvPolynomial.X 0

/-- The homogeneous coordinate $y = X_1$ in $\mathbb{C}[x, y, z]$. -/
noncomputable def yPoly : CoordRing := MvPolynomial.X 1

/-- The homogeneous coordinate $z = X_2$ in $\mathbb{C}[x, y, z]$. -/
noncomputable def zPoly : CoordRing := MvPolynomial.X 2

lemma xPoly_def : xPoly = MvPolynomial.X 0 := by unfold xPoly; rfl
lemma yPoly_def : yPoly = MvPolynomial.X 1 := by unfold yPoly; rfl
lemma zPoly_def : zPoly = MvPolynomial.X 2 := by unfold zPoly; rfl

@[simp]
lemma eval_xPoly (v : Fin 3 → ℂ) : MvPolynomial.eval v xPoly = v 0 := by
  rw [xPoly_def, MvPolynomial.eval_X]

@[simp]
lemma eval_yPoly (v : Fin 3 → ℂ) : MvPolynomial.eval v yPoly = v 1 := by
  rw [yPoly_def, MvPolynomial.eval_X]

@[simp]
lemma eval_zPoly (v : Fin 3 → ℂ) : MvPolynomial.eval v zPoly = v 2 := by
  rw [zPoly_def, MvPolynomial.eval_X]

lemma isHomogeneous_xPoly : xPoly.IsHomogeneous 1 := by
  rw [xPoly_def]; exact MvPolynomial.isHomogeneous_X ℂ (0 : Fin 3)

lemma isHomogeneous_yPoly : yPoly.IsHomogeneous 1 := by
  rw [yPoly_def]; exact MvPolynomial.isHomogeneous_X ℂ (1 : Fin 3)

lemma isHomogeneous_zPoly : zPoly.IsHomogeneous 1 := by
  rw [zPoly_def]; exact MvPolynomial.isHomogeneous_X ℂ (2 : Fin 3)

/-! ### 2. Matrix representation and actions of $D_6$ -/

/-- The rotation matrix by $2\pi/3$ in the $(x, y)$-plane, fixing $z$. -/
noncomputable def d6RotMat : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -(1 / 2 : ℂ)
    | 0, 1 => -((Real.sqrt 3 : ℝ) : ℂ) / 2
    | 1, 0 => ((Real.sqrt 3 : ℝ) : ℂ) / 2
    | 1, 1 => -(1 / 2 : ℂ)
    | 2, 2 => 1
    | _, _ => 0

/-- The reflection matrix $(x, y, z) \mapsto (x, -y, z)$ across the $x$-axis. -/
noncomputable def d6ReflMat : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 1, 1 => -1
    | 2, 2 => 1
    | _, _ => 0

lemma d6RotMat_apply (i j : Fin 3) :
    d6RotMat i j =
      match i, j with
      | 0, 0 => -(1 / 2 : ℂ)
      | 0, 1 => -((Real.sqrt 3 : ℝ) : ℂ) / 2
      | 1, 0 => ((Real.sqrt 3 : ℝ) : ℂ) / 2
      | 1, 1 => -(1 / 2 : ℂ)
      | 2, 2 => 1
      | _, _ => 0 := by
  unfold d6RotMat; rfl

lemma d6ReflMat_apply (i j : Fin 3) :
    d6ReflMat i j =
      match i, j with
      | 0, 0 => 1
      | 1, 1 => -1
      | 2, 2 => 1
      | _, _ => 0 := by
  unfold d6ReflMat; rfl

private lemma sqrt3_sq_complex : (((Real.sqrt 3 : ℝ) : ℂ)) ^ 2 = 3 := by
  norm_cast
  exact Real.sq_sqrt (by norm_num)

/-- The algebraic matrix `d6RotMat` agrees with the trigonometric rotation by $2\pi/3$. -/
theorem d6RotMat_eq_trig :
    d6RotMat = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => (Real.cos (2 * Real.pi / 3) : ℂ)
      | 0, 1 => -(Real.sin (2 * Real.pi / 3) : ℂ)
      | 1, 0 => (Real.sin (2 * Real.pi / 3) : ℂ)
      | 1, 1 => (Real.cos (2 * Real.pi / 3) : ℂ)
      | 2, 2 => 1
      | _, _ => 0 := by
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    have h1 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [h1, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have h1 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [h1, Real.sin_pi_sub, Real.sin_pi_div_three]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [d6RotMat_apply, hcos, hsin, neg_div]

private lemma d6RotMat_sq_apply (i j : Fin 3) :
    (d6RotMat ^ 2) i j =
      match i, j with
      | 0, 0 => -(1 / 2 : ℂ)
      | 0, 1 => ((Real.sqrt 3 : ℝ) : ℂ) / 2
      | 1, 0 => -((Real.sqrt 3 : ℝ) : ℂ) / 2
      | 1, 1 => -(1 / 2 : ℂ)
      | 2, 2 => 1
      | _, _ => 0 := by
  have hsq : (((Real.sqrt 3 : ℝ) : ℂ)) ^ 2 = 3 := sqrt3_sq_complex
  have hf : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  rcases hf i with rfl | rfl | rfl <;> rcases hf j with rfl | rfl | rfl <;>
    simp only [pow_two, Matrix.mul_apply, Fin.sum_univ_three, d6RotMat_apply] <;>
    (first | ring1 | (ring_nf; rw [hsq]; norm_num))

private lemma d6RotMat_pow_three : d6RotMat ^ 3 = 1 := by
  have hsq : (((Real.sqrt 3 : ℝ) : ℂ)) ^ 2 = 3 := sqrt3_sq_complex
  have hf : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  ext i j
  have h3 : (d6RotMat ^ 3) i j = (d6RotMat ^ 2 * d6RotMat) i j := by rw [pow_succ]
  rw [h3, Matrix.mul_apply, Fin.sum_univ_three]
  rcases hf i with rfl | rfl | rfl <;> rcases hf j with rfl | rfl | rfl <;>
    simp only [d6RotMat_sq_apply, d6RotMat_apply, Matrix.one_apply, ite_true, ite_false,
      Fin.reduceEq] <;>
    (first | ring1 | (ring_nf; rw [hsq]; norm_num))

private lemma d6ReflMat_sq : d6ReflMat * d6ReflMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, d6ReflMat_apply]

private lemma d6ReflMat_mul_d6RotMat_mul_d6ReflMat :
    d6ReflMat * d6RotMat * d6ReflMat = d6RotMat ^ 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, d6RotMat_apply, d6ReflMat_apply,
      d6RotMat_sq_apply] <;> ring

private lemma d6RotMat_mul_d6ReflMat :
    d6RotMat * d6ReflMat = d6ReflMat * d6RotMat ^ 2 := by
  calc
    d6RotMat * d6ReflMat = 1 * (d6RotMat * d6ReflMat) := by simp
    _ = d6ReflMat * d6ReflMat * (d6RotMat * d6ReflMat) := by rw [d6ReflMat_sq]
    _ = d6ReflMat * (d6ReflMat * d6RotMat * d6ReflMat) := by simp [Matrix.mul_assoc]
    _ = d6ReflMat * d6RotMat ^ 2 := by rw [d6ReflMat_mul_d6RotMat_mul_d6ReflMat]

private lemma d6RotMat_pow_zmod_add (a b : ZMod 3) :
    d6RotMat ^ (a + b).val = d6RotMat ^ a.val * d6RotMat ^ b.val := by
  rw [← pow_add]
  have hmod : (a.val + b.val) % 3 = (a + b).val := by rw [ZMod.val_add]
  have hdiv : a.val + b.val = 3 * ((a.val + b.val) / 3) + (a.val + b.val) % 3 :=
    (Nat.div_add_mod _ _).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, d6RotMat_pow_three, one_pow, one_mul, hmod]

private lemma d6RotMat_pow_mul_d6ReflMat (a : ZMod 3) :
    d6RotMat ^ a.val * d6ReflMat = d6ReflMat * d6RotMat ^ (-a).val := by
  fin_cases a
  · change d6RotMat ^ (0 : ZMod 3).val * d6ReflMat = d6ReflMat * d6RotMat ^ (-(0 : ZMod 3)).val
    have h0 : (0 : ZMod 3).val = 0 := rfl
    simp [h0]
  · change d6RotMat ^ (1 : ZMod 3).val * d6ReflMat = d6ReflMat * d6RotMat ^ (-(1 : ZMod 3)).val
    have h1 : (1 : ZMod 3).val = 1 := rfl
    have hn1 : (-(1 : ZMod 3)).val = 2 := rfl
    rw [h1, hn1, pow_one]
    exact d6RotMat_mul_d6ReflMat
  · change d6RotMat ^ (2 : ZMod 3).val * d6ReflMat = d6ReflMat * d6RotMat ^ (-(2 : ZMod 3)).val
    have h2 : (2 : ZMod 3).val = 2 := rfl
    have hn2 : (-(2 : ZMod 3)).val = 1 := rfl
    rw [h2, hn2, pow_one]
    calc
      d6RotMat ^ 2 * d6ReflMat = d6RotMat * (d6RotMat * d6ReflMat) := by
        rw [pow_two, Matrix.mul_assoc]
      _ = d6RotMat * (d6ReflMat * d6RotMat ^ 2) := by rw [d6RotMat_mul_d6ReflMat]
      _ = (d6RotMat * d6ReflMat) * d6RotMat ^ 2 := by rw [Matrix.mul_assoc]
      _ = (d6ReflMat * d6RotMat ^ 2) * d6RotMat ^ 2 := by rw [d6RotMat_mul_d6ReflMat]
      _ = d6ReflMat * (d6RotMat ^ 3 * d6RotMat) := by
        simp only [Matrix.mul_assoc, pow_succ, pow_zero, one_mul]
      _ = d6ReflMat * d6RotMat := by rw [d6RotMat_pow_three, one_mul]

private noncomputable def d6RawMat : DihedralGroup 3 → Matrix (Fin 3) (Fin 3) ℂ
  | DihedralGroup.r i => d6RotMat ^ i.val
  | DihedralGroup.sr i => d6ReflMat * d6RotMat ^ i.val

private lemma d6RawMat_one : d6RawMat 1 = 1 := by
  change d6RawMat (DihedralGroup.r 0) = 1
  simp [d6RawMat]

private lemma d6RawMat_mul (g h : DihedralGroup 3) :
    d6RawMat (g * h) = d6RawMat g * d6RawMat h := by
  cases g with
  | r i =>
    cases h with
    | r j =>
      simp only [DihedralGroup.r_mul_r, d6RawMat]
      exact d6RotMat_pow_zmod_add i j
    | sr j =>
      simp only [DihedralGroup.r_mul_sr, d6RawMat]
      rw [← Matrix.mul_assoc, d6RotMat_pow_mul_d6ReflMat, Matrix.mul_assoc,
        ← d6RotMat_pow_zmod_add, sub_eq_neg_add]
  | sr i =>
    cases h with
    | r j =>
      simp only [DihedralGroup.sr_mul_r, d6RawMat]
      rw [Matrix.mul_assoc, ← d6RotMat_pow_zmod_add]
    | sr j =>
      simp only [DihedralGroup.sr_mul_sr, d6RawMat]
      calc
        d6RotMat ^ (j - i).val = d6RotMat ^ (-i + j).val := by rw [sub_eq_neg_add]
        _ = d6RotMat ^ (-i).val * d6RotMat ^ j.val := d6RotMat_pow_zmod_add (-i) j
        _ = (d6ReflMat * d6ReflMat) * d6RotMat ^ (-i).val * d6RotMat ^ j.val := by
          rw [d6ReflMat_sq, one_mul]
        _ = d6ReflMat * (d6ReflMat * d6RotMat ^ (-i).val) * d6RotMat ^ j.val := by
          simp [Matrix.mul_assoc]
        _ = d6ReflMat * (d6RotMat ^ i.val * d6ReflMat) * d6RotMat ^ j.val := by
          rw [d6RotMat_pow_mul_d6ReflMat]
        _ = d6ReflMat * d6RotMat ^ i.val * (d6ReflMat * d6RotMat ^ j.val) := by
          simp [Matrix.mul_assoc]

/-- The faithful 3-dimensional matrix representation of $D_6 = \mathrm{DihedralGroup}\ 3$ in
$\mathrm{GL}_3(\mathbb{C})$ fixing the third coordinate. -/
noncomputable def d6Mat : DihedralGroup 3 →* Matrix.GeneralLinearGroup (Fin 3) ℂ where
  toFun g :=
    { val := d6RawMat g
      inv := d6RawMat g⁻¹
      val_inv := by rw [← d6RawMat_mul, mul_inv_cancel, d6RawMat_one]
      inv_val := by rw [← d6RawMat_mul, inv_mul_cancel, d6RawMat_one] }
  map_one' := by
    ext i j
    change d6RawMat 1 i j = (1 : Matrix (Fin 3) (Fin 3) ℂ) i j
    rw [d6RawMat_one]
  map_mul' g h := by
    ext i j
    change d6RawMat (g * h) i j = (d6RawMat g * d6RawMat h) i j
    rw [d6RawMat_mul]

lemma d6Mat_r (i : ZMod 3) : (d6Mat (DihedralGroup.r i)).val = d6RotMat ^ i.val := by
  unfold d6Mat d6RawMat; rfl

lemma d6Mat_sr (i : ZMod 3) :
    (d6Mat (DihedralGroup.sr i)).val = d6ReflMat * d6RotMat ^ i.val := by
  unfold d6Mat d6RawMat; rfl

@[simp]
lemma d6Mat_r_one : (d6Mat (DihedralGroup.r 1)).val = d6RotMat := by
  rw [d6Mat_r]
  have h1 : (1 : ZMod 3).val = 1 := rfl
  rw [h1, pow_one]

@[simp]
lemma d6Mat_sr_zero : (d6Mat (DihedralGroup.sr 0)).val = d6ReflMat := by
  rw [d6Mat_sr]
  have h0 : (0 : ZMod 3).val = 0 := rfl
  rw [h0, pow_zero, Matrix.mul_one]

private lemma d6Mat_row2_col2 (m : DihedralGroup 3) :
    ((d6Mat m).val 2 0 = 0 ∧ (d6Mat m).val 2 1 = 0 ∧ (d6Mat m).val 2 2 = 1) ∧
      ((d6Mat m).val 0 2 = 0 ∧ (d6Mat m).val 1 2 = 0) := by
  have hv0 : (0 : ZMod 3).val = 0 := rfl
  have hv1 : (1 : ZMod 3).val = 1 := rfl
  have hv2 : (2 : ZMod 3).val = 2 := rfl
  have hz : ∀ i : ZMod 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  cases m with
  | r i =>
    rw [d6Mat_r]
    rcases hz i with rfl | rfl | rfl
    · simp [hv0]
    · simp [hv1, d6RotMat_apply]
    · simp [hv2, d6RotMat_sq_apply]
  | sr i =>
    rw [d6Mat_sr]
    rcases hz i with rfl | rfl | rfl
    · simp [hv0, d6ReflMat_apply]
    · simp [hv1, Matrix.mul_apply, Fin.sum_univ_three, d6ReflMat_apply, d6RotMat_apply]
    · simp [hv2, Matrix.mul_apply, Fin.sum_univ_three, d6ReflMat_apply, d6RotMat_sq_apply]

/-- The alternating sign character $\det : D_6 \to \{\pm 1\}$ sending rotations to $1$ and
reflections to $-1$. -/
def d6Sign : DihedralGroup 3 →* ℤˣ where
  toFun
    | DihedralGroup.r _ => 1
    | DihedralGroup.sr _ => -1
  map_one' := rfl
  map_mul' g h := by cases g <;> cases h <;> rfl

@[simp]
lemma d6Sign_r (i : ZMod 3) : d6Sign (DihedralGroup.r i) = 1 := by
  unfold d6Sign; rfl

@[simp]
lemma d6Sign_sr (i : ZMod 3) : d6Sign (DihedralGroup.sr i) = -1 := by
  unfold d6Sign; rfl

lemma d6RotMat_det : d6RotMat.det = 1 := by
  have hsq : (((Real.sqrt 3 : ℝ) : ℂ)) ^ 2 = 3 := sqrt3_sq_complex
  rw [Matrix.det_fin_three]
  simp only [d6RotMat_apply]
  ring_nf
  rw [hsq]
  norm_num

lemma d6ReflMat_det : d6ReflMat.det = -1 := by
  rw [Matrix.det_fin_three]
  simp [d6ReflMat_apply]

/-- The determinant of the matrix `d6Mat g` equals the sign character `d6Sign g`. -/
theorem d6Mat_det (g : DihedralGroup 3) :
    (d6Mat g).val.det = ((d6Sign g : ℤ) : ℂ) := by
  cases g with
  | r i =>
    rw [d6Mat_r, Matrix.det_pow, d6RotMat_det, one_pow, d6Sign_r]
    simp
  | sr i =>
    rw [d6Mat_sr, Matrix.det_mul, d6ReflMat_det, Matrix.det_pow, d6RotMat_det, one_pow,
      mul_one, d6Sign_sr]
    simp

/-- The linear action of $g \in D_6$ on $\mathbb{C}^3$. -/
noncomputable def d6VecEquiv (g : DihedralGroup 3) : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun v := (d6Mat g).val.mulVec v
  invFun v := (d6Mat g⁻¹).val.mulVec v
  map_add' _ _ := Matrix.mulVec_add _ _ _
  map_smul' _ _ := Matrix.mulVec_smul _ _ _
  left_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec]
    have h : (d6Mat g⁻¹).val * (d6Mat g).val = 1 := by
      rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
    rw [h, Matrix.one_mulVec]
  right_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec]
    have h : (d6Mat g).val * (d6Mat g⁻¹).val = 1 := by
      rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
    rw [h, Matrix.one_mulVec]

lemma d6VecEquiv_def (g : DihedralGroup 3) (v : Fin 3 → ℂ) :
    d6VecEquiv g v = (d6Mat g).val.mulVec v := by
  unfold d6VecEquiv; rfl

lemma d6VecEquiv_apply (g : DihedralGroup 3) (v : Fin 3 → ℂ) :
    d6VecEquiv g v = (d6Mat g).val.mulVec v := d6VecEquiv_def g v

@[simp]
lemma d6VecEquiv_one (v : Fin 3 → ℂ) : d6VecEquiv 1 v = v := by
  simp [d6VecEquiv_apply]

@[simp]
lemma d6VecEquiv_mul (g h : DihedralGroup 3) (v : Fin 3 → ℂ) :
    d6VecEquiv (g * h) v = d6VecEquiv g (d6VecEquiv h v) := by
  simp [d6VecEquiv_apply, Matrix.mulVec_mulVec]

@[simp]
lemma d6VecEquiv_symm (g : DihedralGroup 3) :
    (d6VecEquiv g).symm = d6VecEquiv g⁻¹ := by
  ext v i
  rfl

@[simp]
lemma d6VecEquiv_last (g : DihedralGroup 3) (v : Fin 3 → ℂ) :
    d6VecEquiv g v 2 = v 2 := by
  rcases (d6Mat_row2_col2 g).1 with ⟨h0, h1, h2⟩
  simp [d6VecEquiv_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h0, h1, h2]

/-- The induced action of $g \in D_6$ on $\mathbb{P}^2_{\mathbb{C}}$. -/
noncomputable def d6ProjEquiv (g : DihedralGroup 3) : ProjPlane ≃ ProjPlane where
  toFun := Projectivization.map (d6VecEquiv g).toLinearMap (d6VecEquiv g).injective
  invFun := Projectivization.map (d6VecEquiv g⁻¹).toLinearMap (d6VecEquiv g⁻¹).injective
  left_inv P := by
    induction P using Projectivization.ind with | h v hv =>
    simp [Projectivization.map_mk, ← d6VecEquiv_mul]
  right_inv P := by
    induction P using Projectivization.ind with | h v hv =>
    simp [Projectivization.map_mk, ← d6VecEquiv_mul]

lemma d6ProjEquiv_mk (g : DihedralGroup 3) (v : Fin 3 → ℂ) (hv : v ≠ 0) :
    d6ProjEquiv g (Projectivization.mk ℂ v hv) =
      Projectivization.mk ℂ (d6VecEquiv g v)
        (map_zero (d6VecEquiv g) ▸ (d6VecEquiv g).injective.ne hv) := by
  unfold d6ProjEquiv
  rfl

@[simp]
lemma d6ProjEquiv_one (P : ProjPlane) : d6ProjEquiv 1 P = P := by
  induction P using Projectivization.ind with | h v hv =>
  simp [d6ProjEquiv_mk]

@[simp]
lemma d6ProjEquiv_mul (g h : DihedralGroup 3) (P : ProjPlane) :
    d6ProjEquiv (g * h) P = d6ProjEquiv g (d6ProjEquiv h P) := by
  induction P using Projectivization.ind with | h v hv =>
  simp [d6ProjEquiv_mk]

@[simp]
lemma d6ProjEquiv_symm (g : DihedralGroup 3) :
    (d6ProjEquiv g).symm = d6ProjEquiv g⁻¹ := by
  ext P
  rfl

/-- Scoped `MulAction` of $D_6$ on $\mathbb{P}^2_{\mathbb{C}}$ induced by `d6ProjEquiv`. -/
noncomputable scoped instance instMulActionD6Proj : MulAction (DihedralGroup 3) ProjPlane where
  smul g P := d6ProjEquiv g P
  one_smul P := d6ProjEquiv_one P
  mul_smul g h P := d6ProjEquiv_mul g h P

lemma d6Proj_smul_eq (g : DihedralGroup 3) (P : ProjPlane) :
    g • P = d6ProjEquiv g P := rfl

/-- The $D_6$-orbit of a projective point $P \in \mathbb{P}^2_{\mathbb{C}}$. -/
noncomputable def d6ProjOrbit (P : ProjPlane) : Set ProjPlane :=
  Set.range fun g : DihedralGroup 3 ↦ d6ProjEquiv g P

lemma d6ProjOrbit_def (P : ProjPlane) :
    d6ProjOrbit P = Set.range fun g : DihedralGroup 3 ↦ d6ProjEquiv g P := by
  unfold d6ProjOrbit; rfl

@[simp]
lemma mem_d6ProjOrbit_iff {P Q : ProjPlane} :
    Q ∈ d6ProjOrbit P ↔ ∃ g : DihedralGroup 3, d6ProjEquiv g P = Q := by
  rw [d6ProjOrbit_def]; rfl

lemma d6ProjOrbit_eq_mulAction_orbit (P : ProjPlane) :
    d6ProjOrbit P = MulAction.orbit (DihedralGroup 3) P := by
  ext Q
  simp [MulAction.mem_orbit_iff, d6Proj_smul_eq]

/-- The embedding $(a, b) \mapsto [a : b : 1]$ of $\mathbb{A}^2_{\mathbb{C}}$ into
$\mathbb{P}^2_{\mathbb{C}}$ as the standard affine chart $U_2$. -/
noncomputable def affineEmbed (w : Fin 2 → ℂ) : ProjPlane :=
  Projectivization.mk ℂ ![w 0, w 1, 1] (by
    intro h
    have := congr_fun h 2
    simp at this)

lemma affineEmbed_def (w : Fin 2 → ℂ) :
    affineEmbed w = Projectivization.mk ℂ ![w 0, w 1, 1] (by
      intro h; have := congr_fun h 2; simp at this) := by
  unfold affineEmbed; rfl

/-- The standard affine chart $U_2 = \{[a : b : 1]\} \subseteq \mathbb{P}^2_{\mathbb{C}}$. -/
noncomputable def affineChartU2 : Set ProjPlane := Set.range affineEmbed

lemma affineChartU2_def : affineChartU2 = Set.range affineEmbed := by
  unfold affineChartU2; rfl

@[simp]
lemma mem_affineChartU2_iff {P : ProjPlane} :
    P ∈ affineChartU2 ↔ ∃ w : Fin 2 → ℂ, affineEmbed w = P := by
  rw [affineChartU2_def]; rfl

/-- A projective point lies in $U_2$ iff its third homogeneous coordinate is nonzero. -/
theorem mem_affineChartU2_mk_iff {v : Fin 3 → ℂ} (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ affineChartU2 ↔ v 2 ≠ 0 := by
  constructor
  · rintro ⟨w, hw⟩
    rw [affineEmbed_def, Projectivization.mk_eq_mk_iff'] at hw
    rcases hw with ⟨c, hc⟩
    have h2 : c * v 2 = 1 := by simpa using congr_fun hc 2
    intro hv2
    rw [hv2, mul_zero] at h2
    exact zero_ne_one h2
  · intro hv2
    refine ⟨![v 0 / v 2, v 1 / v 2], ?_⟩
    rw [affineEmbed_def, Projectivization.mk_eq_mk_iff']
    refine ⟨(v 2)⁻¹, ?_⟩
    ext i
    fin_cases i <;> simp [div_eq_inv_mul, hv2]

theorem affineEmbed_injective : Function.Injective affineEmbed := by
  intro w₁ w₂ h
  rw [affineEmbed_def, affineEmbed_def, Projectivization.mk_eq_mk_iff'] at h
  rcases h with ⟨c, hc⟩
  have hc1 : c = 1 := by simpa using congr_fun hc 2
  ext i
  fin_cases i
  · exact (by simpa [hc1] using congr_fun hc 0 : w₂ 0 = w₁ 0).symm
  · exact (by simpa [hc1] using congr_fun hc 1 : w₂ 1 = w₁ 1).symm

/-- The linear action of $D_6$ on $\mathbb{A}^2_{\mathbb{C}}$ via the top-left $2 \times 2$
block. -/
noncomputable def d6AffineEquiv (g : DihedralGroup 3) : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) where
  toFun w := fun i ↦ d6VecEquiv g ![w 0, w 1, 0] i.castSucc
  invFun w := fun i ↦ d6VecEquiv g⁻¹ ![w 0, w 1, 0] i.castSucc
  map_add' w₁ w₂ := by
    ext i
    have hvec : (![(w₁ + w₂) 0, (w₁ + w₂) 1, (0 : ℂ)]) = ![w₁ 0, w₁ 1, 0] + ![w₂ 0, w₂ 1, 0] := by
      ext j; fin_cases j <;> simp
    change d6VecEquiv g ![(w₁ + w₂) 0, (w₁ + w₂) 1, 0] i.castSucc =
      d6VecEquiv g ![w₁ 0, w₁ 1, 0] i.castSucc + d6VecEquiv g ![w₂ 0, w₂ 1, 0] i.castSucc
    rw [hvec, map_add, Pi.add_apply]
  map_smul' c w := by
    ext i
    have hvec : (![(c • w) 0, (c • w) 1, (0 : ℂ)]) = c • ![w 0, w 1, 0] := by
      ext j; fin_cases j <;> simp
    change d6VecEquiv g ![(c • w) 0, (c • w) 1, 0] i.castSucc =
      c * d6VecEquiv g ![w 0, w 1, 0] i.castSucc
    rw [hvec, map_smul, Pi.smul_apply, smul_eq_mul]
  left_inv w := by
    ext i
    have hvec : ![d6VecEquiv g ![w 0, w 1, 0] 0, d6VecEquiv g ![w 0, w 1, 0] 1, (0 : ℂ)] =
        d6VecEquiv g ![w 0, w 1, 0] := by
      ext j
      fin_cases j
      · rfl
      · rfl
      · simp
    change d6VecEquiv g⁻¹ ![d6VecEquiv g ![w 0, w 1, 0] 0,
      d6VecEquiv g ![w 0, w 1, 0] 1, 0] i.castSucc = w i
    rw [hvec, ← d6VecEquiv_mul, inv_mul_cancel, d6VecEquiv_one]
    fin_cases i <;> rfl
  right_inv w := by
    ext i
    have hvec : ![d6VecEquiv g⁻¹ ![w 0, w 1, 0] 0, d6VecEquiv g⁻¹ ![w 0, w 1, 0] 1, (0 : ℂ)] =
        d6VecEquiv g⁻¹ ![w 0, w 1, 0] := by
      ext j
      fin_cases j
      · rfl
      · rfl
      · simp
    change d6VecEquiv g ![d6VecEquiv g⁻¹ ![w 0, w 1, 0] 0,
      d6VecEquiv g⁻¹ ![w 0, w 1, 0] 1, 0] i.castSucc = w i
    rw [hvec, ← d6VecEquiv_mul, mul_inv_cancel, d6VecEquiv_one]
    fin_cases i <;> rfl

lemma d6AffineEquiv_apply (g : DihedralGroup 3) (w : Fin 2 → ℂ) (i : Fin 2) :
    d6AffineEquiv g w i = d6VecEquiv g ![w 0, w 1, 0] i.castSucc := by
  unfold d6AffineEquiv; rfl

lemma d6VecEquiv_affineVec (g : DihedralGroup 3) (w : Fin 2 → ℂ) :
    d6VecEquiv g ![w 0, w 1, 1] = ![d6AffineEquiv g w 0, d6AffineEquiv g w 1, 1] := by
  rcases (d6Mat_row2_col2 g).2 with ⟨h02, h12⟩
  ext j
  fin_cases j
  · simp [d6AffineEquiv_apply, d6VecEquiv_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, h02]
  · simp [d6AffineEquiv_apply, d6VecEquiv_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, h12]
  · simp

/-- The embedding `affineEmbed` is $D_6$-equivariant. -/
@[simp]
theorem d6ProjEquiv_affineEmbed (g : DihedralGroup 3) (w : Fin 2 → ℂ) :
    d6ProjEquiv g (affineEmbed w) = affineEmbed (d6AffineEquiv g w) := by
  rw [affineEmbed_def, d6ProjEquiv_mk, affineEmbed_def]
  congr 1
  exact d6VecEquiv_affineVec g w

theorem d6ProjEquiv_mem_affineChartU2_iff (g : DihedralGroup 3) {P : ProjPlane} :
    d6ProjEquiv g P ∈ affineChartU2 ↔ P ∈ affineChartU2 := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨d6AffineEquiv g⁻¹ w, ?_⟩
    have h1 := congr_arg (d6ProjEquiv g⁻¹) hw
    rw [d6ProjEquiv_affineEmbed, ← d6ProjEquiv_mul, inv_mul_cancel, d6ProjEquiv_one] at h1
    exact h1
  · rintro ⟨w, rfl⟩
    exact ⟨d6AffineEquiv g w, (d6ProjEquiv_affineEmbed g w).symm⟩

/-- The contragredient algebra homomorphism of `CoordRing` induced by $g \in D_6$:
$(g \cdot f)(v) = f(g^{-1} v)$. -/
private noncomputable def d6PolyHom (g : DihedralGroup 3) : CoordRing →ₐ[ℂ] CoordRing :=
  MvPolynomial.aeval fun i : Fin 3 ↦ ∑ j : Fin 3, MvPolynomial.C ((d6Mat g⁻¹).val i j) * X j

private lemma eval_d6PolyHom (g : DihedralGroup 3) (v : Fin 3 → ℂ) (f : CoordRing) :
    MvPolynomial.eval v (d6PolyHom g f) = MvPolynomial.eval (d6VecEquiv g⁻¹ v) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [d6PolyHom]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    simp [d6PolyHom, MvPolynomial.aeval_X, d6VecEquiv_apply, Matrix.mulVec, dotProduct]

private lemma d6PolyHom_one : d6PolyHom 1 = AlgHom.id ℂ CoordRing := by
  ext i
  simp [d6PolyHom, Matrix.one_apply]

private lemma d6PolyHom_mul (g h : DihedralGroup 3) :
    d6PolyHom (g * h) = (d6PolyHom g).comp (d6PolyHom h) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, d6PolyHom, MvPolynomial.aeval_X, map_sum, map_mul,
    MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  have hmul :
      ∑ x : Fin 3, MvPolynomial.C ((d6Mat h⁻¹).val i x) *
        ∑ j : Fin 3, MvPolynomial.C ((d6Mat g⁻¹).val x j) * X j =
      ∑ j : Fin 3, (∑ x : Fin 3, MvPolynomial.C ((d6Mat h⁻¹).val i x) *
        MvPolynomial.C ((d6Mat g⁻¹).val x j)) * X j := by
    simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  rw [hmul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  have hentry : (d6Mat (g * h)⁻¹).val i j =
      ∑ x : Fin 3, (d6Mat h⁻¹).val i x * (d6Mat g⁻¹).val x j := by
    rw [mul_inv_rev, map_mul, Units.val_mul, Matrix.mul_apply]
  rw [hentry, map_sum]
  exact Finset.sum_congr rfl fun x _ ↦ map_mul _ _ _

/-- The contragredient algebra equivalence `d6PolyEquiv g : CoordRing ≃ₐ[ℂ] CoordRing` giving the
action of $g \in D_6$ on $\mathbb{C}[x, y, z]$. -/
noncomputable def d6PolyEquiv (g : DihedralGroup 3) : CoordRing ≃ₐ[ℂ] CoordRing :=
  AlgEquiv.ofAlgHom (d6PolyHom g) (d6PolyHom g⁻¹)
    (by rw [← d6PolyHom_mul, mul_inv_cancel, d6PolyHom_one])
    (by rw [← d6PolyHom_mul, inv_mul_cancel, d6PolyHom_one])

lemma d6PolyEquiv_apply_X (g : DihedralGroup 3) (i : Fin 3) :
    d6PolyEquiv g (MvPolynomial.X i) =
      ∑ j : Fin 3, MvPolynomial.C ((d6Mat g⁻¹).val i j) * MvPolynomial.X j := by
  unfold d6PolyEquiv d6PolyHom
  simp

@[simp]
lemma eval_d6PolyEquiv (g : DihedralGroup 3) (v : Fin 3 → ℂ) (f : CoordRing) :
    MvPolynomial.eval v (d6PolyEquiv g f) = MvPolynomial.eval (d6VecEquiv g⁻¹ v) f := by
  unfold d6PolyEquiv
  exact eval_d6PolyHom g v f

@[simp]
lemma d6PolyEquiv_one (f : CoordRing) : d6PolyEquiv 1 f = f := by
  change d6PolyHom 1 f = f
  rw [d6PolyHom_one]
  rfl

@[simp]
lemma d6PolyEquiv_mul (g h : DihedralGroup 3) (f : CoordRing) :
    d6PolyEquiv (g * h) f = d6PolyEquiv g (d6PolyEquiv h f) := by
  change d6PolyHom (g * h) f = d6PolyHom g (d6PolyHom h f)
  rw [d6PolyHom_mul]
  rfl

@[simp]
lemma d6PolyEquiv_symm (g : DihedralGroup 3) :
    (d6PolyEquiv g).symm = d6PolyEquiv g⁻¹ := by
  ext f
  rfl

/-- Scoped `MulSemiringAction` of $D_6$ on $\mathbb{C}[x, y, z]$ induced by `d6PolyEquiv`. -/
noncomputable scoped instance instMulSemiringActionD6Poly :
    MulSemiringAction (DihedralGroup 3) CoordRing where
  smul g f := d6PolyEquiv g f
  one_smul f := d6PolyEquiv_one f
  mul_smul g h f := d6PolyEquiv_mul g h f
  smul_zero g := map_zero (d6PolyEquiv g)
  smul_add g f₁ f₂ := map_add (d6PolyEquiv g) f₁ f₂
  smul_one g := map_one (d6PolyEquiv g)
  smul_mul g f₁ f₂ := map_mul (d6PolyEquiv g) f₁ f₂

lemma d6Poly_smul_eq (g : DihedralGroup 3) (f : CoordRing) :
    g • f = d6PolyEquiv g f := rfl

/-- The action of $D_6$ preserves homogeneous polynomials of every degree $d$. -/
theorem isHomogeneous_d6PolyEquiv (g : DihedralGroup 3) {d : ℕ} {f : CoordRing}
    (hf : f.IsHomogeneous d) : (d6PolyEquiv g f).IsHomogeneous d := by
  have hX : ∀ i : Fin 3, (d6PolyEquiv g (MvPolynomial.X i)).IsHomogeneous 1 := by
    intro i
    rw [d6PolyEquiv_apply_X]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ ?_
    simpa using (MvPolynomial.isHomogeneous_C (Fin 3) ((d6Mat g⁻¹).val i j)).mul
      (MvPolynomial.isHomogeneous_X ℂ j)
  rw [f.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
  have hmd : ∑ i ∈ m.support, m i = d := by
    have h1 := hf (MvPolynomial.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h1
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
  have hC : d6PolyEquiv g (MvPolynomial.C (f.coeff m)) = MvPolynomial.C (f.coeff m) := by
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
  rw [hC]
  have hprod : (∏ i ∈ m.support, (d6PolyEquiv g (MvPolynomial.X i)) ^ m i).IsHomogeneous d := by
    rw [← hmd]
    have hmul : ∀ i ∈ m.support, ((d6PolyEquiv g (MvPolynomial.X i)) ^ m i).IsHomogeneous
        (1 * m i) := fun i _ ↦ (hX i).pow (m i)
    simpa [one_mul] using MvPolynomial.IsHomogeneous.prod m.support
      (fun i ↦ (d6PolyEquiv g (MvPolynomial.X i)) ^ m i) (fun i ↦ 1 * m i) hmul
  simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (f.coeff m)).mul hprod

@[simp]
lemma d6PolyEquiv_zPoly (g : DihedralGroup 3) : d6PolyEquiv g zPoly = zPoly := by
  rw [zPoly_def, d6PolyEquiv_apply_X]
  rcases (d6Mat_row2_col2 g⁻¹).1 with ⟨h0, h1, h2⟩
  rw [Fin.sum_univ_three, h0, h1, h2]
  simp

@[simp]
lemma d6PolyEquiv_sr_zero_xPoly : d6PolyEquiv (DihedralGroup.sr 0) xPoly = xPoly := by
  have hinv : (DihedralGroup.sr (0 : ZMod 3))⁻¹ = DihedralGroup.sr 0 := by decide
  rw [xPoly_def, d6PolyEquiv_apply_X, hinv, d6Mat_sr_zero, Fin.sum_univ_three]
  simp [d6ReflMat_apply]

@[simp]
lemma d6PolyEquiv_sr_zero_yPoly : d6PolyEquiv (DihedralGroup.sr 0) yPoly = -yPoly := by
  have hinv : (DihedralGroup.sr (0 : ZMod 3))⁻¹ = DihedralGroup.sr 0 := by decide
  rw [yPoly_def, d6PolyEquiv_apply_X, hinv, d6Mat_sr_zero, Fin.sum_univ_three]
  simp [d6ReflMat_apply]

lemma d6PolyEquiv_r_one_xPoly :
    d6PolyEquiv (DihedralGroup.r 1) xPoly =
      MvPolynomial.C (-(1 / 2 : ℂ)) * xPoly +
        MvPolynomial.C (((Real.sqrt 3 : ℝ) : ℂ) / 2) * yPoly := by
  have hinv : (DihedralGroup.r (1 : ZMod 3))⁻¹ = DihedralGroup.r 2 := by decide
  have hv2 : (2 : ZMod 3).val = 2 := rfl
  rw [xPoly_def, yPoly_def, d6PolyEquiv_apply_X, hinv, d6Mat_r, hv2, Fin.sum_univ_three]
  simp [d6RotMat_sq_apply]

lemma d6PolyEquiv_r_one_yPoly :
    d6PolyEquiv (DihedralGroup.r 1) yPoly =
      MvPolynomial.C (-((Real.sqrt 3 : ℝ) : ℂ) / 2) * xPoly +
        MvPolynomial.C (-(1 / 2 : ℂ)) * yPoly := by
  have hinv : (DihedralGroup.r (1 : ZMod 3))⁻¹ = DihedralGroup.r 2 := by decide
  have hv2 : (2 : ZMod 3).val = 2 := rfl
  rw [xPoly_def, yPoly_def, d6PolyEquiv_apply_X, hinv, d6Mat_r, hv2, Fin.sum_univ_three]
  simp [d6RotMat_sq_apply]

/-! ### 3. Reflection lines, fundamental invariants, and skew-invariants -/

/-- The reflection line $l_0 = y$. -/
noncomputable def reflLine0 : CoordRing := yPoly

/-- The reflection line $l_1 = y - \sqrt{3} x$. -/
noncomputable def reflLine1 : CoordRing := yPoly - MvPolynomial.C ((Real.sqrt 3 : ℝ) : ℂ) * xPoly

/-- The reflection line $l_2 = y + \sqrt{3} x$. -/
noncomputable def reflLine2 : CoordRing := yPoly + MvPolynomial.C ((Real.sqrt 3 : ℝ) : ℂ) * xPoly

/-- The skew-invariant cubic $p = y(y - \sqrt{3}x)(y + \sqrt{3}x) = y^3 - 3 x^2 y$. -/
noncomputable def pPoly : CoordRing := reflLine0 * reflLine1 * reflLine2

/-- The quadratic invariant $u = x^2 + y^2$. -/
noncomputable def uPoly : CoordRing := xPoly ^ 2 + yPoly ^ 2

/-- The cubic invariant $v = x(x - \sqrt{3}y)(x + \sqrt{3}y) = x^3 - 3 x y^2$. -/
noncomputable def vPoly : CoordRing :=
  xPoly * (xPoly - MvPolynomial.C ((Real.sqrt 3 : ℝ) : ℂ) * yPoly) *
    (xPoly + MvPolynomial.C ((Real.sqrt 3 : ℝ) : ℂ) * yPoly)

lemma reflLine0_def : reflLine0 = yPoly := by unfold reflLine0; rfl
lemma reflLine1_def : reflLine1 = yPoly - MvPolynomial.C ((Real.sqrt 3 : ℝ) : ℂ) * xPoly := by
  unfold reflLine1; rfl
lemma reflLine2_def : reflLine2 = yPoly + MvPolynomial.C ((Real.sqrt 3 : ℝ) : ℂ) * xPoly := by
  unfold reflLine2; rfl
lemma pPoly_def : pPoly = reflLine0 * reflLine1 * reflLine2 := by unfold pPoly; rfl
lemma uPoly_def : uPoly = xPoly ^ 2 + yPoly ^ 2 := by unfold uPoly; rfl
lemma vPoly_def : vPoly =
    xPoly * (xPoly - MvPolynomial.C ((Real.sqrt 3 : ℝ) : ℂ) * yPoly) *
      (xPoly + MvPolynomial.C ((Real.sqrt 3 : ℝ) : ℂ) * yPoly) := by
  unfold vPoly; rfl

theorem pPoly_eq : pPoly = yPoly ^ 3 - MvPolynomial.C 3 * xPoly ^ 2 * yPoly := by
  have h3 : (MvPolynomial.C ((Real.sqrt 3 : ℝ) : ℂ) : CoordRing) ^ 2 = MvPolynomial.C 3 := by
    rw [← map_pow, sqrt3_sq_complex]
  rw [pPoly_def, reflLine0_def, reflLine1_def, reflLine2_def]
  calc
    yPoly * (yPoly - MvPolynomial.C ((Real.sqrt 3 : ℝ) : ℂ) * xPoly) *
        (yPoly + MvPolynomial.C ((Real.sqrt 3 : ℝ) : ℂ) * xPoly)
      = yPoly ^ 3 - (MvPolynomial.C ((Real.sqrt 3 : ℝ) : ℂ)) ^ 2 * xPoly ^ 2 * yPoly := by ring
    _ = yPoly ^ 3 - MvPolynomial.C 3 * xPoly ^ 2 * yPoly := by rw [h3]

theorem vPoly_eq : vPoly = xPoly ^ 3 - MvPolynomial.C 3 * xPoly * yPoly ^ 2 := by
  have h3 : (MvPolynomial.C ((Real.sqrt 3 : ℝ) : ℂ) : CoordRing) ^ 2 = MvPolynomial.C 3 := by
    rw [← map_pow, sqrt3_sq_complex]
  rw [vPoly_def]
  calc
    xPoly * (xPoly - MvPolynomial.C ((Real.sqrt 3 : ℝ) : ℂ) * yPoly) *
        (xPoly + MvPolynomial.C ((Real.sqrt 3 : ℝ) : ℂ) * yPoly)
      = xPoly ^ 3 - (MvPolynomial.C ((Real.sqrt 3 : ℝ) : ℂ)) ^ 2 * xPoly * yPoly ^ 2 := by ring
    _ = xPoly ^ 3 - MvPolynomial.C 3 * xPoly * yPoly ^ 2 := by rw [h3]

@[simp]
lemma eval_pPoly (v : Fin 3 → ℂ) :
    MvPolynomial.eval v pPoly = v 1 ^ 3 - 3 * v 0 ^ 2 * v 1 := by
  simp [pPoly_eq]

@[simp]
lemma eval_uPoly (v : Fin 3 → ℂ) :
    MvPolynomial.eval v uPoly = v 0 ^ 2 + v 1 ^ 2 := by
  simp [uPoly_def]

@[simp]
lemma eval_vPoly (v : Fin 3 → ℂ) :
    MvPolynomial.eval v vPoly = v 0 ^ 3 - 3 * v 0 * v 1 ^ 2 := by
  simp [vPoly_eq]

lemma isHomogeneous_pPoly : pPoly.IsHomogeneous 3 := by
  rw [pPoly_eq]
  have h1 : (yPoly ^ 3).IsHomogeneous 3 := by simpa using isHomogeneous_yPoly.pow 3
  have h2 : (MvPolynomial.C 3 * xPoly ^ 2 * yPoly).IsHomogeneous 3 := by
    have hx2 : (xPoly ^ 2).IsHomogeneous 2 := by simpa using isHomogeneous_xPoly.pow 2
    have hcx2 : (MvPolynomial.C 3 * xPoly ^ 2).IsHomogeneous 2 := by
      simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (3 : ℂ)).mul hx2
    exact hcx2.mul isHomogeneous_yPoly
  exact h1.sub h2

lemma isHomogeneous_uPoly : uPoly.IsHomogeneous 2 := by
  rw [uPoly_def]
  exact (by simpa using isHomogeneous_xPoly.pow 2 : (xPoly ^ 2).IsHomogeneous 2).add
    (by simpa using isHomogeneous_yPoly.pow 2 : (yPoly ^ 2).IsHomogeneous 2)

lemma isHomogeneous_vPoly : vPoly.IsHomogeneous 3 := by
  rw [vPoly_eq]
  have h1 : (xPoly ^ 3).IsHomogeneous 3 := by simpa using isHomogeneous_xPoly.pow 3
  have h2 : (MvPolynomial.C 3 * xPoly * yPoly ^ 2).IsHomogeneous 3 := by
    have hcx : (MvPolynomial.C 3 * xPoly).IsHomogeneous 1 := by
      simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (3 : ℂ)).mul isHomogeneous_xPoly
    have hy2 : (yPoly ^ 2).IsHomogeneous 2 := by simpa using isHomogeneous_yPoly.pow 2
    exact hcx.mul hy2
  exact h1.sub h2

lemma pPoly_ne_zero : pPoly ≠ 0 := by
  intro h
  have := congr_arg (MvPolynomial.eval ![0, 1, 0]) h
  simp at this

/-- The ring of $D_6$-invariants $S = R^{D_6} \subseteq \mathbb{C}[x, y, z]$. -/
noncomputable def invariantSubalgebra : Subalgebra ℂ CoordRing where
  carrier := {f | ∀ g : DihedralGroup 3, d6PolyEquiv g f = f}
  mul_mem' hf hg k := by simp [hf k, hg k]
  one_mem' _ := map_one _
  add_mem' hf hg k := by simp [hf k, hg k]
  zero_mem' _ := map_zero _
  algebraMap_mem' c k := AlgEquiv.commutes (d6PolyEquiv k) c

@[simp]
lemma mem_invariantSubalgebra_iff {f : CoordRing} :
    f ∈ invariantSubalgebra ↔ ∀ g : DihedralGroup 3, d6PolyEquiv g f = f := by
  unfold invariantSubalgebra; rfl

/-- The degree-$d$ graded component $S_d = S \cap R_d$ of the invariant ring $S$. -/
noncomputable def invariantGrade (d : ℕ) : Submodule ℂ CoordRing :=
  invariantSubalgebra.toSubmodule ⊓ stdGrading d

@[simp]
lemma mem_invariantGrade_iff {d : ℕ} {f : CoordRing} :
    f ∈ invariantGrade d ↔ f ∈ invariantSubalgebra ∧ f.IsHomogeneous d := by
  unfold invariantGrade; rfl

/-- An element $f \in \mathbb{C}[x, y, z]$ is skew-invariant under $D_6$ if it transforms by the
alternating sign character: $g \cdot f = \det(g) f$ for all $g \in D_6$. -/
def IsSkewInvariant (f : CoordRing) : Prop :=
  ∀ g : DihedralGroup 3, d6PolyEquiv g f = ((d6Sign g : ℤ) : ℂ) • f

lemma isSkewInvariant_def (f : CoordRing) :
    IsSkewInvariant f = ∀ g : DihedralGroup 3, d6PolyEquiv g f = ((d6Sign g : ℤ) : ℂ) • f := by
  unfold IsSkewInvariant; rfl

lemma isSkewInvariant_iff {f : CoordRing} :
    IsSkewInvariant f ↔ ∀ g : DihedralGroup 3, d6PolyEquiv g f = ((d6Sign g : ℤ) : ℂ) • f := by
  rw [isSkewInvariant_def]

/-! ### 4. Weighted projective space -/

/-- The weighted projective space $\mathbb{P}(a_0, \dots, a_n) = \mathrm{Proj}(k[x_0, \dots, x_n])$
with grading $\deg(x_i) = a_i$. -/
noncomputable def WeightedProjectiveSpace (k : Type u) [CommRing k] {n : ℕ}
    (a : Fin (n + 1) → ℕ) : AlgebraicGeometry.Scheme.{u} :=
  @AlgebraicGeometry.Proj (MvPolynomial (Fin (n + 1)) k) _ _ _ _
    (MvPolynomial.weightedHomogeneousSubmodule k a) (MvPolynomial.weightedGradedAlgebra k a)

lemma weightedProjectiveSpace_def (k : Type u) [CommRing k] {n : ℕ} (a : Fin (n + 1) → ℕ) :
    WeightedProjectiveSpace k a =
      @AlgebraicGeometry.Proj (MvPolynomial (Fin (n + 1)) k) _ _ _ _
        (MvPolynomial.weightedHomogeneousSubmodule k a)
        (MvPolynomial.weightedGradedAlgebra k a) := by
  unfold WeightedProjectiveSpace; rfl

/-- The weight vector $(1, 2, 3)$ for $\mathbb{P}(1, 2, 3)$. -/
def weights123 : Fin 3 → ℕ := ![1, 2, 3]

@[simp] lemma weights123_zero : weights123 0 = 1 := by unfold weights123; rfl
@[simp] lemma weights123_one : weights123 1 = 2 := by unfold weights123; rfl
@[simp] lemma weights123_two : weights123 2 = 3 := by unfold weights123; rfl

/-! ### 5. Projective vanishing, point ideals, and the Böröczky configuration -/

/-- A polynomial $f \in \mathbb{C}[x, y, z]$ vanishes at a projective point $P \in \mathbb{P}^2$
if every homogeneous component of $f$ vanishes on a representative of $P$. -/
def vanishesAt (P : ProjPlane) (f : CoordRing) : Prop :=
  f ∈ MvPolynomial.homogEvalIdeal P.rep

lemma vanishesAt_def (P : ProjPlane) (f : CoordRing) :
    vanishesAt P f = (f ∈ MvPolynomial.homogEvalIdeal P.rep) := by
  unfold vanishesAt; rfl

/-- The homogeneous defining prime ideal of a projective point $P \in \mathbb{P}^2$. -/
noncomputable def pointIdeal (P : ProjPlane) : Ideal CoordRing :=
  (MvPolynomial.homogEvalIdeal P.rep).toIdeal

lemma pointIdeal_def (P : ProjPlane) :
    pointIdeal P = (MvPolynomial.homogEvalIdeal P.rep).toIdeal := by
  unfold pointIdeal; rfl

@[simp]
lemma mem_pointIdeal_iff (P : ProjPlane) (f : CoordRing) :
    f ∈ pointIdeal P ↔ vanishesAt P f := by
  rw [pointIdeal_def, vanishesAt_def]
  rfl

theorem pointIdeal_mk (v : Fin 3 → ℂ) (hv : v ≠ 0) :
    pointIdeal (Projectivization.mk ℂ v hv) = (MvPolynomial.homogEvalIdeal v).toIdeal := by
  have hrep := Projectivization.mk_rep (Projectivization.mk ℂ v hv)
  rw [Projectivization.mk_eq_mk_iff'] at hrep
  rcases hrep with ⟨c, hc⟩
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hc
    exact (Projectivization.mk ℂ v hv).rep_ne_zero hc.symm
  rw [pointIdeal_def, ← hc, MvPolynomial.homogEvalIdeal_smul v hc0]

theorem vanishesAt_mk_iff (v : Fin 3 → ℂ) (hv : v ≠ 0) (f : CoordRing) :
    vanishesAt (Projectivization.mk ℂ v hv) f ↔ f ∈ MvPolynomial.homogEvalIdeal v := by
  rw [← mem_pointIdeal_iff, pointIdeal_mk]
  rfl

theorem vanishesAt_mk_iff_of_isHomogeneous (v : Fin 3 → ℂ) (hv : v ≠ 0) {d : ℕ} {f : CoordRing}
    (hf : f.IsHomogeneous d) :
    vanishesAt (Projectivization.mk ℂ v hv) f ↔ MvPolynomial.eval v f = 0 := by
  rw [vanishesAt_mk_iff, MvPolynomial.mem_homogEvalIdeal_iff_of_isHomogeneous v hf]

theorem vanishesAt_d6ProjEquiv_iff (g : DihedralGroup 3) (P : ProjPlane) {d : ℕ} {f : CoordRing}
    (hf : f.IsHomogeneous d) :
    vanishesAt (d6ProjEquiv g P) f ↔ vanishesAt P (d6PolyEquiv g⁻¹ f) := by
  induction P using Projectivization.ind with | h v hv =>
  rw [d6ProjEquiv_mk, vanishesAt_mk_iff_of_isHomogeneous _ _ hf,
    vanishesAt_mk_iff_of_isHomogeneous _ _ (isHomogeneous_d6PolyEquiv g⁻¹ hf),
    eval_d6PolyEquiv, inv_inv]

/-- The homogeneous defining ideal $I(S) = \bigcap_{P \in S} \mathfrak{p}_P$ of a set of points
$S \subseteq \mathbb{P}^2_{\mathbb{C}}$. -/
noncomputable def setIdeal (S : Set ProjPlane) : Ideal CoordRing :=
  ⨅ P ∈ S, pointIdeal P

lemma setIdeal_def (S : Set ProjPlane) :
    setIdeal S = ⨅ P ∈ S, pointIdeal P := by
  unfold setIdeal; rfl

@[simp]
lemma mem_setIdeal_iff (S : Set ProjPlane) (f : CoordRing) :
    f ∈ setIdeal S ↔ ∀ P ∈ S, vanishesAt P f := by
  simp [setIdeal_def]

theorem isHomogeneous_setIdeal (S : Set ProjPlane) :
    (setIdeal S).IsHomogeneous stdGrading := by
  rw [setIdeal_def]
  intro d f hf
  simp only [Ideal.mem_iInf] at hf ⊢
  intro P hP
  exact (MvPolynomial.homogEvalIdeal P.rep).isHomogeneous d (hf P hP)

/-- The point $P_\alpha = (\cos \alpha, \sin \alpha)$ on the unit circle in $\mathbb{R}^2$. -/
noncomputable def circlePoint (α : ℝ) : Fin 2 → ℝ :=
  ![Real.cos α, Real.sin α]

lemma circlePoint_def (α : ℝ) : circlePoint α = ![Real.cos α, Real.sin α] := by
  unfold circlePoint; rfl

@[simp] lemma circlePoint_zero (α : ℝ) : circlePoint α 0 = Real.cos α := by
  rw [circlePoint_def]; rfl
@[simp] lemma circlePoint_one (α : ℝ) : circlePoint α 1 = Real.sin α := by
  rw [circlePoint_def]; rfl

/-- The defining linear form $\sin(\alpha/2) x + \cos(\alpha/2) y - \sin(3\alpha/2) z$ of the
Böröczky line $L_\alpha$ joining $P_\alpha$ and $P_{\pi - 2\alpha}$ (or tangent to the unit
circle when $\alpha \equiv \pi - 2\alpha \pmod{2\pi}$). -/
noncomputable def boroczkyLineForm (α : ℝ) : CoordRing :=
  MvPolynomial.C (Real.sin (α / 2) : ℂ) * xPoly +
    MvPolynomial.C (Real.cos (α / 2) : ℂ) * yPoly -
    MvPolynomial.C (Real.sin (3 * α / 2) : ℂ) * zPoly

lemma boroczkyLineForm_def (α : ℝ) :
    boroczkyLineForm α =
      MvPolynomial.C (Real.sin (α / 2) : ℂ) * xPoly +
        MvPolynomial.C (Real.cos (α / 2) : ℂ) * yPoly -
        MvPolynomial.C (Real.sin (3 * α / 2) : ℂ) * zPoly := by
  unfold boroczkyLineForm; rfl

@[simp]
lemma eval_boroczkyLineForm (α : ℝ) (v : Fin 3 → ℂ) :
    MvPolynomial.eval v (boroczkyLineForm α) =
      (Real.sin (α / 2) : ℂ) * v 0 + (Real.cos (α / 2) : ℂ) * v 1 -
        (Real.sin (3 * α / 2) : ℂ) * v 2 := by
  simp [boroczkyLineForm_def]

lemma isHomogeneous_boroczkyLineForm (α : ℝ) : (boroczkyLineForm α).IsHomogeneous 1 := by
  rw [boroczkyLineForm_def]
  have h1 : (MvPolynomial.C (Real.sin (α / 2) : ℂ) * xPoly).IsHomogeneous 1 := by
    simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (Real.sin (α / 2) : ℂ)).mul
      isHomogeneous_xPoly
  have h2 : (MvPolynomial.C (Real.cos (α / 2) : ℂ) * yPoly).IsHomogeneous 1 := by
    simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (Real.cos (α / 2) : ℂ)).mul
      isHomogeneous_yPoly
  have h3 : (MvPolynomial.C (Real.sin (3 * α / 2) : ℂ) * zPoly).IsHomogeneous 1 := by
    simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (Real.sin (3 * α / 2) : ℂ)).mul
      isHomogeneous_zPoly
  exact (h1.add h2).sub h3

lemma boroczkyLineForm_ne_zero (α : ℝ) : boroczkyLineForm α ≠ 0 := by
  intro h
  have h0 := congr_arg (MvPolynomial.eval ![1, 0, 0]) h
  have h1 := congr_arg (MvPolynomial.eval ![0, 1, 0]) h
  simp only [eval_boroczkyLineForm, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_one, mul_zero, add_zero, zero_add, sub_zero, map_zero] at h0 h1
  have hs : Real.sin (α / 2) = 0 := Complex.ofReal_eq_zero.mp h0
  have hc : Real.cos (α / 2) = 0 := Complex.ofReal_eq_zero.mp h1
  have hsc := Real.sin_sq_add_cos_sq (α / 2)
  rw [hs, hc] at hsc
  norm_num at hsc

/-- The $j$-th line $L_j = L_{2\pi j / n}$ of the planar Böröczky configuration $\mathcal{L}_n$. -/
noncomputable def boroczkyLine (n : ℕ) (j : Fin n) : CoordRing :=
  boroczkyLineForm (2 * Real.pi * (j : ℝ) / (n : ℝ))

lemma boroczkyLine_def (n : ℕ) (j : Fin n) :
    boroczkyLine n j = boroczkyLineForm (2 * Real.pi * (j : ℝ) / (n : ℝ)) := by
  unfold boroczkyLine; rfl

lemma isHomogeneous_boroczkyLine (n : ℕ) (j : Fin n) : (boroczkyLine n j).IsHomogeneous 1 := by
  rw [boroczkyLine_def]; exact isHomogeneous_boroczkyLineForm _

lemma boroczkyLine_ne_zero (n : ℕ) (j : Fin n) : boroczkyLine n j ≠ 0 := by
  rw [boroczkyLine_def]; exact boroczkyLineForm_ne_zero _

/-- The product $\prod_{j = 0}^{n - 1} L_j$ of all $n$ lines in the Böröczky configuration
$\mathcal{L}_n$. -/
noncomputable def boroczkyLineProduct (n : ℕ) : CoordRing :=
  ∏ j : Fin n, boroczkyLine n j

lemma boroczkyLineProduct_def (n : ℕ) :
    boroczkyLineProduct n = ∏ j : Fin n, boroczkyLine n j := by
  unfold boroczkyLineProduct; rfl

lemma isHomogeneous_boroczkyLineProduct (n : ℕ) : (boroczkyLineProduct n).IsHomogeneous n := by
  rw [boroczkyLineProduct_def]
  simpa using MvPolynomial.IsHomogeneous.prod Finset.univ (fun j : Fin n ↦ boroczkyLine n j)
    (fun _ ↦ 1) (fun j _ ↦ isHomogeneous_boroczkyLine n j)

lemma boroczkyLineProduct_ne_zero (n : ℕ) : boroczkyLineProduct n ≠ 0 := by
  rw [boroczkyLineProduct_def]
  exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ boroczkyLine_ne_zero n j

/-- The number of lines of $\mathcal{L}_n$ passing through a projective point
$P \in \mathbb{P}^2_{\mathbb{C}}$. -/
noncomputable def lineMultiplicity (n : ℕ) (P : ProjPlane) : ℕ :=
  Set.ncard {j : Fin n | vanishesAt P (boroczkyLine n j)}

lemma lineMultiplicity_def (n : ℕ) (P : ProjPlane) :
    lineMultiplicity n P = Set.ncard {j : Fin n | vanishesAt P (boroczkyLine n j)} := by
  unfold lineMultiplicity; rfl

/-- The set $\mathcal{B}_n$ of triple intersection points of the planar Böröczky configuration
$B_n$ (points where at least $3$ lines of $\mathcal{L}_n$ meet). -/
def boroczkyTriplePoints (n : ℕ) : Set ProjPlane :=
  {P : ProjPlane | 3 ≤ lineMultiplicity n P}

@[simp]
lemma mem_boroczkyTriplePoints_iff (n : ℕ) (P : ProjPlane) :
    P ∈ boroczkyTriplePoints n ↔ 3 ≤ lineMultiplicity n P := by
  unfold boroczkyTriplePoints; rfl

/-- The homogeneous defining ideal $I_n \subseteq \mathbb{C}[x, y, z]$ of the set of triple points
$\mathcal{B}_n$. -/
noncomputable def boroczkyIdeal (n : ℕ) : Ideal CoordRing :=
  setIdeal (boroczkyTriplePoints n)

lemma boroczkyIdeal_def (n : ℕ) :
    boroczkyIdeal n = setIdeal (boroczkyTriplePoints n) := by
  unfold boroczkyIdeal; rfl

@[simp]
lemma mem_boroczkyIdeal_iff (n : ℕ) (f : CoordRing) :
    f ∈ boroczkyIdeal n ↔ ∀ P ∈ boroczkyTriplePoints n, vanishesAt P f := by
  rw [boroczkyIdeal_def, mem_setIdeal_iff]

lemma isHomogeneous_boroczkyIdeal (n : ℕ) : (boroczkyIdeal n).IsHomogeneous stdGrading := by
  rw [boroczkyIdeal_def]; exact isHomogeneous_setIdeal _

end Papers.arxiv_2510_17029
