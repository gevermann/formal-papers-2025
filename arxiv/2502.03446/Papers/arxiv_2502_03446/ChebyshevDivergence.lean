module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvise Sommariva, Marco Vianello, "Cheap
   and stable quadrature on polyhedral elements", arXiv:2502.03446 (v1),
   https://arxiv.org/abs/2502.03446. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetGaussGreen
public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetStratification
public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevBasis
public import PaperLib.Analysis.SpecialFunctions.ChebyshevIntegral
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.ChebyshevGauss
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Measure

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Chebyshev Product Bases, Tensorial Gauss Rules, and Polyhedral Divergence Moments

This module formalizes the algorithmic building blocks for hyperinterpolation-based polyhedral
quadrature (`arXiv:2502.03446v1`) under standard Lean axioms:

1. **Vandermonde-like evaluation matrix and matrix-vector weight computation**: the evaluation
   matrix `vandermondeEvalMatrix φ P`, diagonal/Hadamard weight-product formulas
   `diagonal_mulVec_vandermondeEvalMatrix` and `hadamard_vandermondeEvalMatrix`, and
   polyhedron-independence of the reference-cube matrix.
2. **Cartesian bounding boxes and affine change of variables**: the reference cube `[-1, 1]^d`
   (`refCube`), Cartesian box `[a, b]` (`cartBox`), mutual-inverse affine maps `boxFromRef` and
   `boxToRef`, Jacobian `boxJacobian`, degree-preserving polynomial pullback `boxPullbackPoly`,
   and measure / Lebesgue integral pushforward theorems.
3. **Orthonormal product Chebyshev basis and 3D `x`-primitives**: the product Chebyshev measure
   `chebyshevCubeMeasure d` supported on `[-1, 1]^d` and absolutely continuous with respect to
   Lebesgue measure, normalized product basis `orthonormalMvChebyshev` spanning
   `MvPolynomial.restrictTotalDegree (Fin d) ℝ n`, exact `L²` orthonormality, explicit 3D
   `x`-primitives `chebyshevThreeDXPrimitive` with unconditional partial derivative `∂_x`, exact
   definite integrals on `[0, x]`, and the counterexample at `k = 3, x = 0` showing that the
   antiderivative formula without the lower-limit evaluation at `0` fails for odd `k ≥ 3`.
4. **Tensorial `(n + 1)^d` Gauss–Chebyshev and Gauss–Legendre rules**: positive nodal rules inside
   `[-1, 1]^d` (and scaled `cartBox a b`) exact on
   `MvPolynomial.restrictTotalDegree (Fin d) ℝ (2 * n)` for `chebyshevCubeMeasure d` and
   `volume.restrict (refCube d)` respectively.
5. **Polyhedral divergence-theorem moment formulas in 3D**: facet-by-facet Gauss–Green `x`-moment
   identities over bounded presented open and closed convex polyhedra and over finite disjoint
   polyhedral unions (covering nonconvex and multiply-connected domains), specialized to
   `orthonormalMvChebyshev` and `chebyshevThreeDXPrimitive`.

## Main declarations

* `Papers.arxiv_2502_03446.vandermondeEvalMatrix`, `diagonal_mulVec_vandermondeEvalMatrix`,
  `hadamard_vandermondeEvalMatrix`, `vandermondeEvalMatrix_boxPullback_boxFromRef`.
* `Papers.arxiv_2502_03446.refCube`, `cartBox`, `boxFromRef`, `boxToRef`, `boxJacobian`,
  `boxPullbackPoly`, `setIntegral_cartBox_eq_boxJacobian_mul_refCube`.
* `Papers.arxiv_2502_03446.chebyshevCubeMeasure`, `chebyshevNormFactor`,
  `orthonormalMvChebyshev`, `integral_eval_orthonormalMvChebyshev_mul`,
  `chebyshevThreeDXPrimitive`, `fderiv_chebyshevThreeDXPrimitive_e0`,
  `integral_zero_to_x_eval_T`, `integral_zero_to_zero_T_three_ne_paperFormula`.
* `Papers.arxiv_2502_03446.gaussChebyshevCubeNode`, `gaussChebyshevCubeWeight`,
  `card_tensorQuadNodes`, `sum_gaussChebyshevCubeWeight_mul_eval`, `gaussLegendreCubeNode`,
  `gaussLegendreCubeWeight`, `sum_gaussLegendreCubeWeight_mul_eval`.
* `Papers.arxiv_2502_03446.setIntegral_openPolyhedron_coord0_primitive`,
  `setIntegral_closedPolyhedron_coord0_primitive`,
  `setIntegral_biUnion_polyhedra_coord0_primitive`, `shared_facet_flux_cancel`,
  `setIntegral_openPolyhedron_orthonormalMvChebyshev`,
  `setIntegral_closedPolyhedron_orthonormalMvChebyshev`.

## Source correspondence

* `main.tex`: Section 2 (lines 128–129, 148–156) and Section 3
  implementation steps `(i)`–`(iii)` and analytical Chebyshev primitives (lines 170–217).

## Formalization Notes

* In `main.tex` (arXiv:2502.03446v1, Section 3, lines 206–207),
  the formula $\int_0^x T_\alpha(x)\,dx = \frac{T_{\alpha+1}(x)}{2(\alpha+1)} -
  \frac{T_{\alpha-1}(x)}{2(\alpha-1)}$ for $\alpha \ge 2$ omits the lower-limit evaluation at $0$
  and therefore fails for odd $\alpha \ge 3$ (while the $x$-derivative $\partial_x \Phi_j = \phi_j$
  used in the divergence theorem holds unconditionally). See
  `Papers.arxiv_2502_03446.integral_zero_to_zero_T_three_ne_paperFormula` and
  `Papers.arxiv_2502_03446.integral_zero_to_x_eval_T_of_even`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2502_03446

open MeasureTheory Polynomial
open scoped Matrix RealInnerProductSpace

/-! ### 1. Step (iii): Vandermonde-like Matrix & Matrix-Vector Weight Product -/

section Vandermonde

/-- The Vandermonde-like evaluation matrix `V` with entries `V i j = MvPolynomial.eval (P i) (φ j)`
for a basis family `φ : ι → MvPolynomial (Fin d) ℝ` and quadrature nodes `P : κ → Fin d → ℝ`. -/
def vandermondeEvalMatrix {d : ℕ} {ι κ : Type*}
    (φ : ι → MvPolynomial (Fin d) ℝ) (P : κ → Fin d → ℝ) : Matrix κ ι ℝ :=
  Matrix.of fun i j ↦ MvPolynomial.eval (P i) (φ j)

theorem vandermondeEvalMatrix_def {d : ℕ} {ι κ : Type*}
    (φ : ι → MvPolynomial (Fin d) ℝ) (P : κ → Fin d → ℝ) :
    vandermondeEvalMatrix φ P = Matrix.of fun i j ↦ MvPolynomial.eval (P i) (φ j) := rfl

@[simp, grind =]
theorem vandermondeEvalMatrix_apply {d : ℕ} {ι κ : Type*}
    (φ : ι → MvPolynomial (Fin d) ℝ) (P : κ → Fin d → ℝ) (i : κ) (j : ι) :
    vandermondeEvalMatrix φ P i j = MvPolynomial.eval (P i) (φ j) := rfl

/-- Diagonal matrix scaling of the Vandermonde matrix-vector product `diag(u) *ᵥ (V *ᵥ m)`. -/
theorem diagonal_mulVec_vandermondeEvalMatrix {d : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (u : κ → ℝ) (φ : ι → MvPolynomial (Fin d) ℝ) (P : κ → Fin d → ℝ) (m : ι → ℝ) (i : κ) :
    (Matrix.diagonal u *ᵥ (vandermondeEvalMatrix φ P *ᵥ m)) i =
      u i * ∑ j : ι, MvPolynomial.eval (P i) (φ j) * m j := by
  simp [Matrix.mulVec, Matrix.diagonal_apply, dotProduct, vandermondeEvalMatrix_apply]

/-- Hadamard (entrywise) product form `u * (V *ᵥ m)` of the quadrature weight formula. -/
theorem hadamard_vandermondeEvalMatrix {d : ℕ} {ι κ : Type*} [Fintype ι]
    (u : κ → ℝ) (φ : ι → MvPolynomial (Fin d) ℝ) (P : κ → Fin d → ℝ) (m : ι → ℝ) (i : κ) :
    (u * (vandermondeEvalMatrix φ P *ᵥ m)) i =
      u i * ∑ j : ι, MvPolynomial.eval (P i) (φ j) * m j := by
  simp [Pi.mul_apply, Matrix.mulVec, dotProduct, vandermondeEvalMatrix_apply]

/-- Equivalence between diagonal matrix multiplication and entrywise Hadamard product for
Vandermonde weight computation. -/
theorem diagonal_mulVec_vandermondeEvalMatrix_eq_hadamard {d : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (u : κ → ℝ) (φ : ι → MvPolynomial (Fin d) ℝ) (P : κ → Fin d → ℝ) (m : ι → ℝ) :
    Matrix.diagonal u *ᵥ (vandermondeEvalMatrix φ P *ᵥ m) =
      u * (vandermondeEvalMatrix φ P *ᵥ m) := by
  ext i; rw [diagonal_mulVec_vandermondeEvalMatrix, hadamard_vandermondeEvalMatrix]

/-- Polyhedron-independence and moment-linearity of the Vandermonde weight formula: two moment
vectors `m₁, m₂` share the identical matrix `vandermondeEvalMatrix φ P`. -/
theorem weightVec_diff_vandermondeEvalMatrix {d : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (u : κ → ℝ) (φ : ι → MvPolynomial (Fin d) ℝ) (P : κ → Fin d → ℝ) (m₁ m₂ : ι → ℝ) :
    Matrix.diagonal u *ᵥ (vandermondeEvalMatrix φ P *ᵥ m₁) -
        Matrix.diagonal u *ᵥ (vandermondeEvalMatrix φ P *ᵥ m₂) =
      Matrix.diagonal u *ᵥ (vandermondeEvalMatrix φ P *ᵥ (m₁ - m₂)) := by
  ext i; simp only [Pi.sub_apply, diagonal_mulVec_vandermondeEvalMatrix]
  rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by ring

end Vandermonde

/-! ### 2. Step (i): Cartesian Bounding Boxes & Affine Change of Variables from `[-1, 1]^d` -/

section BoundingBox

/-- The reference cube `[-1, 1]^d` in `Fin d → ℝ`. -/
def refCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1

theorem refCube_def (d : ℕ) :
    refCube d = Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1 := rfl

@[simp, grind =]
theorem mem_refCube_iff {d : ℕ} {x : Fin d → ℝ} :
    x ∈ refCube d ↔ ∀ k : Fin d, x k ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [refCube_def, Set.mem_univ_pi]

/-- The Cartesian bounding box `∏ k, [a k, b k]` in `Fin d → ℝ`. -/
def cartBox {d : ℕ} (a b : Fin d → ℝ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun k ↦ Set.Icc (a k) (b k)

theorem cartBox_def {d : ℕ} (a b : Fin d → ℝ) :
    cartBox a b = Set.pi Set.univ fun k ↦ Set.Icc (a k) (b k) := rfl

@[simp, grind =]
theorem mem_cartBox_iff {d : ℕ} {a b y : Fin d → ℝ} :
    y ∈ cartBox a b ↔ ∀ k : Fin d, y k ∈ Set.Icc (a k) (b k) := by
  rw [cartBox_def, Set.mem_univ_pi]

theorem isCompact_refCube (d : ℕ) : IsCompact (refCube d) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

theorem isCompact_cartBox {d : ℕ} (a b : Fin d → ℝ) : IsCompact (cartBox a b) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

theorem measurableSet_refCube (d : ℕ) : MeasurableSet (refCube d) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

theorem measurableSet_cartBox {d : ℕ} (a b : Fin d → ℝ) : MeasurableSet (cartBox a b) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

/-- Affine map from the reference cube `[-1, 1]^d` onto the Cartesian box `[a, b]`:
`x k ↦ (a k + b k) / 2 + ((b k - a k) / 2) * x k`. -/
def boxFromRef {d : ℕ} (a b : Fin d → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun k ↦ (a k + b k) / 2 + ((b k - a k) / 2) * x k

theorem boxFromRef_def {d : ℕ} (a b : Fin d → ℝ) :
    boxFromRef a b = fun x k ↦ (a k + b k) / 2 + ((b k - a k) / 2) * x k := rfl

@[simp, grind =]
theorem boxFromRef_apply {d : ℕ} (a b x : Fin d → ℝ) (k : Fin d) :
    boxFromRef a b x k = (a k + b k) / 2 + ((b k - a k) / 2) * x k := rfl

/-- Inverse affine map from the Cartesian box `[a, b]` to the reference cube `[-1, 1]^d`:
`y k ↦ (2 * y k - (a k + b k)) / (b k - a k)`. -/
def boxToRef {d : ℕ} (a b : Fin d → ℝ) (y : Fin d → ℝ) : Fin d → ℝ :=
  fun k ↦ (2 * y k - (a k + b k)) / (b k - a k)

theorem boxToRef_def {d : ℕ} (a b : Fin d → ℝ) :
    boxToRef a b = fun y k ↦ (2 * y k - (a k + b k)) / (b k - a k) := rfl

@[simp, grind =]
theorem boxToRef_apply {d : ℕ} (a b y : Fin d → ℝ) (k : Fin d) :
    boxToRef a b y k = (2 * y k - (a k + b k)) / (b k - a k) := rfl

/-- Constant Jacobian determinant `∏ k, (b k - a k) / 2` of `boxFromRef a b`. -/
def boxJacobian {d : ℕ} (a b : Fin d → ℝ) : ℝ :=
  ∏ k : Fin d, ((b k - a k) / 2)

theorem boxJacobian_def {d : ℕ} (a b : Fin d → ℝ) :
    boxJacobian a b = ∏ k : Fin d, ((b k - a k) / 2) := rfl

theorem boxJacobian_pos {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k < b k) :
    0 < boxJacobian a b :=
  Finset.prod_pos fun k _ ↦ by linarith [hab k]

@[fun_prop]
theorem continuous_boxFromRef {d : ℕ} (a b : Fin d → ℝ) : Continuous (boxFromRef a b) :=
  continuous_pi fun k ↦ continuous_const.add (continuous_const.mul (continuous_apply k))

@[fun_prop]
theorem continuous_boxToRef {d : ℕ} (a b : Fin d → ℝ) : Continuous (boxToRef a b) :=
  continuous_pi fun k ↦
    ((continuous_const.mul (continuous_apply k)).sub continuous_const).div_const _

theorem boxToRef_boxFromRef {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k < b k) (x : Fin d → ℝ) :
    boxToRef a b (boxFromRef a b x) = x := by
  ext k; have hne : b k - a k ≠ 0 := sub_ne_zero.mpr (hab k).ne'
  simp only [boxToRef_apply, boxFromRef_apply]; field_simp [hne]; ring

theorem boxFromRef_boxToRef {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k < b k) (y : Fin d → ℝ) :
    boxFromRef a b (boxToRef a b y) = y := by
  ext k; have hne : b k - a k ≠ 0 := sub_ne_zero.mpr (hab k).ne'
  simp only [boxFromRef_apply, boxToRef_apply]; field_simp [hne]; ring

theorem boxFromRef_mem_cartBox_iff {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k < b k)
    (x : Fin d → ℝ) :
    boxFromRef a b x ∈ cartBox a b ↔ x ∈ refCube d := by
  simp only [mem_cartBox_iff, mem_refCube_iff, Set.mem_Icc, boxFromRef_apply]
  refine forall_congr' fun k ↦ ?_
  have hpos : 0 < b k - a k := sub_pos.mpr (hab k)
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> nlinarith

theorem boxToRef_mem_refCube_iff {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k < b k)
    (y : Fin d → ℝ) :
    boxToRef a b y ∈ refCube d ↔ y ∈ cartBox a b := by
  rw [← boxFromRef_mem_cartBox_iff hab (boxToRef a b y), boxFromRef_boxToRef hab]

theorem image_boxFromRef_refCube {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k < b k) :
    boxFromRef a b '' refCube d = cartBox a b := by
  ext y
  refine ⟨?_, fun hy ↦ ⟨boxToRef a b y, (boxToRef_mem_refCube_iff hab y).mpr hy,
    boxFromRef_boxToRef hab y⟩⟩
  rintro ⟨x, hx, rfl⟩; exact (boxFromRef_mem_cartBox_iff hab x).mpr hx

theorem preimage_boxFromRef_cartBox {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k < b k) :
    boxFromRef a b ⁻¹' cartBox a b = refCube d := by ext x; exact boxFromRef_mem_cartBox_iff hab x

/-- Measurable equivalence between `Fin d → ℝ` (reference coordinates) and `Fin d → ℝ`
(bounding-box coordinates) when `∀ k, a k < b k`. -/
def boxMeasurableEquiv {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k < b k) :
    (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) where
  toFun := boxFromRef a b
  invFun := boxToRef a b
  left_inv := boxToRef_boxFromRef hab
  right_inv := boxFromRef_boxToRef hab
  measurable_toFun := (continuous_boxFromRef a b).measurable
  measurable_invFun := (continuous_boxToRef a b).measurable

@[simp, grind =]
theorem boxMeasurableEquiv_apply {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k < b k)
    (x : Fin d → ℝ) : boxMeasurableEquiv hab x = boxFromRef a b x := rfl

@[simp, grind =]
theorem boxMeasurableEquiv_symm_apply {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k < b k)
    (y : Fin d → ℝ) : (boxMeasurableEquiv hab).symm y = boxToRef a b y := rfl

/-- Pullback of a multivariate polynomial `p` on the reference cube to the Cartesian box `[a, b]`
via `y ↦ p (boxToRef a b y)`. -/
def boxPullbackPoly {d : ℕ} (a b : Fin d → ℝ) (p : MvPolynomial (Fin d) ℝ) :
    MvPolynomial (Fin d) ℝ :=
  MvPolynomial.aeval
    (fun k ↦ MvPolynomial.C (2 / (b k - a k)) * MvPolynomial.X k -
      MvPolynomial.C ((a k + b k) / (b k - a k))) p

theorem boxPullbackPoly_def {d : ℕ} (a b : Fin d → ℝ) (p : MvPolynomial (Fin d) ℝ) :
    boxPullbackPoly a b p =
      MvPolynomial.aeval
        (fun k ↦ MvPolynomial.C (2 / (b k - a k)) * MvPolynomial.X k -
          MvPolynomial.C ((a k + b k) / (b k - a k))) p := rfl

private lemma eval_aeval_mv {σ : Type*} (f : σ → MvPolynomial σ ℝ) (p : MvPolynomial σ ℝ)
    (y : σ → ℝ) :
    MvPolynomial.eval y (MvPolynomial.aeval f p) =
      MvPolynomial.eval (fun k ↦ MvPolynomial.eval y (f k)) p := by
  have hcomp : ((MvPolynomial.eval y : MvPolynomial σ ℝ →+* ℝ).comp
      (algebraMap ℝ (MvPolynomial σ ℝ))) = RingHom.id ℝ := by ext r; simp
  change (MvPolynomial.eval y : MvPolynomial σ ℝ →+* ℝ)
      (MvPolynomial.eval₂ (algebraMap ℝ (MvPolynomial σ ℝ)) f p) = _
  rw [MvPolynomial.hom_eval₂, hcomp]; rfl

@[simp, grind =]
theorem eval_boxPullbackPoly {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k < b k)
    (p : MvPolynomial (Fin d) ℝ) (y : Fin d → ℝ) :
    MvPolynomial.eval y (boxPullbackPoly a b p) = MvPolynomial.eval (boxToRef a b y) p := by
  rw [boxPullbackPoly_def, eval_aeval_mv]
  have heval : (fun k : Fin d ↦ MvPolynomial.eval y
      (MvPolynomial.C (2 / (b k - a k)) * MvPolynomial.X k -
        MvPolynomial.C ((a k + b k) / (b k - a k)))) = boxToRef a b y := by
    ext k; have hne : b k - a k ≠ 0 := sub_ne_zero.mpr (hab k).ne'
    simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, boxToRef_apply]
    field_simp [hne]
  rw [heval]

private lemma totalDegree_aeval_le_of_totalDegree_le_one {d : ℕ}
    (f : Fin d → MvPolynomial (Fin d) ℝ) (hf : ∀ k, (f k).totalDegree ≤ 1)
    (p : MvPolynomial (Fin d) ℝ) :
    (MvPolynomial.aeval f p).totalDegree ≤ p.totalDegree := by
  classical
  have hp : p = ∑ s ∈ p.support, p.coeff s • MvPolynomial.monomial s (1 : ℝ) := by
    conv_lhs => rw [MvPolynomial.as_sum p]
    refine Finset.sum_congr rfl fun s _ ↦ ?_; simp [MvPolynomial.smul_monomial]
  conv_lhs => rw [hp, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun s hs ↦ ?_
  rw [map_smul]; refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  have hmon : MvPolynomial.aeval f (MvPolynomial.monomial s (1 : ℝ)) = ∏ k : Fin d, f k ^ s k := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp), map_prod]
    exact Finset.prod_congr rfl fun k _ ↦ by simp
  rw [hmon]; refine (MvPolynomial.totalDegree_finsetProd Finset.univ _).trans ?_
  calc ∑ k : Fin d, (f k ^ s k).totalDegree
      ≤ ∑ k : Fin d, s k * (f k).totalDegree :=
        Finset.sum_le_sum fun k _ ↦ MvPolynomial.totalDegree_pow _ _
    _ ≤ ∑ k : Fin d, s k :=
        Finset.sum_le_sum fun k _ ↦ by simpa using Nat.mul_le_mul_left (s k) (hf k)
    _ ≤ p.totalDegree := by simpa [Finsupp.sum_fintype] using MvPolynomial.le_totalDegree hs

theorem boxPullbackPoly_mem_restrictTotalDegree {d m : ℕ} (a b : Fin d → ℝ)
    {p : MvPolynomial (Fin d) ℝ} (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ m) :
    boxPullbackPoly a b p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ m := by
  rw [MvPolynomial.mem_restrictTotalDegree] at hp ⊢
  refine (totalDegree_aeval_le_of_totalDegree_le_one _ (fun k ↦ ?_) p).trans hp
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
  rw [← MvPolynomial.smul_eq_C_mul]; refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  simp [MvPolynomial.X]

/-- Evaluating the pulled-back polynomial basis at `boxFromRef a b (P i)` gives the exact same
Vandermonde-like matrix as on the reference cube `refCube d`. -/
theorem vandermondeEvalMatrix_boxPullback_boxFromRef {d : ℕ} {ι κ : Type*}
    {a b : Fin d → ℝ} (hab : ∀ k, a k < b k)
    (φ : ι → MvPolynomial (Fin d) ℝ) (P : κ → Fin d → ℝ) :
    vandermondeEvalMatrix (fun j ↦ boxPullbackPoly a b (φ j)) (fun i ↦ boxFromRef a b (P i)) =
      vandermondeEvalMatrix φ P := by
  ext i j; simp [vandermondeEvalMatrix_apply, eval_boxPullbackPoly hab, boxToRef_boxFromRef hab]

/-- Pushforward of any reference-cube measure `μ_ref` along `boxFromRef a b` preserves integrals. -/
theorem integral_map_boxFromRef {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k < b k)
    (μ_ref : Measure (Fin d → ℝ)) (g : (Fin d → ℝ) → ℝ) :
    ∫ y, g y ∂Measure.map (boxFromRef a b) μ_ref = ∫ x, g (boxFromRef a b x) ∂μ_ref :=
  integral_map_equiv (boxMeasurableEquiv hab) g

/-- Pushforward of a reference-cube measure `μ_ref` supported on `refCube d` is supported on
`cartBox a b`. -/
theorem map_boxFromRef_compl_cartBox_eq_zero {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k < b k)
    {μ_ref : Measure (Fin d → ℝ)} (hsupp : μ_ref (refCube d)ᶜ = 0) :
    Measure.map (boxFromRef a b) μ_ref (cartBox a b)ᶜ = 0 := by
  rw [Measure.map_apply (continuous_boxFromRef a b).measurable (measurableSet_cartBox a b).compl,
    Set.preimage_compl, preimage_boxFromRef_cartBox hab, hsupp]

/-- Pushforward of the `d`-dimensional Lebesgue measure under `boxFromRef a b`:
`Measure.map (boxFromRef a b) volume = ENNReal.ofReal (boxJacobian a b)⁻¹ • volume`. -/
theorem map_boxFromRef_volume {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k < b k) :
    Measure.map (boxFromRef a b) (volume : Measure (Fin d → ℝ)) =
      ENNReal.ofReal (boxJacobian a b)⁻¹ • volume := by
  classical
  let D : Fin d → ℝ := fun k ↦ (b k - a k) / 2
  let c : Fin d → ℝ := fun k ↦ (a k + b k) / 2
  have hD_pos : ∀ k, 0 < D k := fun k ↦ by dsimp [D]; linarith [hab k]
  have hdet : (Matrix.diagonal D).det ≠ 0 := by
    rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ (hD_pos k).ne'
  have hdet_pos : 0 < (Matrix.diagonal D).det := by
    rw [Matrix.det_diagonal]; exact Finset.prod_pos fun k _ ↦ hD_pos k
  have hcomp : boxFromRef a b =
      (fun y : Fin d → ℝ ↦ c + y) ∘ Matrix.toLin' (Matrix.diagonal D) := by
    ext x k; simp [c, D, Matrix.diagonal_toLin']
  have hlin : Measure.map (Matrix.toLin' (Matrix.diagonal D)) (volume : Measure (Fin d → ℝ)) =
      ENNReal.ofReal (boxJacobian a b)⁻¹ • volume := by
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hdet, abs_of_pos (inv_pos.mpr hdet_pos),
      Matrix.det_diagonal]; rfl
  rw [hcomp, ← Measure.map_map (continuous_const_add c).measurable
    (LinearMap.continuous_on_pi _).measurable, hlin,
    Measure.map_smul _ (continuous_const_add c).measurable.aemeasurable,
    (measurePreserving_add_left (volume : Measure (Fin d → ℝ)) c).map_eq]

/-- Change of variables for Lebesgue integrals on `cartBox a b` versus `refCube d`:
`∫ y in cartBox a b, g y = boxJacobian a b * ∫ x in refCube d, g (boxFromRef a b x)`. -/
theorem setIntegral_cartBox_eq_boxJacobian_mul_refCube {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ k, a k < b k) (g : (Fin d → ℝ) → ℝ) :
    ∫ y in cartBox a b, g y = boxJacobian a b * ∫ x in refCube d, g (boxFromRef a b x) := by
  have hJ_pos : 0 < boxJacobian a b := boxJacobian_pos hab
  have hJ_ne : boxJacobian a b ≠ 0 := hJ_pos.ne'
  have hmap_rest :
      Measure.map (boxFromRef a b) ((volume : Measure (Fin d → ℝ)).restrict (refCube d)) =
        (Measure.map (boxFromRef a b) volume).restrict (cartBox a b) := by
    rw [Measure.restrict_map (continuous_boxFromRef a b).measurable (measurableSet_cartBox a b),
      preimage_boxFromRef_cartBox hab]
  have heq : (volume : Measure (Fin d → ℝ)).restrict (cartBox a b) =
      ENNReal.ofReal (boxJacobian a b) •
        (Measure.map (boxFromRef a b) (volume.restrict (refCube d))) := by
    rw [hmap_rest, map_boxFromRef_volume hab, Measure.restrict_smul, smul_smul,
      ← ENNReal.ofReal_mul hJ_pos.le, mul_inv_cancel₀ hJ_ne, ENNReal.ofReal_one, one_smul]
  rw [heq, integral_smul_measure, ENNReal.toReal_ofReal hJ_pos.le, smul_eq_mul,
    integral_map_boxFromRef hab (volume.restrict (refCube d))]

end BoundingBox

/-! ### 3. Orthonormal Product Chebyshev Basis & Analytical 3D `x`-Primitives -/

section ChebyshevBasisAndPrimitives

/-- Product Chebyshev measure on `Fin d → ℝ`: `⨂_k measureT`. -/
def chebyshevCubeMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d ↦ Polynomial.Chebyshev.measureT

theorem chebyshevCubeMeasure_def (d : ℕ) :
    chebyshevCubeMeasure d = Measure.pi fun _ : Fin d ↦ Polynomial.Chebyshev.measureT := rfl

/-- The product Chebyshev measure `chebyshevCubeMeasure d` is finite. -/
instance isFiniteMeasure_chebyshevCubeMeasure (d : ℕ) :
    IsFiniteMeasure (chebyshevCubeMeasure d) := Measure.pi.instIsFiniteMeasure _

/-- The product Chebyshev measure `chebyshevCubeMeasure d` is supported on `[-1, 1]^d`. -/
theorem chebyshevCubeMeasure_compl_refCube (d : ℕ) :
    chebyshevCubeMeasure d (refCube d)ᶜ = 0 := by
  have hae : ∀ k : Fin d, ∀ᵐ x ∂(chebyshevCubeMeasure d), x k ∈ Set.Icc (-1 : ℝ) 1 := fun k ↦
    Measure.tendsto_eval_ae_ae.eventually TauCeti.ae_mem_Icc_measureT
  exact mem_ae_iff.mp ((ae_all_iff.mpr hae).mono fun x hx ↦ mem_refCube_iff.mpr hx)

private lemma measure_pi_absolutelyContinuous_fin :
    ∀ (d : ℕ) (μ ν : Fin d → Measure ℝ)
      [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)],
      (∀ i, μ i ≪ ν i) → Measure.pi μ ≪ Measure.pi ν
  | 0, μ, ν, _, _, _ => by
    rw [Measure.pi_of_empty μ Fin.elim0, Measure.pi_of_empty ν Fin.elim0]
  | d + 1, μ, ν, _, _, h => by
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).symm
    have heμ : Measure.pi μ =
        Measure.map e ((μ 0).prod (Measure.pi fun i : Fin d ↦ μ (Fin.succAbove 0 i))) :=
      (MeasureTheory.measurePreserving_piFinSuccAbove μ 0).symm.map_eq.symm
    have heν : Measure.pi ν =
        Measure.map e ((ν 0).prod (Measure.pi fun i : Fin d ↦ ν (Fin.succAbove 0 i))) :=
      (MeasureTheory.measurePreserving_piFinSuccAbove ν 0).symm.map_eq.symm
    rw [heμ, heν]; refine Measure.AbsolutelyContinuous.map ?_ e.measurable
    exact (h 0).prod (measure_pi_absolutelyContinuous_fin d _ _ fun i ↦ h _)

/-- The product Chebyshev measure `chebyshevCubeMeasure d` is absolutely continuous with respect to
the `d`-dimensional Lebesgue measure `volume`. -/
theorem chebyshevCubeMeasure_absolutelyContinuous_volume (d : ℕ) :
    chebyshevCubeMeasure d ≪ (volume : Measure (Fin d → ℝ)) := by
  have h1D : Polynomial.Chebyshev.measureT ≪ (volume : Measure ℝ) := by
    rw [TauCeti.chebyshevMeasureT_eq_withDensity]
    exact (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous
  exact measure_pi_absolutelyContinuous_fin d _ _ fun _ ↦ h1D

/-- 1D Chebyshev orthonormalization factor: `a₀ = 1 / √π` and `a_k = √(2 / π)` for `k > 0`. -/
def chebyshevNormFactor (k : ℕ) : ℝ :=
  if k = 0 then 1 / Real.sqrt Real.pi else Real.sqrt (2 / Real.pi)

theorem chebyshevNormFactor_def (k : ℕ) :
    chebyshevNormFactor k =
      if k = 0 then 1 / Real.sqrt Real.pi else Real.sqrt (2 / Real.pi) := rfl

@[simp] theorem chebyshevNormFactor_zero : chebyshevNormFactor 0 = 1 / Real.sqrt Real.pi := by
  simp [chebyshevNormFactor_def]

@[simp] theorem chebyshevNormFactor_of_ne_zero {k : ℕ} (hk : k ≠ 0) :
    chebyshevNormFactor k = Real.sqrt (2 / Real.pi) := by simp [chebyshevNormFactor_def, hk]

theorem chebyshevNormFactor_pos (k : ℕ) : 0 < chebyshevNormFactor k := by
  by_cases hk : k = 0
  · subst hk; rw [chebyshevNormFactor_zero]; positivity
  · rw [chebyshevNormFactor_of_ne_zero hk]; positivity

theorem chebyshevNormFactor_ne_zero (k : ℕ) : chebyshevNormFactor k ≠ 0 :=
  (chebyshevNormFactor_pos k).ne'

theorem chebyshevNormFactor_sq_mul_chebyshevTNormSq (k : ℕ) :
    chebyshevNormFactor k ^ 2 * TauCeti.chebyshevTNormSq k = 1 := by
  by_cases hk : k = 0
  · subst hk; rw [chebyshevNormFactor_zero, TauCeti.chebyshevTNormSq_zero, div_pow, one_pow,
      Real.sq_sqrt Real.pi_pos.le]; field_simp [Real.pi_pos.ne']
  · rw [chebyshevNormFactor_of_ne_zero hk, TauCeti.chebyshevTNormSq_of_ne_zero hk,
      Real.sq_sqrt (by positivity)]; field_simp [Real.pi_pos.ne']

/-- Multivariate orthonormal Chebyshev polynomial indexed by `{α : Fin d → ℕ // ∑ k, α k ≤ n}`:
`(∏ k, chebyshevNormFactor (α k)) * ∏ k, T_{α k}(X_k)`. -/
def orthonormalMvChebyshev (d n : ℕ) (α : {α : Fin d → ℕ // ∑ k, α k ≤ n}) :
    MvPolynomial (Fin d) ℝ :=
  MvPolynomial.C (∏ k : Fin d, chebyshevNormFactor (α.1 k)) *
    Polynomial.Chebyshev.mvChebyshev ℝ α.1

theorem orthonormalMvChebyshev_def (d n : ℕ) (α : {α : Fin d → ℕ // ∑ k, α k ≤ n}) :
    orthonormalMvChebyshev d n α =
      MvPolynomial.C (∏ k : Fin d, chebyshevNormFactor (α.1 k)) *
        Polynomial.Chebyshev.mvChebyshev ℝ α.1 := rfl

@[simp, grind =]
theorem eval_orthonormalMvChebyshev (d n : ℕ) (α : {α : Fin d → ℕ // ∑ k, α k ≤ n})
    (x : Fin d → ℝ) :
    MvPolynomial.eval x (orthonormalMvChebyshev d n α) =
      ∏ k : Fin d, chebyshevNormFactor (α.1 k) * (Polynomial.Chebyshev.T ℝ (α.1 k)).eval (x k) := by
  rw [orthonormalMvChebyshev_def, map_mul, MvPolynomial.eval_C,
    Polynomial.Chebyshev.eval_mvChebyshev, Finset.prod_mul_distrib]

theorem orthonormalMvChebyshev_mem_restrictTotalDegree (d n : ℕ)
    (α : {α : Fin d → ℕ // ∑ k, α k ≤ n}) :
    orthonormalMvChebyshev d n α ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ n := by
  rw [orthonormalMvChebyshev_def, ← MvPolynomial.smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (Polynomial.Chebyshev.mvChebyshev_mem_restrictTotalDegree α.2)

/-- The orthonormal multivariate Chebyshev polynomials span
`MvPolynomial.restrictTotalDegree (Fin d) ℝ n`. -/
theorem top_le_span_orthonormalMvChebyshev (d n : ℕ) :
    ⊤ ≤ Submodule.span ℝ
      (Set.range fun α : {α : Fin d → ℕ // ∑ k, α k ≤ n} ↦
        (⟨orthonormalMvChebyshev d n α, orthonormalMvChebyshev_mem_restrictTotalDegree d n α⟩ :
          MvPolynomial.restrictTotalDegree (Fin d) ℝ n)) := by
  have hspan := Polynomial.Chebyshev.top_le_span_mvChebyshev (σ := Fin d) ℝ n
  intro p hp; refine Submodule.span_le.mpr ?_ (hspan hp); rintro _ ⟨α, rfl⟩
  have hc_ne : (∏ k : Fin d, chebyshevNormFactor (α.1 k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ chebyshevNormFactor_ne_zero (α.1 k)
  have heq : (⟨Polynomial.Chebyshev.mvChebyshev ℝ α.1,
        Polynomial.Chebyshev.mvChebyshev_mem_restrictTotalDegree α.2⟩ :
        MvPolynomial.restrictTotalDegree (Fin d) ℝ n) =
      (∏ k : Fin d, chebyshevNormFactor (α.1 k))⁻¹ •
        (⟨orthonormalMvChebyshev d n α, orthonormalMvChebyshev_mem_restrictTotalDegree d n α⟩ :
          MvPolynomial.restrictTotalDegree (Fin d) ℝ n) := by
    apply Subtype.ext
    change Polynomial.Chebyshev.mvChebyshev ℝ α.1 =
      (∏ k : Fin d, chebyshevNormFactor (α.1 k))⁻¹ • orthonormalMvChebyshev d n α
    rw [orthonormalMvChebyshev_def, MvPolynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hc_ne, map_one, one_mul]
  change (⟨Polynomial.Chebyshev.mvChebyshev ℝ α.1,
      Polynomial.Chebyshev.mvChebyshev_mem_restrictTotalDegree α.2⟩ :
      MvPolynomial.restrictTotalDegree (Fin d) ℝ n) ∈ _
  rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)

private lemma continuous_mvEval {d : ℕ} (p : MvPolynomial (Fin d) ℝ) :
    Continuous (fun x : Fin d → ℝ ↦ MvPolynomial.eval x p) := by
  classical
  have heq : (fun x : Fin d → ℝ ↦ MvPolynomial.eval x p) =
      fun x ↦ ∑ s ∈ p.support, p.coeff s * ∏ k : Fin d, x k ^ s k := by
    ext x; conv_lhs => rw [MvPolynomial.as_sum p, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  rw [heq]; fun_prop

/-- Every multivariate polynomial on `Fin d → ℝ` is integrable against `chebyshevCubeMeasure d`. -/
theorem integrable_eval_mvPolynomial_chebyshevCubeMeasure {d : ℕ} (p : MvPolynomial (Fin d) ℝ) :
    Integrable (fun x ↦ MvPolynomial.eval x p) (chebyshevCubeMeasure d) := by
  have hcont : Continuous (fun x : Fin d → ℝ ↦ MvPolynomial.eval x p) := continuous_mvEval p
  obtain ⟨C, hC⟩ := (isCompact_refCube d).exists_bound_of_continuousOn hcont.continuousOn
  refine Integrable.mono' (g := fun _ ↦ C) (integrable_const C) hcont.aestronglyMeasurable ?_
  have hae : ∀ᵐ x ∂chebyshevCubeMeasure d, x ∈ refCube d :=
    mem_ae_iff.mpr (chebyshevCubeMeasure_compl_refCube d)
  filter_upwards [hae] with x hx; exact hC x hx

/-- Exact `L²(chebyshevCubeMeasure d)` orthonormality of `orthonormalMvChebyshev d n`. -/
theorem integral_eval_orthonormalMvChebyshev_mul (d n : ℕ)
    (α β : {α : Fin d → ℕ // ∑ k, α k ≤ n}) :
    ∫ x, MvPolynomial.eval x (orthonormalMvChebyshev d n α) *
        MvPolynomial.eval x (orthonormalMvChebyshev d n β) ∂chebyshevCubeMeasure d =
      if α = β then 1 else 0 := by
  let f : Fin d → ℝ → ℝ := fun k t ↦
    (chebyshevNormFactor (α.1 k) * (Polynomial.Chebyshev.T ℝ (α.1 k)).eval t) *
      (chebyshevNormFactor (β.1 k) * (Polynomial.Chebyshev.T ℝ (β.1 k)).eval t)
  have hprod : (fun x : Fin d → ℝ ↦
      MvPolynomial.eval x (orthonormalMvChebyshev d n α) *
        MvPolynomial.eval x (orthonormalMvChebyshev d n β)) =
      fun x ↦ ∏ k : Fin d, f k (x k) := by
    ext x
    rw [eval_orthonormalMvChebyshev, eval_orthonormalMvChebyshev, ← Finset.prod_mul_distrib]
  rw [hprod, chebyshevCubeMeasure_def, MeasureTheory.integral_fintype_prod_eq_prod f]
  have hcoord : ∀ k : Fin d,
      (∫ t : ℝ, f k t ∂Polynomial.Chebyshev.measureT) = if α.1 k = β.1 k then 1 else 0 := by
    intro k
    have hfun : f k = fun t ↦ (chebyshevNormFactor (α.1 k) * chebyshevNormFactor (β.1 k)) *
        ((Polynomial.Chebyshev.T ℝ (α.1 k)).eval t *
          (Polynomial.Chebyshev.T ℝ (β.1 k)).eval t) := by
      ext t; dsimp [f]; ring
    rw [hfun, integral_const_mul, TauCeti.integral_eval_T_real_mul_eval_T_real_measureT_eq_ite]
    split_ifs with hk
    · rw [hk, ← sq, chebyshevNormFactor_sq_mul_chebyshevTNormSq]
    · rw [mul_zero]
  simp_rw [hcoord]
  split_ifs with hαβ
  · have heq : ∀ x : Fin d, (if α.1 x = β.1 x then (1 : ℝ) else 0) = 1 := fun x ↦ by
      rw [hαβ]; simp
    simp [heq]
  · obtain ⟨k, hk⟩ : ∃ k : Fin d, α.1 k ≠ β.1 k := by
      by_contra hall; push Not at hall; exact hαβ (Subtype.ext (funext hall))
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by rw [ite_eq_right]; exact fun h ↦ absurd h hk)

/-- Explicit 3D analytical `x`-primitive of the orthonormal Chebyshev product basis polynomial
`(∏ k, chebyshevNormFactor (α k)) * T_{α 0}(x) * T_{α 1}(y) * T_{α 2}(z)` using
`Polynomial.Chebyshev.chebyshevTAntideriv (α 0)` in the `0`-th coordinate. -/
def chebyshevThreeDXPrimitive (α : Fin 3 → ℕ) : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.C (∏ k : Fin 3, chebyshevNormFactor (α k)) *
    ((Polynomial.Chebyshev.chebyshevTAntideriv (α 0)).aeval (MvPolynomial.X 0) *
      (Polynomial.Chebyshev.T ℝ (α 1)).aeval (MvPolynomial.X 1) *
      (Polynomial.Chebyshev.T ℝ (α 2)).aeval (MvPolynomial.X 2))

theorem chebyshevThreeDXPrimitive_def (α : Fin 3 → ℕ) :
    chebyshevThreeDXPrimitive α =
      MvPolynomial.C (∏ k : Fin 3, chebyshevNormFactor (α k)) *
        ((Polynomial.Chebyshev.chebyshevTAntideriv (α 0)).aeval (MvPolynomial.X 0) *
          (Polynomial.Chebyshev.T ℝ (α 1)).aeval (MvPolynomial.X 1) *
          (Polynomial.Chebyshev.T ℝ (α 2)).aeval (MvPolynomial.X 2)) := rfl

private lemma eval_aeval_X {σ : Type*} (k : σ) (p : ℝ[X]) (x : σ → ℝ) :
    MvPolynomial.eval x (p.aeval (MvPolynomial.X k : MvPolynomial σ ℝ)) = p.eval (x k) := by
  have h := Polynomial.aeval_algHom_apply (MvPolynomial.aeval (R := ℝ) x) (MvPolynomial.X k) p
  simpa [MvPolynomial.aeval_def, Polynomial.aeval_def] using h.symm

@[simp, grind =]
theorem eval_chebyshevThreeDXPrimitive (α : Fin 3 → ℕ) (P : Fin 3 → ℝ) :
    MvPolynomial.eval P (chebyshevThreeDXPrimitive α) =
      (∏ k : Fin 3, chebyshevNormFactor (α k)) *
        ((Polynomial.Chebyshev.chebyshevTAntideriv (α 0)).eval (P 0) *
          (Polynomial.Chebyshev.T ℝ (α 1)).eval (P 1) *
          (Polynomial.Chebyshev.T ℝ (α 2)).eval (P 2)) := by
  rw [chebyshevThreeDXPrimitive_def, map_mul, MvPolynomial.eval_C, map_mul, map_mul,
    eval_aeval_X, eval_aeval_X, eval_aeval_X]

/-- Explicit value of `chebyshevTAntideriv 0` at `x`: `x`. -/
theorem eval_chebyshevTAntideriv_zero (x : ℝ) :
    (Polynomial.Chebyshev.chebyshevTAntideriv 0).eval x = x := by
  simp [Polynomial.Chebyshev.chebyshevTAntideriv_zero]

/-- Explicit value of `(chebyshevTAntideriv 1).eval x - (chebyshevTAntideriv 1).eval 0`:
`x ^ 2 / 2`. -/
theorem eval_chebyshevTAntideriv_one_sub_zero (x : ℝ) :
    (Polynomial.Chebyshev.chebyshevTAntideriv 1).eval x -
      (Polynomial.Chebyshev.chebyshevTAntideriv 1).eval 0 = x ^ 2 / 2 := by
  simp [Polynomial.Chebyshev.chebyshevTAntideriv_one, Polynomial.Chebyshev.T_two]; ring

/-- Explicit closed-form formula for `chebyshevTAntideriv k` when `k ≥ 2`:
`T_{k+1}(x) / (2 * (k + 1)) - T_{k-1}(x) / (2 * (k - 1))`. -/
theorem eval_chebyshevTAntideriv_of_two_le {k : ℕ} (hk : 2 ≤ k) (x : ℝ) :
    (Polynomial.Chebyshev.chebyshevTAntideriv k).eval x =
      (Polynomial.Chebyshev.T ℝ (k + 1)).eval x / (2 * ((k : ℝ) + 1)) -
        (Polynomial.Chebyshev.T ℝ ↑(k - 1)).eval x / (2 * ((k : ℝ) - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Polynomial.Chebyshev.chebyshevTAntideriv_add_two,
    show (↑(m + 2) + 1 : ℤ) = (↑m + 3 : ℤ) by omega,
    show (↑(m + 2 - 1) : ℤ) = (↑m + 1 : ℤ) by omega]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Nat.cast_add,
    Nat.cast_ofNat]
  have h1 : (m : ℝ) + 2 + 1 ≠ 0 := by positivity
  have h2 : (m : ℝ) + 2 - 1 ≠ 0 := by linarith
  field_simp [h1, h2]; ring

/-- **Unconditional partial derivative identity (`∂_x`) for `chebyshevThreeDXPrimitive`** in
coordinate form: differentiating `t ↦ eval (update P 0 t) (chebyshevThreeDXPrimitive α)` at `P 0`
yields `eval P (C (∏ k, chebyshevNormFactor (α k)) * mvChebyshev ℝ α)`. -/
theorem hasDerivAt_chebyshevThreeDXPrimitive_coord0 (α : Fin 3 → ℕ) (P : Fin 3 → ℝ) :
    HasDerivAt (fun t : ℝ ↦ MvPolynomial.eval (Function.update P 0 t) (chebyshevThreeDXPrimitive α))
      (MvPolynomial.eval P
        (MvPolynomial.C (∏ k : Fin 3, chebyshevNormFactor (α k)) *
          Polynomial.Chebyshev.mvChebyshev ℝ α))
      (P 0) := by
  have hfun : (fun t : ℝ ↦
      MvPolynomial.eval (Function.update P 0 t) (chebyshevThreeDXPrimitive α)) =
      fun t : ℝ ↦ (∏ k : Fin 3, chebyshevNormFactor (α k)) *
        ((Polynomial.Chebyshev.chebyshevTAntideriv (α 0)).eval t *
          (Polynomial.Chebyshev.T ℝ (α 1)).eval (P 1) *
          (Polynomial.Chebyshev.T ℝ (α 2)).eval (P 2)) := by
    ext t; rw [eval_chebyshevThreeDXPrimitive]; simp [Function.update]
  rw [hfun]
  have hd0 := Polynomial.Chebyshev.hasDerivAt_eval_chebyshevTAntideriv (α 0) (P 0)
  have hd1 := ((hd0.mul_const ((Polynomial.Chebyshev.T ℝ (α 1)).eval (P 1))).mul_const
    ((Polynomial.Chebyshev.T ℝ (α 2)).eval (P 2))).const_mul
    (∏ k : Fin 3, chebyshevNormFactor (α k))
  convert hd1 using 1
  rw [map_mul, MvPolynomial.eval_C, Polynomial.Chebyshev.eval_mvChebyshev]
  simp_rw [Fin.prod_univ_three]

private lemma contDiff_eval_poly1D (q : ℝ[X]) (m : WithTop ℕ∞) :
    ContDiff ℝ m (fun t : ℝ ↦ q.eval t) := by
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using q.contDiff_aeval (𝕜 := ℝ) m

theorem contDiff_eval_chebyshevThreeDXPrimitive (α : Fin 3 → ℕ) (m : WithTop ℕ∞) :
    ContDiff ℝ m
      (fun p : EuclideanSpace ℝ (Fin 3) ↦
        MvPolynomial.eval (WithLp.ofLp p) (chebyshevThreeDXPrimitive α)) := by
  have hlin : ContDiff ℝ m (fun p : EuclideanSpace ℝ (Fin 3) ↦ WithLp.ofLp p) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).contDiff
  have hpoly : ContDiff ℝ m
      (fun x : Fin 3 → ℝ ↦ MvPolynomial.eval x (chebyshevThreeDXPrimitive α)) := by
    have heq : (fun x : Fin 3 → ℝ ↦ MvPolynomial.eval x (chebyshevThreeDXPrimitive α)) =
        fun x ↦ (∏ k : Fin 3, chebyshevNormFactor (α k)) *
          ((Polynomial.Chebyshev.chebyshevTAntideriv (α 0)).eval (x 0) *
            (Polynomial.Chebyshev.T ℝ (α 1)).eval (x 1) *
            (Polynomial.Chebyshev.T ℝ (α 2)).eval (x 2)) :=
      funext (eval_chebyshevThreeDXPrimitive α)
    rw [heq]
    have h0 := (contDiff_eval_poly1D (Polynomial.Chebyshev.chebyshevTAntideriv (α 0)) m).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).contDiff
    have h1 := (contDiff_eval_poly1D (Polynomial.Chebyshev.T ℝ (α 1)) m).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).contDiff
    have h2 := (contDiff_eval_poly1D (Polynomial.Chebyshev.T ℝ (α 2)) m).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).contDiff
    exact contDiff_const.mul ((h0.mul h1).mul h2)
  exact hpoly.comp hlin

/-- Directional derivative of `chebyshevThreeDXPrimitive α` along `e₀ = EuclideanSpace.single 0 1`
in `EuclideanSpace ℝ (Fin 3)`. -/
theorem fderiv_chebyshevThreeDXPrimitive_e0 (α : Fin 3 → ℕ) (p : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 3) ↦
        MvPolynomial.eval (WithLp.ofLp q) (chebyshevThreeDXPrimitive α))
      p (EuclideanSpace.single 0 1) =
      MvPolynomial.eval (WithLp.ofLp p)
        (MvPolynomial.C (∏ k : Fin 3, chebyshevNormFactor (α k)) *
          Polynomial.Chebyshev.mvChebyshev ℝ α) := by
  let Φ : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun q ↦ MvPolynomial.eval (WithLp.ofLp q) (chebyshevThreeDXPrimitive α)
  have hdiff : DifferentiableAt ℝ Φ p :=
    ((contDiff_eval_chebyshevThreeDXPrimitive α 1).differentiable one_ne_zero) p
  have haff : HasDerivAt (fun t : ℝ ↦ p + t • EuclideanSpace.single 0 (1 : ℝ))
      (EuclideanSpace.single 0 (1 : ℝ)) (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single 0 (1 : ℝ))).const_add p
  have h0 : HasFDerivAt Φ (fderiv ℝ Φ p) (p + (0 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) := by
    simpa using hdiff.hasFDerivAt
  have hline : HasDerivAt (Φ ∘ fun t : ℝ ↦ p + t • EuclideanSpace.single 0 (1 : ℝ))
      (fderiv ℝ Φ p (EuclideanSpace.single 0 1)) (0 : ℝ) := h0.comp_hasDerivAt (0 : ℝ) haff
  have hcoord : (Φ ∘ fun t : ℝ ↦ p + t • EuclideanSpace.single 0 (1 : ℝ)) =
      fun t : ℝ ↦ MvPolynomial.eval (Function.update (WithLp.ofLp p) 0 (p 0 + t))
        (chebyshevThreeDXPrimitive α) := by
    ext t; exact congrArg (fun x ↦ MvPolynomial.eval x (chebyshevThreeDXPrimitive α))
      (funext fun k ↦ by fin_cases k <;> simp [Function.update])
  have hd0 : HasDerivAt (fun t : ℝ ↦ MvPolynomial.eval (Function.update (WithLp.ofLp p) 0 t)
        (chebyshevThreeDXPrimitive α))
      (MvPolynomial.eval (WithLp.ofLp p)
        (MvPolynomial.C (∏ k : Fin 3, chebyshevNormFactor (α k)) *
          Polynomial.Chebyshev.mvChebyshev ℝ α))
      ((WithLp.ofLp p) 0 + (0 : ℝ)) := by
    simpa [add_zero] using hasDerivAt_chebyshevThreeDXPrimitive_coord0 α (WithLp.ofLp p)
  have hshift : HasDerivAt (fun t : ℝ ↦ (WithLp.ofLp p) 0 + t) 1 (0 : ℝ) := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add ((WithLp.ofLp p) 0)
  have hcomp : HasDerivAt
      (fun t : ℝ ↦ MvPolynomial.eval (Function.update (WithLp.ofLp p) 0 (p 0 + t))
        (chebyshevThreeDXPrimitive α))
      (MvPolynomial.eval (WithLp.ofLp p)
        (MvPolynomial.C (∏ k : Fin 3, chebyshevNormFactor (α k)) *
          Polynomial.Chebyshev.mvChebyshev ℝ α))
      (0 : ℝ) := by
    simpa [Function.comp_def] using HasDerivAt.comp (0 : ℝ) hd0 hshift
  rw [hcoord] at hline; exact hline.unique hcomp

/-- Exact definite integral of `(T ℝ k).eval` from `0` to `x`. -/
theorem integral_zero_to_x_eval_T (k : ℕ) (x : ℝ) :
    ∫ t in (0 : ℝ)..x, (Polynomial.Chebyshev.T ℝ k).eval t =
      (Polynomial.Chebyshev.chebyshevTAntideriv k).eval x -
        (Polynomial.Chebyshev.chebyshevTAntideriv k).eval 0 :=
  Polynomial.Chebyshev.integral_eval_T k 0 x

private lemma eval_T_odd_zero (m : ℕ) :
    (Polynomial.Chebyshev.T ℝ (↑(2 * m + 1) : ℤ)).eval 0 = 0 := by
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  rw [Polynomial.Chebyshev.eval_T_eq_cos_arccos (2 * m + 1) h0, Real.arccos_zero]
  have harg : ((2 * m + 1 : ℕ) : ℝ) * (Real.pi / 2) = Real.pi / 2 + (m : ℝ) * Real.pi := by
    push_cast; ring
  rw [harg, Real.cos_add_nat_mul_pi]; simp

/-- When `k ≥ 2` is even, `chebyshevTAntideriv k` vanishes at `0`, so the formula
`∫ t in 0..x, T_k(t) = T_{k+1}(x) / (2 * (k + 1)) - T_{k-1}(x) / (2 * (k - 1))` holds
exactly. -/
theorem integral_zero_to_x_eval_T_of_even {k : ℕ} (hk2 : 2 ≤ k) (hke : Even k) (x : ℝ) :
    ∫ t in (0 : ℝ)..x, (Polynomial.Chebyshev.T ℝ k).eval t =
      (Polynomial.Chebyshev.T ℝ (k + 1)).eval x / (2 * ((k : ℝ) + 1)) -
        (Polynomial.Chebyshev.T ℝ ↑(k - 1)).eval x / (2 * ((k : ℝ) - 1)) := by
  rw [integral_zero_to_x_eval_T, eval_chebyshevTAntideriv_of_two_le hk2 x,
    eval_chebyshevTAntideriv_of_two_le hk2 0]
  obtain ⟨m, rfl⟩ := hke
  have hm1 : 1 ≤ m := by omega
  rw [show (↑(m + m) + 1 : ℤ) = ↑(2 * m + 1) by omega, eval_T_odd_zero m,
    show (↑(m + m - 1) : ℤ) = ↑(2 * (m - 1) + 1) by omega, eval_T_odd_zero (m - 1)]
  simp

/-- Counterexample showing that for odd `k ≥ 3` (`k = 3`, `x = 0`), the antiderivative formula
without subtracting the value at `0` fails: the integral `∫ t in 0..0, T_3(t)` is `0`, while
`T_4(0) / (2 * (3 + 1)) - T_2(0) / (2 * (3 - 1)) = 3 / 8 ≠ 0`. -/
theorem integral_zero_to_zero_T_three_ne_paperFormula :
    (∫ t in (0 : ℝ)..0, (Polynomial.Chebyshev.T ℝ 3).eval t) ≠
      (Polynomial.Chebyshev.T ℝ 4).eval 0 / (2 * (3 + 1 : ℝ)) -
        (Polynomial.Chebyshev.T ℝ 2).eval 0 / (2 * (3 - 1 : ℝ)) := by
  have hT2 : (Polynomial.Chebyshev.T ℝ 2).eval 0 = -1 := by simp [Polynomial.Chebyshev.T_two]
  have hT3 : (Polynomial.Chebyshev.T ℝ 3).eval 0 = 0 := eval_T_odd_zero 1
  have hT4 : (Polynomial.Chebyshev.T ℝ 4).eval 0 = 1 := by
    have h4 := congrArg (Polynomial.eval (0 : ℝ)) (Polynomial.Chebyshev.T_add_two ℝ (2 : ℤ))
    simp only [show (2 + 2 : ℤ) = 4 by rfl, show (2 + 1 : ℤ) = 3 by rfl,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X] at h4
    linarith
  rw [intervalIntegral.integral_same, hT4, hT2]; norm_num

end ChebyshevBasisAndPrimitives

/-! ### 4. Tensorial `(n + 1)^d` Gauss–Chebyshev and Gauss–Legendre Rules on `[-1, 1]^d` -/

section TensorialQuadrature

/-- 1D Gauss–Chebyshev node on `[-1, 1]`: `cos ((2 * i + 1) / (2 * (n + 1)) * π)`. -/
def gaussChebyshevNode (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  Real.cos ((2 * (i : ℝ) + 1) / (2 * (n + 1 : ℝ)) * Real.pi)

theorem gaussChebyshevNode_def (n : ℕ) (i : Fin (n + 1)) :
    gaussChebyshevNode n i = Real.cos ((2 * (i : ℝ) + 1) / (2 * (n + 1 : ℝ)) * Real.pi) := rfl

@[simp, grind =]
theorem gaussChebyshevNode_apply (n : ℕ) (i : Fin (n + 1)) :
    gaussChebyshevNode n i = Real.cos ((2 * (i : ℝ) + 1) / (2 * (n + 1 : ℝ)) * Real.pi) := rfl

/-- 1D Gauss–Chebyshev weight: `π / (n + 1)`. -/
def gaussChebyshevWeight (n : ℕ) (_ : Fin (n + 1)) : ℝ := Real.pi / (n + 1 : ℝ)

theorem gaussChebyshevWeight_def (n : ℕ) (i : Fin (n + 1)) :
    gaussChebyshevWeight n i = Real.pi / (n + 1 : ℝ) := rfl

@[simp, grind =]
theorem gaussChebyshevWeight_apply (n : ℕ) (i : Fin (n + 1)) :
    gaussChebyshevWeight n i = Real.pi / (n + 1 : ℝ) := rfl

theorem gaussChebyshevWeight_pos (n : ℕ) (i : Fin (n + 1)) : 0 < gaussChebyshevWeight n i := by
  rw [gaussChebyshevWeight_def]; positivity

theorem gaussChebyshevNode_mem_Ioo (n : ℕ) (i : Fin (n + 1)) :
    gaussChebyshevNode n i ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [gaussChebyshevNode_def]
  have hden : (0 : ℝ) < 2 * (n + 1 : ℝ) := by positivity
  have hi : (i : ℝ) + 1 ≤ (n + 1 : ℝ) := by exact_mod_cast i.isLt
  have harg_pos : 0 < (2 * (i : ℝ) + 1) / (2 * (n + 1 : ℝ)) * Real.pi := by positivity
  have harg_lt : (2 * (i : ℝ) + 1) / (2 * (n + 1 : ℝ)) * Real.pi < Real.pi := by
    rw [mul_lt_iff_lt_one_left Real.pi_pos, div_lt_one hden]; linarith
  refine ⟨?_, ?_⟩
  · have hcos := Real.strictAntiOn_cos ⟨harg_pos.le, harg_lt.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ harg_lt
    simpa [Real.cos_pi] using hcos
  · have hcos := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨harg_pos.le, harg_lt.le⟩ harg_pos
    simpa [Real.cos_zero] using hcos

theorem gaussChebyshevNode_mem_Icc (n : ℕ) (i : Fin (n + 1)) :
    gaussChebyshevNode n i ∈ Set.Icc (-1 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self (gaussChebyshevNode_mem_Ioo n i)

/-- Tensorial `(n + 1)^d`-point Gauss–Chebyshev node on `[-1, 1]^d`. -/
def gaussChebyshevCubeNode (d n : ℕ) (idx : Fin d → Fin (n + 1)) : Fin d → ℝ :=
  fun k ↦ gaussChebyshevNode n (idx k)

theorem gaussChebyshevCubeNode_def (d n : ℕ) (idx : Fin d → Fin (n + 1)) :
    gaussChebyshevCubeNode d n idx = fun k ↦ gaussChebyshevNode n (idx k) := rfl

@[simp, grind =]
theorem gaussChebyshevCubeNode_apply (d n : ℕ) (idx : Fin d → Fin (n + 1)) (k : Fin d) :
    gaussChebyshevCubeNode d n idx k = gaussChebyshevNode n (idx k) := rfl

/-- Tensorial `(n + 1)^d`-point Gauss–Chebyshev weight on `[-1, 1]^d`. -/
def gaussChebyshevCubeWeight (d n : ℕ) (idx : Fin d → Fin (n + 1)) : ℝ :=
  ∏ k : Fin d, gaussChebyshevWeight n (idx k)

theorem gaussChebyshevCubeWeight_def (d n : ℕ) (idx : Fin d → Fin (n + 1)) :
    gaussChebyshevCubeWeight d n idx = ∏ k : Fin d, gaussChebyshevWeight n (idx k) := rfl

@[simp, grind =]
theorem gaussChebyshevCubeWeight_apply (d n : ℕ) (idx : Fin d → Fin (n + 1)) :
    gaussChebyshevCubeWeight d n idx = ∏ k : Fin d, gaussChebyshevWeight n (idx k) := rfl

theorem gaussChebyshevCubeNode_mem_refCube (d n : ℕ) (idx : Fin d → Fin (n + 1)) :
    gaussChebyshevCubeNode d n idx ∈ refCube d :=
  mem_refCube_iff.mpr fun k ↦ gaussChebyshevNode_mem_Icc n (idx k)

theorem gaussChebyshevCubeWeight_pos (d n : ℕ) (idx : Fin d → Fin (n + 1)) :
    0 < gaussChebyshevCubeWeight d n idx :=
  Finset.prod_pos fun k _ ↦ gaussChebyshevWeight_pos n (idx k)

/-- The `(n + 1)^d`-point tensorial quadrature grid has cardinality `(n + 1)^d`. -/
theorem card_tensorQuadNodes (d n : ℕ) :
    Fintype.card (Fin d → Fin (n + 1)) = (n + 1) ^ d := by simp

private lemma mvPoly_eval_eq_sum_monomial {d : ℕ} (p : MvPolynomial (Fin d) ℝ) (x : Fin d → ℝ) :
    MvPolynomial.eval x p =
      ∑ s ∈ p.support, p.coeff s * MvPolynomial.eval x (MvPolynomial.monomial s (1 : ℝ)) := by
  conv_lhs => rw [MvPolynomial.as_sum p, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, one_mul]

private lemma sum_gaussChebyshevCubeWeight_mul_monomial (d n : ℕ) (s : Fin d →₀ ℕ)
    (hs : ∑ k : Fin d, s k ≤ 2 * n) :
    ∑ idx : Fin d → Fin (n + 1),
        gaussChebyshevCubeWeight d n idx *
          MvPolynomial.eval (gaussChebyshevCubeNode d n idx) (MvPolynomial.monomial s (1 : ℝ)) =
      ∫ x, MvPolynomial.eval x (MvPolynomial.monomial s (1 : ℝ)) ∂chebyshevCubeMeasure d := by
  have heval_mon : ∀ x : Fin d → ℝ,
      MvPolynomial.eval x (MvPolynomial.monomial s (1 : ℝ)) = ∏ k : Fin d, x k ^ s k := fun x ↦ by
    rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  simp_rw [heval_mon]
  have h1D : ∀ k : Fin d,
      (∑ i : Fin (n + 1), gaussChebyshevWeight n i * gaussChebyshevNode n i ^ s k) =
        ∫ t : ℝ, t ^ s k ∂Polynomial.Chebyshev.measureT := by
    intro k
    have hdeg_le : s k ≤ 2 * n :=
      (Finset.single_le_sum (f := s) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)).trans hs
    have hmem : (Polynomial.X : ℝ[X]) ^ s k ∈ Polynomial.degreeLE ℝ (2 * n) := by
      rw [Polynomial.mem_degreeLE]
      exact (Polynomial.degree_X_pow_le (s k)).trans (WithBot.coe_le_coe.mpr hdeg_le)
    let c : Fin (2 * n + 1) → ℝ :=
      Polynomial.Chebyshev.chebyshevReprCoeff (2 * n) ((Polynomial.X : ℝ[X]) ^ s k) hmem
    have heval : ∀ t : ℝ, t ^ s k =
        ∑ j : Fin (2 * n + 1), c j * (Polynomial.Chebyshev.T ℝ (j : ℕ)).eval t := fun t ↦ by
      have h := Polynomial.Chebyshev.eval_eq_sum_chebyshevReprCoeff_mul_eval_T (d := 2 * n) hmem t
      simpa [c] using h
    have hT : ∀ j : Fin (2 * n + 1),
        (∑ i : Fin (n + 1), gaussChebyshevWeight n i *
            (Polynomial.Chebyshev.T ℝ (j : ℕ)).eval (gaussChebyshevNode n i)) =
          ∫ t : ℝ, (Polynomial.Chebyshev.T ℝ (j : ℕ)).eval t ∂Polynomial.Chebyshev.measureT := by
      intro j
      by_cases hj0 : (j : ℕ) = 0
      · rw [hj0, Nat.cast_zero, Polynomial.Chebyshev.integral_eval_T_real_measureT_zero]
        simp; field_simp
      · have hT_int : ∫ t : ℝ, (Polynomial.Chebyshev.T ℝ (j : ℕ)).eval t
            ∂Polynomial.Chebyshev.measureT = 0 := by
          simpa using Polynomial.Chebyshev.integral_eval_T_real_measureT_of_ne_zero
            (Int.natCast_ne_zero.mpr hj0)
        rw [hT_int]
        simp_rw [gaussChebyshevWeight_def, ← Finset.mul_sum]
        rw [mul_eq_zero]
        right
        have hcos : ∀ i : Fin (n + 1),
            (Polynomial.Chebyshev.T ℝ (j : ℕ)).eval (gaussChebyshevNode n i) =
              Real.cos (((j : ℕ) : ℝ) *
                ((2 * (i : ℝ) + 1) / (2 * (n + 1 : ℝ)) * Real.pi)) := fun i ↦ by
          rw [gaussChebyshevNode_def]; simp [Polynomial.Chebyshev.T_real_cos]
        simp_rw [hcos]
        rw [Fin.sum_univ_eq_sum_range
          (fun i : ℕ ↦ Real.cos (((j : ℕ) : ℝ) *
            ((2 * (i : ℝ) + 1) / (2 * (n + 1 : ℝ)) * Real.pi))) (n + 1)]
        let θ : ℝ := ((j : ℕ) : ℝ) / (2 * (n + 1 : ℝ)) * Real.pi
        have hsin_ne : Real.sin θ ≠ 0 := by
          have hpos : 0 < θ := by dsimp [θ]; positivity
          have hlt : θ < Real.pi := by
            dsimp [θ]
            rw [mul_lt_iff_lt_one_left Real.pi_pos, div_lt_one (by positivity)]
            exact_mod_cast show (j : ℕ) < 2 * (n + 1) by omega
          exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne'
        have hdiff : ∀ i : ℕ, 2 * Real.sin θ * Real.cos ((2 * (i : ℝ) + 1) * θ) =
            Real.sin (2 * ((i + 1 : ℕ) : ℝ) * θ) - Real.sin (2 * (i : ℝ) * θ) := fun i ↦ by
          have h := Real.sin_sub_sin (2 * ((i + 1 : ℕ) : ℝ) * θ) (2 * (i : ℝ) * θ)
          have h1 : (2 * ((i + 1 : ℕ) : ℝ) * θ - 2 * (i : ℝ) * θ) / 2 = θ := by push_cast; ring
          have h2 : (2 * ((i + 1 : ℕ) : ℝ) * θ + 2 * (i : ℝ) * θ) / 2 =
              (2 * (i : ℝ) + 1) * θ := by push_cast; ring
          rw [h1, h2] at h; linarith
        have htele : ∑ i ∈ Finset.range (n + 1),
            2 * Real.sin θ * Real.cos ((2 * (i : ℝ) + 1) * θ) =
            Real.sin (2 * ((n + 1 : ℕ) : ℝ) * θ) - Real.sin (2 * ((0 : ℕ) : ℝ) * θ) := by
          simp_rw [hdiff]
          exact Finset.sum_range_sub (fun i : ℕ ↦ Real.sin (2 * (i : ℝ) * θ)) (n + 1)
        have hmul_eq : ∀ i : ℕ, ((j : ℕ) : ℝ) * ((2 * (i : ℝ) + 1) / (2 * (n + 1 : ℝ)) * Real.pi) =
            (2 * (i : ℝ) + 1) * θ := fun i ↦ by dsimp [θ]; ring
        simp_rw [hmul_eq]
        have hsin_end : Real.sin (2 * ((n + 1 : ℕ) : ℝ) * θ) = 0 := by
          have harg : 2 * ((n + 1 : ℕ) : ℝ) * θ = ((j : ℕ) : ℝ) * Real.pi := by
            dsimp [θ]; push_cast; have hne : (n : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hne]
          rw [harg, Real.sin_nat_mul_pi]
        rw [Nat.cast_zero, mul_zero, zero_mul, Real.sin_zero, sub_zero, hsin_end] at htele
        have hmul2 : (2 * Real.sin θ) * ∑ i ∈ Finset.range (n + 1),
            Real.cos ((2 * (i : ℝ) + 1) * θ) = 0 := by rw [Finset.mul_sum]; exact htele
        exact (mul_eq_zero.mp hmul2).resolve_left (mul_ne_zero two_ne_zero hsin_ne)
    simp_rw [heval]
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _, Finset.sum_comm]
    have hintT : ∀ j ∈ Finset.univ, Integrable
        (fun t : ℝ ↦ c j * (Polynomial.Chebyshev.T ℝ (j : ℕ)).eval t)
        Polynomial.Chebyshev.measureT := fun j _ ↦
      (Polynomial.Chebyshev.integrable_measureT (by fun_prop)).const_mul (c j)
    rw [MeasureTheory.integral_finsetSum _ hintT]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmulc : ∀ i : Fin (n + 1),
        gaussChebyshevWeight n i * (c j * (Polynomial.Chebyshev.T ℝ (j : ℕ)).eval
          (gaussChebyshevNode n i)) =
          c j * (gaussChebyshevWeight n i * (Polynomial.Chebyshev.T ℝ (j : ℕ)).eval
            (gaussChebyshevNode n i)) := fun _ ↦ by ring
    simp_rw [hmulc, ← Finset.mul_sum, hT j, integral_const_mul]
  let g : Fin d → ℝ → ℝ := fun k t ↦ t ^ s k
  calc
    ∑ idx : Fin d → Fin (n + 1),
        gaussChebyshevCubeWeight d n idx * ∏ k : Fin d, gaussChebyshevCubeNode d n idx k ^ s k
        = ∑ idx : Fin d → Fin (n + 1),
            ∏ k : Fin d, gaussChebyshevWeight n (idx k) * gaussChebyshevNode n (idx k) ^ s k := by
          refine Finset.sum_congr rfl fun idx _ ↦ ?_
          rw [gaussChebyshevCubeWeight_apply, ← Finset.prod_mul_distrib]; rfl
    _ = ∏ k : Fin d, ∑ i : Fin (n + 1), gaussChebyshevWeight n i * gaussChebyshevNode n i ^ s k :=
          (Fintype.prod_sum fun k i ↦
            gaussChebyshevWeight n i * gaussChebyshevNode n i ^ s k).symm
    _ = ∏ k : Fin d, ∫ t : ℝ, g k t ∂Polynomial.Chebyshev.measureT :=
          Finset.prod_congr rfl fun k _ ↦ h1D k
    _ = ∫ x, ∏ k : Fin d, g k (x k) ∂chebyshevCubeMeasure d := by
          rw [chebyshevCubeMeasure_def, MeasureTheory.integral_fintype_prod_eq_prod g]

/-- **Polynomial exactness of the `(n + 1)^d`-point tensorial Gauss–Chebyshev rule**:
exact on `MvPolynomial.restrictTotalDegree (Fin d) ℝ (2 * n)` with respect to
`chebyshevCubeMeasure d`. -/
theorem sum_gaussChebyshevCubeWeight_mul_eval (d n : ℕ) {p : MvPolynomial (Fin d) ℝ}
    (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ (2 * n)) :
    ∑ idx : Fin d → Fin (n + 1),
        gaussChebyshevCubeWeight d n idx * MvPolynomial.eval (gaussChebyshevCubeNode d n idx) p =
      ∫ x, MvPolynomial.eval x p ∂chebyshevCubeMeasure d := by
  classical
  have hsupp : ∀ s ∈ p.support, ∑ k : Fin d, s k ≤ 2 * n := fun s hs ↦ by
    have hdeg := (MvPolynomial.mem_restrictTotalDegree (Fin d) (2 * n) p).mp hp
    simpa [Finsupp.sum_fintype] using (MvPolynomial.le_totalDegree hs).trans hdeg
  simp_rw [mvPoly_eval_eq_sum_monomial p, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hint : ∀ s ∈ p.support, Integrable
      (fun x ↦ p.coeff s * MvPolynomial.eval x (MvPolynomial.monomial s (1 : ℝ)))
      (chebyshevCubeMeasure d) := fun s _ ↦
    (integrable_eval_mvPolynomial_chebyshevCubeMeasure _).const_mul (p.coeff s)
  rw [MeasureTheory.integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [integral_const_mul]
  have hmul : ∀ idx : Fin d → Fin (n + 1),
      gaussChebyshevCubeWeight d n idx *
          (p.coeff s * MvPolynomial.eval (gaussChebyshevCubeNode d n idx)
            (MvPolynomial.monomial s (1 : ℝ))) =
        p.coeff s * (gaussChebyshevCubeWeight d n idx *
          MvPolynomial.eval (gaussChebyshevCubeNode d n idx) (MvPolynomial.monomial s (1 : ℝ))) :=
    fun _ ↦ by ring
  simp_rw [hmul, ← Finset.mul_sum]
  rw [sum_gaussChebyshevCubeWeight_mul_monomial d n s (hsupp s hs)]

/-- Scaled tensorial Gauss–Chebyshev rule on a Cartesian box `[a, b]` integrating `p` against the
pushed-forward Chebyshev measure `Measure.map (boxFromRef a b) (chebyshevCubeMeasure d)`. -/
theorem sum_gaussChebyshevBoxWeight_mul_eval (d n : ℕ) {a b : Fin d → ℝ} (hab : ∀ k, a k < b k)
    {p : MvPolynomial (Fin d) ℝ} (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ (2 * n)) :
    ∑ idx : Fin d → Fin (n + 1),
        gaussChebyshevCubeWeight d n idx *
          MvPolynomial.eval (boxFromRef a b (gaussChebyshevCubeNode d n idx)) p =
      ∫ y, MvPolynomial.eval y p ∂Measure.map (boxFromRef a b) (chebyshevCubeMeasure d) := by
  let q : MvPolynomial (Fin d) ℝ :=
    MvPolynomial.aeval (fun k ↦ MvPolynomial.C ((a k + b k) / 2) +
      MvPolynomial.C ((b k - a k) / 2) * MvPolynomial.X k) p
  have hq_deg : q ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ (2 * n) := by
    rw [MvPolynomial.mem_restrictTotalDegree] at hp ⊢
    refine (totalDegree_aeval_le_of_totalDegree_le_one _ (fun k ↦ ?_) p).trans hp
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    rw [← MvPolynomial.smul_eq_C_mul]
    refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
    simp [MvPolynomial.X]
  have hq_eval :
      ∀ x : Fin d → ℝ, MvPolynomial.eval x q = MvPolynomial.eval (boxFromRef a b x) p := by
    intro x
    rw [eval_aeval_mv]
    have heval : (fun k : Fin d ↦ MvPolynomial.eval x (MvPolynomial.C ((a k + b k) / 2) +
        MvPolynomial.C ((b k - a k) / 2) * MvPolynomial.X k)) = boxFromRef a b x := by
      ext k
      simp [boxFromRef_apply]
    rw [heval]
  rw [integral_map_boxFromRef hab (chebyshevCubeMeasure d)]
  simp_rw [← hq_eval]
  exact sum_gaussChebyshevCubeWeight_mul_eval d n hq_deg

/-- 1D Gauss–Legendre node on `[-1, 1]`, mapped from `[0, 1]` via `t ↦ 2 * t - 1`. -/
def gaussLegendreCubeNode1D (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  2 * Quadrature.gaussLegendreUnitNodes n i - 1

theorem gaussLegendreCubeNode1D_def (n : ℕ) (i : Fin (n + 1)) :
    gaussLegendreCubeNode1D n i = 2 * Quadrature.gaussLegendreUnitNodes n i - 1 := rfl

@[simp, grind =]
theorem gaussLegendreCubeNode1D_apply (n : ℕ) (i : Fin (n + 1)) :
    gaussLegendreCubeNode1D n i = 2 * Quadrature.gaussLegendreUnitNodes n i - 1 := rfl

/-- 1D Gauss–Legendre weight on `[-1, 1]`, scaled by `2` from `[0, 1]`. -/
def gaussLegendreCubeWeight1D (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  2 * (Quadrature.gaussLegendreUnitRule n).weights i

theorem gaussLegendreCubeWeight1D_def (n : ℕ) (i : Fin (n + 1)) :
    gaussLegendreCubeWeight1D n i = 2 * (Quadrature.gaussLegendreUnitRule n).weights i := rfl

@[simp, grind =]
theorem gaussLegendreCubeWeight1D_apply (n : ℕ) (i : Fin (n + 1)) :
    gaussLegendreCubeWeight1D n i = 2 * (Quadrature.gaussLegendreUnitRule n).weights i := rfl

theorem gaussLegendreCubeNode1D_mem_Ioo (n : ℕ) (i : Fin (n + 1)) :
    gaussLegendreCubeNode1D n i ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hmem := Quadrature.gaussLegendreUnitNodes_mem_Ioo n i
  rw [gaussLegendreCubeNode1D_def, Set.mem_Ioo]; constructor <;> linarith [hmem.1, hmem.2]

theorem gaussLegendreCubeNode1D_mem_Icc (n : ℕ) (i : Fin (n + 1)) :
    gaussLegendreCubeNode1D n i ∈ Set.Icc (-1 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self (gaussLegendreCubeNode1D_mem_Ioo n i)

theorem gaussLegendreCubeWeight1D_pos (n : ℕ) (i : Fin (n + 1)) :
    0 < gaussLegendreCubeWeight1D n i :=
  mul_pos zero_lt_two (Quadrature.isPositive_gaussLegendreUnitRule n i)

/-- Tensorial `(n + 1)^d`-point Gauss–Legendre node on `[-1, 1]^d`. -/
def gaussLegendreCubeNode (d n : ℕ) (idx : Fin d → Fin (n + 1)) : Fin d → ℝ :=
  fun k ↦ gaussLegendreCubeNode1D n (idx k)

theorem gaussLegendreCubeNode_def (d n : ℕ) (idx : Fin d → Fin (n + 1)) :
    gaussLegendreCubeNode d n idx = fun k ↦ gaussLegendreCubeNode1D n (idx k) := rfl

@[simp, grind =]
theorem gaussLegendreCubeNode_apply (d n : ℕ) (idx : Fin d → Fin (n + 1)) (k : Fin d) :
    gaussLegendreCubeNode d n idx k = gaussLegendreCubeNode1D n (idx k) := rfl

/-- Tensorial `(n + 1)^d`-point Gauss–Legendre weight on `[-1, 1]^d`. -/
def gaussLegendreCubeWeight (d n : ℕ) (idx : Fin d → Fin (n + 1)) : ℝ :=
  ∏ k : Fin d, gaussLegendreCubeWeight1D n (idx k)

theorem gaussLegendreCubeWeight_def (d n : ℕ) (idx : Fin d → Fin (n + 1)) :
    gaussLegendreCubeWeight d n idx = ∏ k : Fin d, gaussLegendreCubeWeight1D n (idx k) := rfl

@[simp, grind =]
theorem gaussLegendreCubeWeight_apply (d n : ℕ) (idx : Fin d → Fin (n + 1)) :
    gaussLegendreCubeWeight d n idx = ∏ k : Fin d, gaussLegendreCubeWeight1D n (idx k) := rfl

theorem gaussLegendreCubeNode_mem_refCube (d n : ℕ) (idx : Fin d → Fin (n + 1)) :
    gaussLegendreCubeNode d n idx ∈ refCube d :=
  mem_refCube_iff.mpr fun k ↦ gaussLegendreCubeNode1D_mem_Icc n (idx k)

theorem gaussLegendreCubeWeight_pos (d n : ℕ) (idx : Fin d → Fin (n + 1)) :
    0 < gaussLegendreCubeWeight d n idx :=
  Finset.prod_pos fun k _ ↦ gaussLegendreCubeWeight1D_pos n (idx k)

private lemma sum_gaussLegendreCubeWeight1D_mul_eval (n : ℕ) {p : ℝ[X]}
    (hp : p.natDegree ≤ 2 * n + 1) :
    ∑ i : Fin (n + 1), gaussLegendreCubeWeight1D n i * p.eval (gaussLegendreCubeNode1D n i) =
      ∫ t in Set.Icc (-1 : ℝ) 1, p.eval t := by
  have hexact := (Quadrature.isExactOfDegree_gaussLegendreUnitRule n).evalInterval_poly
    (-1 : ℝ) 2 hp
  have hinterval : Quadrature.UnitRule.evalInterval (Quadrature.gaussLegendreUnitRule n)
      (-1 : ℝ) 2 (fun t ↦ p.eval t) =
      ∑ i : Fin (n + 1), gaussLegendreCubeWeight1D n i * p.eval (gaussLegendreCubeNode1D n i) := by
    rw [Quadrature.UnitRule.evalInterval_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [smul_eq_mul, Quadrature.gaussLegendreUnitRule_nodes, gaussLegendreCubeWeight1D_def,
      gaussLegendreCubeNode1D_def]
    rw [show (-1 : ℝ) + 2 * Quadrature.gaussLegendreUnitNodes n i =
      2 * Quadrature.gaussLegendreUnitNodes n i - 1 by ring]
    ring
  have hint_eq : (∫ t in (-1 : ℝ)..(-1 + 2), p.eval t) = ∫ t in Set.Icc (-1 : ℝ) 1, p.eval t := by
    rw [show (-1 + 2 : ℝ) = 1 by norm_num, intervalIntegral.integral_of_le (by norm_num),
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
  rw [← hint_eq, ← hexact, hinterval]

private lemma sum_gaussLegendreCubeWeight_mul_monomial (d n : ℕ) (s : Fin d →₀ ℕ)
    (hs : ∑ k : Fin d, s k ≤ 2 * n + 1) :
    ∑ idx : Fin d → Fin (n + 1),
        gaussLegendreCubeWeight d n idx *
          MvPolynomial.eval (gaussLegendreCubeNode d n idx) (MvPolynomial.monomial s (1 : ℝ)) =
      ∫ x in refCube d, MvPolynomial.eval x (MvPolynomial.monomial s (1 : ℝ)) := by
  have heval_mon : ∀ x : Fin d → ℝ,
      MvPolynomial.eval x (MvPolynomial.monomial s (1 : ℝ)) = ∏ k : Fin d, x k ^ s k := fun x ↦ by
    rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  simp_rw [heval_mon]
  have h1D : ∀ k : Fin d,
      (∑ i : Fin (n + 1), gaussLegendreCubeWeight1D n i * gaussLegendreCubeNode1D n i ^ s k) =
        ∫ t in Set.Icc (-1 : ℝ) 1, t ^ s k := by
    intro k
    have hdeg_le : s k ≤ 2 * n + 1 :=
      (Finset.single_le_sum (f := s) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)).trans hs
    simpa only [Polynomial.eval_pow, Polynomial.eval_X] using
      sum_gaussLegendreCubeWeight1D_mul_eval n (p := (Polynomial.X : ℝ[X]) ^ s k)
        (by simpa using hdeg_le)
  have hvol : (volume : Measure (Fin d → ℝ)).restrict (refCube d) =
      Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Set.Icc (-1 : ℝ) 1) := by
    rw [refCube_def, MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  let g : Fin d → ℝ → ℝ := fun k t ↦ t ^ s k
  calc
    ∑ idx : Fin d → Fin (n + 1),
        gaussLegendreCubeWeight d n idx * ∏ k : Fin d, gaussLegendreCubeNode d n idx k ^ s k
        = ∑ idx : Fin d → Fin (n + 1), ∏ k : Fin d,
            gaussLegendreCubeWeight1D n (idx k) * gaussLegendreCubeNode1D n (idx k) ^ s k := by
          refine Finset.sum_congr rfl fun idx _ ↦ ?_
          rw [gaussLegendreCubeWeight_apply, ← Finset.prod_mul_distrib]; rfl
    _ = ∏ k : Fin d, ∑ i : Fin (n + 1),
          gaussLegendreCubeWeight1D n i * gaussLegendreCubeNode1D n i ^ s k :=
          (Fintype.prod_sum fun k i ↦
            gaussLegendreCubeWeight1D n i * gaussLegendreCubeNode1D n i ^ s k).symm
    _ = ∏ k : Fin d, ∫ t in Set.Icc (-1 : ℝ) 1, g k t :=
          Finset.prod_congr rfl fun k _ ↦ h1D k
    _ = ∫ x in refCube d, ∏ k : Fin d, g k (x k) := by
          rw [hvol, MeasureTheory.integral_fintype_prod_eq_prod g]

/-- **Polynomial exactness of the `(n + 1)^d`-point tensorial Gauss–Legendre rule** on `[-1, 1]^d`:
exact on `MvPolynomial.restrictTotalDegree (Fin d) ℝ (2 * n + 1)` (hence on degree `2 * n`) for
Lebesgue measure `volume.restrict (refCube d)`. -/
theorem sum_gaussLegendreCubeWeight_mul_eval (d n : ℕ) {p : MvPolynomial (Fin d) ℝ}
    (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ (2 * n + 1)) :
    ∑ idx : Fin d → Fin (n + 1),
        gaussLegendreCubeWeight d n idx * MvPolynomial.eval (gaussLegendreCubeNode d n idx) p =
      ∫ x in refCube d, MvPolynomial.eval x p := by
  classical
  have hsupp : ∀ s ∈ p.support, ∑ k : Fin d, s k ≤ 2 * n + 1 := fun s hs ↦ by
    have hdeg := (MvPolynomial.mem_restrictTotalDegree (Fin d) (2 * n + 1) p).mp hp
    simpa [Finsupp.sum_fintype] using (MvPolynomial.le_totalDegree hs).trans hdeg
  simp_rw [mvPoly_eval_eq_sum_monomial p, Finset.mul_sum]; rw [Finset.sum_comm]
  have hint : ∀ s ∈ p.support, IntegrableOn
      (fun x ↦ p.coeff s * MvPolynomial.eval x (MvPolynomial.monomial s (1 : ℝ)))
      (refCube d) := fun s _ ↦
    ((continuous_mvEval _).continuousOn.const_mul
      (p.coeff s)).integrableOn_compact (isCompact_refCube d)
  rw [MeasureTheory.integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [integral_const_mul]
  have hmul : ∀ idx : Fin d → Fin (n + 1),
      gaussLegendreCubeWeight d n idx *
          (p.coeff s * MvPolynomial.eval (gaussLegendreCubeNode d n idx)
            (MvPolynomial.monomial s (1 : ℝ))) =
        p.coeff s * (gaussLegendreCubeWeight d n idx *
          MvPolynomial.eval (gaussLegendreCubeNode d n idx) (MvPolynomial.monomial s (1 : ℝ))) :=
    fun _ ↦ by ring
  simp_rw [hmul, ← Finset.mul_sum]
  rw [sum_gaussLegendreCubeWeight_mul_monomial d n s (hsupp s hs)]

end TensorialQuadrature

/-! ### 5. Step (ii): Polyhedral Divergence-Theorem Moment Formula in 3D -/

section PolyhedralMoments

private lemma setIntegral_ofLp_image (S : Set (EuclideanSpace ℝ (Fin 3)))
    (f : (Fin 3 → ℝ) → ℝ) :
    ∫ x in WithLp.ofLp '' S, f x = ∫ p in S, f (WithLp.ofLp p) :=
  (PiLp.volume_preserving_ofLp (Fin 3)).setIntegral_image_emb
    ((WithLp.measurable_ofLp 2 (Fin 3 → ℝ)).measurableEmbedding
      (WithLp.equiv 2 (Fin 3 → ℝ)).injective) f S

private lemma volume_frontier_openPolyhedron_eq_zero {ι : Type*} [Finite ι]
    {ν : ι → EuclideanSpace ℝ (Fin 3)} (hν : ∀ i, ‖ν i‖ = 1) (c : ι → ℝ) :
    volume (frontier (TauCeti.openPolyhedron ν c)) = 0 := by
  have hsub : frontier (TauCeti.openPolyhedron ν c) ⊆
      ⋃ i : ι, TauCeti.polyhedronHyperplane ν c i := by
    rw [TauCeti.frontier_openPolyhedron_eq_iUnion_polyhedronFacet]
    exact Set.iUnion_mono fun i ↦ Set.inter_subset_right
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  let A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) :=
    { carrier := TauCeti.polyhedronHyperplane ν c i
      smul_vsub_vadd_mem' := fun t x y z hx hy hz ↦ by
        simp only [TauCeti.mem_polyhedronHyperplane_iff] at hx hy hz ⊢
        simp only [vsub_eq_sub, vadd_eq_add, inner_add_left, real_inner_smul_left,
          inner_sub_left, hx, hy, hz, sub_self, mul_zero, zero_add] }
  by_cases hne : (A : Set (EuclideanSpace ℝ (Fin 3))).Nonempty
  · refine Measure.addHaar_affineSubspace volume A fun htop ↦ ?_
    obtain ⟨x₀, hx₀⟩ := hne
    have hx_mem : x₀ + ν i ∈ (A : Set (EuclideanSpace ℝ (Fin 3))) := by rw [htop]; trivial
    have hx0 : ⟪x₀, ν i⟫ = c i := hx₀; have hx1 : ⟪x₀ + ν i, ν i⟫ = c i := hx_mem
    rw [inner_add_left, real_inner_self_eq_norm_sq, hν i, hx0] at hx1; linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    change volume (A : Set (EuclideanSpace ℝ (Fin 3))) = 0; rw [hne, measure_empty]

private lemma openPolyhedron_ae_eq_closedPolyhedron {ι : Type*} [Finite ι]
    {ν : ι → EuclideanSpace ℝ (Fin 3)} (hν : ∀ i, ‖ν i‖ = 1) (c : ι → ℝ)
    (hne : (TauCeti.openPolyhedron ν c).Nonempty) :
    TauCeti.openPolyhedron ν c =ᵐ[volume] TauCeti.closedPolyhedron ν c := by
  have hcl : TauCeti.closedPolyhedron ν c =
      TauCeti.openPolyhedron ν c ∪ frontier (TauCeti.openPolyhedron ν c) := by
    rw [← TauCeti.closure_openPolyhedron_eq_closedPolyhedron hne,
      (TauCeti.isOpen_openPolyhedron ν c).frontier_eq, Set.union_sdiff_cancel subset_closure]
  rw [hcl, MeasureTheory.ae_eq_set]
  refine ⟨measure_mono_null (fun _ hx ↦ False.elim (hx.2 (Or.inl hx.1))) measure_empty, ?_⟩
  exact measure_mono_null (fun _ hx ↦ hx.1.resolve_left hx.2)
    (volume_frontier_openPolyhedron_eq_zero hν c)

/-- **Step `(ii)` (open convex polyhedron)**: for any bounded presented open convex polyhedron
`(ν, c)` in `ℝ³` with pairwise distinct unit outer normals and any `C¹` `x`-primitive `Φ` of `φ`
(`∂_{x₀} Φ = φ`), `∫_{openPolyhedron ν c} φ` equals
`∑ i, (ν i 0) * ∫_{polyhedronFacet ν c i} Φ dμHE[2]`. -/
theorem setIntegral_openPolyhedron_coord0_primitive {ι : Type*} [Fintype ι]
    {ν : ι → EuclideanSpace ℝ (Fin 3)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ)
    (hbdd : Bornology.IsBounded (TauCeti.openPolyhedron ν c))
    {φ Φ : (Fin 3 → ℝ) → ℝ}
    (hΦ : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 3) ↦ Φ (WithLp.ofLp p)))
    (hderiv : ∀ p : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 3) ↦ Φ (WithLp.ofLp q)) p
        (EuclideanSpace.single 0 1) = φ (WithLp.ofLp p)) :
    ∫ x in WithLp.ofLp '' TauCeti.openPolyhedron ν c, φ x =
      ∑ i : ι, (ν i 0) *
        ∫ p in TauCeti.polyhedronFacet ν c i, Φ (WithLp.ofLp p) ∂μHE[2] := by
  have hgg := TauCeti.setIntegral_openPolyhedron_fderiv_apply hν hdist c hbdd hΦ
    (EuclideanSpace.single 0 1)
  rw [show Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1 = 2 by
    rw [finrank_euclideanSpace_fin]] at hgg
  have hlhs : ∫ x in WithLp.ofLp '' TauCeti.openPolyhedron ν c, φ x =
      ∫ p in TauCeti.openPolyhedron ν c,
        fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 3) ↦ Φ (WithLp.ofLp q)) p
          (EuclideanSpace.single 0 1) := by
    rw [setIntegral_ofLp_image]
    exact setIntegral_congr_fun (TauCeti.isOpen_openPolyhedron ν c).measurableSet
      fun p _ ↦ (hderiv p).symm
  rw [hlhs, hgg]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [EuclideanSpace.inner_single_left]

/-- **Step `(ii)` (closed convex polyhedron)**: since `frontier (openPolyhedron ν c)` has 3D
Lebesgue measure `0`, when `openPolyhedron ν c` is nonempty the closed polyhedron moment equals the
exact same facet surface-integral sum. -/
theorem setIntegral_closedPolyhedron_coord0_primitive {ι : Type*} [Fintype ι]
    {ν : ι → EuclideanSpace ℝ (Fin 3)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ)
    (hne : (TauCeti.openPolyhedron ν c).Nonempty)
    (hbdd : Bornology.IsBounded (TauCeti.openPolyhedron ν c))
    {φ Φ : (Fin 3 → ℝ) → ℝ}
    (hΦ : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 3) ↦ Φ (WithLp.ofLp p)))
    (hderiv : ∀ p : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 3) ↦ Φ (WithLp.ofLp q)) p
        (EuclideanSpace.single 0 1) = φ (WithLp.ofLp p)) :
    ∫ x in WithLp.ofLp '' TauCeti.closedPolyhedron ν c, φ x =
      ∑ i : ι, (ν i 0) *
        ∫ p in TauCeti.polyhedronFacet ν c i, Φ (WithLp.ofLp p) ∂μHE[2] := by
  rw [setIntegral_ofLp_image,
    setIntegral_congr_set (openPolyhedron_ae_eq_closedPolyhedron hν c hne).symm,
    ← setIntegral_ofLp_image]
  exact setIntegral_openPolyhedron_coord0_primitive hν hdist c hbdd hΦ hderiv

/-- **Step `(ii)` (nonconvex / multiply-connected polyhedral unions)**: for any finite family `K` of
pairwise disjoint bounded open convex polyhedra in `ℝ³` (covering nonconvex and multiply-connected
polyhedral elements decomposed into convex cells), the Lebesgue moment of `φ` over
`⋃ a ∈ K, WithLp.ofLp '' openPolyhedron (ν a) (c a)` equals the sum of facet integrals over all
cells. -/
theorem setIntegral_biUnion_polyhedra_coord0_primitive {α : Type*} {ι : α → Type*}
    [∀ a, Fintype (ι a)] (K : Finset α)
    (ν : ∀ a, ι a → EuclideanSpace ℝ (Fin 3)) (c : ∀ a, ι a → ℝ)
    (hν : ∀ a ∈ K, ∀ i, ‖ν a i‖ = 1)
    (hdist : ∀ a ∈ K, Pairwise fun i j ↦ ν a i ≠ ν a j)
    (hbdd : ∀ a ∈ K, Bornology.IsBounded (TauCeti.openPolyhedron (ν a) (c a)))
    (hdisj : (K : Set α).Pairwise
      (fun a b ↦ Disjoint (TauCeti.openPolyhedron (ν a) (c a))
        (TauCeti.openPolyhedron (ν b) (c b))))
    {φ Φ : (Fin 3 → ℝ) → ℝ}
    (hΦ : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 3) ↦ Φ (WithLp.ofLp p)))
    (hderiv : ∀ p : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 3) ↦ Φ (WithLp.ofLp q)) p
        (EuclideanSpace.single 0 1) = φ (WithLp.ofLp p)) :
    ∫ x in ⋃ a ∈ K, WithLp.ofLp '' TauCeti.openPolyhedron (ν a) (c a), φ x =
      ∑ a ∈ K, ∑ i : ι a, (ν a i 0) *
        ∫ p in TauCeti.polyhedronFacet (ν a) (c a) i, Φ (WithLp.ofLp p) ∂μHE[2] := by
  have himg : (⋃ a ∈ K, WithLp.ofLp '' TauCeti.openPolyhedron (ν a) (c a)) =
      WithLp.ofLp '' (⋃ a ∈ K, TauCeti.openPolyhedron (ν a) (c a)) := by
    ext x; simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
    exact ⟨fun ⟨a, ha, p, hp, hpx⟩ ↦ ⟨p, ⟨a, ha, hp⟩, hpx⟩,
      fun ⟨p, ⟨a, ha, hp⟩, hpx⟩ ↦ ⟨a, ha, p, hp, hpx⟩⟩
  have hφ_cont : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ φ (WithLp.ofLp p)) := by
    rw [show (fun p : EuclideanSpace ℝ (Fin 3) ↦ φ (WithLp.ofLp p)) =
        fun p ↦ fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 3) ↦ Φ (WithLp.ofLp q)) p
          (EuclideanSpace.single 0 1) from funext fun p ↦ (hderiv p).symm]
    exact (hΦ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hint : ∀ a ∈ K, IntegrableOn (fun p ↦ φ (WithLp.ofLp p))
      (TauCeti.openPolyhedron (ν a) (c a)) := fun a ha ↦
    (hφ_cont.continuousOn.integrableOn_compact (hbdd a ha).isCompact_closure).mono_set
      subset_closure
  rw [himg, setIntegral_ofLp_image,
    integral_biUnion_finset K (fun a _ ↦ (TauCeti.isOpen_openPolyhedron (ν a) (c a)).measurableSet)
      hdisj hint]
  exact Finset.sum_congr rfl fun a ha ↦ by
    rw [← setIntegral_ofLp_image]
    exact setIntegral_openPolyhedron_coord0_primitive (hν a ha) (hdist a ha) (c a) (hbdd a ha)
      hΦ hderiv

/-- Internal-facet cancellation: if two adjacent cells have opposite unit outer normals
`ν₁ = -ν₂` on an identical shared facet `Γ`, their two facet flux contributions sum to `0`. -/
theorem shared_facet_flux_cancel {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν₁ ν₂ : EuclideanSpace ℝ (Fin 3)} (hopp : ν₁ = -ν₂) (g : EuclideanSpace ℝ (Fin 3) → ℝ) :
    (ν₁ 0) * (∫ p in F, g p ∂μHE[2]) + (ν₂ 0) * (∫ p in F, g p ∂μHE[2]) = 0 := by
  rw [hopp, PiLp.neg_apply]; ring

/-- **Specialization to the 3D orthonormal product Chebyshev basis** on a bounded open convex
polyhedron: the Lebesgue moment of `orthonormalMvChebyshev 3 n α` equals the facet sum of
`chebyshevThreeDXPrimitive α.1`. -/
theorem setIntegral_openPolyhedron_orthonormalMvChebyshev {ι : Type*} [Fintype ι]
    {ν : ι → EuclideanSpace ℝ (Fin 3)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ)
    (hbdd : Bornology.IsBounded (TauCeti.openPolyhedron ν c))
    (n : ℕ) (α : {α : Fin 3 → ℕ // ∑ k, α k ≤ n}) :
    ∫ x in WithLp.ofLp '' TauCeti.openPolyhedron ν c,
        MvPolynomial.eval x (orthonormalMvChebyshev 3 n α) =
      ∑ i : ι, (ν i 0) *
        ∫ p in TauCeti.polyhedronFacet ν c i,
          MvPolynomial.eval (WithLp.ofLp p) (chebyshevThreeDXPrimitive α.1) ∂μHE[2] := by
  rw [orthonormalMvChebyshev_def]
  exact setIntegral_openPolyhedron_coord0_primitive
    (φ := fun x ↦ MvPolynomial.eval x (MvPolynomial.C (∏ k : Fin 3, chebyshevNormFactor (α.1 k)) *
      Polynomial.Chebyshev.mvChebyshev ℝ α.1))
    (Φ := fun x ↦ MvPolynomial.eval x (chebyshevThreeDXPrimitive α.1))
    hν hdist c hbdd (contDiff_eval_chebyshevThreeDXPrimitive α.1 1)
    (fderiv_chebyshevThreeDXPrimitive_e0 α.1)

/-- **Specialization to the 3D orthonormal product Chebyshev basis** on a bounded nonempty closed
convex polyhedron. -/
theorem setIntegral_closedPolyhedron_orthonormalMvChebyshev {ι : Type*} [Fintype ι]
    {ν : ι → EuclideanSpace ℝ (Fin 3)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ)
    (hne : (TauCeti.openPolyhedron ν c).Nonempty)
    (hbdd : Bornology.IsBounded (TauCeti.openPolyhedron ν c))
    (n : ℕ) (α : {α : Fin 3 → ℕ // ∑ k, α k ≤ n}) :
    ∫ x in WithLp.ofLp '' TauCeti.closedPolyhedron ν c,
        MvPolynomial.eval x (orthonormalMvChebyshev 3 n α) =
      ∑ i : ι, (ν i 0) *
        ∫ p in TauCeti.polyhedronFacet ν c i,
          MvPolynomial.eval (WithLp.ofLp p) (chebyshevThreeDXPrimitive α.1) ∂μHE[2] := by
  rw [orthonormalMvChebyshev_def]
  exact setIntegral_closedPolyhedron_coord0_primitive
    (φ := fun x ↦ MvPolynomial.eval x (MvPolynomial.C (∏ k : Fin 3, chebyshevNormFactor (α.1 k)) *
      Polynomial.Chebyshev.mvChebyshev ℝ α.1))
    (Φ := fun x ↦ MvPolynomial.eval x (chebyshevThreeDXPrimitive α.1))
    hν hdist c hne hbdd (contDiff_eval_chebyshevThreeDXPrimitive α.1 1)
    (fderiv_chebyshevThreeDXPrimitive_e0 α.1)

/-- **Specialization to the 3D orthonormal product Chebyshev basis** on a finite union of
pairwise disjoint bounded open convex polyhedra (covering nonconvex and multiply-connected
polyhedral domains). -/
theorem setIntegral_biUnion_polyhedra_orthonormalMvChebyshev {α_idx : Type*}
    {ι : α_idx → Type*} [∀ a, Fintype (ι a)] (K : Finset α_idx)
    (ν : ∀ a, ι a → EuclideanSpace ℝ (Fin 3)) (c : ∀ a, ι a → ℝ)
    (hν : ∀ a ∈ K, ∀ i, ‖ν a i‖ = 1)
    (hdist : ∀ a ∈ K, Pairwise fun i j ↦ ν a i ≠ ν a j)
    (hbdd : ∀ a ∈ K, Bornology.IsBounded (TauCeti.openPolyhedron (ν a) (c a)))
    (hdisj : (K : Set α_idx).Pairwise
      (fun a b ↦ Disjoint (TauCeti.openPolyhedron (ν a) (c a))
        (TauCeti.openPolyhedron (ν b) (c b))))
    (n : ℕ) (α : {α : Fin 3 → ℕ // ∑ k, α k ≤ n}) :
    ∫ x in ⋃ a ∈ K, WithLp.ofLp '' TauCeti.openPolyhedron (ν a) (c a),
        MvPolynomial.eval x (orthonormalMvChebyshev 3 n α) =
      ∑ a ∈ K, ∑ i : ι a, (ν a i 0) *
        ∫ p in TauCeti.polyhedronFacet (ν a) (c a) i,
          MvPolynomial.eval (WithLp.ofLp p) (chebyshevThreeDXPrimitive α.1) ∂μHE[2] := by
  rw [orthonormalMvChebyshev_def]
  exact setIntegral_biUnion_polyhedra_coord0_primitive K ν c hν hdist hbdd hdisj
    (φ := fun x ↦ MvPolynomial.eval x (MvPolynomial.C (∏ k : Fin 3, chebyshevNormFactor (α.1 k)) *
      Polynomial.Chebyshev.mvChebyshev ℝ α.1))
    (Φ := fun x ↦ MvPolynomial.eval x (chebyshevThreeDXPrimitive α.1))
    (contDiff_eval_chebyshevThreeDXPrimitive α.1 1)
    (fderiv_chebyshevThreeDXPrimitive_e0 α.1)

end PolyhedralMoments

end Papers.arxiv_2502_03446

end
