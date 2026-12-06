module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Probst, Cornelia Schneider,
   "Improved universal approximation with neural networks studied via affine-invariant subspaces
   of $L_2(\mathbb{R}^n)$", arXiv:2504.02445 (v1), https://arxiv.org/abs/2504.02445v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Interval.Finset.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.BigOperators
public import Mathlib.Data.EReal.Operations
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Data.Rat.Encodable
import Mathlib.Logic.Encodable.Pi
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Measure-Theoretic Foundations and Rational General Linear Orbits on $\mathbb{R}^n$

This module formalizes the measure-theoretic results in Section 2 of Samuel Probst and Cornelia
Schneider, *"Improved universal approximation with neural networks studied via affine-invariant
subspaces of $L_2(\mathbb{R}^n)$"* (`arXiv:2504.02445v1`), proved unconditionally in Lean with
standard axioms across all dimensions $n \in \mathbb{N}$.

Working on the canonical Euclidean carrier `EuclideanSpace ℝ (Fin n)` equipped with the
$2$-norm, open balls `Metric.ball`, and $n$-dimensional Lebesgue `volume`, we develop:

1. Continuous linear equivalence actions of $\mathrm{GL}(n, \mathbb{R})$ and
   $\mathrm{GL}(n, \mathbb{Q})$ on $\mathbb{R}^n$, together with determinant, Hilbert-space
   adjoint/transpose, and Lebesgue volume-scaling identities.
2. The Lebesgue density theorem along open Euclidean balls of shrinking positive radius.
3. A transitive intersection-measure lower bound for finite chains of measurable sets, formulated
   in `EReal` (as well as `Measure.real` under finiteness guards) so subtraction is never
   truncated.
4. Simultaneous volume and overlap approximation of Euclidean open balls under the action of
   $\mathrm{GL}(n, \mathbb{Q})$.
5. Full Lebesgue measure (almost-everywhere equality to $\mathbb{R}^n$) of the rational general
   linear orbit $\mathrm{GL}(n, \mathbb{Q}) \cdot A$ of any measurable set $A \subseteq
   \mathbb{R}^n$ of positive measure, together with sharpness witnesses on null sets.

## Main declarations

* `Papers.arxiv_2504_02445.glTranspose`: transpose operation on
  `Matrix.GeneralLinearGroup (Fin n) R`.
* `Papers.arxiv_2504_02445.glRealEquiv`: action of `Matrix.GeneralLinearGroup (Fin n) ℝ` on
  `EuclideanSpace ℝ (Fin n)` as a continuous linear equivalence.
* `Papers.arxiv_2504_02445.glRatToReal` and `Papers.arxiv_2504_02445.glRatEquiv`: cast of
  rational invertible matrices to $\mathrm{GL}(n, \mathbb{R})$ and induced Euclidean action.
* `Papers.arxiv_2504_02445.lebesgue_density` and
  `Papers.arxiv_2504_02445.lebesgue_density_ennreal`: Lebesgue density theorem on open balls.
* `Papers.arxiv_2504_02445.intersection_volume_transitive`,
  `Papers.arxiv_2504_02445.intersection_volume_transitive_real`, and
  `Papers.arxiv_2504_02445.intersection_volume_four_pos`: transitive finite-chain intersection
  volume bounds.
* `Papers.arxiv_2504_02445.exists_glRat_ball_volume_approx`: approximation of open-ball volume
  and overlap by a rational invertible matrix.
* `Papers.arxiv_2504_02445.glRatOrbit`, `Papers.arxiv_2504_02445.aeEqSet`, and
  `Papers.arxiv_2504_02445.glRatOrbit_ae_eq_univ`: full-measure orbit theorem for
  $\mathrm{GL}(n, \mathbb{Q})$.

## Source correspondence

* Section 2, Theorem 4 $\leftrightarrow$
  `lebesgue_density`, `lebesgue_density_ennreal`, `lebesgue_density_ae_imp`,
  `lebesgue_density_ennreal_ae_imp`.
* Section 2, Lemma 5 $\leftrightarrow$
  `intersection_volume_transitive`, `intersection_volume_transitive_real`,
  `intersection_volume_four_pos`.
* Section 2, Lemma 6 $\leftrightarrow$
  `exists_glRat_ball_volume_approx`.
* Section 2, Theorem 7 $\leftrightarrow$
  `glRatOrbit_ae_eq_univ`, `glRatOrbit_eventuallyEq_univ`, `volume_compl_glRatOrbit_eq_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace Papers.arxiv_2504_02445

/-! ### 1. General linear group actions, transpose/adjoint, and volume scaling -/

/-- The transpose of an invertible $n \times n$ matrix over a commutative ring $R$, viewed as an
element of `Matrix.GeneralLinearGroup (Fin n) R`. -/
def glTranspose {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix.GeneralLinearGroup (Fin n) R) : Matrix.GeneralLinearGroup (Fin n) R :=
  (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin n) M).unop

theorem glTranspose_def {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix.GeneralLinearGroup (Fin n) R) :
    glTranspose M = (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin n) M).unop := by rfl

@[simp, grind =]
theorem val_glTranspose {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix.GeneralLinearGroup (Fin n) R) :
    (glTranspose M : Matrix (Fin n) (Fin n) R) = (M : Matrix (Fin n) (Fin n) R).transpose := by rfl

@[simp, grind =]
theorem glTranspose_glTranspose {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix.GeneralLinearGroup (Fin n) R) : glTranspose (glTranspose M) = M := by
  ext i j; rfl

/-- `glTranspose` is an involution on `Matrix.GeneralLinearGroup (Fin n) R`. -/
theorem glTranspose_involutive {n : ℕ} {R : Type*} [CommRing R] :
    Function.Involutive (glTranspose (n := n) (R := R)) := glTranspose_glTranspose

/-- `glTranspose` is bijective on `Matrix.GeneralLinearGroup (Fin n) R`. -/
theorem glTranspose_bijective {n : ℕ} {R : Type*} [CommRing R] :
    Function.Bijective (glTranspose (n := n) (R := R)) := glTranspose_involutive.bijective

@[simp, grind =]
theorem glTranspose_one {n : ℕ} {R : Type*} [CommRing R] :
    glTranspose (1 : Matrix.GeneralLinearGroup (Fin n) R) = 1 := Units.ext Matrix.transpose_one

/-- Transpose reverses multiplication in `Matrix.GeneralLinearGroup (Fin n) R`. -/
theorem glTranspose_mul {n : ℕ} {R : Type*} [CommRing R]
    (M N : Matrix.GeneralLinearGroup (Fin n) R) :
    glTranspose (M * N) = glTranspose N * glTranspose M :=
  Units.ext (Matrix.transpose_mul (M : Matrix (Fin n) (Fin n) R) (N : Matrix (Fin n) (Fin n) R))

/-- Transpose commutes with group inversion in `Matrix.GeneralLinearGroup (Fin n) R`. -/
theorem glTranspose_inv {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix.GeneralLinearGroup (Fin n) R) : glTranspose M⁻¹ = (glTranspose M)⁻¹ := by
  apply mul_left_cancel (a := glTranspose M)
  rw [← glTranspose_mul, inv_mul_cancel, glTranspose_one, mul_inv_cancel]

private def glRealLinearEquiv {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearEquiv.ofLinearMap
    (Matrix.toEuclideanLin (M : Matrix (Fin n) (Fin n) ℝ))
    (Matrix.toEuclideanLin (↑M⁻¹ : Matrix (Fin n) (Fin n) ℝ))
    (by rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.toLin_mul, Units.mul_inv,
      Matrix.toLin_one])
    (by rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.toLin_mul, Units.inv_mul,
      Matrix.toLin_one])

/-- The continuous linear equivalence of `EuclideanSpace ℝ (Fin n)` induced by an invertible real
matrix `M : Matrix.GeneralLinearGroup (Fin n) ℝ`. -/
def glRealEquiv {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (glRealLinearEquiv M).toContinuousLinearEquiv

theorem glRealEquiv_def {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    (glRealEquiv M : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
      Matrix.toEuclideanLin (M : Matrix (Fin n) (Fin n) ℝ) := by rfl

@[simp, grind =]
theorem glRealEquiv_apply {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    glRealEquiv M x = Matrix.toEuclideanLin (M : Matrix (Fin n) (Fin n) ℝ) x := by rfl

@[simp, grind =]
theorem glRealEquiv_symm_apply {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (glRealEquiv M).symm x = Matrix.toEuclideanLin (↑M⁻¹ : Matrix (Fin n) (Fin n) ℝ) x := by rfl

/-- Inversion in `Matrix.GeneralLinearGroup (Fin n) ℝ` corresponds to `.symm` of `glRealEquiv`. -/
theorem glRealEquiv_inv {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    glRealEquiv M⁻¹ = (glRealEquiv M).symm := by ext x; rfl

@[simp, grind =]
theorem glRealEquiv_one {n : ℕ} :
    glRealEquiv (1 : Matrix.GeneralLinearGroup (Fin n) ℝ) =
      ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)) := by
  ext x; simp [glRealEquiv_apply, Matrix.toEuclideanLin_eq_toLin_orthonormal]

/-- Matrix multiplication corresponds to composition of `glRealEquiv` equivalences. -/
theorem glRealEquiv_mul {n : ℕ} (M N : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    glRealEquiv (M * N) = (glRealEquiv N).trans (glRealEquiv M) := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  refine ContinuousLinearEquiv.ext (funext fun x ↦ ?_)
  simp only [ContinuousLinearEquiv.trans_apply, glRealEquiv_apply]
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.GeneralLinearGroup.coe_mul,
    Matrix.toLin_mul b b b]
  rfl

/-- Pointwise composition formula for `glRealEquiv (M * N)`. -/
theorem glRealEquiv_mul_apply {n : ℕ} (M N : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    glRealEquiv (M * N) x = glRealEquiv M (glRealEquiv N x) := by
  rw [glRealEquiv_mul, ContinuousLinearEquiv.trans_apply]

/-- The linear-map determinant of `glRealEquiv M` agrees with the matrix determinant of `M`. -/
@[simp, grind =]
theorem det_glRealEquiv {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    LinearMap.det (glRealEquiv M).toLinearEquiv.toLinearMap =
      (M : Matrix (Fin n) (Fin n) ℝ).det := by
  change LinearMap.det (Matrix.toEuclideanLin (M : Matrix (Fin n) (Fin n) ℝ)) = _
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]

/-- The Hilbert-space adjoint of `glRealEquiv M` as a continuous linear map is `glRealEquiv` of
the transposed matrix `glTranspose M`. -/
theorem adjoint_glRealEquiv {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    ContinuousLinearMap.adjoint
        (glRealEquiv M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
      (glRealEquiv (glTranspose M) :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) := by
  ext x i
  have hadj :
      ((glRealEquiv M :
          EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).adjoint :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      Matrix.toEuclideanLin (M : Matrix (Fin n) (Fin n) ℝ).conjTranspose := by
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]; rfl
  have hlin := LinearMap.congr_fun hadj x
  have hct : (M : Matrix (Fin n) (Fin n) ℝ).conjTranspose =
      (glTranspose M : Matrix (Fin n) (Fin n) ℝ) := by
    ext r c; simp [Matrix.conjTranspose_apply, val_glTranspose]
  rw [hct] at hlin
  exact congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hlin

/-- `glRealEquiv M` scales the $n$-dimensional Lebesgue `volume` of any set $S \subseteq
\mathbb{R}^n$ by $|\det M|$ in all dimensions $n \in \mathbb{N}$ (including $n = 0$). -/
@[grind =]
theorem volume_image_glRealEquiv {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    volume (glRealEquiv M '' S) =
      ENNReal.ofReal |(M : Matrix (Fin n) (Fin n) ℝ).det| * volume S := by
  rw [Measure.addHaar_image_continuousLinearEquiv volume (glRealEquiv M) S, det_glRealEquiv]

/-- Real-valued Lebesgue volume scaling under `glRealEquiv M` for any set $S$ of finite volume. -/
theorem volume_real_image_glRealEquiv {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : volume S ≠ ⊤) :
    volume.real (glRealEquiv M '' S) =
      |(M : Matrix (Fin n) (Fin n) ℝ).det| * volume.real S := by
  rw [measureReal_def, volume_image_glRealEquiv, ← ENNReal.ofReal_toReal hS,
    ← ENNReal.ofReal_mul (abs_nonneg _),
    ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg), ← measureReal_def]

/-- Measurability of sets is preserved under images by `glRealEquiv M`. -/
theorem measurableSet_image_glRealEquiv {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S) :
    MeasurableSet (glRealEquiv M '' S) :=
  (glRealEquiv M).toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr hS

/-- Lebesgue (`volume`) null-measurability of sets is preserved under images by
`glRealEquiv M`. -/
theorem nullMeasurableSet_image_glRealEquiv {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : NullMeasurableSet S volume) :
    NullMeasurableSet (glRealEquiv M '' S) volume := by
  obtain ⟨T, hTS, hTm, hTae⟩ := hS.exists_measurable_subset_ae_eq
  have hdiff0 : volume (S \ T) = 0 :=
    measure_mono_null Set.subset_union_right (measure_symmDiff_eq_zero_iff.mpr hTae)
  have him_diff : (glRealEquiv M '' S) \ (glRealEquiv M '' T) ⊆ glRealEquiv M '' (S \ T) := by
    rintro y ⟨⟨x, hxS, rfl⟩, hyT⟩
    exact ⟨x, ⟨hxS, fun hxT ↦ hyT ⟨x, hxT, rfl⟩⟩, rfl⟩
  have hnull : volume ((glRealEquiv M '' S) \ (glRealEquiv M '' T)) = 0 := by
    refine measure_mono_null him_diff ?_
    rw [volume_image_glRealEquiv, hdiff0, mul_zero]
  have him_ae : glRealEquiv M '' T =ᵐ[volume] glRealEquiv M '' S := by
    rw [← measure_symmDiff_eq_zero_iff, symmDiff_def,
      Set.sdiff_eq_empty.mpr (Set.image_mono hTS), Set.empty_union]
    exact hnull
  exact (measurableSet_image_glRealEquiv M hTm).nullMeasurableSet.congr him_ae

/-- Canonical embedding of rational invertible matrices `Matrix.GeneralLinearGroup (Fin n) ℚ` into
real invertible matrices `Matrix.GeneralLinearGroup (Fin n) ℝ`. -/
def glRatToReal {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℚ) :
    Matrix.GeneralLinearGroup (Fin n) ℝ :=
  Units.map (RingHom.mapMatrix (Rat.castHom ℝ)).toMonoidHom M

theorem glRatToReal_def {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℚ) :
    glRatToReal M = Units.map (RingHom.mapMatrix (Rat.castHom ℝ)).toMonoidHom M := by rfl

@[simp, grind =]
theorem val_glRatToReal {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℚ) :
    (glRatToReal M : Matrix (Fin n) (Fin n) ℝ) =
      (M : Matrix (Fin n) (Fin n) ℚ).map (Rat.castHom ℝ) := by rfl

@[simp, grind =]
theorem glRatToReal_apply {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℚ) (i j : Fin n) :
    (glRatToReal M : Matrix (Fin n) (Fin n) ℝ) i j =
      ((M : Matrix (Fin n) (Fin n) ℚ) i j : ℝ) := by rfl

@[simp, grind =]
theorem glRatToReal_one {n : ℕ} :
    glRatToReal (1 : Matrix.GeneralLinearGroup (Fin n) ℚ) = 1 := by exact map_one _

@[simp, grind =]
theorem glRatToReal_mul {n : ℕ} (M N : Matrix.GeneralLinearGroup (Fin n) ℚ) :
    glRatToReal (M * N) = glRatToReal M * glRatToReal N := by exact map_mul _ M N

@[simp, grind =]
theorem glRatToReal_inv {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℚ) :
    glRatToReal M⁻¹ = (glRatToReal M)⁻¹ := by exact map_inv _ M

@[simp, grind =]
theorem glRatToReal_transpose {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℚ) :
    glRatToReal (glTranspose M) = glTranspose (glRatToReal M) := by ext i j; rfl

@[grind =]
theorem det_glRatToReal {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℚ) :
    (glRatToReal M : Matrix (Fin n) (Fin n) ℝ).det =
      (((M : Matrix (Fin n) (Fin n) ℚ).det : ℚ) : ℝ) := by
  rw [val_glRatToReal]
  simpa [RingHom.mapMatrix_apply] using
    (RingHom.map_det (Rat.castHom ℝ) (M : Matrix (Fin n) (Fin n) ℚ)).symm

/-- Action of a rational invertible matrix `M : Matrix.GeneralLinearGroup (Fin n) ℚ` on
`EuclideanSpace ℝ (Fin n)` as a continuous linear equivalence. -/
def glRatEquiv {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℚ) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  glRealEquiv (glRatToReal M)

theorem glRatEquiv_def {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℚ) :
    glRatEquiv M = glRealEquiv (glRatToReal M) := by rfl

@[simp, grind =]
theorem glRatEquiv_apply {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℚ)
    (x : EuclideanSpace ℝ (Fin n)) :
    glRatEquiv M x =
      Matrix.toEuclideanLin (glRatToReal M : Matrix (Fin n) (Fin n) ℝ) x := by rfl

@[simp, grind =]
theorem glRatEquiv_symm_apply {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℚ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (glRatEquiv M).symm x =
      Matrix.toEuclideanLin (↑(glRatToReal M)⁻¹ : Matrix (Fin n) (Fin n) ℝ) x := by rfl

/-- Group inversion in `Matrix.GeneralLinearGroup (Fin n) ℚ` corresponds to `.symm` of
`glRatEquiv`. -/
theorem glRatEquiv_inv {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℚ) :
    glRatEquiv M⁻¹ = (glRatEquiv M).symm := by
  rw [glRatEquiv_def, glRatToReal_inv, glRealEquiv_inv, ← glRatEquiv_def]

@[simp, grind =]
theorem glRatEquiv_one {n : ℕ} :
    glRatEquiv (1 : Matrix.GeneralLinearGroup (Fin n) ℚ) =
      ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)) := by
  rw [glRatEquiv_def, glRatToReal_one, glRealEquiv_one]

/-- Multiplication in `Matrix.GeneralLinearGroup (Fin n) ℚ` corresponds to composition of
`glRatEquiv` equivalences. -/
theorem glRatEquiv_mul {n : ℕ} (M N : Matrix.GeneralLinearGroup (Fin n) ℚ) :
    glRatEquiv (M * N) = (glRatEquiv N).trans (glRatEquiv M) := by
  rw [glRatEquiv_def, glRatToReal_mul, glRealEquiv_mul, ← glRatEquiv_def, ← glRatEquiv_def]

/-- Pointwise composition formula for `glRatEquiv (M * N)`. -/
theorem glRatEquiv_mul_apply {n : ℕ} (M N : Matrix.GeneralLinearGroup (Fin n) ℚ)
    (x : EuclideanSpace ℝ (Fin n)) :
    glRatEquiv (M * N) x = glRatEquiv M (glRatEquiv N x) := by
  rw [glRatEquiv_mul, ContinuousLinearEquiv.trans_apply]

@[simp, grind =]
theorem det_glRatEquiv {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℚ) :
    LinearMap.det (glRatEquiv M).toLinearEquiv.toLinearMap =
      (((M : Matrix (Fin n) (Fin n) ℚ).det : ℚ) : ℝ) := by
  rw [glRatEquiv_def, det_glRealEquiv, det_glRatToReal]

/-- The Hilbert-space adjoint of `glRatEquiv M` equals `glRatEquiv (glTranspose M)`. -/
@[simp, grind =]
theorem adjoint_glRatEquiv {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℚ) :
    ContinuousLinearMap.adjoint
        (glRatEquiv M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
      (glRatEquiv (glTranspose M) :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) := by
  rw [glRatEquiv_def, adjoint_glRealEquiv, ← glRatToReal_transpose, ← glRatEquiv_def]

/-- Lebesgue `volume` scaling under `glRatEquiv M` in all dimensions $n \in \mathbb{N}$. -/
@[grind =]
theorem volume_image_glRatEquiv {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℚ)
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    volume (glRatEquiv M '' S) =
      ENNReal.ofReal |(((M : Matrix (Fin n) (Fin n) ℚ).det : ℚ) : ℝ)| * volume S := by
  rw [glRatEquiv_def, volume_image_glRealEquiv, det_glRatToReal]

/-- Real-valued Lebesgue volume scaling under `glRatEquiv M` for finite-volume sets. -/
theorem volume_real_image_glRatEquiv {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℚ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : volume S ≠ ⊤) :
    volume.real (glRatEquiv M '' S) =
      |(((M : Matrix (Fin n) (Fin n) ℚ).det : ℚ) : ℝ)| * volume.real S := by
  rw [glRatEquiv_def, volume_real_image_glRealEquiv _ hS, det_glRatToReal]

/-- Measurability of sets is preserved under images by `glRatEquiv M`. -/
theorem measurableSet_image_glRatEquiv {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℚ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S) :
    MeasurableSet (glRatEquiv M '' S) :=
  measurableSet_image_glRealEquiv (glRatToReal M) hS

/-- Lebesgue (`volume`) null-measurability of sets is preserved under images by
`glRatEquiv M`. -/
theorem nullMeasurableSet_image_glRatEquiv {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℚ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : NullMeasurableSet S volume) :
    NullMeasurableSet (glRatEquiv M '' S) volume :=
  nullMeasurableSet_image_glRealEquiv (glRatToReal M) hS

private theorem countable_generalLinearGroup_rat (n : ℕ) :
    Countable (Matrix.GeneralLinearGroup (Fin n) ℚ) := by
  refine Function.Injective.countable
    (f := fun (M : Matrix.GeneralLinearGroup (Fin n) ℚ) (i j : Fin n) ↦
      (M : Matrix (Fin n) (Fin n) ℚ) i j) fun A B h ↦ ?_
  ext i j; exact congr_fun (congr_fun h i) j

/-! ### 2. Lebesgue density theorem on Euclidean open balls -/

private theorem ae_restrict_iff_of_nullMeasurableSet {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : NullMeasurableSet E volume)
    {p : EuclideanSpace ℝ (Fin n) → Prop} :
    (∀ᵐ x ∂(volume.restrict E), p x) ↔ ∀ᵐ x ∂volume, x ∈ E → p x := by
  obtain ⟨E', -, hE'm, hE'ae⟩ := hE.exists_measurable_subset_ae_eq
  rw [Measure.restrict_congr_set hE'ae.symm, ae_restrict_iff' hE'm]
  have hmem : ∀ᵐ x ∂volume, x ∈ E' ↔ x ∈ E := by
    filter_upwards [hE'ae] with x hx
    exact hx
  exact ⟨fun h ↦ h.mp (hmem.mono fun x hx hp hxE ↦ hp (hx.mpr hxE)),
    fun h ↦ h.mp (hmem.mono fun x hx hp hxE' ↦ hp (hx.mp hxE'))⟩

private theorem volume_ball_inter_eq_closedBall_inter {n : ℕ}
    [Nontrivial (EuclideanSpace ℝ (Fin n))] (x : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (E : Set (EuclideanSpace ℝ (Fin n))) :
    volume (Metric.ball x r ∩ E) = volume (E ∩ Metric.closedBall x r) := by
  rw [Set.inter_comm E (Metric.closedBall x r)]
  refine le_antisymm (measure_mono (Set.inter_subset_inter_left E Metric.ball_subset_closedBall)) ?_
  calc
    volume (Metric.closedBall x r ∩ E)
      ≤ volume ((Metric.ball x r ∩ E) ∪ Metric.sphere x r) := by
        refine measure_mono fun y hy ↦ ?_
        rcases (Metric.ball_union_sphere (x := x) (ε := r)).symm.subset hy.1 with hball | hsph
        · exact Or.inl ⟨hball, hy.2⟩
        · exact Or.inr hsph
    _ ≤ volume (Metric.ball x r ∩ E) + volume (Metric.sphere x r) := measure_union_le _ _
    _ = volume (Metric.ball x r ∩ E) := by rw [Measure.addHaar_sphere volume x r, add_zero]

/-- Lebesgue density theorem on open balls in `ENNReal` ratio form: for any Lebesgue measurable set
$E \subseteq \mathbb{R}^n$ and almost every $x \in E$, the ratio
$\mathcal{L}^n(B_r(x) \cap E) / \mathcal{L}^n(B_r(x))$ converges to $1$ as $r \searrow 0$. -/
theorem lebesgue_density_ennreal {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    (hE : NullMeasurableSet E volume) :
    ∀ᵐ x ∂(volume.restrict E),
      Tendsto (fun r : ℝ ↦ volume (Metric.ball x r ∩ E) / volume (Metric.ball x r))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [ae_restrict_iff_of_nullMeasurableSet hE]
    refine Eventually.of_forall fun x hx ↦ tendsto_const_nhds.congr' ?_
    have hE_univ : E = Set.univ := Subsingleton.eq_univ_of_nonempty ⟨x, hx⟩
    have hvol_univ : volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
      rw [volume_euclideanSpace_eq_dirac]; simp
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hr
    have hball_univ : Metric.ball x r = Set.univ := by ext y; simp [Subsingleton.elim y x, hr']
    rw [hball_univ, hE_univ, Set.univ_inter, hvol_univ, div_one]
  · have hfinrank : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simpa using hn
    have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := Module.nontrivial_of_finrank_pos hfinrank
    filter_upwards [Besicovitch.ae_tendsto_measure_inter_div
      (volume : Measure (EuclideanSpace ℝ (Fin n))) E] with x hx
    exact hx.congr fun r ↦ by
      rw [volume_ball_inter_eq_closedBall_inter x r E,
        Measure.addHaar_closedBall_eq_addHaar_ball volume x r]

/-- Lebesgue density theorem on open balls in real-valued ratio form: for any Lebesgue measurable
set $E \subseteq \mathbb{R}^n$ and almost every $x \in E$, the ratio
$\mathcal{L}^n(B_r(x) \cap E) / \mathcal{L}^n(B_r(x))$ of real volumes converges to $1$ as
$r \searrow 0$. -/
theorem lebesgue_density {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    (hE : NullMeasurableSet E volume) :
    ∀ᵐ x ∂(volume.restrict E),
      Tendsto
        (fun r : ℝ ↦ volume.real (Metric.ball x r ∩ E) / volume.real (Metric.ball x r))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  filter_upwards [lebesgue_density_ennreal hE] with x hx
  have hreal := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hx
  rw [ENNReal.toReal_one] at hreal
  exact hreal.congr fun r ↦ by simp [Function.comp_apply, ENNReal.toReal_div, measureReal_def]

/-- Unrestricted almost-everywhere implication form of `lebesgue_density_ennreal`. -/
theorem lebesgue_density_ennreal_ae_imp {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    (hE : NullMeasurableSet E volume) :
    ∀ᵐ x ∂volume, x ∈ E →
      Tendsto (fun r : ℝ ↦ volume (Metric.ball x r ∩ E) / volume (Metric.ball x r))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
  (ae_restrict_iff_of_nullMeasurableSet hE).mp (lebesgue_density_ennreal hE)

/-- Unrestricted almost-everywhere implication form of `lebesgue_density`. -/
theorem lebesgue_density_ae_imp {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    (hE : NullMeasurableSet E volume) :
    ∀ᵐ x ∂volume, x ∈ E →
      Tendsto
        (fun r : ℝ ↦ volume.real (Metric.ball x r ∩ E) / volume.real (Metric.ball x r))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
  (ae_restrict_iff_of_nullMeasurableSet hE).mp (lebesgue_density hE)

/-! ### 3. Transitive finite-chain intersection volume lower bound -/

private theorem volume_inter_add_inter_le {n : ℕ}
    {A B C : Set (EuclideanSpace ℝ (Fin n))}
    (hB : NullMeasurableSet B volume) (hC : NullMeasurableSet C volume) :
    volume (A ∩ B) + volume (B ∩ C) ≤ volume B + volume (A ∩ C) := by
  rw [← measure_union_add_inter₀ (A ∩ B) (hB.inter hC)]
  exact add_le_add
    (measure_mono (Set.union_subset Set.inter_subset_right Set.inter_subset_left))
    (measure_mono fun _ hx ↦ ⟨hx.1.1, hx.2.2⟩)

private theorem volume_chain_sum_le_ennreal {n k : ℕ} (hk : 3 ≤ k)
    {M : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    (hM : ∀ i ∈ Finset.Icc 1 k, NullMeasurableSet (M i) volume) :
    ∑ i ∈ Finset.Icc 1 (k - 1), volume (M i ∩ M (i + 1)) ≤
      (∑ i ∈ Finset.Icc 2 (k - 1), volume (M i)) + volume (M 1 ∩ M k) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hIcc12 : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
    have hIcc22 : Finset.Icc (2 : ℕ) 2 = {2} := by decide
    rw [show 3 - 1 = 2 by rfl, hIcc12, hIcc22]
    simp only [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Finset.sum_singleton]
    exact volume_inter_add_inter_le
      (hM 2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
      (hM 3 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  | succ m hm ih =>
    have hM' : ∀ i ∈ Finset.Icc 1 m, NullMeasurableSet (M i) volume := fun i hi ↦ by
      have hi' := Finset.mem_Icc.mp hi
      exact hM i (Finset.mem_Icc.mpr ⟨hi'.1, by omega⟩)
    have hsplit1 : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsplit2 : Finset.Icc 2 m = insert m (Finset.Icc 2 (m - 1)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hm1 : m ∉ Finset.Icc 1 (m - 1) := by simp only [Finset.mem_Icc]; omega
    have hm2 : m ∉ Finset.Icc 2 (m - 1) := by simp only [Finset.mem_Icc]; omega
    rw [show m + 1 - 1 = m by omega, hsplit1, hsplit2,
      Finset.sum_insert hm1, Finset.sum_insert hm2, add_comm (volume (M m ∩ M (m + 1)))]
    calc
      (∑ i ∈ Finset.Icc 1 (m - 1), volume (M i ∩ M (i + 1))) + volume (M m ∩ M (m + 1))
        ≤ ((∑ i ∈ Finset.Icc 2 (m - 1), volume (M i)) + volume (M 1 ∩ M m)) +
            volume (M m ∩ M (m + 1)) := add_le_add_left (ih hM') _
      _ = (∑ i ∈ Finset.Icc 2 (m - 1), volume (M i)) +
            (volume (M 1 ∩ M m) + volume (M m ∩ M (m + 1))) := by ac_rfl
      _ ≤ (∑ i ∈ Finset.Icc 2 (m - 1), volume (M i)) +
            (volume (M m) + volume (M 1 ∩ M (m + 1))) :=
          add_le_add_right
            (volume_inter_add_inter_le
              (hM m (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
              (hM (m + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))) _
      _ = (volume (M m) + ∑ i ∈ Finset.Icc 2 (m - 1), volume (M i)) +
            volume (M 1 ∩ M (m + 1)) := by ac_rfl

private theorem volume_inter_succ_ne_top {n k : ℕ} (hk : 3 ≤ k)
    {M : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    (hfin : ∀ i ∈ Finset.Icc 2 (k - 1), volume (M i) ≠ ⊤)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 (k - 1)) :
    volume (M i ∩ M (i + 1)) ≠ ⊤ := by
  have hi' := Finset.mem_Icc.mp hi
  rcases eq_or_lt_of_le hi'.1 with rfl | h2
  · exact ne_top_of_le_ne_top (hfin 2 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
      (measure_mono Set.inter_subset_right)
  · exact ne_top_of_le_ne_top (hfin i (Finset.mem_Icc.mpr ⟨by omega, hi'.2⟩))
      (measure_mono Set.inter_subset_left)

/-- Real-valued transitive intersection volume bound for a finite chain $M_1, \dots, M_k$ ($k \ge
3$) of Lebesgue measurable sets when $M_2, \dots, M_{k-1}$ and $M_1 \cap M_k$ have finite
volume. -/
theorem intersection_volume_transitive_real {n k : ℕ} (hk : 3 ≤ k)
    {M : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    (hM : ∀ i ∈ Finset.Icc 1 k, NullMeasurableSet (M i) volume)
    (hfin : ∀ i ∈ Finset.Icc 2 (k - 1), volume (M i) ≠ ⊤)
    (hfin1k : volume (M 1 ∩ M k) ≠ ⊤) :
    (∑ i ∈ Finset.Icc 1 (k - 1), volume.real (M i ∩ M (i + 1))) -
      (∑ i ∈ Finset.Icc 2 (k - 1), volume.real (M i)) ≤
        volume.real (M 1 ∩ M k) := by
  have henn := volume_chain_sum_le_ennreal hk hM
  have hsum1_ne_top : (∑ i ∈ Finset.Icc 1 (k - 1), volume (M i ∩ M (i + 1))) ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun i hi ↦ (volume_inter_succ_ne_top hk hfin hi).lt_top).ne
  have hsum2_ne_top : (∑ i ∈ Finset.Icc 2 (k - 1), volume (M i)) ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun i hi ↦ (hfin i hi).lt_top).ne
  have hrhs_ne_top : (∑ i ∈ Finset.Icc 2 (k - 1), volume (M i)) + volume (M 1 ∩ M k) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hsum2_ne_top, hfin1k⟩
  have hreal := (ENNReal.toReal_le_toReal hsum1_ne_top hrhs_ne_top).mpr henn
  rw [ENNReal.toReal_add hsum2_ne_top hfin1k,
    ENNReal.toReal_sum fun i hi ↦ volume_inter_succ_ne_top hk hfin hi,
    ENNReal.toReal_sum fun i hi ↦ hfin i hi] at hreal
  simp only [measureReal_def] at hreal ⊢; linarith

/-- Transitive chain intersection volume bound stated in `EReal`: for $k \ge 3$ and Lebesgue
measurable sets $M_1, \dots, M_k \subseteq \mathbb{R}^n$ with $M_2, \dots, M_{k-1}$ of finite
volume,
$\sum_{i=1}^{k-1} \mathcal{L}^n(M_i \cap M_{i+1}) - \sum_{i=2}^{k-1} \mathcal{L}^n(M_i) \le
\mathcal{L}^n(M_1 \cap M_k)$ without truncated subtraction and whether $\mathcal{L}^n(M_1 \cap
M_k)$ is finite or $+\infty$. -/
theorem intersection_volume_transitive {n k : ℕ} (hk : 3 ≤ k)
    {M : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    (hM : ∀ i ∈ Finset.Icc 1 k, NullMeasurableSet (M i) volume)
    (hfin : ∀ i ∈ Finset.Icc 2 (k - 1), volume (M i) ≠ ⊤) :
    (∑ i ∈ Finset.Icc 1 (k - 1), (volume (M i ∩ M (i + 1)) : EReal)) -
      (∑ i ∈ Finset.Icc 2 (k - 1), (volume (M i) : EReal)) ≤
        (volume (M 1 ∩ M k) : EReal) := by
  by_cases htop : volume (M 1 ∩ M k) = ⊤
  · rw [htop, EReal.coe_ennreal_top]; exact le_top
  · have hreal := intersection_volume_transitive_real hk hM hfin htop
    have hcast1 :
        (∑ i ∈ Finset.Icc 1 (k - 1), (volume (M i ∩ M (i + 1)) : EReal)) =
          ((∑ i ∈ Finset.Icc 1 (k - 1), volume.real (M i ∩ M (i + 1)) : ℝ) : EReal) := by
      rw [EReal.coe_finsetSum]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [measureReal_def, EReal.coe_ennreal_toReal (volume_inter_succ_ne_top hk hfin hi)]
    have hcast2 :
        (∑ i ∈ Finset.Icc 2 (k - 1), (volume (M i) : EReal)) =
          ((∑ i ∈ Finset.Icc 2 (k - 1), volume.real (M i) : ℝ) : EReal) := by
      rw [EReal.coe_finsetSum]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [measureReal_def, EReal.coe_ennreal_toReal (hfin i hi)]
    have hcast3 : (volume (M 1 ∩ M k) : EReal) = (volume.real (M 1 ∩ M k) : EReal) := by
      rw [measureReal_def, EReal.coe_ennreal_toReal htop]
    rw [hcast1, hcast2, hcast3, ← EReal.coe_sub]
    exact EReal.coe_le_coe_iff.mpr hreal

/-- Four-set positive-intersection corollary: if Lebesgue measurable sets $M_1, M_2, M_3, M_4$
have $0 < \mathcal{L}^n(M_2) < \infty$, $\mathcal{L}^n(M_3) < \infty$, and satisfy high-overlap
bounds controlled by $\varepsilon \ge 0$ with $4\varepsilon + \varepsilon^2 < 1$, then
$\mathcal{L}^n(M_1 \cap M_4) > 0$. -/
theorem intersection_volume_four_pos {n : ℕ}
    {M₁ M₂ M₃ M₄ : Set (EuclideanSpace ℝ (Fin n))}
    (hM₁ : NullMeasurableSet M₁ volume) (hM₂ : NullMeasurableSet M₂ volume)
    (hM₃ : NullMeasurableSet M₃ volume) (hM₄ : NullMeasurableSet M₄ volume)
    (hpos₂ : 0 < volume M₂) (hfin₂ : volume M₂ ≠ ⊤) (hfin₃ : volume M₃ ≠ ⊤)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : 4 * ε + ε ^ 2 < 1)
    (h12 : (1 - ε) * volume.real M₂ ≤ volume.real (M₁ ∩ M₂))
    (h23 : (1 - 2 * ε) * volume.real M₂ ≤ volume.real (M₂ ∩ M₃))
    (h34 : (1 - ε) * volume.real M₃ ≤ volume.real (M₃ ∩ M₄))
    (h3_le : volume.real M₃ ≤ (1 + ε) * volume.real M₂) :
    0 < volume (M₁ ∩ M₄) := by
  by_contra! hzero
  have h14_eq : volume (M₁ ∩ M₄) = 0 := nonpos_iff_eq_zero.mp hzero
  let seq : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun i ↦
    match i with | 1 => M₁ | 2 => M₂ | 3 => M₃ | _ => M₄
  have hseq_meas : ∀ i ∈ Finset.Icc 1 4, NullMeasurableSet (seq i) volume := fun i hi ↦ by
    have hi' := Finset.mem_Icc.mp hi
    have hcases : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact hM₁
    · exact hM₂
    · exact hM₃
    · exact hM₄
  have hseq_fin : ∀ i ∈ Finset.Icc 2 (4 - 1), volume (seq i) ≠ ⊤ := fun i hi ↦ by
    have hi' := Finset.mem_Icc.mp hi
    have hcases : i = 2 ∨ i = 3 := by omega
    rcases hcases with rfl | rfl
    · exact hfin₂
    · exact hfin₃
  have h14_fin : volume (seq 1 ∩ seq 4) ≠ ⊤ := by
    change volume (M₁ ∩ M₄) ≠ ⊤; rw [h14_eq]; exact ENNReal.zero_ne_top
  have hchain := intersection_volume_transitive_real (by decide : 3 ≤ 4) hseq_meas hseq_fin h14_fin
  have hIcc13 : Finset.Icc (1 : ℕ) (4 - 1) = {1, 2, 3} := by decide
  have hIcc23 : Finset.Icc (2 : ℕ) (4 - 1) = {2, 3} := by decide
  rw [hIcc13, hIcc23] at hchain
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 3), seq, measureReal_def, h14_eq,
    ENNReal.toReal_zero] at hchain
  simp only [← measureReal_def] at hchain
  have hv₂_pos : 0 < volume.real M₂ := ENNReal.toReal_pos hpos₂.ne' hfin₂
  have hfactor_pos : 0 < (1 - 4 * ε - ε ^ 2) * volume.real M₂ := mul_pos (by linarith) hv₂_pos
  have heps_mul : ε * volume.real M₃ ≤ ε * ((1 + ε) * volume.real M₂) :=
    mul_le_mul_of_nonneg_left h3_le hε₀
  nlinarith

/-! ### 4. Rational $\mathrm{GL}(n, \mathbb{Q})$ open-ball volume and overlap approximation -/

private def matrixToEuclideanCLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  LinearMap.toContinuousLinearMap.comp Matrix.toEuclideanLin.toLinearMap

private theorem denseRange_ratCast_matrix (n : ℕ) :
    DenseRange (fun Q : Matrix (Fin n) (Fin n) ℚ ↦ Q.map (Rat.castHom ℝ)) := by
  change DenseRange (Pi.map fun _ : Fin n ↦ Pi.map fun _ : Fin n ↦ ((↑) : ℚ → ℝ))
  exact DenseRange.piMap fun _ ↦ DenseRange.piMap fun _ ↦ Rat.denseRange_cast

/-- Auxiliary exact real matrix mapping $B_{r_a}(a)$ onto $B_{r_b}(b)$ via an orthogonal
Householder reflection and positive scaling when $\|b\|_2 / \|a\|_2 = r_b / r_a$. -/
private theorem exists_glReal_ball_eq {n : ℕ}
    {a b : EuclideanSpace ℝ (Fin n)} (ha : a ≠ 0) (hb : b ≠ 0)
    {r_a r_b : ℝ} (hra : 0 < r_a) (hrb : 0 < r_b) (hratio : ‖b‖ / ‖a‖ = r_b / r_a) :
    ∃ N : Matrix.GeneralLinearGroup (Fin n) ℝ,
      glRealEquiv N '' Metric.ball a r_a = Metric.ball b r_b ∧
      |(N : Matrix (Fin n) (Fin n) ℝ).det| * volume.real (Metric.ball a r_a) =
        volume.real (Metric.ball b r_b) := by
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hnb : 0 < ‖b‖ := norm_pos_iff.mpr hb
  let a₁ : EuclideanSpace ℝ (Fin n) := ‖a‖⁻¹ • a
  let b₁ : EuclideanSpace ℝ (Fin n) := ‖b‖⁻¹ • b
  have ha₁_norm : ‖a₁‖ = 1 := by simp [a₁, norm_smul, inv_mul_cancel₀ hna.ne']
  have hb₁_norm : ‖b₁‖ = 1 := by simp [b₁, norm_smul, inv_mul_cancel₀ hnb.ne']
  let O : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := (ℝ ∙ (a₁ - b₁))ᗮ.reflection
  have hO_map : O a₁ = b₁ := Submodule.reflection_sub (ha₁_norm.trans hb₁_norm.symm)
  let s : ℝ := r_b / r_a
  have hs_pos : 0 < s := div_pos hrb hra
  let s_equiv : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearEquiv.ofLinearMap (s • LinearMap.id) (s⁻¹ • LinearMap.id)
      (by ext x; simp [smul_smul, mul_inv_cancel₀ hs_pos.ne'])
      (by ext x; simp [smul_smul, inv_mul_cancel₀ hs_pos.ne'])
  let N_equiv : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    O.toLinearEquiv.trans s_equiv
  have hN_apply : ∀ x : EuclideanSpace ℝ (Fin n), N_equiv x = s • O x := fun _ ↦ rfl
  have hN_a : N_equiv a = b := by
    have ha_eq : a = ‖a‖ • a₁ := by simp [a₁, smul_smul, mul_inv_cancel₀ hna.ne']
    have hs_mul : s * ‖a‖ = ‖b‖ := by
      rw [show s = ‖b‖ / ‖a‖ from hratio.symm, div_mul_cancel₀ _ hna.ne']
    calc
      N_equiv a = s • O (‖a‖ • a₁) := by rw [hN_apply, ← ha_eq]
      _ = (s * ‖a‖) • b₁ := by rw [map_smul, hO_map, smul_smul]
      _ = b := by rw [hs_mul]; simp [b₁, smul_smul, mul_inv_cancel₀ hnb.ne']
  have hN_dist : ∀ x : EuclideanSpace ℝ (Fin n), ‖N_equiv x - b‖ = s * ‖x - a‖ := fun x ↦ by
    rw [← hN_a, hN_apply, hN_apply, ← smul_sub, ← map_sub, norm_smul, Real.norm_of_nonneg hs_pos.le,
      O.norm_map]
  have hN_image : (N_equiv : EuclideanSpace ℝ (Fin n) → _) '' Metric.ball a r_a =
      Metric.ball b r_b := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Metric.mem_ball, dist_eq_norm, hN_dist]
      rw [Metric.mem_ball, dist_eq_norm] at hx
      exact (mul_lt_mul_of_pos_left hx hs_pos).trans_eq (div_mul_cancel₀ r_b hra.ne')
    · intro hy
      refine ⟨N_equiv.symm y, ?_, N_equiv.apply_symm_apply y⟩
      rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
      have hsub := hN_dist (N_equiv.symm y)
      rw [N_equiv.apply_symm_apply] at hsub
      exact lt_of_mul_lt_mul_left
        (by rw [← hsub, div_mul_cancel₀ r_b hra.ne']; exact hy) hs_pos.le
  let N_mat : Matrix (Fin n) (Fin n) ℝ := Matrix.toEuclideanLin.symm N_equiv.toLinearMap
  have hN_mat_lin : Matrix.toEuclideanLin N_mat = N_equiv.toLinearMap :=
    Matrix.toEuclideanLin.apply_symm_apply _
  have hN_det_ne : N_mat.det ≠ 0 := by
    have hdet : N_mat.det = LinearMap.det N_equiv.toLinearMap := by
      rw [← hN_mat_lin, Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
    rw [hdet]; exact (LinearEquiv.isUnit_det' N_equiv).ne_zero
  let N_gl : Matrix.GeneralLinearGroup (Fin n) ℝ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero N_mat hN_det_ne
  have hN_gl_img : glRealEquiv N_gl '' Metric.ball a r_a = Metric.ball b r_b := by
    convert hN_image using 1; ext y; simp [glRealEquiv_apply, N_gl, hN_mat_lin]
  have hN_vol :
      |(N_gl : Matrix (Fin n) (Fin n) ℝ).det| * volume.real (Metric.ball a r_a) =
        volume.real (Metric.ball b r_b) := by
    have hv := volume_real_image_glRealEquiv N_gl (S := Metric.ball a r_a) measure_ball_lt_top.ne
    rw [hN_gl_img] at hv; exact hv.symm
  exact ⟨N_gl, hN_gl_img, hN_vol⟩

/-- For any $\varepsilon > 0$, nonzero centers $a, b \in \mathbb{R}^n \setminus \{0\}$, and radii
$r_a, r_b > 0$ satisfying $\|b\|_2 / \|a\|_2 = r_b / r_a$, there exists an invertible rational
matrix $M \in \mathrm{GL}(n, \mathbb{Q})$ whose image of $B_{r_a}(a)$ approximates $B_{r_b}(b)$
both in volume within $\varepsilon \, \mathcal{L}^n(B_{r_b}(b))$ and in intersection volume within
$2\varepsilon \, \mathcal{L}^n(B_{r_b}(b))$. -/
theorem exists_glRat_ball_volume_approx {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {a b : EuclideanSpace ℝ (Fin n)} (ha : a ≠ 0) (hb : b ≠ 0)
    {r_a r_b : ℝ} (hra : 0 < r_a) (hrb : 0 < r_b) (hratio : ‖b‖ / ‖a‖ = r_b / r_a) :
    ∃ M : Matrix.GeneralLinearGroup (Fin n) ℚ,
      |volume.real (glRatEquiv M '' Metric.ball a r_a) - volume.real (Metric.ball b r_b)| <
        ε * volume.real (Metric.ball b r_b) ∧
      |volume.real ((glRatEquiv M '' Metric.ball a r_a) ∩ Metric.ball b r_b) -
          volume.real (Metric.ball b r_b)| <
        2 * ε * volume.real (Metric.ball b r_b) := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨0, a, ha.symm⟩
  let V_a : ℝ := volume.real (Metric.ball a r_a)
  let V_b : ℝ := volume.real (Metric.ball b r_b)
  have hVa_pos : 0 < V_a :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume a hra).ne' measure_ball_lt_top.ne
  have hVb_pos : 0 < V_b :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume b hrb).ne' measure_ball_lt_top.ne
  obtain ⟨N_gl, hN_gl_img, hN_vol⟩ := exists_glReal_ball_eq ha hb hra hrb hratio
  let N_mat : Matrix (Fin n) (Fin n) ℝ := (N_gl : Matrix (Fin n) (Fin n) ℝ)
  have hN_det_ne : N_mat.det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero N_gl
  -- Choose `δ₂ > 0` controlling the outer shell `B_{r_b + δ₂}(b) \ B_{r_b}(b)`.
  let V₀ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hV₀_pos : 0 < V₀ :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have hshell_cont : Continuous fun δ : ℝ ↦ (r_b + δ) ^ n - r_b ^ n :=
    ((continuous_const.add continuous_id).pow n).sub continuous_const
  have hshell_ev : ∀ᶠ δ : ℝ in nhds 0, (r_b + δ) ^ n - r_b ^ n < ε * r_b ^ n :=
    hshell_cont.continuousAt.eventually (Iio_mem_nhds (by simp [mul_pos hε (pow_pos hrb n)]))
  obtain ⟨δ₂, hδ₂_pos, hδ₂_lt⟩ : ∃ δ₂ : ℝ, 0 < δ₂ ∧ (r_b + δ₂) ^ n - r_b ^ n < ε * r_b ^ n := by
    rcases Metric.eventually_nhds_iff.mp hshell_ev with ⟨η, hη, hball⟩
    refine ⟨η / 2, half_pos hη, hball ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hη)]; exact half_lt_self hη
  have hball_vol_formula : ∀ (x : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
      volume.real (Metric.ball x r) = r ^ n * V₀ := fun x {r} hr ↦ by
    have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
    rw [measureReal_def, Measure.addHaar_ball_of_pos volume x hr, hfinrank,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le n)]; rfl
  have hshell_vol : volume.real (Metric.ball b (r_b + δ₂) \ Metric.ball b r_b) < ε * V_b := by
    have hsub : Metric.ball b r_b ⊆ Metric.ball b (r_b + δ₂) :=
      Metric.ball_subset_ball (by linarith)
    rw [measureReal_sdiff hsub measurableSet_ball (measure_ball_lt_top (x := b)).ne,
      hball_vol_formula b (by linarith : 0 < r_b + δ₂)]
    change (r_b + δ₂) ^ n * V₀ - volume.real (Metric.ball b r_b) < ε * V_b
    rw [hball_vol_formula b hrb, ← sub_mul]
    exact (mul_lt_mul_of_pos_right hδ₂_lt hV₀_pos).trans_eq
      (by rw [show V_b = r_b ^ n * V₀ from hball_vol_formula b hrb, mul_assoc])
  -- Approximate `N_mat` by a rational matrix in both determinant and operator norm.
  let R : ℝ := ‖a‖ + r_a
  have hR_pos : 0 < R := by positivity
  let η₁ : ℝ := min |N_mat.det| (ε * V_b / V_a)
  have hη₁_pos : 0 < η₁ := lt_min (abs_pos.mpr hN_det_ne) (div_pos (mul_pos hε hVb_pos) hVa_pos)
  have hcont_det : Continuous fun A : Matrix (Fin n) (Fin n) ℝ ↦ |A.det - N_mat.det| :=
    (continuous_id.matrix_det.sub continuous_const).abs
  have hcont_op : Continuous fun A : Matrix (Fin n) (Fin n) ℝ ↦
      ‖matrixToEuclideanCLM n A - matrixToEuclideanCLM n N_mat‖ :=
    ((matrixToEuclideanCLM n).continuous_of_finiteDimensional.sub continuous_const).norm
  let U : Set (Matrix (Fin n) (Fin n) ℝ) :=
    {A | |A.det - N_mat.det| < η₁ ∧
      ‖matrixToEuclideanCLM n A - matrixToEuclideanCLM n N_mat‖ < δ₂ / R}
  have hU_open : IsOpen U :=
    (isOpen_lt hcont_det continuous_const).inter (isOpen_lt hcont_op continuous_const)
  have hN_mem_U : N_mat ∈ U := by simp [U, hη₁_pos, div_pos hδ₂_pos hR_pos]
  obtain ⟨Q_mat, hQ_mem⟩ := (denseRange_ratCast_matrix n).exists_mem_open hU_open ⟨N_mat, hN_mem_U⟩
  let A_mat : Matrix (Fin n) (Fin n) ℝ := Q_mat.map (Rat.castHom ℝ)
  have hAdet_lt_abs : |A_mat.det - N_mat.det| < |N_mat.det| :=
    lt_of_lt_of_le hQ_mem.1 (min_le_left _ _)
  have hAdet_lt_eps : |A_mat.det - N_mat.det| < ε * V_b / V_a :=
    lt_of_lt_of_le hQ_mem.1 (min_le_right _ _)
  have hAdet_ne : A_mat.det ≠ 0 := fun h0 ↦ by
    rw [h0, zero_sub, abs_neg] at hAdet_lt_abs; exact lt_irrefl _ hAdet_lt_abs
  have hQdet_ne : Q_mat.det ≠ 0 := fun h0 ↦
    hAdet_ne (by simpa [A_mat, RingHom.mapMatrix_apply, h0] using
      (RingHom.map_det (Rat.castHom ℝ) Q_mat).symm)
  let M : Matrix.GeneralLinearGroup (Fin n) ℚ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero Q_mat hQdet_ne
  have hM_real : (glRatToReal M : Matrix (Fin n) (Fin n) ℝ) = A_mat := rfl
  -- Bound (i) on the image ball volume.
  have hvol_M : volume.real (glRatEquiv M '' Metric.ball a r_a) = |A_mat.det| * V_a := by
    rw [glRatEquiv_def, volume_real_image_glRealEquiv _ measure_ball_lt_top.ne, hM_real]
  have hbound1 : |volume.real (glRatEquiv M '' Metric.ball a r_a) - V_b| < ε * V_b := by
    have hsub_eq : |A_mat.det| * V_a - V_b = (|A_mat.det| - |N_mat.det|) * V_a := by
      dsimp only [V_a, V_b, N_mat]; rw [← hN_vol, sub_mul]
    rw [hvol_M, hsub_eq, abs_mul, abs_of_pos hVa_pos]
    calc
      |(|A_mat.det| - |N_mat.det|)| * V_a
        ≤ |A_mat.det - N_mat.det| * V_a :=
          mul_le_mul_of_nonneg_right (abs_abs_sub_abs_le_abs_sub _ _) hVa_pos.le
      _ < (ε * V_b / V_a) * V_a := mul_lt_mul_of_pos_right hAdet_lt_eps hVa_pos
      _ = ε * V_b := div_mul_cancel₀ _ hVa_pos.ne'
  -- Inclusion `M(B_{r_a}(a)) ⊆ B_{r_b + δ₂}(b)` and overlap bound (ii).
  have hsub_outer : glRatEquiv M '' Metric.ball a r_a ⊆ Metric.ball b (r_b + δ₂) := by
    rintro y ⟨x, hx, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
    have hx_norm : ‖x‖ < R := by
      calc
        ‖x‖ = ‖(x - a) + a‖ := by abel_nf
        _ ≤ ‖x - a‖ + ‖a‖ := norm_add_le _ _
        _ < r_a + ‖a‖ := by linarith
        _ = R := add_comm _ _
    have hMx_sub_Nx : ‖glRatEquiv M x - glRealEquiv N_gl x‖ ≤ (δ₂ / R) * R := by
      have heq : glRatEquiv M x - glRealEquiv N_gl x =
          (matrixToEuclideanCLM n A_mat - matrixToEuclideanCLM n N_mat) x := by
        simp only [sub_apply, matrixToEuclideanCLM, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearMap.coe_toContinuousLinearMap', glRatEquiv_apply, glRealEquiv_apply, hM_real, N_mat]
      rw [heq]
      exact (ContinuousLinearMap.le_opNorm _ x).trans
        (mul_le_mul hQ_mem.2.le hx_norm.le (norm_nonneg x) (div_pos hδ₂_pos hR_pos).le)
    have hNx_sub_b : ‖glRealEquiv N_gl x - b‖ < r_b := by
      have hmem : glRealEquiv N_gl x ∈ Metric.ball b r_b :=
        hN_gl_img ▸ ⟨x, by simpa [dist_eq_norm] using hx, rfl⟩
      simpa [Metric.mem_ball, dist_eq_norm] using hmem
    calc
      ‖glRatEquiv M x - b‖
        = ‖(glRatEquiv M x - glRealEquiv N_gl x) + (glRealEquiv N_gl x - b)‖ := by abel_nf
      _ ≤ ‖glRatEquiv M x - glRealEquiv N_gl x‖ + ‖glRealEquiv N_gl x - b‖ := norm_add_le _ _
      _ < (δ₂ / R) * R + r_b := add_lt_add_of_le_of_lt hMx_sub_Nx hNx_sub_b
      _ = r_b + δ₂ := by rw [div_mul_cancel₀ _ hR_pos.ne', add_comm]
  let S : Set (EuclideanSpace ℝ (Fin n)) := glRatEquiv M '' Metric.ball a r_a
  have hS_meas : MeasurableSet S := measurableSet_image_glRatEquiv M measurableSet_ball
  have hS_fin : volume S ≠ ⊤ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hsub_outer)
  have hS_split :
      volume.real S =
        volume.real (S ∩ Metric.ball b r_b) + volume.real (S \ Metric.ball b r_b) := by
    have hunion : (S ∩ Metric.ball b r_b) ∪ (S \ Metric.ball b r_b) = S :=
      inter_union_sdiff S (Metric.ball b r_b)
    have hdisj : Disjoint (S ∩ Metric.ball b r_b) (S \ Metric.ball b r_b) :=
      Disjoint.mono_left Set.inter_subset_right disjoint_sdiff_self_right
    rw [← measureReal_union hdisj (hS_meas.diff measurableSet_ball)
      (ne_top_of_le_ne_top hS_fin (measure_mono Set.inter_subset_left))
      (ne_top_of_le_ne_top hS_fin (measure_mono sdiff_subset)), hunion]
  have hdiff_sub : S \ Metric.ball b r_b ⊆ Metric.ball b (r_b + δ₂) \ Metric.ball b r_b :=
    fun y hy ↦ ⟨hsub_outer hy.1, hy.2⟩
  have hdiff_lt : volume.real (S \ Metric.ball b r_b) < ε * V_b :=
    lt_of_le_of_lt
      (measureReal_mono hdiff_sub
        (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono sdiff_subset)))
      hshell_vol
  have hinter_le : volume.real (S ∩ Metric.ball b r_b) ≤ V_b :=
    measureReal_mono Set.inter_subset_right measure_ball_lt_top.ne
  have hbound2 : |volume.real (S ∩ Metric.ball b r_b) - V_b| < 2 * ε * V_b := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hinter_le)]
    linarith [(abs_lt.mp hbound1).1]
  exact ⟨M, hbound1, hbound2⟩

/-! ### 5. Full Lebesgue measure of rational general linear orbits -/

/-- The rational general linear orbit $\mathrm{GL}(n, \mathbb{Q}) \cdot A = \{M a : M \in
\mathrm{GL}(n, \mathbb{Q}),\, a \in A\}$ of a subset $A \subseteq \mathbb{R}^n$. -/
def glRatOrbit {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∃ (M : Matrix.GeneralLinearGroup (Fin n) ℚ) (a : EuclideanSpace ℝ (Fin n)),
    a ∈ A ∧ glRatEquiv M a = y}

theorem glRatOrbit_def {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) :
    glRatOrbit A =
      {y | ∃ (M : Matrix.GeneralLinearGroup (Fin n) ℚ) (a : EuclideanSpace ℝ (Fin n)),
        a ∈ A ∧ glRatEquiv M a = y} := by rfl

@[simp, grind =]
theorem mem_glRatOrbit_iff {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ glRatOrbit A ↔
      ∃ (M : Matrix.GeneralLinearGroup (Fin n) ℚ) (a : EuclideanSpace ℝ (Fin n)),
        a ∈ A ∧ glRatEquiv M a = y := by rfl

/-- Any set $A \subseteq \mathbb{R}^n$ is contained in its rational general linear orbit. -/
theorem subset_glRatOrbit {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) : A ⊆ glRatOrbit A :=
  fun x hx ↦ ⟨1, x, hx, by simp⟩

/-- Representation of `glRatOrbit A` as the countable union of images `glRatEquiv M '' A` over
$M \in \mathrm{GL}(n, \mathbb{Q})$. -/
theorem glRatOrbit_eq_iUnion {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) :
    glRatOrbit A = ⋃ M : Matrix.GeneralLinearGroup (Fin n) ℚ, glRatEquiv M '' A := by
  ext y; simp [mem_glRatOrbit_iff]

/-- Representation of `glRatOrbit A` indexed by transposed rational invertible matrices. -/
theorem glRatOrbit_eq_iUnion_transpose {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) :
    glRatOrbit A =
      ⋃ M : Matrix.GeneralLinearGroup (Fin n) ℚ, glRatEquiv (glTranspose M) '' A := by
  ext y; simp only [mem_glRatOrbit_iff, Set.mem_iUnion, Set.mem_image]
  exact ⟨fun ⟨M, a, ha, hy⟩ ↦ ⟨glTranspose M, a, ha, by rwa [glTranspose_glTranspose]⟩,
    fun ⟨M, a, ha, hy⟩ ↦ ⟨glTranspose M, a, ha, hy⟩⟩

/-- If $A \subseteq \mathbb{R}^n$ is measurable, then its rational general linear orbit
`glRatOrbit A` is measurable. -/
theorem MeasurableSet.glRatOrbit {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) : MeasurableSet (glRatOrbit A) := by
  have _ : Countable (Matrix.GeneralLinearGroup (Fin n) ℚ) := countable_generalLinearGroup_rat n
  rw [glRatOrbit_eq_iUnion]
  exact MeasurableSet.iUnion fun M ↦ measurableSet_image_glRatEquiv M hA

/-- Alias of `MeasurableSet.glRatOrbit` in standard prefix naming. -/
theorem measurableSet_glRatOrbit {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) : MeasurableSet (glRatOrbit A) := MeasurableSet.glRatOrbit hA

/-- If $A \subseteq \mathbb{R}^n$ is Lebesgue measurable (`NullMeasurableSet A volume`), then its
rational general linear orbit `glRatOrbit A` is Lebesgue measurable. -/
theorem NullMeasurableSet.glRatOrbit {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : NullMeasurableSet A volume) : NullMeasurableSet (glRatOrbit A) volume := by
  have _ : Countable (Matrix.GeneralLinearGroup (Fin n) ℚ) := countable_generalLinearGroup_rat n
  rw [glRatOrbit_eq_iUnion]
  exact NullMeasurableSet.iUnion fun M ↦ nullMeasurableSet_image_glRatEquiv M hA

/-- Alias of `NullMeasurableSet.glRatOrbit` in standard prefix naming. -/
theorem nullMeasurableSet_glRatOrbit {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : NullMeasurableSet A volume) : NullMeasurableSet (glRatOrbit A) volume :=
  NullMeasurableSet.glRatOrbit hA

/-- The rational general linear orbit of the origin $\{0\} \subseteq \mathbb{R}^n$ is $\{0\}$. -/
@[simp, grind =]
theorem glRatOrbit_singleton_zero {n : ℕ} :
    glRatOrbit ({0} : Set (EuclideanSpace ℝ (Fin n))) = {0} := by
  ext y; simp only [mem_glRatOrbit_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨M, _, ha, hy⟩ ↦ by rw [← hy, ha, map_zero],
    fun hy ↦ ⟨1, 0, rfl, by rw [hy, map_zero]⟩⟩

@[simp, grind =]
theorem glRatOrbit_empty {n : ℕ} :
    glRatOrbit (∅ : Set (EuclideanSpace ℝ (Fin n))) = ∅ := by ext y; simp

/-- Equivalence of subsets of $\mathbb{R}^n$ up to Lebesgue null symmetric difference:
$\mathcal{L}^n((S \setminus T) \cup (T \setminus S)) = 0$. -/
def aeEqSet {n : ℕ} (S T : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  volume ((S \ T) ∪ (T \ S)) = 0

theorem aeEqSet_def {n : ℕ} (S T : Set (EuclideanSpace ℝ (Fin n))) :
    aeEqSet S T ↔ volume ((S \ T) ∪ (T \ S)) = 0 := by rfl

@[simp, grind =]
theorem aeEqSet_iff_ae_eq {n : ℕ} (S T : Set (EuclideanSpace ℝ (Fin n))) :
    aeEqSet S T ↔ S =ᵐ[volume] T := by
  rw [aeEqSet_def, ← symmDiff_def, measure_symmDiff_eq_zero_iff]

private theorem exists_ne_zero_density_point {n : ℕ}
    [Nontrivial (EuclideanSpace ℝ (Fin n))]
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : NullMeasurableSet E volume) (hpos : 0 < volume E) :
    ∃ x ∈ E, x ≠ 0 ∧
      Tendsto
        (fun r : ℝ ↦ volume.real (Metric.ball x r ∩ E) / volume.real (Metric.ball x r))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hneBot : (ae (volume.restrict E)).NeBot := by
    rw [ae_neBot]; intro h0
    exact hpos.ne' (by rw [← Measure.restrict_apply_univ E, h0]; simp)
  have hmem : ∀ᵐ x ∂(volume.restrict E), x ∈ E := ae_restrict_mem₀ hE
  have hne0 : ∀ᵐ x ∂(volume.restrict E), x ≠ 0 := by
    rw [ae_iff]
    have hsub : {x : EuclideanSpace ℝ (Fin n) | ¬x ≠ 0} = {0} := by ext x; simp
    rw [hsub]
    exact nonpos_iff_eq_zero.mp
      ((Measure.restrict_apply_le E {0}).trans (measure_singleton 0).le)
  obtain ⟨x, hxE, hx0, hxtend⟩ := (hmem.and (hne0.and (lebesgue_density hE))).exists
  exact ⟨x, hxE, hx0, hxtend⟩

/-- The complement of the rational general linear orbit `glRatOrbit A` of any Lebesgue measurable
set $A \subseteq \mathbb{R}^n$ with $\mathcal{L}^n(A) > 0$ has Lebesgue measure zero (valid for
all $n \in \mathbb{N}$). -/
theorem volume_compl_glRatOrbit_eq_zero {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : NullMeasurableSet A volume) (hpos : 0 < volume A) :
    volume (glRatOrbit A)ᶜ = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hAne : A.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h0 ↦ by simp [h0] at hpos
    have hA_univ : A = Set.univ := Subsingleton.eq_univ_of_nonempty hAne
    have horbit_univ : glRatOrbit A = Set.univ :=
      Set.eq_univ_of_univ_subset (hA_univ ▸ subset_glRatOrbit A)
    simp [horbit_univ]
  · have hfinrank : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simpa using hn
    have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := Module.nontrivial_of_finrank_pos hfinrank
    let B : Set (EuclideanSpace ℝ (Fin n)) := (glRatOrbit A)ᶜ
    have hB : NullMeasurableSet B volume := (NullMeasurableSet.glRatOrbit hA).compl
    by_contra hB_ne_zero
    have hB_pos : 0 < volume B := pos_iff_ne_zero.mpr hB_ne_zero
    obtain ⟨a, -, ha0, ha_dens⟩ := exists_ne_zero_density_point hA hpos
    obtain ⟨b, -, hb0, hb_dens⟩ := exists_ne_zero_density_point hB hB_pos
    let ε : ℝ := 1 / 10
    have hε_pos : 0 < ε := by positivity
    have h1_sub_lt : 1 - ε < 1 := by linarith
    obtain ⟨R_a, hRa_pos, hRa⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (ha_dens.eventually (Ioi_mem_nhds h1_sub_lt))
    obtain ⟨R_b, hRb_pos, hRb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (hb_dens.eventually (Ioi_mem_nhds h1_sub_lt))
    let R : ℝ := min R_a R_b
    have hR_pos : 0 < R := lt_min hRa_pos hRb_pos
    have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha0
    have hnb : 0 < ‖b‖ := norm_pos_iff.mpr hb0
    let c : ℝ := min (R / (2 * ‖a‖)) (R / (2 * ‖b‖))
    have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
    let r_a : ℝ := c * ‖a‖
    let r_b : ℝ := c * ‖b‖
    have hra_pos : 0 < r_a := mul_pos hc_pos hna
    have hrb_pos : 0 < r_b := mul_pos hc_pos hnb
    have hra_lt : r_a < R := by
      calc
        r_a = c * ‖a‖ := rfl
        _ ≤ (R / (2 * ‖a‖)) * ‖a‖ := mul_le_mul_of_nonneg_right (min_le_left _ _) hna.le
        _ = R / 2 := by field_simp
        _ < R := half_lt_self hR_pos
    have hrb_lt : r_b < R := by
      calc
        r_b = c * ‖b‖ := rfl
        _ ≤ (R / (2 * ‖b‖)) * ‖b‖ := mul_le_mul_of_nonneg_right (min_le_right _ _) hnb.le
        _ = R / 2 := by field_simp
        _ < R := half_lt_self hR_pos
    have hratio : ‖b‖ / ‖a‖ = r_b / r_a := by simp [r_a, r_b, mul_div_mul_left _ _ hc_pos.ne']
    obtain ⟨M, hM_vol, hM_inter⟩ :=
      exists_glRat_ball_volume_approx hε_pos ha0 hb0 hra_pos hrb_pos hratio
    have hVa_pos : 0 < volume.real (Metric.ball a r_a) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume a hra_pos).ne' measure_ball_lt_top.ne
    have hVb_pos : 0 < volume.real (Metric.ball b r_b) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume b hrb_pos).ne' measure_ball_lt_top.ne
    have hdensa : (1 - ε) * volume.real (Metric.ball a r_a) ≤ volume.real (Metric.ball a r_a ∩ A) :=
      ((lt_div_iff₀ hVa_pos).mp (hRa ⟨hra_pos, hra_lt.trans_le (min_le_left _ _)⟩)).le
    have hdensb :
        (1 - ε) * volume.real (Metric.ball b r_b) ≤ volume.real (B ∩ Metric.ball b r_b) := by
      rw [Set.inter_comm]
      exact ((lt_div_iff₀ hVb_pos).mp (hRb ⟨hrb_pos, hrb_lt.trans_le (min_le_right _ _)⟩)).le
    have h23 :
        (1 - 2 * ε) * volume.real (Metric.ball b r_b) ≤
          volume.real (Metric.ball b r_b ∩ (glRatEquiv M '' Metric.ball a r_a)) := by
      rw [Set.inter_comm]; linarith [(abs_lt.mp hM_inter).1]
    have h3_le :
        volume.real (glRatEquiv M '' Metric.ball a r_a) ≤
          (1 + ε) * volume.real (Metric.ball b r_b) := by linarith [(abs_lt.mp hM_vol).2]
    have h34 :
        (1 - ε) * volume.real (glRatEquiv M '' Metric.ball a r_a) ≤
          volume.real ((glRatEquiv M '' Metric.ball a r_a) ∩ (glRatEquiv M '' A)) := by
      rw [← Set.image_inter (glRatEquiv M).injective,
        volume_real_image_glRatEquiv M measure_ball_lt_top.ne,
        volume_real_image_glRatEquiv M
          (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono Set.inter_subset_left))]
      calc
        (1 - ε) * (|(((M : Matrix (Fin n) (Fin n) ℚ).det : ℚ) : ℝ)| *
            volume.real (Metric.ball a r_a))
          = |(((M : Matrix (Fin n) (Fin n) ℚ).det : ℚ) : ℝ)| *
              ((1 - ε) * volume.real (Metric.ball a r_a)) := by ring
        _ ≤ |(((M : Matrix (Fin n) (Fin n) ℚ).det : ℚ) : ℝ)| *
              volume.real (Metric.ball a r_a ∩ A) :=
            mul_le_mul_of_nonneg_left hdensa (abs_nonneg _)
    have hM₃_fin : volume (glRatEquiv M '' Metric.ball a r_a) ≠ ⊤ := by
      rw [volume_image_glRatEquiv]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
    have hpos_inter : 0 < volume (B ∩ (glRatEquiv M '' A)) :=
      intersection_volume_four_pos hB measurableSet_ball.nullMeasurableSet
        (measurableSet_image_glRatEquiv M measurableSet_ball).nullMeasurableSet
        (nullMeasurableSet_image_glRatEquiv M hA)
        (Metric.measure_ball_pos volume b hrb_pos) measure_ball_lt_top.ne hM₃_fin
        (by norm_num [ε] : (0 : ℝ) ≤ ε) (by norm_num [ε] : 4 * ε + ε ^ 2 < 1)
        hdensb h23 h34 h3_le
    have hempty : B ∩ (glRatEquiv M '' A) = ∅ := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      rintro hyB ⟨x, hxA, rfl⟩; exact hyB ⟨M, x, hxA, rfl⟩
    rw [hempty, measure_empty] at hpos_inter
    exact lt_irrefl 0 hpos_inter

/-- For every Lebesgue measurable subset $A \subseteq \mathbb{R}^n$ of positive Lebesgue measure,
the rational general linear orbit $\mathrm{GL}(n, \mathbb{Q}) \cdot A$ equals $\mathbb{R}^n$ up to
a set of Lebesgue measure zero (`aeEqSet`). -/
theorem glRatOrbit_ae_eq_univ {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : NullMeasurableSet A volume) (hpos : 0 < volume A) :
    aeEqSet (glRatOrbit A) Set.univ := by
  have hsymm : ((glRatOrbit A \ Set.univ) ∪ (Set.univ \ glRatOrbit A)) = (glRatOrbit A)ᶜ := by
    ext x; simp
  rw [aeEqSet_def, hsymm]
  exact volume_compl_glRatOrbit_eq_zero hA hpos

/-- `Filter.EventuallyEq` formulation of `glRatOrbit_ae_eq_univ`: for every Lebesgue measurable
set $A \subseteq \mathbb{R}^n$ of positive Lebesgue measure, `glRatOrbit A =ᵐ[volume] Set.univ`. -/
theorem glRatOrbit_eventuallyEq_univ {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : NullMeasurableSet A volume) (hpos : 0 < volume A) :
    glRatOrbit A =ᵐ[volume] Set.univ :=
  (aeEqSet_iff_ae_eq _ _).mp (glRatOrbit_ae_eq_univ hA hpos)

/-- Sharpness witness for the positive-measure hypothesis in `glRatOrbit_ae_eq_univ`: in positive
dimension $n + 1$, $\{0\}$ is measurable of measure zero and its rational general linear orbit is
not almost everywhere equal to $\mathbb{R}^{n+1}$. -/
theorem not_aeEqSet_glRatOrbit_singleton_zero_univ (n : ℕ) :
    ¬ aeEqSet (glRatOrbit ({0} : Set (EuclideanSpace ℝ (Fin (n + 1))))) Set.univ := by
  rw [glRatOrbit_singleton_zero, aeEqSet_def]
  have hdiff :
      (({0} : Set (EuclideanSpace ℝ (Fin (n + 1)))) \ Set.univ) ∪ (Set.univ \ {0}) =
        ({0} : Set (EuclideanSpace ℝ (Fin (n + 1))))ᶜ := by ext x; simp
  rw [hdiff]; intro hcompl0
  have huniv0 : volume (Set.univ : Set (EuclideanSpace ℝ (Fin (n + 1)))) = 0 := by
    apply nonpos_iff_eq_zero.mp
    calc
      volume (Set.univ : Set (EuclideanSpace ℝ (Fin (n + 1))))
        = volume (({0} : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∪ {0}ᶜ) := by
          rw [Set.union_compl_self]
      _ ≤ volume ({0} : Set (EuclideanSpace ℝ (Fin (n + 1)))) +
            volume ({0} : Set (EuclideanSpace ℝ (Fin (n + 1))))ᶜ := measure_union_le _ _
      _ = 0 := by rw [measure_singleton 0, hcompl0, add_zero]
  have hball_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    Metric.measure_ball_pos volume 0 zero_lt_one
  exact hball_pos.ne'
    (nonpos_iff_eq_zero.mp ((measure_mono (Set.subset_univ _)).trans huniv0.le))

end Papers.arxiv_2504_02445
