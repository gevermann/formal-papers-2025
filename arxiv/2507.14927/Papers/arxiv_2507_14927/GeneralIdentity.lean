module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lubomir Markov, "A New Generalization of
   the Liouville-Jacobi Identity", arXiv:2507.14927, https://arxiv.org/abs/2507.14927. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
public import TauCeti.Analysis.ODE.ScalarLinear
public import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A New Generalization of the Liouville–Jacobi Identity

Formalization of Lubomir Markov, *A New Generalization of the Liouville–Jacobi Identity*
(`arXiv:2507.14927`,
`NEW_GENERALIZED_LIOUVILLE-JACOBI_Lubomir_Markov.TEX`).

For a smooth matrix-valued function `X : ℝ → Matrix n n ℝ` solving the linear nonhomogeneous
first-order matrix differential equation with both left and right coefficient matrices
`X'(t) + A(t) X(t) + X(t) B(t) = F(t)` with initial condition `X(t₀) = X₀` on an interval `J`,
Jacobi's adjugate formula yields the scalar linear differential equation
`(det X)'(t) + tr(A(t) + B(t)) det X(t) = tr(X#(t) F(t))`, whose integrating-factor solution is
the generalized Liouville–Jacobi integral formula.

## Main declarations

* `Papers.arxiv_2507_14927.twoSidedMatrixDiffOp`: the linear differential operator
  `ℒ[X](t) = X'(t) + A(t) X(t) + X(t) B(t)` (equation (1)).
* `Papers.arxiv_2507_14927.twoSidedMatrixDiffOpWithin`: the within-set linear differential
  operator `derivWithin X J t + A(t) X(t) + X(t) B(t)` on `J`.
* `Papers.arxiv_2507_14927.IsTwoSidedLinearMatrixSolution`: predicate asserting that `X` solves
  `X'(t) + A(t) X(t) + X(t) B(t) = F(t)` within `J` at every `t ∈ J`, characterized on
  `UniqueDiffOn` sets by `isTwoSidedLinearMatrixSolution_iff_derivWithin`.
* `Papers.arxiv_2507_14927.rowReplacementDetSum`: the sum `D_{X,F}` of determinants obtained by
  replacing each row of `X` with the corresponding row of `F` (equation (4)).
* `Papers.arxiv_2507_14927.rowReplacementDetSum_eq_trace_adjugate_mul` and
  `Papers.arxiv_2507_14927.colReplacementDetSum_eq_rowReplacementDetSum`: algebraic identities
  relating row-replacement and column-replacement determinant sums to `tr(X# F)`.
* `Papers.arxiv_2507_14927.hasDerivWithinAt_det_twoSided`,
  `Papers.arxiv_2507_14927.derivWithin_det_add_trace_mul`, and
  `Papers.arxiv_2507_14927.deriv_det_add_trace_mul`: pointwise derivative and scalar linear
  ODE `(det X)'(t) + tr(A(t) + B(t)) det X(t) = tr(X#(t) F(t))`.
* `Papers.arxiv_2507_14927.general_liouville_jacobi_identity`: main Theorem 2 (equation (5)),
  the integral formula for `det X(t)` without invertibility assumptions.
* `Papers.arxiv_2507_14927.left_nonhomogeneous_liouville_jacobi`: Theorem 1 (equation (4)),
  the `B = 0` specialization in terms of `D_{X,F}`.
* `Papers.arxiv_2507_14927.twoSided_homogeneous_liouville_jacobi`: equation (2), the `F = 0`
  two-sided homogeneous specialization.
* `Papers.arxiv_2507_14927.classical_liouville_jacobi`: the classical `B = 0, F = 0`
  Liouville–Jacobi formula.
* `Papers.arxiv_2507_14927.hasDerivWithinAt_det_twoSided_of_isUnit`,
  `Papers.arxiv_2507_14927.derivWithin_det_div_det_of_isUnit`,
  `Papers.arxiv_2507_14927.deriv_det_div_det_of_isUnit`, and
  `Papers.arxiv_2507_14927.general_liouville_jacobi_invertible`: main Theorem 3
  (equations (6)–(7)), the logarithmic-derivative quotient identity and exponential trace formula
  when `X(t)` is invertible on `J`.

## Source correspondence

* Equation (1) (`NEW_GENERALIZED_LIOUVILLE-JACOBI_Lubomir_Markov.TEX`, lines 49–51):
  `twoSidedMatrixDiffOp`, `twoSidedMatrixDiffOpWithin`, `IsTwoSidedLinearMatrixSolution`,
  `isTwoSidedLinearMatrixSolution_iff_derivWithin`.
* Equation (2) (lines 58–60): `twoSided_homogeneous_liouville_jacobi`.
* Classical Liouville–Jacobi formula (line 62): `classical_liouville_jacobi`.
* Equation (3) and Theorem 1, equation (4) (lines 66–78): `rowReplacementDetSum`,
  `colReplacementDetSum_eq_rowReplacementDetSum`, `left_nonhomogeneous_liouville_jacobi`.
* Theorem 2, equation (5) and scalar ODE (lines 92–118): `hasDerivWithinAt_det_twoSided`,
  `derivWithin_det_add_trace_mul`, `deriv_det_add_trace_mul`,
  `general_liouville_jacobi_identity`.
* Theorem 3, equations (6)–(7) (lines 121–137): `hasDerivWithinAt_det_twoSided_of_isUnit`,
  `derivWithin_det_div_det_of_isUnit`, `deriv_det_div_det_of_isUnit`,
  `general_liouville_jacobi_invertible`.

## Formalization Notes

None.
-/

public section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.Operator

namespace Papers.arxiv_2507_14927

section Definitions

variable {n : Type*} [Fintype n]

/-- The linear first-order matrix differential operator with left and right coefficient matrices,
`ℒ[X](t) = dX/dt(t) + A(t) X(t) + X(t) B(t)` (equation (1)). -/
@[expose] noncomputable def twoSidedMatrixDiffOp (A B X : ℝ → Matrix n n ℝ) (t : ℝ) :
    Matrix n n ℝ :=
  deriv X t + A t * X t + X t * B t

/-- `twoSidedMatrixDiffOp` unfolds to `deriv X t + A t * X t + X t * B t`. -/
theorem twoSidedMatrixDiffOp_def (A B X : ℝ → Matrix n n ℝ) :
    twoSidedMatrixDiffOp A B X = fun t ↦ deriv X t + A t * X t + X t * B t :=
  rfl

/-- Evaluation of `twoSidedMatrixDiffOp` at `t`. -/
@[simp]
theorem twoSidedMatrixDiffOp_apply (A B X : ℝ → Matrix n n ℝ) (t : ℝ) :
    twoSidedMatrixDiffOp A B X t = deriv X t + A t * X t + X t * B t :=
  rfl

/-- `X` solves the nonhomogeneous two-sided linear matrix differential equation
`X'(t) + A(t) X(t) + X(t) B(t) = F(t)` on `J`, expressed via `HasDerivWithinAt` so `J` may be
open, half-open `[t₀, T)`, closed `[t₀, T]`, or unbounded `[t₀, ∞)`. -/
@[expose] def IsTwoSidedLinearMatrixSolution (J : Set ℝ) (A B F X : ℝ → Matrix n n ℝ) : Prop :=
  ∀ t ∈ J, HasDerivWithinAt X (F t - A t * X t - X t * B t) J t

/-- Unfolding lemma for `IsTwoSidedLinearMatrixSolution`. -/
theorem isTwoSidedLinearMatrixSolution_def (J : Set ℝ) (A B F X : ℝ → Matrix n n ℝ) :
    IsTwoSidedLinearMatrixSolution J A B F X ↔
      ∀ t ∈ J, HasDerivWithinAt X (F t - A t * X t - X t * B t) J t :=
  Iff.rfl

/-- If `X` is differentiable at every `t ∈ J` and satisfies `ℒ[X](t) = F(t)` on `J`, then `X` solves
the two-sided linear matrix problem on `J`. -/
theorem isTwoSidedLinearMatrixSolution_of_differentiableAt {J : Set ℝ} {A B F X : ℝ → Matrix n n ℝ}
    (hdiff : ∀ t ∈ J, DifferentiableAt ℝ X t)
    (heq : ∀ t ∈ J, twoSidedMatrixDiffOp A B X t = F t) :
    IsTwoSidedLinearMatrixSolution J A B F X := by
  intro t ht
  have hderiv : deriv X t = F t - A t * X t - X t * B t := by
    have h1 := heq t ht
    rw [twoSidedMatrixDiffOp_apply] at h1
    rw [sub_sub, eq_sub_iff_add_eq]
    simpa only [add_assoc] using h1
  exact hderiv ▸ (hdiff t ht).hasDerivAt.hasDerivWithinAt

/-- The within-set linear first-order matrix differential operator on `J`,
`derivWithin X J t + A(t) X(t) + X(t) B(t)`. -/
@[expose] noncomputable def twoSidedMatrixDiffOpWithin (J : Set ℝ) (A B X : ℝ → Matrix n n ℝ)
    (t : ℝ) : Matrix n n ℝ :=
  derivWithin X J t + A t * X t + X t * B t

/-- Unapplied unfolding lemma for `twoSidedMatrixDiffOpWithin`. -/
theorem twoSidedMatrixDiffOpWithin_def (J : Set ℝ) (A B X : ℝ → Matrix n n ℝ) :
    twoSidedMatrixDiffOpWithin J A B X = fun t ↦ derivWithin X J t + A t * X t + X t * B t :=
  rfl

/-- Evaluation of `twoSidedMatrixDiffOpWithin` at `t`. -/
@[simp]
theorem twoSidedMatrixDiffOpWithin_apply (J : Set ℝ) (A B X : ℝ → Matrix n n ℝ) (t : ℝ) :
    twoSidedMatrixDiffOpWithin J A B X t = derivWithin X J t + A t * X t + X t * B t :=
  rfl

/-- If `X` is differentiable on `J` and satisfies `twoSidedMatrixDiffOpWithin J A B X t = F t` for
every `t ∈ J`, then `X` solves the two-sided linear matrix problem on `J`. -/
theorem isTwoSidedLinearMatrixSolution_of_differentiableOn {J : Set ℝ} {A B F X : ℝ → Matrix n n ℝ}
    (hdiff : DifferentiableOn ℝ X J)
    (heq : ∀ t ∈ J, twoSidedMatrixDiffOpWithin J A B X t = F t) :
    IsTwoSidedLinearMatrixSolution J A B F X := by
  intro t ht
  have hderiv : derivWithin X J t = F t - A t * X t - X t * B t := by
    have h1 := heq t ht
    rw [twoSidedMatrixDiffOpWithin_apply] at h1
    rw [sub_sub, eq_sub_iff_add_eq]
    simpa only [add_assoc] using h1
  exact hderiv ▸ (hdiff t ht).hasDerivWithinAt

/-- On a set `J` with unique derivatives, any solution `X` of the two-sided linear matrix problem
satisfies `twoSidedMatrixDiffOpWithin J A B X t = F t` at every `t ∈ J`. -/
theorem twoSidedMatrixDiffOpWithin_eq_of_isSolution {J : Set ℝ} {A B F X : ℝ → Matrix n n ℝ}
    (hJ : UniqueDiffOn ℝ J) (hsol : IsTwoSidedLinearMatrixSolution J A B F X)
    {t : ℝ} (ht : t ∈ J) :
    twoSidedMatrixDiffOpWithin J A B X t = F t := by
  have hd : derivWithin X J t = F t - A t * X t - X t * B t := (hsol t ht).derivWithin (hJ t ht)
  rw [twoSidedMatrixDiffOpWithin_apply, hd]
  abel

/-- On a set `J` with unique derivatives, `IsTwoSidedLinearMatrixSolution J A B F X` is equivalent
to differentiability of `X` on `J` together with `twoSidedMatrixDiffOpWithin J A B X t = F t` for
all `t ∈ J`. -/
theorem isTwoSidedLinearMatrixSolution_iff_derivWithin {J : Set ℝ} {A B F X : ℝ → Matrix n n ℝ}
    (hJ : UniqueDiffOn ℝ J) :
    IsTwoSidedLinearMatrixSolution J A B F X ↔
      DifferentiableOn ℝ X J ∧ ∀ t ∈ J, twoSidedMatrixDiffOpWithin J A B X t = F t :=
  ⟨fun hsol ↦ ⟨fun t ht ↦ (hsol t ht).differentiableWithinAt,
      fun _ ht ↦ twoSidedMatrixDiffOpWithin_eq_of_isSolution hJ hsol ht⟩,
   fun ⟨hdiff, heq⟩ ↦ isTwoSidedLinearMatrixSolution_of_differentiableOn hdiff heq⟩

variable [DecidableEq n]

/-- The row-replacement determinant sum `D_{X,F} = ∑ j, det (X[x_j ← f_j])` appearing in
Theorem 1 (equation (4)), where `X.updateRow j (F j)` replaces the `j`-th row of `X` with the
`j`-th row of `F`. -/
@[expose] def rowReplacementDetSum {R : Type*} [CommRing R] (X F : Matrix n n R) : R :=
  ∑ j, (X.updateRow j (F j)).det

/-- Unfolding lemma for `rowReplacementDetSum`. -/
theorem rowReplacementDetSum_def {R : Type*} [CommRing R] (X F : Matrix n n R) :
    rowReplacementDetSum X F = ∑ j, (X.updateRow j (F j)).det :=
  rfl

/-- `D_{X,F}` vanishes when `F = 0`. -/
@[simp]
theorem rowReplacementDetSum_zero_right {R : Type*} [CommRing R] (X : Matrix n n R) :
    rowReplacementDetSum X 0 = 0 := by
  simp only [rowReplacementDetSum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  exact Matrix.det_eq_zero_of_row_eq_zero j fun k ↦ by simp

/-- Cramer's expansion identifies `D_{X,F}` with `tr(X# F)`, connecting Theorem 1 (equation (4))
with Theorem 2 (equation (5)). -/
theorem rowReplacementDetSum_eq_trace_adjugate_mul {R : Type*} [CommRing R] (X F : Matrix n n R) :
    rowReplacementDetSum X F = (X.adjugate * F).trace :=
  Matrix.sum_det_updateRow_eq_trace_adjugate_mul X F

/-- The column-replacement determinant sum coincides with the row-replacement determinant sum
`rowReplacementDetSum X F` (both equal `(X.adjugate * F).trace`). -/
theorem colReplacementDetSum_eq_rowReplacementDetSum {R : Type*} [CommRing R] (X F : Matrix n n R) :
    (∑ j, (X.updateCol j fun i ↦ F i j).det) = rowReplacementDetSum X F := by
  rw [Matrix.sum_det_updateCol_eq_trace_adjugate_mul, rowReplacementDetSum_eq_trace_adjugate_mul]

end Definitions

section PointwiseDerivative

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma trace_adjugate_mul_rhs {R : Type*} [CommRing R] (A B F X : Matrix n n R) :
    (X.adjugate * (F - A * X - X * B)).trace =
      (X.adjugate * F).trace - (A + B).trace * X.det := by
  have h1 : X.adjugate * (F - A * X - X * B) =
      X.adjugate * F - X.adjugate * A * X - X.adjugate * X * B := by
    noncomm_ring
  rw [h1, trace_sub, trace_sub]
  have hAX : (X.adjugate * A * X).trace = X.det * A.trace := by
    calc (X.adjugate * A * X).trace
        = (X * (X.adjugate * A)).trace := trace_mul_comm (X.adjugate * A) X
      _ = (X * X.adjugate * A).trace := by rw [Matrix.mul_assoc]
      _ = ((X.det • (1 : Matrix n n R)) * A).trace := by rw [Matrix.mul_adjugate]
      _ = X.det * A.trace := by rw [Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul]
  have hXB : (X.adjugate * X * B).trace = X.det * B.trace := by
    calc (X.adjugate * X * B).trace
        = ((X.det • (1 : Matrix n n R)) * B).trace := by rw [Matrix.adjugate_mul]
      _ = X.det * B.trace := by rw [Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul]
  rw [hAX, hXB, trace_add]
  ring

private lemma trace_inv_mul_rhs {R : Type*} [CommRing R] {X : Matrix n n R} (hX : IsUnit X)
    (A B F : Matrix n n R) :
    (X⁻¹ * (F - A * X - X * B)).trace = (X⁻¹ * F - (A + B)).trace := by
  have hunitDet : IsUnit X.det := by rwa [← Matrix.isUnit_iff_isUnit_det]
  have hmulLeft : X⁻¹ * X = 1 := Matrix.nonsing_inv_mul X hunitDet
  have hmulRight : X * X⁻¹ = 1 := Matrix.mul_nonsing_inv X hunitDet
  have h1 : X⁻¹ * (F - A * X - X * B) = X⁻¹ * F - X⁻¹ * A * X - X⁻¹ * X * B := by
    noncomm_ring
  rw [h1, trace_sub, trace_sub, trace_sub, trace_add]
  have hAX : (X⁻¹ * A * X).trace = A.trace := by
    calc (X⁻¹ * A * X).trace
        = (X * (X⁻¹ * A)).trace := trace_mul_comm (X⁻¹ * A) X
      _ = (X * X⁻¹ * A).trace := by rw [Matrix.mul_assoc]
      _ = A.trace := by rw [hmulRight, Matrix.one_mul]
  have hXB : (X⁻¹ * X * B).trace = B.trace := by
    rw [hmulLeft, Matrix.one_mul]
  rw [hAX, hXB, sub_sub]

/-- **Pointwise Jacobi derivative formula for two-sided linear matrix equations (within a set).**
If `X : ι → Matrix n n 𝕜` has derivative `F t - A t * X t - X t * B t` within `S` at `t`, then
`s ↦ (X s).det` has derivative `tr(X#(t) F(t)) - tr(A(t) + B(t)) det X(t)` within `S` at `t`,
without requiring `X t` to be invertible. -/
theorem hasDerivWithinAt_det_twoSided {ι 𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NontriviallyNormedField ι] [NormedAlgebra ι 𝕜] {A B F X : ι → Matrix n n 𝕜}
    {S : Set ι} {t : ι} (hX : HasDerivWithinAt X (F t - A t * X t - X t * B t) S t) :
    HasDerivWithinAt (fun s ↦ (X s).det)
      (((X t).adjugate * F t).trace - (A t + B t).trace * (X t).det) S t := by
  have hcomp :=
    ((Matrix.differentiable_det (X t)).hasFDerivAt.restrictScalars ι).comp_hasDerivWithinAt t hX
  refine hcomp.congr_deriv ?_
  change fderiv 𝕜 Matrix.det (X t) (F t - A t * X t - X t * B t) = _
  rw [Matrix.fderiv_det_apply_adjugate, trace_adjugate_mul_rhs]

/-- **Pointwise Jacobi derivative formula for two-sided linear matrix equations.**
If `X : ι → Matrix n n 𝕜` has derivative `F t - A t * X t - X t * B t` at `t`, then
`s ↦ (X s).det` has derivative `tr(X#(t) F(t)) - tr(A(t) + B(t)) det X(t)` at `t`. -/
theorem hasDerivAt_det_twoSided {ι 𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NontriviallyNormedField ι] [NormedAlgebra ι 𝕜] {A B F X : ι → Matrix n n 𝕜} {t : ι}
    (hX : HasDerivAt X (F t - A t * X t - X t * B t) t) :
    HasDerivAt (fun s ↦ (X s).det)
      (((X t).adjugate * F t).trace - (A t + B t).trace * (X t).det) t := by
  have hcomp :=
    ((Matrix.differentiable_det (X t)).hasFDerivAt.restrictScalars ι).comp_hasDerivAt t hX
  refine hcomp.congr_deriv ?_
  change fderiv 𝕜 Matrix.det (X t) (F t - A t * X t - X t * B t) = _
  rw [Matrix.fderiv_det_apply_adjugate, trace_adjugate_mul_rhs]

/-- **Pointwise logarithmic-derivative identity (equation (7), within a set).**
When `X t` is invertible, `(det X)'(t) = tr(X(t)⁻¹ F(t) - (A(t) + B(t))) det X(t)`. -/
theorem hasDerivWithinAt_det_twoSided_of_isUnit {ι 𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NontriviallyNormedField ι] [NormedAlgebra ι 𝕜] {A B F X : ι → Matrix n n 𝕜}
    {S : Set ι} {t : ι} (hX : HasDerivWithinAt X (F t - A t * X t - X t * B t) S t)
    (hinv : IsUnit (X t)) :
    HasDerivWithinAt (fun s ↦ (X s).det)
      (((X t)⁻¹ * F t - (A t + B t)).trace * (X t).det) S t := by
  have hunitDet : IsUnit (X t).det := by rwa [← Matrix.isUnit_iff_isUnit_det]
  have hcomp :=
    ((Matrix.differentiable_det (X t)).hasFDerivAt.restrictScalars ι).comp_hasDerivWithinAt t hX
  refine hcomp.congr_deriv ?_
  change fderiv 𝕜 Matrix.det (X t) (F t - A t * X t - X t * B t) = _
  rw [Matrix.fderiv_det_apply hunitDet, trace_inv_mul_rhs hinv, mul_comm]

/-- **Pointwise logarithmic-derivative identity (equation (7)).**
When `X t` is invertible, `(det X)'(t) = tr(X(t)⁻¹ F(t) - (A(t) + B(t))) det X(t)`. -/
theorem hasDerivAt_det_twoSided_of_isUnit {ι 𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NontriviallyNormedField ι] [NormedAlgebra ι 𝕜] {A B F X : ι → Matrix n n 𝕜} {t : ι}
    (hX : HasDerivAt X (F t - A t * X t - X t * B t) t) (hinv : IsUnit (X t)) :
    HasDerivAt (fun s ↦ (X s).det)
      (((X t)⁻¹ * F t - (A t + B t)).trace * (X t).det) t := by
  have hunitDet : IsUnit (X t).det := by rwa [← Matrix.isUnit_iff_isUnit_det]
  have hcomp :=
    ((Matrix.differentiable_det (X t)).hasFDerivAt.restrictScalars ι).comp_hasDerivAt t hX
  refine hcomp.congr_deriv ?_
  change fderiv 𝕜 Matrix.det (X t) (F t - A t * X t - X t * B t) = _
  rw [Matrix.fderiv_det_apply hunitDet, trace_inv_mul_rhs hinv, mul_comm]

/-- **Scalar linear ODE for `det X` (within a set).**
At any point `t` where `S` has unique derivatives, `derivWithin (fun s ↦ (X s).det) S t` plus
`tr(A(t) + B(t)) det X(t)` equals `tr(X#(t) F(t))`. -/
theorem derivWithin_det_add_trace_mul {ι 𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NontriviallyNormedField ι] [NormedAlgebra ι 𝕜] {A B F X : ι → Matrix n n 𝕜}
    {S : Set ι} {t : ι} (hS : UniqueDiffWithinAt ι S t)
    (hX : HasDerivWithinAt X (F t - A t * X t - X t * B t) S t) :
    derivWithin (fun s ↦ (X s).det) S t + (A t + B t).trace * (X t).det =
      ((X t).adjugate * F t).trace := by
  rw [(hasDerivWithinAt_det_twoSided hX).derivWithin hS, sub_add_cancel]

/-- **Scalar linear ODE for `det X`.**
At any point `t` where `X` has derivative `F t - A t * X t - X t * B t`,
`deriv (fun s ↦ (X s).det) t + tr(A(t) + B(t)) det X(t) = tr(X#(t) F(t))`. -/
theorem deriv_det_add_trace_mul {ι 𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NontriviallyNormedField ι] [NormedAlgebra ι 𝕜] {A B F X : ι → Matrix n n 𝕜} {t : ι}
    (hX : HasDerivAt X (F t - A t * X t - X t * B t) t) :
    deriv (fun s ↦ (X s).det) t + (A t + B t).trace * (X t).det =
      ((X t).adjugate * F t).trace := by
  rw [(hasDerivAt_det_twoSided hX).deriv, sub_add_cancel]

/-- **Logarithmic-derivative quotient identity for invertible solutions (within a set).**
When `X t` is invertible and `S` has unique derivatives at `t`,
`derivWithin (fun s ↦ (X s).det) S t / det X(t) = tr(X(t)⁻¹ F(t)) - tr(A(t) + B(t))`. -/
theorem derivWithin_det_div_det_of_isUnit {ι 𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NontriviallyNormedField ι] [NormedAlgebra ι 𝕜] {A B F X : ι → Matrix n n 𝕜}
    {S : Set ι} {t : ι} (hS : UniqueDiffWithinAt ι S t)
    (hX : HasDerivWithinAt X (F t - A t * X t - X t * B t) S t) (hinv : IsUnit (X t)) :
    derivWithin (fun s ↦ (X s).det) S t / (X t).det =
      ((X t)⁻¹ * F t).trace - (A t + B t).trace := by
  have hunitDet : IsUnit (X t).det := by rwa [← Matrix.isUnit_iff_isUnit_det]
  rw [(hasDerivWithinAt_det_twoSided_of_isUnit hX hinv).derivWithin hS,
    mul_div_cancel_right₀ _ hunitDet.ne_zero, trace_sub]

/-- **Logarithmic-derivative quotient identity for invertible solutions.**
When `X t` is invertible,
`deriv (fun s ↦ (X s).det) t / det X(t) = tr(X(t)⁻¹ F(t)) - tr(A(t) + B(t))`. -/
theorem deriv_det_div_det_of_isUnit {ι 𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NontriviallyNormedField ι] [NormedAlgebra ι 𝕜] {A B F X : ι → Matrix n n 𝕜} {t : ι}
    (hX : HasDerivAt X (F t - A t * X t - X t * B t) t) (hinv : IsUnit (X t)) :
    deriv (fun s ↦ (X s).det) t / (X t).det = ((X t)⁻¹ * F t).trace - (A t + B t).trace := by
  have hunitDet : IsUnit (X t).det := by rwa [← Matrix.isUnit_iff_isUnit_det]
  rw [(hasDerivAt_det_twoSided_of_isUnit hX hinv).deriv,
    mul_div_cancel_right₀ _ hunitDet.ne_zero, trace_sub]

end PointwiseDerivative

section IntegralIdentities

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma continuous_adjugate :
    Continuous (Matrix.adjugate : Matrix n n ℝ → Matrix n n ℝ) := by
  change Continuous fun A : Matrix n n ℝ ↦ fun i j ↦ A.adjugate i j
  rw [continuous_pi_iff]
  intro i
  rw [continuous_pi_iff]
  intro j
  change Continuous fun A : Matrix n n ℝ ↦ A.adjugate i j
  simp only [Matrix.adjugate_apply]
  refine Matrix.differentiable_det.continuous.comp ?_
  change Continuous fun A : Matrix n n ℝ ↦ fun k l ↦ (A.updateRow j (Pi.single i 1)) k l
  rw [continuous_pi_iff]
  intro k
  rw [continuous_pi_iff]
  intro l
  simp only [Matrix.updateRow_apply]
  by_cases hk : k = j
  · simp only [hk, ↓reduceIte]
    exact continuous_const
  · simp only [hk, ↓reduceIte]
    exact (continuous_apply _).comp (continuous_apply _)

private lemma continuousOn_nonsing_inv {X : ℝ → Matrix n n ℝ} {J : Set ℝ}
    (hX : ContinuousOn X J) (hinv : ∀ s ∈ J, IsUnit (X s)) :
    ContinuousOn (fun s ↦ (X s)⁻¹) J := by
  have hdetCont : ContinuousOn (fun s ↦ (X s).det) J :=
    Matrix.differentiable_det.continuous.comp_continuousOn hX
  have hdetNe : ∀ s ∈ J, (X s).det ≠ 0 := by
    intro s hs
    have hu : IsUnit (X s).det := by
      rw [← Matrix.isUnit_iff_isUnit_det]
      exact hinv s hs
    exact hu.ne_zero
  have hadjCont : ContinuousOn (fun s ↦ (X s).adjugate) J :=
    continuous_adjugate.comp_continuousOn hX
  have hsmulCont : ContinuousOn (fun s ↦ (X s).det⁻¹ • (X s).adjugate) J :=
    (hdetCont.inv₀ hdetNe).smul hadjCont
  refine hsmulCont.congr fun s hs ↦ ?_
  rw [Matrix.inv_def, Ring.inverse_eq_inv']

/-- **Main Theorem 2: The General Liouville–Jacobi Identity (equation (5)).**
If `X : ℝ → Matrix n n ℝ` solves the linear nonhomogeneous two-sided differential equation
`X'(t) + A(t) X(t) + X(t) B(t) = F(t)` on an order-connected interval `J ⊆ ℝ` with continuous
coefficient and forcing matrices `A, B, F`, then for all `t₀, t ∈ J`,
```
det X(t) = exp (- ∫ ξ in t₀..t, tr(A(ξ) + B(ξ))) *
  (∫ s in t₀..t, tr(X#(s) F(s)) * exp (∫ ξ in t₀..s, tr(A(ξ) + B(ξ))) + det X(t₀)).
```
No invertibility hypothesis on `X` is required. -/
theorem general_liouville_jacobi_identity {J : Set ℝ} (hJ : J.OrdConnected)
    {A B F X : ℝ → Matrix n n ℝ} (hA : ContinuousOn A J) (hB : ContinuousOn B J)
    (hF : ContinuousOn F J) (hX : IsTwoSidedLinearMatrixSolution J A B F X)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    (X t).det =
      Real.exp (-∫ ξ in t₀..t, (A ξ + B ξ).trace) *
        ((∫ s in t₀..t,
            ((X s).adjugate * F s).trace * Real.exp (∫ ξ in t₀..s, (A ξ + B ξ).trace)) +
          (X t₀).det) := by
  have hsub : uIcc t₀ t ⊆ J := hJ.uIcc_subset ht₀ ht
  have hle : t₀ ⊓ t ≤ t₀ ⊔ t := inf_le_sup
  have hXcont : ContinuousOn X J := fun s hs ↦ (hX s hs).continuousWithinAt
  have hpCont : ContinuousOn (fun s ↦ (A s + B s).trace) J :=
    continuous_id.matrix_trace.comp_continuousOn (hA.add hB)
  have hqCont : ContinuousOn (fun s ↦ ((X s).adjugate * F s).trace) J :=
    continuous_id.matrix_trace.comp_continuousOn
      ((continuous_adjugate.comp_continuousOn hXcont).mul hF)
  set p' : ℝ → ℝ := fun u ↦ (A (projIcc (t₀ ⊓ t) (t₀ ⊔ t) hle u) +
    B (projIcc (t₀ ⊓ t) (t₀ ⊔ t) hle u)).trace
  have hp'Cont : Continuous p' :=
    (hpCont.mono hsub).comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun u ↦ Subtype.mem _
  have hp'Eq (u : ℝ) (hu : u ∈ uIcc t₀ t) : p' u = (A u + B u).trace := by
    simp only [p', projIcc_of_mem hle hu]
  set I : ℝ → ℝ := fun u ↦ ∫ ξ in t₀..u, p' ξ
  have hIderivAll : ∀ u : ℝ, HasDerivAt I (p' u) u :=
    fun u ↦ (hp'Cont.integral_hasStrictDerivAt t₀ u).hasDerivAt
  have hIEq (u : ℝ) (hu : u ∈ uIcc t₀ t) : I u = ∫ ξ in t₀..u, (A ξ + B ξ).trace := by
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    exact hp'Eq ξ (uIcc_subset_uIcc left_mem_uIcc hu hξ)
  set Φ : ℝ → ℝ := fun u ↦ Real.exp (I u) * (X u).det
  have hΦderiv : ∀ u ∈ uIcc t₀ t,
      HasDerivWithinAt Φ (((X u).adjugate * F u).trace * Real.exp (I u)) (uIcc t₀ t) u := by
    intro u hu
    have hId : HasDerivWithinAt I (p' u) (uIcc t₀ t) u := (hIderivAll u).hasDerivWithinAt
    have hdetd := (hasDerivWithinAt_det_twoSided (hX u (hsub hu))).mono hsub
    refine (hId.exp.mul hdetd).congr_deriv ?_
    rw [hp'Eq u hu]
    ring
  have hΦCont : ContinuousOn Φ (uIcc t₀ t) :=
    fun u hu ↦ (hΦderiv u hu).continuousWithinAt
  have hICont : Continuous I := continuous_iff_continuousAt.mpr fun u ↦ (hIderivAll u).continuousAt
  have hintCont : ContinuousOn (fun u ↦ ((X u).adjugate * F u).trace * Real.exp (I u))
      (uIcc t₀ t) :=
    (hqCont.mono hsub).mul (Real.continuous_exp.comp hICont).continuousOn
  have hftc :
      ∫ s in t₀..t, ((X s).adjugate * F s).trace * Real.exp (I s) = Φ t - Φ t₀ := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right hΦCont (fun x hx ↦ ?_)
      hintCont.intervalIntegrable
    exact ((hΦderiv x (Ioo_subset_Icc_self hx)).hasDerivAt
      (Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Icc_self)).hasDerivWithinAt
  have hintEq :
      (∫ s in t₀..t, ((X s).adjugate * F s).trace * Real.exp (∫ ξ in t₀..s, (A ξ + B ξ).trace)) =
        ∫ s in t₀..t, ((X s).adjugate * F s).trace * Real.exp (I s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [hIEq s hs]
  have hΦt₀ : Φ t₀ = (X t₀).det := by
    simp [Φ, I]
  have hΦt : Φ t = Real.exp (∫ ξ in t₀..t, (A ξ + B ξ).trace) * (X t).det := by
    simp [Φ, hIEq t right_mem_uIcc]
  have hsum :
      (∫ s in t₀..t,
          ((X s).adjugate * F s).trace * Real.exp (∫ ξ in t₀..s, (A ξ + B ξ).trace)) +
        (X t₀).det =
        Real.exp (∫ ξ in t₀..t, (A ξ + B ξ).trace) * (X t).det := by
    rw [hintEq, hftc, hΦt, hΦt₀]
    ring
  rw [hsum, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- **Theorem 1 (equation (4)): Left-multiplication nonhomogeneous Liouville–Jacobi identity.**
Specializing `general_liouville_jacobi_identity` to `B = 0` recovers the integral formula for
`X'(t) + A(t) X(t) = F(t)` in terms of the row-replacement determinant sum `D_{X,F}`. -/
theorem left_nonhomogeneous_liouville_jacobi {J : Set ℝ} (hJ : J.OrdConnected)
    {A F X : ℝ → Matrix n n ℝ} (hA : ContinuousOn A J) (hF : ContinuousOn F J)
    (hX : ∀ t ∈ J, HasDerivWithinAt X (F t - A t * X t) J t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    (X t).det =
      Real.exp (-∫ ξ in t₀..t, (A ξ).trace) *
        ((∫ s in t₀..t,
            rowReplacementDetSum (X s) (F s) * Real.exp (∫ ξ in t₀..s, (A ξ).trace)) +
          (X t₀).det) := by
  have hsol : IsTwoSidedLinearMatrixSolution J A (fun _ ↦ 0) F X := by
    intro s hs
    simpa only [Matrix.mul_zero, sub_zero] using hX s hs
  have hmain := general_liouville_jacobi_identity hJ hA continuousOn_const hF hsol ht₀ ht
  simpa only [add_zero, rowReplacementDetSum_eq_trace_adjugate_mul] using hmain

/-- **Equation (2): Two-sided homogeneous generalized Liouville formula.**
Specializing `general_liouville_jacobi_identity` to `F = 0` gives the determinant formula for
`X'(t) + A(t) X(t) + X(t) B(t) = 0`. -/
theorem twoSided_homogeneous_liouville_jacobi {J : Set ℝ} (hJ : J.OrdConnected)
    {A B X : ℝ → Matrix n n ℝ} (hA : ContinuousOn A J) (hB : ContinuousOn B J)
    (hX : ∀ t ∈ J, HasDerivWithinAt X (-(A t * X t + X t * B t)) J t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    (X t).det = (X t₀).det * Real.exp (-∫ ξ in t₀..t, (A ξ + B ξ).trace) := by
  have hsol : IsTwoSidedLinearMatrixSolution J A B (fun _ ↦ 0) X := by
    intro s hs
    convert hX s hs using 1
    abel_nf
    simp only [zero_add]
  have hmain := general_liouville_jacobi_identity hJ hA hB continuousOn_const hsol ht₀ ht
  simp only [Matrix.mul_zero, trace_zero, zero_mul, intervalIntegral.integral_zero,
    zero_add] at hmain
  rw [hmain, mul_comm]

/-- **Classical Liouville–Jacobi identity (equation (2) with `B = 0, F = 0`).**
For `X'(t) + A(t) X(t) = 0`, `det X(t) = det X(t₀) * exp (- ∫ ξ in t₀..t, tr A(ξ))`. -/
theorem classical_liouville_jacobi {J : Set ℝ} (hJ : J.OrdConnected)
    {A X : ℝ → Matrix n n ℝ} (hA : ContinuousOn A J)
    (hX : ∀ t ∈ J, HasDerivWithinAt X (-(A t * X t)) J t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    (X t).det = (X t₀).det * Real.exp (-∫ ξ in t₀..t, (A ξ).trace) := by
  have hX' : ∀ s ∈ J, HasDerivWithinAt X (-(A s * X s + X s * (0 : Matrix n n ℝ))) J s := by
    intro s hs
    simpa only [Matrix.mul_zero, add_zero] using hX s hs
  simpa only [add_zero] using
    twoSided_homogeneous_liouville_jacobi hJ hA continuousOn_const hX' ht₀ ht

/-- **Main Theorem 3: Exponential trace formula for invertible solutions (equation (6)).**
If `X : ℝ → Matrix n n ℝ` solves `X'(t) + A(t) X(t) + X(t) B(t) = F(t)` on an order-connected
interval `J ⊆ ℝ` with continuous `A, B, F` and `IsUnit (X s)` for all `s ∈ J`, then for all
`t₀, t ∈ J`,
```
det X(t) = det X(t₀) * exp (∫ s in t₀..t, tr(X(s)⁻¹ F(s) - (A(s) + B(s)))).
``` -/
theorem general_liouville_jacobi_invertible {J : Set ℝ} (hJ : J.OrdConnected)
    {A B F X : ℝ → Matrix n n ℝ} (hA : ContinuousOn A J) (hB : ContinuousOn B J)
    (hF : ContinuousOn F J) (hX : IsTwoSidedLinearMatrixSolution J A B F X)
    (hinv : ∀ s ∈ J, IsUnit (X s))
    {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    (X t).det =
      (X t₀).det * Real.exp (∫ s in t₀..t, ((X s)⁻¹ * F s - (A s + B s)).trace) := by
  have hXcont : ContinuousOn X J := fun s hs ↦ (hX s hs).continuousWithinAt
  have hinvCont : ContinuousOn (fun s ↦ (X s)⁻¹) J := continuousOn_nonsing_inv hXcont hinv
  have hgCont : ContinuousOn (fun s ↦ ((X s)⁻¹ * F s - (A s + B s)).trace) J :=
    continuous_id.matrix_trace.comp_continuousOn ((hinvCont.mul hF).sub (hA.add hB))
  have hdet : ∀ s ∈ J,
      HasDerivWithinAt (fun u ↦ (X u).det)
        (((X s)⁻¹ * F s - (A s + B s)).trace • (X s).det) J s := by
    intro s hs
    simpa only [smul_eq_mul] using hasDerivWithinAt_det_twoSided_of_isUnit (hX s hs) (hinv s hs)
  have heq := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul hJ hgCont hdet ht₀ ht
  simpa only [smul_eq_mul, mul_comm] using heq

end IntegralIdentities

end Papers.arxiv_2507_14927
