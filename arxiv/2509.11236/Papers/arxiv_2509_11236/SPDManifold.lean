
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emre Sahinoglu, Shahin Shahrampour, "Online
   Optimization on Hadamard Manifolds: Curvature Independent Regret Bounds on Horospherically
   Convex Objectives", arXiv:2509.11236, https://arxiv.org/abs/2509.11236. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Metric.Busemann
public import PaperLib.Geometry.Riemannian.PositiveDefiniteMetric
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Matrix.Exponential.Log

import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog
import TauCeti.Topology.Instances.Matrix

/-!
# Symmetric Positive-Definite (SPD) Manifold Geometry Under the Affine-Invariant Metric

Foundational geometry of the manifold `SPD(n)` (`Matrix.PosDefMatrix (Fin n)`) equipped with the
affine-invariant Riemannian metric `⟨U, V⟩_X = Tr(X⁻¹ U X⁻¹ V)` (`arXiv:2509.11236v1`,
Section IV):

* `SPDMatrix`, `spdExp`, `coe_spdExp`, `spdExp_zero`, `spdLog`, `spdLog_def`, `spdLog_isSymm`,
  `spdLog_self`, `spdExp_spdLog`, `spdLog_spdExp`.
* `traceMetric_spdLog_self`, `posDefMatrix_geodesic_eq_spdExp`, `coe_posDefMatrix_geodesic_eq_rpow`,
  `isIsometricLine_spdExp`, `isIsometricRay_spdExp`.
* Matrix calculus and trace-metric utilities (`traceMulCLM`, `hasDerivAt_spdExp`,
  `abs_traceMetric_le`, `eq_zero_of_traceMetric_eq_zero`) shared across Section IV experiment
  models.

## Source correspondence
* `numerical.tex` (`arXiv:2509.11236v1`):
  * Section IV (`numerical.tex:26-29`): `SPDMatrix`, `spdExp`, `spdLog`,
    `posDefMatrix_geodesic_eq_spdExp`, `coe_posDefMatrix_geodesic_eq_rpow`.
-/

public section

noncomputable section

open Finset Filter Matrix Topology Unitary
open scoped BigOperators Matrix MatrixOrder

namespace Papers.arxiv_2509_11236

section SPDManifold

/-- The manifold `SPD(n)` of `n × n` real symmetric positive-definite matrices
(`numerical.tex:29`), realized as `Matrix.PosDefMatrix (Fin n)`. -/
abbrev SPDMatrix (n : ℕ) := Matrix.PosDefMatrix (Fin n)

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma isSymm_iff_isHermitian {m : Type*} (A : Matrix m m ℝ) :
    A.IsSymm ↔ A.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.symm

theorem transpose_coe_posDef {m : Type*} (X : Matrix.PosDefMatrix m) :
    (X : Matrix m m ℝ)ᵀ = (X : Matrix m m ℝ) := by
  have h := X.prop.1.eq
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h

theorem coe_invSqrt_mul_coe_invSqrt (X : Matrix.PosDefMatrix n) :
    (X.invSqrt : Matrix n n ℝ) * (X.invSqrt : Matrix n n ℝ) = (X : Matrix n n ℝ)⁻¹ := by
  symm
  refine Matrix.inv_eq_right_inv ?_
  calc
    (X : Matrix n n ℝ) * ((X.invSqrt : Matrix n n ℝ) * (X.invSqrt : Matrix n n ℝ))
        = ((X.sqrt : Matrix n n ℝ) * (X.sqrt : Matrix n n ℝ)) *
            ((X.invSqrt : Matrix n n ℝ) * (X.invSqrt : Matrix n n ℝ)) := by
          rw [PosDefMatrix.sqrt_mul_sqrt]
    _ = (X.sqrt : Matrix n n ℝ) *
          ((X.sqrt : Matrix n n ℝ) * (X.invSqrt : Matrix n n ℝ)) *
          (X.invSqrt : Matrix n n ℝ) := by simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [PosDefMatrix.sqrt_mul_invSqrt, Matrix.mul_one, PosDefMatrix.sqrt_mul_invSqrt]

theorem coe_inv_mul_sqrt (X : Matrix.PosDefMatrix n) :
    (X : Matrix n n ℝ)⁻¹ * (X.sqrt : Matrix n n ℝ) = (X.invSqrt : Matrix n n ℝ) := by
  rw [← coe_invSqrt_mul_coe_invSqrt X, Matrix.mul_assoc, PosDefMatrix.invSqrt_mul_sqrt,
    Matrix.mul_one]

theorem coe_sqrt_mul_inv (X : Matrix.PosDefMatrix n) :
    (X.sqrt : Matrix n n ℝ) * (X : Matrix n n ℝ)⁻¹ = (X.invSqrt : Matrix n n ℝ) := by
  rw [← coe_invSqrt_mul_coe_invSqrt X, ← Matrix.mul_assoc, PosDefMatrix.sqrt_mul_invSqrt,
    Matrix.one_mul]

theorem posDef_invSqrt_conj (X Y : Matrix.PosDefMatrix n) :
    ((X.invSqrt : Matrix n n ℝ) * (Y : Matrix n n ℝ) * (X.invSqrt : Matrix n n ℝ)).PosDef := by
  have hS := X.invSqrt.prop
  have h := Y.prop.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hS.isUnit)
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial, transpose_coe_posDef X.invSqrt] at h

theorem isHermitian_invSqrt_conj (X : Matrix.PosDefMatrix n) {U : Matrix n n ℝ}
    (hU : U.IsSymm) :
    ((X.invSqrt : Matrix n n ℝ) * U * (X.invSqrt : Matrix n n ℝ)).IsHermitian := by
  have hU' : U.IsHermitian := (isSymm_iff_isHermitian U).mp hU
  have h := Matrix.isHermitian_conjTranspose_mul_mul (X.invSqrt : Matrix n n ℝ) hU'
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial, transpose_coe_posDef X.invSqrt] at h

theorem inv_invSqrt_conj (X Y : Matrix.PosDefMatrix n) :
    ((X.invSqrt : Matrix n n ℝ) * (Y : Matrix n n ℝ) * (X.invSqrt : Matrix n n ℝ))⁻¹ =
      (X.sqrt : Matrix n n ℝ) * (Y : Matrix n n ℝ)⁻¹ * (X.sqrt : Matrix n n ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  have hY_unit : IsUnit (Y : Matrix n n ℝ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp Y.prop.isUnit
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (X.invSqrt : Matrix n n ℝ) (X.sqrt : Matrix n n ℝ),
    PosDefMatrix.invSqrt_mul_sqrt, Matrix.one_mul,
    ← Matrix.mul_assoc (Y : Matrix n n ℝ) (Y : Matrix n n ℝ)⁻¹,
    Matrix.mul_nonsing_inv _ hY_unit, Matrix.one_mul, PosDefMatrix.invSqrt_mul_sqrt]

theorem traceMetric_eq_trace_invSqrt (X : Matrix.PosDefMatrix n) (U V : Matrix n n ℝ) :
    PosDefMatrix.traceMetric X U V =
      (((X.invSqrt : Matrix n n ℝ) * U * (X.invSqrt : Matrix n n ℝ)) *
        ((X.invSqrt : Matrix n n ℝ) * V * (X.invSqrt : Matrix n n ℝ))).trace := by
  rw [PosDefMatrix.traceMetric_def, ← coe_invSqrt_mul_coe_invSqrt X]
  set S : Matrix n n ℝ := (X.invSqrt : Matrix n n ℝ)
  calc
    (S * S * U * (S * S) * V).trace
        = (S * (S * U * S * (S * V))).trace := by simp only [Matrix.mul_assoc]
    _ = ((S * U * S * (S * V)) * S).trace := Matrix.trace_mul_comm _ _
    _ = ((S * U * S) * (S * V * S)).trace := by simp only [Matrix.mul_assoc]

private lemma traceMetric_conj_sqrt (X : Matrix.PosDefMatrix n) (A B : Matrix n n ℝ) :
    PosDefMatrix.traceMetric X
        ((X.sqrt : Matrix n n ℝ) * A * (X.sqrt : Matrix n n ℝ))
        ((X.sqrt : Matrix n n ℝ) * B * (X.sqrt : Matrix n n ℝ)) =
      (A * B).trace := by
  rw [traceMetric_eq_trace_invSqrt]
  have hA :
      (X.invSqrt : Matrix n n ℝ) * ((X.sqrt : Matrix n n ℝ) * A * (X.sqrt : Matrix n n ℝ)) *
          (X.invSqrt : Matrix n n ℝ) = A := by
    simp only [Matrix.mul_assoc, PosDefMatrix.sqrt_mul_invSqrt, Matrix.mul_one]
    rw [← Matrix.mul_assoc (X.invSqrt : Matrix n n ℝ), PosDefMatrix.invSqrt_mul_sqrt,
      Matrix.one_mul]
  have hB :
      (X.invSqrt : Matrix n n ℝ) * ((X.sqrt : Matrix n n ℝ) * B * (X.sqrt : Matrix n n ℝ)) *
          (X.invSqrt : Matrix n n ℝ) = B := by
    simp only [Matrix.mul_assoc, PosDefMatrix.sqrt_mul_invSqrt, Matrix.mul_one]
    rw [← Matrix.mul_assoc (X.invSqrt : Matrix n n ℝ), PosDefMatrix.invSqrt_mul_sqrt,
      Matrix.one_mul]
  rw [hA, hB]

/-- Nonnegativity of the affine-invariant trace metric `⟨U, U⟩_X ≥ 0` for symmetric `U`. -/
theorem traceMetric_nonneg (X : Matrix.PosDefMatrix n) {U : Matrix n n ℝ} (hU : U.IsSymm) :
    0 ≤ PosDefMatrix.traceMetric X U U := by
  rw [traceMetric_eq_trace_invSqrt]
  set W : Matrix n n ℝ := (X.invSqrt : Matrix n n ℝ) * U * (X.invSqrt : Matrix n n ℝ)
  have hW : Wᵀ = W := by
    have h := (isHermitian_invSqrt_conj X hU).eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hsq : (W * W).trace = PosDefMatrix.frobNormSq W := by
    rw [PosDefMatrix.frobNormSq_eq_trace_transpose_mul, hW]
  rw [hsq]
  exact PosDefMatrix.frobNormSq_nonneg W

/-- Definiteness of `PosDefMatrix.traceMetric X`: `⟨U, U⟩_X = 0` implies `U = 0` for symmetric
`U`. -/
theorem eq_zero_of_traceMetric_eq_zero (X : Matrix.PosDefMatrix n) {U : Matrix n n ℝ}
    (hU : U.IsSymm) (h0 : PosDefMatrix.traceMetric X U U = 0) : U = 0 := by
  rw [traceMetric_eq_trace_invSqrt] at h0
  set W : Matrix n n ℝ := (X.invSqrt : Matrix n n ℝ) * U * (X.invSqrt : Matrix n n ℝ)
  have hW : Wᵀ = W := by
    have h := (isHermitian_invSqrt_conj X hU).eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hfrob : PosDefMatrix.frobNorm W = 0 := by
    rw [PosDefMatrix.frobNorm_def, PosDefMatrix.frobNormSq_eq_trace_transpose_mul, hW, h0,
      Real.sqrt_zero]
  have hW0 : W = 0 := (PosDefMatrix.frobNorm_eq_zero_iff W).mp hfrob
  calc
    U = (X.sqrt : Matrix n n ℝ) * W * (X.sqrt : Matrix n n ℝ) := by
      simp only [W, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (X.sqrt : Matrix n n ℝ) (X.invSqrt : Matrix n n ℝ),
        PosDefMatrix.sqrt_mul_invSqrt, Matrix.one_mul,
        PosDefMatrix.invSqrt_mul_sqrt, Matrix.mul_one]
    _ = 0 := by rw [hW0, Matrix.mul_zero, Matrix.zero_mul]

/-- Cauchy–Schwarz inequality for `PosDefMatrix.traceMetric X` on symmetric matrices. -/
theorem abs_traceMetric_le (X : Matrix.PosDefMatrix n) {U V : Matrix n n ℝ}
    (hU : U.IsSymm) (hV : V.IsSymm) :
    |PosDefMatrix.traceMetric X U V| ≤
      √(PosDefMatrix.traceMetric X U U) * √(PosDefMatrix.traceMetric X V V) := by
  rw [traceMetric_eq_trace_invSqrt, traceMetric_eq_trace_invSqrt, traceMetric_eq_trace_invSqrt]
  set A : Matrix n n ℝ := (X.invSqrt : Matrix n n ℝ) * U * (X.invSqrt : Matrix n n ℝ)
  set B : Matrix n n ℝ := (X.invSqrt : Matrix n n ℝ) * V * (X.invSqrt : Matrix n n ℝ)
  have hA : Aᵀ = A := by
    have h := (isHermitian_invSqrt_conj X hU).eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hB : Bᵀ = B := by
    have h := (isHermitian_invSqrt_conj X hV).eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hAA : (A * A).trace = ∑ i : n, ∑ j : n, A i j ^ 2 := by
    rw [← PosDefMatrix.frobNormSq_def, PosDefMatrix.frobNormSq_eq_trace_transpose_mul, hA]
  have hBB : (B * B).trace = ∑ i : n, ∑ j : n, B i j ^ 2 := by
    rw [← PosDefMatrix.frobNormSq_def, PosDefMatrix.frobNormSq_eq_trace_transpose_mul, hB]
  have hAB : (A * B).trace = ∑ p : n × n, A p.1 p.2 * B p.1 p.2 := by
    rw [Matrix.trace, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hBj : B j i = B i j := congr_fun (congr_fun hB i) j
    rw [hBj]
  have hAA' : (A * A).trace = ∑ p : n × n, A p.1 p.2 ^ 2 := by
    rw [hAA, Fintype.sum_prod_type]
  have hBB' : (B * B).trace = ∑ p : n × n, B p.1 p.2 ^ 2 := by
    rw [hBB, Fintype.sum_prod_type]
  rw [hAB, hAA', hBB']
  let u : EuclideanSpace ℝ (n × n) := (EuclideanSpace.equiv (n × n) ℝ).symm fun p ↦ A p.1 p.2
  let v : EuclideanSpace ℝ (n × n) := (EuclideanSpace.equiv (n × n) ℝ).symm fun p ↦ B p.1 p.2
  have hcs := abs_real_inner_le_norm u v
  have huv : inner ℝ u v = ∑ p : n × n, A p.1 p.2 * B p.1 p.2 := by
    simp [u, v, PiLp.inner_apply, mul_comm]
  have hu : ‖u‖ = √(∑ p : n × n, A p.1 p.2 ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp [u, sq_abs]
  have hv : ‖v‖ = √(∑ p : n × n, B p.1 p.2 ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp [v, sq_abs]
  simpa only [huv, hu, hv] using hcs

private lemma isHermitian_smul {m : Type*} {A : Matrix m m ℝ} (hA : A.IsHermitian) (r : ℝ) :
    (r • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.eq]

/-- Affine-invariant Riemannian exponential map
`Exp_X(U) = X^{1/2} exp(X^{-1/2} U X^{-1/2}) X^{1/2}` (`numerical.tex:29`), valued in
`Matrix.PosDefMatrix n`. -/
def spdExp (X : Matrix.PosDefMatrix n) (U : Matrix n n ℝ) (hU : U.IsSymm) :
    Matrix.PosDefMatrix n :=
  ⟨(X.sqrt : Matrix n n ℝ) *
      NormedSpace.exp ((X.invSqrt : Matrix n n ℝ) * U * (X.invSqrt : Matrix n n ℝ)) *
      (X.sqrt : Matrix n n ℝ), by
    have hexp :
        (NormedSpace.exp ((X.invSqrt : Matrix n n ℝ) * U * (X.invSqrt : Matrix n n ℝ))).PosDef :=
      (isHermitian_invSqrt_conj X hU).posDef_exp
    have h := hexp.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit X.sqrt.prop.isUnit)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, transpose_coe_posDef X.sqrt] at h⟩

/-- Coercion of `spdExp X U hU` to `Matrix n n ℝ`. -/
@[simp]
theorem coe_spdExp (X : Matrix.PosDefMatrix n) (U : Matrix n n ℝ) (hU : U.IsSymm) :
    (spdExp X U hU : Matrix n n ℝ) =
      (X.sqrt : Matrix n n ℝ) *
        NormedSpace.exp ((X.invSqrt : Matrix n n ℝ) * U * (X.invSqrt : Matrix n n ℝ)) *
        (X.sqrt : Matrix n n ℝ) := by
  unfold spdExp
  rfl

/-- `Exp_X(0) = X` for any `X : Matrix.PosDefMatrix n`. -/
@[simp]
theorem spdExp_zero (X : Matrix.PosDefMatrix n) :
    spdExp X 0 Matrix.isSymm_zero = X := by
  ext : 1
  rw [coe_spdExp, Matrix.mul_zero, Matrix.zero_mul, NormedSpace.exp_zero, Matrix.mul_one,
    PosDefMatrix.sqrt_mul_sqrt]

theorem coe_invSqrt_exp {P : Matrix n n ℝ} (hP : P.IsHermitian) (t : ℝ) :
    ((⟨NormedSpace.exp (t • P),
      (by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hP.eq] :
        (t • P).IsHermitian).posDef_exp⟩ :
      Matrix.PosDefMatrix n).invSqrt : Matrix n n ℝ) = NormedSpace.exp (-(t / 2) • P) := by
  rw [PosDefMatrix.coe_invSqrt]
  change (NormedSpace.exp (t • P)) ^ (-(1 / 2 : ℝ)) = _
  rw [(isHermitian_smul hP t).posDef_exp.rpow_eq_exp_smul_cfc_log,
    (isHermitian_smul hP t).cfc_log_exp, smul_smul, show -(1 / 2 : ℝ) * t = -(t / 2) by ring]

/-- Affine-invariant Riemannian logarithmic map
`Log_X(Y) = X^{1/2} log(X^{-1/2} Y X^{-1/2}) X^{1/2}` (`numerical.tex:29`). -/
def spdLog (X Y : Matrix.PosDefMatrix n) : Matrix n n ℝ :=
  (X.sqrt : Matrix n n ℝ) *
    cfc Real.log ((X.invSqrt : Matrix n n ℝ) * (Y : Matrix n n ℝ) * (X.invSqrt : Matrix n n ℝ)) *
    (X.sqrt : Matrix n n ℝ)

/-- Unfolding lemma for `spdLog`. -/
theorem spdLog_def (X Y : Matrix.PosDefMatrix n) :
    spdLog X Y =
      (X.sqrt : Matrix n n ℝ) *
        cfc Real.log
          ((X.invSqrt : Matrix n n ℝ) * (Y : Matrix n n ℝ) * (X.invSqrt : Matrix n n ℝ)) *
        (X.sqrt : Matrix n n ℝ) := by
  unfold spdLog
  rfl

/-- `spdLog X Y` is symmetric, so it lies in the tangent space `T_X SPD(n)`. -/
theorem spdLog_isSymm (X Y : Matrix.PosDefMatrix n) : (spdLog X Y).IsSymm := by
  rw [isSymm_iff_isHermitian, spdLog_def]
  have hlog :
      (cfc Real.log
        ((X.invSqrt : Matrix n n ℝ) * (Y : Matrix n n ℝ) *
          (X.invSqrt : Matrix n n ℝ))).IsHermitian :=
    cfc_predicate Real.log _
  have h := Matrix.isHermitian_conjTranspose_mul_mul (X.sqrt : Matrix n n ℝ) hlog
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial, transpose_coe_posDef X.sqrt] at h

/-- `Log_X(X) = 0` for any `X : Matrix.PosDefMatrix n`. -/
@[simp]
theorem spdLog_self (X : Matrix.PosDefMatrix n) : spdLog X X = 0 := by
  rw [spdLog_def]
  have h1 :
      (X.invSqrt : Matrix n n ℝ) * (X : Matrix n n ℝ) * (X.invSqrt : Matrix n n ℝ) = 1 := by
    rw [← PosDefMatrix.sqrt_mul_sqrt X]
    calc
      (X.invSqrt : Matrix n n ℝ) * ((X.sqrt : Matrix n n ℝ) * (X.sqrt : Matrix n n ℝ)) *
          (X.invSqrt : Matrix n n ℝ)
          = ((X.invSqrt : Matrix n n ℝ) * (X.sqrt : Matrix n n ℝ)) *
              ((X.sqrt : Matrix n n ℝ) * (X.invSqrt : Matrix n n ℝ)) := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [PosDefMatrix.invSqrt_mul_sqrt, PosDefMatrix.sqrt_mul_invSqrt, Matrix.one_mul]
  rw [h1, ← NormedSpace.exp_zero (𝔸 := Matrix n n ℝ),
    Matrix.IsHermitian.cfc_log_exp Matrix.isHermitian_zero, Matrix.mul_zero, Matrix.zero_mul]

/-- Right-inverse identity `Exp_X(Log_X(Y)) = Y` on `Matrix.PosDefMatrix n`. -/
@[simp]
theorem spdExp_spdLog (X Y : Matrix.PosDefMatrix n) :
    spdExp X (spdLog X Y) (spdLog_isSymm X Y) = Y := by
  ext : 1
  rw [coe_spdExp, spdLog_def]
  have hconj :
      (X.invSqrt : Matrix n n ℝ) *
          ((X.sqrt : Matrix n n ℝ) *
            cfc Real.log
              ((X.invSqrt : Matrix n n ℝ) * (Y : Matrix n n ℝ) * (X.invSqrt : Matrix n n ℝ)) *
            (X.sqrt : Matrix n n ℝ)) *
          (X.invSqrt : Matrix n n ℝ) =
        cfc Real.log
          ((X.invSqrt : Matrix n n ℝ) * (Y : Matrix n n ℝ) * (X.invSqrt : Matrix n n ℝ)) := by
    simp only [Matrix.mul_assoc, PosDefMatrix.sqrt_mul_invSqrt, Matrix.mul_one]
    rw [← Matrix.mul_assoc (X.invSqrt : Matrix n n ℝ) (X.sqrt : Matrix n n ℝ),
      PosDefMatrix.invSqrt_mul_sqrt, Matrix.one_mul]
  rw [hconj, (posDef_invSqrt_conj X Y).exp_cfc_log]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (X.sqrt : Matrix n n ℝ) (X.invSqrt : Matrix n n ℝ),
    PosDefMatrix.sqrt_mul_invSqrt, Matrix.one_mul, PosDefMatrix.invSqrt_mul_sqrt, Matrix.mul_one]

/-- Left-inverse identity `Log_X(Exp_X(U)) = U` for symmetric `U`. -/
@[simp]
theorem spdLog_spdExp (X : Matrix.PosDefMatrix n) (U : Matrix n n ℝ) (hU : U.IsSymm) :
    spdLog X (spdExp X U hU) = U := by
  rw [spdLog_def, coe_spdExp]
  have hconj :
      (X.invSqrt : Matrix n n ℝ) *
          ((X.sqrt : Matrix n n ℝ) *
            NormedSpace.exp ((X.invSqrt : Matrix n n ℝ) * U * (X.invSqrt : Matrix n n ℝ)) *
            (X.sqrt : Matrix n n ℝ)) *
          (X.invSqrt : Matrix n n ℝ) =
        NormedSpace.exp ((X.invSqrt : Matrix n n ℝ) * U * (X.invSqrt : Matrix n n ℝ)) := by
    simp only [Matrix.mul_assoc, PosDefMatrix.sqrt_mul_invSqrt, Matrix.mul_one]
    rw [← Matrix.mul_assoc (X.invSqrt : Matrix n n ℝ) (X.sqrt : Matrix n n ℝ),
      PosDefMatrix.invSqrt_mul_sqrt, Matrix.one_mul]
  rw [hconj, (isHermitian_invSqrt_conj X hU).cfc_log_exp]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (X.sqrt : Matrix n n ℝ) (X.invSqrt : Matrix n n ℝ),
    PosDefMatrix.sqrt_mul_invSqrt, Matrix.one_mul, PosDefMatrix.invSqrt_mul_sqrt, Matrix.mul_one]

/-- `⟨Log_X(Y), Log_X(Y)⟩_X = d(X, Y)^2`. -/
theorem traceMetric_spdLog_self (X Y : Matrix.PosDefMatrix n) :
    PosDefMatrix.traceMetric X (spdLog X Y) (spdLog X Y) = dist X Y ^ 2 := by
  rw [spdLog_def, traceMetric_conj_sqrt, PosDefMatrix.dist_def, PosDefMatrix.frobNorm_sq,
    PosDefMatrix.frobNormSq_eq_trace_transpose_mul]
  set L : Matrix n n ℝ :=
    cfc Real.log ((X.invSqrt : Matrix n n ℝ) * (Y : Matrix n n ℝ) * (X.invSqrt : Matrix n n ℝ))
  have hL_herm : L.IsHermitian := cfc_predicate Real.log _
  have hLt : Lᵀ = L := by
    have h := hL_herm.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  simp only [L, PosDefMatrix.coe_invSqrt] at hLt ⊢
  rw [hLt]

/-- The canonical affine-invariant geodesic `PosDefMatrix.geodesic X Y t` equals
`spdExp X (t • spdLog X Y)` (`numerical.tex:29`). -/
theorem posDefMatrix_geodesic_eq_spdExp (X Y : Matrix.PosDefMatrix n) (t : ℝ) :
    PosDefMatrix.geodesic X Y t = spdExp X (t • spdLog X Y) ((spdLog_isSymm X Y).smul t) := by
  ext : 1
  rw [PosDefMatrix.coe_geodesic, coe_spdExp, spdLog_def, Matrix.mul_smul, Matrix.smul_mul]
  have hconj :
      (X.invSqrt : Matrix n n ℝ) *
          ((X.sqrt : Matrix n n ℝ) *
            cfc Real.log
              ((X.invSqrt : Matrix n n ℝ) * (Y : Matrix n n ℝ) * (X.invSqrt : Matrix n n ℝ)) *
            (X.sqrt : Matrix n n ℝ)) *
          (X.invSqrt : Matrix n n ℝ) =
        cfc Real.log
          ((X.invSqrt : Matrix n n ℝ) * (Y : Matrix n n ℝ) * (X.invSqrt : Matrix n n ℝ)) := by
    simp only [Matrix.mul_assoc, PosDefMatrix.sqrt_mul_invSqrt, Matrix.mul_one]
    rw [← Matrix.mul_assoc (X.invSqrt : Matrix n n ℝ) (X.sqrt : Matrix n n ℝ),
      PosDefMatrix.invSqrt_mul_sqrt, Matrix.one_mul]
  rw [hconj, PosDefMatrix.coe_sqrt, PosDefMatrix.coe_invSqrt]

/-- Closed-form matrix power representation
`γ(t) = X^{1/2} (X^{-1/2} Y X^{-1/2})^t X^{1/2}` (`numerical.tex:29`). -/
theorem coe_posDefMatrix_geodesic_eq_rpow (X Y : Matrix.PosDefMatrix n) (t : ℝ) :
    (PosDefMatrix.geodesic X Y t : Matrix n n ℝ) =
      (X.sqrt : Matrix n n ℝ) *
        ((X.invSqrt : Matrix n n ℝ) * (Y : Matrix n n ℝ) * (X.invSqrt : Matrix n n ℝ)) ^ t *
        (X.sqrt : Matrix n n ℝ) := by
  rw [PosDefMatrix.coe_geodesic]
  simp only [← PosDefMatrix.coe_sqrt, ← PosDefMatrix.coe_invSqrt]
  rw [← (posDef_invSqrt_conj X Y).rpow_eq_exp_smul_cfc_log t]

/-- A unit-speed exponential curve `t ↦ spdExp X (t • U) _` is an isometric line on
`Matrix.PosDefMatrix n`. -/
theorem isIsometricLine_spdExp (X : Matrix.PosDefMatrix n) {U : Matrix n n ℝ} (hU : U.IsSymm)
    (hnorm : PosDefMatrix.traceMetric X U U = 1) :
    Metric.IsIsometricLine (fun t : ℝ ↦ spdExp X (t • U) (hU.smul t)) := by
  rw [Metric.isIsometricLine_iff]
  intro s t
  let W : Matrix n n ℝ := (X.invSqrt : Matrix n n ℝ) * U * (X.invSqrt : Matrix n n ℝ)
  have hW_herm : W.IsHermitian := isHermitian_invSqrt_conj X hU
  have hW_symm : Wᵀ = W := by
    have h := hW_herm.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hW_frob : PosDefMatrix.frobNorm W = 1 := by
    rw [PosDefMatrix.frobNorm_def, PosDefMatrix.frobNormSq_eq_trace_transpose_mul, hW_symm,
      ← traceMetric_eq_trace_invSqrt X U U, hnorm, Real.sqrt_one]
  let Q : ℝ → Matrix.PosDefMatrix n := fun u ↦
    ⟨NormedSpace.exp (u • W), (isHermitian_smul hW_herm u).posDef_exp⟩
  have hcongr (u : ℝ) :
      PosDefMatrix.congr (X.invSqrt : Matrix n n ℝ) X.invSqrt.prop.isUnit
        (spdExp X (u • U) (hU.smul u)) = Q u := by
    ext : 1
    rw [PosDefMatrix.coe_congr, transpose_coe_posDef X.invSqrt, coe_spdExp]
    have hW_eq :
        (X.invSqrt : Matrix n n ℝ) * (u • U) * (X.invSqrt : Matrix n n ℝ) = u • W := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
    simp only [Q, Matrix.mul_assoc, PosDefMatrix.sqrt_mul_invSqrt, Matrix.mul_one]
    rw [← Matrix.mul_assoc (X.invSqrt : Matrix n n ℝ) (X.sqrt : Matrix n n ℝ),
      PosDefMatrix.invSqrt_mul_sqrt, Matrix.one_mul, ← Matrix.mul_assoc, hW_eq]
  rw [← PosDefMatrix.dist_congr (X.invSqrt : Matrix n n ℝ) X.invSqrt.prop.isUnit, hcongr s,
    hcongr t, PosDefMatrix.dist_def]
  have hrpow :
      ((Q s : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))) = NormedSpace.exp ((-(s / 2) : ℝ) • W) := by
    change (NormedSpace.exp (s • W)) ^ (-(1 / 2 : ℝ)) = _
    rw [(isHermitian_smul hW_herm s).posDef_exp.rpow_eq_exp_smul_cfc_log,
      (isHermitian_smul hW_herm s).cfc_log_exp, smul_smul]
    congr 2
    ring
  have hcomm (a b : ℝ) : Commute (a • W) (b • W) :=
    ((Commute.refl W).smul_left a).smul_right b
  have hprod :
      ((Q s : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))) * (Q t : Matrix n n ℝ) *
          ((Q s : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))) =
        NormedSpace.exp ((t - s) • W) := by
    rw [hrpow]
    change NormedSpace.exp ((-(s / 2) : ℝ) • W) * NormedSpace.exp (t • W) *
        NormedSpace.exp ((-(s / 2) : ℝ) • W) = _
    rw [← Matrix.exp_add_of_commute _ _ (hcomm _ _),
      ← Matrix.exp_add_of_commute _ _ (by rw [← add_smul]; exact hcomm _ _)]
    congr 1
    rw [← add_smul, ← add_smul]
    congr 1
    ring
  rw [hprod, (isHermitian_smul hW_herm (t - s)).cfc_log_exp]
  rw [PosDefMatrix.frobNorm_def, PosDefMatrix.frobNormSq_def]
  have hsum : (∑ i : n, ∑ j : n, ((t - s) • W) i j ^ 2) =
      (t - s) ^ 2 * PosDefMatrix.frobNormSq W := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum,
      PosDefMatrix.frobNormSq_def]
  rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, ← PosDefMatrix.frobNorm_def,
    hW_frob, mul_one, abs_sub_comm]

/-- A unit-speed exponential ray `t ↦ spdExp X (t • U) _` is a `Metric.IsIsometricRay` on
`Matrix.PosDefMatrix n` (`numerical.tex:29, 36`). -/
theorem isIsometricRay_spdExp (X : Matrix.PosDefMatrix n) {U : Matrix n n ℝ} (hU : U.IsSymm)
    (hnorm : PosDefMatrix.traceMetric X U U = 1) :
    Metric.IsIsometricRay (fun t : ℝ ↦ spdExp X (t • U) (hU.smul t)) :=
  (isIsometricLine_spdExp X hU hnorm).isIsometricRay

section TraceAndExpDeriv

open scoped Matrix.Norms.L2Operator

/-- Continuous linear functional `H ↦ Tr(G * H)` on `Matrix n n ℝ` under `L2Operator`. -/
def traceMulCLM (G : Matrix n n ℝ) : Matrix n n ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun H ↦ (G * H).trace
      map_add' := fun H₁ H₂ ↦ by rw [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun r H ↦ by
        rw [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply, smul_eq_mul] }
    ((Fintype.card n : ℝ) * ‖G‖)
    fun H ↦ by
      calc
        ‖(G * H).trace‖ ≤ (Fintype.card n : ℝ) * ‖G * H‖ :=
          Matrix.norm_trace_le_card_mul_l2_opNorm (G * H)
        _ ≤ (Fintype.card n : ℝ) * (‖G‖ * ‖H‖) :=
          mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul G H) (Nat.cast_nonneg _)
        _ = ((Fintype.card n : ℝ) * ‖G‖) * ‖H‖ := by ring

/-- Pointwise evaluation of `traceMulCLM`. -/
@[simp]
theorem traceMulCLM_apply (G H : Matrix n n ℝ) : traceMulCLM G H = (G * H).trace := by
  unfold traceMulCLM
  rfl

/-- Derivative of `t ↦ spdExp X (t • V)` at `t = 0` equals `V`. -/
theorem hasDerivAt_spdExp (X : Matrix.PosDefMatrix n) (V : Matrix n n ℝ) (hV : V.IsSymm) :
    HasDerivAt (fun t : ℝ ↦ (spdExp X (t • V) (hV.smul t) : Matrix n n ℝ)) V 0 := by
  let : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
  let W : Matrix n n ℝ := (X.invSqrt : Matrix n n ℝ) * V * (X.invSqrt : Matrix n n ℝ)
  have hexp : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • W))
      (NormedSpace.exp ((0 : ℝ) • W) * W) 0 := hasDerivAt_exp_smul_const W 0
  have hcurve := (hexp.const_mul (X.sqrt : Matrix n n ℝ)).mul_const (X.sqrt : Matrix n n ℝ)
  have hcongr :
      (fun t : ℝ ↦ (spdExp X (t • V) (hV.smul t) : Matrix n n ℝ)) =
        (fun t : ℝ ↦ (X.sqrt : Matrix n n ℝ) * NormedSpace.exp (t • W) *
          (X.sqrt : Matrix n n ℝ)) := by
    ext t
    rw [coe_spdExp, Matrix.mul_smul, Matrix.smul_mul]
  have hval :
      (X.sqrt : Matrix n n ℝ) * (NormedSpace.exp ((0 : ℝ) • W) * W) *
          (X.sqrt : Matrix n n ℝ) = V := by
    rw [zero_smul, NormedSpace.exp_zero, Matrix.one_mul]
    simp only [W, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (X.sqrt : Matrix n n ℝ) (X.invSqrt : Matrix n n ℝ),
      PosDefMatrix.sqrt_mul_invSqrt, Matrix.one_mul, PosDefMatrix.invSqrt_mul_sqrt, Matrix.mul_one]
  rw [hcongr, ← hval]
  exact hcurve

end TraceAndExpDeriv

end SPDManifold

end Papers.arxiv_2509_11236
