module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Coyle, Nilima Nigam, "The whys and
   hows of conditioning of DG plane wave Trefftz methods: a single element", arXiv:2509.14500v1,
   https://arxiv.org/abs/2509.14500. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GMRES
public import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Papers.arxiv_2509_14500.Preconditioners
public import Papers.arxiv_2509_14500.SingleElemDG

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Section 6 Preconditioned GMRES, Conditioning-Accuracy Separation, and Relative $L^2$ Error

Formalization of the preconditioned linear-system, GMRES residual-minimization, conditioning
versus accuracy separation, relative $L^2(K)$ error stability, and equilateral-triangle benchmark
non-vacuity results from Section 6 of Joseph Coyle and Nilima Nigam, *"The whys and hows of
conditioning of DG plane wave Trefftz methods: a single element"*, `arXiv:2509.14500v1`, under
standard Lean axioms.

## Main declarations

- **Preconditioning equivalences, singular $\mathtt{P}_7$ non-uniqueness, and GMRES optimality**:
  `leftPrecond_mulVec_eq_iff'`, `twoSidedPrecond_mulVec_eq_iff'`, `rightPrecond_mulVec_eq_iff'`,
  `rightPrecond_mulVec_mul_eq_iff'`, `leftPrecond_toEuclideanLin_eq_iff'`,
  `twoSidedPrecond_toEuclideanLin_eq_iff'`, `rightPrecond_toEuclideanLin_eq_iff'`,
  `leftPrecond_mulVec_of_mulVec_eq`, `linearResidual_leftPrecond_general`,
  `norm_linearResidual_leftPrecond_le_general`, `exists_ne_leftPrecond_mulVec_eq_of_not_isUnit`,
  `exists_ne_leftPrecond_singDiskMassPrecond_benchmark`,
  `norm_sub_le_l2_opNorm_inv_mul_linearResidual`,
  `norm_sub_le_l2_opNorm_inv_mul_leftPrecondResidual`, `twoSidedPrecond_error_amplification`,
  `leftPrecond_gmres_residual_min`, `rightPrecond_gmres_residual_min`.
- **Parametric conditioning-vs-accuracy separation**:
  `exists_posDef_leftPrecond_cond_one_large_error`,
  `exists_posDef_leftPrecond_inv_gmres_rhs_amplification`,
  `exists_posDef_rightPrecond_cond_one_large_error`,
  `exists_posDef_twoSidedPrecond_cond_one_large_error`.
- **Relative $L^2(K)$ error**: `relativeL2Error`, `relativeL2Error_def`,
  `relativeL2Error_nonneg`, `relativeL2Error_self`, `relativeL2Error_triangle`,
  `relativeL2Error_planeWaveComb_le`.
- **Equilateral triangle benchmark non-vacuity**: `isRegularC1Boundary_polygonBoundary`,
  `isRegularC1Boundary_cyclicPolygon`, `equilateralBenchmarkTriangle`,
  `equilateralBenchmarkTriangle_def`, `equilateralBenchmark_joint_nonvacuity`.

## Source correspondence

- `CoyleNigamArxiv_2025.tex`, Section 6 (lines 1065–1130, 1233–1253): preconditioned systems,
  GMRES optimality, singular $\mathtt{P}_7$ non-uniqueness, conditioning-vs-accuracy separation,
  relative $L^2(K)$ error `\label{eq:measure}`, and the equilateral-triangle benchmark
  ($h = 0.1$, $\kappa = 0.2\pi$, $\delta = 10^{-10}$, $p = 10$).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_14500

open Complex InnerProductSpace MeasureTheory
open scoped BigOperators ComplexConjugate ComplexOrder Matrix Matrix.Norms.L2Operator
  RealInnerProductSpace

/-! ### 1. Preconditioning Equivalences, Singular `P₇` Non-Uniqueness, and GMRES Optimality -/

private lemma toEuclideanLin_mul_apply' {p : ℕ} (X Y : Matrix (Fin p) (Fin p) ℂ)
    (v : EuclideanSpace ℂ (Fin p)) :
    (X * Y).toEuclideanLin v = X.toEuclideanLin (Y.toEuclideanLin v) :=
  WithLp.ofLp_injective 2 (by
    change (X * Y) *ᵥ v.ofLp = X *ᵥ (Y *ᵥ v.ofLp)
    rw [Matrix.mulVec_mulVec])

private lemma inv_toEuclideanLin_cancel' {p : ℕ} {M : Matrix (Fin p) (Fin p) ℂ} (hM : IsUnit M)
    (v : EuclideanSpace ℂ (Fin p)) : M⁻¹.toEuclideanLin (M.toEuclideanLin v) = v := by
  rw [← toEuclideanLin_mul_apply', Matrix.nonsing_inv_mul M (M.isUnit_iff_isUnit_det.mp hM)]
  exact WithLp.ofLp_injective 2 (Matrix.one_mulVec v.ofLp)

/-- Exact algebraic equivalence for direct left preconditioning: if `P` is invertible, then
`(P * A) *ᵥ x = P *ᵥ f` if and only if `A *ᵥ x = f`. -/
theorem leftPrecond_mulVec_eq_iff' {p : ℕ} {A P : Matrix (Fin p) (Fin p) ℂ} (hP : IsUnit P)
    (f x : Fin p → ℂ) : (P * A) *ᵥ x = P *ᵥ f ↔ A *ᵥ x = f := by
  have hinv := Matrix.nonsing_inv_nonsing_inv P (P.isUnit_iff_isUnit_det.mp hP)
  have hunit : IsUnit P⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hP
  simpa [hinv] using Matrix.leftPrecond_mulVec_eq_iff (A := A) (M := P⁻¹) hunit f x

/-- Exact algebraic equivalence for two-sided preconditioning (including non-Hermitian `P`):
if `P` is invertible, then `(P * A * P) *ᵥ y = P *ᵥ f` if and only if `A *ᵥ (P *ᵥ y) = f`. -/
theorem twoSidedPrecond_mulVec_eq_iff' {p : ℕ} {A P : Matrix (Fin p) (Fin p) ℂ} (hP : IsUnit P)
    (f y : Fin p → ℂ) : (P * A * P) *ᵥ y = P *ᵥ f ↔ A *ᵥ (P *ᵥ y) = f := by
  rw [← Matrix.mulVec_mulVec y (P * A) P, leftPrecond_mulVec_eq_iff' hP f (P *ᵥ y)]

/-- Algebraic identity for right preconditioning: `(A * P) *ᵥ y = f ↔ A *ᵥ (P *ᵥ y) = f`. -/
theorem rightPrecond_mulVec_eq_iff' {p : ℕ} (A P : Matrix (Fin p) (Fin p) ℂ) (f y : Fin p → ℂ) :
    (A * P) *ᵥ y = f ↔ A *ᵥ (P *ᵥ y) = f := by
  rw [Matrix.mulVec_mulVec]

/-- Change-of-variables equivalence for right preconditioning with invertible `P`:
`(A * P) *ᵥ (P⁻¹ *ᵥ x) = f ↔ A *ᵥ x = f`. -/
theorem rightPrecond_mulVec_mul_eq_iff' {p : ℕ} {A P : Matrix (Fin p) (Fin p) ℂ} (hP : IsUnit P)
    (f x : Fin p → ℂ) : (A * P) *ᵥ (P⁻¹ *ᵥ x) = f ↔ A *ᵥ x = f := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv P (P.isUnit_iff_isUnit_det.mp hP), Matrix.mul_one]

/-- Euclidean left-preconditioned solution equivalence for invertible `P`. -/
theorem leftPrecond_toEuclideanLin_eq_iff' {p : ℕ} {A P : Matrix (Fin p) (Fin p) ℂ}
    (hP : IsUnit P) (f x : EuclideanSpace ℂ (Fin p)) :
    (P * A).toEuclideanLin x = P.toEuclideanLin f ↔ A.toEuclideanLin x = f := by
  have hinv := Matrix.nonsing_inv_nonsing_inv P (P.isUnit_iff_isUnit_det.mp hP)
  have hunit : IsUnit P⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hP
  simpa [hinv] using Matrix.leftPrecond_toEuclideanLin_eq_iff (A := A) (M := P⁻¹) hunit f x

/-- Euclidean two-sided preconditioned solution equivalence for invertible `P`. -/
theorem twoSidedPrecond_toEuclideanLin_eq_iff' {p : ℕ} {A P : Matrix (Fin p) (Fin p) ℂ}
    (hP : IsUnit P) (f y : EuclideanSpace ℂ (Fin p)) :
    (P * A * P).toEuclideanLin y = P.toEuclideanLin f ↔
      A.toEuclideanLin (P.toEuclideanLin y) = f := by
  rw [toEuclideanLin_mul_apply', leftPrecond_toEuclideanLin_eq_iff' hP f (P.toEuclideanLin y)]

/-- Euclidean right-preconditioned solution identity. -/
theorem rightPrecond_toEuclideanLin_eq_iff' {p : ℕ} (A P : Matrix (Fin p) (Fin p) ℂ)
    (f y : EuclideanSpace ℂ (Fin p)) :
    (A * P).toEuclideanLin y = f ↔ A.toEuclideanLin (P.toEuclideanLin y) = f := by
  rw [toEuclideanLin_mul_apply']

/-- Every exact solution of `A *ᵥ x = f` remains a solution of the left-preconditioned system
`(P * A) *ᵥ x = P *ᵥ f`, even when `P` is singular. -/
theorem leftPrecond_mulVec_of_mulVec_eq {p : ℕ} (A P : Matrix (Fin p) (Fin p) ℂ)
    {f x : Fin p → ℂ} (hx : A *ᵥ x = f) : (P * A) *ᵥ x = P *ᵥ f := by
  rw [← Matrix.mulVec_mulVec, hx]

/-- Residual distortion identity for general (possibly singular) left preconditioners `P`. -/
theorem linearResidual_leftPrecond_general {p : ℕ} (A P : Matrix (Fin p) (Fin p) ℂ)
    (f x : EuclideanSpace ℂ (Fin p)) :
    (P * A).linearResidual (P.toEuclideanLin f) x = P.toEuclideanLin (A.linearResidual f x) := by
  rw [Matrix.linearResidual_def, Matrix.linearResidual_def, map_sub, toEuclideanLin_mul_apply']

/-- Upper residual distortion bound for general (possibly singular) left preconditioners `P`. -/
theorem norm_linearResidual_leftPrecond_le_general {p : ℕ} (A P : Matrix (Fin p) (Fin p) ℂ)
    (f x : EuclideanSpace ℂ (Fin p)) :
    ‖(P * A).linearResidual (P.toEuclideanLin f) x‖ ≤ ‖P‖ * ‖A.linearResidual f x‖ := by
  rw [linearResidual_leftPrecond_general]
  exact P.l2_opNorm_mulVec (A.linearResidual f x)

/-- When `P` is singular, any exact solution `x` of `A *ᵥ x = f` admits a distinct spurious
solution `x' ≠ x` of the left-preconditioned system `(P * A) *ᵥ x' = P *ᵥ f`. -/
theorem exists_ne_leftPrecond_mulVec_eq_of_not_isUnit {p : ℕ} {A P : Matrix (Fin p) (Fin p) ℂ}
    (hP : ¬ IsUnit P) {f x : Fin p → ℂ} (hx : A *ᵥ x = f) :
    ∃ x' : Fin p → ℂ, x' ≠ x ∧ (P * A) *ᵥ x' = P *ᵥ f := by
  have hdetP : P.det = 0 := by
    by_contra hne
    exact hP (P.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hne))
  have hdetPA : (P * A).det = 0 := by rw [Matrix.det_mul, hdetP, zero_mul]
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetPA
  refine ⟨x + v, fun hEq ↦ hv_ne (by simpa using congrArg (· - x) hEq), ?_⟩
  rw [Matrix.mulVec_add, leftPrecond_mulVec_of_mulVec_eq A P hx, hv_mul, add_zero]

/-- Instantiation of singular left-preconditioner non-uniqueness for the benchmark thresholded
preconditioner $\mathtt{P}_7$ at $\kappa = 0.2\pi$, $h = 0.1$, $p = 10$, $\delta = 10^{-10}$. -/
theorem exists_ne_leftPrecond_singDiskMassPrecond_benchmark {A : Matrix (Fin 10) (Fin 10) ℂ}
    {f x : Fin 10 → ℂ} (hx : A *ᵥ x = f) :
    ∃ x' : Fin 10 → ℂ, x' ≠ x ∧
      (singDiskMassPrecond (0.2 * Real.pi) 0.1 10 1e-10 * A) *ᵥ x' =
        singDiskMassPrecond (0.2 * Real.pi) 0.1 10 1e-10 *ᵥ f :=
  exists_ne_leftPrecond_mulVec_eq_of_not_isUnit not_isUnit_singDiskMassPrecond_benchmark.1 hx

/-- Forward error bound in terms of `‖A⁻¹‖` and the unpreconditioned Euclidean residual. -/
theorem norm_sub_le_l2_opNorm_inv_mul_linearResidual {p : ℕ} {A : Matrix (Fin p) (Fin p) ℂ}
    (hA : IsUnit A) {f x_true : EuclideanSpace ℂ (Fin p)} (hx : A.toEuclideanLin x_true = f)
    (x : EuclideanSpace ℂ (Fin p)) :
    ‖x_true - x‖ ≤ ‖A⁻¹‖ * ‖A.linearResidual f x‖ := by
  have hres : A.linearResidual f x = A.toEuclideanLin (x_true - x) :=
    Matrix.linearResidual_sub_of_toEuclideanLin_eq hx x
  have herr : x_true - x = A⁻¹.toEuclideanLin (A.linearResidual f x) := by
    rw [hres, inv_toEuclideanLin_cancel' hA]
  rw [herr]
  exact A⁻¹.l2_opNorm_mulVec (A.linearResidual f x)

/-- Forward error bound in terms of `‖(P * A)⁻¹‖` and the left-preconditioned Euclidean
residual. -/
theorem norm_sub_le_l2_opNorm_inv_mul_leftPrecondResidual {p : ℕ}
    {A P : Matrix (Fin p) (Fin p) ℂ} (hP : IsUnit P) (hA : IsUnit A)
    {f x_true : EuclideanSpace ℂ (Fin p)} (hx : A.toEuclideanLin x_true = f)
    (x : EuclideanSpace ℂ (Fin p)) :
    ‖x_true - x‖ ≤ ‖(P * A)⁻¹‖ * ‖(P * A).linearResidual (P.toEuclideanLin f) x‖ :=
  norm_sub_le_l2_opNorm_inv_mul_linearResidual (hP.mul hA)
    ((leftPrecond_toEuclideanLin_eq_iff' hP f x_true).mpr hx) x

/-- Back-transformation error amplification for two-sided or right preconditioning:
`‖x_true - x_comp‖ ≤ ‖P‖ * ‖y_true - y_comp‖` when `x = P y`. -/
theorem twoSidedPrecond_error_amplification {p : ℕ} (P : Matrix (Fin p) (Fin p) ℂ)
    {x_true x_comp y_true y_comp : EuclideanSpace ℂ (Fin p)}
    (ht : x_true = P.toEuclideanLin y_true) (hc : x_comp = P.toEuclideanLin y_comp) :
    ‖x_true - x_comp‖ ≤ ‖P‖ * ‖y_true - y_comp‖ := by
  rw [ht, hc, ← map_sub]
  exact P.l2_opNorm_mulVec (y_true - y_comp)

/-- Left-preconditioned GMRES minimizes the distorted residual norm
`‖P (f - A x)‖` over `x₀ + 𝒦_k(P A, P (f - A x₀))`. -/
theorem leftPrecond_gmres_residual_min {p : ℕ} {A P : Matrix (Fin p) (Fin p) ℂ}
    (hP : IsUnit P) (hA : IsUnit A) (f x₀ : EuclideanSpace ℂ (Fin p)) (k : ℕ) :
    let r₀ := P.toEuclideanLin (A.linearResidual f x₀)
    IsLeast
      {t : ℝ | ∃ x : EuclideanSpace ℂ (Fin p),
        x - x₀ ∈ Module.End.krylovSubspace (P * A).toEuclideanLin r₀ k ∧
          t = ‖P.toEuclideanLin (A.linearResidual f x)‖}
      ‖P.toEuclideanLin
        (A.linearResidual f ((P * A).gmresIterate (P.toEuclideanLin f) x₀ k))‖ := by
  have hgmres := Matrix.isLeast_norm_sub_gmresIterate (hP.mul hA) (P.toEuclideanLin f) x₀ k
  have hres : ∀ x : EuclideanSpace ℂ (Fin p),
      P.toEuclideanLin f - (P * A).toEuclideanLin x = P.toEuclideanLin (A.linearResidual f x) :=
    fun x ↦ by
      rw [← Matrix.linearResidual_def, linearResidual_leftPrecond_general]
  dsimp only at hgmres ⊢
  rw [hres] at hgmres
  have hset : {t : ℝ | ∃ x : EuclideanSpace ℂ (Fin p),
        x - x₀ ∈ Module.End.krylovSubspace (P * A).toEuclideanLin
          (P.toEuclideanLin (A.linearResidual f x₀)) k ∧
          t = ‖P.toEuclideanLin f - (P * A).toEuclideanLin x‖} =
      {t : ℝ | ∃ x : EuclideanSpace ℂ (Fin p),
        x - x₀ ∈ Module.End.krylovSubspace (P * A).toEuclideanLin
          (P.toEuclideanLin (A.linearResidual f x₀)) k ∧
          t = ‖P.toEuclideanLin (A.linearResidual f x)‖} := by
    ext t; simp only [Set.mem_ofPred_eq, hres]
  rw [← hset, ← hres ((P * A).gmresIterate (P.toEuclideanLin f) x₀ k)]
  exact hgmres

/-- Right-preconditioned GMRES minimizes the true unpreconditioned residual norm
`‖f - A (P y)‖` over `y₀ + 𝒦_k(A P, f - A (P y₀))`. -/
theorem rightPrecond_gmres_residual_min {p : ℕ} {A P : Matrix (Fin p) (Fin p) ℂ}
    (hP : IsUnit P) (hA : IsUnit A) (f y₀ : EuclideanSpace ℂ (Fin p)) (k : ℕ) :
    let r₀ := A.linearResidual f (P.toEuclideanLin y₀)
    IsLeast
      {t : ℝ | ∃ y : EuclideanSpace ℂ (Fin p),
        y - y₀ ∈ Module.End.krylovSubspace (A * P).toEuclideanLin r₀ k ∧
          t = ‖A.linearResidual f (P.toEuclideanLin y)‖}
      ‖A.linearResidual f (P.toEuclideanLin ((A * P).gmresIterate f y₀ k))‖ := by
  have hgmres := Matrix.isLeast_norm_sub_gmresIterate (hA.mul hP) f y₀ k
  have hres : ∀ y : EuclideanSpace ℂ (Fin p),
      f - (A * P).toEuclideanLin y = A.linearResidual f (P.toEuclideanLin y) := fun y ↦ by
    rw [Matrix.linearResidual_def, toEuclideanLin_mul_apply']
  dsimp only at hgmres ⊢
  rw [hres] at hgmres
  have hset : {t : ℝ | ∃ y : EuclideanSpace ℂ (Fin p),
        y - y₀ ∈ Module.End.krylovSubspace (A * P).toEuclideanLin
          (A.linearResidual f (P.toEuclideanLin y₀)) k ∧
          t = ‖f - (A * P).toEuclideanLin y‖} =
      {t : ℝ | ∃ y : EuclideanSpace ℂ (Fin p),
        y - y₀ ∈ Module.End.krylovSubspace (A * P).toEuclideanLin
          (A.linearResidual f (P.toEuclideanLin y₀)) k ∧
          t = ‖A.linearResidual f (P.toEuclideanLin y)‖} := by
    ext t; simp only [Set.mem_ofPred_eq, hres]
  rw [← hset, ← hres ((A * P).gmresIterate f y₀ k)]
  exact hgmres

/-! ### 2. Parametric Conditioning-vs-Accuracy Separation on `Fin 2` -/

private lemma posDef_diagonal_fin2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Matrix.diagonal ![(a : ℂ), (b : ℂ)]).PosDef :=
  Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> simp [Complex.zero_lt_real, ha, hb]

private lemma inv_diagonal_fin2 {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Matrix.diagonal ![(a : ℂ), (b : ℂ)])⁻¹ =
      Matrix.diagonal ![((a⁻¹ : ℝ) : ℂ), ((b⁻¹ : ℝ) : ℂ)] := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  ext i j
  fin_cases i <;> fin_cases j <;> simp [haC, hbC]

private lemma l2_opNorm_diagonal_fin2 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖Matrix.diagonal ![(a : ℂ), (b : ℂ)]‖ = max a b := by
  rw [Matrix.l2_opNorm_diagonal]
  refine le_antisymm
    ((pi_norm_le_iff_of_nonneg (le_max_of_le_left ha)).mpr fun i ↦ ?_) (max_le ?_ ?_)
  · fin_cases i <;> simp [abs_of_nonneg ha, abs_of_nonneg hb]
  · simpa [abs_of_nonneg ha] using norm_le_pi_norm ![(a : ℂ), (b : ℂ)] 0
  · simpa [abs_of_nonneg hb] using norm_le_pi_norm ![(a : ℂ), (b : ℂ)] 1

private lemma l2CondNumber_diagonal_fin2_of_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (Matrix.diagonal ![(a : ℂ), (b : ℂ)]).l2CondNumber = b / a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  rw [Matrix.l2CondNumber_def, inv_diagonal_fin2 ha.ne' hb.ne',
    l2_opNorm_diagonal_fin2 ha.le hb.le,
    l2_opNorm_diagonal_fin2 (inv_nonneg.mpr ha.le) (inv_nonneg.mpr hb.le),
    max_eq_right hab, max_eq_left (inv_anti₀ ha hab), div_eq_mul_inv]

private lemma l2CondNumber_diagonal_fin2_of_ge {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    (Matrix.diagonal ![(a : ℂ), (b : ℂ)]).l2CondNumber = a / b := by
  have ha : 0 < a := lt_of_lt_of_le hb hba
  rw [Matrix.l2CondNumber_def, inv_diagonal_fin2 ha.ne' hb.ne',
    l2_opNorm_diagonal_fin2 ha.le hb.le,
    l2_opNorm_diagonal_fin2 (inv_nonneg.mpr ha.le) (inv_nonneg.mpr hb.le),
    max_eq_left hba, max_eq_right (inv_anti₀ hb hba), div_eq_mul_inv]

private lemma norm_toLp_zero_second (r : ℝ) :
    ‖WithLp.toLp 2 ![(0 : ℂ), (r : ℂ)]‖ = |r| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.sqrt_sq_eq_abs]

/-- Parametric conditioning-vs-accuracy separation for left preconditioning: for every `ε > 0` and
`M > 0`, there exist positive-definite matrices `A, P` with `κ₂(P A) = 1 < κ₂(A)` and an
approximate solution `x_comp` whose left-preconditioned residual is at most `ε` while the true
solution error `‖x_true - x_comp‖` is at least `M`. -/
theorem exists_posDef_leftPrecond_cond_one_large_error :
    ∀ ε > 0, ∀ M > 0,
      ∃ (A P : Matrix (Fin 2) (Fin 2) ℂ) (f x_true x_comp : EuclideanSpace ℂ (Fin 2)),
        A.PosDef ∧ P.PosDef ∧ (P * A).l2CondNumber = 1 ∧ 1 < A.l2CondNumber ∧
          A.toEuclideanLin x_true = f ∧
          ‖(P * A).linearResidual (P.toEuclideanLin f) x_comp‖ ≤ ε ∧
          M ≤ ‖x_true - x_comp‖ := by
  intro ε hε M hM
  let c : ℝ := min (1 / 2) (ε / (M + 1))
  have hc_pos : 0 < c := lt_min (by norm_num) (div_pos hε (by linarith))
  have hc_le : c ≤ ε / (M + 1) := min_le_right _ _
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![((1 : ℝ) : ℂ), ((2 : ℝ) : ℂ)]
  let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(c : ℂ), ((c / 2 : ℝ) : ℂ)]
  let f : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(1 : ℂ), (2 : ℂ)]
  let x_true : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(1 : ℂ), (1 : ℂ)]
  let x_comp : EuclideanSpace ℂ (Fin 2) := x_true + WithLp.toLp 2 ![(0 : ℂ), (M : ℂ)]
  have hPA : P * A = Matrix.diagonal ![(c : ℂ), (c : ℂ)] := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hAx : A.toEuclideanLin x_true = f := by
    apply WithLp.ofLp_injective 2; ext i
    change (A *ᵥ ![(1 : ℂ), 1]) i = _
    fin_cases i <;> simp [A, f, Matrix.mulVec_diagonal]
  have hcond_PA : (P * A).l2CondNumber = 1 := by
    rw [hPA, l2CondNumber_diagonal_fin2_of_le hc_pos le_rfl, div_self hc_pos.ne']
  have hcond_A : 1 < A.l2CondNumber := by
    rw [l2CondNumber_diagonal_fin2_of_le one_pos (by norm_num)]
    norm_num
  have herr_vec : x_true - x_comp = -(WithLp.toLp 2 ![(0 : ℂ), (M : ℂ)]) := by
    simp [x_comp]
  have hres_vec : (P * A).linearResidual (P.toEuclideanLin f) x_comp =
      -(WithLp.toLp 2 ![(0 : ℂ), ((c * M : ℝ) : ℂ)]) := by
    have hPAx : (P * A).toEuclideanLin x_true = P.toEuclideanLin f := by
      rw [toEuclideanLin_mul_apply', hAx]
    rw [Matrix.linearResidual_sub_of_toEuclideanLin_eq hPAx x_comp, herr_vec, map_neg, hPA]
    congr 1
    apply WithLp.ofLp_injective 2; ext i
    change (Matrix.diagonal ![(c : ℂ), (c : ℂ)] *ᵥ ![(0 : ℂ), (M : ℂ)]) i = _
    fin_cases i <;> simp [Matrix.mulVec_diagonal]
  refine ⟨A, P, f, x_true, x_comp, posDef_diagonal_fin2 one_pos (by norm_num),
    posDef_diagonal_fin2 hc_pos (half_pos hc_pos), hcond_PA, hcond_A, hAx, ?_, ?_⟩
  · rw [hres_vec, norm_neg, norm_toLp_zero_second, abs_of_pos (mul_pos hc_pos hM)]
    have hmul : c * (M + 1) ≤ ε := (le_div_iff₀ (by linarith)).mp hc_le
    nlinarith
  · rw [herr_vec, norm_neg, norm_toLp_zero_second, abs_of_pos hM]

/-- Parametric right-hand-side perturbation amplification for exact-inverse left-preconditioned
GMRES: even when `P = A⁻¹` gives `P A = I` with `κ₂(P A) = 1`, a perturbation `‖δf‖ ≤ ε` can
produce a GMRES solution error `≥ M`. -/
theorem exists_posDef_leftPrecond_inv_gmres_rhs_amplification :
    ∀ ε > 0, ∀ M > 0,
      ∃ (A P : Matrix (Fin 2) (Fin 2) ℂ) (f δf : EuclideanSpace ℂ (Fin 2)),
        A.PosDef ∧ P.PosDef ∧ P = A⁻¹ ∧ P * A = 1 ∧ (P * A).l2CondNumber = 1 ∧
          1 < A.l2CondNumber ∧ ‖δf‖ ≤ ε ∧
          M ≤ ‖(P * A).gmresIterate (P.toEuclideanLin (f + δf)) 0 2 - A⁻¹.toEuclideanLin f‖ := by
  intro ε hε M hM
  let a : ℝ := min (1 / 2) (ε / (M + 1))
  have ha_pos : 0 < a := lt_min (by norm_num) (div_pos hε (by linarith))
  have ha_half : a ≤ 1 / 2 := min_le_left _ _
  have ha_le : a ≤ ε / (M + 1) := min_le_right _ _
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![((1 : ℝ) : ℂ), (a : ℂ)]
  let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![((1 : ℝ) : ℂ), ((a⁻¹ : ℝ) : ℂ)]
  let f : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(1 : ℂ), (1 : ℂ)]
  let δf : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(0 : ℂ), (ε : ℂ)]
  have hP_eq : P = A⁻¹ := by
    rw [inv_diagonal_fin2 one_ne_zero ha_pos.ne']
    simp [P]
  have hPA : P * A = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
    ext i j; fin_cases i <;> fin_cases j <;> simp [haC]
  have hcond_A : 1 < A.l2CondNumber := by
    rw [l2CondNumber_diagonal_fin2_of_ge ha_pos (by linarith), one_lt_div ha_pos]
    linarith
  have hgmres_eq : (P * A).gmresIterate (P.toEuclideanLin (f + δf)) 0 2 =
      P.toEuclideanLin (f + δf) := by
    have h0 := Matrix.sub_toEuclideanLin_gmresIterate_eq_zero_of_card_le
      (A := P * A) (by rw [hPA]; exact isUnit_one) (P.toEuclideanLin (f + δf)) 0
      (k := 2) (by simp)
    have hone : ∀ v : EuclideanSpace ℂ (Fin 2), (P * A).toEuclideanLin v = v := fun v ↦ by
      rw [hPA]
      exact WithLp.ofLp_injective 2 (Matrix.one_mulVec v.ofLp)
    rw [hone] at h0
    exact (sub_eq_zero.mp h0).symm
  have hdiff : (P * A).gmresIterate (P.toEuclideanLin (f + δf)) 0 2 - A⁻¹.toEuclideanLin f =
      WithLp.toLp 2 ![(0 : ℂ), ((a⁻¹ * ε : ℝ) : ℂ)] := by
    rw [hgmres_eq, ← hP_eq, map_add, add_sub_cancel_left]
    apply WithLp.ofLp_injective 2; ext i
    change (P *ᵥ ![(0 : ℂ), (ε : ℂ)]) i = _
    fin_cases i <;> simp [P, Matrix.mulVec_diagonal]
  refine ⟨A, P, f, δf, posDef_diagonal_fin2 one_pos ha_pos,
    posDef_diagonal_fin2 one_pos (inv_pos.mpr ha_pos), hP_eq, hPA,
    by rw [hPA, Matrix.l2CondNumber_one], hcond_A, ?_, ?_⟩
  · rw [norm_toLp_zero_second, abs_of_pos hε]
  · rw [hdiff, norm_toLp_zero_second, abs_of_pos (mul_pos (inv_pos.mpr ha_pos) hε),
      inv_mul_eq_div]
    have hmul : a * (M + 1) ≤ ε := (le_div_iff₀ (by linarith)).mp ha_le
    have hdiv : M + 1 ≤ ε / a := (le_div_iff₀ ha_pos).mpr (by linarith)
    linarith

/-- Parametric conditioning-vs-accuracy separation for right preconditioning: even with `A P = I`
and both the preconditioned and unpreconditioned residuals `≤ ε`, the back-transformed error
`‖x_true - P y_comp‖` can be at least `M`. -/
theorem exists_posDef_rightPrecond_cond_one_large_error :
    ∀ ε > 0, ∀ M > 0,
      ∃ (A P : Matrix (Fin 2) (Fin 2) ℂ) (f x_true y_comp : EuclideanSpace ℂ (Fin 2)),
        A.PosDef ∧ P.PosDef ∧ A * P = 1 ∧ (A * P).l2CondNumber = 1 ∧ 1 < A.l2CondNumber ∧
          A.toEuclideanLin x_true = f ∧
          ‖(A * P).linearResidual f y_comp‖ ≤ ε ∧
          ‖A.linearResidual f (P.toEuclideanLin y_comp)‖ ≤ ε ∧
          M ≤ ‖x_true - P.toEuclideanLin y_comp‖ := by
  intro ε hε M hM
  let a : ℝ := min (1 / 2) (ε / (M + 1))
  have ha_pos : 0 < a := lt_min (by norm_num) (div_pos hε (by linarith))
  have ha_half : a ≤ 1 / 2 := min_le_left _ _
  have ha_le : a ≤ ε / (M + 1) := min_le_right _ _
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![((1 : ℝ) : ℂ), (a : ℂ)]
  let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![((1 : ℝ) : ℂ), ((a⁻¹ : ℝ) : ℂ)]
  let x_true : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(1 : ℂ), (1 : ℂ)]
  let f : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(1 : ℂ), (a : ℂ)]
  let y_comp : EuclideanSpace ℂ (Fin 2) := f + WithLp.toLp 2 ![(0 : ℂ), (ε : ℂ)]
  have hAP : A * P = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
    ext i j; fin_cases i <;> fin_cases j <;> simp [haC]
  have hAx : A.toEuclideanLin x_true = f := by
    apply WithLp.ofLp_injective 2; ext i
    change (A *ᵥ ![(1 : ℂ), 1]) i = _
    fin_cases i <;> simp [A, f, Matrix.mulVec_diagonal]
  have hcond_A : 1 < A.l2CondNumber := by
    rw [l2CondNumber_diagonal_fin2_of_ge ha_pos (by linarith), one_lt_div ha_pos]
    linarith
  have hres_AP : (A * P).linearResidual f y_comp = -(WithLp.toLp 2 ![(0 : ℂ), (ε : ℂ)]) := by
    rw [Matrix.linearResidual_def, hAP]
    have hone : (1 : Matrix (Fin 2) (Fin 2) ℂ).toEuclideanLin y_comp = y_comp :=
      WithLp.ofLp_injective 2 (Matrix.one_mulVec y_comp.ofLp)
    rw [hone]
    simp [y_comp]
  have hres_A : A.linearResidual f (P.toEuclideanLin y_comp) =
      (A * P).linearResidual f y_comp := by
    rw [Matrix.linearResidual_def, Matrix.linearResidual_def, toEuclideanLin_mul_apply']
  have hPf : P.toEuclideanLin f = x_true := by
    apply WithLp.ofLp_injective 2; ext i
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
    change (P *ᵥ ![(1 : ℂ), (a : ℂ)]) i = _
    fin_cases i <;> simp [P, x_true, Matrix.mulVec_diagonal, haC]
  have herr : x_true - P.toEuclideanLin y_comp =
      -(WithLp.toLp 2 ![(0 : ℂ), ((a⁻¹ * ε : ℝ) : ℂ)]) := by
    rw [show y_comp = f + WithLp.toLp 2 ![(0 : ℂ), (ε : ℂ)] from rfl, map_add, hPf,
      sub_add_cancel_left]
    congr 1
    apply WithLp.ofLp_injective 2; ext i
    change (P *ᵥ ![(0 : ℂ), (ε : ℂ)]) i = _
    fin_cases i <;> simp [P, Matrix.mulVec_diagonal]
  refine ⟨A, P, f, x_true, y_comp, posDef_diagonal_fin2 one_pos ha_pos,
    posDef_diagonal_fin2 one_pos (inv_pos.mpr ha_pos), hAP,
    by rw [hAP, Matrix.l2CondNumber_one], hcond_A, hAx, ?_, ?_, ?_⟩
  · rw [hres_AP, norm_neg, norm_toLp_zero_second, abs_of_pos hε]
  · rw [hres_A, hres_AP, norm_neg, norm_toLp_zero_second, abs_of_pos hε]
  · rw [herr, norm_neg, norm_toLp_zero_second, abs_of_pos (mul_pos (inv_pos.mpr ha_pos) hε),
      inv_mul_eq_div]
    have hmul : a * (M + 1) ≤ ε := (le_div_iff₀ (by linarith)).mp ha_le
    have hdiv : M + 1 ≤ ε / a := (le_div_iff₀ ha_pos).mpr (by linarith)
    linarith

/-- Parametric conditioning-vs-accuracy separation for two-sided preconditioning: even with
`P A P = I` and `κ₂(P A P) = 1 < κ₂(A)`, a preconditioned residual `≤ ε` can yield a
back-transformed error `‖x_true - P y_comp‖ ≥ M`. -/
theorem exists_posDef_twoSidedPrecond_cond_one_large_error :
    ∀ ε > 0, ∀ M > 0,
      ∃ (A P : Matrix (Fin 2) (Fin 2) ℂ) (f x_true y_comp : EuclideanSpace ℂ (Fin 2)),
        A.PosDef ∧ P.PosDef ∧ P * A * P = 1 ∧ (P * A * P).l2CondNumber = 1 ∧ 1 < A.l2CondNumber ∧
          A.toEuclideanLin x_true = f ∧
          ‖(P * A * P).linearResidual (P.toEuclideanLin f) y_comp‖ ≤ ε ∧
          M ≤ ‖x_true - P.toEuclideanLin y_comp‖ := by
  intro ε hε M hM
  let a : ℝ := min (1 / 2) ((ε / (M + 1)) ^ 2)
  have ha_pos : 0 < a := lt_min (by norm_num) (sq_pos_of_pos (div_pos hε (by linarith)))
  have ha_half : a ≤ 1 / 2 := min_le_left _ _
  have hsqrt_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
  have hsqrt_le : Real.sqrt a ≤ ε / (M + 1) := by
    have h1 := Real.sqrt_le_sqrt (min_le_right (1 / 2 : ℝ) ((ε / (M + 1)) ^ 2))
    rwa [Real.sqrt_sq (div_pos hε (by linarith)).le] at h1
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![((1 : ℝ) : ℂ), (a : ℂ)]
  let P : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.diagonal ![((1 : ℝ) : ℂ), (((Real.sqrt a)⁻¹ : ℝ) : ℂ)]
  let x_true : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(1 : ℂ), (1 : ℂ)]
  let f : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(1 : ℂ), (a : ℂ)]
  let y_comp : EuclideanSpace ℂ (Fin 2) := P.toEuclideanLin f + WithLp.toLp 2 ![(0 : ℂ), (ε : ℂ)]
  have hPAP : P * A * P = 1 := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    have hsr : ((Real.sqrt a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
    have hsq : ((Real.sqrt a : ℝ) : ℂ) ^ 2 = (a : ℂ) := by exact_mod_cast Real.sq_sqrt ha_pos.le
    ext i j
    fin_cases i <;> fin_cases j
    · simp
    · simp
    · simp
    · change (((Real.sqrt a)⁻¹ : ℝ) : ℂ) * (a : ℂ) * (((Real.sqrt a)⁻¹ : ℝ) : ℂ) = 1
      rw [Complex.ofReal_inv, ← hsq]
      field_simp [hsr]
  have hAx : A.toEuclideanLin x_true = f := by
    apply WithLp.ofLp_injective 2; ext i
    change (A *ᵥ ![(1 : ℂ), 1]) i = _
    fin_cases i <;> simp [A, f, Matrix.mulVec_diagonal]
  have hcond_A : 1 < A.l2CondNumber := by
    rw [l2CondNumber_diagonal_fin2_of_ge ha_pos (by linarith), one_lt_div ha_pos]
    linarith
  have hres : (P * A * P).linearResidual (P.toEuclideanLin f) y_comp =
      -(WithLp.toLp 2 ![(0 : ℂ), (ε : ℂ)]) := by
    rw [Matrix.linearResidual_def, hPAP]
    have hone : (1 : Matrix (Fin 2) (Fin 2) ℂ).toEuclideanLin y_comp = y_comp :=
      WithLp.ofLp_injective 2 (Matrix.one_mulVec y_comp.ofLp)
    rw [hone]
    simp [y_comp]
  have hPPf : P.toEuclideanLin (P.toEuclideanLin f) = x_true := by
    have h1 : (P * A * P).toEuclideanLin (P.toEuclideanLin f) = P.toEuclideanLin f := by
      rw [hPAP]; exact WithLp.ofLp_injective 2 (Matrix.one_mulVec _)
    have hP_unit : IsUnit P := (posDef_diagonal_fin2 one_pos (inv_pos.mpr hsqrt_pos)).isUnit
    have hA_unit : IsUnit A := (posDef_diagonal_fin2 one_pos ha_pos).isUnit
    have h2 : A.toEuclideanLin (P.toEuclideanLin (P.toEuclideanLin f)) = f :=
      (twoSidedPrecond_toEuclideanLin_eq_iff' hP_unit f (P.toEuclideanLin f)).mp h1
    have h3 : A.toEuclideanLin (P.toEuclideanLin (P.toEuclideanLin f)) =
        A.toEuclideanLin x_true := h2.trans hAx.symm
    have h4 := congrArg A⁻¹.toEuclideanLin h3
    rwa [inv_toEuclideanLin_cancel' hA_unit, inv_toEuclideanLin_cancel' hA_unit] at h4
  have herr : x_true - P.toEuclideanLin y_comp =
      -(WithLp.toLp 2 ![(0 : ℂ), (((Real.sqrt a)⁻¹ * ε : ℝ) : ℂ)]) := by
    rw [show y_comp = P.toEuclideanLin f + WithLp.toLp 2 ![(0 : ℂ), (ε : ℂ)] from rfl,
      map_add, hPPf, sub_add_cancel_left]
    congr 1
    apply WithLp.ofLp_injective 2; ext i
    change (P *ᵥ ![(0 : ℂ), (ε : ℂ)]) i = _
    fin_cases i <;> simp [P, Matrix.mulVec_diagonal]
  refine ⟨A, P, f, x_true, y_comp, posDef_diagonal_fin2 one_pos ha_pos,
    posDef_diagonal_fin2 one_pos (inv_pos.mpr hsqrt_pos), hPAP,
    by rw [hPAP, Matrix.l2CondNumber_one], hcond_A, hAx, ?_, ?_⟩
  · rw [hres, norm_neg, norm_toLp_zero_second, abs_of_pos hε]
  · rw [herr, norm_neg, norm_toLp_zero_second, abs_of_pos (mul_pos (inv_pos.mpr hsqrt_pos) hε),
      inv_mul_eq_div]
    have hmul : Real.sqrt a * (M + 1) ≤ ε := (le_div_iff₀ (by linarith)).mp hsqrt_le
    have hdiv : M + 1 ≤ ε / Real.sqrt a := (le_div_iff₀ hsqrt_pos).mpr (by linarith)
    linarith

/-! ### 3. Relative $L^2(K)$ Error -/

/-- Relative $L^2(K)$ error
$E(p) = \left(\int_K |u - u_p|^2\right)^{1/2} / \left(\int_K |u|^2\right)^{1/2}$
from `\label{eq:measure}`. -/
def relativeL2Error (K : Set (EuclideanSpace ℝ (Fin 2)))
    (u u_p : EuclideanSpace ℝ (Fin 2) → ℂ) : ℝ :=
  Real.sqrt (∫ x in K, ‖u x - u_p x‖ ^ 2) / Real.sqrt (∫ x in K, ‖u x‖ ^ 2)

/-- Definitional expansion of `relativeL2Error`. -/
theorem relativeL2Error_def (K : Set (EuclideanSpace ℝ (Fin 2)))
    (u u_p : EuclideanSpace ℝ (Fin 2) → ℂ) :
    relativeL2Error K u u_p =
      Real.sqrt (∫ x in K, ‖u x - u_p x‖ ^ 2) / Real.sqrt (∫ x in K, ‖u x‖ ^ 2) := by rfl

/-- The relative $L^2(K)$ error is always nonnegative. -/
theorem relativeL2Error_nonneg (K : Set (EuclideanSpace ℝ (Fin 2)))
    (u u_p : EuclideanSpace ℝ (Fin 2) → ℂ) :
    0 ≤ relativeL2Error K u u_p :=
  div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- The relative $L^2(K)$ error of a function against itself is zero. -/
@[simp]
theorem relativeL2Error_self (K : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → ℂ) :
    relativeL2Error K u u = 0 := by
  simp [relativeL2Error_def]

/-- Triangle inequality for the relative $L^2(K)$ error relative to a fixed reference function
`u`: `E_K(u, w) ≤ E_K(u, v) + ‖v - w‖_{L²(K)} / ‖u‖_{L²(K)}`. -/
theorem relativeL2Error_triangle (K : Set (EuclideanSpace ℝ (Fin 2)))
    {u v w : EuclideanSpace ℝ (Fin 2) → ℂ}
    (huv : IntegrableOn (fun x ↦ ‖u x - v x‖ ^ 2) K)
    (hvw : IntegrableOn (fun x ↦ ‖v x - w x‖ ^ 2) K)
    (huw : IntegrableOn (fun x ↦ ‖u x - w x‖ ^ 2) K) :
    relativeL2Error K u w ≤
      relativeL2Error K u v +
        Real.sqrt (∫ x in K, ‖v x - w x‖ ^ 2) / Real.sqrt (∫ x in K, ‖u x‖ ^ 2) := by
  rw [relativeL2Error_def, relativeL2Error_def, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  set A : ℝ := ∫ x in K, ‖u x - v x‖ ^ 2
  set B : ℝ := ∫ x in K, ‖v x - w x‖ ^ 2
  set C : ℝ := ∫ x in K, ‖u x - w x‖ ^ 2
  have hA0 : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB0 : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  have hA_case : A = 0 → C = B := fun hAeq ↦ by
    have hae : (fun x ↦ ‖u x - v x‖ ^ 2) =ᵐ[volume.restrict K] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) huv).mp hAeq
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    have hux : u x = v x := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hx))
    rw [hux]
  have hB_case : B = 0 → C = A := fun hBeq ↦ by
    have hae : (fun x ↦ ‖v x - w x‖ ^ 2) =ᵐ[volume.restrict K] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hvw).mp hBeq
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    have hwx : w x = v x := (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hx))).symm
    rw [hwx]
  rcases hA0.eq_or_lt with hAeq | hApos
  · rw [hA_case hAeq.symm, ← hAeq, Real.sqrt_zero, zero_add]
  rcases hB0.eq_or_lt with hBeq | hBpos
  · rw [hB_case hBeq.symm, ← hBeq, Real.sqrt_zero, add_zero]
  let t : ℝ := Real.sqrt B / Real.sqrt A
  have ht_pos : 0 < t := div_pos (Real.sqrt_pos.mpr hBpos) (Real.sqrt_pos.mpr hApos)
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖u x - w x‖ ^ 2 ≤ (1 + t) * ‖u x - v x‖ ^ 2 + (1 + t⁻¹) * ‖v x - w x‖ ^ 2 := fun x ↦ by
    have htri : ‖u x - w x‖ ≤ ‖u x - v x‖ + ‖v x - w x‖ := by
      have hs : u x - w x = (u x - v x) + (v x - w x) := by ring
      rw [hs]; exact norm_add_le _ _
    have hsq : ‖u x - w x‖ ^ 2 ≤ (‖u x - v x‖ + ‖v x - w x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hamgm : 0 ≤ t⁻¹ * (t * ‖u x - v x‖ - ‖v x - w x‖) ^ 2 :=
      mul_nonneg (inv_nonneg.mpr ht_pos.le) (sq_nonneg _)
    have hid : (1 + t) * ‖u x - v x‖ ^ 2 + (1 + t⁻¹) * ‖v x - w x‖ ^ 2 -
        (‖u x - v x‖ + ‖v x - w x‖) ^ 2 = t⁻¹ * (t * ‖u x - v x‖ - ‖v x - w x‖) ^ 2 := by
      field_simp [ht_pos.ne']; ring
    linarith
  have hCle : C ≤ (Real.sqrt A + Real.sqrt B) ^ 2 := by
    have hsum_int : IntegrableOn
        (fun x ↦ (1 + t) * ‖u x - v x‖ ^ 2 + (1 + t⁻¹) * ‖v x - w x‖ ^ 2) K :=
      (huv.const_mul (1 + t)).add (hvw.const_mul (1 + t⁻¹))
    have hint := integral_mono huw hsum_int hpt
    rw [integral_add (huv.const_mul (1 + t)) (hvw.const_mul (1 + t⁻¹)),
      integral_const_mul, integral_const_mul] at hint
    have heq : (1 + t) * A + (1 + t⁻¹) * B = (Real.sqrt A + Real.sqrt B) ^ 2 := by
      have hsA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hApos.le
      have hsB : Real.sqrt B ^ 2 = B := Real.sq_sqrt hBpos.le
      have hsAne : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hApos).ne'
      have hsBne : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hBpos).ne'
      dsimp only [t]
      rw [inv_div]
      field_simp [hsAne, hsBne]
      nlinarith [hsA, hsB]
    exact hint.trans_eq heq
  calc Real.sqrt C ≤ Real.sqrt ((Real.sqrt A + Real.sqrt B) ^ 2) := Real.sqrt_le_sqrt hCle
    _ = Real.sqrt A + Real.sqrt B :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

private lemma continuous_planeWaveComb {p : ℕ} (κ : ℝ) (xK : EuclideanSpace ℝ (Fin 2))
    (d : Fin p → EuclideanSpace ℝ (Fin 2)) (α : Fin p → ℂ) :
    Continuous (planeWaveComb κ xK d α) := by
  have hfun : planeWaveComb κ xK d α = fun x ↦ ∑ ℓ : Fin p, α ℓ * planeWave κ xK (d ℓ) x :=
    funext fun x ↦ planeWaveComb_def κ xK d α x
  rw [hfun]
  have hterm : ∀ ℓ : Fin p, Continuous (fun x ↦ α ℓ * planeWave κ xK (d ℓ) x) := fun ℓ ↦
    continuous_const.mul (contDiff_planeWave κ xK (d ℓ) (k := 1)).continuous
  fun_prop

private lemma norm_planeWaveComb_le {p : ℕ} (κ : ℝ) (xK : EuclideanSpace ℝ (Fin 2))
    (d : Fin p → EuclideanSpace ℝ (Fin 2)) (α : Fin p → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖planeWaveComb κ xK d α x‖ ≤ ∑ ℓ : Fin p, ‖α ℓ‖ := by
  rw [planeWaveComb_def]
  calc ‖∑ ℓ : Fin p, α ℓ * planeWave κ xK (d ℓ) x‖
      ≤ ∑ ℓ : Fin p, ‖α ℓ * planeWave κ xK (d ℓ) x‖ := norm_sum_le _ _
    _ = ∑ ℓ : Fin p, ‖α ℓ‖ := Finset.sum_congr rfl fun ℓ _ ↦ by
        rw [norm_mul, norm_planeWave, mul_one]

private lemma sq_sum_le_card_mul_sum_sq_fin {p : ℕ} (f : Fin p → ℝ) :
    (∑ ℓ : Fin p, f ℓ) ^ 2 ≤ (p : ℝ) * ∑ ℓ : Fin p, f ℓ ^ 2 := by
  have hnn : 0 ≤ ∑ i : Fin p, ∑ j : Fin p, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hinner : ∀ i : Fin p,
      ∑ j : Fin p, (f i - f j) ^ 2 =
        (p : ℝ) * f i ^ 2 - 2 * f i * (∑ j : Fin p, f j) + ∑ j : Fin p, f j ^ 2 := fun i ↦ by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have hcross : ∑ i : Fin p, (2 * f i * ∑ j : Fin p, f j) = 2 * (∑ i : Fin p, f i) ^ 2 := by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    ring
  have hexp : ∑ i : Fin p, ∑ j : Fin p, (f i - f j) ^ 2 =
      2 * ((p : ℝ) * ∑ i : Fin p, f i ^ 2) - 2 * (∑ i : Fin p, f i) ^ 2 := by
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hcross]
    ring
  linarith

/-- Stability of the relative $L^2(K)$ error of a plane-wave approximation under coefficient
perturbation `x_true → x_comp`. -/
theorem relativeL2Error_planeWaveComb_le {p : ℕ} {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hKf : volume K ≠ ⊤)
    {u : EuclideanSpace ℝ (Fin 2) → ℂ} (hu_meas : AEStronglyMeasurable u (volume.restrict K))
    (hu_int : IntegrableOn (fun x ↦ ‖u x‖ ^ 2) K) (hu_pos : 0 < ∫ x in K, ‖u x‖ ^ 2)
    (κ : ℝ) (xK : EuclideanSpace ℝ (Fin 2)) (d : Fin p → EuclideanSpace ℝ (Fin 2))
    (x_true x_comp : EuclideanSpace ℂ (Fin p)) :
    relativeL2Error K u (planeWaveComb κ xK d x_comp.ofLp) ≤
      relativeL2Error K u (planeWaveComb κ xK d x_true.ofLp) +
        (Real.sqrt ((p : ℝ) * volume.real K) / Real.sqrt (∫ x in K, ‖u x‖ ^ 2)) *
          ‖x_true - x_comp‖ := by
  have hfin : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hKf.lt_top⟩
  have hint_sub : ∀ α : Fin p → ℂ,
      IntegrableOn (fun x ↦ ‖u x - planeWaveComb κ xK d α x‖ ^ 2) K := fun α ↦ by
    let C : ℝ := ∑ ℓ : Fin p, ‖α ℓ‖
    have hdom : IntegrableOn (fun x ↦ 2 * ‖u x‖ ^ 2 + 2 * C ^ 2) K :=
      (hu_int.const_mul 2).add (integrableOn_const hKf)
    refine hdom.mono' (((hu_meas.sub
      (continuous_planeWaveComb κ xK d α).aestronglyMeasurable).norm).pow 2)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have htri : ‖u x - planeWaveComb κ xK d α x‖ ≤ ‖u x‖ + C :=
      (norm_sub_le _ _).trans (add_le_add le_rfl (norm_planeWaveComb_le κ xK d α x))
    have hsq : ‖u x - planeWaveComb κ xK d α x‖ ^ 2 ≤ (‖u x‖ + C) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖u x‖ - C)]
  have hdiff_pt : ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖planeWaveComb κ xK d x_true.ofLp x - planeWaveComb κ xK d x_comp.ofLp x‖ ^ 2 ≤
        (p : ℝ) * ‖x_true - x_comp‖ ^ 2 := fun x ↦ by
    have hsub : planeWaveComb κ xK d x_true.ofLp x - planeWaveComb κ xK d x_comp.ofLp x =
        planeWaveComb κ xK d (x_true.ofLp - x_comp.ofLp) x := by
      rw [planeWaveComb_def, planeWaveComb_def, planeWaveComb_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      simp [sub_mul]
    rw [hsub]
    have hnorm : ‖planeWaveComb κ xK d (x_true.ofLp - x_comp.ofLp) x‖ ≤
        ∑ ℓ : Fin p, ‖(x_true - x_comp).ofLp ℓ‖ :=
      norm_planeWaveComb_le κ xK d (x_true.ofLp - x_comp.ofLp) x
    have hcs := sq_sum_le_card_mul_sum_sq_fin (fun ℓ : Fin p ↦ ‖(x_true - x_comp).ofLp ℓ‖)
    have hsq : ‖x_true - x_comp‖ ^ 2 = ∑ ℓ : Fin p, ‖(x_true - x_comp).ofLp ℓ‖ ^ 2 :=
      EuclideanSpace.norm_sq_eq (x_true - x_comp)
    calc ‖planeWaveComb κ xK d (x_true.ofLp - x_comp.ofLp) x‖ ^ 2
        ≤ (∑ ℓ : Fin p, ‖(x_true - x_comp).ofLp ℓ‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ ≤ (p : ℝ) * ∑ ℓ : Fin p, ‖(x_true - x_comp).ofLp ℓ‖ ^ 2 := hcs
      _ = (p : ℝ) * ‖x_true - x_comp‖ ^ 2 := by rw [hsq]
  have hint_diff : IntegrableOn
      (fun x ↦ ‖planeWaveComb κ xK d x_true.ofLp x - planeWaveComb κ xK d x_comp.ofLp x‖ ^ 2)
      K := by
    refine (integrableOn_const (C := (p : ℝ) * ‖x_true - x_comp‖ ^ 2) hKf).mono'
      ((((continuous_planeWaveComb κ xK d x_true.ofLp).sub
        (continuous_planeWaveComb κ xK d x_comp.ofLp)).norm.pow 2).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hdiff_pt x
  have htri := relativeL2Error_triangle K (hint_sub x_true.ofLp) hint_diff (hint_sub x_comp.ofLp)
  have hint_le : ∫ x in K,
      ‖planeWaveComb κ xK d x_true.ofLp x - planeWaveComb κ xK d x_comp.ofLp x‖ ^ 2 ≤
      ((p : ℝ) * volume.real K) * ‖x_true - x_comp‖ ^ 2 := by
    calc ∫ x in K, ‖planeWaveComb κ xK d x_true.ofLp x - planeWaveComb κ xK d x_comp.ofLp x‖ ^ 2
        ≤ ∫ _x in K, ((p : ℝ) * ‖x_true - x_comp‖ ^ 2) :=
          integral_mono hint_diff (integrableOn_const hKf) hdiff_pt
      _ = volume.real K * ((p : ℝ) * ‖x_true - x_comp‖ ^ 2) := by
          rw [setIntegral_const, smul_eq_mul]
      _ = ((p : ℝ) * volume.real K) * ‖x_true - x_comp‖ ^ 2 := by ring
  have hsqrt_le : Real.sqrt (∫ x in K,
      ‖planeWaveComb κ xK d x_true.ofLp x - planeWaveComb κ xK d x_comp.ofLp x‖ ^ 2) ≤
      Real.sqrt ((p : ℝ) * volume.real K) * ‖x_true - x_comp‖ := by
    calc Real.sqrt (∫ x in K,
            ‖planeWaveComb κ xK d x_true.ofLp x - planeWaveComb κ xK d x_comp.ofLp x‖ ^ 2)
        ≤ Real.sqrt (((p : ℝ) * volume.real K) * ‖x_true - x_comp‖ ^ 2) :=
          Real.sqrt_le_sqrt hint_le
      _ = Real.sqrt ((p : ℝ) * volume.real K) * Real.sqrt (‖x_true - x_comp‖ ^ 2) :=
          Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg p) ENNReal.toReal_nonneg) _
      _ = Real.sqrt ((p : ℝ) * volume.real K) * ‖x_true - x_comp‖ := by
          rw [Real.sqrt_sq (norm_nonneg _)]
  have hden_pos : 0 < Real.sqrt (∫ x in K, ‖u x‖ ^ 2) := Real.sqrt_pos.mpr hu_pos
  have hsecond :
      Real.sqrt (∫ x in K,
        ‖planeWaveComb κ xK d x_true.ofLp x - planeWaveComb κ xK d x_comp.ofLp x‖ ^ 2) /
          Real.sqrt (∫ x in K, ‖u x‖ ^ 2) ≤
      (Real.sqrt ((p : ℝ) * volume.real K) / Real.sqrt (∫ x in K, ‖u x‖ ^ 2)) *
        ‖x_true - x_comp‖ := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hsqrt_le hden_pos.le
  exact htri.trans (add_le_add le_rfl hsecond)

/-! ### 4. Equilateral Triangle Joint Non-Vacuity Benchmark -/

/-- Every polygonal boundary with distinct consecutive vertices is piecewise regular $C^1$. -/
theorem isRegularC1Boundary_polygonBoundary {L : ℕ} {v : Fin L → EuclideanSpace ℝ (Fin 2)}
    (hv : ∀ j : Fin L, v ⟨(j.1 + 1) % L, Nat.mod_lt _ j.pos⟩ ≠ v j) :
    IsRegularC1Boundary (polygonBoundary v) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · rw [polygonBoundary_def]
    simp
  · rw [isRegularC1Boundary_def]
    intro seg hseg
    rw [polygonBoundary_def] at hseg
    simp only [hL, ↓reduceDIte, List.mem_ofFn] at hseg
    rcases hseg with ⟨j, rfl⟩
    let j' : Fin L := ⟨(j.1 + 1) % L, Nat.mod_lt _ hL⟩
    have hcont : Continuous (fun s : ℝ ↦ (1 - s) • v j + s • v j') := by fun_prop
    have hhasDeriv : ∀ (i : Fin 2) (t : ℝ),
        HasDerivAt (fun s : ℝ ↦ ((1 - s) • v j + s • v j').ofLp i)
          ((v j').ofLp i - (v j).ofLp i) t := fun i t ↦ by
      have hfun : (fun s : ℝ ↦ ((1 - s) • v j + s • v j').ofLp i) =
          fun s : ℝ ↦ (1 - s) * (v j).ofLp i + s * (v j').ofLp i := by ext s; simp
      have hderiv : HasDerivAt (fun s : ℝ ↦ (1 - s) * (v j).ofLp i + s * (v j').ofLp i)
          ((0 - 1) * (v j).ofLp i + 1 * (v j').ofLp i) t :=
        (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const ((v j).ofLp i)).add
          ((hasDerivAt_id t).mul_const ((v j').ofLp i))
      rw [hfun]
      convert hderiv using 1
      ring
    have hd : ∀ (i : Fin 2) (t : ℝ),
        deriv (fun s : ℝ ↦ ((1 - s) • v j + s • v j').ofLp i) t =
          (v j').ofLp i - (v j).ofLp i := fun i t ↦ (hhasDeriv i t).deriv
    rw [isRegularC1Arc_def]
    refine ⟨hcont.continuousOn, fun t _ ↦ (hhasDeriv 0 t).differentiableAt,
      fun t _ ↦ (hhasDeriv 1 t).differentiableAt, ?_, ?_, ?_⟩
    · change ContinuousOn (fun t ↦ deriv (fun s ↦ ((1 - s) • v j + s • v j').ofLp 0) t) _
      simp_rw [hd 0]; exact continuousOn_const
    · change ContinuousOn (fun t ↦ deriv (fun s ↦ ((1 - s) • v j + s • v j').ofLp 1) t) _
      simp_rw [hd 1]; exact continuousOn_const
    · intro t _
      have hspd : curveSpeed (fun s : ℝ ↦ (1 - s) • v j + s • v j') t = ‖v j' - v j‖ := by
        rw [curveSpeed_def, hd 0, hd 1, EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      change curveSpeed (fun s : ℝ ↦ (1 - s) • v j + s • v j') t ≠ 0
      rw [hspd]
      exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hv j))

/-- Every cyclic polygon has a piecewise regular $C^1$ boundary. -/
theorem isRegularC1Boundary_cyclicPolygon {L : ℕ} (P : CyclicPolygon L) :
    IsRegularC1Boundary P.boundary := by
  rw [CyclicPolygon.boundary_def]
  refine isRegularC1Boundary_polygonBoundary fun j ↦ ?_
  have hnext : P.vertex ⟨(j.1 + 1) % L, Nat.mod_lt _ j.pos⟩ = polarVec P.h (P.nextAngle j) := by
    rw [CyclicPolygon.vertex_apply, CyclicPolygon.nextAngle_def]
    split_ifs with hlast
    · have hmod : (j.1 + 1) % L = j.1 + 1 := Nat.mod_eq_of_lt hlast
      congr 2; exact Fin.ext hmod
    · have hmod : (j.1 + 1) % L = 0 := by
        have heq : j.1 + 1 = L := by omega
        rw [heq, Nat.mod_self]
      have hfin : (⟨(j.1 + 1) % L, Nat.mod_lt _ j.pos⟩ : Fin L) =
          ⟨0, Nat.lt_of_lt_of_le (by decide) P.three_le⟩ := Fin.ext hmod
      rw [hfin]
      apply WithLp.ofLp_injective 2; ext i
      fin_cases i <;> simp [polarVec_ofLp_zero, polarVec_ofLp_one, Real.cos_add_two_pi,
        Real.sin_add_two_pi]
  intro hEq
  rw [hnext, CyclicPolygon.vertex_apply] at hEq
  have hinner := congrArg (fun x ↦ ⟪polarVec P.h (P.θ j), x⟫_ℝ) hEq
  rw [polarVec_inner, polarVec_inner, sub_self, Real.cos_zero, mul_one] at hinner
  have hcos : Real.cos (P.nextAngle j - P.θ j) = 1 := by
    rw [← Real.cos_neg, neg_sub]
    have hh2 : P.h * P.h ≠ 0 := mul_ne_zero P.h_pos.ne' P.h_pos.ne'
    exact mul_left_cancel₀ hh2 (by linarith)
  have hlt : Real.cos (P.nextAngle j - P.θ j) < Real.cos 0 :=
    Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
      ⟨(sub_pos.mpr (P.θ_lt_nextAngle j)).le, (P.nextAngle_sub_θ_lt_pi j).le⟩
      (sub_pos.mpr (P.θ_lt_nextAngle j))
  rw [Real.cos_zero] at hlt
  linarith

/-- Benchmark equilateral triangle inscribed in the circle of radius $h = 0.1$. -/
def equilateralBenchmarkTriangle : CyclicPolygon 3 :=
  regularPolygon 0.1 (by norm_num) 3 (by norm_num)

/-- Definitional expansion of `equilateralBenchmarkTriangle`. -/
theorem equilateralBenchmarkTriangle_def :
    equilateralBenchmarkTriangle = regularPolygon 0.1 (by norm_num) 3 (by norm_num) := by rfl

private lemma injective_evenDirFin {p : ℕ} (hp : 0 < p) : Function.Injective (evenDirFin p) := by
  intro m ℓ hEq
  by_contra hne
  wlog hlt : m.1 < ℓ.1 generalizing m ℓ
  · exact this hEq.symm (Ne.symm hne) (by omega)
  have hinner := congrArg (fun x ↦ ⟪evenDir p m.1, x⟫_ℝ) hEq
  simp only [evenDirFin_apply, evenDir_def, polarVec_inner, one_mul, sub_self,
    Real.cos_zero] at hinner
  have hcos : Real.cos (dirAngle p ℓ.1 - dirAngle p m.1) = 1 := by
    rw [← Real.cos_neg, neg_sub]; exact hinner.symm
  have hangle_pos : 0 < dirAngle p ℓ.1 - dirAngle p m.1 := by
    rw [dirAngle_def, dirAngle_def, ← sub_div]
    have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
    rw [div_pos_iff_of_pos_right hpR]
    simp only [Int.cast_natCast]
    have hml : (m.1 : ℝ) < (ℓ.1 : ℝ) := Nat.cast_lt.mpr hlt
    nlinarith [Real.pi_pos]
  have hangle_lt : dirAngle p ℓ.1 - dirAngle p m.1 < 2 * Real.pi := by
    rw [dirAngle_def, dirAngle_def, ← sub_div]
    have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
    rw [div_lt_iff₀ hpR]
    simp only [Int.cast_natCast]
    have h1 : (ℓ.1 : ℝ) - (m.1 : ℝ) < (p : ℝ) := by
      have hℓp : (ℓ.1 : ℝ) < (p : ℝ) := Nat.cast_lt.mpr ℓ.isLt
      have hm0 : (0 : ℝ) ≤ (m.1 : ℝ) := Nat.cast_nonneg _
      linarith
    nlinarith [Real.pi_pos]
  set θ := dirAngle p ℓ.1 - dirAngle p m.1
  by_cases hpi : θ ≤ Real.pi
  · have hlt_cos := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
      ⟨hangle_pos.le, hpi⟩ hangle_pos
    rw [Real.cos_zero] at hlt_cos
    linarith
  · have hlt_cos := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
      ⟨by linarith, by linarith⟩ (show (0 : ℝ) < 2 * Real.pi - θ by linarith)
    rw [Real.cos_two_pi_sub, Real.cos_zero] at hlt_cos
    linarith

/-- Joint non-vacuity benchmark on the equilateral triangle inscribed in the disk of radius
`h = 0.1` with wavenumber `κ = 0.2π`, regularization threshold `δ = 10⁻¹⁰`, and `p = 10`
equally spaced plane waves, verifying boundary regularity, the variational-to-matrix equivalence,
plane-wave linear independence, preconditioner definiteness, exact conditioning, regularization
norm reduction, Hermiticity/circulant structure of `P₅`, and singularity of `P₇`. -/
theorem equilateralBenchmark_joint_nonvacuity :
    (IsRegularC1Boundary equilateralBenchmarkTriangle.boundary ∧
        IsRegularC1Boundary (diskBoundary 0.1)) ∧
      (∀ (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ) (α : Fin 10 → ℂ),
        (∀ ℓ : Fin 10,
          singleElemDGForm equilateralBenchmarkTriangle.boundary (0.2 * Real.pi) (1 / 2)
              (planeWaveComb (0.2 * Real.pi) 0 (evenDirFin 10) α)
              (planeWave (0.2 * Real.pi) 0 (evenDirFin 10 ℓ)) =
            singleElemDGRHS equilateralBenchmarkTriangle.boundary (0.2 * Real.pi) (1 / 2) g
              (planeWave (0.2 * Real.pi) 0 (evenDirFin 10 ℓ))) ↔
          (systemMatrix equilateralBenchmarkTriangle.boundary (0.2 * Real.pi) 0
              (evenDirFin 10))ᵀ *ᵥ α =
            singleElemRHSVec equilateralBenchmarkTriangle.boundary (0.2 * Real.pi) (1 / 2) g 0
              (evenDirFin 10)) ∧
      LinearIndependent ℂ (fun ℓ : Fin 10 ↦
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 0.05).domRestrict
          (planeWave (0.2 * Real.pi) 0 (evenDirFin 10 ℓ))) ∧
      ((diskMassInvSqrtPrecond (0.2 * Real.pi) 0.1 10).PosDef ∧
        (diskSystemInvSqrtPrecond (0.2 * Real.pi) 0.1 10).PosDef ∧
        (regDiskMassPrecond (0.2 * Real.pi) 0.1 10 1e-10).PosDef) ∧
      (diskSystemInvSqrtPrecond (0.2 * Real.pi) 0.1 10 *
        diskSystemMatrix (0.2 * Real.pi) 0.1 10 *
        diskSystemInvSqrtPrecond (0.2 * Real.pi) 0.1 10).l2CondNumber = 1 ∧
      ‖regDiskMassPrecond (0.2 * Real.pi) 0.1 10 1e-10‖ ≤
        ‖diskMassInvSqrtPrecond (0.2 * Real.pi) 0.1 10‖ ∧
      ((bestCirculantMassPrecond (0.2 * Real.pi)
          (regMassMatrix 0.1 (by norm_num) 3 (by norm_num) (0.2 * Real.pi) 10)).IsHermitian ∧
        IsCirculantMatrix (bestCirculantMassPrecond (0.2 * Real.pi)
          (regMassMatrix 0.1 (by norm_num) 3 (by norm_num) (0.2 * Real.pi) 10))) ∧
      ((singDiskMassPrecond (0.2 * Real.pi) 0.1 10 1e-10).PosSemidef ∧
        ¬ IsUnit (singDiskMassPrecond (0.2 * Real.pi) 0.1 10 1e-10)) := by
  have hκ : (0.2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have hh : (0 : ℝ) < 0.1 := by norm_num
  have htri : IsRegularC1Boundary equilateralBenchmarkTriangle.boundary :=
    isRegularC1Boundary_cyclicPolygon equilateralBenchmarkTriangle
  refine ⟨⟨htri, isRegularC1Boundary_diskBoundary hh.ne'⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g α
    exact singleElemDGForm_planeWaveComb_eq_singleElemDGRHS_iff htri hκ g 0 (evenDirFin 10) α
  · exact linearIndependent_planeWave hκ 0 (injective_evenDirFin (by decide))
      ⟨0, by rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball_self (by norm_num)⟩
  · exact ⟨posDef_diskMassInvSqrtPrecond hκ hh 10,
      posDef_diskSystemInvSqrtPrecond hκ hh 10,
      posDef_regDiskMassPrecond hκ hh 10 1e-10⟩
  · exact l2CondNumber_twoSided_diskSystemInvSqrtPrecond hκ hh (p := 10)
  · exact norm_regDiskMassPrecond_le_diskMassInvSqrtPrecond hκ hh (by norm_num) (p := 10)
  · exact ⟨isHermitian_bestCirculantMassPrecond _ _,
      isCirculantMatrix_bestCirculantMassPrecond _ _⟩
  · exact ⟨posSemidef_singDiskMassPrecond _ _ _ _,
      not_isUnit_singDiskMassPrecond_benchmark.1⟩

end Papers.arxiv_2509_14500
