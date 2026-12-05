module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mykola Bordyuh, Djork-Arné Clevert, Marco
   Bertolini, "Exact Solutions to the Quantum Schrödinger Bridge Problem", arXiv:2509.25980
   (v1), https://arxiv.org/abs/2509.25980. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Lp.PiLp
public import TauCeti.Analysis.Calculus.FDeriv.Adjugate
public import TauCeti.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

/-!
# Matrix Riccati System and Covariance Evolution for the Quantum Schrödinger Bridge

This module formalizes under standard Lean axioms the matrix-analytic and complex Quantum Riccati
theory of the Gaussian Quantum Schrödinger Bridge Problem from Bordyuh, Clevert, and Bertolini,
*Exact Solutions to the Quantum Schrödinger Bridge Problem* (`arXiv:2509.25980v1`).

## Main declarations

* `velocityLinearMatrix`, `phaseQuadraticMatrix`,
  `symm_continuity_eq_of_isSymm_phaseQuadraticMatrix`,
  `skew_continuity_eq_of_isSymm_phaseQuadraticMatrix`: Gaussian drift and phase matrices.
* `complexRiccatiMatrix`, `riccatiK`, `quantum_riccati_complex_iff`,
  `riccatiK_sandwich_expansion`, `hasDerivAt_complex_matrix_inv`, `hasDerivAt_riccatiK_inv`,
  `hasDerivAt_riccatiK_sandwich`: complex Riccati reduction $C_Q = C + 2 i \beta \Sigma^{-1}$ and
  time-derivative proofs for the complex Riccati and complex symmetric continuity ODEs.
* `meanTrajectory`, `tildeSigma01`, `posSemidef_cfcSqrt`, `isSymm_cfcSqrt`, `cfcSqrt_one`,
  `cfcSqrt_inv_identities`, `squeezingArg`, `squeezingMatrix`,
  `posSemidef_squeezingArg_iff_eigenvalues`,
  `abs_le_sqrt_min_eigenvalue_of_posSemidef_squeezingArg`, `omegaMatrix`,
  `omegaMatrix_boundary_eq`: mean trajectory, square-root helpers, spectral squeezing condition
  $|\beta| \le \sqrt{\lambda_{\min}}$, and boundary operator $\Omega$.
* `benamouBrenierCovariance`, `classicalSBPCovariance`, `qsbDisplayedCovariance`,
  `qsbExactCovariance`, `sigma_partial_app_expansion`, `posDef_qsbExactCovariance`,
  `posDef_qsbDisplayedCovariance`: covariance trajectories, boundary values, $\beta = 0$ limit,
  and positive definiteness.

## Source correspondence & formalization notes

* `main_text_arxiv.tex`, Section 3 (`\label{s:theorem}`, Table 1
  `\label{table:combined_lagrangians}`, Theorem 4 `\label{eq:gauss_solution}`, lines 322–412) and
  Appendix B (`\label{app:proof_thorem}`, lines 872–982, `\label{eq:velocity_gaussian}`–
  `\label{eq:sigma_partial_app}`).
* Formalization notes: Theorem 4 / Table 1 / Theorem 7 / `\label{eq:sigma_partial_app}` display
  linear $+ t \beta^2 \Sigma_0^{-1}$ (`qsbDisplayedCovariance`) instead of quadratic
  $+ t^2 \beta^2 \Sigma_0^{-1}$ (`qsbExactCovariance`), and Table 1 (line 369) displays Classical
  SBP with linear $- t \beta^2 \Sigma_0^{-1}$ (`classicalSBPCovariance`) instead of quadratic
  $- t^2 \beta^2 \Sigma_0^{-1}$ (`classicalSBPExactCovariance` in `ClassicalSBP.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_25980

open Matrix
open scoped MatrixOrder Matrix.Norms.Operator Topology

variable {d : ℕ}

/-! ### Part 1: Symmetric / Skew-Symmetric Decomposition and Trace Orthogonality -/

/-- The trace of the product of a symmetric matrix `Sig` and a skew-symmetric matrix `Ψ` vanishes
in both multiplication orders. -/
theorem trace_mul_eq_zero_of_isSymm_of_transpose_eq_neg
    {Sig Ψ : Matrix (Fin d) (Fin d) ℝ} (hSig : Sig.IsSymm) (hΨ : Ψᵀ = -Ψ) :
    (Sig * Ψ).trace = 0 ∧ (Ψ * Sig).trace = 0 := by
  have h1 : (Sig * Ψ).trace = -(Sig * Ψ).trace := by
    nth_rewrite 1 [← Matrix.trace_transpose]
    rw [Matrix.transpose_mul, hΨ, hSig.eq, Matrix.neg_mul, Matrix.trace_neg, Matrix.trace_mul_comm]
  have hSigΨ : (Sig * Ψ).trace = 0 := by linarith
  exact ⟨hSigΨ, by rw [Matrix.trace_mul_comm, hSigΨ]⟩

/-- Linear drift matrix `(1 / 2) • (dotSig * Sig⁻¹ + Sig * Ψ)` of the Gaussian continuity eq. -/
def velocityLinearMatrix (dotSig Sig Ψ : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / 2 : ℝ) • (dotSig * Sig⁻¹ + Sig * Ψ)
theorem velocityLinearMatrix_def (dotSig Sig Ψ : Matrix (Fin d) (Fin d) ℝ) :
    velocityLinearMatrix dotSig Sig Ψ = (1 / 2 : ℝ) • (dotSig * Sig⁻¹ + Sig * Ψ) := by rfl
@[simp, grind =] theorem velocityLinearMatrix_apply (dotSig Sig Ψ : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) : velocityLinearMatrix dotSig Sig Ψ i j =
      (1 / 2 : ℝ) * ((dotSig * Sig⁻¹) i j + (Sig * Ψ) i j) := by simp [velocityLinearMatrix]

/-- For symmetric `Sig` and skew-symmetric `Ψ`, the trace of `velocityLinearMatrix dotSig Sig Ψ` is
`(1 / 2) * (Sig⁻¹ * dotSig).trace`. -/
theorem trace_velocityLinearMatrix
    {dotSig Sig Ψ : Matrix (Fin d) (Fin d) ℝ} (hSig : Sig.IsSymm) (hΨ : Ψᵀ = -Ψ) :
    (velocityLinearMatrix dotSig Sig Ψ).trace = (1 / 2 : ℝ) * (Sig⁻¹ * dotSig).trace := by
  rw [velocityLinearMatrix, Matrix.trace_smul, Matrix.trace_add,
    (trace_mul_eq_zero_of_isSymm_of_transpose_eq_neg hSig hΨ).1, add_zero,
    Matrix.trace_mul_comm dotSig Sig⁻¹, smul_eq_mul]

/-- Quadratic phase matrix `C = dotSig * Sig⁻¹ - Sig * Ψ` of the Gaussian HJ potential. -/
def phaseQuadraticMatrix (dotSig Sig Ψ : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  dotSig * Sig⁻¹ - Sig * Ψ
theorem phaseQuadraticMatrix_def (dotSig Sig Ψ : Matrix (Fin d) (Fin d) ℝ) :
    phaseQuadraticMatrix dotSig Sig Ψ = dotSig * Sig⁻¹ - Sig * Ψ := by rfl
@[simp, grind =] theorem phaseQuadraticMatrix_apply (dotSig Sig Ψ : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) :
    phaseQuadraticMatrix dotSig Sig Ψ i j = (dotSig * Sig⁻¹) i j - (Sig * Ψ) i j := by rfl

/-- Transpose of `phaseQuadraticMatrix` for symmetric `Sig`, `dotSig` and skew-symmetric `Ψ`. -/
theorem transpose_phaseQuadraticMatrix {dotSig Sig Ψ : Matrix (Fin d) (Fin d) ℝ}
    (hSig : Sig.IsSymm) (hdotSig : dotSig.IsSymm) (hΨ : Ψᵀ = -Ψ) :
    (phaseQuadraticMatrix dotSig Sig Ψ)ᵀ = Sig⁻¹ * dotSig + Ψ * Sig := by
  rw [phaseQuadraticMatrix, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_nonsing_inv, hSig.eq, hdotSig.eq, hΨ, Matrix.neg_mul, sub_neg_eq_add]

/-- Symmetry characterization of `phaseQuadraticMatrix dotSig Sig Ψ`. -/
theorem isSymm_phaseQuadraticMatrix_iff {dotSig Sig Ψ : Matrix (Fin d) (Fin d) ℝ}
    (hSig : Sig.IsSymm) (hdotSig : dotSig.IsSymm) (hΨ : Ψᵀ = -Ψ) :
    (phaseQuadraticMatrix dotSig Sig Ψ).IsSymm ↔
      Sig⁻¹ * dotSig = dotSig * Sig⁻¹ - Sig * Ψ - Ψ * Sig := by
  rw [Matrix.IsSymm, transpose_phaseQuadraticMatrix hSig hdotSig hΨ, phaseQuadraticMatrix,
    eq_sub_iff_add_eq.symm]

/-- **Symmetric continuity equation**: when `C = phaseQuadraticMatrix dotSig Sig Ψ` is symmetric and
`Sig` is invertible, `dotSig = (1 / 2) • (C * Sig + Sig * C)`. -/
theorem symm_continuity_eq_of_isSymm_phaseQuadraticMatrix {dotSig Sig Ψ : Matrix (Fin d) (Fin d) ℝ}
    (hSig : Sig.IsSymm) (hdotSig : dotSig.IsSymm) (hΨ : Ψᵀ = -Ψ)
    (hdet : IsUnit Sig.det) (hC : (phaseQuadraticMatrix dotSig Sig Ψ).IsSymm) :
    dotSig = (1 / 2 : ℝ) •
      (phaseQuadraticMatrix dotSig Sig Ψ * Sig + Sig * phaseQuadraticMatrix dotSig Sig Ψ) := by
  have hCt : phaseQuadraticMatrix dotSig Sig Ψ = Sig⁻¹ * dotSig + Ψ * Sig := by
    rw [← hC.eq, transpose_phaseQuadraticMatrix hSig hdotSig hΨ]
  have h1 : phaseQuadraticMatrix dotSig Sig Ψ * Sig = dotSig - Sig * Ψ * Sig := by
    rw [phaseQuadraticMatrix, Matrix.sub_mul, Matrix.mul_assoc dotSig,
      Matrix.nonsing_inv_mul Sig hdet, Matrix.mul_one]
  have h2 : Sig * phaseQuadraticMatrix dotSig Sig Ψ = dotSig + Sig * Ψ * Sig := by
    rw [hCt, Matrix.mul_add, ← Matrix.mul_assoc Sig Sig⁻¹ dotSig, Matrix.mul_nonsing_inv Sig hdet,
      Matrix.one_mul, ← Matrix.mul_assoc]
  rw [h1, h2]; ext i j; simp; ring

/-- **Skew-symmetric continuity equation**: when `C = phaseQuadraticMatrix dotSig Sig Ψ` is
symmetric and `Sig` is invertible, `Ψ = (1 / 2) • (C * Sig⁻¹ - Sig⁻¹ * C)`. -/
theorem skew_continuity_eq_of_isSymm_phaseQuadraticMatrix {dotSig Sig Ψ : Matrix (Fin d) (Fin d) ℝ}
    (hSig : Sig.IsSymm) (hdotSig : dotSig.IsSymm) (hΨ : Ψᵀ = -Ψ)
    (hdet : IsUnit Sig.det) (hC : (phaseQuadraticMatrix dotSig Sig Ψ).IsSymm) :
    Ψ = (1 / 2 : ℝ) •
      (phaseQuadraticMatrix dotSig Sig Ψ * Sig⁻¹ - Sig⁻¹ * phaseQuadraticMatrix dotSig Sig Ψ) := by
  have hCt : phaseQuadraticMatrix dotSig Sig Ψ = Sig⁻¹ * dotSig + Ψ * Sig := by
    rw [← hC.eq, transpose_phaseQuadraticMatrix hSig hdotSig hΨ]
  have h1 : phaseQuadraticMatrix dotSig Sig Ψ * Sig⁻¹ = Sig⁻¹ * dotSig * Sig⁻¹ + Ψ := by
    rw [hCt, Matrix.add_mul, Matrix.mul_assoc Ψ, Matrix.mul_nonsing_inv Sig hdet, Matrix.mul_one]
  have h2 : Sig⁻¹ * phaseQuadraticMatrix dotSig Sig Ψ = Sig⁻¹ * dotSig * Sig⁻¹ - Ψ := by
    rw [phaseQuadraticMatrix, Matrix.mul_sub, ← Matrix.mul_assoc Sig⁻¹ dotSig Sig⁻¹,
      ← Matrix.mul_assoc Sig⁻¹ Sig Ψ, Matrix.nonsing_inv_mul Sig hdet, Matrix.one_mul]
  rw [h1, h2]; ext i j; simp; ring

/-! ### Part 2: Complex Quantum Riccati System Reduction -/

/-- Canonical embedding of a real `d × d` matrix into complex `d × d` matrices. -/
def toComplexMatrix (A : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  A.map Complex.ofReal
theorem toComplexMatrix_def (A : Matrix (Fin d) (Fin d) ℝ) :
    toComplexMatrix A = A.map Complex.ofReal := by rfl
@[simp, grind =] theorem toComplexMatrix_apply (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    toComplexMatrix A i j = (A i j : ℂ) := by rfl
/-- `toComplexMatrix` is injective. -/
theorem toComplexMatrix_injective : Function.Injective (toComplexMatrix (d := d)) := by
  intro A B h; ext i j; exact Complex.ofReal_injective (congrFun (congrFun h i) j)
/-- Two real matrices have equal complex lifts if and only if they are equal. -/
@[simp, grind =] theorem toComplexMatrix_eq_iff {A B : Matrix (Fin d) (Fin d) ℝ} :
    toComplexMatrix A = toComplexMatrix B ↔ A = B := toComplexMatrix_injective.eq_iff
@[simp] theorem toComplexMatrix_zero : toComplexMatrix (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  ext i j; simp [toComplexMatrix]
@[simp] theorem toComplexMatrix_one : toComplexMatrix (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [toComplexMatrix, Matrix.one_apply, h]
@[simp] theorem toComplexMatrix_add (A B : Matrix (Fin d) (Fin d) ℝ) :
    toComplexMatrix (A + B) = toComplexMatrix A + toComplexMatrix B := by
  ext i j; simp [toComplexMatrix]
@[simp] theorem toComplexMatrix_sub (A B : Matrix (Fin d) (Fin d) ℝ) :
    toComplexMatrix (A - B) = toComplexMatrix A - toComplexMatrix B := by
  ext i j; simp [toComplexMatrix]
@[simp] theorem toComplexMatrix_neg (A : Matrix (Fin d) (Fin d) ℝ) :
    toComplexMatrix (-A) = -toComplexMatrix A := by ext i j; simp [toComplexMatrix]
@[simp] theorem toComplexMatrix_mul (A B : Matrix (Fin d) (Fin d) ℝ) :
    toComplexMatrix (A * B) = toComplexMatrix A * toComplexMatrix B := by
  ext i j; simp [toComplexMatrix, Matrix.mul_apply]
@[simp] theorem toComplexMatrix_pow (A : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    toComplexMatrix (A ^ n) = toComplexMatrix A ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, toComplexMatrix_mul, ih, pow_succ]
@[simp] theorem toComplexMatrix_smul (c : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    toComplexMatrix (c • A) = (c : ℂ) • toComplexMatrix A := by ext i j; simp [toComplexMatrix]
@[simp] theorem toComplexMatrix_transpose (A : Matrix (Fin d) (Fin d) ℝ) :
    (toComplexMatrix A)ᵀ = toComplexMatrix Aᵀ := by ext i j; rfl

/-- Complex Riccati matrix `C_Q = C + 2 i β Sig⁻¹`. -/
def complexRiccatiMatrix (β : ℝ) (C Sig : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  toComplexMatrix C + ((2 * β : ℝ) * Complex.I) • toComplexMatrix Sig⁻¹
theorem complexRiccatiMatrix_def (β : ℝ) (C Sig : Matrix (Fin d) (Fin d) ℝ) :
    complexRiccatiMatrix β C Sig =
      toComplexMatrix C + ((2 * β : ℝ) * Complex.I) • toComplexMatrix Sig⁻¹ := by rfl
@[simp, grind =] theorem complexRiccatiMatrix_apply (β : ℝ) (C Sig : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) : complexRiccatiMatrix β C Sig i j =
      (C i j : ℂ) + (2 * β : ℝ) * Complex.I * (Sig⁻¹ i j : ℂ) := by
  simp [complexRiccatiMatrix, smul_eq_mul]

/-- Complex form of the symmetric continuity equation:
`(1 / 2) • (Sig * C_Q + C_Q * Sig) - 2 i β I = (1 / 2) • (Sig * C + C * Sig)`. -/
theorem symmetric_continuity_complex_eq (β : ℝ) (C : Matrix (Fin d) (Fin d) ℝ)
    {Sig : Matrix (Fin d) (Fin d) ℝ} (hdet : IsUnit Sig.det) :
    (1 / 2 : ℂ) • (toComplexMatrix Sig * complexRiccatiMatrix β C Sig +
        complexRiccatiMatrix β C Sig * toComplexMatrix Sig) -
      ((2 * β : ℝ) * Complex.I) • (1 : Matrix (Fin d) (Fin d) ℂ) =
      toComplexMatrix ((1 / 2 : ℝ) • (Sig * C + C * Sig)) := by
  have hR : toComplexMatrix Sig * toComplexMatrix Sig⁻¹ = 1 := by
    rw [← toComplexMatrix_mul, Matrix.mul_nonsing_inv Sig hdet, toComplexMatrix_one]
  have hL : toComplexMatrix Sig⁻¹ * toComplexMatrix Sig = 1 := by
    rw [← toComplexMatrix_mul, Matrix.nonsing_inv_mul Sig hdet, toComplexMatrix_one]
  rw [complexRiccatiMatrix, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    hR, hL, ← toComplexMatrix_mul, ← toComplexMatrix_mul, toComplexMatrix_smul,
    toComplexMatrix_add]
  ext i j; simp; ring

/-- Complex form of the skew-symmetric continuity equation:
`(1 / 2) • (C_Q * Sig⁻¹ - Sig⁻¹ * C_Q) = (1 / 2) • (C * Sig⁻¹ - Sig⁻¹ * C)`. -/
theorem skew_symmetric_continuity_complex_eq (β : ℝ) (C Sig : Matrix (Fin d) (Fin d) ℝ) :
    (1 / 2 : ℂ) • (complexRiccatiMatrix β C Sig * toComplexMatrix Sig⁻¹ -
        toComplexMatrix Sig⁻¹ * complexRiccatiMatrix β C Sig) =
      toComplexMatrix ((1 / 2 : ℝ) • (C * Sig⁻¹ - Sig⁻¹ * C)) := by
  rw [complexRiccatiMatrix, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    add_sub_add_right_eq_sub, ← toComplexMatrix_mul, ← toComplexMatrix_mul,
    toComplexMatrix_smul, toComplexMatrix_sub]
  push_cast; rfl

/-- **Equivalence of the complex and real Quantum Riccati Equations**: under symmetric continuity
`dotSig = (1 / 2) • (C * Sig + Sig * C)` and `dotSigInv = -Sig⁻¹ * dotSig * Sig⁻¹`,
`dotCQ = -(1 / 2) • CQ ^ 2` holds iff `dotC + (1 / 2) • C ^ 2 = (2 * β ^ 2) • Sig⁻¹ ^ 2`. -/
theorem quantum_riccati_complex_iff (β : ℝ) {C dotC Sig dotSig dotSigInv : Matrix (Fin d) (Fin d) ℝ}
    (hdet : IsUnit Sig.det) (hdotSig : dotSig = (1 / 2 : ℝ) • (C * Sig + Sig * C))
    (hdotSigInv : dotSigInv = -Sig⁻¹ * dotSig * Sig⁻¹) :
    toComplexMatrix dotC + ((2 * β : ℝ) * Complex.I) • toComplexMatrix dotSigInv =
        -(1 / 2 : ℂ) • (complexRiccatiMatrix β C Sig ^ 2) ↔
      dotC + (1 / 2 : ℝ) • (C ^ 2) = (2 * β ^ 2 : ℝ) • (Sig⁻¹ ^ 2) := by
  have hinv_eq : dotSigInv = -(1 / 2 : ℝ) • (C * Sig⁻¹ + Sig⁻¹ * C) := by
    rw [hdotSigInv, hdotSig, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc Sig⁻¹ (C * Sig) Sig⁻¹,
      Matrix.mul_assoc C Sig Sig⁻¹, Matrix.mul_nonsing_inv Sig hdet, Matrix.mul_one,
      ← Matrix.mul_assoc Sig⁻¹ Sig C, Matrix.nonsing_inv_mul Sig hdet, Matrix.one_mul,
      add_comm, ← neg_smul]
  have hrhs : -(1 / 2 : ℂ) • (complexRiccatiMatrix β C Sig ^ 2) =
      toComplexMatrix (-(1 / 2 : ℝ) • (C ^ 2) + (2 * β ^ 2 : ℝ) • (Sig⁻¹ ^ 2)) +
        ((2 * β : ℝ) * Complex.I) • toComplexMatrix dotSigInv := by
    rw [hinv_eq, complexRiccatiMatrix, sq, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, ← sq, ← sq,
      ← toComplexMatrix_pow, ← toComplexMatrix_pow, ← toComplexMatrix_mul, ← toComplexMatrix_mul,
      toComplexMatrix_add, toComplexMatrix_smul, toComplexMatrix_smul, toComplexMatrix_smul,
      toComplexMatrix_add]
    ext i j; simp; ring_nf; rw [Complex.I_sq]; ring
  rw [hrhs, add_left_inj, toComplexMatrix_eq_iff]
  refine ⟨fun h => by rw [h]; ext i j; simp, fun h => ?_⟩
  ext i j; have hij := congrFun (congrFun h i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢; linarith

/-- Linear-inverse ansatz matrix `K(t) = (t / 2) • I + K₁` solving `K'(t) = (1 / 2) • I`. -/
def riccatiK (K₁ : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  ((t / 2 : ℝ) : ℂ) • 1 + K₁
theorem riccatiK_def (K₁ : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) :
    riccatiK K₁ t = ((t / 2 : ℝ) : ℂ) • 1 + K₁ := by rfl
@[simp, grind =] theorem riccatiK_zero (K₁ : Matrix (Fin d) (Fin d) ℂ) : riccatiK K₁ 0 = K₁ := by
  simp [riccatiK]

/-- The linear matrix curve `riccatiK K₁` has constant time derivative `(1 / 2) • 1`. -/
theorem hasDerivAt_riccatiK (K₁ : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) :
    HasDerivAt (riccatiK K₁) ((1 / 2 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) t := by
  have h1 : HasDerivAt (fun s : ℝ => s / 2) (1 / 2 : ℝ) t :=
    ((hasDerivAt_id' t).div_const (2 : ℝ)).congr_deriv (by ring)
  have hsc : HasDerivAt (fun s : ℝ => ((s / 2 : ℝ) : ℂ)) (1 / 2 : ℂ) t :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1).congr_deriv (by simp)
  exact ((hsc.smul_const (1 : Matrix (Fin d) (Fin d) ℂ)).add
    (hasDerivAt_const t K₁)).congr_deriv (add_zero _)

/-- Algebraic boundary interpolation identity: `riccatiK K₁ t * K₁⁻¹ = (1 - t) • 1 + t • Ω`. -/
theorem riccatiK_mul_inv {K₁ : Matrix (Fin d) (Fin d) ℂ} (hK₁ : IsUnit K₁.det) (t : ℝ) :
    riccatiK K₁ t * K₁⁻¹ =
      ((1 - t : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (t : ℂ) • ((1 / 2 : ℂ) • K₁⁻¹ + 1) := by
  rw [riccatiK, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_nonsing_inv K₁ hK₁]
  ext i j; simp; ring

/-- Left-multiplied boundary interpolation identity: `K₁⁻¹ * riccatiK K₁ t = (1 - t) • 1 + t • Ω`.
-/
theorem inv_mul_riccatiK {K₁ : Matrix (Fin d) (Fin d) ℂ} (hK₁ : IsUnit K₁.det) (t : ℝ) :
    K₁⁻¹ * riccatiK K₁ t =
      ((1 - t : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (t : ℂ) • ((1 / 2 : ℂ) • K₁⁻¹ + 1) := by
  rw [riccatiK, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.nonsing_inv_mul K₁ hK₁]
  ext i j; simp; ring

/-- Exact sandwich expansion reducing
`K(t) * (K₁⁻¹ * Sig₀ * K₁⁻¹ - 4 i β K₁⁻¹ + 4 i β K(t)⁻¹) * K(t)` to
`M * Sig₀ * M - 2 i β t M` where `M = (1 - t) I + t Ω` and `Ω = (1 / 2) • K₁⁻¹ + 1`. -/
theorem riccatiK_sandwich_expansion
    {K₁ : Matrix (Fin d) (Fin d) ℂ} (Sig₀ : Matrix (Fin d) (Fin d) ℂ) (β t : ℝ)
    (hK₁ : IsUnit K₁.det) (hKt : IsUnit (riccatiK K₁ t).det) :
    let Ω := (1 / 2 : ℂ) • K₁⁻¹ + 1
    let M := ((1 - t : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (t : ℂ) • Ω
    riccatiK K₁ t * (K₁⁻¹ * Sig₀ * K₁⁻¹ - ((4 * β : ℝ) * Complex.I) • K₁⁻¹ +
        ((4 * β : ℝ) * Complex.I) • (riccatiK K₁ t)⁻¹) * riccatiK K₁ t =
      M * Sig₀ * M - ((2 * β * t : ℝ) * Complex.I) • M := by
  intro Ω M
  have hM1 : riccatiK K₁ t * K₁⁻¹ = M := riccatiK_mul_inv hK₁ t
  have hM2 : K₁⁻¹ * riccatiK K₁ t = M := inv_mul_riccatiK hK₁ t
  have hfirst : riccatiK K₁ t * (K₁⁻¹ * Sig₀ * K₁⁻¹) * riccatiK K₁ t = M * Sig₀ * M := by
    nth_rewrite 1 [← hM1]; rw [← hM2]; simp only [Matrix.mul_assoc]
  have hMr : M * riccatiK K₁ t = riccatiK K₁ t + ((t / 2 : ℝ) : ℂ) • M := by
    rw [← hM1]; nth_rewrite 2 [riccatiK_def]
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul K₁ hK₁, Matrix.mul_one, add_comm]
  have hsecond : riccatiK K₁ t * (-(((4 * β : ℝ) * Complex.I) • K₁⁻¹) +
        ((4 * β : ℝ) * Complex.I) • (riccatiK K₁ t)⁻¹) * riccatiK K₁ t =
      -(((2 * β * t : ℝ) * Complex.I) • M) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_nonsing_inv (riccatiK K₁ t) hKt, Matrix.one_mul, hM1, hMr]
    ext i j; simp; ring
  rw [sub_eq_add_neg, add_assoc (K₁⁻¹ * Sig₀ * K₁⁻¹), Matrix.mul_add, Matrix.add_mul,
    hfirst, hsecond, sub_eq_add_neg]

/-- Derivative of the inverse of a differentiable complex matrix curve at an invertible point. -/
theorem hasDerivAt_complex_matrix_inv
    {F : ℝ → Matrix (Fin d) (Fin d) ℂ} {F' : Matrix (Fin d) (Fin d) ℂ} {t : ℝ}
    (hF : HasDerivAt F F' t) (hdet : (F t).det ≠ 0) :
    HasDerivAt (fun s => (F s)⁻¹) (-(F t)⁻¹ * F' * (F t)⁻¹) t := by
  have hUnit : IsUnit (F t).det := isUnit_iff_ne_zero.2 hdet
  have hdetDiff : DifferentiableAt ℝ (fun s => (F s).det) t :=
    ((Matrix.differentiable_det (𝕜 := ℂ) (F t)).restrictScalars ℝ).comp t hF.differentiableAt
  have hinvDiff : DifferentiableAt ℝ (fun s => (F s)⁻¹) t := by
    refine differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j => ?_
    rw [show (fun s => (F s)⁻¹ i j) = fun s => ((F s).det)⁻¹ * (F s).adjugate i j from
      funext fun s => by simp [Matrix.inv_def, Ring.inverse_eq_inv']]
    have hM_adj : DifferentiableAt ℂ (fun M : Matrix (Fin d) (Fin d) ℂ => M.adjugate i j) (F t) :=
      Matrix.differentiableAt_adjugate_apply id (F t)
        (fun a b => differentiableAt_pi.1 (differentiableAt_pi.1 differentiableAt_id a) b) i j
    exact (hdetDiff.inv hdet).mul ((hM_adj.restrictScalars ℝ).comp t hF.differentiableAt)
  have hev : (fun s => F s * (F s)⁻¹) =ᶠ[𝓝 t] fun _ => (1 : Matrix (Fin d) (Fin d) ℂ) := by
    filter_upwards [hdetDiff.continuousAt.eventually_ne hdet] with s hs
    exact Matrix.mul_nonsing_inv (F s) (isUnit_iff_ne_zero.2 hs)
  have heq0 : F' * (F t)⁻¹ + F t * deriv (fun s => (F s)⁻¹) t = 0 :=
    (hF.fun_mul hinvDiff.hasDerivAt).unique
      ((hasDerivAt_const t (1 : Matrix (Fin d) (Fin d) ℂ)).congr_of_eventuallyEq hev)
  have hderiv : deriv (fun s => (F s)⁻¹) t = -(F t)⁻¹ * F' * (F t)⁻¹ := by
    have hmul := eq_neg_of_add_eq_zero_right heq0
    rw [← Matrix.one_mul (deriv (fun s => (F s)⁻¹) t), ← Matrix.nonsing_inv_mul (F t) hUnit,
      Matrix.mul_assoc, hmul, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc]
  exact hderiv ▸ hinvDiff.hasDerivAt

/-- **Complex Quantum Riccati ODE for the linear-inverse ansatz**: at any `t` where `riccatiK K₁ t`
is invertible, `C_Q(s) = (riccatiK K₁ s)⁻¹` satisfies `C_Q'(t) = -(1 / 2) • C_Q(t)^2`. -/
theorem hasDerivAt_riccatiK_inv (K₁ : Matrix (Fin d) (Fin d) ℂ) {t : ℝ}
    (hdet : (riccatiK K₁ t).det ≠ 0) :
    HasDerivAt (fun s => (riccatiK K₁ s)⁻¹) (-(1 / 2 : ℂ) • ((riccatiK K₁ t)⁻¹ ^ 2)) t := by
  refine (hasDerivAt_complex_matrix_inv (hasDerivAt_riccatiK K₁ t) hdet).congr_deriv ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.neg_mul, smul_neg, ← neg_smul, ← sq]

/-- **Complex symmetric continuity ODE for the sandwich ansatz**: at any `t` where `riccatiK K₁ t`
is invertible, `SC(s) = K(s) * (X₁ + 4 i β K(s)⁻¹) * K(s)` with `CQ = K(t)⁻¹` satisfies
`SC'(t) = (1 / 2) • (SC(t) * CQ + CQ * SC(t)) - 2 i β I`. -/
theorem hasDerivAt_riccatiK_sandwich (K₁ X₁ : Matrix (Fin d) (Fin d) ℂ) (β : ℝ) {t : ℝ}
    (hdet : (riccatiK K₁ t).det ≠ 0) :
    let SC : ℝ → Matrix (Fin d) (Fin d) ℂ := fun s =>
      riccatiK K₁ s * (X₁ + ((4 * β : ℝ) * Complex.I) • (riccatiK K₁ s)⁻¹) * riccatiK K₁ s
    let CQ : Matrix (Fin d) (Fin d) ℂ := (riccatiK K₁ t)⁻¹
    HasDerivAt SC
      ((1 / 2 : ℂ) • (SC t * CQ + CQ * SC t) -
        ((2 * β : ℝ) * Complex.I) • (1 : Matrix (Fin d) (Fin d) ℂ)) t := by
  intro SC CQ
  have hK := hasDerivAt_riccatiK K₁ t
  have hdetCont : ContinuousAt (fun s => (riccatiK K₁ s).det) t :=
    (((Matrix.differentiable_det (𝕜 := ℂ) (riccatiK K₁ t)).restrictScalars ℝ).comp t
      hK.differentiableAt).continuousAt
  have hsimp : ∀ s, (riccatiK K₁ s).det ≠ 0 →
      SC s = riccatiK K₁ s * X₁ * riccatiK K₁ s + ((4 * β : ℝ) * Complex.I) • riccatiK K₁ s := by
    intro s hs; dsimp only [SC]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_nonsing_inv (riccatiK K₁ s) (isUnit_iff_ne_zero.2 hs), Matrix.one_mul]
  have hev : SC =ᶠ[𝓝 t] fun s =>
      riccatiK K₁ s * X₁ * riccatiK K₁ s + ((4 * β : ℝ) * Complex.I) • riccatiK K₁ s := by
    filter_upwards [hdetCont.eventually_ne hdet] with s hs using hsimp s hs
  have hKXK := (hK.fun_mul (hasDerivAt_const t X₁)).fun_mul hK
  refine ((hKXK.add (hK.const_smul ((4 * β : ℝ) * Complex.I))).congr_of_eventuallyEq
    hev).congr_deriv ?_
  have hUnit : IsUnit (riccatiK K₁ t).det := isUnit_iff_ne_zero.2 hdet
  have h1 : SC t * CQ = riccatiK K₁ t * X₁ + ((4 * β : ℝ) * Complex.I) • 1 := by
    rw [hsimp t hdet, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv (riccatiK K₁ t) hUnit, Matrix.mul_one]
  have h2 : CQ * SC t = X₁ * riccatiK K₁ t + ((4 * β : ℝ) * Complex.I) • 1 := by
    rw [hsimp t hdet, Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul (riccatiK K₁ t) hUnit, Matrix.one_mul]
  rw [h1, h2]; ext i j; simp; ring

/-! ### Part 3: Gaussian Squeezing Matrix, Boundary Operator, and Covariance Evolution -/

/-- Linear interpolation trajectory `μ(t) = μ₀ + t • (μ₁ - μ₀)` of the Gaussian mean. -/
def meanTrajectory (μ₀ μ₁ : EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  μ₀ + t • (μ₁ - μ₀)
theorem meanTrajectory_def (μ₀ μ₁ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    meanTrajectory μ₀ μ₁ t = μ₀ + t • (μ₁ - μ₀) := by rfl
@[simp, grind =] theorem meanTrajectory_zero (μ₀ μ₁ : EuclideanSpace ℝ (Fin d)) :
    meanTrajectory μ₀ μ₁ 0 = μ₀ := by simp [meanTrajectory]
@[simp, grind =] theorem meanTrajectory_one (μ₀ μ₁ : EuclideanSpace ℝ (Fin d)) :
    meanTrajectory μ₀ μ₁ 1 = μ₁ := by simp [meanTrajectory]
/-- The mean trajectory `meanTrajectory μ₀ μ₁` has constant time derivative `μ₁ - μ₀`. -/
theorem hasDerivAt_meanTrajectory (μ₀ μ₁ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (meanTrajectory μ₀ μ₁) (μ₁ - μ₀) t :=
  (((hasDerivAt_id' t).smul_const (μ₁ - μ₀)).congr_deriv (one_smul ℝ _)).const_add μ₀

/-- Sandwiched endpoint covariance matrix `Sig₀^{1/2} Sig₁ Sig₀^{1/2}`. -/
def tildeSigma01 (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  CFC.sqrt Sig₀ * Sig₁ * CFC.sqrt Sig₀
theorem tildeSigma01_def (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) :
    tildeSigma01 Sig₀ Sig₁ = CFC.sqrt Sig₀ * Sig₁ * CFC.sqrt Sig₀ := by rfl

/-- `CFC.sqrt S` of any real square matrix is positive semidefinite. -/
theorem posSemidef_cfcSqrt (S : Matrix (Fin d) (Fin d) ℝ) : (CFC.sqrt S).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)
/-- `CFC.sqrt S` of any real square matrix is symmetric. -/
theorem isSymm_cfcSqrt (S : Matrix (Fin d) (Fin d) ℝ) : (CFC.sqrt S).IsSymm := by
  simpa [Matrix.isHermitian_iff_isSymm] using (posSemidef_cfcSqrt S).isHermitian
/-- `CFC.sqrt 1 = 1` for the `d × d` real identity matrix. -/
theorem cfcSqrt_one : CFC.sqrt (1 : Matrix (Fin d) (Fin d) ℝ) = 1 :=
  (CFC.sqrt_eq_iff 1 1 Matrix.PosSemidef.one.nonneg Matrix.PosSemidef.one.nonneg).2 (by simp)
/-- For positive-definite `Sig₀`, `CFC.sqrt Sig₀` is positive definite. -/
theorem posDef_cfcSqrt {Sig₀ : Matrix (Fin d) (Fin d) ℝ} (hSig₀ : Sig₀.PosDef) :
    (CFC.sqrt Sig₀).PosDef := by
  rw [(posSemidef_cfcSqrt Sig₀).posDef_iff_det_ne_zero]
  intro h; have hpos := hSig₀.det_pos
  rw [← CFC.sqrt_mul_sqrt_self Sig₀ hSig₀.posSemidef.nonneg, Matrix.det_mul, h, mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-- When `Sig₁` is symmetric, `tildeSigma01 Sig₀ Sig₁` is symmetric. -/
theorem isSymm_tildeSigma01 {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ} (hSig₁ : Sig₁.IsSymm) :
    (tildeSigma01 Sig₀ Sig₁).IsSymm := by
  simpa [tildeSigma01, Matrix.isHermitian_iff_isSymm] using
    Matrix.isHermitian_sqrt_mul_mul_sqrt Sig₀ (Matrix.isHermitian_iff_isSymm.2 hSig₁)
/-- When `Sig₁` is symmetric, `tildeSigma01 Sig₀ Sig₁` is Hermitian. -/
theorem isHermitian_tildeSigma01 {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ} (hSig₁ : Sig₁.IsSymm) :
    (tildeSigma01 Sig₀ Sig₁).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.2 (isSymm_tildeSigma01 hSig₁)
/-- When `Sig₁` is positive semidefinite, `tildeSigma01 Sig₀ Sig₁` is positive semidefinite. -/
theorem posSemidef_tildeSigma01 {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ} (hSig₁ : Sig₁.PosSemidef) :
    (tildeSigma01 Sig₀ Sig₁).PosSemidef := by
  have hsymm : (CFC.sqrt Sig₀)ᴴ = CFC.sqrt Sig₀ := (posSemidef_cfcSqrt Sig₀).isHermitian.eq
  rw [tildeSigma01_def]; nth_rewrite 1 [← hsymm]
  exact hSig₁.conjTranspose_mul_mul_same (CFC.sqrt Sig₀)
/-- When `Sig₀` and `Sig₁` are positive definite, `tildeSigma01 Sig₀ Sig₁` is positive definite. -/
theorem posDef_tildeSigma01 {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ}
    (hSig₀ : Sig₀.PosDef) (hSig₁ : Sig₁.PosDef) : (tildeSigma01 Sig₀ Sig₁).PosDef := by
  have hstar : star (CFC.sqrt Sig₀) = CFC.sqrt Sig₀ := (CFC.sqrt_nonneg Sig₀).star_eq
  rw [tildeSigma01_def]; nth_rewrite 1 [← hstar]
  exact (posDef_cfcSqrt hSig₀).isUnit.posDef_star_left_conjugate_iff.2 hSig₁

/-- Multi-dimensional quantum Gaussian squeezing argument `Sig₀^{1/2} Sig₁ Sig₀^{1/2} - β^2 I`. -/
def squeezingArg (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  tildeSigma01 Sig₀ Sig₁ - (β ^ 2) • 1
theorem squeezingArg_def (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β : ℝ) :
    squeezingArg Sig₀ Sig₁ β = tildeSigma01 Sig₀ Sig₁ - (β ^ 2) • 1 := by rfl
@[simp, grind =] theorem squeezingArg_zero (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) :
    squeezingArg Sig₀ Sig₁ 0 = tildeSigma01 Sig₀ Sig₁ := by simp [squeezingArg]
/-- When `Sig₁` is symmetric, `squeezingArg Sig₀ Sig₁ β` is symmetric. -/
theorem isSymm_squeezingArg {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ} (hSig₁ : Sig₁.IsSymm) (β : ℝ) :
    (squeezingArg Sig₀ Sig₁ β).IsSymm :=
  (isSymm_tildeSigma01 hSig₁).sub (Matrix.isSymm_one.smul (β ^ 2))

/-- **Spectral characterization of the quantum squeezing condition**: for symmetric `Sig₁`,
`Sig₀^{1/2} Sig₁ Sig₀^{1/2} - β^2 I` is positive semidefinite if and only if `β^2` is bounded above
by every eigenvalue of `tildeSigma01 Sig₀ Sig₁`. -/
theorem posSemidef_squeezingArg_iff_eigenvalues {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ} {β : ℝ}
    (hSig₁ : Sig₁.IsSymm) :
    (squeezingArg Sig₀ Sig₁ β).PosSemidef ↔
      ∀ i : Fin d, β ^ 2 ≤ (isHermitian_tildeSigma01 (Sig₀ := Sig₀) hSig₁).eigenvalues i := by
  set hA := isHermitian_tildeSigma01 (Sig₀ := Sig₀) hSig₁
  set U : Matrix (Fin d) (Fin d) ℝ := (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  have hU_mul : U * star U = 1 := by simp [U]
  have hU_unit : IsUnit U := ⟨⟨U, star U, hU_mul, by simp [U]⟩, rfl⟩
  have hspec : tildeSigma01 Sig₀ Sig₁ = U * Matrix.diagonal hA.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hsq_eq : squeezingArg Sig₀ Sig₁ β =
      U * Matrix.diagonal (fun i => hA.eigenvalues i - β ^ 2) * star U := by
    have hdiag : Matrix.diagonal (fun i => hA.eigenvalues i - β ^ 2) =
        Matrix.diagonal hA.eigenvalues - (β ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [squeezingArg_def, hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, hU_mul, ← hspec]
  rw [hsq_eq, hU_unit.posSemidef_star_right_conjugate_iff, Matrix.posSemidef_diagonal_iff]
  simp [sub_nonneg]

/-- If `squeezingArg Sig₀ Sig₁ β` is positive semidefinite (for symmetric `Sig₁`), then `|β|` is
bounded above by the square root of every eigenvalue of `tildeSigma01 Sig₀ Sig₁`. -/
theorem abs_le_sqrt_eigenvalue_of_posSemidef_squeezingArg {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ}
    {β : ℝ} (hSig₁ : Sig₁.IsSymm) (hsq : (squeezingArg Sig₀ Sig₁ β).PosSemidef) (i : Fin d) :
    |β| ≤ Real.sqrt ((isHermitian_tildeSigma01 (Sig₀ := Sig₀) hSig₁).eigenvalues i) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt ((posSemidef_squeezingArg_iff_eigenvalues hSig₁).1 hsq i)

/-- **Minimum-eigenvalue bound for the quantum squeezing condition**: in positive dimension
`d ≥ 1`, for positive-semidefinite `Sig₁`, `squeezingArg Sig₀ Sig₁ β` is positive semidefinite if
and only if `|β| ≤ √(λ_min)`, where `λ_min` is the smallest eigenvalue of
`tildeSigma01 Sig₀ Sig₁`. -/
theorem abs_le_sqrt_min_eigenvalue_of_posSemidef_squeezingArg [NeZero d]
    {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ} {β : ℝ} (hSig₁ : Sig₁.PosSemidef) :
    (squeezingArg Sig₀ Sig₁ β).PosSemidef ↔
      |β| ≤ Real.sqrt (Finset.univ.inf' Finset.univ_nonempty
        (isHermitian_tildeSigma01 (Sig₀ := Sig₀)
          (Matrix.isHermitian_iff_isSymm.1 hSig₁.isHermitian)).eigenvalues) := by
  set hSymm : Sig₁.IsSymm := Matrix.isHermitian_iff_isSymm.1 hSig₁.isHermitian
  set hA := isHermitian_tildeSigma01 (Sig₀ := Sig₀) hSymm
  set lmin := Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues
  have hl_nonneg : 0 ≤ lmin := Finset.le_inf' Finset.univ_nonempty hA.eigenvalues fun i _ =>
    hA.posSemidef_iff_eigenvalues_nonneg.1 (posSemidef_tildeSigma01 hSig₁) i
  rw [posSemidef_squeezingArg_iff_eigenvalues hSymm]
  have hinf : (∀ i : Fin d, β ^ 2 ≤ hA.eigenvalues i) ↔ β ^ 2 ≤ lmin :=
    ⟨fun h => Finset.le_inf' Finset.univ_nonempty _ fun i _ => h i,
      fun h i => h.trans (Finset.inf'_le _ (Finset.mem_univ i))⟩
  rw [hinf]
  refine ⟨fun h => by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h, fun h => ?_⟩
  simpa [sq_abs, Real.sq_sqrt hl_nonneg] using pow_le_pow_left₀ (abs_nonneg β) h 2

/-- Corollary: when `squeezingArg Sig₀ Sig₁ β` is positive semidefinite (for positive-semidefinite
`Sig₁` and `d ≥ 1`), `β ≤ √(λ_min)`. -/
theorem le_sqrt_min_eigenvalue_of_posSemidef_squeezingArg [NeZero d]
    {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ} {β : ℝ} (hSig₁ : Sig₁.PosSemidef)
    (hsq : (squeezingArg Sig₀ Sig₁ β).PosSemidef) :
    β ≤ Real.sqrt (Finset.univ.inf' Finset.univ_nonempty
      (isHermitian_tildeSigma01 (Sig₀ := Sig₀)
        (Matrix.isHermitian_iff_isSymm.1 hSig₁.isHermitian)).eigenvalues) :=
  (le_abs_self β).trans ((abs_le_sqrt_min_eigenvalue_of_posSemidef_squeezingArg hSig₁).1 hsq)

/-- Quantum squeezing square-root matrix `G = (Sig₀^{1/2} Sig₁ Sig₀^{1/2} - β^2 I)^{1/2}`. -/
def squeezingMatrix (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  CFC.sqrt (squeezingArg Sig₀ Sig₁ β)
theorem squeezingMatrix_def (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β : ℝ) :
    squeezingMatrix Sig₀ Sig₁ β = CFC.sqrt (squeezingArg Sig₀ Sig₁ β) := by rfl
@[simp, grind =] theorem squeezingMatrix_zero (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) :
    squeezingMatrix Sig₀ Sig₁ 0 = CFC.sqrt (tildeSigma01 Sig₀ Sig₁) := by simp [squeezingMatrix]
/-- `squeezingMatrix Sig₀ Sig₁ β` is symmetric. -/
theorem isSymm_squeezingMatrix (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β : ℝ) :
    (squeezingMatrix Sig₀ Sig₁ β).IsSymm := isSymm_cfcSqrt (squeezingArg Sig₀ Sig₁ β)
/-- `squeezingMatrix Sig₀ Sig₁ β` is positive semidefinite. -/
theorem posSemidef_squeezingMatrix (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β : ℝ) :
    (squeezingMatrix Sig₀ Sig₁ β).PosSemidef := posSemidef_cfcSqrt (squeezingArg Sig₀ Sig₁ β)
/-- When `squeezingArg Sig₀ Sig₁ β ≥ 0`, `squeezingMatrix ^ 2 = tildeSigma01 - β^2 I`. -/
theorem squeezingMatrix_sq {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ} {β : ℝ}
    (hsq : (squeezingArg Sig₀ Sig₁ β).PosSemidef) :
    squeezingMatrix Sig₀ Sig₁ β * squeezingMatrix Sig₀ Sig₁ β =
      tildeSigma01 Sig₀ Sig₁ - (β ^ 2) • 1 :=
  CFC.sqrt_mul_sqrt_self (squeezingArg Sig₀ Sig₁ β) hsq.nonneg

/-- Helper identities for `S = CFC.sqrt Sig₀` and `S⁻¹` when `Sig₀` is positive definite. -/
theorem cfcSqrt_inv_identities {Sig₀ : Matrix (Fin d) (Fin d) ℝ} (hSig₀ : Sig₀.PosDef) :
    let S := CFC.sqrt Sig₀
    S * S = Sig₀ ∧ S * S⁻¹ = 1 ∧ S⁻¹ * S = 1 ∧ S⁻¹ * Sig₀ * S⁻¹ = 1 ∧
      S⁻¹ * S⁻¹ = Sig₀⁻¹ ∧ Sig₀ * Sig₀⁻¹ = 1 ∧ Sig₀⁻¹ * Sig₀ = 1 := by
  intro S
  have hSdet : IsUnit S.det := isUnit_iff_ne_zero.2 (posDef_cfcSqrt hSig₀).det_pos.ne'
  have hSig₀det : IsUnit Sig₀.det := isUnit_iff_ne_zero.2 hSig₀.det_pos.ne'
  have hSS : S * S = Sig₀ := CFC.sqrt_mul_sqrt_self Sig₀ hSig₀.posSemidef.nonneg
  have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hSdet
  have hSinvS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hSdet
  have hSandwich : S⁻¹ * Sig₀ * S⁻¹ = 1 := by
    nth_rewrite 1 [← hSS]; rw [← Matrix.mul_assoc, hSinvS, Matrix.one_mul, hSSinv]
  have hSinvSq : S⁻¹ * S⁻¹ = Sig₀⁻¹ := by
    symm; apply Matrix.inv_eq_right_inv
    nth_rewrite 1 [← hSS]
    rw [Matrix.mul_assoc S, ← Matrix.mul_assoc S S⁻¹, hSSinv, Matrix.one_mul, hSSinv]
  exact ⟨hSS, hSSinv, hSinvS, hSandwich, hSinvSq,
    Matrix.mul_nonsing_inv Sig₀ hSig₀det, Matrix.nonsing_inv_mul Sig₀ hSig₀det⟩

/-- Complex boundary transition matrix `Ω = Sig₀^{-1/2} G Sig₀^{-1/2} + i β Sig₀⁻¹`. -/
def omegaMatrix (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  toComplexMatrix ((CFC.sqrt Sig₀)⁻¹ * squeezingMatrix Sig₀ Sig₁ β * (CFC.sqrt Sig₀)⁻¹) +
    (β * Complex.I) • toComplexMatrix Sig₀⁻¹
theorem omegaMatrix_def (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β : ℝ) :
    omegaMatrix Sig₀ Sig₁ β =
      toComplexMatrix ((CFC.sqrt Sig₀)⁻¹ * squeezingMatrix Sig₀ Sig₁ β * (CFC.sqrt Sig₀)⁻¹) +
        (β * Complex.I) • toComplexMatrix Sig₀⁻¹ := by rfl

/-- **Boundary quadratic equation for `omegaMatrix`**: when `Sig₀` is positive definite and
`squeezingArg Sig₀ Sig₁ β` is positive semidefinite, `Ω * Sig₀ * Ω - 2 i β Ω = Sig₁`. -/
theorem omegaMatrix_boundary_eq {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ} {β : ℝ}
    (hSig₀ : Sig₀.PosDef) (hsq : (squeezingArg Sig₀ Sig₁ β).PosSemidef) :
    omegaMatrix Sig₀ Sig₁ β * toComplexMatrix Sig₀ * omegaMatrix Sig₀ Sig₁ β -
        ((2 * β : ℝ) * Complex.I) • omegaMatrix Sig₀ Sig₁ β = toComplexMatrix Sig₁ := by
  obtain ⟨_, hSSinv, hSinvS, hSandwich, hSinvSq, hSigR, hSigL⟩ := cfcSqrt_inv_identities hSig₀
  set S := CFC.sqrt Sig₀; set G := squeezingMatrix Sig₀ Sig₁ β; set R := S⁻¹ * G * S⁻¹
  have hRSigR : R * Sig₀ * R = Sig₁ - (β ^ 2) • Sig₀⁻¹ := by
    have h1 : R * Sig₀ * R = S⁻¹ * (G * G) * S⁻¹ := by
      calc R * Sig₀ * R = S⁻¹ * G * (S⁻¹ * Sig₀ * S⁻¹) * G * S⁻¹ := by
            simp only [R, Matrix.mul_assoc]
        _ = S⁻¹ * (G * G) * S⁻¹ := by rw [hSandwich, Matrix.mul_one, Matrix.mul_assoc S⁻¹ G G]
    rw [h1, squeezingMatrix_sq hsq, tildeSigma01, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one]
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc S⁻¹ S, hSinvS, Matrix.one_mul,
      ← Matrix.mul_assoc Sig₁, Matrix.mul_assoc Sig₁ S S⁻¹, hSSinv, Matrix.mul_one, hSinvSq]
  have hR1 : R * Sig₀ * Sig₀⁻¹ = R := by rw [Matrix.mul_assoc, hSigR, Matrix.mul_one]
  have hR2 : Sig₀⁻¹ * Sig₀ * R = R := by rw [hSigL, Matrix.one_mul]
  have hSigInv3 : Sig₀⁻¹ * Sig₀ * Sig₀⁻¹ = Sig₀⁻¹ := by rw [hSigL, Matrix.one_mul]
  rw [omegaMatrix]
  change (toComplexMatrix R + (β * Complex.I) • toComplexMatrix Sig₀⁻¹) * toComplexMatrix Sig₀ *
        (toComplexMatrix R + (β * Complex.I) • toComplexMatrix Sig₀⁻¹) -
      ((2 * β : ℝ) * Complex.I) • (toComplexMatrix R + (β * Complex.I) • toComplexMatrix Sig₀⁻¹) =
    toComplexMatrix Sig₁
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
    ← toComplexMatrix_mul, hRSigR, hR1, hR2, hSigInv3, toComplexMatrix_sub, toComplexMatrix_smul]
  ext i j; simp; ring_nf; rw [Complex.I_sq]; ring

/-- Benamou–Brenier optimal transport covariance evolution trajectory. -/
def benamouBrenierCovariance (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (CFC.sqrt Sig₀)⁻¹ *
    (((1 - t) • Sig₀ + t • CFC.sqrt (tildeSigma01 Sig₀ Sig₁)) ^ 2) * (CFC.sqrt Sig₀)⁻¹
theorem benamouBrenierCovariance_def (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    benamouBrenierCovariance Sig₀ Sig₁ t = (CFC.sqrt Sig₀)⁻¹ *
      (((1 - t) • Sig₀ + t • CFC.sqrt (tildeSigma01 Sig₀ Sig₁)) ^ 2) * (CFC.sqrt Sig₀)⁻¹ := by rfl

/-- Classical Schrödinger Bridge covariance evolution trajectory (Table 1 displayed form). -/
def classicalSBPCovariance (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (CFC.sqrt Sig₀)⁻¹ *
    (((1 - t) • Sig₀ + t • CFC.sqrt (tildeSigma01 Sig₀ Sig₁ + (β ^ 2) • 1)) ^ 2) *
    (CFC.sqrt Sig₀)⁻¹ - (t * β ^ 2) • Sig₀⁻¹
theorem classicalSBPCovariance_def (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) :
    classicalSBPCovariance Sig₀ Sig₁ β t = (CFC.sqrt Sig₀)⁻¹ *
      (((1 - t) • Sig₀ + t • CFC.sqrt (tildeSigma01 Sig₀ Sig₁ + (β ^ 2) • 1)) ^ 2) *
      (CFC.sqrt Sig₀)⁻¹ - (t * β ^ 2) • Sig₀⁻¹ := by rfl

/-- Displayed QSB covariance formula with linear remainder `+ (t * β ^ 2) • Sig₀⁻¹`. -/
def qsbDisplayedCovariance (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (CFC.sqrt Sig₀)⁻¹ * (((1 - t) • Sig₀ + t • squeezingMatrix Sig₀ Sig₁ β) ^ 2) *
    (CFC.sqrt Sig₀)⁻¹ + (t * β ^ 2) • Sig₀⁻¹
theorem qsbDisplayedCovariance_def (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) :
    qsbDisplayedCovariance Sig₀ Sig₁ β t = (CFC.sqrt Sig₀)⁻¹ *
      (((1 - t) • Sig₀ + t • squeezingMatrix Sig₀ Sig₁ β) ^ 2) * (CFC.sqrt Sig₀)⁻¹ +
      (t * β ^ 2) • Sig₀⁻¹ := by rfl

/-- Exact QSB covariance trajectory with quadratic remainder `+ (t ^ 2 * β ^ 2) • Sig₀⁻¹`. -/
def qsbExactCovariance (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (CFC.sqrt Sig₀)⁻¹ * (((1 - t) • Sig₀ + t • squeezingMatrix Sig₀ Sig₁ β) ^ 2) *
    (CFC.sqrt Sig₀)⁻¹ + (t ^ 2 * β ^ 2) • Sig₀⁻¹
theorem qsbExactCovariance_def (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) :
    qsbExactCovariance Sig₀ Sig₁ β t = (CFC.sqrt Sig₀)⁻¹ *
      (((1 - t) • Sig₀ + t • squeezingMatrix Sig₀ Sig₁ β) ^ 2) * (CFC.sqrt Sig₀)⁻¹ +
      (t ^ 2 * β ^ 2) • Sig₀⁻¹ := by rfl

/-- Difference between `qsbExactCovariance` and `qsbDisplayedCovariance`. -/
theorem qsbExactCovariance_sub_qsbDisplayedCovariance
    (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) :
    qsbExactCovariance Sig₀ Sig₁ β t - qsbDisplayedCovariance Sig₀ Sig₁ β t =
      ((t ^ 2 - t) * β ^ 2) • Sig₀⁻¹ := by
  rw [qsbExactCovariance, qsbDisplayedCovariance, add_sub_add_left_eq_sub, ← sub_smul]; ring_nf

/-- **Exact expansion of the complex Riccati sandwich formula**: for positive-definite `Sig₀` and
`M = (1 - t) • 1 + t • omegaMatrix Sig₀ Sig₁ β`,
`M * Sig₀ * M - 2 i β t M = toComplexMatrix (qsbExactCovariance Sig₀ Sig₁ β t)`. -/
theorem sigma_partial_app_expansion {Sig₀ : Matrix (Fin d) (Fin d) ℝ}
    (Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) (hSig₀ : Sig₀.PosDef) :
    let M := ((1 - t : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (t : ℂ) • omegaMatrix Sig₀ Sig₁ β
    M * toComplexMatrix Sig₀ * M - ((2 * β * t : ℝ) * Complex.I) • M =
      toComplexMatrix (qsbExactCovariance Sig₀ Sig₁ β t) := by
  intro M
  obtain ⟨_, _, _, hSandwich, _, hSigR, hSigL⟩ := cfcSqrt_inv_identities hSig₀
  set S := CFC.sqrt Sig₀; set G := squeezingMatrix Sig₀ Sig₁ β
  set B := (1 - t) • Sig₀ + t • G; set A := S⁻¹ * B * S⁻¹
  have hM : M = toComplexMatrix A + ((t * β : ℝ) * Complex.I) • toComplexMatrix Sig₀⁻¹ := by
    have hA : (1 - t) • (1 : Matrix (Fin d) (Fin d) ℝ) + t • (S⁻¹ * G * S⁻¹) = A := by
      rw [← hSandwich]
      simp only [A, B, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [← hA, toComplexMatrix_add, toComplexMatrix_smul, toComplexMatrix_smul, toComplexMatrix_one]
    ext i j; simp [M, omegaMatrix, G, S]; ring
  have hASigA : A * Sig₀ * A = S⁻¹ * (B ^ 2) * S⁻¹ := by
    calc A * Sig₀ * A = S⁻¹ * B * (S⁻¹ * Sig₀ * S⁻¹) * B * S⁻¹ := by simp only [A, Matrix.mul_assoc]
      _ = S⁻¹ * (B ^ 2) * S⁻¹ := by rw [hSandwich, Matrix.mul_one, sq, Matrix.mul_assoc S⁻¹ B B]
  have hA1 : A * Sig₀ * Sig₀⁻¹ = A := by rw [Matrix.mul_assoc, hSigR, Matrix.mul_one]
  have hA2 : Sig₀⁻¹ * Sig₀ * A = A := by rw [hSigL, Matrix.one_mul]
  have hSigInv3 : Sig₀⁻¹ * Sig₀ * Sig₀⁻¹ = Sig₀⁻¹ := by rw [hSigL, Matrix.one_mul]
  rw [hM]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
    ← toComplexMatrix_mul, hASigA, hA1, hA2, hSigInv3, qsbExactCovariance, toComplexMatrix_add,
    toComplexMatrix_smul]
  ext i j; simp [B, G, S]; ring_nf; rw [Complex.I_sq]; ring

@[simp] theorem qsbExactCovariance_zero {Sig₀ : Matrix (Fin d) (Fin d) ℝ}
    (Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β : ℝ) (hSig₀ : Sig₀.PosDef) :
    qsbExactCovariance Sig₀ Sig₁ β 0 = Sig₀ := by
  obtain ⟨hSS, hSSinv, hSinvS, _, _, _, _⟩ := cfcSqrt_inv_identities hSig₀
  set S := CFC.sqrt Sig₀
  have h0 : qsbExactCovariance Sig₀ Sig₁ β 0 = S⁻¹ * (Sig₀ * Sig₀) * S⁻¹ := by
    simp [qsbExactCovariance, S, sq]
  rw [h0, ← hSS]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc S⁻¹ S, hSinvS, Matrix.one_mul, ← Matrix.mul_assoc S S, hSSinv,
    Matrix.mul_one]
@[simp] theorem qsbExactCovariance_one {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ} {β : ℝ}
    (hSig₀ : Sig₀.PosDef) (hsq : (squeezingArg Sig₀ Sig₁ β).PosSemidef) :
    qsbExactCovariance Sig₀ Sig₁ β 1 = Sig₁ := by
  obtain ⟨_, hSSinv, hSinvS, _, hSinvSq, _, _⟩ := cfcSqrt_inv_identities hSig₀
  set S := CFC.sqrt Sig₀
  simp only [qsbExactCovariance, sub_self, zero_smul, one_smul, zero_add, one_pow, one_mul]
  rw [sq (squeezingMatrix Sig₀ Sig₁ β), squeezingMatrix_sq hsq, tildeSigma01, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc S⁻¹ S, hSinvS, Matrix.one_mul, ← Matrix.mul_assoc Sig₁,
    Matrix.mul_assoc Sig₁ S S⁻¹, hSSinv, Matrix.mul_one, hSinvSq, sub_add_cancel]
@[simp] theorem qsbDisplayedCovariance_zero {Sig₀ : Matrix (Fin d) (Fin d) ℝ}
    (Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β : ℝ) (hSig₀ : Sig₀.PosDef) :
    qsbDisplayedCovariance Sig₀ Sig₁ β 0 = Sig₀ := by
  have h := qsbExactCovariance_sub_qsbDisplayedCovariance Sig₀ Sig₁ β 0
  simp [qsbExactCovariance_zero Sig₁ β hSig₀, sub_eq_zero] at h; exact h.symm
@[simp] theorem qsbDisplayedCovariance_one {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ} {β : ℝ}
    (hSig₀ : Sig₀.PosDef) (hsq : (squeezingArg Sig₀ Sig₁ β).PosSemidef) :
    qsbDisplayedCovariance Sig₀ Sig₁ β 1 = Sig₁ := by
  have h := qsbExactCovariance_sub_qsbDisplayedCovariance Sig₀ Sig₁ β 1
  simp [qsbExactCovariance_one hSig₀ hsq, sub_eq_zero] at h; exact h.symm
@[simp, grind =] theorem qsbExactCovariance_beta_zero (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) : qsbExactCovariance Sig₀ Sig₁ 0 t = benamouBrenierCovariance Sig₀ Sig₁ t := by
  simp [qsbExactCovariance, benamouBrenierCovariance]
@[simp, grind =] theorem qsbDisplayedCovariance_beta_zero (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) : qsbDisplayedCovariance Sig₀ Sig₁ 0 t = benamouBrenierCovariance Sig₀ Sig₁ t := by
  simp [qsbDisplayedCovariance, benamouBrenierCovariance]
@[simp, grind =] theorem classicalSBPCovariance_beta_zero (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) : classicalSBPCovariance Sig₀ Sig₁ 0 t = benamouBrenierCovariance Sig₀ Sig₁ t := by
  simp [classicalSBPCovariance, benamouBrenierCovariance]
@[simp] theorem benamouBrenierCovariance_zero {Sig₀ : Matrix (Fin d) (Fin d) ℝ}
    (Sig₁ : Matrix (Fin d) (Fin d) ℝ) (hSig₀ : Sig₀.PosDef) :
    benamouBrenierCovariance Sig₀ Sig₁ 0 = Sig₀ := by
  rw [← qsbExactCovariance_beta_zero, qsbExactCovariance_zero Sig₁ 0 hSig₀]
@[simp] theorem benamouBrenierCovariance_one {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ}
    (hSig₀ : Sig₀.PosDef) (hSig₁ : Sig₁.PosSemidef) :
    benamouBrenierCovariance Sig₀ Sig₁ 1 = Sig₁ := by
  rw [← qsbExactCovariance_beta_zero]
  exact qsbExactCovariance_one hSig₀ (by simpa using posSemidef_tildeSigma01 hSig₁)

/-- `qsbExactCovariance Sig₀ Sig₁ β t` is symmetric whenever `Sig₀` is positive definite. -/
theorem isSymm_qsbExactCovariance {Sig₀ : Matrix (Fin d) (Fin d) ℝ}
    (Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) (hSig₀ : Sig₀.PosDef) :
    (qsbExactCovariance Sig₀ Sig₁ β t).IsSymm := by
  have hSig₀Symm : Sig₀.IsSymm := Matrix.isHermitian_iff_isSymm.1 hSig₀.isHermitian
  have hSinvSymm : ((CFC.sqrt Sig₀)⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (isSymm_cfcSqrt Sig₀).eq]
  have hBSymm : ((1 - t) • Sig₀ + t • squeezingMatrix Sig₀ Sig₁ β).IsSymm :=
    (hSig₀Symm.smul (1 - t)).add ((isSymm_squeezingMatrix Sig₀ Sig₁ β).smul t)
  have hTerm1 : ((CFC.sqrt Sig₀)⁻¹ *
      (((1 - t) • Sig₀ + t • squeezingMatrix Sig₀ Sig₁ β) ^ 2) * (CFC.sqrt Sig₀)⁻¹).IsSymm := by
    simp only [Matrix.IsSymm, Matrix.transpose_mul, hSinvSymm.eq, sq, hBSymm.eq, Matrix.mul_assoc]
  exact hTerm1.add ((by rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hSig₀Symm.eq] :
    (Sig₀⁻¹).IsSymm).smul (t ^ 2 * β ^ 2))

/-- `qsbDisplayedCovariance Sig₀ Sig₁ β t` is symmetric whenever `Sig₀` is positive definite. -/
theorem isSymm_qsbDisplayedCovariance {Sig₀ : Matrix (Fin d) (Fin d) ℝ}
    (Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) (hSig₀ : Sig₀.PosDef) :
    (qsbDisplayedCovariance Sig₀ Sig₁ β t).IsSymm := by
  have hSig₀invSymm : (Sig₀⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv,
      (Matrix.isHermitian_iff_isSymm.1 hSig₀.isHermitian).eq]
  rw [show qsbDisplayedCovariance Sig₀ Sig₁ β t =
    qsbExactCovariance Sig₀ Sig₁ β t - ((t ^ 2 - t) * β ^ 2) • Sig₀⁻¹ by
      rw [← qsbExactCovariance_sub_qsbDisplayedCovariance, sub_sub_cancel]]
  exact (isSymm_qsbExactCovariance Sig₁ β t hSig₀).sub (hSig₀invSymm.smul ((t ^ 2 - t) * β ^ 2))

private theorem posDef_qsbCore {Sig₀ : Matrix (Fin d) (Fin d) ℝ}
    (Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β : ℝ) {t : ℝ}
    (hSig₀ : Sig₀.PosDef) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ((CFC.sqrt Sig₀)⁻¹ * (((1 - t) • Sig₀ + t • squeezingMatrix Sig₀ Sig₁ β) ^ 2) *
      (CFC.sqrt Sig₀)⁻¹).PosDef := by
  set B := (1 - t) • Sig₀ + t • squeezingMatrix Sig₀ Sig₁ β
  have hB : B.PosDef := (hSig₀.smul (sub_pos.2 ht1)).add_posSemidef
    ((posSemidef_squeezingMatrix Sig₀ Sig₁ β).smul ht0)
  have hB2 : (B ^ 2).PosDef := by
    rw [show B ^ 2 = star B * 1 * B by
      rw [sq, Matrix.star_eq_conjTranspose, hB.isHermitian.eq, Matrix.mul_one]]
    exact hB.isUnit.posDef_star_left_conjugate_iff.2 Matrix.PosDef.one
  set Sinv := (CFC.sqrt Sig₀)⁻¹; have hSinv : Sinv.PosDef := (posDef_cfcSqrt hSig₀).inv
  rw [show Sinv * (B ^ 2) * Sinv = star Sinv * (B ^ 2) * Sinv by
    rw [Matrix.star_eq_conjTranspose, hSinv.isHermitian.eq]]
  exact hSinv.isUnit.posDef_star_left_conjugate_iff.2 hB2

/-- For positive-definite endpoints `Sig₀, Sig₁` and `squeezingArg Sig₀ Sig₁ β ≥ 0`,
`qsbExactCovariance Sig₀ Sig₁ β t` is positive definite for every `t ∈ [0, 1]`. -/
theorem posDef_qsbExactCovariance {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ} {β t : ℝ}
    (hSig₀ : Sig₀.PosDef) (hSig₁ : Sig₁.PosDef) (hsq : (squeezingArg Sig₀ Sig₁ β).PosSemidef)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : (qsbExactCovariance Sig₀ Sig₁ β t).PosDef := by
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
  · simpa [qsbExactCovariance_one hSig₀ hsq] using hSig₁
  · exact (posDef_qsbCore Sig₁ β hSig₀ ht.1 ht_lt).add_posSemidef
      (hSig₀.inv.posSemidef.smul (by positivity))

/-- For positive-definite endpoints `Sig₀, Sig₁` and `squeezingArg Sig₀ Sig₁ β ≥ 0`,
`qsbDisplayedCovariance Sig₀ Sig₁ β t` is positive definite for every `t ∈ [0, 1]`. -/
theorem posDef_qsbDisplayedCovariance {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ} {β t : ℝ}
    (hSig₀ : Sig₀.PosDef) (hSig₁ : Sig₁.PosDef) (hsq : (squeezingArg Sig₀ Sig₁ β).PosSemidef)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : (qsbDisplayedCovariance Sig₀ Sig₁ β t).PosDef := by
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
  · simpa [qsbDisplayedCovariance_one hSig₀ hsq] using hSig₁
  · exact (posDef_qsbCore Sig₁ β hSig₀ ht.1 ht_lt).add_posSemidef
      (hSig₀.inv.posSemidef.smul (mul_nonneg ht.1 (sq_nonneg β)))

end Papers.arxiv_2509_25980

