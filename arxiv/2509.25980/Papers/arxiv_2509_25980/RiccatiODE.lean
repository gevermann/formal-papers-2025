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

public import Papers.arxiv_2509_25980.MatrixRiccati

/-!
# Exact Matrix Riccati ODE Solutions and Covariance Benchmark for the Quantum Schrödinger Bridge

This module formalizes under standard Lean axioms the exact real matrix-ODE verification of the
Gaussian Quantum Schrödinger Bridge Problem (QSBP) from Bordyuh, Clevert, and Bertolini,
*Exact Solutions to the Quantum Schrödinger Bridge Problem* (`arXiv:2509.25980v1`), together with
the benchmark evaluation and counterexample refuting the linear-in-$t$ displayed covariance formula.

## Main declarations

* `qsbTransportRate`, `qsbTransportFactor`, `qsbRiccatiNumerator`, `qsbPhaseMatrix`,
  `qsbExactCovarianceDeriv`, `qsbPhaseMatrixDeriv`, `qsbRotationMatrix`: exact transport factor,
  Riccati numerator, phase matrix $C(t)$, rotational skew-symmetric matrix $\Psi(t)$, and their
  analytical time derivatives.
* `qsbExactCovariance_eq_transportFactor`, `qsbExactCovariance_mul_qsbRiccatiNumerator`,
  `qsbRiccatiNumerator_riccati_identity`, `isSymm_qsbPhaseMatrix`,
  `qsbExactCovarianceDeriv_eq_symm_continuity`, `qsbRotationMatrix_eq_commutator`,
  `transpose_qsbRotationMatrix`, `qsbPhaseMatrix_eq_phaseQuadraticMatrix`,
  `qsbPhaseMatrix_satisfies_quantumRiccati`: algebraic verification that `(qsbExactCovariance,
  qsbPhaseMatrix, qsbRotationMatrix)` satisfies the symmetric continuity equation, skew-symmetric
  commutator relation, and Quantum Riccati Equation.
* `hasDerivAt_qsbTransportFactor`, `hasDerivAt_qsbExactCovariance`,
  `hasDerivAt_qsbRiccatiNumerator`, `hasDerivAt_matrix_inv`, `hasDerivAt_qsbPhaseMatrix`:
  Fréchet/time derivative proofs for the exact covariance and phase matrix trajectories.
* `squeezingArg_one_two_one`, `squeezingMatrix_one_two_one`, `qsbExactCovariance_one_two_one`,
  `qsbDisplayedCovariance_one_two_one`, `qsbDisplayedCovariance_not_satisfies_quantumRiccati`:
  benchmark evaluation on $(\Sigma_0, \Sigma_1, \beta) = (I, 2I, 1)$ and proof that the displayed
  formula `qsbDisplayedCovariance` cannot solve the coupled continuity and Quantum Riccati ODEs.

## Source correspondence

* `main_text_arxiv.tex`, Section 3 (`\label{s:theorem}`, Table 1
  `\label{table:combined_lagrangians}`, Theorem 4 `\label{eq:gauss_solution}`, lines 322–412) and
  Appendix B (`\label{app:proof_thorem}`, lines 872–982, `\label{eq:velocity_gaussian}`–
  `\label{eq:sigma_partial_app}`).

## Formalization notes

* Theorem 4, Table 1,
  Theorem 7, and `\label{eq:sigma_partial_app}` display linear $+ t \beta^2 \Sigma_0^{-1}$
  (`qsbDisplayedCovariance`) instead of quadratic $+ t^2 \beta^2 \Sigma_0^{-1}$
  (`qsbExactCovariance`). `qsbDisplayedCovariance_not_satisfies_quantumRiccati` refutes the
  displayed linear-$t$ formula on $(\Sigma_0, \Sigma_1, \beta) = (I, 2I, 1)$ in every dimension
  $d \ge 1$, while `qsbPhaseMatrix_satisfies_quantumRiccati` and `hasDerivAt_qsbPhaseMatrix` verify
  that the repaired quadratic-$t^2$ trajectory `qsbExactCovariance` solves the full ODE system.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_25980

open Matrix
open scoped MatrixOrder Matrix.Norms.Operator Topology

variable {d : ℕ}

/-! ### Exact Solution of the Quantum Riccati and Continuity Matrix ODEs -/

/-- Transport rate matrix `D = Sig₀^{-1/2} (G - Sig₀) Sig₀^{-1/2}`. -/
def qsbTransportRate (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (CFC.sqrt Sig₀)⁻¹ * (squeezingMatrix Sig₀ Sig₁ β - Sig₀) * (CFC.sqrt Sig₀)⁻¹

theorem qsbTransportRate_def (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β : ℝ) :
    qsbTransportRate Sig₀ Sig₁ β =
      (CFC.sqrt Sig₀)⁻¹ * (squeezingMatrix Sig₀ Sig₁ β - Sig₀) * (CFC.sqrt Sig₀)⁻¹ := by rfl

/-- Affine transport factor `A(t) = 1 + t • qsbTransportRate Sig₀ Sig₁ β`. -/
def qsbTransportFactor (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  1 + t • qsbTransportRate Sig₀ Sig₁ β

theorem qsbTransportFactor_def (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) :
    qsbTransportFactor Sig₀ Sig₁ β t = 1 + t • qsbTransportRate Sig₀ Sig₁ β := by rfl

@[simp, grind =]
theorem qsbTransportFactor_zero (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β : ℝ) :
    qsbTransportFactor Sig₀ Sig₁ β 0 = 1 := by simp [qsbTransportFactor_def]

/-- When `Sig₀` is symmetric, `qsbTransportRate Sig₀ Sig₁ β` is symmetric. -/
theorem isSymm_qsbTransportRate {Sig₀ : Matrix (Fin d) (Fin d) ℝ}
    (Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β : ℝ) (hSig₀ : Sig₀.IsSymm) :
    (qsbTransportRate Sig₀ Sig₁ β).IsSymm := by
  have hSinv : ((CFC.sqrt Sig₀)⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (isSymm_cfcSqrt Sig₀).eq]
  have hMid : (squeezingMatrix Sig₀ Sig₁ β - Sig₀).IsSymm :=
    (isSymm_squeezingMatrix Sig₀ Sig₁ β).sub hSig₀
  rw [qsbTransportRate_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    hSinv.eq, hMid.eq, Matrix.mul_assoc]

/-- When `Sig₀` is symmetric, `qsbTransportFactor Sig₀ Sig₁ β t` is symmetric. -/
theorem isSymm_qsbTransportFactor {Sig₀ : Matrix (Fin d) (Fin d) ℝ}
    (Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) (hSig₀ : Sig₀.IsSymm) :
    (qsbTransportFactor Sig₀ Sig₁ β t).IsSymm := by
  rw [qsbTransportFactor_def]
  exact Matrix.isSymm_one.add ((isSymm_qsbTransportRate Sig₁ β hSig₀).smul t)

/-- `qsbTransportRate Sig₀ Sig₁ β` commutes with `qsbTransportFactor Sig₀ Sig₁ β t`. -/
theorem qsbTransportRate_mul_qsbTransportFactor
    (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) :
    qsbTransportRate Sig₀ Sig₁ β * qsbTransportFactor Sig₀ Sig₁ β t =
      qsbTransportFactor Sig₀ Sig₁ β t * qsbTransportRate Sig₀ Sig₁ β := by
  simp [qsbTransportFactor_def, Matrix.mul_add, Matrix.add_mul]

/-- Decomposition `qsbTransportFactor Sig₀ Sig₁ β t - t • qsbTransportRate Sig₀ Sig₁ β = 1`. -/
@[simp]
theorem qsbTransportFactor_sub_smul_qsbTransportRate
    (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) :
    qsbTransportFactor Sig₀ Sig₁ β t - t • qsbTransportRate Sig₀ Sig₁ β = 1 := by
  rw [qsbTransportFactor_def]
  exact add_sub_cancel_right 1 (t • qsbTransportRate Sig₀ Sig₁ β)

/-- For positive-definite `Sig₀`, `qsbExactCovariance` factors in terms of
`qsbTransportFactor`. -/
theorem qsbExactCovariance_eq_transportFactor {Sig₀ : Matrix (Fin d) (Fin d) ℝ}
    (Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) (hSig₀ : Sig₀.PosDef) :
    qsbExactCovariance Sig₀ Sig₁ β t =
      qsbTransportFactor Sig₀ Sig₁ β t * Sig₀ * qsbTransportFactor Sig₀ Sig₁ β t +
        (t ^ 2 * β ^ 2) • Sig₀⁻¹ := by
  obtain ⟨_, _, _, hSandwich, _, _, _⟩ := cfcSqrt_inv_identities hSig₀
  set S := CFC.sqrt Sig₀
  set G := squeezingMatrix Sig₀ Sig₁ β
  have hA : qsbTransportFactor Sig₀ Sig₁ β t = S⁻¹ * ((1 - t) • Sig₀ + t • G) * S⁻¹ := by
    calc
      qsbTransportFactor Sig₀ Sig₁ β t = (S⁻¹ * Sig₀ * S⁻¹) + t • (S⁻¹ * (G - Sig₀) * S⁻¹) := by
        rw [qsbTransportFactor_def, qsbTransportRate_def, hSandwich]
      _ = S⁻¹ * (Sig₀ + t • (G - Sig₀)) * S⁻¹ := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = S⁻¹ * ((1 - t) • Sig₀ + t • G) * S⁻¹ := by congr 2; ext i j; simp; ring
  rw [qsbExactCovariance_def, hA]; congr 1
  calc
    S⁻¹ * (((1 - t) • Sig₀ + t • G) ^ 2) * S⁻¹ =
        S⁻¹ * ((1 - t) • Sig₀ + t • G) * (S⁻¹ * Sig₀ * S⁻¹) *
          ((1 - t) • Sig₀ + t • G) * S⁻¹ := by
      rw [hSandwich, Matrix.mul_one, sq]; simp only [Matrix.mul_assoc]
    _ = (S⁻¹ * ((1 - t) • Sig₀ + t • G) * S⁻¹) * Sig₀ *
          (S⁻¹ * ((1 - t) • Sig₀ + t • G) * S⁻¹) := by simp only [Matrix.mul_assoc]

/-- Riccati numerator matrix
`N(t) = 2 • (qsbTransportRate * Sig₀ * qsbTransportFactor(t) + (β ^ 2 * t) • Sig₀⁻¹)`. -/
def qsbRiccatiNumerator (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (2 : ℝ) •
    (qsbTransportRate Sig₀ Sig₁ β * Sig₀ * qsbTransportFactor Sig₀ Sig₁ β t + (β ^ 2 * t) • Sig₀⁻¹)

theorem qsbRiccatiNumerator_def (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) :
    qsbRiccatiNumerator Sig₀ Sig₁ β t =
      (2 : ℝ) • (qsbTransportRate Sig₀ Sig₁ β * Sig₀ * qsbTransportFactor Sig₀ Sig₁ β t +
        (β ^ 2 * t) • Sig₀⁻¹) := by rfl

/-- Transpose of `qsbRiccatiNumerator` when `Sig₀` is symmetric. -/
theorem transpose_qsbRiccatiNumerator {Sig₀ : Matrix (Fin d) (Fin d) ℝ}
    (Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) (hSig₀ : Sig₀.IsSymm) :
    (qsbRiccatiNumerator Sig₀ Sig₁ β t)ᵀ =
      (2 : ℝ) • (qsbTransportFactor Sig₀ Sig₁ β t * Sig₀ * qsbTransportRate Sig₀ Sig₁ β +
        (β ^ 2 * t) • Sig₀⁻¹) := by
  have hD := isSymm_qsbTransportRate Sig₁ β hSig₀
  have hA := isSymm_qsbTransportFactor Sig₁ β t hSig₀
  have hSig₀inv : (Sig₀⁻¹).IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hSig₀.eq]
  rw [qsbRiccatiNumerator_def, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_smul, hD.eq, hA.eq, hSig₀.eq, hSig₀inv.eq,
    Matrix.mul_assoc]

/-- Phase quadratic matrix trajectory `C(t) = N(t) * Sig(t)⁻¹`. -/
def qsbPhaseMatrix (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  qsbRiccatiNumerator Sig₀ Sig₁ β t * (qsbExactCovariance Sig₀ Sig₁ β t)⁻¹

theorem qsbPhaseMatrix_def (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) :
    qsbPhaseMatrix Sig₀ Sig₁ β t =
      qsbRiccatiNumerator Sig₀ Sig₁ β t * (qsbExactCovariance Sig₀ Sig₁ β t)⁻¹ := by rfl

/-- Time derivative `dotSig(t) = (1 / 2) • (N(t) + N(t)ᵀ)` of `qsbExactCovariance`. -/
def qsbExactCovarianceDeriv (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (1 / 2 : ℝ) • (qsbRiccatiNumerator Sig₀ Sig₁ β t + (qsbRiccatiNumerator Sig₀ Sig₁ β t)ᵀ)

theorem qsbExactCovarianceDeriv_def (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) :
    qsbExactCovarianceDeriv Sig₀ Sig₁ β t =
      (1 / 2 : ℝ) • (qsbRiccatiNumerator Sig₀ Sig₁ β t + (qsbRiccatiNumerator Sig₀ Sig₁ β t)ᵀ) := by
  rfl

/-- `qsbExactCovarianceDeriv` is always symmetric. -/
theorem isSymm_qsbExactCovarianceDeriv (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) :
    (qsbExactCovarianceDeriv Sig₀ Sig₁ β t).IsSymm := by
  rw [qsbExactCovarianceDeriv_def, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_transpose, add_comm]

/-- Time derivative `dotC(t)` of the phase quadratic matrix `qsbPhaseMatrix`. -/
def qsbPhaseMatrixDeriv (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (2 : ℝ) •
      (qsbTransportRate Sig₀ Sig₁ β * Sig₀ * qsbTransportRate Sig₀ Sig₁ β + (β ^ 2) • Sig₀⁻¹) *
      (qsbExactCovariance Sig₀ Sig₁ β t)⁻¹ -
    qsbPhaseMatrix Sig₀ Sig₁ β t * qsbExactCovarianceDeriv Sig₀ Sig₁ β t *
      (qsbExactCovariance Sig₀ Sig₁ β t)⁻¹

theorem qsbPhaseMatrixDeriv_def (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) :
    qsbPhaseMatrixDeriv Sig₀ Sig₁ β t =
      (2 : ℝ) • (qsbTransportRate Sig₀ Sig₁ β * Sig₀ * qsbTransportRate Sig₀ Sig₁ β +
          (β ^ 2) • Sig₀⁻¹) * (qsbExactCovariance Sig₀ Sig₁ β t)⁻¹ -
        qsbPhaseMatrix Sig₀ Sig₁ β t * qsbExactCovarianceDeriv Sig₀ Sig₁ β t *
          (qsbExactCovariance Sig₀ Sig₁ β t)⁻¹ := by rfl

/-- Rotational skew-symmetric matrix `Ψ(t) = Sig(t)⁻¹ * (dotSig(t) * Sig(t)⁻¹ - C(t))`. -/
def qsbRotationMatrix (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (qsbExactCovariance Sig₀ Sig₁ β t)⁻¹ *
    (qsbExactCovarianceDeriv Sig₀ Sig₁ β t * (qsbExactCovariance Sig₀ Sig₁ β t)⁻¹ -
      qsbPhaseMatrix Sig₀ Sig₁ β t)

theorem qsbRotationMatrix_def (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) :
    qsbRotationMatrix Sig₀ Sig₁ β t =
      (qsbExactCovariance Sig₀ Sig₁ β t)⁻¹ *
        (qsbExactCovarianceDeriv Sig₀ Sig₁ β t * (qsbExactCovariance Sig₀ Sig₁ β t)⁻¹ -
          qsbPhaseMatrix Sig₀ Sig₁ β t) := by rfl

/-- **First polynomial matrix identity**:
`qsbExactCovariance(t) * qsbRiccatiNumerator(t) = qsbRiccatiNumerator(t)ᵀ * qsbExactCovariance(t)`.
This identity underpins the symmetry of `qsbPhaseMatrix`. -/
theorem qsbExactCovariance_mul_qsbRiccatiNumerator {Sig₀ : Matrix (Fin d) (Fin d) ℝ}
    (Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) (hSig₀ : Sig₀.PosDef) :
    qsbExactCovariance Sig₀ Sig₁ β t * qsbRiccatiNumerator Sig₀ Sig₁ β t =
      (qsbRiccatiNumerator Sig₀ Sig₁ β t)ᵀ * qsbExactCovariance Sig₀ Sig₁ β t := by
  have hSig₀Symm : Sig₀.IsSymm := by simpa [Matrix.isHermitian_iff_isSymm] using hSig₀.isHermitian
  obtain ⟨_, _, _, _, _, hSigR, hSigL⟩ := cfcSqrt_inv_identities hSig₀
  rw [qsbExactCovariance_eq_transportFactor Sig₁ β t hSig₀,
    transpose_qsbRiccatiNumerator Sig₁ β t hSig₀Symm, qsbRiccatiNumerator_def]
  set D := qsbTransportRate Sig₀ Sig₁ β
  set A := qsbTransportFactor Sig₀ Sig₁ β t
  have hDA : D * A = A * D := qsbTransportRate_mul_qsbTransportFactor Sig₀ Sig₁ β t
  have hA_def : A = 1 + t • D := rfl
  have hTerm1 : (A * Sig₀ * A) * (D * Sig₀ * A) = (A * Sig₀ * D) * (A * Sig₀ * A) := by
    calc
      (A * Sig₀ * A) * (D * Sig₀ * A) = A * Sig₀ * (A * D) * Sig₀ * A := by
        simp only [Matrix.mul_assoc]
      _ = A * Sig₀ * (D * A) * Sig₀ * A := by rw [← hDA]
      _ = (A * Sig₀ * D) * (A * Sig₀ * A) := by simp only [Matrix.mul_assoc]
  have hL_cross : A * Sig₀ * A * Sig₀⁻¹ = A + t • (A * Sig₀ * D * Sig₀⁻¹) := by
    calc
      A * Sig₀ * A * Sig₀⁻¹ = A * Sig₀ * (1 + t • D) * Sig₀⁻¹ := by nth_rewrite 2 [hA_def]; rfl
      _ = A * (Sig₀ * Sig₀⁻¹) + t • (A * Sig₀ * D * Sig₀⁻¹) := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
        simp only [Matrix.mul_assoc]
      _ = A + t • (A * Sig₀ * D * Sig₀⁻¹) := by rw [hSigR, Matrix.mul_one]
  have hR_cross : Sig₀⁻¹ * (A * Sig₀ * A) = A + t • (Sig₀⁻¹ * (D * Sig₀ * A)) := by
    calc
      Sig₀⁻¹ * (A * Sig₀ * A) = Sig₀⁻¹ * ((1 + t • D) * Sig₀ * A) := by nth_rewrite 1 [hA_def]; rfl
      _ = (Sig₀⁻¹ * Sig₀) * A + t • (Sig₀⁻¹ * (D * Sig₀ * A)) := by
        rw [Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.smul_mul,
          Matrix.mul_add, Matrix.mul_smul]
        simp only [Matrix.mul_assoc]
      _ = A + t • (Sig₀⁻¹ * (D * Sig₀ * A)) := by rw [hSigL, Matrix.one_mul]
  rw [Matrix.mul_smul, Matrix.smul_mul]; congr 1
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
    hTerm1, hL_cross, hR_cross, smul_add, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_assoc, smul_eq_mul]
  ring

/-- **Second polynomial matrix identity (Quantum Riccati numerator identity)**:
`2 • (D * Sig₀ * D + β^2 • Sig₀⁻¹) * Sig(t) - (1 / 2) • N(t)^2 = (2 * β^2) • 1`. -/
theorem qsbRiccatiNumerator_riccati_identity {Sig₀ : Matrix (Fin d) (Fin d) ℝ}
    (Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) (hSig₀ : Sig₀.PosDef) :
    (2 : ℝ) •
        (qsbTransportRate Sig₀ Sig₁ β * Sig₀ * qsbTransportRate Sig₀ Sig₁ β + (β ^ 2) • Sig₀⁻¹) *
        qsbExactCovariance Sig₀ Sig₁ β t -
      (1 / 2 : ℝ) • (qsbRiccatiNumerator Sig₀ Sig₁ β t ^ 2) =
      (2 * β ^ 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  obtain ⟨_, _, _, _, _, hSigR, hSigL⟩ := cfcSqrt_inv_identities hSig₀
  rw [qsbExactCovariance_eq_transportFactor Sig₁ β t hSig₀, qsbRiccatiNumerator_def]
  set D := qsbTransportRate Sig₀ Sig₁ β
  set A := qsbTransportFactor Sig₀ Sig₁ β t
  have hDA : D * A = A * D := qsbTransportRate_mul_qsbTransportFactor Sig₀ Sig₁ β t
  have hA_def : A = 1 + t • D := rfl
  have hLead : (D * Sig₀ * D) * (A * Sig₀ * A) = (D * Sig₀ * A) * (D * Sig₀ * A) := by
    calc
      (D * Sig₀ * D) * (A * Sig₀ * A) = D * Sig₀ * (D * A) * Sig₀ * A := by
        simp only [Matrix.mul_assoc]
      _ = D * Sig₀ * (A * D) * Sig₀ * A := by rw [hDA]
      _ = (D * Sig₀ * A) * (D * Sig₀ * A) := by simp only [Matrix.mul_assoc]
  have hCross1 : D * Sig₀ * A * Sig₀⁻¹ = D + t • (D * Sig₀ * D * Sig₀⁻¹) := by
    calc
      D * Sig₀ * A * Sig₀⁻¹ = D * Sig₀ * (1 + t • D) * Sig₀⁻¹ := by rw [hA_def]
      _ = D * (Sig₀ * Sig₀⁻¹) + t • (D * Sig₀ * D * Sig₀⁻¹) := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
        simp only [Matrix.mul_assoc]
      _ = D + t • (D * Sig₀ * D * Sig₀⁻¹) := by rw [hSigR, Matrix.mul_one]
  have hCross2 : Sig₀⁻¹ * (A * Sig₀ * A) = 1 + t • D + t • (Sig₀⁻¹ * (D * Sig₀ * A)) := by
    calc
      Sig₀⁻¹ * (A * Sig₀ * A) = Sig₀⁻¹ * ((1 + t • D) * Sig₀ * A) := by nth_rewrite 1 [hA_def]; rfl
      _ = (Sig₀⁻¹ * Sig₀) * A + t • (Sig₀⁻¹ * (D * Sig₀ * A)) := by
        rw [Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.smul_mul,
          Matrix.mul_add, Matrix.mul_smul]
        simp only [Matrix.mul_assoc]
      _ = 1 + t • D + t • (Sig₀⁻¹ * (D * Sig₀ * A)) := by rw [hSigL, Matrix.one_mul, ← hA_def]
  simp only [sq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
    hLead, hCross1, hCross2, smul_add, smul_smul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_assoc, smul_eq_mul]
  ring

/-- Whenever `Sig₀` and `qsbExactCovariance Sig₀ Sig₁ β t` are positive definite, the phase
quadratic matrix `qsbPhaseMatrix Sig₀ Sig₁ β t` is symmetric. -/
theorem isSymm_qsbPhaseMatrix {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ} {β t : ℝ}
    (hSig₀ : Sig₀.PosDef) (hSigt : (qsbExactCovariance Sig₀ Sig₁ β t).PosDef) :
    (qsbPhaseMatrix Sig₀ Sig₁ β t).IsSymm := by
  set Sig := qsbExactCovariance Sig₀ Sig₁ β t
  set N := qsbRiccatiNumerator Sig₀ Sig₁ β t
  have hSigdet : IsUnit Sig.det := isUnit_iff_ne_zero.2 hSigt.det_pos.ne'
  have hSigSymm : Sig.IsSymm := isSymm_qsbExactCovariance Sig₁ β t hSig₀
  have hSiginvSymm : (Sig⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hSigSymm.eq]
  have hcomm : Sig * N = Nᵀ * Sig := qsbExactCovariance_mul_qsbRiccatiNumerator Sig₁ β t hSig₀
  rw [Matrix.IsSymm, qsbPhaseMatrix_def, Matrix.transpose_mul, hSiginvSymm.eq]
  calc
    Sig⁻¹ * Nᵀ = Sig⁻¹ * (Nᵀ * Sig) * Sig⁻¹ := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv Sig hSigdet, Matrix.mul_one]
    _ = (Sig⁻¹ * Sig) * N * Sig⁻¹ := by rw [← hcomm]; simp only [Matrix.mul_assoc]
    _ = N * Sig⁻¹ := by rw [Matrix.nonsing_inv_mul Sig hSigdet, Matrix.one_mul]

/-- **Symmetric continuity equation for `qsbExactCovariance`**:
`dotSig(t) = (1 / 2) • (qsbPhaseMatrix(t) * Sig(t) + Sig(t) * qsbPhaseMatrix(t))`. -/
theorem qsbExactCovarianceDeriv_eq_symm_continuity {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ} {β t : ℝ}
    (hSig₀ : Sig₀.PosDef) (hSigt : (qsbExactCovariance Sig₀ Sig₁ β t).PosDef) :
    qsbExactCovarianceDeriv Sig₀ Sig₁ β t =
      (1 / 2 : ℝ) • (qsbPhaseMatrix Sig₀ Sig₁ β t * qsbExactCovariance Sig₀ Sig₁ β t +
        qsbExactCovariance Sig₀ Sig₁ β t * qsbPhaseMatrix Sig₀ Sig₁ β t) := by
  set Sig := qsbExactCovariance Sig₀ Sig₁ β t
  set N := qsbRiccatiNumerator Sig₀ Sig₁ β t
  set C := qsbPhaseMatrix Sig₀ Sig₁ β t
  have hSigdet : IsUnit Sig.det := isUnit_iff_ne_zero.2 hSigt.det_pos.ne'
  have hSigSymm : Sig.IsSymm := isSymm_qsbExactCovariance Sig₁ β t hSig₀
  have hCSymm : C.IsSymm := isSymm_qsbPhaseMatrix hSig₀ hSigt
  have hCSig : C * Sig = N := by
    change N * Sig⁻¹ * Sig = N
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul Sig hSigdet, Matrix.mul_one]
  have hSigC : Sig * C = Nᵀ := by rw [← hCSig, Matrix.transpose_mul, hSigSymm.eq, hCSymm.eq]
  rw [qsbExactCovarianceDeriv_def, hCSig, hSigC]

/-- Commutator formula for `qsbRotationMatrix`:
`Ψ(t) = (1 / 2) • (C(t) * Sig(t)⁻¹ - Sig(t)⁻¹ * C(t))`. -/
theorem qsbRotationMatrix_eq_commutator {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ} {β t : ℝ}
    (hSig₀ : Sig₀.PosDef) (hSigt : (qsbExactCovariance Sig₀ Sig₁ β t).PosDef) :
    qsbRotationMatrix Sig₀ Sig₁ β t =
      (1 / 2 : ℝ) • (qsbPhaseMatrix Sig₀ Sig₁ β t * (qsbExactCovariance Sig₀ Sig₁ β t)⁻¹ -
        (qsbExactCovariance Sig₀ Sig₁ β t)⁻¹ * qsbPhaseMatrix Sig₀ Sig₁ β t) := by
  have hsymm := qsbExactCovarianceDeriv_eq_symm_continuity hSig₀ hSigt
  set Sig := qsbExactCovariance Sig₀ Sig₁ β t
  set C := qsbPhaseMatrix Sig₀ Sig₁ β t
  have hSigdet : IsUnit Sig.det := isUnit_iff_ne_zero.2 hSigt.det_pos.ne'
  change Sig⁻¹ * (qsbExactCovarianceDeriv Sig₀ Sig₁ β t * Sig⁻¹ - C) =
    (1 / 2 : ℝ) • (C * Sig⁻¹ - Sig⁻¹ * C)
  rw [hsymm, Matrix.smul_mul, Matrix.add_mul, Matrix.mul_assoc C Sig Sig⁻¹,
    Matrix.mul_nonsing_inv Sig hSigdet, Matrix.mul_one, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.mul_add, ← Matrix.mul_assoc Sig⁻¹ (Sig * C) Sig⁻¹,
    ← Matrix.mul_assoc Sig⁻¹ Sig C, Matrix.nonsing_inv_mul Sig hSigdet, Matrix.one_mul]
  ext i j; simp; ring

/-- `qsbRotationMatrix Sig₀ Sig₁ β t` is skew-symmetric (`Ψᵀ = -Ψ`). -/
theorem transpose_qsbRotationMatrix {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ} {β t : ℝ}
    (hSig₀ : Sig₀.PosDef) (hSigt : (qsbExactCovariance Sig₀ Sig₁ β t).PosDef) :
    (qsbRotationMatrix Sig₀ Sig₁ β t)ᵀ = -qsbRotationMatrix Sig₀ Sig₁ β t := by
  have hCSymm : (qsbPhaseMatrix Sig₀ Sig₁ β t).IsSymm := isSymm_qsbPhaseMatrix hSig₀ hSigt
  have hSiginvSymm : ((qsbExactCovariance Sig₀ Sig₁ β t)⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv,
      (isSymm_qsbExactCovariance Sig₁ β t hSig₀).eq]
  rw [qsbRotationMatrix_eq_commutator hSig₀ hSigt, Matrix.transpose_smul, Matrix.transpose_sub,
    Matrix.transpose_mul, Matrix.transpose_mul, hCSymm.eq, hSiginvSymm.eq, ← smul_neg, neg_sub]

/-- `qsbPhaseMatrix` equals `phaseQuadraticMatrix` of `qsbExactCovarianceDeriv`,
`qsbExactCovariance`, and `qsbRotationMatrix`. -/
theorem qsbPhaseMatrix_eq_phaseQuadraticMatrix {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ} {β t : ℝ}
    (hSigt : (qsbExactCovariance Sig₀ Sig₁ β t).PosDef) :
    qsbPhaseMatrix Sig₀ Sig₁ β t =
      phaseQuadraticMatrix (qsbExactCovarianceDeriv Sig₀ Sig₁ β t)
        (qsbExactCovariance Sig₀ Sig₁ β t) (qsbRotationMatrix Sig₀ Sig₁ β t) := by
  set Sig := qsbExactCovariance Sig₀ Sig₁ β t
  have hSigdet : IsUnit Sig.det := isUnit_iff_ne_zero.2 hSigt.det_pos.ne'
  rw [phaseQuadraticMatrix_def, qsbRotationMatrix_def, ← Matrix.mul_assoc Sig Sig⁻¹,
    Matrix.mul_nonsing_inv Sig hSigdet, Matrix.one_mul, sub_sub_cancel]

/-- **Quantum Riccati Equation for `qsbPhaseMatrix`**:
`dotC(t) + (1 / 2) • C(t)^2 = (2 * β^2) • Sig(t)⁻¹^2`. -/
theorem qsbPhaseMatrix_satisfies_quantumRiccati {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ} {β t : ℝ}
    (hSig₀ : Sig₀.PosDef) (hSigt : (qsbExactCovariance Sig₀ Sig₁ β t).PosDef) :
    qsbPhaseMatrixDeriv Sig₀ Sig₁ β t + (1 / 2 : ℝ) • (qsbPhaseMatrix Sig₀ Sig₁ β t ^ 2) =
      (2 * β ^ 2 : ℝ) • ((qsbExactCovariance Sig₀ Sig₁ β t)⁻¹ ^ 2) := by
  have hsymm := qsbExactCovarianceDeriv_eq_symm_continuity hSig₀ hSigt
  set Sig := qsbExactCovariance Sig₀ Sig₁ β t
  set N := qsbRiccatiNumerator Sig₀ Sig₁ β t
  set C := qsbPhaseMatrix Sig₀ Sig₁ β t
  set N' := (2 : ℝ) •
    (qsbTransportRate Sig₀ Sig₁ β * Sig₀ * qsbTransportRate Sig₀ Sig₁ β + (β ^ 2) • Sig₀⁻¹)
  have hSigdet : IsUnit Sig.det := isUnit_iff_ne_zero.2 hSigt.det_pos.ne'
  have hCSig : C * Sig = N := by
    change N * Sig⁻¹ * Sig = N
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul Sig hSigdet, Matrix.mul_one]
  have hCdotSig : C * qsbExactCovarianceDeriv Sig₀ Sig₁ β t * Sig⁻¹ =
      (1 / 2 : ℝ) • (C ^ 2) + (1 / 2 : ℝ) • ((N ^ 2) * (Sig⁻¹ ^ 2)) := by
    rw [hsymm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_assoc C (C * Sig) Sig⁻¹, Matrix.mul_assoc C Sig Sig⁻¹,
      Matrix.mul_nonsing_inv Sig hSigdet, Matrix.mul_one, ← sq,
      ← Matrix.mul_assoc C Sig C, hCSig, smul_add]
    congr 2
    change N * (N * Sig⁻¹) * Sig⁻¹ = (N ^ 2) * (Sig⁻¹ ^ 2)
    simp only [sq, Matrix.mul_assoc]
  have hN' : N' * Sig⁻¹ = N' * Sig * (Sig⁻¹ ^ 2) := by
    rw [sq, ← Matrix.mul_assoc (N' * Sig), Matrix.mul_assoc N' Sig Sig⁻¹,
      Matrix.mul_nonsing_inv Sig hSigdet, Matrix.mul_one]
  calc
    qsbPhaseMatrixDeriv Sig₀ Sig₁ β t + (1 / 2 : ℝ) • (C ^ 2) =
        N' * Sig⁻¹ - (1 / 2 : ℝ) • ((N ^ 2) * (Sig⁻¹ ^ 2)) := by
      rw [qsbPhaseMatrixDeriv_def, hCdotSig]; abel
    _ = (N' * Sig - (1 / 2 : ℝ) • (N ^ 2)) * (Sig⁻¹ ^ 2) := by
      rw [hN', Matrix.sub_mul, Matrix.smul_mul (1 / 2 : ℝ)]
    _ = (2 * β ^ 2 : ℝ) • (Sig⁻¹ ^ 2) := by
      rw [qsbRiccatiNumerator_riccati_identity Sig₁ β t hSig₀, Matrix.smul_mul, Matrix.one_mul]

/-! ### Time Derivatives of the Exact Covariance and Phase Matrix Trajectories -/

/-- `qsbTransportFactor Sig₀ Sig₁ β` has constant time derivative `qsbTransportRate Sig₀ Sig₁ β`. -/
theorem hasDerivAt_qsbTransportFactor (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) :
    HasDerivAt (qsbTransportFactor Sig₀ Sig₁ β) (qsbTransportRate Sig₀ Sig₁ β) t := by
  have hfun : qsbTransportFactor Sig₀ Sig₁ β =
      fun s : ℝ => (1 : Matrix (Fin d) (Fin d) ℝ) + s • qsbTransportRate Sig₀ Sig₁ β :=
    funext fun s => qsbTransportFactor_def Sig₀ Sig₁ β s
  rw [hfun]
  have h1 : HasDerivAt (fun s : ℝ => s • qsbTransportRate Sig₀ Sig₁ β)
      (qsbTransportRate Sig₀ Sig₁ β) t :=
    ((hasDerivAt_id' t).smul_const (qsbTransportRate Sig₀ Sig₁ β)).congr_deriv (one_smul ℝ _)
  exact h1.const_add (1 : Matrix (Fin d) (Fin d) ℝ)

/-- `qsbExactCovariance Sig₀ Sig₁ β` has time derivative
`qsbExactCovarianceDeriv Sig₀ Sig₁ β t`. -/
theorem hasDerivAt_qsbExactCovariance {Sig₀ : Matrix (Fin d) (Fin d) ℝ}
    (Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) (hSig₀ : Sig₀.PosDef) :
    HasDerivAt (qsbExactCovariance Sig₀ Sig₁ β) (qsbExactCovarianceDeriv Sig₀ Sig₁ β t) t := by
  have hSig₀Symm : Sig₀.IsSymm := by simpa [Matrix.isHermitian_iff_isSymm] using hSig₀.isHermitian
  have hfun : qsbExactCovariance Sig₀ Sig₁ β = fun s =>
      qsbTransportFactor Sig₀ Sig₁ β s * Sig₀ * qsbTransportFactor Sig₀ Sig₁ β s +
        (s ^ 2 * β ^ 2) • Sig₀⁻¹ :=
    funext fun s => qsbExactCovariance_eq_transportFactor Sig₁ β s hSig₀
  rw [hfun]
  set D := qsbTransportRate Sig₀ Sig₁ β
  set A := qsbTransportFactor Sig₀ Sig₁ β
  have hA : HasDerivAt A D t := hasDerivAt_qsbTransportFactor Sig₀ Sig₁ β t
  have hASig : HasDerivAt (fun s => A s * Sig₀) (D * Sig₀) t :=
    (hA.fun_mul (hasDerivAt_const t Sig₀)).congr_deriv (by simp)
  have hASigA : HasDerivAt (fun s => A s * Sig₀ * A s) (D * Sig₀ * A t + A t * Sig₀ * D) t :=
    hASig.fun_mul hA
  have hsq : HasDerivAt (fun s : ℝ => s ^ 2 * β ^ 2) (2 * t * β ^ 2) t := by
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t :=
      (hasDerivAt_pow 2 t).congr_deriv (by push_cast; ring)
    exact (h1.mul_const (β ^ 2)).congr_deriv (by ring)
  have hrem : HasDerivAt (fun s => (s ^ 2 * β ^ 2) • Sig₀⁻¹) ((2 * t * β ^ 2) • Sig₀⁻¹) t :=
    hsq.smul_const Sig₀⁻¹
  refine (hASigA.add hrem).congr_deriv ?_
  rw [qsbExactCovarianceDeriv_def, transpose_qsbRiccatiNumerator Sig₁ β t hSig₀Symm,
    qsbRiccatiNumerator_def]
  ext i j; simp; ring

/-- `qsbRiccatiNumerator Sig₀ Sig₁ β` has constant time derivative
`2 • (qsbTransportRate Sig₀ Sig₁ β * Sig₀ * qsbTransportRate Sig₀ Sig₁ β + (β ^ 2) • Sig₀⁻¹)`. -/
theorem hasDerivAt_qsbRiccatiNumerator (Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ) (β t : ℝ) :
    HasDerivAt (qsbRiccatiNumerator Sig₀ Sig₁ β)
      ((2 : ℝ) • (qsbTransportRate Sig₀ Sig₁ β * Sig₀ * qsbTransportRate Sig₀ Sig₁ β +
        (β ^ 2) • Sig₀⁻¹)) t := by
  have hfun : qsbRiccatiNumerator Sig₀ Sig₁ β = fun s : ℝ =>
      (2 : ℝ) • (qsbTransportRate Sig₀ Sig₁ β * Sig₀ * qsbTransportFactor Sig₀ Sig₁ β s +
        (β ^ 2 * s) • Sig₀⁻¹) :=
    funext fun s => qsbRiccatiNumerator_def Sig₀ Sig₁ β s
  rw [hfun]
  set D := qsbTransportRate Sig₀ Sig₁ β
  set A := qsbTransportFactor Sig₀ Sig₁ β
  have hA : HasDerivAt A D t := hasDerivAt_qsbTransportFactor Sig₀ Sig₁ β t
  have h1 : HasDerivAt (fun s => D * Sig₀ * A s) (D * Sig₀ * D) t :=
    ((hasDerivAt_const t (D * Sig₀)).fun_mul hA).congr_deriv (by simp)
  have hlin : HasDerivAt (fun s : ℝ => β ^ 2 * s) (β ^ 2) t :=
    ((hasDerivAt_id' t).const_mul (β ^ 2)).congr_deriv (mul_one (β ^ 2))
  have h2 : HasDerivAt (fun s => (β ^ 2 * s) • Sig₀⁻¹) ((β ^ 2) • Sig₀⁻¹) t :=
    hlin.smul_const Sig₀⁻¹
  exact (h1.add h2).const_smul (2 : ℝ)

/-- Derivative of the inverse of a differentiable real matrix curve at an invertible point. -/
theorem hasDerivAt_matrix_inv
    {F : ℝ → Matrix (Fin d) (Fin d) ℝ} {F' : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    (hF : HasDerivAt F F' t) (hdet : (F t).det ≠ 0) :
    HasDerivAt (fun s => (F s)⁻¹) (-(F t)⁻¹ * F' * (F t)⁻¹) t := by
  have hUnit : IsUnit (F t).det := isUnit_iff_ne_zero.2 hdet
  have hFdiff : ∀ i j, DifferentiableAt ℝ (fun s => F s i j) t := fun i j =>
    differentiableAt_pi.1 (differentiableAt_pi.1 hF.differentiableAt i) j
  have hdetDiff : DifferentiableAt ℝ (fun s => (F s).det) t :=
    (Matrix.differentiable_det (F t)).comp t hF.differentiableAt
  have hinvDiff : DifferentiableAt ℝ (fun s => (F s)⁻¹) t := by
    refine differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j => ?_
    have heq : (fun s => (F s)⁻¹ i j) = fun s => ((F s).det)⁻¹ * (F s).adjugate i j := by
      funext s; simp [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [heq]
    exact (hdetDiff.inv hdet).mul (Matrix.differentiableAt_adjugate_apply F t hFdiff i j)
  have hev : (fun s => F s * (F s)⁻¹) =ᶠ[𝓝 t] fun _ => (1 : Matrix (Fin d) (Fin d) ℝ) := by
    filter_upwards [hdetDiff.continuousAt.eventually_ne hdet] with s hs
    exact Matrix.mul_nonsing_inv (F s) (isUnit_iff_ne_zero.2 hs)
  have hprod : HasDerivAt (fun s => F s * (F s)⁻¹)
      (F' * (F t)⁻¹ + F t * deriv (fun s => (F s)⁻¹) t) t :=
    hF.fun_mul hinvDiff.hasDerivAt
  have hzero : HasDerivAt (fun s => F s * (F s)⁻¹) (0 : Matrix (Fin d) (Fin d) ℝ) t :=
    (hasDerivAt_const t (1 : Matrix (Fin d) (Fin d) ℝ)).congr_of_eventuallyEq hev
  have heq0 : F' * (F t)⁻¹ + F t * deriv (fun s => (F s)⁻¹) t = 0 := hprod.unique hzero
  have hderiv : deriv (fun s => (F s)⁻¹) t = -(F t)⁻¹ * F' * (F t)⁻¹ := by
    have hmul : F t * deriv (fun s => (F s)⁻¹) t = -(F' * (F t)⁻¹) :=
      eq_neg_of_add_eq_zero_right heq0
    calc
      deriv (fun s => (F s)⁻¹) t = ((F t)⁻¹ * F t) * deriv (fun s => (F s)⁻¹) t := by
        rw [Matrix.nonsing_inv_mul (F t) hUnit, Matrix.one_mul]
      _ = (F t)⁻¹ * (F t * deriv (fun s => (F s)⁻¹) t) := by rw [Matrix.mul_assoc]
      _ = -(F t)⁻¹ * F' * (F t)⁻¹ := by
        rw [hmul, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc]
  exact hderiv ▸ hinvDiff.hasDerivAt

/-- `qsbPhaseMatrix Sig₀ Sig₁ β` has time derivative `qsbPhaseMatrixDeriv Sig₀ Sig₁ β t` at any `t`
where `qsbExactCovariance Sig₀ Sig₁ β t` is positive definite. -/
theorem hasDerivAt_qsbPhaseMatrix {Sig₀ Sig₁ : Matrix (Fin d) (Fin d) ℝ} {β t : ℝ}
    (hSig₀ : Sig₀.PosDef) (hSigt : (qsbExactCovariance Sig₀ Sig₁ β t).PosDef) :
    HasDerivAt (qsbPhaseMatrix Sig₀ Sig₁ β) (qsbPhaseMatrixDeriv Sig₀ Sig₁ β t) t := by
  have hfun : qsbPhaseMatrix Sig₀ Sig₁ β =
      fun s : ℝ => qsbRiccatiNumerator Sig₀ Sig₁ β s * (qsbExactCovariance Sig₀ Sig₁ β s)⁻¹ :=
    funext fun s => qsbPhaseMatrix_def Sig₀ Sig₁ β s
  rw [hfun]
  have hN := hasDerivAt_qsbRiccatiNumerator Sig₀ Sig₁ β t
  have hSig := hasDerivAt_qsbExactCovariance Sig₁ β t hSig₀
  have hSiginv := hasDerivAt_matrix_inv hSig hSigt.det_pos.ne'
  refine (hN.fun_mul hSiginv).congr_deriv ?_
  rw [qsbPhaseMatrixDeriv_def, qsbPhaseMatrix_def]
  simp only [Matrix.neg_mul, Matrix.mul_neg, sub_eq_add_neg, Matrix.mul_assoc]

/-! ### Benchmark Evaluation and Counterexample for `qsbDisplayedCovariance` -/

/-- On the benchmark endpoints `Sig₀ = 1`, `Sig₁ = 2 • 1` with `β = 1`, the squeezing argument is
the identity matrix `1` (hence positive definite). -/
@[simp]
theorem squeezingArg_one_two_one :
    squeezingArg (1 : Matrix (Fin d) (Fin d) ℝ) ((2 : ℝ) • 1) 1 = 1 := by
  rw [squeezingArg_def, tildeSigma01_def, cfcSqrt_one, Matrix.one_mul, Matrix.mul_one]
  ext i j; simp; ring

/-- On the benchmark endpoints `Sig₀ = 1`, `Sig₁ = 2 • 1` with `β = 1`, the squeezing matrix is
`1`. -/
@[simp]
theorem squeezingMatrix_one_two_one :
    squeezingMatrix (1 : Matrix (Fin d) (Fin d) ℝ) ((2 : ℝ) • 1) 1 = 1 := by
  rw [squeezingMatrix_def, squeezingArg_one_two_one, cfcSqrt_one]

/-- On `Sig₀ = 1`, `Sig₁ = 2 • 1`, `β = 1`, the exact QSBP covariance trajectory is
`(1 + t ^ 2) • 1`. -/
theorem qsbExactCovariance_one_two_one (t : ℝ) :
    qsbExactCovariance (1 : Matrix (Fin d) (Fin d) ℝ) ((2 : ℝ) • 1) 1 t =
      (1 + t ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [qsbExactCovariance_def, cfcSqrt_one, squeezingMatrix_one_two_one, inv_one,
    Matrix.one_mul, Matrix.mul_one, ← add_smul, sub_add_cancel, one_smul, one_pow,
    one_pow, mul_one, add_smul, one_smul]

/-- On `Sig₀ = 1`, `Sig₁ = 2 • 1`, `β = 1`, the displayed QSBP covariance trajectory is
`(1 + t) • 1`. -/
theorem qsbDisplayedCovariance_one_two_one (t : ℝ) :
    qsbDisplayedCovariance (1 : Matrix (Fin d) (Fin d) ℝ) ((2 : ℝ) • 1) 1 t =
      (1 + t) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [qsbDisplayedCovariance_def, cfcSqrt_one, squeezingMatrix_one_two_one, inv_one,
    Matrix.one_mul, Matrix.mul_one, ← add_smul, sub_add_cancel, one_smul, one_pow,
    one_pow, mul_one, add_smul, one_smul]

/-- **Counterexample for `qsbDisplayedCovariance`**:
In any positive dimension `d ≥ 1` (`[NeZero d]`), the positive-definite benchmark matrices
`Sig₀ = 1` and `Sig₁ = 2 • 1` with `β = 1` have positive-definite squeezing argument
`squeezingArg Sig₀ Sig₁ β = 1`, yet the displayed covariance formula
`qsbDisplayedCovariance Sig₀ Sig₁ β t = (1 + t) • 1` cannot satisfy the symmetric continuity
equation and Quantum Riccati Equation on `t ∈ [0, 1]`: any differentiable phase matrix curve
`C : ℝ → Matrix (Fin d) (Fin d) ℝ` satisfying the symmetric continuity equation with
`qsbDisplayedCovariance Sig₀ Sig₁ 1` is forced to equal `C(t) = (1 + t)⁻¹ • 1`, which violates the
Quantum Riccati Equation at every `t ≥ 0`. -/
theorem qsbDisplayedCovariance_not_satisfies_quantumRiccati [NeZero d] :
    let Sig₀ : Matrix (Fin d) (Fin d) ℝ := 1
    let Sig₁ : Matrix (Fin d) (Fin d) ℝ := (2 : ℝ) • 1
    let β : ℝ := 1
    Sig₀.PosDef ∧ Sig₁.PosDef ∧ (squeezingArg Sig₀ Sig₁ β).PosDef ∧
      ∀ (C : ℝ → Matrix (Fin d) (Fin d) ℝ) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
        (∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (qsbDisplayedCovariance Sig₀ Sig₁ β)
          ((1 / 2 : ℝ) • (C s * qsbDisplayedCovariance Sig₀ Sig₁ β s +
            qsbDisplayedCovariance Sig₀ Sig₁ β s * C s)) s) →
        ∀ dotC : Matrix (Fin d) (Fin d) ℝ, HasDerivAt C dotC t →
          dotC + (1 / 2 : ℝ) • (C t ^ 2) ≠
            (2 * β ^ 2 : ℝ) • ((qsbDisplayedCovariance Sig₀ Sig₁ β t)⁻¹ ^ 2) := by
  intro Sig₀ Sig₁ β
  have hSig₀ : Sig₀.PosDef := Matrix.PosDef.one
  have hSig₁ : Sig₁.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
  have hsq : (squeezingArg Sig₀ Sig₁ β).PosDef := by
    rw [squeezingArg_one_two_one]; exact Matrix.PosDef.one
  refine ⟨hSig₀, hSig₁, hsq, ?_⟩
  intro C t ht hcont dotC hCderiv hRiccati
  have hdisp_deriv (s : ℝ) :
      HasDerivAt (qsbDisplayedCovariance Sig₀ Sig₁ β) (1 : Matrix (Fin d) (Fin d) ℝ) s := by
    have hfun : qsbDisplayedCovariance Sig₀ Sig₁ β =
        fun u : ℝ => (1 : Matrix (Fin d) (Fin d) ℝ) + u • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      funext u; rw [qsbDisplayedCovariance_one_two_one u, add_smul, one_smul]
    rw [hfun]
    have h1 : HasDerivAt (fun u : ℝ => u • (1 : Matrix (Fin d) (Fin d) ℝ))
        (1 : Matrix (Fin d) (Fin d) ℝ) s :=
      ((hasDerivAt_id' s).smul_const (1 : Matrix (Fin d) (Fin d) ℝ)).congr_deriv (one_smul ℝ _)
    exact h1.const_add (1 : Matrix (Fin d) (Fin d) ℝ)
  have hC_entry {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : (1 + s) * C s 0 0 = 1 := by
    have huniq := (hcont s hs).unique (hdisp_deriv s)
    rw [qsbDisplayedCovariance_one_two_one s] at huniq
    have h00 := congrFun (congrFun huniq 0) 0
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul,
      Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq, smul_eq_mul] at h00
    linarith
  have h1t : 0 < 1 + t := by linarith [ht.1]
  have hCt00 : C t 0 0 = (1 + t)⁻¹ :=
    mul_left_cancel₀ h1t.ne' (by rw [hC_entry ht, mul_inv_cancel₀ h1t.ne'])
  have hC00_deriv : HasDerivAt (fun s : ℝ => C s 0 0) (dotC 0 0) t :=
    hasFDerivAtFilter_pi'.1 (hasFDerivAtFilter_pi'.1 hCderiv 0) 0
  have hprod_within : HasDerivWithinAt (fun s : ℝ => (1 + s) * C s 0 0)
      (1 * C t 0 0 + (1 + t) * dotC 0 0) (Set.Icc (0 : ℝ) 1) t :=
    (((hasDerivAt_id' t).const_add (1 : ℝ)).fun_mul hC00_deriv).hasDerivWithinAt
  have hconst_within : HasDerivWithinAt (fun s : ℝ => (1 + s) * C s 0 0) 0
      (Set.Icc (0 : ℝ) 1) t :=
    (hasDerivWithinAt_const t (Set.Icc (0 : ℝ) 1) (1 : ℝ)).congr
      (fun s hs => hC_entry hs) (hC_entry ht)
  have hdotC_eq : 1 * C t 0 0 + (1 + t) * dotC 0 0 = 0 :=
    (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv (Set.Icc (0 : ℝ) 1) hprod_within hconst_within
  have hdotC00 : dotC 0 0 = -((1 + t)⁻¹ ^ 2) := by
    apply mul_left_cancel₀ h1t.ne'
    have h1 : (1 + t) * dotC 0 0 = -(1 + t)⁻¹ := by linarith [hdotC_eq, hCt00]
    have h2 : (1 + t) * -((1 + t)⁻¹ ^ 2) = -(1 + t)⁻¹ := by
      calc
        (1 + t) * -((1 + t)⁻¹ ^ 2) = -(((1 + t) * (1 + t)⁻¹) * (1 + t)⁻¹) := by ring
        _ = -(1 + t)⁻¹ := by rw [mul_inv_cancel₀ h1t.ne', one_mul]
    linarith
  have hCt : C t = (1 + t)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    have huniq := (hcont t ht).unique (hdisp_deriv t)
    rw [qsbDisplayedCovariance_one_two_one t] at huniq
    ext i j
    have hij := congrFun (congrFun huniq i) j
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul,
      Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] at hij ⊢
    have h1 : (1 + t) * C t i j = (1 : Matrix (Fin d) (Fin d) ℝ) i j := by linarith
    calc
      C t i j = (1 + t)⁻¹ * ((1 + t) * C t i j) := by
        rw [← mul_assoc, inv_mul_cancel₀ h1t.ne', one_mul]
      _ = (1 + t)⁻¹ * (1 : Matrix (Fin d) (Fin d) ℝ) i j := by rw [h1]
  have hdisp_inv : (qsbDisplayedCovariance Sig₀ Sig₁ β t)⁻¹ =
      (1 + t)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [qsbDisplayedCovariance_one_two_one t]
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      mul_inv_cancel₀ h1t.ne', one_smul]
  have hRic00 := congrFun (congrFun hRiccati 0) 0
  rw [hCt, hdisp_inv, sq, sq, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
    smul_smul, ← sq] at hRic00
  simp only [β, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, one_pow] at hRic00
  rw [hdotC00] at hRic00
  have hpos : 0 < (1 + t)⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.2 h1t)
  linarith

end Papers.arxiv_2509_25980
