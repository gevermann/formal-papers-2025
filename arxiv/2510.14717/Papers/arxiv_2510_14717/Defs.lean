module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandru Meterez, Depen Morwani, Jingfeng
   Wu, Costin-Andrei Oncescu, Cengiz Pehlevan, Sham Kakade, "Seesaw: Accelerating Training by
   Balancing Learning Rate and Batch Size Scheduling", arXiv:2510.14717 (v1),
   https://arxiv.org/abs/2510.14717. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Definitions for Noisy Linear Regression SGD and Normalized SGD Schedules

This module defines the population risk, eigenbasis rotation, covariance and diagonal iterate
recursions, phase-indexed learning-rate / batch-size schedules, and normalized SGD second-moment
decompositions for noisy linear regression.

## Main declarations

- `populationRisk`, `expectedRiskOfCov`, `excessRiskOfCov`, `excessRiskDiag`: quadratic population
  risk and excess risk in parameter, covariance, and eigenbasis coordinates.
- `eigvals`, `eigbasis`, `rotateCov`, `diagIterates`: orthogonal diagonalization of a positive
  definite data covariance matrix `H` and extraction of diagonal iterate variances.
- `sgdCovStep`, `rotatedCovStep`, `sgdDiagOperator`, `sgdDiagStep`: single-step covariance and
  eigenbasis diagonal recursions for mini-batch SGD.
- `sgdDiagIterate`, `sgdDiagBias`, `sgdDiagVariance`: constant-schedule trajectory and its
  bias-variance decomposition.
- `phaseLR`, `phaseBatch`, `runSinglePhase`, `runPhases`: multi-phase step-decay and batch-ramp
  SGD dynamics.
- `nsgdGradSecondMoment`, `nsgdMeanTerm`, `nsgdVarTerm`, `nsgdEffectiveLR`, `runNSGDSinglePhase`,
  `runNSGDPhases`: normalized SGD gradient second-moment decomposition and phase dynamics.

## Source correspondence

- Section 3 (`sec:theoretical_analysis`, `arxiv.tex:294-358`): setup, risk definitions,
  Assumptions `assump:non_expansive_risk` and `assump:additive_noise_dominates`, and phase
  schedules.
- Appendix A.1 (`arxiv.tex:386-402`): eigenbasis rotation `M_t = Q Σ_t Q^⊤`, covariance recursion
  `eq:recursion_Mt`, diagonal recursion `m_{t+1} = A m_t + (η^2 σ^2 / B) λ`, and bias-variance
  decomposition.
- Appendix B (`app:normalized_sgd_analysis`, `arxiv.tex:644-740`): normalized SGD update rule
  `eq:nsgd`, second-moment decomposition into mean and variance terms, and variance-dominated
  reduction `eq:nsgd_var_dom`.

## Formalization notes

- In `arxiv.tex:390-391`, the additive noise matrix in the covariance recursion is printed as
  `(η^2 / B) σ^2 I` (and `(η^2 / B) σ^2 I` after rotation), whereas the sample gradient noise
  `(η / B) ∑_i x_i ε_i` has covariance `(η^2 σ^2 / B) H` (rotated `(η^2 σ^2 / B) Λ`), which
  matches the diagonal recursion `(η^2 σ^2 / B) λ` in `arxiv.tex:399`. We use the exact
  covariance term `(η^2 σ^2 / B) H`.
-/

@[expose] public section

namespace Papers.arxiv_2510_14717

open scoped BigOperators Matrix

section RiskAndEigenbasis

variable {ι : Type*} [Fintype ι]

/-- Population quadratic risk `R(w) = (1 / 2) (w - w★)^⊤ H (w - w★) + σ^2 / 2` for noisy linear
regression with data covariance `H`, ground truth `w★`, and noise variance `sigmaSq = σ^2`. -/
noncomputable def populationRisk (H : Matrix ι ι ℝ) (wStar : ι → ℝ) (sigmaSq : ℝ)
    (w : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∑ j, (w i - wStar i) * H i j * (w j - wStar j) + sigmaSq / 2

theorem populationRisk_def (H : Matrix ι ι ℝ) (wStar : ι → ℝ) (sigmaSq : ℝ) (w : ι → ℝ) :
    populationRisk H wStar sigmaSq w =
      (1 / 2 : ℝ) * ∑ i, ∑ j, (w i - wStar i) * H i j * (w j - wStar j) + sigmaSq / 2 := rfl

@[simp]
theorem populationRisk_wStar (H : Matrix ι ι ℝ) (wStar : ι → ℝ) (sigmaSq : ℝ) :
    populationRisk H wStar sigmaSq wStar = sigmaSq / 2 := by
  simp [populationRisk]

/-- Expected population risk `R(Σ) = (1 / 2) Tr(H Σ) + σ^2 / 2` of a random parameter iterate with
error second-moment matrix `Σ = E[(w - w★)(w - w★)^⊤]`. -/
noncomputable def expectedRiskOfCov (H : Matrix ι ι ℝ) (sigmaSq : ℝ)
    (Sigma : Matrix ι ι ℝ) : ℝ :=
  (1 / 2 : ℝ) * (H * Sigma).trace + sigmaSq / 2

theorem expectedRiskOfCov_def (H : Matrix ι ι ℝ) (sigmaSq : ℝ) (Sigma : Matrix ι ι ℝ) :
    expectedRiskOfCov H sigmaSq Sigma = (1 / 2 : ℝ) * (H * Sigma).trace + sigmaSq / 2 := rfl

/-- Excess population risk `R(Σ) - R(w★) = (1 / 2) Tr(H Σ)` in matrix covariance coordinates. -/
noncomputable def excessRiskOfCov (H : Matrix ι ι ℝ) (Sigma : Matrix ι ι ℝ) : ℝ :=
  (1 / 2 : ℝ) * (H * Sigma).trace

theorem excessRiskOfCov_def (H : Matrix ι ι ℝ) (Sigma : Matrix ι ι ℝ) :
    excessRiskOfCov H Sigma = (1 / 2 : ℝ) * (H * Sigma).trace := rfl

theorem expectedRiskOfCov_eq_excess_add (H : Matrix ι ι ℝ) (sigmaSq : ℝ)
    (Sigma : Matrix ι ι ℝ) :
    expectedRiskOfCov H sigmaSq Sigma = excessRiskOfCov H Sigma + sigmaSq / 2 := rfl

/-- Excess risk `(1 / 2) ⟨λ, m⟩` in eigenbasis diagonal coordinates. -/
noncomputable def excessRiskDiag (lam m : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, lam i * m i

theorem excessRiskDiag_def (lam m : ι → ℝ) :
    excessRiskDiag lam m = (1 / 2 : ℝ) * ∑ i, lam i * m i := rfl

section Spectral

variable [DecidableEq ι]

/-- Eigenvalues `λ_i` of a positive definite real covariance matrix `H`. -/
noncomputable def eigvals {H : Matrix ι ι ℝ} (hH : H.PosDef) (i : ι) : ℝ :=
  hH.isHermitian.eigenvalues i

theorem eigvals_def {H : Matrix ι ι ℝ} (hH : H.PosDef) (i : ι) :
    eigvals hH i = hH.isHermitian.eigenvalues i := rfl

theorem eigvals_pos {H : Matrix ι ι ℝ} (hH : H.PosDef) (i : ι) :
    0 < eigvals hH i :=
  hH.eigenvalues_pos i

theorem eigvals_nonneg {H : Matrix ι ι ℝ} (hH : H.PosDef) (i : ι) :
    0 ≤ eigvals hH i :=
  le_of_lt (eigvals_pos hH i)

/-- Orthogonal eigenvector matrix `Q` diagonalizing `H = Q * diagonal λ * Qᴴ`. -/
noncomputable def eigbasis {H : Matrix ι ι ℝ} (hH : H.PosDef) : Matrix ι ι ℝ :=
  (hH.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)

theorem eigbasis_def {H : Matrix ι ι ℝ} (hH : H.PosDef) :
    eigbasis hH = (hH.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ) := rfl

theorem eigbasis_mul_star {H : Matrix ι ι ℝ} (hH : H.PosDef) :
    eigbasis hH * star (eigbasis hH) = 1 :=
  Unitary.coe_mul_star_self hH.isHermitian.eigenvectorUnitary

theorem star_mul_eigbasis {H : Matrix ι ι ℝ} (hH : H.PosDef) :
    star (eigbasis hH) * eigbasis hH = 1 :=
  Unitary.coe_star_mul_self hH.isHermitian.eigenvectorUnitary

theorem spectral_decomp {H : Matrix ι ι ℝ} (hH : H.PosDef) :
    H = eigbasis hH * Matrix.diagonal (eigvals hH) * star (eigbasis hH) := by
  have hspec := hH.isHermitian.spectral_theorem
  have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hH.isHermitian.eigenvalues) =
      Matrix.diagonal (eigvals hH) := by
    ext i j
    simp only [RCLike.ofReal_real_eq_id]
    rfl
  rw [hdiag] at hspec
  simpa [eigbasis, Unitary.conjStarAlgAut_apply] using hspec

theorem sum_eigvals_eq_trace {H : Matrix ι ι ℝ} (hH : H.PosDef) :
    ∑ i, eigvals hH i = H.trace := by
  calc
    ∑ i, eigvals hH i = (Matrix.diagonal (eigvals hH)).trace := by
          simp [Matrix.trace]
    _ = ((star (eigbasis hH) * eigbasis hH) * Matrix.diagonal (eigvals hH)).trace := by
          rw [star_mul_eigbasis hH, Matrix.one_mul]
    _ = (star (eigbasis hH) * (eigbasis hH * Matrix.diagonal (eigvals hH))).trace := by
          rw [Matrix.mul_assoc]
    _ = ((eigbasis hH * Matrix.diagonal (eigvals hH)) * star (eigbasis hH)).trace := by
          rw [Matrix.trace_mul_comm]
    _ = H.trace := by rw [← spectral_decomp hH]

theorem eigvals_le_trace {H : Matrix ι ι ℝ} (hH : H.PosDef) (i : ι) :
    eigvals hH i ≤ H.trace := by
  rw [← sum_eigvals_eq_trace hH]
  exact Finset.single_le_sum (fun j _ ↦ eigvals_nonneg hH j) (Finset.mem_univ i)

omit [DecidableEq ι] in
theorem trace_pos_of_posDef [Nonempty ι] {H : Matrix ι ι ℝ} (hH : H.PosDef) :
    0 < H.trace := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact lt_of_lt_of_le (eigvals_pos hH i₀) (eigvals_le_trace hH i₀)

/-- Rotated iterate second-moment matrix `M = Qᴴ Σ Q` in the eigenbasis of `H`. -/
noncomputable def rotateCov {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (Sigma : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  star (eigbasis hH) * Sigma * eigbasis hH

theorem rotateCov_def {H : Matrix ι ι ℝ} (hH : H.PosDef) (Sigma : Matrix ι ι ℝ) :
    rotateCov hH Sigma = star (eigbasis hH) * Sigma * eigbasis hH := rfl

/-- Diagonal entries `m = diag(Qᴴ Σ Q)` of the rotated iterate covariance matrix. -/
noncomputable def diagIterates {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (Sigma : Matrix ι ι ℝ) : ι → ℝ :=
  Matrix.diag (rotateCov hH Sigma)

theorem diagIterates_def {H : Matrix ι ι ℝ} (hH : H.PosDef) (Sigma : Matrix ι ι ℝ) :
    diagIterates hH Sigma = Matrix.diag (rotateCov hH Sigma) := rfl

theorem excessRiskOfCov_eq_excessRiskDiag {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (Sigma : Matrix ι ι ℝ) :
    excessRiskOfCov H Sigma = excessRiskDiag (eigvals hH) (diagIterates hH Sigma) := by
  rw [excessRiskOfCov_def, excessRiskDiag_def]
  congr 1
  calc
    (H * Sigma).trace
      = (eigbasis hH * Matrix.diagonal (eigvals hH) * star (eigbasis hH) * Sigma).trace := by
          rw [← spectral_decomp hH]
    _ = (eigbasis hH * (Matrix.diagonal (eigvals hH) * (star (eigbasis hH) * Sigma))).trace := by
          simp [Matrix.mul_assoc]
    _ = ((Matrix.diagonal (eigvals hH) * (star (eigbasis hH) * Sigma)) * eigbasis hH).trace := by
          rw [Matrix.trace_mul_comm]
    _ = (Matrix.diagonal (eigvals hH) * rotateCov hH Sigma).trace := by
          simp [rotateCov, Matrix.mul_assoc]
    _ = ∑ i, eigvals hH i * diagIterates hH Sigma i := by
          simp [Matrix.trace, Matrix.diag, diagIterates]

end Spectral

end RiskAndEigenbasis

section SGDRecursions

variable {ι : Type*} [Fintype ι]

/-- Single-step covariance matrix recursion for mini-batch SGD on Gaussian linear regression:
`Σ' = Σ - η Σ H - η H Σ + η^2 (1 + 1/B) H Σ H + (η^2 / B) Tr(H Σ) H + (η^2 σ^2 / B) H`. -/
noncomputable def sgdCovStep (H : Matrix ι ι ℝ) (sigmaSq eta B : ℝ)
    (Sigma : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Sigma - eta • (Sigma * H) - eta • (H * Sigma) +
    (eta ^ 2 * (1 + 1 / B)) • (H * Sigma * H) +
    ((eta ^ 2 / B) * (H * Sigma).trace) • H +
    (eta ^ 2 * sigmaSq / B) • H

theorem sgdCovStep_def (H : Matrix ι ι ℝ) (sigmaSq eta B : ℝ) (Sigma : Matrix ι ι ℝ) :
    sgdCovStep H sigmaSq eta B Sigma =
      Sigma - eta • (Sigma * H) - eta • (H * Sigma) +
        (eta ^ 2 * (1 + 1 / B)) • (H * Sigma * H) +
        ((eta ^ 2 / B) * (H * Sigma).trace) • H +
        (eta ^ 2 * sigmaSq / B) • H := rfl

section SpectralRecursion

variable [DecidableEq ι]

/-- Single-step covariance recursion in the diagonalized eigenbasis with spectrum `λ`. -/
noncomputable def rotatedCovStep (lam : ι → ℝ) (sigmaSq eta B : ℝ)
    (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  let L := Matrix.diagonal lam
  M - eta • (M * L) - eta • (L * M) +
    (eta ^ 2 * (1 + 1 / B)) • (L * M * L) +
    ((eta ^ 2 / B) * (L * M).trace) • L +
    (eta ^ 2 * sigmaSq / B) • L

theorem rotatedCovStep_def (lam : ι → ℝ) (sigmaSq eta B : ℝ) (M : Matrix ι ι ℝ) :
    rotatedCovStep lam sigmaSq eta B M =
      M - eta • (M * Matrix.diagonal lam) - eta • (Matrix.diagonal lam * M) +
        (eta ^ 2 * (1 + 1 / B)) • (Matrix.diagonal lam * M * Matrix.diagonal lam) +
        ((eta ^ 2 / B) * (Matrix.diagonal lam * M).trace) • Matrix.diagonal lam +
        (eta ^ 2 * sigmaSq / B) • Matrix.diagonal lam := rfl

theorem rotateCov_sgdCovStep {H : Matrix ι ι ℝ} (hH : H.PosDef) (sigmaSq eta B : ℝ)
    (Sigma : Matrix ι ι ℝ) :
    rotateCov hH (sgdCovStep H sigmaSq eta B Sigma) =
      rotatedCovStep (eigvals hH) sigmaSq eta B (rotateCov hH Sigma) := by
  set Q := eigbasis hH
  set L := Matrix.diagonal (eigvals hH)
  have hQ1 : Q * star Q = 1 := eigbasis_mul_star hH
  have hQ2 : star Q * Q = 1 := star_mul_eigbasis hH
  have hH_eq : H = Q * L * star Q := spectral_decomp hH
  have h_rot_H : star Q * H * Q = L := by
    calc
      star Q * H * Q = star Q * (Q * L * star Q) * Q := by rw [hH_eq]
      _ = (star Q * Q) * L * (star Q * Q) := by simp [Matrix.mul_assoc]
      _ = L := by rw [hQ2]; simp
  have h_rot_SH : star Q * (Sigma * H) * Q = rotateCov hH Sigma * L := by
    calc
      star Q * (Sigma * H) * Q
        = star Q * Sigma * (Q * star Q) * H * Q := by rw [hQ1]; simp [Matrix.mul_assoc]
      _ = (star Q * Sigma * Q) * (star Q * H * Q) := by simp [Matrix.mul_assoc]
      _ = rotateCov hH Sigma * L := by rw [h_rot_H]; rfl
  have h_rot_HS : star Q * (H * Sigma) * Q = L * rotateCov hH Sigma := by
    calc
      star Q * (H * Sigma) * Q
        = star Q * H * (Q * star Q) * Sigma * Q := by rw [hQ1]; simp [Matrix.mul_assoc]
      _ = (star Q * H * Q) * (star Q * Sigma * Q) := by simp [Matrix.mul_assoc]
      _ = L * rotateCov hH Sigma := by rw [h_rot_H]; rfl
  have h_rot_HSH : star Q * (H * Sigma * H) * Q = L * rotateCov hH Sigma * L := by
    calc
      star Q * (H * Sigma * H) * Q
        = star Q * (H * Sigma) * (Q * star Q) * H * Q := by rw [hQ1]; simp [Matrix.mul_assoc]
      _ = (star Q * (H * Sigma) * Q) * (star Q * H * Q) := by simp [Matrix.mul_assoc]
      _ = L * rotateCov hH Sigma * L := by rw [h_rot_HS, h_rot_H]
  have h_tr : (H * Sigma).trace = (L * rotateCov hH Sigma).trace := by
    calc
      (H * Sigma).trace = (Q * L * star Q * Sigma).trace := by rw [hH_eq]
      _ = (Q * (L * (star Q * Sigma))).trace := by simp [Matrix.mul_assoc]
      _ = ((L * (star Q * Sigma)) * Q).trace := by rw [Matrix.trace_mul_comm]
      _ = (L * rotateCov hH Sigma).trace := by simp only [rotateCov, Matrix.mul_assoc]; rfl
  simp only [rotateCov_def, sgdCovStep_def, rotatedCovStep_def,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  rw [h_rot_SH, h_rot_HS, h_rot_HSH, h_rot_H, h_tr]
  rfl

end SpectralRecursion

/-- Linear transition operator `A(η, B)` on the diagonal iterate vector `m` in the eigenbasis:
`(A m)_i = (1 - 2 η λ_i + η^2 (1 + 1/B) λ_i^2) m_i + (η^2 / B) ⟨λ, m⟩ λ_i`. -/
noncomputable def sgdDiagOperator (lam : ι → ℝ) (eta B : ℝ) (m : ι → ℝ) (i : ι) : ℝ :=
  (1 - 2 * eta * lam i + eta ^ 2 * (1 + 1 / B) * lam i ^ 2) * m i +
    (eta ^ 2 / B) * (∑ j, lam j * m j) * lam i

theorem sgdDiagOperator_apply (lam : ι → ℝ) (eta B : ℝ) (m : ι → ℝ) (i : ι) :
    sgdDiagOperator lam eta B m i =
      (1 - 2 * eta * lam i + eta ^ 2 * (1 + 1 / B) * lam i ^ 2) * m i +
        (eta ^ 2 / B) * (∑ j, lam j * m j) * lam i := rfl

/-- Single-step diagonal iterate update `m_{t+1} = A(η, B) m_t + (η^2 σ^2 / B) λ`. -/
noncomputable def sgdDiagStep (lam : ι → ℝ) (sigmaSq eta B : ℝ) (m : ι → ℝ) (i : ι) : ℝ :=
  sgdDiagOperator lam eta B m i + (eta ^ 2 * sigmaSq / B) * lam i

@[simp]
theorem sgdDiagStep_apply (lam : ι → ℝ) (sigmaSq eta B : ℝ) (m : ι → ℝ) (i : ι) :
    sgdDiagStep lam sigmaSq eta B m i =
      sgdDiagOperator lam eta B m i + (eta ^ 2 * sigmaSq / B) * lam i := rfl

theorem diag_rotatedCovStep_eq_sgdDiagStep [DecidableEq ι] (lam : ι → ℝ) (sigmaSq eta B : ℝ)
    (M : Matrix ι ι ℝ) :
    Matrix.diag (rotatedCovStep lam sigmaSq eta B M) =
      sgdDiagStep lam sigmaSq eta B (Matrix.diag M) := by
  ext i
  simp only [Matrix.diag, rotatedCovStep_def, sgdDiagStep_apply, sgdDiagOperator_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.trace]
  ring

theorem diagIterates_sgdCovStep [DecidableEq ι] {H : Matrix ι ι ℝ} (hH : H.PosDef)
    (sigmaSq eta B : ℝ) (Sigma : Matrix ι ι ℝ) :
    diagIterates hH (sgdCovStep H sigmaSq eta B Sigma) =
      sgdDiagStep (eigvals hH) sigmaSq eta B (diagIterates hH Sigma) := by
  rw [diagIterates_def, rotateCov_sgdCovStep, diag_rotatedCovStep_eq_sgdDiagStep, diagIterates_def]

theorem sgdDiagOperator_add (lam : ι → ℝ) (eta B : ℝ) (m₁ m₂ : ι → ℝ) :
    sgdDiagOperator lam eta B (m₁ + m₂) =
      sgdDiagOperator lam eta B m₁ + sgdDiagOperator lam eta B m₂ := by
  ext i
  simp only [Pi.add_apply, sgdDiagOperator_apply, mul_add, Finset.sum_add_distrib]
  ring

theorem sgdDiagStep_eq_operator_add_noise (lam : ι → ℝ) (sigmaSq eta B : ℝ) (m : ι → ℝ) :
    sgdDiagStep lam sigmaSq eta B m =
      sgdDiagOperator lam eta B m + fun i ↦ (eta ^ 2 * sigmaSq / B) * lam i := rfl

theorem sgdDiagOperator_nonneg {lam m : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) (hm : ∀ i, 0 ≤ m i)
    {eta B : ℝ} (hB : 0 < B) (i : ι) :
    0 ≤ sgdDiagOperator lam eta B m i := by
  rw [sgdDiagOperator_apply]
  have hquad : 1 - 2 * eta * lam i + eta ^ 2 * (1 + 1 / B) * lam i ^ 2 =
      (1 - eta * lam i) ^ 2 + (eta ^ 2 / B) * lam i ^ 2 := by ring
  rw [hquad]
  have h1 : 0 ≤ ((1 - eta * lam i) ^ 2 + (eta ^ 2 / B) * lam i ^ 2) * m i :=
    mul_nonneg
      (add_nonneg (sq_nonneg _) (mul_nonneg (div_nonneg (sq_nonneg _) hB.le) (sq_nonneg _)))
      (hm i)
  have h2 : 0 ≤ (eta ^ 2 / B) * (∑ j, lam j * m j) * lam i :=
    mul_nonneg
      (mul_nonneg (div_nonneg (sq_nonneg _) hB.le)
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hlam j) (hm j)))
      (hlam i)
  exact add_nonneg h1 h2

theorem sgdDiagStep_nonneg {lam m : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) (hm : ∀ i, 0 ≤ m i)
    {sigmaSq eta B : ℝ} (hsigma : 0 ≤ sigmaSq) (hB : 0 < B) (i : ι) :
    0 ≤ sgdDiagStep lam sigmaSq eta B m i := by
  rw [sgdDiagStep_apply]
  exact add_nonneg (sgdDiagOperator_nonneg hlam hm hB i)
    (mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) hsigma) hB.le) (hlam i))

/-- Diagonal iterate vector `m_t` after `t` constant-schedule SGD steps starting from `m_0`. -/
noncomputable def sgdDiagIterate (lam : ι → ℝ) (sigmaSq eta B : ℝ) (m0 : ι → ℝ) : ℕ → ι → ℝ
  | 0 => m0
  | t + 1 => sgdDiagStep lam sigmaSq eta B (sgdDiagIterate lam sigmaSq eta B m0 t)

@[simp]
theorem sgdDiagIterate_zero (lam : ι → ℝ) (sigmaSq eta B : ℝ) (m0 : ι → ℝ) :
    sgdDiagIterate lam sigmaSq eta B m0 0 = m0 := rfl

@[simp]
theorem sgdDiagIterate_succ (lam : ι → ℝ) (sigmaSq eta B : ℝ) (m0 : ι → ℝ) (t : ℕ) :
    sgdDiagIterate lam sigmaSq eta B m0 (t + 1) =
      sgdDiagStep lam sigmaSq eta B (sgdDiagIterate lam sigmaSq eta B m0 t) := rfl

/-- Bias iterate `A(η, B)^t m_0` after `t` constant-schedule SGD steps. -/
noncomputable def sgdDiagBias (lam : ι → ℝ) (eta B : ℝ) (m0 : ι → ℝ) : ℕ → ι → ℝ
  | 0 => m0
  | t + 1 => sgdDiagOperator lam eta B (sgdDiagBias lam eta B m0 t)

@[simp]
theorem sgdDiagBias_zero (lam : ι → ℝ) (eta B : ℝ) (m0 : ι → ℝ) :
    sgdDiagBias lam eta B m0 0 = m0 := rfl

@[simp]
theorem sgdDiagBias_succ (lam : ι → ℝ) (eta B : ℝ) (m0 : ι → ℝ) (t : ℕ) :
    sgdDiagBias lam eta B m0 (t + 1) =
      sgdDiagOperator lam eta B (sgdDiagBias lam eta B m0 t) := rfl

/-- Variance iterate `∑_{i=0}^{t-1} A(η, B)^i ((η^2 σ^2 / B) λ)` after `t` steps. -/
noncomputable def sgdDiagVariance (lam : ι → ℝ) (sigmaSq eta B : ℝ) : ℕ → ι → ℝ
  | 0 => 0
  | t + 1 => sgdDiagStep lam sigmaSq eta B (sgdDiagVariance lam sigmaSq eta B t)

@[simp]
theorem sgdDiagVariance_zero (lam : ι → ℝ) (sigmaSq eta B : ℝ) :
    sgdDiagVariance lam sigmaSq eta B 0 = 0 := rfl

@[simp]
theorem sgdDiagVariance_succ (lam : ι → ℝ) (sigmaSq eta B : ℝ) (t : ℕ) :
    sgdDiagVariance lam sigmaSq eta B (t + 1) =
      sgdDiagStep lam sigmaSq eta B (sgdDiagVariance lam sigmaSq eta B t) := rfl

/-- Exact bias-variance decomposition `m_t = m̃_t + m̄_t` of diagonal SGD iterates. -/
theorem sgdDiagIterate_eq_bias_add_variance (lam : ι → ℝ) (sigmaSq eta B : ℝ)
    (m0 : ι → ℝ) (t : ℕ) :
    sgdDiagIterate lam sigmaSq eta B m0 t =
      sgdDiagBias lam eta B m0 t + sgdDiagVariance lam sigmaSq eta B t := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [sgdDiagIterate_succ, sgdDiagBias_succ, sgdDiagVariance_succ, ih,
        sgdDiagStep_eq_operator_add_noise, sgdDiagStep_eq_operator_add_noise,
        sgdDiagOperator_add, add_assoc]

end SGDRecursions

section PhaseSchedulesAndNSGD

variable {ι : Type*} [Fintype ι]

/-- Phase-`k` learning rate `η_k = η / α^k`. -/
noncomputable def phaseLR (eta alpha : ℝ) (k : ℕ) : ℝ :=
  eta / alpha ^ k

theorem phaseLR_def (eta alpha : ℝ) (k : ℕ) :
    phaseLR eta alpha k = eta / alpha ^ k := rfl

/-- Phase-`k` batch size `B_k = B * β^k`. -/
noncomputable def phaseBatch (B beta : ℝ) (k : ℕ) : ℝ :=
  B * beta ^ k

theorem phaseBatch_def (B beta : ℝ) (k : ℕ) :
    phaseBatch B beta k = B * beta ^ k := rfl

/-- Run `steps` iterations of diagonal SGD at fixed learning rate `eta_k` and batch size `B_k`. -/
noncomputable def runSinglePhase (lam : ι → ℝ) (sigmaSq eta_k B_k : ℝ) (steps : ℕ)
    (m : ι → ℝ) : ι → ℝ :=
  (sgdDiagStep lam sigmaSq eta_k B_k)^[steps] m

theorem runSinglePhase_def (lam : ι → ℝ) (sigmaSq eta_k B_k : ℝ) (steps : ℕ) (m : ι → ℝ) :
    runSinglePhase lam sigmaSq eta_k B_k steps m =
      (sgdDiagStep lam sigmaSq eta_k B_k)^[steps] m := rfl

/-- Diagonal iterate state at the end of phase `k` (`k = 0, 1, 2, ...`) under geometric schedule
`(η_k, B_k) = (η / α^k, B * β^k)` with `steps k` steps in phase `k`. -/
noncomputable def runPhases (lam : ι → ℝ) (sigmaSq eta B alpha beta : ℝ)
    (steps : ℕ → ℕ) (m0 : ι → ℝ) : ℕ → ι → ℝ
  | 0 => runSinglePhase lam sigmaSq (phaseLR eta alpha 0) (phaseBatch B beta 0) (steps 0) m0
  | k + 1 =>
      runSinglePhase lam sigmaSq (phaseLR eta alpha (k + 1)) (phaseBatch B beta (k + 1))
        (steps (k + 1)) (runPhases lam sigmaSq eta B alpha beta steps m0 k)

@[simp]
theorem runPhases_zero (lam : ι → ℝ) (sigmaSq eta B alpha beta : ℝ)
    (steps : ℕ → ℕ) (m0 : ι → ℝ) :
    runPhases lam sigmaSq eta B alpha beta steps m0 0 =
      runSinglePhase lam sigmaSq (phaseLR eta alpha 0) (phaseBatch B beta 0) (steps 0) m0 := rfl

@[simp]
theorem runPhases_succ (lam : ι → ℝ) (sigmaSq eta B alpha beta : ℝ)
    (steps : ℕ → ℕ) (m0 : ι → ℝ) (k : ℕ) :
    runPhases lam sigmaSq eta B alpha beta steps m0 (k + 1) =
      runSinglePhase lam sigmaSq (phaseLR eta alpha (k + 1)) (phaseBatch B beta (k + 1))
        (steps (k + 1)) (runPhases lam sigmaSq eta B alpha beta steps m0 k) := rfl

/-- Every intermediate iterate within a single phase satisfies the bounded-risk condition
`(1 / 2) ⟨λ, m⟩ + σ^2 / 2 ≤ c * σ^2`. -/
def PhaseBoundedRisk (lam : ι → ℝ) (sigmaSq eta_k B_k : ℝ) (steps : ℕ)
    (m : ι → ℝ) (c : ℝ) : Prop :=
  ∀ j < steps,
    excessRiskDiag lam ((sgdDiagStep lam sigmaSq eta_k B_k)^[j] m) + sigmaSq / 2 ≤ c * sigmaSq

/-- Bounded-risk assumption across all phases `0, …, k` (Assumption `assump:non_expansive_risk`). -/
def AllPhasesBoundedRisk (lam : ι → ℝ) (sigmaSq eta B alpha beta : ℝ)
    (steps : ℕ → ℕ) (m0 : ι → ℝ) (c : ℝ) (k : ℕ) : Prop :=
  (∀ s ≤ k, PhaseBoundedRisk lam sigmaSq (phaseLR eta alpha s) (phaseBatch B beta s) (steps s)
    (match s with
      | 0 => m0
      | s' + 1 => runPhases lam sigmaSq eta B alpha beta steps m0 s') c) ∧
  excessRiskDiag lam (runPhases lam sigmaSq eta B alpha beta steps m0 k) + sigmaSq / 2 ≤ c * sigmaSq

/-- Expected squared mini-batch gradient norm `E ‖g_t‖^2` for normalized SGD on Gaussian linear
regression with covariance `H`, error second moment `Σ`, and mean error `δ = E[w_t - w★]`. -/
noncomputable def nsgdGradSecondMoment (H : Matrix ι ι ℝ) (sigmaSq B : ℝ)
    (Sigma : Matrix ι ι ℝ) (delta : ι → ℝ) : ℝ :=
  (sigmaSq / B) * H.trace +
    (1 / B) * (2 * (H * H * Sigma).trace + H.trace * (H * Sigma).trace) +
    (1 - 1 / B) * (H * H * Matrix.vecMulVec delta delta).trace

theorem nsgdGradSecondMoment_def (H : Matrix ι ι ℝ) (sigmaSq B : ℝ)
    (Sigma : Matrix ι ι ℝ) (delta : ι → ℝ) :
    nsgdGradSecondMoment H sigmaSq B Sigma delta =
      (sigmaSq / B) * H.trace +
        (1 / B) * (2 * (H * H * Sigma).trace + H.trace * (H * Sigma).trace) +
        (1 - 1 / B) * (H * H * Matrix.vecMulVec delta delta).trace := rfl

/-- Mean gradient squared norm component `mathtt{mean} = Tr(H^2 δ δ^⊤)` (independent of `B`). -/
noncomputable def nsgdMeanTerm (H : Matrix ι ι ℝ) (delta : ι → ℝ) : ℝ :=
  (H * H * Matrix.vecMulVec delta delta).trace

theorem nsgdMeanTerm_def (H : Matrix ι ι ℝ) (delta : ι → ℝ) :
    nsgdMeanTerm H delta = (H * H * Matrix.vecMulVec delta delta).trace := rfl

/-- Variance component `mathtt{variance}` of `E ‖g_t‖^2` scaling as `O(1 / B)`. -/
noncomputable def nsgdVarTerm (H : Matrix ι ι ℝ) (sigmaSq B : ℝ)
    (Sigma : Matrix ι ι ℝ) (delta : ι → ℝ) : ℝ :=
  (1 / B) * (2 * (H * H * Sigma).trace + H.trace * (H * Sigma).trace + sigmaSq * H.trace -
    (H * H * Matrix.vecMulVec delta delta).trace)

theorem nsgdVarTerm_def (H : Matrix ι ι ℝ) (sigmaSq B : ℝ)
    (Sigma : Matrix ι ι ℝ) (delta : ι → ℝ) :
    nsgdVarTerm H sigmaSq B Sigma delta =
      (1 / B) * (2 * (H * H * Sigma).trace + H.trace * (H * Sigma).trace + sigmaSq * H.trace -
        (H * H * Matrix.vecMulVec delta delta).trace) := rfl

/-- Exact decomposition `E ‖g_t‖^2 = mean + variance`. -/
theorem nsgdGradSecondMoment_eq_mean_add_var (H : Matrix ι ι ℝ) (sigmaSq B : ℝ)
    (Sigma : Matrix ι ι ℝ) (delta : ι → ℝ) :
    nsgdGradSecondMoment H sigmaSq B Sigma delta =
      nsgdMeanTerm H delta + nsgdVarTerm H sigmaSq B Sigma delta := by
  rw [nsgdGradSecondMoment_def, nsgdMeanTerm_def, nsgdVarTerm_def]
  ring

/-- Effective SGD learning rate `η / √(E ‖g_t‖^2)` of normalized SGD. -/
noncomputable def nsgdEffectiveLR (eta gradSq : ℝ) : ℝ :=
  eta / Real.sqrt gradSq

theorem nsgdEffectiveLR_def (eta gradSq : ℝ) :
    nsgdEffectiveLR eta gradSq = eta / Real.sqrt gradSq := rfl

/-- Variance-dominated regime `E ‖g_t‖^2 = (σ^2 / B_k) Tr(H)` (Assumption
`assump:additive_noise_dominates` in its normalized form `arxiv.tex:732`). -/
def IsVarianceDominated (trH sigmaSq : ℝ) (B : ℕ → ℝ) (gradSq : ℕ → ℕ → ℝ) : Prop :=
  ∀ k j, gradSq k j = (sigmaSq / B k) * trH

/-- Single-phase normalized SGD iteration with step-dependent expected gradient squared norms
`gradSq_j`. -/
noncomputable def runNSGDSinglePhase (lam : ι → ℝ) (sigmaSq eta_k B_k : ℝ)
    (gradSq : ℕ → ℝ) : ℕ → (ι → ℝ) → (ι → ℝ)
  | 0, m => m
  | j + 1, m =>
      sgdDiagStep lam sigmaSq (nsgdEffectiveLR eta_k (gradSq j)) B_k
        (runNSGDSinglePhase lam sigmaSq eta_k B_k gradSq j m)

@[simp]
theorem runNSGDSinglePhase_zero (lam : ι → ℝ) (sigmaSq eta_k B_k : ℝ)
    (gradSq : ℕ → ℝ) (m : ι → ℝ) :
    runNSGDSinglePhase lam sigmaSq eta_k B_k gradSq 0 m = m := rfl

@[simp]
theorem runNSGDSinglePhase_succ (lam : ι → ℝ) (sigmaSq eta_k B_k : ℝ)
    (gradSq : ℕ → ℝ) (j : ℕ) (m : ι → ℝ) :
    runNSGDSinglePhase lam sigmaSq eta_k B_k gradSq (j + 1) m =
      sgdDiagStep lam sigmaSq (nsgdEffectiveLR eta_k (gradSq j)) B_k
        (runNSGDSinglePhase lam sigmaSq eta_k B_k gradSq j m) := rfl

/-- Phase-indexed normalized SGD trajectory at the end of phase `k`. -/
noncomputable def runNSGDPhases (lam : ι → ℝ) (sigmaSq eta B alpha beta : ℝ)
    (steps : ℕ → ℕ) (gradSq : ℕ → ℕ → ℝ) (m0 : ι → ℝ) : ℕ → ι → ℝ
  | 0 =>
      runNSGDSinglePhase lam sigmaSq (phaseLR eta alpha 0) (phaseBatch B beta 0) (gradSq 0)
        (steps 0) m0
  | k + 1 =>
      runNSGDSinglePhase lam sigmaSq (phaseLR eta alpha (k + 1)) (phaseBatch B beta (k + 1))
        (gradSq (k + 1)) (steps (k + 1))
        (runNSGDPhases lam sigmaSq eta B alpha beta steps gradSq m0 k)

@[simp]
theorem runNSGDPhases_zero (lam : ι → ℝ) (sigmaSq eta B alpha beta : ℝ)
    (steps : ℕ → ℕ) (gradSq : ℕ → ℕ → ℝ) (m0 : ι → ℝ) :
    runNSGDPhases lam sigmaSq eta B alpha beta steps gradSq m0 0 =
      runNSGDSinglePhase lam sigmaSq (phaseLR eta alpha 0) (phaseBatch B beta 0) (gradSq 0)
        (steps 0) m0 := rfl

@[simp]
theorem runNSGDPhases_succ (lam : ι → ℝ) (sigmaSq eta B alpha beta : ℝ)
    (steps : ℕ → ℕ) (gradSq : ℕ → ℕ → ℝ) (m0 : ι → ℝ) (k : ℕ) :
    runNSGDPhases lam sigmaSq eta B alpha beta steps gradSq m0 (k + 1) =
      runNSGDSinglePhase lam sigmaSq (phaseLR eta alpha (k + 1)) (phaseBatch B beta (k + 1))
        (gradSq (k + 1)) (steps (k + 1))
        (runNSGDPhases lam sigmaSq eta B alpha beta steps gradSq m0 k) := rfl

end PhaseSchedulesAndNSGD

end Papers.arxiv_2510_14717
