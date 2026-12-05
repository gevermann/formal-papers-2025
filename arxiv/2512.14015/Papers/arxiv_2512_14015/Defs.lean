module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Limin Xu, Zhen Huang, Zhennan Zhou, "Frozen
   Gaussian sampling algorithms for simulating Markovian open quantum systems in the
   semiclassical regime", arXiv:2512.14015 (v1), https://arxiv.org/abs/2512.14015v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Probability.Density

/-!
# Core Definitions for Frozen Gaussian Sampling of Wigner-Fokker-Planck Equations

This module defines the fundamental phase-space matrices, dissipative coefficients, Gaussian
wavepackets, sampling measures, and Monte Carlo root-mean-square error functional used in the
formalization of Xu, Huang, and Zhou (`arXiv:2512.14015v1`), developed under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2512_14015.dissipativeAlpha`, `dissipativeBeta`, `dissipativeGamma`:
  dissipative coefficients determined by the Lindblad jump operator parameters
  (`eq:dissipative_coeffs`).
* `Papers.arxiv_2512_14015.gammaOneMatrix`, `gammaTwoMatrix`, `diffusionBMatrix`,
  `lambShiftTildeMatrix`, `hamiltonianCMatrix`, `lyapunovDriftMatrix`, `diffusionDiffMatrix`:
  phase-space `2n × 2n` block matrices on `Fin n ⊕ Fin n` (`eq:Gamma_matrices`–`eq:C_matrix_def`).
* `Papers.arxiv_2512_14015.phaseSpaceQuadForm`, `gaussianWavepacket`, `initialWignerPDF`,
  `epsilonScaledKernel`, `samplingPDF`, `samplingMeasure`, `wavepacketMeasure`, `packetObservable`,
  `sampleMeanEstimator`, `monteCarloRMSE`: quadratic form (`eq:quadratic_form_T_general`),
  initial Wigner Gaussian density (`eq: Gaussian initial value`), `ε`-scaled kernel
  (`eq:epsilon_scaled_kernel`), sampling distribution (`eq:initial_Gaussian_distribution`),
  single-sample wavepacket (`eq:wigner_function_for_single_sample`), and Monte Carlo RMSE
  (`eq:rmse_error_definition`).

## Main results

* `Papers.arxiv_2512_14015.norm_sq_dissipativeGamma_le` and `sq_re_dissipativeGamma_le`:
  Cauchy-Schwarz bounds for the dissipative cross coefficients.
* `Papers.arxiv_2512_14015.posSemidef_diffusionDiffMatrix` and
  `posSemidef_diffusionDiffMatrix_of_jumpOperators`: positive semidefiniteness of `B - Γ₁`.
* `Papers.arxiv_2512_14015.gaussianWavepacket_eq_multivariateGaussianPDFReal` and
  `packetObservable_eq_integral_pdf`: identification of normalized Gaussian wavepackets and their
  observables with multivariate Gaussian densities and expectations.
-/

public section

namespace Papers.arxiv_2512_14015

open scoped Matrix

/-! ### Dissipative coefficients (`eq:dissipative_coeffs`) -/

/-- Dissipative diffusion coefficient `α_k = ∑_ν |a_{kν}|²` (`eq:dissipative_coeffs`). -/
noncomputable def dissipativeAlpha {n nNu : ℕ} (a : Fin n → Fin nNu → ℂ) (k : Fin n) : ℝ :=
  ∑ ν, ‖a k ν‖ ^ 2

/-- Dissipative diffusion coefficient `β_k = ∑_ν |b_{kν}|²` (`eq:dissipative_coeffs`). -/
noncomputable def dissipativeBeta {n nNu : ℕ} (b : Fin n → Fin nNu → ℂ) (k : Fin n) : ℝ :=
  ∑ ν, ‖b k ν‖ ^ 2

/-- Dissipative cross coefficient `γ_k = ∑_ν a_{kν} \bar{b}_{kν}` (`eq:dissipative_coeffs`). -/
noncomputable def dissipativeGamma {n nNu : ℕ} (a b : Fin n → Fin nNu → ℂ) (k : Fin n) : ℂ :=
  ∑ ν, a k ν * starRingEnd ℂ (b k ν)

theorem dissipativeAlpha_def {n nNu : ℕ} (a : Fin n → Fin nNu → ℂ) :
    dissipativeAlpha a = fun k ↦ ∑ ν, ‖a k ν‖ ^ 2 :=
  (rfl)

@[simp]
theorem dissipativeAlpha_apply {n nNu : ℕ} (a : Fin n → Fin nNu → ℂ) (k : Fin n) :
    dissipativeAlpha a k = ∑ ν, ‖a k ν‖ ^ 2 :=
  (rfl)

theorem dissipativeBeta_def {n nNu : ℕ} (b : Fin n → Fin nNu → ℂ) :
    dissipativeBeta b = fun k ↦ ∑ ν, ‖b k ν‖ ^ 2 :=
  (rfl)

@[simp]
theorem dissipativeBeta_apply {n nNu : ℕ} (b : Fin n → Fin nNu → ℂ) (k : Fin n) :
    dissipativeBeta b k = ∑ ν, ‖b k ν‖ ^ 2 :=
  (rfl)

theorem dissipativeGamma_def {n nNu : ℕ} (a b : Fin n → Fin nNu → ℂ) :
    dissipativeGamma a b = fun k ↦ ∑ ν, a k ν * starRingEnd ℂ (b k ν) :=
  (rfl)

@[simp]
theorem dissipativeGamma_apply {n nNu : ℕ} (a b : Fin n → Fin nNu → ℂ) (k : Fin n) :
    dissipativeGamma a b k = ∑ ν, a k ν * starRingEnd ℂ (b k ν) :=
  (rfl)

/-- Nonnegativity of `α_k`. -/
theorem dissipativeAlpha_nonneg {n nNu : ℕ} (a : Fin n → Fin nNu → ℂ) (k : Fin n) :
    0 ≤ dissipativeAlpha a k := by
  rw [dissipativeAlpha_apply]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of `β_k`. -/
theorem dissipativeBeta_nonneg {n nNu : ℕ} (b : Fin n → Fin nNu → ℂ) (k : Fin n) :
    0 ≤ dissipativeBeta b k := by
  rw [dissipativeBeta_apply]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Cauchy-Schwarz inequality `‖γ_k‖² ≤ α_k β_k` for jump-operator coefficients. -/
theorem norm_sq_dissipativeGamma_le {n nNu : ℕ} (a b : Fin n → Fin nNu → ℂ) (k : Fin n) :
    ‖dissipativeGamma a b k‖ ^ 2 ≤ dissipativeAlpha a k * dissipativeBeta b k := by
  rw [dissipativeGamma_apply, dissipativeAlpha_apply, dissipativeBeta_apply]
  have htri : ‖∑ ν, a k ν * starRingEnd ℂ (b k ν)‖ ≤ ∑ ν, ‖a k ν‖ * ‖b k ν‖ := by
    refine (norm_sum_le _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [norm_mul, Complex.norm_conj]
  have hsq : ‖∑ ν, a k ν * starRingEnd ℂ (b k ν)‖ ^ 2 ≤ (∑ ν, ‖a k ν‖ * ‖b k ν‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  exact hsq.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun ν ↦ ‖a k ν‖) (fun ν ↦ ‖b k ν‖))

/-- Real-part Cauchy-Schwarz bound `(Re γ_k)² ≤ α_k β_k`. -/
theorem sq_re_dissipativeGamma_le {n nNu : ℕ} (a b : Fin n → Fin nNu → ℂ) (k : Fin n) :
    (dissipativeGamma a b k).re ^ 2 ≤ dissipativeAlpha a k * dissipativeBeta b k := by
  have hre : (dissipativeGamma a b k).re ^ 2 ≤ ‖dissipativeGamma a b k‖ ^ 2 := by
    have habs : |(dissipativeGamma a b k).re| ≤ ‖dissipativeGamma a b k‖ :=
      Complex.abs_re_le_norm _
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  exact hre.trans (norm_sq_dissipativeGamma_le a b k)

/-! ### Phase-space block matrices (`eq:Gamma_matrices`–`eq:C_matrix_def`) -/

/-- Phase-space matrix `Γ₁ = [[0, Re Γ], [Re Γ, 0]]` (`eq:Gamma_matrices`). -/
noncomputable def gammaOneMatrix {n : ℕ} (γ : Fin n → ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 (Matrix.diagonal fun k ↦ (γ k).re)
    (Matrix.diagonal fun k ↦ (γ k).re) 0

/-- Phase-space matrix `Γ₂ = [[-Im Γ, 0], [0, -Im Γ]]` (`eq:Gamma_matrices`). -/
noncomputable def gammaTwoMatrix {n : ℕ} (γ : Fin n → ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (Matrix.diagonal fun k ↦ -(γ k).im) 0 0
    (Matrix.diagonal fun k ↦ -(γ k).im)

/-- Phase-space diffusion matrix `B = [[diag β, 0], [0, diag α]]`. -/
noncomputable def diffusionBMatrix {n : ℕ} (α β : Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (Matrix.diagonal β) 0 0 (Matrix.diagonal α)

/-- Lamb-shift block matrix `\widetilde{M} = [[-M, 0], [0, M]]`. -/
noncomputable def lambShiftTildeMatrix {n : ℕ} (μ : Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (Matrix.diagonal fun k ↦ -μ k) 0 0 (Matrix.diagonal μ)

/-- Hamiltonian block matrix `C = [[0, I], [-H, 0]]` (`eq:C_matrix_def`). -/
noncomputable def hamiltonianCMatrix {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ) (-H) 0

/-- Differential Lyapunov drift matrix `-(Γ₂ + \widetilde{M} - C)`. -/
noncomputable def lyapunovDriftMatrix {n : ℕ} (γ : Fin n → ℂ) (μ : Fin n → ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  -(gammaTwoMatrix γ + lambShiftTildeMatrix μ - hamiltonianCMatrix H)

/-- Differential Lyapunov diffusion matrix `B - Γ₁`. -/
noncomputable def diffusionDiffMatrix {n : ℕ} (α β : Fin n → ℝ) (γ : Fin n → ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  diffusionBMatrix α β - gammaOneMatrix γ

theorem gammaOneMatrix_def {n : ℕ} (γ : Fin n → ℂ) :
    gammaOneMatrix γ =
      Matrix.fromBlocks 0 (Matrix.diagonal fun k ↦ (γ k).re)
        (Matrix.diagonal fun k ↦ (γ k).re) 0 :=
  (rfl)

theorem gammaTwoMatrix_def {n : ℕ} (γ : Fin n → ℂ) :
    gammaTwoMatrix γ =
      Matrix.fromBlocks (Matrix.diagonal fun k ↦ -(γ k).im) 0 0
        (Matrix.diagonal fun k ↦ -(γ k).im) :=
  (rfl)

theorem diffusionBMatrix_def {n : ℕ} (α β : Fin n → ℝ) :
    diffusionBMatrix α β =
      Matrix.fromBlocks (Matrix.diagonal β) 0 0 (Matrix.diagonal α) :=
  (rfl)

theorem lambShiftTildeMatrix_def {n : ℕ} (μ : Fin n → ℝ) :
    lambShiftTildeMatrix μ =
      Matrix.fromBlocks (Matrix.diagonal fun k ↦ -μ k) 0 0 (Matrix.diagonal μ) :=
  (rfl)

theorem hamiltonianCMatrix_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) :
    hamiltonianCMatrix H = Matrix.fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ) (-H) 0 :=
  (rfl)

theorem lyapunovDriftMatrix_def {n : ℕ} (γ : Fin n → ℂ) (μ : Fin n → ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) :
    lyapunovDriftMatrix γ μ H =
      -(gammaTwoMatrix γ + lambShiftTildeMatrix μ - hamiltonianCMatrix H) :=
  (rfl)

theorem diffusionDiffMatrix_def {n : ℕ} (α β : Fin n → ℝ) (γ : Fin n → ℂ) :
    diffusionDiffMatrix α β γ = diffusionBMatrix α β - gammaOneMatrix γ :=
  (rfl)

@[simp]
theorem gammaOneMatrix_inl_inl {n : ℕ} (γ : Fin n → ℂ) (i j : Fin n) :
    gammaOneMatrix γ (Sum.inl i) (Sum.inl j) = 0 :=
  (rfl)

@[simp]
theorem gammaOneMatrix_inl_inr {n : ℕ} (γ : Fin n → ℂ) (i j : Fin n) :
    gammaOneMatrix γ (Sum.inl i) (Sum.inr j) = if i = j then (γ i).re else 0 := by
  simp [gammaOneMatrix_def, Matrix.diagonal_apply]

@[simp]
theorem gammaOneMatrix_inr_inl {n : ℕ} (γ : Fin n → ℂ) (i j : Fin n) :
    gammaOneMatrix γ (Sum.inr i) (Sum.inl j) = if i = j then (γ i).re else 0 := by
  simp [gammaOneMatrix_def, Matrix.diagonal_apply]

@[simp]
theorem gammaOneMatrix_inr_inr {n : ℕ} (γ : Fin n → ℂ) (i j : Fin n) :
    gammaOneMatrix γ (Sum.inr i) (Sum.inr j) = 0 :=
  (rfl)

@[simp]
theorem gammaTwoMatrix_inl_inl {n : ℕ} (γ : Fin n → ℂ) (i j : Fin n) :
    gammaTwoMatrix γ (Sum.inl i) (Sum.inl j) = if i = j then -(γ i).im else 0 := by
  simp [gammaTwoMatrix_def, Matrix.diagonal_apply]

@[simp]
theorem gammaTwoMatrix_inl_inr {n : ℕ} (γ : Fin n → ℂ) (i j : Fin n) :
    gammaTwoMatrix γ (Sum.inl i) (Sum.inr j) = 0 :=
  (rfl)

@[simp]
theorem gammaTwoMatrix_inr_inl {n : ℕ} (γ : Fin n → ℂ) (i j : Fin n) :
    gammaTwoMatrix γ (Sum.inr i) (Sum.inl j) = 0 :=
  (rfl)

@[simp]
theorem gammaTwoMatrix_inr_inr {n : ℕ} (γ : Fin n → ℂ) (i j : Fin n) :
    gammaTwoMatrix γ (Sum.inr i) (Sum.inr j) = if i = j then -(γ i).im else 0 := by
  simp [gammaTwoMatrix_def, Matrix.diagonal_apply]

@[simp]
theorem diffusionBMatrix_inl_inl {n : ℕ} (α β : Fin n → ℝ) (i j : Fin n) :
    diffusionBMatrix α β (Sum.inl i) (Sum.inl j) = if i = j then β i else 0 := by
  simp [diffusionBMatrix_def, Matrix.diagonal_apply]

@[simp]
theorem diffusionBMatrix_inl_inr {n : ℕ} (α β : Fin n → ℝ) (i j : Fin n) :
    diffusionBMatrix α β (Sum.inl i) (Sum.inr j) = 0 :=
  (rfl)

@[simp]
theorem diffusionBMatrix_inr_inl {n : ℕ} (α β : Fin n → ℝ) (i j : Fin n) :
    diffusionBMatrix α β (Sum.inr i) (Sum.inl j) = 0 :=
  (rfl)

@[simp]
theorem diffusionBMatrix_inr_inr {n : ℕ} (α β : Fin n → ℝ) (i j : Fin n) :
    diffusionBMatrix α β (Sum.inr i) (Sum.inr j) = if i = j then α i else 0 := by
  simp [diffusionBMatrix_def, Matrix.diagonal_apply]

@[simp]
theorem lambShiftTildeMatrix_inl_inl {n : ℕ} (μ : Fin n → ℝ) (i j : Fin n) :
    lambShiftTildeMatrix μ (Sum.inl i) (Sum.inl j) = if i = j then -μ i else 0 := by
  simp [lambShiftTildeMatrix_def, Matrix.diagonal_apply]

@[simp]
theorem lambShiftTildeMatrix_inl_inr {n : ℕ} (μ : Fin n → ℝ) (i j : Fin n) :
    lambShiftTildeMatrix μ (Sum.inl i) (Sum.inr j) = 0 :=
  (rfl)

@[simp]
theorem lambShiftTildeMatrix_inr_inl {n : ℕ} (μ : Fin n → ℝ) (i j : Fin n) :
    lambShiftTildeMatrix μ (Sum.inr i) (Sum.inl j) = 0 :=
  (rfl)

@[simp]
theorem lambShiftTildeMatrix_inr_inr {n : ℕ} (μ : Fin n → ℝ) (i j : Fin n) :
    lambShiftTildeMatrix μ (Sum.inr i) (Sum.inr j) = if i = j then μ i else 0 := by
  simp [lambShiftTildeMatrix_def, Matrix.diagonal_apply]

@[simp]
theorem hamiltonianCMatrix_inl_inl {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    hamiltonianCMatrix H (Sum.inl i) (Sum.inl j) = 0 :=
  (rfl)

@[simp]
theorem hamiltonianCMatrix_inl_inr {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    hamiltonianCMatrix H (Sum.inl i) (Sum.inr j) = if i = j then 1 else 0 := by
  simp [hamiltonianCMatrix_def, Matrix.one_apply]

@[simp]
theorem hamiltonianCMatrix_inr_inl {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    hamiltonianCMatrix H (Sum.inr i) (Sum.inl j) = -H i j :=
  (rfl)

@[simp]
theorem hamiltonianCMatrix_inr_inr {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    hamiltonianCMatrix H (Sum.inr i) (Sum.inr j) = 0 :=
  (rfl)

@[simp]
theorem lyapunovDriftMatrix_inl_inl {n : ℕ} (γ : Fin n → ℂ) (μ : Fin n → ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    lyapunovDriftMatrix γ μ H (Sum.inl i) (Sum.inl j) =
      if i = j then (γ i).im + μ i else 0 := by
  simp only [lyapunovDriftMatrix_def, Matrix.neg_apply, Matrix.sub_apply, Matrix.add_apply,
    gammaTwoMatrix_inl_inl, lambShiftTildeMatrix_inl_inl, hamiltonianCMatrix_inl_inl]
  split_ifs <;> ring

@[simp]
theorem lyapunovDriftMatrix_inl_inr {n : ℕ} (γ : Fin n → ℂ) (μ : Fin n → ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    lyapunovDriftMatrix γ μ H (Sum.inl i) (Sum.inr j) = if i = j then 1 else 0 := by
  simp only [lyapunovDriftMatrix_def, Matrix.neg_apply, Matrix.sub_apply, Matrix.add_apply,
    gammaTwoMatrix_inl_inr, lambShiftTildeMatrix_inl_inr, hamiltonianCMatrix_inl_inr]
  split_ifs <;> ring

@[simp]
theorem lyapunovDriftMatrix_inr_inl {n : ℕ} (γ : Fin n → ℂ) (μ : Fin n → ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    lyapunovDriftMatrix γ μ H (Sum.inr i) (Sum.inl j) = -H i j := by
  simp [lyapunovDriftMatrix_def]

@[simp]
theorem lyapunovDriftMatrix_inr_inr {n : ℕ} (γ : Fin n → ℂ) (μ : Fin n → ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    lyapunovDriftMatrix γ μ H (Sum.inr i) (Sum.inr j) =
      if i = j then (γ i).im - μ i else 0 := by
  simp only [lyapunovDriftMatrix_def, Matrix.neg_apply, Matrix.sub_apply, Matrix.add_apply,
    gammaTwoMatrix_inr_inr, lambShiftTildeMatrix_inr_inr, hamiltonianCMatrix_inr_inr]
  split_ifs <;> ring

@[simp]
theorem diffusionDiffMatrix_inl_inl {n : ℕ} (α β : Fin n → ℝ) (γ : Fin n → ℂ) (i j : Fin n) :
    diffusionDiffMatrix α β γ (Sum.inl i) (Sum.inl j) = if i = j then β i else 0 := by
  simp [diffusionDiffMatrix_def]

@[simp]
theorem diffusionDiffMatrix_inl_inr {n : ℕ} (α β : Fin n → ℝ) (γ : Fin n → ℂ) (i j : Fin n) :
    diffusionDiffMatrix α β γ (Sum.inl i) (Sum.inr j) = if i = j then -(γ i).re else 0 := by
  simp only [diffusionDiffMatrix_def, Matrix.sub_apply, diffusionBMatrix_inl_inr,
    gammaOneMatrix_inl_inr]
  split_ifs <;> ring

@[simp]
theorem diffusionDiffMatrix_inr_inl {n : ℕ} (α β : Fin n → ℝ) (γ : Fin n → ℂ) (i j : Fin n) :
    diffusionDiffMatrix α β γ (Sum.inr i) (Sum.inl j) = if i = j then -(γ i).re else 0 := by
  simp only [diffusionDiffMatrix_def, Matrix.sub_apply, diffusionBMatrix_inr_inl,
    gammaOneMatrix_inr_inl]
  split_ifs <;> ring

@[simp]
theorem diffusionDiffMatrix_inr_inr {n : ℕ} (α β : Fin n → ℝ) (γ : Fin n → ℂ) (i j : Fin n) :
    diffusionDiffMatrix α β γ (Sum.inr i) (Sum.inr j) = if i = j then α i else 0 := by
  simp [diffusionDiffMatrix_def]

theorem isSymm_gammaOneMatrix {n : ℕ} (γ : Fin n → ℂ) : (gammaOneMatrix γ).IsSymm := by
  rw [gammaOneMatrix_def, Matrix.isSymm_fromBlocks_iff]
  simp [Matrix.isSymm_zero]

theorem isSymm_gammaTwoMatrix {n : ℕ} (γ : Fin n → ℂ) : (gammaTwoMatrix γ).IsSymm := by
  rw [gammaTwoMatrix_def, Matrix.isSymm_fromBlocks_iff]
  simp [Matrix.isSymm_diagonal]

theorem isSymm_diffusionBMatrix {n : ℕ} (α β : Fin n → ℝ) : (diffusionBMatrix α β).IsSymm := by
  rw [diffusionBMatrix_def, Matrix.isSymm_fromBlocks_iff]
  simp [Matrix.isSymm_diagonal]

theorem isSymm_lambShiftTildeMatrix {n : ℕ} (μ : Fin n → ℝ) :
    (lambShiftTildeMatrix μ).IsSymm := by
  rw [lambShiftTildeMatrix_def, Matrix.isSymm_fromBlocks_iff]
  simp [Matrix.isSymm_diagonal]

theorem isSymm_diffusionDiffMatrix {n : ℕ} (α β : Fin n → ℝ) (γ : Fin n → ℂ) :
    (diffusionDiffMatrix α β γ).IsSymm := by
  rw [diffusionDiffMatrix_def]
  exact (isSymm_diffusionBMatrix α β).sub (isSymm_gammaOneMatrix γ)

theorem trace_hamiltonianCMatrix {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) :
    (hamiltonianCMatrix H).trace = 0 := by
  simp [Matrix.trace, Fintype.sum_sum_type]

theorem trace_lambShiftTildeMatrix {n : ℕ} (μ : Fin n → ℝ) :
    (lambShiftTildeMatrix μ).trace = 0 := by
  simp [Matrix.trace, Fintype.sum_sum_type]

theorem trace_gammaTwoMatrix {n : ℕ} (γ : Fin n → ℂ) :
    (gammaTwoMatrix γ).trace = -2 * ∑ k, (γ k).im := by
  simp [Matrix.trace, Fintype.sum_sum_type]
  ring

theorem transpose_lyapunovDriftMatrix {n : ℕ} (γ : Fin n → ℂ) (μ : Fin n → ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) :
    (lyapunovDriftMatrix γ μ H)ᵀ =
      -(gammaTwoMatrix γ + lambShiftTildeMatrix μ - (hamiltonianCMatrix H)ᵀ) := by
  rw [lyapunovDriftMatrix_def, Matrix.transpose_neg, Matrix.transpose_sub, Matrix.transpose_add,
    (isSymm_gammaTwoMatrix γ).eq, (isSymm_lambShiftTildeMatrix μ).eq]

theorem neg_lyapunovDriftMatrix_eq {n : ℕ} (γ : Fin n → ℂ) (μ : Fin n → ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) :
    -lyapunovDriftMatrix γ μ H =
      gammaTwoMatrix γ + lambShiftTildeMatrix μ - hamiltonianCMatrix H := by
  rw [lyapunovDriftMatrix_def, neg_neg]

theorem lyapunovDriftMatrix_neg_add_eq {n : ℕ} (γ : Fin n → ℂ) (μ : Fin n → ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) :
    lyapunovDriftMatrix γ μ H =
      -(gammaTwoMatrix γ + lambShiftTildeMatrix μ) + hamiltonianCMatrix H := by
  rw [lyapunovDriftMatrix_def, neg_sub, sub_eq_add_neg, add_comm]

theorem neg_diffusionDiffMatrix_eq {n : ℕ} (α β : Fin n → ℝ) (γ : Fin n → ℂ) :
    -diffusionDiffMatrix α β γ = gammaOneMatrix γ - diffusionBMatrix α β := by
  rw [diffusionDiffMatrix_def, neg_sub]

/-- Positive semidefiniteness of `B - Γ₁` under componentwise Cauchy-Schwarz conditions
`0 ≤ α_k`, `0 ≤ β_k`, `(Re γ_k)² ≤ α_k β_k`. -/
theorem posSemidef_diffusionDiffMatrix {n : ℕ} {α β : Fin n → ℝ} {γ : Fin n → ℂ}
    (hα : ∀ k, 0 ≤ α k) (hβ : ∀ k, 0 ≤ β k) (hγ : ∀ k, (γ k).re ^ 2 ≤ α k * β k) :
    (diffusionDiffMatrix α β γ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j
    simpa [Matrix.conjTranspose] using (isSymm_diffusionDiffMatrix α β γ).apply i j
  · intro x
    have hquad : star x ⬝ᵥ diffusionDiffMatrix α β γ *ᵥ x =
        ∑ k : Fin n, (β k * (x (Sum.inl k)) ^ 2 -
          2 * (γ k).re * x (Sum.inl k) * x (Sum.inr k) + α k * (x (Sum.inr k)) ^ 2) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
      simp only [diffusionDiffMatrix_inl_inl, diffusionDiffMatrix_inl_inr,
        diffusionDiffMatrix_inr_inl, diffusionDiffMatrix_inr_inr, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_add]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hquad]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    set u : ℝ := x (Sum.inl k)
    set v : ℝ := x (Sum.inr k)
    rcases eq_or_lt_of_le (hα k) with h0 | hpos
    · have hγ0 : (γ k).re = 0 := by
        have hsq : (γ k).re ^ 2 ≤ 0 := by simpa [← h0] using hγ k
        exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
      rw [← h0, hγ0]
      nlinarith [hβ k, sq_nonneg u]
    · have hmul : 0 ≤ α k * (β k * u ^ 2 - 2 * (γ k).re * u * v + α k * v ^ 2) := by
        nlinarith [sq_nonneg (α k * v - (γ k).re * u),
          mul_nonneg (sub_nonneg.mpr (hγ k)) (sq_nonneg u)]
      exact nonneg_of_mul_nonneg_right hmul hpos

/-- Positive semidefiniteness of `B - Γ₁` for coefficients arising from Lindblad jump operators. -/
theorem posSemidef_diffusionDiffMatrix_of_jumpOperators {n nNu : ℕ}
    (a b : Fin n → Fin nNu → ℂ) :
    (diffusionDiffMatrix (dissipativeAlpha a) (dissipativeBeta b)
      (dissipativeGamma a b)).PosSemidef :=
  posSemidef_diffusionDiffMatrix (dissipativeAlpha_nonneg a) (dissipativeBeta_nonneg b)
    (sq_re_dissipativeGamma_le a b)

/-! ### Phase-space quadratic form, Gaussian wavepacket, and sampling objects -/

/-- Phase-space quadratic form `T(y; z, S) = ⟪y - z, S⁻¹ (y - z)⟫`
(`eq:quadratic_form_T_general`). -/
noncomputable def phaseSpaceQuadForm {n : ℕ} (y z : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) : ℝ :=
  inner ℝ (y - z) (S⁻¹.toEuclideanLin (y - z))

/-- Gaussian wavepacket `A * exp(-(1 / (2 * ε)) * T(y; z, S))`
(`eq:wigner_function_for_single_sample`). -/
noncomputable def gaussianWavepacket {n : ℕ} (ε A : ℝ)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : ℝ :=
  A * Real.exp (-(1 / (2 * ε)) * phaseSpaceQuadForm y z S)

/-- Initial Gaussian Wigner density centered at `z₀` with covariance `S₀`
(`eq: Gaussian initial value`). -/
noncomputable def initialWignerPDF {n : ℕ} (z₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (S₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal z₀ S₀ y

/-- `ε`-scaled Gaussian kernel `W_ε(y; z)` (`eq:epsilon_scaled_kernel`). -/
noncomputable def epsilonScaledKernel {n : ℕ} (ε : ℝ)
    (S₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (z y : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal z (ε • S₀) y

/-- Initial wavepacket-center sampling PDF `π(z) = N(z₀, (1 - ε) S₀)`
(`eq:initial_Gaussian_distribution`). -/
noncomputable def samplingPDF {n : ℕ} (ε : ℝ) (z₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (S₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal z₀ ((1 - ε) • S₀) z

/-- Sampling probability measure `N(z₀, (1 - ε) S₀)` on phase space. -/
noncomputable def samplingMeasure {n : ℕ} (ε : ℝ) (z₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (S₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    MeasureTheory.Measure (EuclideanSpace ℝ (Fin n ⊕ Fin n)) :=
  ProbabilityTheory.multivariateGaussian z₀ ((1 - ε) • S₀)

/-- Gaussian wavepacket probability measure `N(z, ε S)` on phase space. -/
noncomputable def wavepacketMeasure {n : ℕ} (ε : ℝ) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    MeasureTheory.Measure (EuclideanSpace ℝ (Fin n ⊕ Fin n)) :=
  ProbabilityTheory.multivariateGaussian z (ε • S)

/-- Observable expectation `∫ a(y) dN(z, ε S)(y)` against a single evolved wavepacket. -/
noncomputable def packetObservable {n : ℕ} (ε : ℝ) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ) : ℝ :=
  ∫ y, a y ∂(wavepacketMeasure ε z S)

/-- Empirical sample mean `(1 / M) * ∑ j, f (z j)`. -/
noncomputable def sampleMeanEstimator {Ω : Type*} (M : ℕ) (f : Ω → ℝ) (z : Fin M → Ω) : ℝ :=
  ((M : ℝ)⁻¹) * ∑ j : Fin M, f (z j)

/-- Monte Carlo root-mean-square error (`eq:rmse_error_definition`). -/
noncomputable def monteCarloRMSE {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (M : ℕ) (f : Ω → ℝ) : ℝ :=
  Real.sqrt (∫ z : Fin M → Ω,
    (∫ w, f w ∂μ - sampleMeanEstimator M f z) ^ 2 ∂(MeasureTheory.Measure.pi fun _ : Fin M ↦ μ))

theorem phaseSpaceQuadForm_def {n : ℕ} (y z : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    phaseSpaceQuadForm y z S = inner ℝ (y - z) (S⁻¹.toEuclideanLin (y - z)) :=
  (rfl)

theorem gaussianWavepacket_def {n : ℕ} (ε A : ℝ) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    gaussianWavepacket ε A z S =
      fun y ↦ A * Real.exp (-(1 / (2 * ε)) * phaseSpaceQuadForm y z S) :=
  (rfl)

@[simp]
theorem gaussianWavepacket_apply {n : ℕ} (ε A : ℝ) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    gaussianWavepacket ε A z S y = A * Real.exp (-(1 / (2 * ε)) * phaseSpaceQuadForm y z S) :=
  (rfl)

theorem initialWignerPDF_def {n : ℕ} (z₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (S₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    initialWignerPDF z₀ S₀ =
      fun y ↦ TauCeti.Probability.multivariateGaussianPDFReal z₀ S₀ y :=
  (rfl)

@[simp]
theorem initialWignerPDF_apply {n : ℕ} (z₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (S₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    initialWignerPDF z₀ S₀ y = TauCeti.Probability.multivariateGaussianPDFReal z₀ S₀ y :=
  (rfl)

theorem epsilonScaledKernel_def {n : ℕ} (ε : ℝ)
    (S₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    epsilonScaledKernel ε S₀ z =
      fun y ↦ TauCeti.Probability.multivariateGaussianPDFReal z (ε • S₀) y :=
  (rfl)

@[simp]
theorem epsilonScaledKernel_apply {n : ℕ} (ε : ℝ)
    (S₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (z y : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    epsilonScaledKernel ε S₀ z y =
      TauCeti.Probability.multivariateGaussianPDFReal z (ε • S₀) y :=
  (rfl)

theorem samplingPDF_def {n : ℕ} (ε : ℝ) (z₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (S₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    samplingPDF ε z₀ S₀ =
      fun z ↦ TauCeti.Probability.multivariateGaussianPDFReal z₀ ((1 - ε) • S₀) z :=
  (rfl)

@[simp]
theorem samplingPDF_apply {n : ℕ} (ε : ℝ) (z₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (S₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    samplingPDF ε z₀ S₀ z =
      TauCeti.Probability.multivariateGaussianPDFReal z₀ ((1 - ε) • S₀) z :=
  (rfl)

theorem samplingMeasure_def {n : ℕ} (ε : ℝ) (z₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (S₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    samplingMeasure ε z₀ S₀ = ProbabilityTheory.multivariateGaussian z₀ ((1 - ε) • S₀) :=
  (rfl)

theorem wavepacketMeasure_def {n : ℕ} (ε : ℝ) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    wavepacketMeasure ε z S = ProbabilityTheory.multivariateGaussian z (ε • S) :=
  (rfl)

theorem packetObservable_def {n : ℕ} (ε : ℝ) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ) :
    packetObservable ε z S a = ∫ y, a y ∂(wavepacketMeasure ε z S) :=
  (rfl)

theorem sampleMeanEstimator_def {Ω : Type*} (M : ℕ) (f : Ω → ℝ) :
    sampleMeanEstimator M f = fun z ↦ ((M : ℝ)⁻¹) * ∑ j : Fin M, f (z j) :=
  (rfl)

@[simp]
theorem sampleMeanEstimator_apply {Ω : Type*} (M : ℕ) (f : Ω → ℝ) (z : Fin M → Ω) :
    sampleMeanEstimator M f z = ((M : ℝ)⁻¹) * ∑ j : Fin M, f (z j) :=
  (rfl)

theorem monteCarloRMSE_def {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (M : ℕ) (f : Ω → ℝ) :
    monteCarloRMSE μ M f = Real.sqrt (∫ z : Fin M → Ω,
      (∫ w, f w ∂μ - sampleMeanEstimator M f z) ^ 2 ∂
        (MeasureTheory.Measure.pi fun _ : Fin M ↦ μ)) :=
  (rfl)

/-- Normalized Gaussian wavepacket equals the `ε`-scaled multivariate Gaussian density. -/
theorem gaussianWavepacket_eq_multivariateGaussianPDFReal {n : ℕ} {ε A : ℝ}
    {z y : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hε : 0 < ε) (hS : S.PosDef)
    (hA : A = (2 * Real.pi * ε) ^ (-(n : ℝ)) * S.det ^ (-(1 : ℝ) / 2)) :
    gaussianWavepacket ε A z S y =
      TauCeti.Probability.multivariateGaussianPDFReal z (ε • S) y := by
  rw [gaussianWavepacket_apply, phaseSpaceQuadForm_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  have hcard : (Fintype.card (Fin n ⊕ Fin n) : ℝ) = 2 * n := by
    simp [Fintype.card_sum]
    ring
  have hdet_pos : 0 < S.det := hS.det_pos
  have hdet_smul : ((ε • S).det) ^ (-(1 : ℝ) / 2) =
      ε ^ (-(n : ℝ)) * S.det ^ (-(1 : ℝ) / 2) := by
    rw [Matrix.det_smul, Fintype.card_sum, Fintype.card_fin, ← two_mul]
    rw [Real.mul_rpow (pow_nonneg hε.le _) hdet_pos.le, ← Real.rpow_natCast ε (2 * n),
      ← Real.rpow_mul hε.le]
    congr 1
    push_cast
    ring_nf
  have hpref : (2 * Real.pi) ^ (-(Fintype.card (Fin n ⊕ Fin n) : ℝ) / 2) *
      ((ε • S).det) ^ (-(1 : ℝ) / 2) = A := by
    rw [hcard, hdet_smul, hA]
    have hpow : -(2 * (n : ℝ)) / 2 = -(n : ℝ) := by ring
    rw [hpow, ← mul_assoc, ← Real.mul_rpow (by positivity) hε.le]
  have : Invertible ε := invertibleOfNonzero hε.ne'
  have hunit : IsUnit S.det := hdet_pos.ne'.isUnit
  have hinv : (ε • S)⁻¹ = ε⁻¹ • S⁻¹ := by
    rw [Matrix.inv_smul S ε hunit, invOf_eq_inv]
  have hexp : -(1 / (2 * ε)) * inner ℝ (y - z) (S⁻¹.toEuclideanLin (y - z)) =
      -inner ℝ (y - z) ((ε • S)⁻¹.toEuclideanLin (y - z)) / 2 := by
    rw [hinv, map_smul, LinearMap.smul_apply, inner_smul_right]
    ring
  rw [hpref, hexp]

/-- Packet observable equals the Lebesgue integral against the `ε`-scaled Gaussian PDF. -/
theorem packetObservable_eq_integral_pdf {n : ℕ} {ε : ℝ}
    {z : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    {a : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    (hε : 0 < ε) (hS : S.PosDef) :
    packetObservable ε z S a =
      ∫ y, a y * TauCeti.Probability.multivariateGaussianPDFReal z (ε • S) y := by
  rw [packetObservable_def, wavepacketMeasure_def,
    TauCeti.Probability.multivariateGaussian_eq_withDensity (hS.smul hε) z]
  simp_rw [TauCeti.Probability.multivariateGaussianPDF_def]
  rw [TauCeti.Probability.integral_withDensity_ofReal
    (TauCeti.Probability.measurable_multivariateGaussianPDFReal z (ε • S)).aemeasurable
    (Filter.Eventually.of_forall
      (TauCeti.Probability.multivariateGaussianPDFReal_nonneg z (ε • S)))]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp [smul_eq_mul, mul_comm]

end Papers.arxiv_2512_14015
