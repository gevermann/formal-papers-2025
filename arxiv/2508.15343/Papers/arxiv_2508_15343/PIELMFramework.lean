/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishi Mishra, Smriti, Ganapathy
   Krishnamurthi, Balaji Srinivasan, Sundararajan Natarajan, "Eig-PIELM: A Mesh-Free Approach
   for Efficient Eigen-Analysis with Physics-Informed Extreme Learning Machines",
   arXiv:2508.15343 (v1), https://arxiv.org/abs/2508.15343, DOI:
   https://doi.org/10.1016/j.cma.2025.118674. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.GeneralizedSpectrum
public import Papers.arxiv_2508_15343.BernsteinBasis
public import Papers.arxiv_2508_15343.GoverningOperators
public import Papers.arxiv_2508_15343.PIELMLeastSquares

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Eig-PIELM Eigenvalue Collocation, Boundary Reduction, and Symmetrization

Section 3.2 (`\label{sec:eig-pielm}`–`\label{eq:final-gep}`) of `arXiv:2508.15343v1`: interior
residuals, design matrices, Fréchet/scalar stationarity, boundary-nullspace reduction, Schur–Gram
collapse, uniform-grid symmetrization, joint witness, and counterexamples.

## Main declarations

Section 3.2 (`\label{sec:eig-pielm}`–`\label{eq:final-gep}`): `eigPdeResidual`, `eigDesignA`/`S`/
`P`/`G`, `eigInteriorLoss`, `fderiv_eigInteriorLoss_left_eq_zero_iff`,
`deriv_eigInteriorLoss_right_eq_zero_iff`, `coupled_stationarity_vector_discrepancy_counterexample`,
`eigReducedG`/`S`/`P`/`A`, `eigReducedQuadratic_schur_gram`, `eigReducedCoupled_iff_final_gep`,
`exists_collocation_closure_iff_schur_eq_zero`, `exists_eigReduced_isPencilEigenbasis`,
`eigReducedCoupled_iff_final_gep_witness`, `eigContStiffness`, `uniformInteriorGrid`,
`tendsto_smul_eigReducedS_sub_transpose_atTop`,
`eigReducedQuadratic_no_nonzero_sol_clamped_bernstein`,
`eigReducedS_not_isSymm_clamped_bernstein_counterexample` (all in `Papers.arxiv_2508_15343`).

## Formalization Notes

- **Vector vs. scalar $\lambda$-stationarity (`arXiv:2508.15343v1`, l. 762)**:
  $\partial J/\partial\lambda = 0$ gives $\frac{1}{2}\beta^\top\mathcal{P}\beta =
  \lambda\beta^\top\mathcal{G}\beta$
  (`Papers.arxiv_2508_15343.deriv_eigInteriorLoss_right_eq_zero_iff`), not
  $\frac{1}{2}\mathcal{P}\beta = \lambda\mathcal{G}\beta$, refuted by
  `Papers.arxiv_2508_15343.coupled_stationarity_vector_discrepancy_counterexample`.
- **Finite-grid asymmetry & overdetermination (`arXiv:2508.15343v1`,
  ll. 773–781)**: `Papers.arxiv_2508_15343.isSymm_eigContStiffness` and
  `Papers.arxiv_2508_15343.tendsto_smul_eigReducedS_sub_transpose_atTop` hold, while
  `Papers.arxiv_2508_15343.eigReducedS_not_isSymm_clamped_bernstein_counterexample` refutes
  $\mathcal{S}_{\mathrm{red}}.\mathrm{IsSymm}$,
  `Papers.arxiv_2508_15343.eigReducedQuadratic_no_nonzero_sol_clamped_bernstein` proves `y = 0`,
  and `Papers.arxiv_2508_15343.eigReducedCoupled_iff_final_gep_witness` witnesses
  `Papers.arxiv_2508_15343.eigReducedCoupled_iff_final_gep`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_15343

open Filter MeasureTheory PaperLib Polynomial Set
open scoped InnerProductSpace Matrix Real Topology

private lemma posDef_transpose_mul_self_iff_injective {α κ : Type*} [Fintype α] [Fintype κ]
    (M : Matrix α κ ℝ) : (Mᵀ * M).PosDef ↔ Function.Injective M.mulVec :=
  ⟨fun h u v huv ↦ by_contra fun hne ↦ (show 0 < (u - v) ⬝ᵥ ((Mᵀ * M) *ᵥ (u - v)) from by
    simpa only [star_trivial] using h.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)).ne'
    (by rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      Matrix.mulVec_sub, huv, sub_self, zero_dotProduct]),
   fun h ↦ by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.conjTranspose_mul_self M h⟩

/-! ### 1. Interior Eigenvalue Loss, Design Matrices, Stationarity, and Coupled Discrepancy -/

section InteriorEigenproblem

/-- Pointwise interior eigenvalue residual `L (pielmAnsatz ϕ β) (xInt i) - lam * ...`. -/
def eigPdeResidual {X ιx κ : Type*} [Fintype κ] (L : (X → ℝ) → (X → ℝ)) (ϕ : κ → X → ℝ)
    (xInt : ιx → X) (β : κ → ℝ) (lam : ℝ) (i : ιx) : ℝ :=
  L (pielmAnsatz ϕ β) (xInt i) - lam * pielmAnsatz ϕ β (xInt i)
/-- Definitional expansion of `Papers.arxiv_2508_15343.eigPdeResidual`. -/
theorem eigPdeResidual_def {X ιx κ : Type*} [Fintype κ] (L : (X → ℝ) → (X → ℝ)) (ϕ : κ → X → ℝ)
    (xInt : ιx → X) (β : κ → ℝ) (lam : ℝ) (i : ιx) : eigPdeResidual L ϕ xInt β lam i =
      L (pielmAnsatz ϕ β) (xInt i) - lam * pielmAnsatz ϕ β (xInt i) := by rfl
/-- Pointwise evaluation of `Papers.arxiv_2508_15343.eigPdeResidual`. -/
@[simp, grind =] theorem eigPdeResidual_apply {X ιx κ : Type*} [Fintype κ] (L : (X → ℝ) → (X → ℝ))
    (ϕ : κ → X → ℝ) (xInt : ιx → X) (β : κ → ℝ) (lam : ℝ) (i : ιx) :
    eigPdeResidual L ϕ xInt β lam i =
      L (pielmAnsatz ϕ β) (xInt i) - lam * pielmAnsatz ϕ β (xInt i) := by rfl
/-- Matrix-vector form `(Ψ - lam • Φ) *ᵥ β` of `eigPdeResidual` for linear `L`. -/
theorem eigPdeResidual_linOp_eq {X ιx κ : Type*} [Fintype κ] (L : (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (ϕ : κ → X → ℝ) (xInt : ιx → X) (β : κ → ℝ) (lam : ℝ) : eigPdeResidual L ϕ xInt β lam =
      (operatorCollocationMatrix L ϕ xInt - lam • collocationEvalMatrix ϕ xInt) *ᵥ β := by
  ext i; rw [eigPdeResidual_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, linOp_pielmAnsatz_eq_operatorCollocationMatrix_mulVec,
    collocationEvalMatrix_mulVec_apply]

variable {ιx κ : Type*} [Fintype ιx]

/-- Operator-squared collocation design matrix `𝒜 := Ψᵀ * Ψ`. -/
def eigDesignA (Ψ : Matrix ιx κ ℝ) : Matrix κ κ ℝ := Ψᵀ * Ψ
/-- Definitional expansion of `Papers.arxiv_2508_15343.eigDesignA`. -/
theorem eigDesignA_def (Ψ : Matrix ιx κ ℝ) : eigDesignA Ψ = Ψᵀ * Ψ := by rfl
/-- Outer-product collocation sum representation of `Papers.arxiv_2508_15343.eigDesignA`. -/
theorem eigDesignA_eq_sum_vecMulVec (Ψ : Matrix ιx κ ℝ) :
    eigDesignA Ψ = ∑ i : ιx, Matrix.vecMulVec (fun k ↦ Ψ i k) (fun k ↦ Ψ i k) := by
  ext p q; simp [eigDesignA_def, Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
/-- Symmetry of `Papers.arxiv_2508_15343.eigDesignA`. -/
theorem isSymm_eigDesignA (Ψ : Matrix ιx κ ℝ) : (eigDesignA Ψ).IsSymm := by
  rw [eigDesignA_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Cross operator-feature collocation design matrix `𝒮 := Ψᵀ * Φ`. -/
def eigDesignS (Ψ Φ : Matrix ιx κ ℝ) : Matrix κ κ ℝ := Ψᵀ * Φ
/-- Definitional expansion of `Papers.arxiv_2508_15343.eigDesignS`. -/
theorem eigDesignS_def (Ψ Φ : Matrix ιx κ ℝ) : eigDesignS Ψ Φ = Ψᵀ * Φ := by rfl
/-- Outer-product collocation sum representation of `Papers.arxiv_2508_15343.eigDesignS`. -/
theorem eigDesignS_eq_sum_vecMulVec (Ψ Φ : Matrix ιx κ ℝ) :
    eigDesignS Ψ Φ = ∑ i : ιx, Matrix.vecMulVec (fun k ↦ Ψ i k) (fun k ↦ Φ i k) := by
  ext p q; simp [eigDesignS_def, Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
/-- Transpose identity `(eigDesignS Ψ Φ)ᵀ = Φᵀ * Ψ`. -/
theorem transpose_eigDesignS (Ψ Φ : Matrix ιx κ ℝ) : (eigDesignS Ψ Φ)ᵀ = Φᵀ * Ψ := by
  rw [eigDesignS_def, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Symmetrized cross design matrix `𝒫 := 𝒮 + 𝒮ᵀ`. -/
def eigDesignP (Ψ Φ : Matrix ιx κ ℝ) : Matrix κ κ ℝ := eigDesignS Ψ Φ + (eigDesignS Ψ Φ)ᵀ
/-- Definitional expansion of `Papers.arxiv_2508_15343.eigDesignP`. -/
theorem eigDesignP_def (Ψ Φ : Matrix ιx κ ℝ) :
    eigDesignP Ψ Φ = eigDesignS Ψ Φ + (eigDesignS Ψ Φ)ᵀ := by rfl
/-- Explicit matrix-product expansion `𝒫 = Ψᵀ * Φ + Φᵀ * Ψ`. -/
theorem eigDesignP_eq_add_mul (Ψ Φ : Matrix ιx κ ℝ) : eigDesignP Ψ Φ = Ψᵀ * Φ + Φᵀ * Ψ := by
  rw [eigDesignP_def, eigDesignS_def, Matrix.transpose_mul, Matrix.transpose_transpose]
/-- Symmetry of `Papers.arxiv_2508_15343.eigDesignP`. -/
theorem isSymm_eigDesignP (Ψ Φ : Matrix ιx κ ℝ) : (eigDesignP Ψ Φ).IsSymm := by
  rw [eigDesignP_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]

/-- Feature Gram design matrix `𝒢 := Φᵀ * Φ`. -/
def eigDesignG (Φ : Matrix ιx κ ℝ) : Matrix κ κ ℝ := Φᵀ * Φ
/-- Definitional expansion of `Papers.arxiv_2508_15343.eigDesignG`. -/
theorem eigDesignG_def (Φ : Matrix ιx κ ℝ) : eigDesignG Φ = Φᵀ * Φ := by rfl
/-- Outer-product collocation sum representation of `Papers.arxiv_2508_15343.eigDesignG`. -/
theorem eigDesignG_eq_sum_vecMulVec (Φ : Matrix ιx κ ℝ) :
    eigDesignG Φ = ∑ i : ιx, Matrix.vecMulVec (fun k ↦ Φ i k) (fun k ↦ Φ i k) := by
  ext p q; simp [eigDesignG_def, Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
/-- Symmetry of `Papers.arxiv_2508_15343.eigDesignG`. -/
theorem isSymm_eigDesignG (Φ : Matrix ιx κ ℝ) : (eigDesignG Φ).IsSymm := by
  rw [eigDesignG_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Quadratic pencil expansion `(Ψ - λ • Φ)ᵀ * (Ψ - λ • Φ) = 𝒜 - λ • 𝒫 + λ² • 𝒢`. -/
theorem transpose_sub_smul_mul_self (Ψ Φ : Matrix ιx κ ℝ) (lam : ℝ) : (Ψ - lam • Φ)ᵀ *
    (Ψ - lam • Φ) = eigDesignA Ψ - lam • eigDesignP Ψ Φ + (lam ^ 2) • eigDesignG Φ := by
  rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, show lam • Φᵀ * (lam • Φ) = (lam ^ 2) • eigDesignG Φ by
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← sq, eigDesignG_def],
    ← eigDesignA_def, eigDesignP_eq_add_mul, smul_add]; abel

/-- Interior eigenvalue least-squares loss `J(β, λ) = (1/2) ‖(Ψ - λ Φ) β‖₂²`. -/
def eigInteriorLoss [Fintype κ] (Ψ Φ : Matrix ιx κ ℝ) (β : κ → ℝ) (lam : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (((Ψ - lam • Φ) *ᵥ β) ⬝ᵥ ((Ψ - lam • Φ) *ᵥ β))
/-- Definitional expansion of `Papers.arxiv_2508_15343.eigInteriorLoss`. -/
theorem eigInteriorLoss_def [Fintype κ] (Ψ Φ : Matrix ιx κ ℝ) (β : κ → ℝ) (lam : ℝ) :
    eigInteriorLoss Ψ Φ β lam =
      (1 / 2 : ℝ) * (((Ψ - lam • Φ) *ᵥ β) ⬝ᵥ ((Ψ - lam • Φ) *ᵥ β)) := by rfl

/-- **Quadratic form expansion of `eigInteriorLoss`.** -/
theorem eigInteriorLoss_eq_quadratic [Fintype κ] (Ψ Φ : Matrix ιx κ ℝ) (β : κ → ℝ) (lam : ℝ) :
    eigInteriorLoss Ψ Φ β lam = (1 / 2 : ℝ) *
      (β ⬝ᵥ ((eigDesignA Ψ - lam • eigDesignP Ψ Φ + (lam ^ 2) • eigDesignG Φ) *ᵥ β)) := by
  rw [eigInteriorLoss_def, ← transpose_sub_smul_mul_self]; congr 1
  nth_rw 1 [← Matrix.vecMul_transpose]; rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

/-- Zero-loss equivalence `eigInteriorLoss Ψ Φ β lam = 0 ↔ Ψ *ᵥ β = lam • (Φ *ᵥ β)`. -/
theorem eigInteriorLoss_eq_zero_iff [Fintype κ] (Ψ Φ : Matrix ιx κ ℝ) (β : κ → ℝ) (lam : ℝ) :
    eigInteriorLoss Ψ Φ β lam = 0 ↔ Ψ *ᵥ β = lam • (Φ *ᵥ β) := by
  rw [eigInteriorLoss_def, mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0),
    dotProduct_self_eq_zero, Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero]

/-- Exact Fréchet derivative of `b ↦ eigInteriorLoss Ψ Φ b lam` at `β`. -/
theorem hasFDerivAt_eigInteriorLoss_left [Fintype κ] (Ψ Φ : Matrix ιx κ ℝ) (β : κ → ℝ) (lam : ℝ) :
    HasFDerivAt (fun b : κ → ℝ ↦ eigInteriorLoss Ψ Φ b lam)
      (∑ k : κ, ((eigDesignA Ψ - lam • eigDesignP Ψ Φ + (lam ^ 2) • eigDesignG Φ) *ᵥ β) k •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) k) β := by
  have hd := hasFDerivAt_half_mulVec_sub_sq (Ψ - lam • Φ) 0 β
  rwa [show (fun b : κ → ℝ ↦ (1 / 2 : ℝ) * (((Ψ - lam • Φ) *ᵥ b - 0) ⬝ᵥ
      ((Ψ - lam • Φ) *ᵥ b - 0))) = fun b ↦ eigInteriorLoss Ψ Φ b lam by
      ext b; simp [eigInteriorLoss_def], show (Ψ - lam • Φ)ᵀ *ᵥ ((Ψ - lam • Φ) *ᵥ β - 0) =
      (eigDesignA Ψ - lam • eigDesignP Ψ Φ + (lam ^ 2) • eigDesignG Φ) *ᵥ β by
      rw [sub_zero, Matrix.mulVec_mulVec, transpose_sub_smul_mul_self]] at hd

/-- Equivalence between `(𝒜 - λ 𝒫 + λ² 𝒢) *ᵥ β = 0` and collocation `Ψ *ᵥ β = λ • (Φ *ᵥ β)`. -/
theorem eigQuadratic_mulVec_eq_zero_iff [Fintype κ] (Ψ Φ : Matrix ιx κ ℝ) (β : κ → ℝ) (lam : ℝ) :
    (eigDesignA Ψ - lam • eigDesignP Ψ Φ + (lam ^ 2) • eigDesignG Φ) *ᵥ β = 0 ↔
      Ψ *ᵥ β = lam • (Φ *ᵥ β) := by
  rw [← transpose_sub_smul_mul_self]; refine ⟨fun h ↦ sub_eq_zero.mp ?_, fun h ↦ ?_⟩
  · have hdot : ((Ψ - lam • Φ) *ᵥ β) ⬝ᵥ ((Ψ - lam • Φ) *ᵥ β) = 0 := by
      nth_rw 1 [← Matrix.vecMul_transpose]
      rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, h, dotProduct_zero]
    simpa only [Matrix.sub_mulVec, Matrix.smul_mulVec] using dotProduct_self_eq_zero.mp hdot
  · rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, h, sub_self,
      Matrix.mulVec_zero]

/-- **`β`-stationarity of `eigInteriorLoss`.** -/
theorem fderiv_eigInteriorLoss_left_eq_zero_iff [Fintype κ] (Ψ Φ : Matrix ιx κ ℝ) (β : κ → ℝ)
    (lam : ℝ) : fderiv ℝ (fun b : κ → ℝ ↦ eigInteriorLoss Ψ Φ b lam) β = 0 ↔
      (eigDesignA Ψ - lam • eigDesignP Ψ Φ + (lam ^ 2) • eigDesignG Φ) *ᵥ β = 0 := by
  rw [(hasFDerivAt_eigInteriorLoss_left Ψ Φ β lam).fderiv, clm_sum_proj_eq_zero_iff]

/-- Exact scalar derivative of `μ ↦ eigInteriorLoss Ψ Φ β μ` at `lam`. -/
theorem hasDerivAt_eigInteriorLoss_right [Fintype κ] (Ψ Φ : Matrix ιx κ ℝ) (β : κ → ℝ) (lam : ℝ) :
    HasDerivAt (fun μ : ℝ ↦ eigInteriorLoss Ψ Φ β μ)
      (-(1 / 2 : ℝ) * (β ⬝ᵥ (eigDesignP Ψ Φ *ᵥ β)) + lam * (β ⬝ᵥ (eigDesignG Φ *ᵥ β))) lam := by
  let a := β ⬝ᵥ (eigDesignA Ψ *ᵥ β); let p := β ⬝ᵥ (eigDesignP Ψ Φ *ᵥ β)
  let g := β ⬝ᵥ (eigDesignG Φ *ᵥ β)
  rw [show (fun μ : ℝ ↦ eigInteriorLoss Ψ Φ β μ) =
      fun μ : ℝ ↦ (1 / 2 : ℝ) * a - (1 / 2 : ℝ) * p * μ + (1 / 2 : ℝ) * g * μ ^ 2 by
    ext μ; rw [eigInteriorLoss_eq_quadratic, Matrix.add_mulVec, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul]; dsimp [a, p, g]; ring]
  have hd1 : HasDerivAt (fun μ : ℝ ↦ (1 / 2 : ℝ) * a - (1 / 2 : ℝ) * p * μ)
      (0 - (1 / 2 : ℝ) * p * 1) lam :=
    (hasDerivAt_const lam ((1 / 2 : ℝ) * a)).sub ((hasDerivAt_id lam).const_mul ((1 / 2 : ℝ) * p))
  have hd2 : HasDerivAt (fun μ : ℝ ↦ (1 / 2 : ℝ) * g * μ ^ 2)
      ((1 / 2 : ℝ) * g * ((2 : ℕ) * lam ^ (2 - 1) * 1)) lam :=
    ((hasDerivAt_id lam).pow 2).const_mul ((1 / 2 : ℝ) * g)
  convert hd1.add hd2 using 1; dsimp [p, g]; ring

/-- **Scalar `λ`-stationarity of `eigInteriorLoss`.** -/
theorem deriv_eigInteriorLoss_right_eq_zero_iff [Fintype κ] (Ψ Φ : Matrix ιx κ ℝ) (β : κ → ℝ)
    (lam : ℝ) : deriv (fun μ : ℝ ↦ eigInteriorLoss Ψ Φ β μ) lam = 0 ↔
      (1 / 2 : ℝ) * (β ⬝ᵥ (eigDesignP Ψ Φ *ᵥ β)) = lam * (β ⬝ᵥ (eigDesignG Φ *ᵥ β)) := by
  rw [(hasDerivAt_eigInteriorLoss_right Ψ Φ β lam).deriv]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Collocation eigenpair identity `𝒮ᵀ *ᵥ β = λ • (𝒢 *ᵥ β)` and scalar Rayleigh identity. -/
theorem transpose_eigDesignS_mulVec_and_scalar_rayleigh_of_collocation_eq [Fintype κ]
    {Ψ Φ : Matrix ιx κ ℝ} {β : κ → ℝ} {lam : ℝ} (hcol : Ψ *ᵥ β = lam • (Φ *ᵥ β)) :
    (eigDesignS Ψ Φ)ᵀ *ᵥ β = lam • (eigDesignG Φ *ᵥ β) ∧
      (1 / 2 : ℝ) * (β ⬝ᵥ (eigDesignP Ψ Φ *ᵥ β)) = lam * (β ⬝ᵥ (eigDesignG Φ *ᵥ β)) := by
  have hST : (eigDesignS Ψ Φ)ᵀ *ᵥ β = lam • (eigDesignG Φ *ᵥ β) := by
    rw [transpose_eigDesignS, ← Matrix.mulVec_mulVec, hcol, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, ← eigDesignG_def]
  refine ⟨hST, ?_⟩
  rw [eigDesignP_def, Matrix.add_mulVec, dotProduct_add, show β ⬝ᵥ (eigDesignS Ψ Φ *ᵥ β) =
      β ⬝ᵥ ((eigDesignS Ψ Φ)ᵀ *ᵥ β) by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm],
    hST, dotProduct_smul, smul_eq_mul]; ring

private lemma iteratedDeriv_four_sin_linear (q : ℝ) :
    iteratedDeriv 4 (fun x : ℝ ↦ Real.sin (q * x)) = fun x : ℝ ↦ q ^ 4 * Real.sin (q * x) := by
  have hd2 : iteratedDeriv 2 (fun x : ℝ ↦ Real.sin (q * x)) =
      fun x : ℝ ↦ -(q ^ 2) * Real.sin (q * x) := by
    rw [iteratedDeriv_comp_const_mul Real.contDiff_sin q]; ext x
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_sin,
      Real.deriv_cos]; ring
  have h4 : iteratedDeriv 4 (fun x : ℝ ↦ Real.sin (q * x)) =
      iteratedDeriv 2 (iteratedDeriv 2 (fun x : ℝ ↦ Real.sin (q * x))) := by
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
      ← Function.iterate_add_apply]
  rw [h4, hd2]; ext x; rw [iteratedDeriv_const_mul_field, congrFun hd2 x]; ring

/-- **Counterexample to the vector `λ`-stationarity equation `(1/2) 𝒫 β = λ 𝒢 β`.** On any uniform
simply supported Euler–Bernoulli beam (`0 < L`, `0 < EI`) with the two-mode sine basis
`sin(π x / L), sin(π x / (2 L))`, `β = ![1, 0]` and `λ = EI (π / L)^4` achieve `J = 0`,
`(𝒜 - λ 𝒫 + λ² 𝒢) β = 0`, and `∂J/∂λ = 0`, yet `(1/2) 𝒫 β ≠ λ 𝒢 β` on every nonempty interior
grid `xInt : Fin (Nx + 1) → ℝ` in `(0, L)`. -/
theorem coupled_stationarity_vector_discrepancy_counterexample {L EI : ℝ} (hL : 0 < L)
    (hEI : 0 < EI) (Nx : ℕ) {xInt : Fin (Nx + 1) → ℝ} (hx : ∀ i, xInt i ∈ Set.Ioo 0 L) :
    let ϕ : Fin 2 → ℝ → ℝ := ![fun x ↦ Real.sin (π * x / L), fun x ↦ Real.sin (π * x / (2 * L))]
    let L_eb : (ℝ → ℝ) → (ℝ → ℝ) := eulerBernoulliSpatialOp (fun _ ↦ EI)
    let Ψ := operatorCollocationMatrix L_eb ϕ xInt; let Φ := collocationEvalMatrix ϕ xInt
    let β : Fin 2 → ℝ := ![1, 0]; let lam : ℝ := EI * (π / L) ^ 4
    0 < lam ∧ ContDiff ℝ ⊤ (pielmAnsatz ϕ β) ∧ IsSimplySupportedBC L (pielmAnsatz ϕ β) ∧
      IsContinuousEigenpair L_eb (fun v x ↦ v x ^ 2 + iteratedDeriv 2 v x ^ 2)
        (Set.Ioo 0 L) {0, L} lam (pielmAnsatz ϕ β) ∧ eigInteriorLoss Ψ Φ β lam = 0 ∧
      (eigDesignA Ψ - lam • eigDesignP Ψ Φ + (lam ^ 2) • eigDesignG Φ) *ᵥ β = 0 ∧
      deriv (fun μ ↦ eigInteriorLoss Ψ Φ β μ) lam = 0 ∧
      (1 / 2 : ℝ) • (eigDesignP Ψ Φ *ᵥ β) ≠ lam • (eigDesignG Φ *ᵥ β) := by
  intro ϕ L_eb Ψ Φ β lam
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity
  have hansatz : pielmAnsatz ϕ β = fun x ↦ Real.sin (π * x / L) := by
    ext x; simp [Fin.sum_univ_two, ϕ, β]
  have hbench := isSimplySupportedBC_and_eigenpair_sin hL EI (m := 1) le_rfl
  simp only [Nat.cast_one, one_mul] at hbench
  have hϕ0_op : ∀ x : ℝ, L_eb (ϕ 0) x = lam * ϕ 0 x := fun x ↦ by
    dsimp only [L_eb]; rw [eulerBernoulliSpatialOp_const,
      show ϕ 0 = fun t ↦ Real.sin ((π / L) * t) by ext t; dsimp [ϕ]; ring_nf,
      congrFun (iteratedDeriv_four_sin_linear (π / L)) x, smul_eq_mul]; dsimp [ϕ, lam]; ring_nf
  have hϕ1_op : ∀ x : ℝ, L_eb (ϕ 1) x = (lam / 16) * ϕ 1 x := fun x ↦ by
    dsimp only [L_eb]; rw [eulerBernoulliSpatialOp_const, show ϕ 1 = fun t ↦ Real.sin
      ((π / (2 * L)) * t) by ext t; dsimp [ϕ]; ring_nf, congrFun (iteratedDeriv_four_sin_linear
      (π / (2 * L))) x, smul_eq_mul]; dsimp [ϕ, lam]; ring_nf
  have hcol : Ψ *ᵥ β = lam • (Φ *ᵥ β) := by
    ext i; simp [Ψ, Φ, β, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hϕ0_op (xInt i)]
  refine ⟨hlam_pos, hansatz ▸ (Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).div_const
    L)), hansatz ▸ hbench.1, hansatz ▸ hbench.2, (eigInteriorLoss_eq_zero_iff Ψ Φ β lam).mpr hcol,
    (eigQuadratic_mulVec_eq_zero_iff Ψ Φ β lam).mpr hcol,
    (deriv_eigInteriorLoss_right_eq_zero_iff Ψ Φ β lam).mpr
      (transpose_eigDesignS_mulVec_and_scalar_rayleigh_of_collocation_eq hcol).2, fun heq ↦ ?_⟩
  let c : ℝ := ∑ i : Fin (Nx + 1), ϕ 1 (xInt i) * ϕ 0 (xInt i)
  have hc_pos : 0 < c := Finset.sum_pos (fun i _ ↦ mul_pos
    (Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos Real.pi_pos (hx i).1) (by positivity))
      ((div_lt_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos, (hx i).2])))
    (Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos Real.pi_pos (hx i).1) hL)
      ((div_lt_iff₀ hL).mpr (mul_lt_mul_of_pos_left (hx i).2 Real.pi_pos)))) Finset.univ_nonempty
  have hG1 : (eigDesignG Φ *ᵥ β) 1 = c := by
    simp [eigDesignG_def, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, Φ, β, c]
  have hP1 : (eigDesignP Ψ Φ *ᵥ β) 1 = (17 / 16 : ℝ) * lam * c := by
    rw [eigDesignP_eq_add_mul]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, β,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero,
      add_zero, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Ψ, Φ,
      operatorCollocationMatrix_apply, collocationEvalMatrix_apply, hϕ0_op, hϕ1_op]
    simp_rw [mul_assoc (lam / 16), show ∀ u v : ℝ, u * (lam * v) = lam * (u * v) by intros; ring,
      ← Finset.mul_sum]; dsimp [c]; ring
  have hrow1 := congrFun heq 1; simp only [Pi.smul_apply, smul_eq_mul, hP1, hG1] at hrow1
  nlinarith [mul_pos hlam_pos hc_pos]

end InteriorEigenproblem

/-! ### 2. Boundary-Admissible Projection, Schur–Gram Collapse, and Joint Witness -/

section BoundaryProjectionAndCollapse

/-- Universal vanishing `∀ y, Bbc *ᵥ (Tb *ᵥ y) = 0` is equivalent to `Bbc * Tb = 0`. -/
theorem forall_mulVec_mulVec_eq_zero_iff {ιb κ ρ : Type*} [Fintype κ] [Fintype ρ]
    (Bbc : Matrix ιb κ ℝ) (Tb : Matrix κ ρ ℝ) :
    (∀ y : ρ → ℝ, Bbc *ᵥ (Tb *ᵥ y) = 0) ↔ Bbc * Tb = 0 := by
  classical
  refine ⟨fun h ↦ by ext j r; simpa [Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct,
    Pi.single_apply, Matrix.mul_apply] using congrFun (h (Pi.single r 1)) j,
    fun h y ↦ by rw [Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]⟩

/-- When `Tb.mulVec` is injective, `Tb *ᵥ y ≠ 0` holds iff `y ≠ 0`. -/
theorem mulVec_ne_zero_iff_of_injective {κ ρ : Type*} [Fintype ρ] {Tb : Matrix κ ρ ℝ}
    (hTb : Function.Injective Tb.mulVec) {y : ρ → ℝ} : Tb *ᵥ y ≠ 0 ↔ y ≠ 0 :=
  ⟨fun h hy ↦ h (by rw [hy, Matrix.mulVec_zero]), fun hy h ↦ hy (hTb (by rwa [Matrix.mulVec_zero]))⟩

variable {ιx κ ρ : Type*} [Fintype ιx] [Fintype κ]

/-- Boundary-reduced Gram matrix `𝒢_red := Tbᵀ * 𝒢 * Tb`. -/
def eigReducedG (Φ : Matrix ιx κ ℝ) (Tb : Matrix κ ρ ℝ) : Matrix ρ ρ ℝ := Tbᵀ * eigDesignG Φ * Tb
/-- Definitional expansion of `Papers.arxiv_2508_15343.eigReducedG`. -/
theorem eigReducedG_def (Φ : Matrix ιx κ ℝ) (Tb : Matrix κ ρ ℝ) :
    eigReducedG Φ Tb = Tbᵀ * eigDesignG Φ * Tb := by rfl
/-- Factored Gram identity `eigReducedG Φ Tb = (Φ * Tb)ᵀ * (Φ * Tb)`. -/
theorem eigReducedG_eq_transpose_mul_self (Φ : Matrix ιx κ ℝ) (Tb : Matrix κ ρ ℝ) :
    eigReducedG Φ Tb = (Φ * Tb)ᵀ * (Φ * Tb) := by
  rw [eigReducedG_def, eigDesignG_def, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
/-- Symmetry of `Papers.arxiv_2508_15343.eigReducedG`. -/
theorem isSymm_eigReducedG (Φ : Matrix ιx κ ℝ) (Tb : Matrix κ ρ ℝ) : (eigReducedG Φ Tb).IsSymm := by
  rw [eigReducedG_eq_transpose_mul_self, Matrix.IsSymm, Matrix.transpose_mul,
    Matrix.transpose_transpose]
/-- Positive definiteness of `eigReducedG Φ Tb` iff `(Φ * Tb).mulVec` is injective. -/
theorem posDef_eigReducedG_iff_injective [Fintype ρ] (Φ : Matrix ιx κ ℝ) (Tb : Matrix κ ρ ℝ) :
    (eigReducedG Φ Tb).PosDef ↔ Function.Injective (Φ * Tb).mulVec := by
  rw [eigReducedG_eq_transpose_mul_self]; exact posDef_transpose_mul_self_iff_injective (Φ * Tb)

/-- Boundary-reduced cross stiffness matrix `𝒮_red := Tbᵀ * 𝒮 * Tb`. -/
def eigReducedS (Ψ Φ : Matrix ιx κ ℝ) (Tb : Matrix κ ρ ℝ) : Matrix ρ ρ ℝ :=
  Tbᵀ * eigDesignS Ψ Φ * Tb
/-- Definitional expansion of `Papers.arxiv_2508_15343.eigReducedS`. -/
theorem eigReducedS_def (Ψ Φ : Matrix ιx κ ℝ) (Tb : Matrix κ ρ ℝ) :
    eigReducedS Ψ Φ Tb = Tbᵀ * eigDesignS Ψ Φ * Tb := by rfl
/-- Factored product identity `eigReducedS Ψ Φ Tb = (Ψ * Tb)ᵀ * (Φ * Tb)`. -/
theorem eigReducedS_eq_transpose_mul (Ψ Φ : Matrix ιx κ ℝ) (Tb : Matrix κ ρ ℝ) :
    eigReducedS Ψ Φ Tb = (Ψ * Tb)ᵀ * (Φ * Tb) := by
  rw [eigReducedS_def, eigDesignS_def, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

/-- Boundary-reduced symmetrized matrix `𝒫_red := Tbᵀ * 𝒫 * Tb`. -/
def eigReducedP (Ψ Φ : Matrix ιx κ ℝ) (Tb : Matrix κ ρ ℝ) : Matrix ρ ρ ℝ :=
  Tbᵀ * eigDesignP Ψ Φ * Tb
/-- Definitional expansion of `Papers.arxiv_2508_15343.eigReducedP`. -/
theorem eigReducedP_def (Ψ Φ : Matrix ιx κ ℝ) (Tb : Matrix κ ρ ℝ) :
    eigReducedP Ψ Φ Tb = Tbᵀ * eigDesignP Ψ Φ * Tb := by rfl
/-- Symmetrization identity `𝒫_red = 𝒮_red + 𝒮_redᵀ`. -/
theorem eigReducedP_eq_add_transpose (Ψ Φ : Matrix ιx κ ℝ) (Tb : Matrix κ ρ ℝ) :
    eigReducedP Ψ Φ Tb = eigReducedS Ψ Φ Tb + (eigReducedS Ψ Φ Tb)ᵀ := by
  rw [eigReducedP_def, eigDesignP_def, Matrix.mul_add, Matrix.add_mul, ← eigReducedS_def]
  congr 1; simp only [eigReducedS_def, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc]
/-- Symmetry of `Papers.arxiv_2508_15343.eigReducedP`. -/
theorem isSymm_eigReducedP (Ψ Φ : Matrix ιx κ ℝ) (Tb : Matrix κ ρ ℝ) :
    (eigReducedP Ψ Φ Tb).IsSymm := by
  rw [eigReducedP_eq_add_transpose, Matrix.IsSymm, Matrix.transpose_add,
    Matrix.transpose_transpose, add_comm]
/-- `eigReducedP Ψ Φ Tb = 2 • eigReducedS Ψ Φ Tb` iff `eigReducedS Ψ Φ Tb` is symmetric. -/
theorem eigReducedP_eq_two_smul_iff_isSymm (Ψ Φ : Matrix ιx κ ℝ) (Tb : Matrix κ ρ ℝ) :
    eigReducedP Ψ Φ Tb = (2 : ℝ) • eigReducedS Ψ Φ Tb ↔ (eigReducedS Ψ Φ Tb).IsSymm := by
  rw [eigReducedP_eq_add_transpose, two_smul]; exact ⟨add_left_cancel, fun h ↦ by rw [h.eq]⟩

/-- Boundary-reduced operator-squared matrix `𝒜_red := Tbᵀ * 𝒜 * Tb`. -/
def eigReducedA (Ψ : Matrix ιx κ ℝ) (Tb : Matrix κ ρ ℝ) : Matrix ρ ρ ℝ := Tbᵀ * eigDesignA Ψ * Tb
/-- Definitional expansion of `Papers.arxiv_2508_15343.eigReducedA`. -/
theorem eigReducedA_def (Ψ : Matrix ιx κ ℝ) (Tb : Matrix κ ρ ℝ) :
    eigReducedA Ψ Tb = Tbᵀ * eigDesignA Ψ * Tb := by rfl
/-- Factored Gram identity `eigReducedA Ψ Tb = (Ψ * Tb)ᵀ * (Ψ * Tb)`. -/
theorem eigReducedA_eq_transpose_mul_self (Ψ : Matrix ιx κ ℝ) (Tb : Matrix κ ρ ℝ) :
    eigReducedA Ψ Tb = (Ψ * Tb)ᵀ * (Ψ * Tb) := by
  rw [eigReducedA_def, eigDesignA_def, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
/-- Symmetry of `Papers.arxiv_2508_15343.eigReducedA`. -/
theorem isSymm_eigReducedA (Ψ : Matrix ιx κ ℝ) (Tb : Matrix κ ρ ℝ) :
    (eigReducedA Ψ Tb).IsSymm := by
  rw [eigReducedA_eq_transpose_mul_self, Matrix.IsSymm, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- Reduced pencil expansion `(Ψ Tb - λ Φ Tb)ᵀ (Ψ Tb - λ Φ Tb) = 𝒜_red - λ 𝒫_red + λ² 𝒢_red`. -/
theorem transpose_reduced_sub_smul_mul_self (Ψ Φ : Matrix ιx κ ℝ) (Tb : Matrix κ ρ ℝ) (lam : ℝ) :
    (Ψ * Tb - lam • (Φ * Tb))ᵀ * (Ψ * Tb - lam • (Φ * Tb)) =
      eigReducedA Ψ Tb - lam • eigReducedP Ψ Φ Tb + (lam ^ 2) • eigReducedG Φ Tb := by
  rw [show Ψ * Tb - lam • (Φ * Tb) = (Ψ - lam • Φ) * Tb by rw [Matrix.sub_mul, Matrix.smul_mul],
    Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Ψ - lam • Φ)ᵀ,
    transpose_sub_smul_mul_self]
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul,
    Matrix.smul_mul, ← Matrix.mul_assoc, eigReducedA_def, eigReducedP_def, eigReducedG_def]

/-- Equivalence between `(𝒜_red - λ 𝒫_red + λ² 𝒢_red) *ᵥ y = 0` and `(Ψ Tb) y = λ • (Φ Tb) y`. -/
theorem eigReducedQuadratic_mulVec_eq_zero_iff [Fintype ρ] (Ψ Φ : Matrix ιx κ ℝ)
    (Tb : Matrix κ ρ ℝ) (y : ρ → ℝ) (lam : ℝ) :
    (eigReducedA Ψ Tb - lam • eigReducedP Ψ Φ Tb + (lam ^ 2) • eigReducedG Φ Tb) *ᵥ y = 0 ↔
      (Ψ * Tb) *ᵥ y = lam • ((Φ * Tb) *ᵥ y) := by
  rw [← transpose_reduced_sub_smul_mul_self]; refine ⟨fun h ↦ sub_eq_zero.mp ?_, fun h ↦ ?_⟩
  · have hdot : ((Ψ * Tb - lam • (Φ * Tb)) *ᵥ y) ⬝ᵥ ((Ψ * Tb - lam • (Φ * Tb)) *ᵥ y) = 0 := by
      nth_rw 1 [← Matrix.vecMul_transpose]
      rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, h, dotProduct_zero]
    simpa only [Matrix.sub_mulVec, Matrix.smul_mulVec] using dotProduct_self_eq_zero.mp hdot
  · rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, h, sub_self,
      Matrix.mulVec_zero]

/-- **Universal Schur–Gram decomposition of the reduced quadratic pencil.** -/
theorem eigReducedQuadratic_schur_gram [Fintype ρ] [DecidableEq ρ] {Φ : Matrix ιx κ ℝ}
    {Tb : Matrix κ ρ ℝ} (Ψ : Matrix ιx κ ℝ) (hG : IsUnit (eigReducedG Φ Tb)) (lam : ℝ) :
    eigReducedA Ψ Tb - lam • eigReducedP Ψ Φ Tb + (lam ^ 2) • eigReducedG Φ Tb =
      (eigReducedS Ψ Φ Tb - lam • eigReducedG Φ Tb) * (eigReducedG Φ Tb)⁻¹ *
          ((eigReducedS Ψ Φ Tb)ᵀ - lam • eigReducedG Φ Tb) +
        (eigReducedA Ψ Tb - eigReducedS Ψ Φ Tb * (eigReducedG Φ Tb)⁻¹ * (eigReducedS Ψ Φ Tb)ᵀ) := by
  let G := eigReducedG Φ Tb; let S := eigReducedS Ψ Φ Tb
  have hdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG
  have hexp : (S - lam • G) * G⁻¹ * (Sᵀ - lam • G) =
      S * G⁻¹ * Sᵀ - lam • (S + Sᵀ) + (lam ^ 2) • G := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_nonsing_inv G hdet, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_assoc S G⁻¹ G,
      Matrix.nonsing_inv_mul G hdet, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← sq, smul_add]; abel
  change eigReducedA Ψ Tb - lam • eigReducedP Ψ Φ Tb + (lam ^ 2) • G =
    (S - lam • G) * G⁻¹ * (Sᵀ - lam • G) + (eigReducedA Ψ Tb - S * G⁻¹ * Sᵀ)
  rw [hexp, eigReducedP_eq_add_transpose]; dsimp [S]; abel

/-- **Collocation span-closure characterization of the Schur complement.** -/
theorem exists_collocation_closure_iff_schur_eq_zero [Fintype ρ] [DecidableEq ρ]
    (Ψ : Matrix ιx κ ℝ) {Φ : Matrix ιx κ ℝ} {Tb : Matrix κ ρ ℝ} (hG : (eigReducedG Φ Tb).PosDef) :
    (eigReducedA Ψ Tb -
        eigReducedS Ψ Φ Tb * (eigReducedG Φ Tb)⁻¹ * (eigReducedS Ψ Φ Tb)ᵀ).PosSemidef ∧
      ((∃ M : Matrix ρ ρ ℝ, Ψ * Tb = Φ * Tb * M) ↔
        eigReducedA Ψ Tb = eigReducedS Ψ Φ Tb * (eigReducedG Φ Tb)⁻¹ * (eigReducedS Ψ Φ Tb)ᵀ) := by
  let G := eigReducedG Φ Tb; let S := eigReducedS Ψ Φ Tb; let R := Ψ * Tb - (Φ * Tb) * G⁻¹ * Sᵀ
  have hdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit
  have hST : Sᵀ = (Φ * Tb)ᵀ * (Ψ * Tb) := by
    dsimp [S]; rw [eigReducedS_eq_transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hΦR : (Φ * Tb)ᵀ * R = 0 := by
    dsimp [R]; rw [Matrix.mul_sub, Matrix.mul_assoc (Φ * Tb) G⁻¹ Sᵀ,
      ← Matrix.mul_assoc (Φ * Tb)ᵀ (Φ * Tb), ← eigReducedG_eq_transpose_mul_self,
      ← Matrix.mul_assoc G G⁻¹ Sᵀ, Matrix.mul_nonsing_inv G hdet, Matrix.one_mul, ← hST, sub_self]
  have hRR : Rᵀ * R = eigReducedA Ψ Tb - S * G⁻¹ * Sᵀ := by
    have hRT : Rᵀ = (Ψ * Tb)ᵀ - S * G⁻¹ * (Φ * Tb)ᵀ := by
      dsimp [R]; rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Φ Tb G⁻¹,
        Matrix.transpose_mul (Φ * Tb) G⁻¹, Matrix.transpose_nonsing_inv,
        (isSymm_eigReducedG Φ Tb).eq, Matrix.mul_assoc]
    rw [hRT, Matrix.sub_mul, Matrix.mul_assoc, hΦR, Matrix.mul_zero, sub_zero]
    dsimp [R]; rw [Matrix.mul_sub, ← eigReducedA_eq_transpose_mul_self, Matrix.mul_assoc (Φ * Tb),
      ← Matrix.mul_assoc (Ψ * Tb)ᵀ, ← eigReducedS_eq_transpose_mul, Matrix.mul_assoc]
  refine ⟨hRR ▸ (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self R), ⟨fun ⟨M, hM⟩ ↦ sub_eq_zero.mp ?_, fun hA ↦
    ⟨G⁻¹ * Sᵀ, sub_eq_zero.mp ?_⟩⟩⟩
  · rw [← hRR, show R = 0 by dsimp [R]; rw [hST, hM, ← Matrix.mul_assoc (Φ * Tb)ᵀ (Φ * Tb) M,
      ← eigReducedG_eq_transpose_mul_self, Matrix.mul_assoc (Φ * Tb) G⁻¹,
      ← Matrix.mul_assoc G⁻¹ G M, Matrix.nonsing_inv_mul G hdet, Matrix.one_mul,
      Matrix.mul_assoc, sub_self], Matrix.mul_zero]
  · rw [← Matrix.mul_assoc]; exact Matrix.conjTranspose_mul_self_eq_zero.mp
      (by rw [Matrix.conjTranspose_eq_transpose_of_trivial, hRR, hA, sub_self])

/-- **Sharp collapse of the reduced system to `eigReducedS *ᵥ y = lam • (eigReducedG *ᵥ y)`.** -/
theorem eigReducedCoupled_iff_final_gep [Fintype ρ] {Ψ Φ : Matrix ιx κ ℝ}
    {Tb : Matrix κ ρ ℝ} (hG : (eigReducedG Φ Tb).PosDef)
    (hSpan : ∃ M : Matrix ρ ρ ℝ, Ψ * Tb = Φ * Tb * M) (hSymm : (eigReducedS Ψ Φ Tb).IsSymm)
    (lam : ℝ) (y : ρ → ℝ) :
    ((eigReducedA Ψ Tb - lam • eigReducedP Ψ Φ Tb + (lam ^ 2) • eigReducedG Φ Tb) *ᵥ y = 0 ↔
        eigReducedS Ψ Φ Tb *ᵥ y = lam • (eigReducedG Φ Tb *ᵥ y)) ∧
      (((eigReducedA Ψ Tb - lam • eigReducedP Ψ Φ Tb + (lam ^ 2) • eigReducedG Φ Tb) *ᵥ y = 0 ∧
          (1 / 2 : ℝ) • (eigReducedP Ψ Φ Tb *ᵥ y) = lam • (eigReducedG Φ Tb *ᵥ y)) ↔
        eigReducedS Ψ Φ Tb *ᵥ y = lam • (eigReducedG Φ Tb *ᵥ y)) := by
  classical
  let G := eigReducedG Φ Tb; let S := eigReducedS Ψ Φ Tb; let D := S - lam • G
  have hfac : eigReducedA Ψ Tb - lam • eigReducedP Ψ Φ Tb + (lam ^ 2) • G = D * G⁻¹ * D := by
    have hsg := eigReducedQuadratic_schur_gram Ψ hG.isUnit lam
    change eigReducedA Ψ Tb - lam • eigReducedP Ψ Φ Tb + (lam ^ 2) • G =
      (S - lam • G) * G⁻¹ * (Sᵀ - lam • G) + (eigReducedA Ψ Tb - S * G⁻¹ * Sᵀ) at hsg
    rw [hsg, sub_eq_zero.mpr ((exists_collocation_closure_iff_schur_eq_zero Ψ hG).2.mp hSpan),
      add_zero, hSymm.eq]
  have hquad_iff : (eigReducedA Ψ Tb - lam • eigReducedP Ψ Φ Tb + (lam ^ 2) • G) *ᵥ y = 0 ↔
      S *ᵥ y = lam • (G *ᵥ y) := by
    rw [hfac]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hdot : (D *ᵥ y) ⬝ᵥ (G⁻¹ *ᵥ (D *ᵥ y)) = 0 := by
        nth_rw 1 [← Matrix.vecMul_transpose]; rw [← Matrix.dotProduct_mulVec,
          (hSymm.sub ((isSymm_eigReducedG Φ Tb).smul lam)).eq, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec, h, dotProduct_zero]
      have hDy : D *ᵥ y = 0 := by_contra fun hne ↦ (show 0 < (D *ᵥ y) ⬝ᵥ (G⁻¹ *ᵥ (D *ᵥ y)) from by
        simpa only [star_trivial] using hG.inv.dotProduct_mulVec_pos hne).ne' hdot
      dsimp [D] at hDy; rwa [Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero] at hDy
    · rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        show D *ᵥ y = 0 by dsimp [D]; rw [Matrix.sub_mulVec, Matrix.smul_mulVec, h, sub_self],
        Matrix.mulVec_zero, Matrix.mulVec_zero]
  exact ⟨hquad_iff, by rw [hquad_iff, show (1 / 2 : ℝ) • (eigReducedP Ψ Φ Tb *ᵥ y) =
    lam • (G *ᵥ y) ↔ S *ᵥ y = lam • (G *ᵥ y) by
      dsimp [S]; rw [(eigReducedP_eq_two_smul_iff_isSymm Ψ Φ Tb).mpr hSymm, Matrix.smul_mulVec,
        smul_smul]; norm_num, and_self]⟩

/-- **Existence of a `𝒢_red`-orthonormal eigenbasis and boundary-exact mode reconstruction.** -/
theorem exists_eigReduced_isPencilEigenbasis {ιb : Type*} [Fintype ρ] [DecidableEq ρ]
    {Ψ Φ : Matrix ιx κ ℝ} {Bbc : Matrix ιb κ ℝ} {Tb : Matrix κ ρ ℝ}
    (hΦTb : Function.Injective (Φ * Tb).mulVec) (hSymm : (eigReducedS Ψ Φ Tb).IsSymm)
    (hBbc : Bbc * Tb = 0) : ∃ (V : Matrix ρ ρ ℝ) (d : ρ → ℝ),
      Matrix.IsPencilEigenbasis (eigReducedS Ψ Φ Tb) (eigReducedG Φ Tb) V d ∧ IsUnit V ∧
        ∀ j : ρ, Matrix.IsPencilEigenpair (eigReducedS Ψ Φ Tb) (eigReducedG Φ Tb) (d j)
            (fun i ↦ V i j) ∧ Tb *ᵥ (fun i ↦ V i j) ≠ 0 ∧ Bbc *ᵥ (Tb *ᵥ fun i ↦ V i j) = 0 := by
  have hTb_inj : Function.Injective Tb.mulVec := fun y₁ y₂ hy ↦
    hΦTb (by rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hy])
  obtain ⟨V, d, hVd, hV⟩ :=
    PaperLib.Matrix.PosDef.exists_isPencilEigenbasis
      ((posDef_eigReducedG_iff_injective Φ Tb).mpr hΦTb) hSymm
  exact ⟨V, d, hVd, hV, fun j ↦ ⟨hVd.isPencilEigenpair j,
    (mulVec_ne_zero_iff_of_injective hTb_inj).mpr (hVd.col_ne_zero j),
    (forall_mulVec_mulVec_eq_zero_iff Bbc Tb).mpr hBbc _⟩⟩

/-- **Unconditional symmetrized reduced pencil eigenbasis for `((1/2) • 𝒫_red, 𝒢_red)`.** -/
theorem exists_isPencilEigenbasis_half_eigReducedP [Fintype ρ] [DecidableEq ρ]
    (Ψ : Matrix ιx κ ℝ) {Φ : Matrix ιx κ ℝ} {Tb : Matrix κ ρ ℝ}
    (hΦTb : Function.Injective (Φ * Tb).mulVec) : ∃ (V : Matrix ρ ρ ℝ) (d : ρ → ℝ),
      Matrix.IsPencilEigenbasis ((1 / 2 : ℝ) • eigReducedP Ψ Φ Tb) (eigReducedG Φ Tb) V d ∧
        IsUnit V :=
  PaperLib.Matrix.PosDef.exists_isPencilEigenbasis
    ((posDef_eigReducedG_iff_injective Φ Tb).mpr hΦTb)
    ((isSymm_eigReducedP Ψ Φ Tb).smul (1 / 2 : ℝ))

/-- **Non-degenerate joint-hypothesis witness for `eigReducedCoupled_iff_final_gep` and
`exists_eigReduced_isPencilEigenbasis`.** For `0 < L`, `0 < EI`, `[sin(π x / L), sin(2 π x / L)]`
on `{L / 4, 3 L / 4}` with `Tb = 1`, `Bbc = 0` satisfies all hypotheses and gives two eigenpairs. -/
theorem eigReducedCoupled_iff_final_gep_witness {L EI : ℝ} (hL : 0 < L) (hEI : 0 < EI) :
    let ϕ : Fin 2 → ℝ → ℝ := ![fun x ↦ Real.sin (π * x / L), fun x ↦ Real.sin (2 * π * x / L)]
    let L_eb : (ℝ → ℝ) → (ℝ → ℝ) := eulerBernoulliSpatialOp (fun _ ↦ EI)
    let xInt : Fin 2 → ℝ := ![L / 4, 3 * L / 4]
    let Ψ := operatorCollocationMatrix L_eb ϕ xInt; let Φ := collocationEvalMatrix ϕ xInt
    let Tb : Matrix (Fin 2) (Fin 2) ℝ := 1; let Bbc : Matrix (Fin 2) (Fin 2) ℝ := 0
    let lam₁ : ℝ := EI * (π / L) ^ 4; let lam₂ : ℝ := EI * (2 * π / L) ^ 4
    (∀ i, xInt i ∈ Set.Ioo 0 L) ∧ Function.Injective xInt ∧
      IsSimplySupportedBC L (ϕ 0) ∧ IsSimplySupportedBC L (ϕ 1) ∧
      (eigReducedG Φ Tb).PosDef ∧ (eigReducedS Ψ Φ Tb).IsSymm ∧
      (∃ M : Matrix (Fin 2) (Fin 2) ℝ, Ψ * Tb = Φ * Tb * M) ∧ Bbc * Tb = 0 ∧
      (0 < lam₁ ∧ 0 < lam₂ ∧ lam₁ ≠ lam₂) ∧
      (∀ (lam : ℝ) (y : Fin 2 → ℝ),
        ((eigReducedA Ψ Tb - lam • eigReducedP Ψ Φ Tb + (lam ^ 2) • eigReducedG Φ Tb) *ᵥ y = 0 ↔
          eigReducedS Ψ Φ Tb *ᵥ y = lam • (eigReducedG Φ Tb *ᵥ y)) ∧
        (((eigReducedA Ψ Tb - lam • eigReducedP Ψ Φ Tb + (lam ^ 2) • eigReducedG Φ Tb) *ᵥ y = 0 ∧
            (1 / 2 : ℝ) • (eigReducedP Ψ Φ Tb *ᵥ y) = lam • (eigReducedG Φ Tb *ᵥ y)) ↔
          eigReducedS Ψ Φ Tb *ᵥ y = lam • (eigReducedG Φ Tb *ᵥ y))) ∧
      (eigReducedS Ψ Φ Tb *ᵥ ![1, 0] = lam₁ • (eigReducedG Φ Tb *ᵥ ![1, 0])) ∧
      (eigReducedS Ψ Φ Tb *ᵥ ![0, 1] = lam₂ • (eigReducedG Φ Tb *ᵥ ![0, 1])) ∧
      (∃ (V : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 2 → ℝ),
        Matrix.IsPencilEigenbasis (eigReducedS Ψ Φ Tb) (eigReducedG Φ Tb) V d ∧ IsUnit V ∧
          ∀ j : Fin 2, Matrix.IsPencilEigenpair (eigReducedS Ψ Φ Tb) (eigReducedG Φ Tb) (d j)
              (fun i ↦ V i j) ∧ Tb *ᵥ (fun i ↦ V i j) ≠ 0 ∧ Bbc *ᵥ (Tb *ᵥ fun i ↦ V i j) = 0) := by
  intro ϕ L_eb xInt Ψ Φ Tb Bbc lam₁ lam₂
  have hx_mem : ∀ i, xInt i ∈ Set.Ioo 0 L := fun i ↦ by
    fin_cases i <;> [change L / 4 ∈ Set.Ioo 0 L; change 3 * L / 4 ∈ Set.Ioo 0 L] <;>
      exact ⟨by positivity, by linarith⟩
  have hx_inj : Function.Injective xInt := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> (try rfl) <;> dsimp [xInt] at hij <;> linarith
  have hϕ0_0 : ϕ 0 (xInt 0) = √2 / 2 := by dsimp [ϕ, xInt]; rw [show π * (L / 4) / L = π / 4 by
    field_simp [hL.ne'], Real.sin_pi_div_four]
  have hϕ0_1 : ϕ 0 (xInt 1) = √2 / 2 := by dsimp [ϕ, xInt]; rw [show π * (3 * L / 4) / L =
    π - π / 4 by field_simp [hL.ne']; ring, Real.sin_pi_sub, Real.sin_pi_div_four]
  have hϕ1_0 : ϕ 1 (xInt 0) = 1 := by dsimp [ϕ, xInt]; rw [show 2 * π * (L / 4) / L = π / 2 by
    field_simp [hL.ne']; ring, Real.sin_pi_div_two]
  have hϕ1_1 : ϕ 1 (xInt 1) = -1 := by dsimp [ϕ, xInt]; rw [show 2 * π * (3 * L / 4) / L =
    π / 2 + π by field_simp [hL.ne']; ring, Real.sin_add_pi, Real.sin_pi_div_two]
  have hΦTb_inj : Function.Injective (Φ * Tb).mulVec := by
    rw [show Φ * Tb = Φ from Matrix.mul_one Φ]; intro y₁ y₂ hy
    have h0 := congrFun hy 0; have h1 := congrFun hy 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Φ, collocationEvalMatrix_apply,
      hϕ0_0, hϕ0_1, hϕ1_0, hϕ1_1] at h0 h1
    have hy0 : y₁ 0 = y₂ 0 := mul_left_cancel₀ (Real.sqrt_ne_zero'.mpr two_pos) (by linarith)
    have hy1 : y₁ 1 = y₂ 1 := by linarith
    ext i; fin_cases i <;> assumption
  have hG : (eigReducedG Φ Tb).PosDef := (posDef_eigReducedG_iff_injective Φ Tb).mpr hΦTb_inj
  have hϕ0_op : ∀ x : ℝ, L_eb (ϕ 0) x = lam₁ * ϕ 0 x := fun x ↦ by
    dsimp only [L_eb]; rw [eulerBernoulliSpatialOp_const, show ϕ 0 = fun t ↦ Real.sin ((π / L) * t)
      by ext t; dsimp [ϕ]; ring_nf, congrFun (iteratedDeriv_four_sin_linear (π / L)) x,
      smul_eq_mul]; dsimp [lam₁, ϕ]; ring_nf
  have hϕ1_op : ∀ x : ℝ, L_eb (ϕ 1) x = lam₂ * ϕ 1 x := fun x ↦ by
    dsimp only [L_eb]; rw [eulerBernoulliSpatialOp_const, show ϕ 1 = fun t ↦ Real.sin
      ((2 * π / L) * t) by ext t; dsimp [ϕ]; ring_nf, congrFun (iteratedDeriv_four_sin_linear
      (2 * π / L)) x, smul_eq_mul]; dsimp [lam₂, ϕ]; ring_nf
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![lam₁, lam₂]
  have hSpan_mat : Ψ = Φ * M := by
    ext i k; fin_cases k <;> simp [Ψ, Φ, M, hϕ0_op (xInt i), hϕ1_op (xInt i), mul_comm]
  have hSpan : ∃ M₀ : Matrix (Fin 2) (Fin 2) ℝ, Ψ * Tb = Φ * Tb * M₀ :=
    ⟨M, by simp [Tb, hSpan_mat]⟩
  have h2 : √2 / 2 * (√2 / 2) + √2 / 2 * (√2 / 2) = 1 := by
    nlinarith [Real.mul_self_sqrt zero_le_two]
  have hΦΦ : Φᵀ * Φ = Matrix.diagonal ![1, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Φ,
      hϕ0_0, hϕ0_1, hϕ1_0, hϕ1_1, h2, one_add_one_eq_two]
  have hG_diag : eigReducedG Φ Tb = Matrix.diagonal ![1, 2] := by
    rw [eigReducedG_eq_transpose_mul_self]; simp [Tb, hΦΦ]
  have hS_diag : eigReducedS Ψ Φ Tb = Matrix.diagonal ![lam₁, 2 * lam₂] := by
    rw [eigReducedS_eq_transpose_mul, show Ψ * Tb = Φ * M by simp [Tb, hSpan_mat],
      show Φ * Tb = Φ from Matrix.mul_one Φ, Matrix.transpose_mul, Matrix.mul_assoc, hΦΦ]
    dsimp [M]; rw [Matrix.diagonal_transpose]; ext i j; fin_cases i <;> fin_cases j <;> simp; ring
  have hSymm : (eigReducedS Ψ Φ Tb).IsSymm := hS_diag ▸ Matrix.isSymm_diagonal ![lam₁, 2 * lam₂]
  have hBbcTb : Bbc * Tb = 0 := by simp [Bbc]
  exact ⟨hx_mem, hx_inj,
    (show ϕ 0 = fun x ↦ Real.sin (((1 : ℕ) : ℝ) * π * x / L) by ext x; simp [ϕ]) ▸
      (isSimplySupportedBC_and_eigenpair_sin hL EI (m := 1) le_rfl).1,
    (show ϕ 1 = fun x ↦ Real.sin (((2 : ℕ) : ℝ) * π * x / L) by ext x; simp [ϕ]) ▸
      (isSimplySupportedBC_and_eigenpair_sin hL EI (m := 2) (by omega)).1,
    hG, hSymm, hSpan, hBbcTb, ⟨by dsimp [lam₁]; positivity, by dsimp [lam₂]; positivity,
      ne_of_lt <| by have h1 : 0 < lam₁ := by dsimp [lam₁]; positivity
                     linarith [show lam₂ = 16 * lam₁ by dsimp [lam₁, lam₂]; ring]⟩,
    fun lam y ↦ eigReducedCoupled_iff_final_gep hG hSpan hSymm lam y,
    by rw [hS_diag, hG_diag]; ext i; simp only [Matrix.mulVec_diagonal, Pi.smul_apply,
      smul_eq_mul]; fin_cases i <;> simp,
    by rw [hS_diag, hG_diag]; ext i; simp only [Matrix.mulVec_diagonal, Pi.smul_apply,
      smul_eq_mul]; fin_cases i <;> simp; ring,
    exists_eigReduced_isPencilEigenbasis hΦTb_inj hSymm hBbcTb⟩

end BoundaryProjectionAndCollapse

/-! ### 3. Continuous `L²(0, L)` Symmetry, Asymptotic Symmetrization, and Clamped Counterexamples -/

section AsymptoticSymmetrizationAndCounterexamples

/-- Continuous `L²(0, L)` stiffness matrix `∫ x in 0..L, L_red p x * ϕ_red q x`. -/
def eigContStiffness {ρ : Type*} (L : ℝ) (L_red ϕ_red : ρ → ℝ → ℝ) : Matrix ρ ρ ℝ :=
  Matrix.of fun p q ↦ ∫ x in (0 : ℝ)..L, L_red p x * ϕ_red q x
/-- Definitional expansion of `Papers.arxiv_2508_15343.eigContStiffness`. -/
theorem eigContStiffness_def {ρ : Type*} (L : ℝ) (L_red ϕ_red : ρ → ℝ → ℝ) : eigContStiffness L
    L_red ϕ_red = Matrix.of fun p q ↦ ∫ x in (0 : ℝ)..L, L_red p x * ϕ_red q x := by rfl
/-- Entrywise evaluation of `Papers.arxiv_2508_15343.eigContStiffness`. -/
@[simp, grind =] theorem eigContStiffness_apply {ρ : Type*} (L : ℝ) (L_red ϕ_red : ρ → ℝ → ℝ)
    (p q : ρ) : eigContStiffness L L_red ϕ_red p q =
      ∫ x in (0 : ℝ)..L, L_red p x * ϕ_red q x := by rfl

/-- Symmetry of `Papers.arxiv_2508_15343.eigContStiffness` from `L²(0, L)` operator symmetry. -/
theorem isSymm_eigContStiffness {ρ : Type*} {L : ℝ} {L_red ϕ_red : ρ → ℝ → ℝ} (hsymm : ∀ p q : ρ,
    ∫ x in (0 : ℝ)..L, L_red p x * ϕ_red q x = ∫ x in (0 : ℝ)..L, ϕ_red p x * L_red q x) :
    (eigContStiffness L L_red ϕ_red).IsSymm := by
  ext p q; rw [Matrix.transpose_apply, eigContStiffness_apply, eigContStiffness_apply, hsymm q p]
  exact intervalIntegral.integral_congr fun x _ ↦ mul_comm (ϕ_red q x) (L_red p x)

/-- Symmetry of `eigContStiffness` for clamped `C⁴` modes under `eulerBernoulliSpatialOp EI`. -/
theorem isSymm_eigContStiffness_eulerBernoulli_fixedFixed {ρ : Type*} {L : ℝ} {EI : ℝ → ℝ}
    {ϕ_red : ρ → ℝ → ℝ} (hEI : ContDiff ℝ 2 EI) (hϕ : ∀ p : ρ, ContDiff ℝ 4 (ϕ_red p))
    (hbc : ∀ p : ρ, IsFixedFixedBC L (ϕ_red p)) :
    (eigContStiffness L (fun p ↦ eulerBernoulliSpatialOp EI (ϕ_red p)) ϕ_red).IsSymm :=
  isSymm_eigContStiffness fun p q ↦
    eulerBernoulliSpatialOp_symm_of_fixedFixed hEI (hϕ p) (hϕ q) (hbc p) (hbc q)

/-- Uniform interior collocation grid `x_i = (i + 1) L / (Nx + 1)` on `(0, L)`. -/
def uniformInteriorGrid (L : ℝ) (Nx : ℕ) (i : Fin Nx) : ℝ := ((i : ℝ) + 1) * L / ((Nx : ℝ) + 1)
/-- Definitional expansion of `Papers.arxiv_2508_15343.uniformInteriorGrid`. -/
theorem uniformInteriorGrid_def (L : ℝ) (Nx : ℕ) (i : Fin Nx) :
    uniformInteriorGrid L Nx i = ((i : ℝ) + 1) * L / ((Nx : ℝ) + 1) := by rfl
/-- Pointwise evaluation of `Papers.arxiv_2508_15343.uniformInteriorGrid`. -/
@[simp, grind =] theorem uniformInteriorGrid_apply (L : ℝ) (Nx : ℕ) (i : Fin Nx) :
    uniformInteriorGrid L Nx i = ((i : ℝ) + 1) * L / ((Nx : ℝ) + 1) := by rfl

/-- Every node of `uniformInteriorGrid` lies strictly inside `(0, L)` when `0 < L`. -/
theorem uniformInteriorGrid_mem_Ioo {L : ℝ} (hL : 0 < L) (Nx : ℕ) (i : Fin Nx) :
    uniformInteriorGrid L Nx i ∈ Set.Ioo 0 L := by
  have hden : 0 < (Nx : ℝ) + 1 := by positivity
  have hi_lt : (i : ℝ) + 1 < (Nx : ℝ) + 1 := by exact_mod_cast Nat.add_lt_add_right i.isLt 1
  rw [uniformInteriorGrid_apply]
  exact ⟨div_pos (mul_pos (by positivity) hL) hden, (div_lt_iff₀ hden).mpr (by nlinarith)⟩

/-- Strict monotonicity of `Papers.arxiv_2508_15343.uniformInteriorGrid` when `0 < L`. -/
theorem strictMono_uniformInteriorGrid {L : ℝ} (hL : 0 < L) (Nx : ℕ) :
    StrictMono (uniformInteriorGrid L Nx) := fun i j hij ↦ by
  have hij_cast : (i : ℝ) + 1 < (j : ℝ) + 1 := by exact_mod_cast Nat.add_lt_add_right hij 1
  rw [uniformInteriorGrid_apply, uniformInteriorGrid_apply]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hij_cast hL) (by positivity)

/-- Injectivity of `Papers.arxiv_2508_15343.uniformInteriorGrid` when `0 < L`. -/
theorem injective_uniformInteriorGrid {L : ℝ} (hL : 0 < L) (Nx : ℕ) :
    Function.Injective (uniformInteriorGrid L Nx) :=
  (strictMono_uniformInteriorGrid hL Nx).injective

/-- **Uniform interior Riemann-sum convergence on `(0, L)`.** -/
theorem tendsto_uniformInteriorGrid_riemannSum {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 L)) :
    Tendsto (fun Nx : ℕ ↦ (L / ((Nx : ℝ) + 1)) * ∑ i : Fin Nx, f (uniformInteriorGrid L Nx i))
      Filter.atTop (𝓝 (∫ x in (0 : ℝ)..L, f x)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) (ε / (2 * L)) (div_pos hε (by positivity))
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (L / δ); obtain ⟨N₂, hN₂⟩ :=
    exists_nat_gt (2 * L * (|f L| + 1) / ε)
  refine ⟨max N₁ N₂, fun Nx hNx ↦ ?_⟩
  let h := L / ((Nx : ℝ) + 1); have hden : 0 < (Nx : ℝ) + 1 := by positivity
  have hh_pos : 0 < h := div_pos hL hden
  have hNh : ((Nx + 1 : ℕ) : ℝ) * h = L := by
    dsimp [h]; rw [Nat.cast_add, Nat.cast_one, mul_div_cancel₀ L hden.ne']
  have hh_lt_δ : h < δ := (div_lt_iff₀ hden).mpr <| by
    have := (div_lt_iff₀ hδ).mp
      (hN₁.trans_le (Nat.cast_le.mpr ((le_max_left N₁ N₂).trans hNx))); linarith
  have htail_lt : h * |f L| < ε / 2 := by
    have hmul := (div_lt_iff₀ hε).mp
      (hN₂.trans_le (Nat.cast_le.mpr ((le_max_right N₁ N₂).trans hNx)))
    have h1 : h * (|f L| + 1) < ε / 2 := by
      dsimp [h]; rw [div_mul_eq_mul_div, div_lt_iff₀ hden]; linarith
    exact (mul_lt_mul_of_pos_left (by linarith) hh_pos).trans h1
  have hIcc : ∀ k ∈ Finset.range (Nx + 1), Set.uIcc ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h) ⊆
      Set.Icc 0 L := fun k hk ↦ by
    rw [Set.uIcc_of_le (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hh_pos.le)]
    exact Set.Icc_subset_Icc (by positivity) ((mul_le_mul_of_nonneg_right
      (by exact_mod_cast Finset.mem_range.mp hk) hh_pos.le).trans_eq hNh)
  let Sfull : ℝ := h * ∑ k ∈ Finset.range (Nx + 1), f (((k + 1 : ℕ) : ℝ) * h)
  have hS_rel : h * (∑ i : Fin Nx, f (uniformInteriorGrid L Nx i)) = Sfull - h * f L := by
    dsimp [Sfull]; rw [Finset.sum_range_succ, mul_add, hNh, add_sub_cancel_right]; congr 1
    simp_rw [uniformInteriorGrid_apply]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ f (((k : ℝ) + 1) * L / ((Nx : ℝ) + 1)))]
    exact Finset.sum_congr rfl fun k _ ↦ by
      dsimp [h]; rw [Nat.cast_add, Nat.cast_one, mul_div_assoc]
  have hfull_err : |Sfull - ∫ x in (0 : ℝ)..L, f x| ≤ ε / 2 := by
    have hterm_eq : Sfull - ∫ x in (0 : ℝ)..L, f x = ∑ k ∈ Finset.range (Nx + 1),
        ∫ x in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), (f (((k + 1 : ℕ) : ℝ) * h) - f x) := by
      dsimp [Sfull]; rw [Finset.mul_sum, show ∫ x in (0 : ℝ)..L, f x = ∑ k ∈ Finset.range (Nx + 1),
          ∫ x in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), f x by simpa only [Nat.cast_zero,
        zero_mul, hNh] using (intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
          (f := f) (a := fun k : ℕ ↦ (k : ℝ) * h) (n := Nx + 1) (fun k hk ↦ (hf.mono (hIcc k
          (Finset.mem_range.mpr hk))).intervalIntegrable)).symm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hf.mono
          (hIcc k hk)).intervalIntegrable, intervalIntegral.integral_const, smul_eq_mul,
        show ((k + 1 : ℕ) : ℝ) * h - (k : ℝ) * h = h by rw [Nat.cast_add, Nat.cast_one]; ring]
    rw [hterm_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ (ε / (2 * L)) * h) fun k hk ↦ ?_).trans_eq ?_)
    · have hr_le : ((k + 1 : ℕ) : ℝ) * h ≤ L := (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Finset.mem_range.mp hk) hh_pos.le).trans_eq hNh
      have hlen : ((k + 1 : ℕ) : ℝ) * h - (k : ℝ) * h = h := by
        rw [Nat.cast_add, Nat.cast_one]; ring
      simpa only [Real.norm_eq_abs, hlen, abs_of_pos hh_pos] using
        intervalIntegral.norm_integral_le_of_norm_le_const (a := (k : ℝ) * h)
          (b := ((k + 1 : ℕ) : ℝ) * h) (C := ε / (2 * L))
          (f := fun x ↦ f (((k + 1 : ℕ) : ℝ) * h) - f x) fun x hx ↦ by
            rw [Set.uIoc_of_le (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k)
              hh_pos.le)] at hx
            have hdist : dist (((k + 1 : ℕ) : ℝ) * h) x < δ := by
              rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.2)]
              exact (show ((k + 1 : ℕ) : ℝ) * h - x < h by linarith [hx.1]).trans hh_lt_δ
            simpa only [Real.dist_eq, Real.norm_eq_abs] using (huc _ ⟨by positivity, hr_le⟩
              _ ⟨le_trans (by positivity) hx.1.le, hx.2.trans hr_le⟩ hdist).le
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, show ((Nx + 1 : ℕ) : ℝ) *
        (ε / (2 * L) * h) = (ε / (2 * L)) * (((Nx + 1 : ℕ) : ℝ) * h) by ring, hNh]
      field_simp [hL.ne']
  rw [Real.dist_eq]; change |h * (∑ i : Fin Nx, f (uniformInteriorGrid L Nx i)) -
    ∫ x in (0 : ℝ)..L, f x| < ε
  rw [hS_rel, show Sfull - h * f L - ∫ x in (0 : ℝ)..L, f x = (Sfull - ∫ x in (0 : ℝ)..L, f x) -
    h * f L by ring]
  linarith [abs_sub (Sfull - ∫ x in (0 : ℝ)..L, f x) (h * f L),
    show |h * f L| = h * |f L| by rw [abs_mul, abs_of_pos hh_pos]]

/-- **Asymptotic convergence of `(L / (Nx + 1)) • 𝒮_red` to `eigContStiffness` and vanishing of
its skew-symmetric part as `Nx → ∞`.** -/
theorem tendsto_smul_eigReducedS_sub_transpose_atTop {κ ρ : Type*} [Fintype κ] {L : ℝ} (hL : 0 < L)
    {L_op : (ℝ → ℝ) → (ℝ → ℝ)} {ϕ : κ → ℝ → ℝ} (Tb : Matrix κ ρ ℝ)
    (hϕ : ∀ k : κ, ContinuousOn (ϕ k) (Set.Icc 0 L))
    (hLop : ∀ k : κ, ContinuousOn (L_op (ϕ k)) (Set.Icc 0 L)) :
    let ϕ_red : ρ → ℝ → ℝ := fun p x ↦ ∑ k : κ, Tb k p * ϕ k x
    let L_red : ρ → ℝ → ℝ := fun p x ↦ ∑ k : κ, Tb k p * L_op (ϕ k) x
    let S_Nx : ℕ → Matrix ρ ρ ℝ := fun Nx ↦
      eigReducedS (operatorCollocationMatrix L_op ϕ (uniformInteriorGrid L Nx))
        (collocationEvalMatrix ϕ (uniformInteriorGrid L Nx)) Tb
    Tendsto (fun Nx : ℕ ↦ (L / ((Nx : ℝ) + 1)) • S_Nx Nx) Filter.atTop
        (𝓝 (eigContStiffness L L_red ϕ_red)) ∧
      ((eigContStiffness L L_red ϕ_red).IsSymm → Tendsto
        (fun Nx : ℕ ↦ (L / ((Nx : ℝ) + 1)) • (S_Nx Nx - (S_Nx Nx)ᵀ)) Filter.atTop
        (𝓝 (0 : Matrix ρ ρ ℝ))) := by
  intro ϕ_red L_red S_Nx
  have hcont_sum : ∀ {g : κ → ℝ → ℝ}, (∀ k : κ, ContinuousOn (g k) (Set.Icc 0 L)) →
      ∀ s : Finset κ, ContinuousOn (fun x ↦ ∑ k ∈ s, g k x) (Set.Icc 0 L) := fun hg s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp [continuousOn_const]
    | insert k s hk ih => simp_rw [Finset.sum_insert hk]; exact (hg k).add ih
  have hconv : Tendsto (fun Nx : ℕ ↦ (L / ((Nx : ℝ) + 1)) • S_Nx Nx) Filter.atTop
      (𝓝 (eigContStiffness L L_red ϕ_red)) := by
    refine tendsto_pi_nhds.mpr fun p ↦ tendsto_pi_nhds.mpr fun q ↦ ?_
    have hentry : ∀ Nx : ℕ, ((L / ((Nx : ℝ) + 1)) • S_Nx Nx) p q =
        (L / ((Nx : ℝ) + 1)) * ∑ i : Fin Nx,
          L_red p (uniformInteriorGrid L Nx i) * ϕ_red q (uniformInteriorGrid L Nx i) := fun Nx ↦ by
      simp only [S_Nx, eigReducedS_eq_transpose_mul, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.transpose_apply, operatorCollocationMatrix_apply,
        collocationEvalMatrix_apply, L_red, ϕ_red]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    simp_rw [hentry, eigContStiffness_apply]
    exact tendsto_uniformInteriorGrid_riemannSum hL
      ((hcont_sum (fun k ↦ continuousOn_const.mul (hLop k)) Finset.univ).mul
        (hcont_sum (fun k ↦ continuousOn_const.mul (hϕ k)) Finset.univ))
  refine ⟨hconv, fun hsymm ↦ tendsto_pi_nhds.mpr fun p ↦ tendsto_pi_nhds.mpr fun q ↦ ?_⟩
  have hdiff := ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hconv) p)) q).sub
    ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hconv) q)) p)
  rw [show eigContStiffness L L_red ϕ_red p q - eigContStiffness L L_red ϕ_red q p = 0 by
    have := congr_fun₂ hsymm.eq p q; rw [Matrix.transpose_apply] at this; linarith] at hdiff
  simpa only [smul_sub, Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply,
    Matrix.zero_apply] using hdiff

/-- **Finite-grid counterexample to `𝒮_red.IsSymm` on the clamped Bernstein beam.** -/
theorem eigReducedS_not_isSymm_clamped_bernstein_counterexample {L EI : ℝ} (hL : 0 < L)
    (hEI : 0 < EI) :
    let ϕ : Fin 7 → ℝ → ℝ := fun k x ↦ (scaledBernsteinPoly L 6 k).eval x
    let L_eb : (ℝ → ℝ) → (ℝ → ℝ) := eulerBernoulliSpatialOp (fun _ ↦ EI)
    let xInt : Fin 7 → ℝ := uniformInteriorGrid L 7
    let Ψ := operatorCollocationMatrix L_eb ϕ xInt; let Φ := collocationEvalMatrix ϕ xInt
    let Tb := clampedBernsteinNullMatrix 6
    (eigReducedG Φ Tb).PosDef ∧ (∀ y : Fin 3 → ℝ, IsFixedFixedBC L (pielmAnsatz ϕ (Tb *ᵥ y))) ∧
      ¬ (eigReducedS Ψ Φ Tb).IsSymm ∧ eigReducedP Ψ Φ Tb ≠ (2 : ℝ) • eigReducedS Ψ Φ Tb := by
  intro ϕ L_eb xInt Ψ Φ Tb
  have hb62 : bernsteinPolynomial ℝ 6 2 =
      15 * X ^ 2 - 60 * X ^ 3 + 90 * X ^ 4 - 60 * X ^ 5 + 15 * X ^ 6 := by
    rw [bernsteinPolynomial, show ((Nat.choose 6 2 : ℕ) : ℝ[X]) = 15 by norm_num [Nat.choose]]; ring
  have hb63 : bernsteinPolynomial ℝ 6 3 = 20 * X ^ 3 - 60 * X ^ 4 + 60 * X ^ 5 - 20 * X ^ 6 := by
    rw [bernsteinPolynomial, show ((Nat.choose 6 3 : ℕ) : ℝ[X]) = 20 by norm_num [Nat.choose]]; ring
  have hd62 : Polynomial.derivative^[4] (bernsteinPolynomial ℝ 6 2) =
      2160 - 7200 * X + 5400 * X ^ 2 := by
    rw [hb62, show (15 : ℝ[X]) = C 15 from rfl, show (60 : ℝ[X]) = C 60 from rfl,
      show (90 : ℝ[X]) = C 90 from rfl]
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
      derivative_add, derivative_sub, derivative_C_mul, derivative_X_pow]
    simp only [C_eq_natCast, show (C 15 : ℝ[X]) = 15 from rfl, show (C 60 : ℝ[X]) = 60 from rfl,
      show (C 90 : ℝ[X]) = 90 from rfl]; ring
  have hd63 : Polynomial.derivative^[4] (bernsteinPolynomial ℝ 6 3) =
      -1440 + 7200 * X - 7200 * X ^ 2 := by
    rw [hb63, show (20 : ℝ[X]) = C 20 from rfl, show (60 : ℝ[X]) = C 60 from rfl]
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
      derivative_add, derivative_sub, derivative_C_mul, derivative_X_pow]
    simp only [C_eq_natCast, show (C 20 : ℝ[X]) = 20 from rfl,
      show (C 60 : ℝ[X]) = 60 from rfl]; ring
  have hscale_x : ∀ i : Fin 7, L⁻¹ * xInt i = ((i : ℝ) + 1) / 8 := fun i ↦ by
    dsimp [xInt]; rw [uniformInteriorGrid_apply]; norm_num; field_simp [hL.ne']
  have hcol_Tb : ∀ (j : Fin 3) (M : Matrix (Fin 7) (Fin 7) ℝ) (i : Fin 7),
      (M * Tb) i j = M i ⟨j.val + 2, by omega⟩ := fun j M i ↦ by
    simp only [Matrix.mul_apply, Tb, clampedBernsteinNullMatrix_apply]
    rw [Finset.sum_eq_single ⟨j.val + 2, by omega⟩]
    · simp
    · intro k _ hkj; simp [show k.val ≠ j.val + 2 from fun h ↦ hkj (Fin.ext h)]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hS_entry : ∀ (j k : Fin 3) (p q : ℝ[X]),
      Polynomial.derivative^[4] (bernsteinPolynomial ℝ 6 (j.val + 2)) = p →
      bernsteinPolynomial ℝ 6 (k.val + 2) = q → eigReducedS Ψ Φ Tb j k =
        EI * L⁻¹ ^ 4 * ∑ i : Fin 7, p.eval (((i : ℝ) + 1) / 8) * q.eval (((i : ℝ) + 1) / 8) := by
    intro j k p q hp hq
    have hΨ_eval : ∀ i : Fin 7, Ψ i ⟨j.val + 2, by omega⟩ =
        EI * L⁻¹ ^ 4 * p.eval (((i : ℝ) + 1) / 8) := fun i ↦ by
      dsimp only [Ψ, L_eb, ϕ]; rw [operatorCollocationMatrix_apply, eulerBernoulliSpatialOp_const,
        smul_eq_mul, iteratedDeriv_eval_scaledBernsteinPoly L 6 _ 4 (xInt i), hscale_x i, hp]; ring
    have hΦ_eval : ∀ i : Fin 7, Φ i ⟨k.val + 2, by omega⟩ = q.eval (((i : ℝ) + 1) / 8) :=
      fun i ↦ by dsimp only [Φ, ϕ]; rw [collocationEvalMatrix_apply, eval_scaledBernsteinPoly,
        hscale_x i, hq]
    rw [eigReducedS_eq_transpose_mul, Matrix.mul_apply]; simp_rw [Matrix.transpose_apply, hcol_Tb,
      hΨ_eval, hΦ_eval, mul_assoc (EI * L⁻¹ ^ 4), ← Finset.mul_sum]
  have hnotSymm : ¬ (eigReducedS Ψ Φ Tb).IsSymm := fun hs ↦ by
    have h01 : eigReducedS Ψ Φ Tb 0 1 = EI * L⁻¹ ^ 4 * (9079425 / 131072 : ℝ) := by
      rw [hS_entry 0 1 _ _ hd62 hb63]; congr 1; simp [Fin.sum_univ_succ]; norm_num
    have h10 : eigReducedS Ψ Φ Tb 1 0 = EI * L⁻¹ ^ 4 * (9381825 / 131072 : ℝ) := by
      rw [hS_entry 1 0 _ _ hd63 hb62]; congr 1; simp [Fin.sum_univ_succ]; norm_num
    have hentry := congr_fun₂ hs.eq 0 1; rw [Matrix.transpose_apply, h10, h01] at hentry
    nlinarith [mul_pos hEI (pow_pos (inv_pos.mpr hL) 4)]
  refine ⟨?_, fun y ↦ ?_, hnotSymm, (eigReducedP_eq_two_smul_iff_isSymm Ψ Φ Tb).not.mpr hnotSymm⟩
  · rw [eigReducedG_def, eigDesignG_def, show Φ = bernsteinCollocationMatrix L 6 xInt from
      collocationEvalMatrix_scaledBernsteinPoly L 6 xInt, ← Matrix.mul_assoc]
    exact posDef_clampedBernsteinReducedGram hL.ne' (by omega)
      (injective_uniformInteriorGrid hL 7)
  · rw [isFixedFixedBC_iff, show pielmAnsatz ϕ (Tb *ᵥ y) = fun x ↦ ∑ k : Fin 7, (Tb *ᵥ y) k *
      (scaledBernsteinPoly L 6 k).eval x from funext (pielmAnsatz_apply ϕ (Tb *ᵥ y))]
    exact clampedBernsteinNullMatrix_endpoints hL.ne' (n := 6) (by omega) y

private lemma eq_zero_of_derivative_four_eq_zero_of_clamped {L : ℝ} (hL : L ≠ 0) {p : ℝ[X]}
    (hd4 : Polynomial.derivative^[4] p = 0) (hp0 : p.eval 0 = 0) (hdp0 : p.derivative.eval 0 = 0)
    (hpL : p.eval L = 0) (hdpL : p.derivative.eval L = 0) : p = 0 := by
  have hcoeff4 : ∀ k : ℕ, p.coeff (k + 4) = 0 := fun k ↦ by
    have hc := congrArg (fun q : ℝ[X] ↦ q.coeff k) hd4
    rw [coeff_zero, coeff_iterate_derivative, nsmul_eq_mul] at hc
    exact (mul_eq_zero.mp hc).resolve_left
      (Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega : 4 ≤ k + 4)).ne')
  have hp_cubic : p = C (p.coeff 0) + C (p.coeff 1) * X + C (p.coeff 2) * X ^ 2 +
      C (p.coeff 3) * X ^ 3 := by
    ext m; by_cases hm : m < 4
    · interval_cases m <;> simp
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 4 := ⟨m - 4, by omega⟩; simp [hcoeff4 k]
  have hc0 : p.coeff 0 = 0 := by rw [hp_cubic] at hp0; simpa using hp0
  have hc1 : p.coeff 1 = 0 := by
    rw [hp_cubic] at hdp0; simpa [derivative_add, derivative_mul, derivative_pow, hc0] using hdp0
  rw [hp_cubic, hc0, hc1] at hpL hdpL ⊢; simp only [map_zero, zero_add, zero_mul] at hpL hdpL ⊢
  have heL : p.coeff 2 * L ^ 2 + p.coeff 3 * L ^ 3 = 0 := by
    simpa [eval_add, eval_mul, eval_pow] using hpL
  have hdeL : 2 * p.coeff 2 * L + 3 * p.coeff 3 * L ^ 2 = 0 := by
    have hderiv : (C (p.coeff 2) * X ^ 2 + C (p.coeff 3) * X ^ 3).derivative =
        C (2 * p.coeff 2) * X + C (3 * p.coeff 3) * X ^ 2 := by
      simp [derivative_add, derivative_mul, derivative_pow]; ring
    rw [hderiv] at hdpL; simpa [eval_add, eval_mul, eval_pow, mul_assoc] using hdpL
  have hc3 : p.coeff 3 = 0 := (mul_eq_zero.mp (by linear_combination L * hdeL - 2 * heL :
    p.coeff 3 * L ^ 3 = 0)).resolve_right (pow_ne_zero 3 hL)
  simp [(mul_eq_zero.mp (by rw [hc3, zero_mul, add_zero] at heL; exact heL :
    p.coeff 2 * L ^ 2 = 0)).resolve_right (pow_ne_zero 2 hL), hc3]

private lemma iteratedDeriv_eval_poly (p : ℝ[X]) (m : ℕ) :
    iteratedDeriv m (fun t : ℝ ↦ p.eval t) = fun t : ℝ ↦ (Polynomial.derivative^[m] p).eval t := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih => ext x; rw [iteratedDeriv_succ', show deriv (fun t : ℝ ↦ p.eval t) = fun t ↦
      p.derivative.eval t from funext fun t ↦ Polynomial.deriv p, ih p.derivative,
      Function.iterate_succ_apply]

/-- **Overdetermination of the reduced quadratic equation on clamped Bernstein bases.** -/
theorem eigReducedQuadratic_no_nonzero_sol_clamped_bernstein {L EI : ℝ} (hL : 0 < L)
    (hEI : 0 < EI) {n Nx : ℕ} (hn : 4 ≤ n) (hNx : n < Nx) {xInt : Fin Nx → ℝ}
    (hx : Function.Injective xInt) :
    let ϕ : Fin (n + 1) → ℝ → ℝ := fun k x ↦ (scaledBernsteinPoly L n k).eval x
    let L_eb : (ℝ → ℝ) → (ℝ → ℝ) := eulerBernoulliSpatialOp (fun _ ↦ EI)
    let Ψ := operatorCollocationMatrix L_eb ϕ xInt
    let Φ := collocationEvalMatrix ϕ xInt; let Tb := clampedBernsteinNullMatrix n
    (eigReducedG Φ Tb).PosDef ∧ ∀ (lam : ℝ) (y : Fin (n - 3) → ℝ),
      (eigReducedA Ψ Tb - lam • eigReducedP Ψ Φ Tb + (lam ^ 2) • eigReducedG Φ Tb) *ᵥ y = 0 →
        y = 0 := by
  intro ϕ L_eb Ψ Φ Tb
  refine ⟨?_, fun lam y hy ↦ ?_⟩
  · rw [eigReducedG_def, eigDesignG_def, show Φ = bernsteinCollocationMatrix L n xInt from
      collocationEvalMatrix_scaledBernsteinPoly L n xInt, ← Matrix.mul_assoc]
    exact posDef_clampedBernsteinReducedGram hL.ne' hNx hx
  have hcol := (eigReducedQuadratic_mulVec_eq_zero_iff Ψ Φ Tb y lam).mp hy
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hcol
  let β : Fin (n + 1) → ℝ := Tb *ᵥ y
  let p : ℝ[X] := ∑ k : Fin (n + 1), β k • scaledBernsteinPoly L n k
  let q : ℝ[X] := C EI * Polynomial.derivative^[4] p - C lam * p
  have hp_deg : p.natDegree ≤ n := natDegree_sum_le_of_forall_le _ _ fun k _ ↦
    (natDegree_smul_le _ _).trans (natDegree_scaledBernsteinPoly_le L n k)
  have hq_eval : ∀ i : Fin Nx, q.eval (xInt i) = 0 := fun i ↦ by
    have hi := congrFun hcol i
    have hΨβ : (Ψ *ᵥ β) i = EI * (Polynomial.derivative^[4] p).eval (xInt i) := by
      simp only [Ψ, Matrix.mulVec, dotProduct, operatorCollocationMatrix_apply, L_eb, ϕ,
        eulerBernoulliSpatialOp_const, smul_eq_mul, congrFun (iteratedDeriv_eval_poly _ 4) (xInt i),
        p, iterate_derivative_sum, iterate_derivative_smul, eval_finsetSum, eval_smul,
        Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [Pi.smul_apply, smul_eq_mul, hΨβ, show (Φ *ᵥ β) i = p.eval (xInt i) by
      simp only [Φ, collocationEvalMatrix_mulVec_apply, pielmAnsatz_apply, ϕ, p, eval_finsetSum,
        eval_smul, smul_eq_mul]] at hi
    dsimp [q]; simp only [eval_sub, eval_mul, eval_C]; exact sub_eq_zero.mpr hi
  have hp_ode : C EI * Polynomial.derivative^[4] p = C lam * p := sub_eq_zero.mp
    (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero q hx hq_eval <| by
      rw [Fintype.card_fin]
      exact ((natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans
        ((natDegree_iterate_derivative p 4).trans ((Nat.sub_le p.natDegree 4).trans hp_deg)))
        ((natDegree_C_mul_le _ _).trans hp_deg))).trans_lt hNx)
  have hp0 : p = 0 := by
    by_cases hlam : lam = 0
    · rw [hlam, map_zero, zero_mul] at hp_ode
      have hd4_zero : Polynomial.derivative^[4] p = 0 := by ext m; exact (mul_eq_zero.mp (by
        simpa [coeff_C_mul] using congrArg (fun r : ℝ[X] ↦ r.coeff m) hp_ode)).resolve_left hEI.ne'
      have hend := clampedBernsteinNullMatrix_endpoints hL.ne' hn y
      have hp_fn : (fun x : ℝ ↦ ∑ k : Fin (n + 1), β k * (scaledBernsteinPoly L n k).eval x) =
          fun x ↦ p.eval x := by ext x; simp [p, eval_finsetSum]
      exact eq_zero_of_derivative_four_eq_zero_of_clamped hL.ne' hd4_zero
        (by have := hend.1; rwa [congrFun hp_fn 0] at this)
        (by have := hend.2.1; rw [hp_fn] at this; simpa only [Polynomial.deriv] using this)
        (by have := hend.2.2.1; rwa [congrFun hp_fn L] at this)
        (by have := hend.2.2.2; rw [hp_fn] at this; simpa only [Polynomial.deriv] using this)
    · by_contra hp_ne; have hlead := congrArg (fun r : ℝ[X] ↦ r.coeff p.natDegree) hp_ode
      rw [coeff_C_mul, coeff_C_mul, coeff_iterate_derivative, nsmul_eq_mul,
        coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < p.natDegree + 4), mul_zero,
        mul_zero] at hlead
      exact leadingCoeff_ne_zero.mpr hp_ne ((mul_eq_zero.mp hlead.symm).resolve_left hlam)
  exact injective_clampedBernsteinNullMatrix_mulVec n <| by
    rw [Matrix.mulVec_zero]
    exact funext (Fintype.linearIndependent_iff.mp
      (linearIndependent_scaledBernsteinPoly hL.ne' n) β hp0)

end AsymptoticSymmetrizationAndCounterexamples

end Papers.arxiv_2508_15343
