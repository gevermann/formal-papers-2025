module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Pacaud, Armin Nurkanović, Anton
   Pozharskiy, Alexis Montoison, and Sungho Shin, "An Augmented Lagrangian Method on GPU for
   Security-Constrained AC Optimal Power Flow", arXiv:2510.13333 (v1, 2025-10-15),
   https://arxiv.org/abs/2510.13333v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SaddlePoint.SignedCholesky
public import PaperLib.NumericalAnalysis.SaddlePoint.Stabilized
public import Papers.arxiv_2510_13333.NCL
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# NCL Interior-Point Newton System, 9-Block Schur Condensation, and Signed Cholesky

This module formalizes the interior-point Newton system for the Algorithm NCL subproblem, its
exact 9-block-to-2-block Schur condensation, biactive rank deficiency vs. dual regularization
nonsingularity, pivoting-free Signed Cholesky factorization, and reduced-Hessian positive
definiteness under strict complementarity:

1. **Block matrices `A`, `B`, `C` and the symmetric indefinite Newton matrix (`NCL.blockA`,
   `NCL.blockB`, `NCL.blockC`, `NCL.newtonMatrix`)**:
   - Primal Hessian block `blockA H w₀ w₁ w₂ xi nu0 nu1 nu2`:
     `H + diag(W₀⁻¹ Ξ, W₁⁻¹ V₁, W₂⁻¹ V₂) + bilinearMatrix nu0`.
   - Constraint Jacobian block `blockB J w₁ w₂ = [[J₀, J₁, J₂], [0, W₂, W₁]]`.
   - Dual regularization block `blockC ρ s nu0 = diag(ρ⁻¹ I, ρ⁻¹ I + V₀⁻¹ S)`.
   - Condensed symmetric indefinite saddle-point matrix
     `newtonMatrix = Matrix.stabilizedSaddleMatrix A B C`.
2. **Exact 9-block-to-2-block linearized barrier-KKT Schur condensation
   (`NCL.IsFullLinearizedNewton`, `NCL.isFullLinearizedNewton_iff_newtonMatrix`)**:
   - Formalizes the full 9-component linearized primal-dual barrier-KKT descent-direction system
     `DF(z) Δz = F(z)` (`z_new = z - Δz`) in `step : NewtonStep9 ι₀ ιₚ ιEq`.
   - Proves under strict interior positivity `0 < w₀, w₁, w₂, nu0, ρ` that `step` solves the
     9-block system if and only if `(step.dw, (step.dlam, step.dnu0))` solves the 2-block
     `newtonMatrix` system with condensed right-hand side `(condensedRHS1, condensedRHS2)` and
     `(dxi, dnu1, dnu2, ds, dr, dt)` equal the vector recovery maps `(recoverDxi, recoverDnu1,
     recoverDnu2, recoverDs, recoverDr, recoverDt)`, plus
     `exists_counterexample_printed_deltaR_sign`.
3. **Biactive rank drop of `B`, interior-point nonsingularity, and junk-free biactive limit
   (`NCL.not_hasFullRowRank_blockB_of_biactive`, `NCL.not_isUnit_unregularized_of_biactive`,
   `NCL.isUnit_newtonMatrix_of_posDef`, `NCL.isUnit_biactive_limit_stabilizedSaddleMatrix`)**:
   - Explicit positivity guards `0 < w₀, w₁, w₂` on interior `blockA` theorems, plus a junk-free
     biactive boundary-limit theorem for `Matrix.stabilizedSaddleMatrix A (blockB J w₁ w₂)
     (blockC ρ s nu0)` and row convergence of `blockB` along `(w₁ n k, w₂ n k) → (0, 0)`.
4. **Pivoting-free Signed Cholesky factorization
   (`NCL.exists_signedCholesky_stabilizedSaddleMatrix`, `NCL.exists_signedCholesky_newtonMatrix`)**:
   - Reuses `Matrix.signedDiag`, `Matrix.toPosDefMatrix`,
     `Matrix.isLowerTriangular_choleskyFactorOfPosDef`, and `Matrix.choleskyFactorOfPosDef_diag_pos`
     from `PaperLib.NumericalAnalysis.SaddlePoint.SignedCholesky` to construct lower-triangular
     positive-diagonal factors `L * signMatrix n m * Lᵀ`.
5. **Bilinear indefiniteness vs. reduced-Hessian positive definiteness under strict complementarity
   (`NCL.bilinearMatrix_indefinite`,
   `NCL.dotProduct_bilinearMatrix_eq_zero_of_strictComplementarity_ker_blockB`,
   `NCL.reducedHessian_posDef_of_strictComplementarity`)**:
   - Proves ambient indefiniteness when `0 < nu0 k₀`, vanishing of `d ⬝ᵥ (bilinearMatrix nu0 *ᵥ d)`
     on `ker (blockB J w₁ w₂)`, and strict positive definiteness of `blockA` on
     `ker (blockB J w₁ w₂)` under strict complementarity.

## Main declarations

- `NCL.bilinearMatrix`, `NCL.blockA`, `NCL.blockB`, `NCL.blockC`, `NCL.newtonMatrix`,
  `NCL.isSymm_blockA`, `NCL.isSymm_blockC`, `NCL.isSymm_newtonMatrix`.
- `NCL.IsFullLinearizedNewton`, `NCL.condensedRHS1`, `NCL.condensedRHS2`,
  `NCL.recoverDxi`, `NCL.recoverDnu1`, `NCL.recoverDnu2`, `NCL.recoverDs`, `NCL.recoverDr`,
  `NCL.recoverDt`, `NCL.isFullLinearizedNewton_iff_newtonMatrix`,
  `NCL.exists_counterexample_printed_deltaR_sign`.
- `NCL.posDef_blockC`, `NCL.posDef_blockA_of_posDef`, `NCL.blockB_row_eq_zero_of_biactive`,
  `NCL.tendsto_blockB_row_zero_of_tendsto_biactive`,
  `NCL.not_hasFullRowRank_blockB_of_biactive`, `NCL.not_isUnit_unregularized_of_biactive`,
  `NCL.isUnit_newtonMatrix_of_posDef`, `NCL.isUnit_newtonMatrix_of_interior`,
  `NCL.existsUnique_newtonMatrix_mulVec_of_posDef`,
  `NCL.existsUnique_newtonMatrix_mulVec_of_interior`,
  `NCL.isUnit_biactive_limit_stabilizedSaddleMatrix`.
- `NCL.signMatrix`, `NCL.exists_signedCholesky_stabilizedSaddleMatrix`,
  `NCL.exists_signedCholesky_newtonMatrix`, `NCL.exists_signedCholesky_newtonMatrix_of_interior`.
- `NCL.dotProduct_bilinearMatrix_mulVec`, `NCL.bilinearMatrix_indefinite`,
  `NCL.dotProduct_bilinearMatrix_eq_zero_of_branch_nullspace`,
  `NCL.dotProduct_bilinearMatrix_eq_zero_of_strictComplementarity_ker_blockB`,
  `NCL.reducedHessian_posDef_of_strictComplementarity_diag`,
  `NCL.reducedHessian_posDef_of_strictComplementarity`.

## Source correspondence

- `arxiv.tex` (`arXiv:2510.13333v1`), Section IV-B
  (`\label{sec:ncl:newton}`, `\label{eq:newtonsystem}` Eq. 16, recovery equations lines 759–768,
  degeneracy and Signed Cholesky analysis
  lines 770–794).

## Formalization notes

See `Papers/arxiv_2510_13333/README.md` (`## Formalization Notes`, Item 3) for the sign reversal
on `ρ^{(n)} r` (and `Δλ` under step increments) in the printed `Δr, Δt` recovery formulas
(`arxiv.tex` lines 765–766 of `arXiv:2510.13333v1`), verified convention-independently by
`exists_counterexample_printed_deltaR_sign`.
-/

@[expose] public section

namespace Papers.arxiv_2510_13333

open Matrix Filter
open scoped BigOperators Matrix Topology

namespace NCL

/-! ### 1. Bilinear Matrix and Block Matrices `A`, `B`, `C`, `newtonMatrix` -/

section Blocks

variable {ι₀ ιₚ ιEq : Type*}

/-- Bilinear complementarity Hessian matrix `[[0, 0, 0], [0, 0, V₀], [0, V₀, 0]]`. -/
def bilinearMatrix [DecidableEq ιₚ] (nu0 : ιₚ → ℝ) :
    Matrix (MPCC.VarIdx ι₀ ιₚ) (MPCC.VarIdx ι₀ ιₚ) ℝ :=
  Matrix.of fun r c ↦
    match r, c with
    | .inr (.inl k), .inr (.inr l) => if k = l then nu0 k else 0
    | .inr (.inr k), .inr (.inl l) => if k = l then nu0 k else 0
    | _, _ => 0

/-- Definitional unfolding of `NCL.bilinearMatrix`. -/
theorem bilinearMatrix_def [DecidableEq ιₚ] (nu0 : ιₚ → ℝ) :
    bilinearMatrix (ι₀ := ι₀) nu0 =
      Matrix.of fun r c ↦
        match r, c with
        | .inr (.inl k), .inr (.inr l) => if k = l then nu0 k else 0
        | .inr (.inr k), .inr (.inl l) => if k = l then nu0 k else 0
        | _, _ => 0 := rfl

/-- Primal Hessian block `A = H + diag(W₀⁻¹ Ξ, W₁⁻¹ V₁, W₂⁻¹ V₂) + bilinearMatrix nu0`. -/
noncomputable def blockA [DecidableEq ι₀] [DecidableEq ιₚ]
    (H : Matrix (MPCC.VarIdx ι₀ ιₚ) (MPCC.VarIdx ι₀ ιₚ) ℝ)
    (w₀ : ι₀ → ℝ) (w₁ w₂ : ιₚ → ℝ) (xi : ι₀ → ℝ) (nu0 nu1 nu2 : ιₚ → ℝ) :
    Matrix (MPCC.VarIdx ι₀ ιₚ) (MPCC.VarIdx ι₀ ιₚ) ℝ :=
  H + Matrix.diagonal (Sum.elim (fun j ↦ xi j / w₀ j)
        (Sum.elim (fun k ↦ nu1 k / w₁ k) (fun k ↦ nu2 k / w₂ k))) +
      bilinearMatrix nu0

/-- Definitional unfolding of `NCL.blockA`. -/
theorem blockA_def [DecidableEq ι₀] [DecidableEq ιₚ]
    (H : Matrix (MPCC.VarIdx ι₀ ιₚ) (MPCC.VarIdx ι₀ ιₚ) ℝ)
    (w₀ : ι₀ → ℝ) (w₁ w₂ : ιₚ → ℝ) (xi : ι₀ → ℝ) (nu0 nu1 nu2 : ιₚ → ℝ) :
    blockA H w₀ w₁ w₂ xi nu0 nu1 nu2 =
      H + Matrix.diagonal (Sum.elim (fun j ↦ xi j / w₀ j)
            (Sum.elim (fun k ↦ nu1 k / w₁ k) (fun k ↦ nu2 k / w₂ k))) +
          bilinearMatrix nu0 := rfl

/-- Constraint Jacobian block `B = [[J₀, J₁, J₂], [0, W₂, W₁]]`. -/
def blockB [DecidableEq ιₚ]
    (J : Matrix ιEq (MPCC.VarIdx ι₀ ιₚ) ℝ) (w₁ w₂ : ιₚ → ℝ) :
    Matrix (DualIdx ιEq ιₚ) (MPCC.VarIdx ι₀ ιₚ) ℝ :=
  Matrix.of fun r c ↦
    match r, c with
    | .inl i, _ => J i c
    | .inr _, .inl _ => 0
    | .inr k, .inr (.inl l) => if k = l then w₂ k else 0
    | .inr k, .inr (.inr l) => if k = l then w₁ k else 0

/-- Definitional unfolding of `NCL.blockB`. -/
theorem blockB_def [DecidableEq ιₚ]
    (J : Matrix ιEq (MPCC.VarIdx ι₀ ιₚ) ℝ) (w₁ w₂ : ιₚ → ℝ) :
    blockB J w₁ w₂ =
      Matrix.of fun r c ↦
        match r, c with
        | .inl i, _ => J i c
        | .inr _, .inl _ => 0
        | .inr k, .inr (.inl l) => if k = l then w₂ k else 0
        | .inr k, .inr (.inr l) => if k = l then w₁ k else 0 := rfl

/-- Dual regularization block `C = diag(ρ⁻¹ I, ρ⁻¹ I + V₀⁻¹ S)`. -/
noncomputable def blockC [DecidableEq ιEq] [DecidableEq ιₚ]
    (ρ : ℝ) (s nu0 : ιₚ → ℝ) :
    Matrix (DualIdx ιEq ιₚ) (DualIdx ιEq ιₚ) ℝ :=
  Matrix.diagonal (Sum.elim (fun _ : ιEq ↦ ρ⁻¹) (fun k : ιₚ ↦ ρ⁻¹ + s k / nu0 k))

/-- Definitional unfolding of `NCL.blockC`. -/
theorem blockC_def [DecidableEq ιEq] [DecidableEq ιₚ]
    (ρ : ℝ) (s nu0 : ιₚ → ℝ) :
    blockC (ιEq := ιEq) ρ s nu0 =
      Matrix.diagonal (Sum.elim (fun _ : ιEq ↦ ρ⁻¹) (fun k : ιₚ ↦ ρ⁻¹ + s k / nu0 k)) := rfl

/-- Condensed symmetric indefinite NCL interior-point Newton matrix
`[[A, Bᵀ], [B, -C]] = Matrix.stabilizedSaddleMatrix A B C`. -/
noncomputable def newtonMatrix [DecidableEq ι₀] [DecidableEq ιₚ] [DecidableEq ιEq]
    (H : Matrix (MPCC.VarIdx ι₀ ιₚ) (MPCC.VarIdx ι₀ ιₚ) ℝ)
    (J : Matrix ιEq (MPCC.VarIdx ι₀ ιₚ) ℝ)
    (w₀ : ι₀ → ℝ) (w₁ w₂ s : ιₚ → ℝ) (xi : ι₀ → ℝ) (nu0 nu1 nu2 : ιₚ → ℝ) (ρ : ℝ) :
    Matrix (MPCC.VarIdx ι₀ ιₚ ⊕ DualIdx ιEq ιₚ) (MPCC.VarIdx ι₀ ιₚ ⊕ DualIdx ιEq ιₚ) ℝ :=
  Matrix.stabilizedSaddleMatrix (blockA H w₀ w₁ w₂ xi nu0 nu1 nu2) (blockB J w₁ w₂)
    (blockC ρ s nu0)

/-- Definitional unfolding of `NCL.newtonMatrix`. -/
theorem newtonMatrix_def [DecidableEq ι₀] [DecidableEq ιₚ] [DecidableEq ιEq]
    (H : Matrix (MPCC.VarIdx ι₀ ιₚ) (MPCC.VarIdx ι₀ ιₚ) ℝ)
    (J : Matrix ιEq (MPCC.VarIdx ι₀ ιₚ) ℝ)
    (w₀ : ι₀ → ℝ) (w₁ w₂ s : ιₚ → ℝ) (xi : ι₀ → ℝ) (nu0 nu1 nu2 : ιₚ → ℝ) (ρ : ℝ) :
    newtonMatrix H J w₀ w₁ w₂ s xi nu0 nu1 nu2 ρ =
      Matrix.stabilizedSaddleMatrix (blockA H w₀ w₁ w₂ xi nu0 nu1 nu2) (blockB J w₁ w₂)
        (blockC ρ s nu0) := rfl

/-- Symmetry of `blockA` whenever `H` is symmetric (`Hᵀ = H`). -/
theorem isSymm_blockA [DecidableEq ι₀] [DecidableEq ιₚ]
    {H : Matrix (MPCC.VarIdx ι₀ ιₚ) (MPCC.VarIdx ι₀ ιₚ) ℝ} (hH : H.IsSymm)
    (w₀ : ι₀ → ℝ) (w₁ w₂ : ιₚ → ℝ) (xi : ι₀ → ℝ) (nu0 nu1 nu2 : ιₚ → ℝ) :
    (blockA H w₀ w₁ w₂ xi nu0 nu1 nu2).IsSymm := by
  ext r c
  simp only [Matrix.transpose_apply, blockA_def, bilinearMatrix_def, Matrix.add_apply,
    Matrix.diagonal_apply, Matrix.of_apply]
  have hHc : H c r = H r c := congr_fun (congr_fun hH r) c
  rw [hHc]
  have hdiag : (if c = r then Sum.elim (fun j ↦ xi j / w₀ j)
        (Sum.elim (fun k ↦ nu1 k / w₁ k) (fun k ↦ nu2 k / w₂ k)) c else 0) =
      (if r = c then Sum.elim (fun j ↦ xi j / w₀ j)
        (Sum.elim (fun k ↦ nu1 k / w₁ k) (fun k ↦ nu2 k / w₂ k)) r else 0) := by
    by_cases hrc : r = c
    · subst hrc; simp
    · simp [hrc, Ne.symm hrc]
  rw [hdiag]
  rcases r with j | k | k <;> rcases c with j' | l | l <;> simp only [eq_comm]
  · by_cases hkl : k = l
    · subst hkl; simp
    · simp [hkl]
  · by_cases hkl : k = l
    · subst hkl; simp
    · simp [hkl]

/-- `blockC` is symmetric. -/
theorem isSymm_blockC [DecidableEq ιEq] [DecidableEq ιₚ]
    (ρ : ℝ) (s nu0 : ιₚ → ℝ) :
    (blockC (ιEq := ιEq) ρ s nu0).IsSymm := by
  rw [blockC_def]; exact Matrix.isSymm_diagonal _

/-- Symmetry of `newtonMatrix` whenever `H.IsSymm`. -/
theorem isSymm_newtonMatrix [DecidableEq ι₀] [DecidableEq ιₚ] [DecidableEq ιEq]
    {H : Matrix (MPCC.VarIdx ι₀ ιₚ) (MPCC.VarIdx ι₀ ιₚ) ℝ} (hH : H.IsSymm)
    (J : Matrix ιEq (MPCC.VarIdx ι₀ ιₚ) ℝ)
    (w₀ : ι₀ → ℝ) (w₁ w₂ s : ιₚ → ℝ) (xi : ι₀ → ℝ) (nu0 nu1 nu2 : ιₚ → ℝ) (ρ : ℝ) :
    (newtonMatrix H J w₀ w₁ w₂ s xi nu0 nu1 nu2 ρ).IsSymm :=
  Matrix.isSymm_stabilizedSaddleMatrix (isSymm_blockA hH w₀ w₁ w₂ xi nu0 nu1 nu2)
    (isSymm_blockC ρ s nu0) (B := blockB J w₁ w₂)

end Blocks

/-! ### 2. Full 9-Block Linearized Barrier-KKT System and Exact Schur Condensation -/

section NineBlockElimination

variable {ι₀ ιₚ ιEq : Type*}

/-- Full 9-block linearized primal-dual barrier-KKT system under the descent-direction convention
`DF(z) Δz = F(z)` (`z_new = z - Δz`):
1. `w`-stationarity linearization:
   `H *ᵥ Δw + bilinearMatrix nu0 *ᵥ Δw + Jᵀ *ᵥ Δλ + [0, W₂ Δν₀, W₁ Δν₀] - [Δξ, Δν₁, Δν₂] = resW`
2. `r`-stationarity linearization: `ρ Δr - Δλ = resR`
3. `t`-stationarity linearization: `ρ Δt - Δν₀ = resT`
4. Primal equality linearization: `J *ᵥ Δw - Δr = resC`
5. Slack equation linearization: `w₂ ∘ Δw₁ + w₁ ∘ Δw₂ - Δt + Δs = resSlack`
6. `w₀` barrier complementarity: `ξ ∘ Δw₀ + w₀ ∘ Δξ = resCompW0`
7. `s` barrier complementarity: `ν₀ ∘ Δs + s ∘ Δν₀ = resCompS`
8. `w₁` barrier complementarity: `ν₁ ∘ Δw₁ + w₁ ∘ Δν₁ = resCompW1`
9. `w₂` barrier complementarity: `ν₂ ∘ Δw₂ + w₂ ∘ Δν₂ = resCompW2`. -/
def IsFullLinearizedNewton [Fintype ι₀] [Fintype ιₚ] [Fintype ιEq] [DecidableEq ιₚ]
    (H : Matrix (MPCC.VarIdx ι₀ ιₚ) (MPCC.VarIdx ι₀ ιₚ) ℝ)
    (J : Matrix ιEq (MPCC.VarIdx ι₀ ιₚ) ℝ)
    (w₀ : ι₀ → ℝ) (w₁ w₂ s : ιₚ → ℝ) (xi : ι₀ → ℝ) (nu0 nu1 nu2 : ιₚ → ℝ) (ρ : ℝ)
    (step : NewtonStep9 ι₀ ιₚ ιEq) (res : BarrierResiduals ι₀ ιₚ ιEq) : Prop :=
  (∀ idx : MPCC.VarIdx ι₀ ιₚ,
      (H *ᵥ step.dw) idx + (bilinearMatrix nu0 *ᵥ step.dw) idx + (Jᵀ *ᵥ step.dlam) idx +
        (match idx with
          | .inl j => -step.dxi j
          | .inr (.inl k) => w₂ k * step.dnu0 k - step.dnu1 k
          | .inr (.inr k) => w₁ k * step.dnu0 k - step.dnu2 k) = res.resW idx) ∧
    (∀ i : ιEq, ρ * step.dr i - step.dlam i = res.resR i) ∧
    (∀ k : ιₚ, ρ * step.dt k - step.dnu0 k = res.resT k) ∧
    (∀ i : ιEq, (J *ᵥ step.dw) i - step.dr i = res.resC i) ∧
    (∀ k : ιₚ, w₂ k * step.dw (.inr (.inl k)) + w₁ k * step.dw (.inr (.inr k)) -
        step.dt k + step.ds k = res.resSlack k) ∧
    (∀ j : ι₀, xi j * step.dw (.inl j) + w₀ j * step.dxi j = res.resCompW0 j) ∧
    (∀ k : ιₚ, nu0 k * step.ds k + s k * step.dnu0 k = res.resCompS k) ∧
    (∀ k : ιₚ, nu1 k * step.dw (.inr (.inl k)) + w₁ k * step.dnu1 k = res.resCompW1 k) ∧
    (∀ k : ιₚ, nu2 k * step.dw (.inr (.inr k)) + w₂ k * step.dnu2 k = res.resCompW2 k)

/-- Vector recovery map for `Δξ`: `W₀⁻¹ (resCompW0 - Ξ Δw₀)`. -/
noncomputable def recoverDxi (w₀ xi : ι₀ → ℝ) (res : BarrierResiduals ι₀ ιₚ ιEq)
    (dw : MPCC.VarIdx ι₀ ιₚ → ℝ) : ι₀ → ℝ :=
  fun j ↦ (w₀ j)⁻¹ * (res.resCompW0 j - xi j * dw (.inl j))

/-- Vector recovery map for `Δν₁`: `W₁⁻¹ (resCompW1 - V₁ Δw₁)` (matching
`W₁⁻¹ (W₁ V₁ e - μ e - V₁ Δw₁)` verbatim when `resCompW1 = W₁ V₁ e - μ e`). -/
noncomputable def recoverDnu1 (w₁ nu1 : ιₚ → ℝ) (res : BarrierResiduals ι₀ ιₚ ιEq)
    (dw : MPCC.VarIdx ι₀ ιₚ → ℝ) : ιₚ → ℝ :=
  fun k ↦ (w₁ k)⁻¹ * (res.resCompW1 k - nu1 k * dw (.inr (.inl k)))

/-- Vector recovery map for `Δν₂`: `W₂⁻¹ (resCompW2 - V₂ Δw₂)` (matching
`W₂⁻¹ (W₂ V₂ e - μ e - V₂ Δw₂)` verbatim when `resCompW2 = W₂ V₂ e - μ e`). -/
noncomputable def recoverDnu2 (w₂ nu2 : ιₚ → ℝ) (res : BarrierResiduals ι₀ ιₚ ιEq)
    (dw : MPCC.VarIdx ι₀ ιₚ → ℝ) : ιₚ → ℝ :=
  fun k ↦ (w₂ k)⁻¹ * (res.resCompW2 k - nu2 k * dw (.inr (.inr k)))

/-- Vector recovery map for `Δs`: `V₀⁻¹ (resCompS - S Δν₀)`. -/
noncomputable def recoverDs (s nu0 : ιₚ → ℝ) (res : BarrierResiduals ι₀ ιₚ ιEq)
    (dnu0 : ιₚ → ℝ) : ιₚ → ℝ :=
  fun k ↦ (nu0 k)⁻¹ * (res.resCompS k - s k * dnu0 k)

/-- Vector recovery map for `Δr` under descent convention `ρ Δr - Δλ = resR`:
`Δr = ρ⁻¹ (resR + Δλ) = ρ⁻¹ (λ^{(n)} + ρ r - λ + Δλ)`. -/
noncomputable def recoverDr (ρ : ℝ) (res : BarrierResiduals ι₀ ιₚ ιEq)
    (dlam : ιEq → ℝ) : ιEq → ℝ :=
  fun i ↦ ρ⁻¹ * (res.resR i + dlam i)

/-- Vector recovery map for `Δt` under descent convention `ρ Δt - Δν₀ = resT`:
`Δt = ρ⁻¹ (resT + Δν₀) = ρ⁻¹ (ν₀^{(n)} + ρ t - ν₀ + Δν₀)`. -/
noncomputable def recoverDt (ρ : ℝ) (res : BarrierResiduals ι₀ ιₚ ιEq)
    (dnu0 : ιₚ → ℝ) : ιₚ → ℝ :=
  fun k ↦ ρ⁻¹ * (res.resT k + dnu0 k)

/-- Primal condensed right-hand side `r₁` obtained by eliminating `(Δξ, Δν₁, Δν₂)`. -/
noncomputable def condensedRHS1 (w₀ : ι₀ → ℝ) (w₁ w₂ : ιₚ → ℝ)
    (res : BarrierResiduals ι₀ ιₚ ιEq) : MPCC.VarIdx ι₀ ιₚ → ℝ
  | .inl j => res.resW (.inl j) + res.resCompW0 j / w₀ j
  | .inr (.inl k) => res.resW (.inr (.inl k)) + res.resCompW1 k / w₁ k
  | .inr (.inr k) => res.resW (.inr (.inr k)) + res.resCompW2 k / w₂ k

/-- Dual condensed right-hand side `r₂` obtained by eliminating `(Δr, Δt, Δs)`. -/
noncomputable def condensedRHS2 (ρ : ℝ) (nu0 : ιₚ → ℝ)
    (res : BarrierResiduals ι₀ ιₚ ιEq) : DualIdx ιEq ιₚ → ℝ
  | .inl i => res.resC i + ρ⁻¹ * res.resR i
  | .inr k => res.resSlack k + ρ⁻¹ * res.resT k - res.resCompS k / nu0 k

/-- **Exact 9-block-to-2-block Schur condensation of the NCL interior-point Newton system**:
at any strictly interior iterate (`0 < w₀, w₁, w₂, nu0` and `0 < ρ`), a 9-tuple
`step : NewtonStep9 ι₀ ιₚ ιEq` satisfies `IsFullLinearizedNewton` if and only if
`(step.dw, Sum.elim step.dlam step.dnu0)` solves the condensed 2-block `newtonMatrix` system with
right-hand side `(condensedRHS1, condensedRHS2)` and the eliminated components `(dxi, dnu1, dnu2,
ds, dr, dt)` are given by `recoverDxi`, `recoverDnu1`, `recoverDnu2`, `recoverDs`, `recoverDr`,
and `recoverDt`. -/
theorem isFullLinearizedNewton_iff_newtonMatrix
    [Fintype ι₀] [Fintype ιₚ] [Fintype ιEq]
    [DecidableEq ι₀] [DecidableEq ιₚ] [DecidableEq ιEq]
    (H : Matrix (MPCC.VarIdx ι₀ ιₚ) (MPCC.VarIdx ι₀ ιₚ) ℝ)
    (J : Matrix ιEq (MPCC.VarIdx ι₀ ιₚ) ℝ)
    {w₀ : ι₀ → ℝ} {w₁ w₂ s : ιₚ → ℝ} (xi : ι₀ → ℝ) {nu0 : ιₚ → ℝ} (nu1 nu2 : ιₚ → ℝ) {ρ : ℝ}
    (hw₀ : ∀ j, 0 < w₀ j) (hw₁ : ∀ k, 0 < w₁ k) (hw₂ : ∀ k, 0 < w₂ k)
    (hnu0 : ∀ k, 0 < nu0 k) (hρ : 0 < ρ)
    (step : NewtonStep9 ι₀ ιₚ ιEq) (res : BarrierResiduals ι₀ ιₚ ιEq) :
    IsFullLinearizedNewton H J w₀ w₁ w₂ s xi nu0 nu1 nu2 ρ step res ↔
      newtonMatrix H J w₀ w₁ w₂ s xi nu0 nu1 nu2 ρ *ᵥ
          Sum.elim step.dw (Sum.elim step.dlam step.dnu0) =
        Sum.elim (condensedRHS1 w₀ w₁ w₂ res) (condensedRHS2 ρ nu0 res) ∧
      step.dxi = recoverDxi w₀ xi res step.dw ∧
      step.dnu1 = recoverDnu1 w₁ nu1 res step.dw ∧
      step.dnu2 = recoverDnu2 w₂ nu2 res step.dw ∧
      step.ds = recoverDs s nu0 res step.dnu0 ∧
      step.dr = recoverDr ρ res step.dlam ∧
      step.dt = recoverDt ρ res step.dnu0 := by
  -- Helper lemmas computing `(blockB J w₁ w₂)ᵀ *ᵥ dy` and `(blockB J w₁ w₂) *ᵥ dw`:
  have hBT_mul : ∀ idx : MPCC.VarIdx ι₀ ιₚ,
      ((blockB J w₁ w₂)ᵀ *ᵥ Sum.elim step.dlam step.dnu0) idx =
        (Jᵀ *ᵥ step.dlam) idx +
          match idx with
          | .inl _ => 0
          | .inr (.inl k) => w₂ k * step.dnu0 k
          | .inr (.inr k) => w₁ k * step.dnu0 k := fun idx ↦ by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.transpose_apply,
      blockB_def, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    rcases idx with j | k | k
    · simp
    · congr 1
      rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [hlk]) (by simp)]
      simp
    · congr 1
      rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [hlk]) (by simp)]
      simp
  have hB_mul_inl : ∀ i : ιEq, (blockB J w₁ w₂ *ᵥ step.dw) (.inl i) = (J *ᵥ step.dw) i :=
    fun i ↦ by simp [Matrix.mulVec, dotProduct, blockB_def]
  have hB_mul_inr : ∀ k : ιₚ, (blockB J w₁ w₂ *ᵥ step.dw) (.inr k) =
      w₂ k * step.dw (.inr (.inl k)) + w₁ k * step.dw (.inr (.inr k)) := fun k ↦ by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, blockB_def, Matrix.of_apply,
      zero_mul, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [Ne.symm hlk]) (by simp),
      Finset.sum_eq_single k (fun l _ hlk ↦ by simp [Ne.symm hlk]) (by simp)]
    simp
  have hA_mul : ∀ idx : MPCC.VarIdx ι₀ ιₚ,
      (blockA H w₀ w₁ w₂ xi nu0 nu1 nu2 *ᵥ step.dw) idx =
        (H *ᵥ step.dw) idx + (bilinearMatrix nu0 *ᵥ step.dw) idx +
          match idx with
          | .inl j => (xi j / w₀ j) * step.dw (.inl j)
          | .inr (.inl k) => (nu1 k / w₁ k) * step.dw (.inr (.inl k))
          | .inr (.inr k) => (nu2 k / w₂ k) * step.dw (.inr (.inr k)) := fun idx ↦ by
    rw [blockA_def, Matrix.add_mulVec, Matrix.add_mulVec]
    simp only [Pi.add_apply, Matrix.mulVec_diagonal]
    rcases idx with j | k | k <;> simp <;> ring
  have hC_mul_inl : ∀ i : ιEq,
      (blockC ρ s nu0 *ᵥ Sum.elim step.dlam step.dnu0) (.inl i) = ρ⁻¹ * step.dlam i := fun i ↦ by
    rw [blockC_def]; simp [Matrix.mulVec_diagonal]
  have hC_mul_inr : ∀ k : ιₚ,
      (blockC ρ s nu0 *ᵥ Sum.elim step.dlam step.dnu0) (.inr k) =
        (ρ⁻¹ + s k / nu0 k) * step.dnu0 k := fun k ↦ by
    rw [blockC_def]; simp [Matrix.mulVec_diagonal]
  constructor
  · rintro ⟨hW, hR, hT, hC, hSl, hCW0, hCS, hCW1, hCW2⟩
    have hdxi : step.dxi = recoverDxi w₀ xi res step.dw := funext fun j ↦ by
      have := hCW0 j; dsimp [recoverDxi]; field_simp [(hw₀ j).ne']; linarith
    have hdnu1 : step.dnu1 = recoverDnu1 w₁ nu1 res step.dw := funext fun k ↦ by
      have := hCW1 k; dsimp [recoverDnu1]; field_simp [(hw₁ k).ne']; linarith
    have hdnu2 : step.dnu2 = recoverDnu2 w₂ nu2 res step.dw := funext fun k ↦ by
      have := hCW2 k; dsimp [recoverDnu2]; field_simp [(hw₂ k).ne']; linarith
    have hds : step.ds = recoverDs s nu0 res step.dnu0 := funext fun k ↦ by
      have := hCS k; dsimp [recoverDs]; field_simp [(hnu0 k).ne']; linarith
    have hdr : step.dr = recoverDr ρ res step.dlam := funext fun i ↦ by
      have := hR i; dsimp [recoverDr]; field_simp [hρ.ne']; linarith
    have hdt : step.dt = recoverDt ρ res step.dnu0 := funext fun k ↦ by
      have := hT k; dsimp [recoverDt]; field_simp [hρ.ne']; linarith
    refine ⟨?_, hdxi, hdnu1, hdnu2, hds, hdr, hdt⟩
    rw [newtonMatrix_def, Matrix.stabilizedSaddleMatrix_mulVec_sumElim]
    ext (idx | r)
    · simp only [Sum.elim_inl, Pi.add_apply, hA_mul idx, hBT_mul idx]
      rcases idx with j | k | k
      · have hw_idx := hW (.inl j); have hj := congr_fun hdxi j
        dsimp [recoverDxi, condensedRHS1] at hj hw_idx ⊢
        rw [hj] at hw_idx; field_simp [(hw₀ j).ne'] at hw_idx ⊢; linarith
      · have hw_idx := hW (.inr (.inl k)); have hk := congr_fun hdnu1 k
        dsimp [recoverDnu1, condensedRHS1] at hk hw_idx ⊢
        rw [hk] at hw_idx; field_simp [(hw₁ k).ne'] at hw_idx ⊢; linarith
      · have hw_idx := hW (.inr (.inr k)); have hk := congr_fun hdnu2 k
        dsimp [recoverDnu2, condensedRHS1] at hk hw_idx ⊢
        rw [hk] at hw_idx; field_simp [(hw₂ k).ne'] at hw_idx ⊢; linarith
    · simp only [Sum.elim_inr, Pi.sub_apply]
      rcases r with i | k
      · rw [hB_mul_inl i, hC_mul_inl i]
        have hi := hC i; have hri := congr_fun hdr i
        dsimp [recoverDr, condensedRHS2] at hri ⊢; rw [hri] at hi; linarith
      · rw [hB_mul_inr k, hC_mul_inr k]
        have hk := hSl k; have htk := congr_fun hdt k; have hsk := congr_fun hds k
        dsimp [recoverDt, recoverDs, condensedRHS2] at htk hsk ⊢
        rw [htk, hsk] at hk; field_simp [(hnu0 k).ne'] at hk ⊢; linarith
  · rintro ⟨hmat, hdxi, hdnu1, hdnu2, hds, hdr, hdt⟩
    rw [newtonMatrix_def, Matrix.stabilizedSaddleMatrix_mulVec_sumElim] at hmat
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro idx
      have hm := congr_fun hmat (.inl idx)
      simp only [Sum.elim_inl, Pi.add_apply, hA_mul idx, hBT_mul idx] at hm
      rcases idx with j | k | k
      · have hj := congr_fun hdxi j; dsimp [recoverDxi, condensedRHS1] at hj hm ⊢
        rw [hj]; field_simp [(hw₀ j).ne'] at hm ⊢; linarith
      · have hk := congr_fun hdnu1 k; dsimp [recoverDnu1, condensedRHS1] at hk hm ⊢
        rw [hk]; field_simp [(hw₁ k).ne'] at hm ⊢; linarith
      · have hk := congr_fun hdnu2 k; dsimp [recoverDnu2, condensedRHS1] at hk hm ⊢
        rw [hk]; field_simp [(hw₂ k).ne'] at hm ⊢; linarith
    · intro i; have hi := congr_fun hdr i; dsimp [recoverDr] at hi
      rw [hi]; field_simp [hρ.ne']; ring
    · intro k; have hk := congr_fun hdt k; dsimp [recoverDt] at hk
      rw [hk]; field_simp [hρ.ne']; ring
    · intro i
      have hm := congr_fun hmat (.inr (.inl i))
      simp only [Sum.elim_inr, Pi.sub_apply, hB_mul_inl i, hC_mul_inl i, condensedRHS2] at hm
      have hi := congr_fun hdr i; dsimp [recoverDr] at hi; rw [hi]; linarith
    · intro k
      have hm := congr_fun hmat (.inr (.inr k))
      simp only [Sum.elim_inr, Pi.sub_apply, hB_mul_inr k, hC_mul_inr k, condensedRHS2] at hm
      have htk := congr_fun hdt k; have hsk := congr_fun hds k
      dsimp [recoverDt, recoverDs] at htk hsk; rw [htk, hsk]
      field_simp [(hnu0 k).ne'] at hm ⊢; linarith
    · intro j; have hj := congr_fun hdxi j; dsimp [recoverDxi] at hj
      rw [hj]; field_simp [(hw₀ j).ne']; ring
    · intro k; have hk := congr_fun hds k; dsimp [recoverDs] at hk
      rw [hk]; field_simp [(hnu0 k).ne']; ring
    · intro k; have hk := congr_fun hdnu1 k; dsimp [recoverDnu1] at hk
      rw [hk]; field_simp [(hw₁ k).ne']; ring
    · intro k; have hk := congr_fun hdnu2 k; dsimp [recoverDnu2] at hk
      rw [hk]; field_simp [(hw₂ k).ne']; ring

/-- **Convention-independent counterexample to the printed `Δr` sign**:
at an already-stationary dual iterate (`ρ = 1, lamBar = 0, r = 1, lam = 1` with `dLam = 0`, where
`lamBar + ρ * r - lam = 0`), **both** the descent convention `r_new = r - dR`
(`ρ * dR - dLam = lamBar + ρ * r - lam`) and the increment convention `r_new = r + dR`
(`ρ * dR - dLam = -(lamBar + ρ * r - lam)`) uniquely force `dR = 0`, whereas the formula
`ρ⁻¹ * (lam + ρ * r - lamBar - dLam)` evaluates to `dR = 2 ≠ 0` and breaks stationarity under
both `r - dR` and `r + dR`. -/
theorem exists_counterexample_printed_deltaR_sign :
    ∃ (ρ lamBar lam r dLam dRPrinted : ℝ),
      0 < ρ ∧
      lamBar + ρ * r - lam = 0 ∧
      (∀ dR : ℝ, ρ * dR - dLam = lamBar + ρ * r - lam ↔ dR = 0) ∧
      (∀ dR : ℝ, ρ * dR - dLam = -(lamBar + ρ * r - lam) ↔ dR = 0) ∧
      dRPrinted = ρ⁻¹ * (lam + ρ * r - lamBar - dLam) ∧
      dRPrinted ≠ 0 ∧
      lamBar + ρ * (r - dRPrinted) - (lam - dLam) ≠ 0 ∧
      lamBar + ρ * (r + dRPrinted) - (lam + dLam) ≠ 0 := by
  refine ⟨1, 0, 1, 1, 0, 2, zero_lt_one, by norm_num, fun dR ↦ by simp, fun dR ↦ by simp,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

end NineBlockElimination

/-! ### 3. Biactive Rank Drop of `B`, Interior-Point Nonsingularity, and Biactive Limit -/

section RegularizationAndDegeneracy

variable {ι₀ ιₚ ιEq : Type*}

/-- **Strict positive definiteness of `blockC`**:
whenever `ρ > 0`, `s ≥ 0`, and `ν₀ > 0`, `blockC ρ s ν₀` is strictly positive definite. -/
theorem posDef_blockC [DecidableEq ιEq] [DecidableEq ιₚ]
    {ρ : ℝ} (hρ : 0 < ρ) {s nu0 : ιₚ → ℝ} (hs : ∀ k, 0 ≤ s k) (hnu0 : ∀ k, 0 < nu0 k) :
    (blockC (ιEq := ιEq) ρ s nu0).PosDef := by
  rw [blockC_def]
  refine Matrix.PosDef.diagonal ?_
  rintro (i | k)
  · exact inv_pos.mpr hρ
  · exact add_pos_of_pos_of_nonneg (inv_pos.mpr hρ) (div_nonneg (hs k) (hnu0 k).le)

/-- **Biactive row vanishing of `blockB`**:
if `w₁ k = 0` and `w₂ k = 0` (`k ∈ indexZeroZero w`), the `Sum.inr k`-th row of `blockB J w₁ w₂`
is identically zero. -/
theorem blockB_row_eq_zero_of_biactive [DecidableEq ιₚ]
    (J : Matrix ιEq (MPCC.VarIdx ι₀ ιₚ) ℝ) {w₁ w₂ : ιₚ → ℝ} {k : ιₚ}
    (hw1 : w₁ k = 0) (hw2 : w₂ k = 0) :
    blockB J w₁ w₂ (.inr k) = 0 := by
  ext (j | l | l) <;> simp [blockB_def, hw1, hw2]

/-- Along any sequence of interior-point iterates approaching a biactive pair
`(w₁ n k, w₂ n k) → (0, 0)`, the `Sum.inr k`-th row of `blockB J (w₁ n) (w₂ n)` converges to `0`. -/
theorem tendsto_blockB_row_zero_of_tendsto_biactive [DecidableEq ιₚ]
    (J : Matrix ιEq (MPCC.VarIdx ι₀ ιₚ) ℝ) {w₁ w₂ : ℕ → ιₚ → ℝ} {k : ιₚ}
    (hw1 : Tendsto (fun n ↦ w₁ n k) atTop (𝓝 0))
    (hw2 : Tendsto (fun n ↦ w₂ n k) atTop (𝓝 0)) :
    Tendsto (fun n ↦ blockB J (w₁ n) (w₂ n) (.inr k)) atTop (𝓝 0) := by
  rw [tendsto_pi_nhds]
  rintro (j | l | l)
  · simp [blockB_def]
  · by_cases hkl : k = l
    · subst hkl; simpa [blockB_def] using hw2
    · simp [blockB_def, hkl]
  · by_cases hkl : k = l
    · subst hkl; simpa [blockB_def] using hw1
    · simp [blockB_def, hkl]

/-- **Rank deficiency of `blockB` under biactivity**:
whenever `∃ k, w₁ k = 0 ∧ w₂ k = 0`, `blockB J w₁ w₂` fails `Matrix.HasFullRowRank`. -/
theorem not_hasFullRowRank_blockB_of_biactive [Fintype ι₀] [Finite ιEq] [Fintype ιₚ]
    [DecidableEq ιₚ]
    (J : Matrix ιEq (MPCC.VarIdx ι₀ ιₚ) ℝ) {w₁ w₂ : ιₚ → ℝ} {k : ιₚ}
    (hw1 : w₁ k = 0) (hw2 : w₂ k = 0) :
    ¬ (blockB J w₁ w₂).HasFullRowRank := by
  classical
  let _ : Fintype ιEq := Fintype.ofFinite ιEq
  intro hfull
  have hker : (blockB J w₁ w₂)ᵀ *ᵥ Pi.single (.inr k) (1 : ℝ) = 0 := by
    ext c
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
    rw [Finset.sum_eq_single (.inr k)]
    · have hrow := congr_fun (blockB_row_eq_zero_of_biactive J hw1 hw2) c
      simp [hrow]
    · intro r _ hr; simp [Pi.single_eq_of_ne hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hzero := hfull.transpose_mulVec_eq_zero_iff.mp hker
  have h1 := congr_fun hzero (.inr k)
  simp at h1

/-- **Singularity of the unregularized (`C = 0`) saddle matrix under biactivity**:
without dual regularization `C`, any biactive index `w₁ k = 0 ∧ w₂ k = 0` renders
`Matrix.stabilizedSaddleMatrix A (blockB J w₁ w₂) 0` singular (`¬ IsUnit`). -/
theorem not_isUnit_unregularized_of_biactive [Fintype ι₀] [Fintype ιₚ] [Fintype ιEq]
    [DecidableEq ι₀] [DecidableEq ιₚ] [DecidableEq ιEq]
    (A : Matrix (MPCC.VarIdx ι₀ ιₚ) (MPCC.VarIdx ι₀ ιₚ) ℝ)
    (J : Matrix ιEq (MPCC.VarIdx ι₀ ιₚ) ℝ) {w₁ w₂ : ιₚ → ℝ} {k : ιₚ}
    (hw1 : w₁ k = 0) (hw2 : w₂ k = 0) :
    ¬ IsUnit (Matrix.stabilizedSaddleMatrix A (blockB J w₁ w₂) 0) := by
  intro hu
  let v : MPCC.VarIdx ι₀ ιₚ ⊕ DualIdx ιEq ιₚ → ℝ := Sum.elim 0 (Pi.single (.inr k) 1)
  have hv_mul : Matrix.stabilizedSaddleMatrix A (blockB J w₁ w₂) 0 *ᵥ v = 0 := by
    rw [Matrix.stabilizedSaddleMatrix_mulVec_sumElim]
    ext (c | r)
    · simp only [Sum.elim_inl, Pi.zero_apply, Matrix.mulVec_zero, zero_add]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [Finset.sum_eq_single (.inr k)]
      · have hrow := congr_fun (blockB_row_eq_zero_of_biactive J hw1 hw2) c
        simp [hrow]
      · intro r' _ hr'; simp [Pi.single_eq_of_ne hr']
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp
  have hv0 : v = 0 := by
    obtain ⟨U, hU⟩ := hu
    have hinv : (U.inv * Matrix.stabilizedSaddleMatrix A (blockB J w₁ w₂) 0) *ᵥ v = v := by
      rw [← hU, U.inv_val, Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec, hv_mul, Matrix.mulVec_zero] at hinv
    exact hinv.symm
  have h1 := congr_fun hv0 (.inr (.inr k))
  simp [v] at h1

/-- **Junk-free biactive limit nonsingularity via `blockC` regularization**:
for *any* positive-definite primal matrix `A` (requiring zero division by `w₁ = 0` or `w₂ = 0`)
and any `J, w₁, w₂` (including biactive points `w₁ k = 0, w₂ k = 0` where `blockB` is
rank-deficient), if `ρ > 0`, `s ≥ 0`, and `ν₀ > 0`, then
`Matrix.stabilizedSaddleMatrix A (blockB J w₁ w₂) (blockC ρ s nu0)` is nonsingular (`IsUnit`). -/
theorem isUnit_biactive_limit_stabilizedSaddleMatrix
    [Fintype ι₀] [Fintype ιₚ] [Fintype ιEq]
    [DecidableEq ι₀] [DecidableEq ιₚ] [DecidableEq ιEq]
    {A : Matrix (MPCC.VarIdx ι₀ ιₚ) (MPCC.VarIdx ι₀ ιₚ) ℝ} (hA : A.PosDef)
    (J : Matrix ιEq (MPCC.VarIdx ι₀ ιₚ) ℝ) (w₁ w₂ : ιₚ → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) {s nu0 : ιₚ → ℝ} (hs : ∀ k, 0 ≤ s k) (hnu0 : ∀ k, 0 < nu0 k) :
    IsUnit (Matrix.stabilizedSaddleMatrix A (blockB J w₁ w₂) (blockC ρ s nu0)) := by
  have hC : (blockC (ιEq := ιEq) ρ s nu0).PosDef := posDef_blockC hρ hs hnu0
  exact Matrix.isUnit_stabilizedSaddleMatrix_of_posDef hA hC.posSemidef fun q _ hCq ↦ by
    by_contra hq
    have hpos := hC.dotProduct_mulVec_pos hq
    rw [hCq, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos

/-- **Strict positive definiteness of `blockA` at strictly interior iterates**:
when `0 < w₀, w₁, w₂` and `0 ≤ xi, nu1, nu2` (no division by zero), if `H + bilinearMatrix nu0` is
positive definite (or `H` is positive semidefinite and `0 < xi, nu1, nu2` when `nu0 = 0`), then
`blockA H w₀ w₁ w₂ xi nu0 nu1 nu2` is strictly positive definite. -/
theorem posDef_blockA_of_posDef [DecidableEq ι₀] [DecidableEq ιₚ]
    {H : Matrix (MPCC.VarIdx ι₀ ιₚ) (MPCC.VarIdx ι₀ ιₚ) ℝ}
    {w₀ : ι₀ → ℝ} {w₁ w₂ : ιₚ → ℝ} {xi : ι₀ → ℝ} {nu0 nu1 nu2 : ιₚ → ℝ}
    (hw₀ : ∀ j, 0 < w₀ j) (hw₁ : ∀ k, 0 < w₁ k) (hw₂ : ∀ k, 0 < w₂ k)
    (hxi : ∀ j, 0 ≤ xi j) (hnu1 : ∀ k, 0 ≤ nu1 k) (hnu2 : ∀ k, 0 ≤ nu2 k)
    (hHB : (H + bilinearMatrix nu0).PosDef) :
    (blockA H w₀ w₁ w₂ xi nu0 nu1 nu2).PosDef := by
  have hdiag : (Matrix.diagonal (Sum.elim (fun j ↦ xi j / w₀ j)
      (Sum.elim (fun k ↦ nu1 k / w₁ k) (fun k ↦ nu2 k / w₂ k)))).PosSemidef := by
    refine Matrix.PosSemidef.diagonal ?_
    rintro (j | k | k)
    · exact div_nonneg (hxi j) (hw₀ j).le
    · exact div_nonneg (hnu1 k) (hw₁ k).le
    · exact div_nonneg (hnu2 k) (hw₂ k).le
  have heq : blockA H w₀ w₁ w₂ xi nu0 nu1 nu2 =
      (H + bilinearMatrix nu0) + Matrix.diagonal (Sum.elim (fun j ↦ xi j / w₀ j)
        (Sum.elim (fun k ↦ nu1 k / w₁ k) (fun k ↦ nu2 k / w₂ k))) := by
    rw [blockA_def]; abel
  rw [heq]
  exact hHB.add_posSemidef hdiag

/-- **Nonsingularity of `newtonMatrix` at interior iterates**:
whenever `(blockA H w₀ w₁ w₂ xi nu0 nu1 nu2).PosDef`, `ρ > 0`, `s ≥ 0`, and `ν₀ > 0`,
`newtonMatrix` is nonsingular (`IsUnit`) without requiring full row rank of `blockB`. -/
theorem isUnit_newtonMatrix_of_posDef [Fintype ι₀] [Fintype ιₚ] [Fintype ιEq]
    [DecidableEq ι₀] [DecidableEq ιₚ] [DecidableEq ιEq]
    {H : Matrix (MPCC.VarIdx ι₀ ιₚ) (MPCC.VarIdx ι₀ ιₚ) ℝ}
    (J : Matrix ιEq (MPCC.VarIdx ι₀ ιₚ) ℝ)
    {w₀ : ι₀ → ℝ} {w₁ w₂ s : ιₚ → ℝ} {xi : ι₀ → ℝ} {nu0 nu1 nu2 : ιₚ → ℝ} {ρ : ℝ}
    (hA : (blockA H w₀ w₁ w₂ xi nu0 nu1 nu2).PosDef)
    (hρ : 0 < ρ) (hs : ∀ k, 0 ≤ s k) (hnu0 : ∀ k, 0 < nu0 k) :
    IsUnit (newtonMatrix H J w₀ w₁ w₂ s xi nu0 nu1 nu2 ρ) :=
  isUnit_biactive_limit_stabilizedSaddleMatrix hA J w₁ w₂ hρ hs hnu0

/-- **Nonsingularity of `newtonMatrix` under explicit interior positivity `0 < w₀, w₁, w₂`**:
combines `posDef_blockA_of_posDef` with `isUnit_newtonMatrix_of_posDef` without division by zero. -/
theorem isUnit_newtonMatrix_of_interior [Fintype ι₀] [Fintype ιₚ] [Fintype ιEq]
    [DecidableEq ι₀] [DecidableEq ιₚ] [DecidableEq ιEq]
    {H : Matrix (MPCC.VarIdx ι₀ ιₚ) (MPCC.VarIdx ι₀ ιₚ) ℝ}
    (J : Matrix ιEq (MPCC.VarIdx ι₀ ιₚ) ℝ)
    {w₀ : ι₀ → ℝ} {w₁ w₂ s : ιₚ → ℝ} {xi : ι₀ → ℝ} {nu0 nu1 nu2 : ιₚ → ℝ} {ρ : ℝ}
    (hw₀ : ∀ j, 0 < w₀ j) (hw₁ : ∀ k, 0 < w₁ k) (hw₂ : ∀ k, 0 < w₂ k)
    (hxi : ∀ j, 0 ≤ xi j) (hnu1 : ∀ k, 0 ≤ nu1 k) (hnu2 : ∀ k, 0 ≤ nu2 k)
    (hHB : (H + bilinearMatrix nu0).PosDef)
    (hρ : 0 < ρ) (hs : ∀ k, 0 ≤ s k) (hnu0 : ∀ k, 0 < nu0 k) :
    IsUnit (newtonMatrix H J w₀ w₁ w₂ s xi nu0 nu1 nu2 ρ) :=
  isUnit_newtonMatrix_of_posDef J
    (posDef_blockA_of_posDef hw₀ hw₁ hw₂ hxi hnu1 hnu2 hHB) hρ hs hnu0

/-- **Unique solvability of `newtonMatrix` at interior iterates**:
under `blockA.PosDef`, `ρ > 0`, `s ≥ 0`, and `ν₀ > 0`, `newtonMatrix` admits a unique solution
`(Δw, Δy)` for every right-hand side `(r₁, r₂)`. -/
theorem existsUnique_newtonMatrix_mulVec_of_posDef [Fintype ι₀] [Fintype ιₚ] [Fintype ιEq]
    [DecidableEq ι₀] [DecidableEq ιₚ] [DecidableEq ιEq]
    {H : Matrix (MPCC.VarIdx ι₀ ιₚ) (MPCC.VarIdx ι₀ ιₚ) ℝ}
    (J : Matrix ιEq (MPCC.VarIdx ι₀ ιₚ) ℝ)
    {w₀ : ι₀ → ℝ} {w₁ w₂ s : ιₚ → ℝ} {xi : ι₀ → ℝ} {nu0 nu1 nu2 : ιₚ → ℝ} {ρ : ℝ}
    (hA : (blockA H w₀ w₁ w₂ xi nu0 nu1 nu2).PosDef)
    (hρ : 0 < ρ) (hs : ∀ k, 0 ≤ s k) (hnu0 : ∀ k, 0 < nu0 k)
    (r₁ : MPCC.VarIdx ι₀ ιₚ → ℝ) (r₂ : DualIdx ιEq ιₚ → ℝ) :
    ∃! sol : MPCC.VarIdx ι₀ ιₚ ⊕ DualIdx ιEq ιₚ → ℝ,
      newtonMatrix H J w₀ w₁ w₂ s xi nu0 nu1 nu2 ρ *ᵥ sol = Sum.elim r₁ r₂ := by
  obtain ⟨U, hU⟩ := isUnit_newtonMatrix_of_posDef J hA hρ hs hnu0
  refine ⟨U.inv *ᵥ Sum.elim r₁ r₂, ?_, fun y hy ↦ ?_⟩
  · dsimp only; rw [← hU, Matrix.mulVec_mulVec, U.val_inv, Matrix.one_mulVec]
  · calc y = (U.inv * newtonMatrix H J w₀ w₁ w₂ s xi nu0 nu1 nu2 ρ) *ᵥ y := by
          rw [← hU, U.inv_val, Matrix.one_mulVec]
      _ = U.inv *ᵥ (newtonMatrix H J w₀ w₁ w₂ s xi nu0 nu1 nu2 ρ *ᵥ y) := by
          rw [Matrix.mulVec_mulVec]
      _ = U.inv *ᵥ Sum.elim r₁ r₂ := by rw [hy]

/-- **Unique solvability of `newtonMatrix` under explicit interior positivity `0 < w₀, w₁, w₂`**. -/
theorem existsUnique_newtonMatrix_mulVec_of_interior [Fintype ι₀] [Fintype ιₚ] [Fintype ιEq]
    [DecidableEq ι₀] [DecidableEq ιₚ] [DecidableEq ιEq]
    {H : Matrix (MPCC.VarIdx ι₀ ιₚ) (MPCC.VarIdx ι₀ ιₚ) ℝ}
    (J : Matrix ιEq (MPCC.VarIdx ι₀ ιₚ) ℝ)
    {w₀ : ι₀ → ℝ} {w₁ w₂ s : ιₚ → ℝ} {xi : ι₀ → ℝ} {nu0 nu1 nu2 : ιₚ → ℝ} {ρ : ℝ}
    (hw₀ : ∀ j, 0 < w₀ j) (hw₁ : ∀ k, 0 < w₁ k) (hw₂ : ∀ k, 0 < w₂ k)
    (hxi : ∀ j, 0 ≤ xi j) (hnu1 : ∀ k, 0 ≤ nu1 k) (hnu2 : ∀ k, 0 ≤ nu2 k)
    (hHB : (H + bilinearMatrix nu0).PosDef)
    (hρ : 0 < ρ) (hs : ∀ k, 0 ≤ s k) (hnu0 : ∀ k, 0 < nu0 k)
    (r₁ : MPCC.VarIdx ι₀ ιₚ → ℝ) (r₂ : DualIdx ιEq ιₚ → ℝ) :
    ∃! sol : MPCC.VarIdx ι₀ ιₚ ⊕ DualIdx ιEq ιₚ → ℝ,
      newtonMatrix H J w₀ w₁ w₂ s xi nu0 nu1 nu2 ρ *ᵥ sol = Sum.elim r₁ r₂ :=
  existsUnique_newtonMatrix_mulVec_of_posDef J
    (posDef_blockA_of_posDef hw₀ hw₁ hw₂ hxi hnu1 hnu2 hHB) hρ hs hnu0 r₁ r₂

end RegularizationAndDegeneracy

/-! ### 4. Pivoting-Free Signed Cholesky Factorization (`L * signMatrix n m * Lᵀ`) -/

section SignedCholesky

/-- Diagonal signature matrix `blkdiag(+I_n, -I_m)` for signed Cholesky factorization,
reusing `Matrix.signedDiag`. -/
def signMatrix (n m : ℕ) : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.signedDiag (Fin n) (Fin m)

/-- Definitional unfolding of `NCL.signMatrix`. -/
theorem signMatrix_def (n m : ℕ) :
    signMatrix n m = Matrix.signedDiag (Fin n) (Fin m) := rfl

private lemma isLowerTriangular_fromBlocks_reindex {n m : ℕ}
    {L₁ : Matrix (Fin n) (Fin n) ℝ} (hL₁ : L₁.IsLowerTriangular)
    {L₂ : Matrix (Fin m) (Fin m) ℝ} (hL₂ : L₂.IsLowerTriangular)
    (L₂₁ : Matrix (Fin m) (Fin n) ℝ) :
    ((Matrix.fromBlocks L₁ 0 L₂₁ L₂).reindex finSumFinEquiv finSumFinEquiv).IsLowerTriangular := by
  intro i j hij; have hlt : i < j := hij
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective j
  rw [finSumFinEquiv.symm_apply_apply, finSumFinEquiv.symm_apply_apply]
  rcases x with a | a <;> rcases y with b | b
  · rw [Matrix.fromBlocks_apply₁₁]
    rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_left,
      Fin.lt_def, Fin.val_castAdd, Fin.val_castAdd] at hlt
    exact hL₁ (Fin.lt_def.mpr hlt)
  · exact Matrix.fromBlocks_apply₁₂ L₁ 0 L₂₁ L₂ a b
  · rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, Fin.lt_def,
      Fin.val_natAdd, Fin.val_castAdd] at hlt; omega
  · rw [Matrix.fromBlocks_apply₂₂]
    rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_right,
      Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd] at hlt
    have hab : a < b := Fin.lt_def.mpr (by omega)
    exact hL₂ hab

private lemma fromBlocks_reindex_diag_pos {n m : ℕ}
    {L₁ : Matrix (Fin n) (Fin n) ℝ} (hL₁ : ∀ i, 0 < L₁ i i)
    {L₂ : Matrix (Fin m) (Fin m) ℝ} (hL₂ : ∀ i, 0 < L₂ i i)
    (L₂₁ : Matrix (Fin m) (Fin n) ℝ) (i : Fin (n + m)) :
    0 < ((Matrix.fromBlocks L₁ 0 L₂₁ L₂).reindex finSumFinEquiv finSumFinEquiv) i i := by
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i; rw [finSumFinEquiv.symm_apply_apply]
  rcases x with a | a
  · rw [Matrix.fromBlocks_apply₁₁]; exact hL₁ a
  · rw [Matrix.fromBlocks_apply₂₂]; exact hL₂ a

/-- **Pivoting-free Signed Cholesky factorization of quasidefinite saddle-point systems**:
for any symmetric positive-definite `A : Matrix (Fin n) (Fin n) ℝ`, arbitrary (possibly
rank-deficient) `B : Matrix (Fin m) (Fin n) ℝ`, and symmetric positive-definite
`C : Matrix (Fin m) (Fin m) ℝ`, there exist positive-diagonal lower-triangular Cholesky factors
`L₁` and `L₂` (`TauCeti.cholesky`) and `L₂₁` such that
`Matrix.stabilizedSaddleMatrix A B C = L * signMatrix n m * Lᵀ`, `L` reindexed by `finSumFinEquiv`
is lower triangular, and all diagonal entries of the reindexed `L` are strictly positive. -/
theorem exists_signedCholesky_stabilizedSaddleMatrix {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (B : Matrix (Fin m) (Fin n) ℝ)
    {C : Matrix (Fin m) (Fin m) ℝ} (hC : C.PosDef) :
    ∃ (L₁ : TauCeti.PosDiagLowerTriangular n) (L₂ : TauCeti.PosDiagLowerTriangular m)
      (L₂₁ : Matrix (Fin m) (Fin n) ℝ),
      let L : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ := Matrix.fromBlocks L₁.1 0 L₂₁ L₂.1
      Matrix.stabilizedSaddleMatrix A B C = L * signMatrix n m * Lᵀ ∧
      (L.reindex finSumFinEquiv finSumFinEquiv).IsLowerTriangular ∧
      ∀ i : Fin (n + m), 0 < (L.reindex finSumFinEquiv finSumFinEquiv) i i := by
  let A_pd : TauCeti.PosDefMatrix n := Matrix.toPosDefMatrix hA
  let L₁ : TauCeti.PosDiagLowerTriangular n := TauCeti.cholesky A_pd
  have hL₁_eq : L₁.1 * L₁.1ᵀ = A := TauCeti.cholesky_mul_transpose A_pd
  have hL₁_det_unit : IsUnit L₁.1.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_choleskyFactorOfPosDef hA)
  let L₁_inv : Matrix (Fin n) (Fin n) ℝ := L₁.1⁻¹
  have hL₁_mul_inv : L₁.1 * L₁_inv = 1 := Matrix.mul_nonsing_inv L₁.1 hL₁_det_unit
  have hL₁_inv_mul : L₁_inv * L₁.1 = 1 := Matrix.nonsing_inv_mul L₁.1 hL₁_det_unit
  have hA_inv : A⁻¹ = L₁_invᵀ * L₁_inv := by
    have hmul : A * (L₁_invᵀ * L₁_inv) = 1 := by
      calc A * (L₁_invᵀ * L₁_inv) = L₁.1 * ((L₁_inv * L₁.1)ᵀ * L₁_inv) := by
            rw [← hL₁_eq, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hL₁_inv_mul, Matrix.transpose_one, Matrix.one_mul, hL₁_mul_inv]
    exact Matrix.inv_eq_right_inv hmul
  let S : Matrix (Fin m) (Fin m) ℝ := Matrix.stabilizedSchur A B C
  have hS_pd : S.PosDef := (Matrix.PosDef.posDef_stabilizedSchur_iff hA hC.posSemidef).mpr
    fun q _ hCq ↦ by
      by_contra hq
      have hpos := hC.dotProduct_mulVec_pos hq
      rw [hCq, dotProduct_zero] at hpos
      exact lt_irrefl 0 hpos
  let S_pd : TauCeti.PosDefMatrix m := Matrix.toPosDefMatrix hS_pd
  let L₂ : TauCeti.PosDiagLowerTriangular m := TauCeti.cholesky S_pd
  have hL₂_eq : L₂.1 * L₂.1ᵀ = S := TauCeti.cholesky_mul_transpose S_pd
  let L₂₁ : Matrix (Fin m) (Fin n) ℝ := B * L₁_invᵀ
  refine ⟨L₁, L₂, L₂₁, ?_,
    isLowerTriangular_fromBlocks_reindex (Matrix.isLowerTriangular_choleskyFactorOfPosDef hA)
      (Matrix.isLowerTriangular_choleskyFactorOfPosDef hS_pd) L₂₁,
    fromBlocks_reindex_diag_pos (Matrix.choleskyFactorOfPosDef_diag_pos hA)
      (Matrix.choleskyFactorOfPosDef_diag_pos hS_pd) L₂₁⟩
  rw [Matrix.stabilizedSaddleMatrix_def, signMatrix_def, Matrix.signedDiag_def,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  congr 1
  · simp [hL₁_eq]
  · simp only [L₂₁, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [← Matrix.mul_assoc, hL₁_mul_inv, Matrix.one_mul]
  · simp only [L₂₁, Matrix.mul_one, Matrix.transpose_zero, Matrix.mul_zero, add_zero,
      Matrix.mul_assoc]
    rw [← Matrix.transpose_mul, hL₁_mul_inv, Matrix.transpose_one, Matrix.mul_one]
  · have hL21_prod : L₂₁ * L₂₁ᵀ = B * A⁻¹ * Bᵀ := by
      simp only [L₂₁, Matrix.transpose_mul, Matrix.transpose_transpose, hA_inv, Matrix.mul_assoc]
    simp only [Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_zero,
      add_zero, zero_add, hL21_prod, hL₂_eq, S, Matrix.stabilizedSchur_def]
    abel

/-- **Specialization of pivoting-free Signed Cholesky directly to `newtonMatrix`**:
given enumerations `e₁ : MPCC.VarIdx ι₀ ιₚ ≃ Fin n` and `e₂ : DualIdx ιEq ιₚ ≃ Fin m`, whenever
`blockA.PosDef`, `ρ > 0`, `s ≥ 0`, and `ν₀ > 0`, the reindexed `newtonMatrix` admits an exact
lower-triangular positive-diagonal Signed Cholesky factorization `L * signMatrix n m * Lᵀ`. -/
theorem exists_signedCholesky_newtonMatrix
    {ι₀ ιₚ ιEq : Type*} [DecidableEq ι₀] [DecidableEq ιₚ] [DecidableEq ιEq]
    {n m : ℕ} (e₁ : MPCC.VarIdx ι₀ ιₚ ≃ Fin n) (e₂ : DualIdx ιEq ιₚ ≃ Fin m)
    {H : Matrix (MPCC.VarIdx ι₀ ιₚ) (MPCC.VarIdx ι₀ ιₚ) ℝ}
    (J : Matrix ιEq (MPCC.VarIdx ι₀ ιₚ) ℝ)
    {w₀ : ι₀ → ℝ} {w₁ w₂ s : ιₚ → ℝ} {xi : ι₀ → ℝ} {nu0 nu1 nu2 : ιₚ → ℝ} {ρ : ℝ}
    (hA : (blockA H w₀ w₁ w₂ xi nu0 nu1 nu2).PosDef)
    (hρ : 0 < ρ) (hs : ∀ k, 0 ≤ s k) (hnu0 : ∀ k, 0 < nu0 k) :
    ∃ (L₁ : TauCeti.PosDiagLowerTriangular n) (L₂ : TauCeti.PosDiagLowerTriangular m)
      (L₂₁ : Matrix (Fin m) (Fin n) ℝ),
      let L : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ := Matrix.fromBlocks L₁.1 0 L₂₁ L₂.1
      Matrix.reindex (Equiv.sumCongr e₁ e₂) (Equiv.sumCongr e₁ e₂)
        (newtonMatrix H J w₀ w₁ w₂ s xi nu0 nu1 nu2 ρ) = L * signMatrix n m * Lᵀ ∧
      (L.reindex finSumFinEquiv finSumFinEquiv).IsLowerTriangular ∧
      ∀ i : Fin (n + m), 0 < (L.reindex finSumFinEquiv finSumFinEquiv) i i := by
  let A' : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.reindex e₁ e₁ (blockA H w₀ w₁ w₂ xi nu0 nu1 nu2)
  let B' : Matrix (Fin m) (Fin n) ℝ := Matrix.reindex e₂ e₁ (blockB J w₁ w₂)
  let C' : Matrix (Fin m) (Fin m) ℝ := Matrix.reindex e₂ e₂ (blockC ρ s nu0)
  have hA' : A'.PosDef := hA.submatrix e₁.symm.injective
  have hC' : C'.PosDef := (posDef_blockC (ιEq := ιEq) hρ hs hnu0).submatrix e₂.symm.injective
  obtain ⟨L₁, L₂, L₂₁, hfac, htri, hdiag⟩ := exists_signedCholesky_stabilizedSaddleMatrix hA' B' hC'
  refine ⟨L₁, L₂, L₂₁, ?_, htri, hdiag⟩
  have hreind :
      Matrix.reindex (Equiv.sumCongr e₁ e₂) (Equiv.sumCongr e₁ e₂)
        (newtonMatrix H J w₀ w₁ w₂ s xi nu0 nu1 nu2 ρ) =
      Matrix.stabilizedSaddleMatrix A' B' C' := by
    ext (r | r) (c | c) <;> simp [newtonMatrix_def, Matrix.stabilizedSaddleMatrix_def, A', B', C']
  rw [hreind]
  exact hfac

/-- **Signed Cholesky for `newtonMatrix` under explicit interior positivity `0 < w₀, w₁, w₂`**. -/
theorem exists_signedCholesky_newtonMatrix_of_interior
    {ι₀ ιₚ ιEq : Type*} [DecidableEq ι₀] [DecidableEq ιₚ] [DecidableEq ιEq]
    {n m : ℕ} (e₁ : MPCC.VarIdx ι₀ ιₚ ≃ Fin n) (e₂ : DualIdx ιEq ιₚ ≃ Fin m)
    {H : Matrix (MPCC.VarIdx ι₀ ιₚ) (MPCC.VarIdx ι₀ ιₚ) ℝ}
    (J : Matrix ιEq (MPCC.VarIdx ι₀ ιₚ) ℝ)
    {w₀ : ι₀ → ℝ} {w₁ w₂ s : ιₚ → ℝ} {xi : ι₀ → ℝ} {nu0 nu1 nu2 : ιₚ → ℝ} {ρ : ℝ}
    (hw₀ : ∀ j, 0 < w₀ j) (hw₁ : ∀ k, 0 < w₁ k) (hw₂ : ∀ k, 0 < w₂ k)
    (hxi : ∀ j, 0 ≤ xi j) (hnu1 : ∀ k, 0 ≤ nu1 k) (hnu2 : ∀ k, 0 ≤ nu2 k)
    (hHB : (H + bilinearMatrix nu0).PosDef)
    (hρ : 0 < ρ) (hs : ∀ k, 0 ≤ s k) (hnu0 : ∀ k, 0 < nu0 k) :
    ∃ (L₁ : TauCeti.PosDiagLowerTriangular n) (L₂ : TauCeti.PosDiagLowerTriangular m)
      (L₂₁ : Matrix (Fin m) (Fin n) ℝ),
      let L : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ := Matrix.fromBlocks L₁.1 0 L₂₁ L₂.1
      Matrix.reindex (Equiv.sumCongr e₁ e₂) (Equiv.sumCongr e₁ e₂)
        (newtonMatrix H J w₀ w₁ w₂ s xi nu0 nu1 nu2 ρ) = L * signMatrix n m * Lᵀ ∧
      (L.reindex finSumFinEquiv finSumFinEquiv).IsLowerTriangular ∧
      ∀ i : Fin (n + m), 0 < (L.reindex finSumFinEquiv finSumFinEquiv) i i :=
  exists_signedCholesky_newtonMatrix e₁ e₂ J
    (posDef_blockA_of_posDef hw₀ hw₁ hw₂ hxi hnu1 hnu2 hHB) hρ hs hnu0

end SignedCholesky

/-! ### 5. Bilinear Indefiniteness vs. Reduced-Hessian Positive Definiteness -/

section BilinearReducedHessian

variable {ι₀ ιₚ ιEq : Type*}

/-- Exact quadratic form of `bilinearMatrix nu0`:
`d ⬝ᵥ (bilinearMatrix nu0 *ᵥ d) = 2 * ∑ k, nu0 k * d₁ k * d₂ k`. -/
theorem dotProduct_bilinearMatrix_mulVec [Fintype ι₀] [Fintype ιₚ] [DecidableEq ιₚ]
    (nu0 : ιₚ → ℝ) (d : MPCC.VarIdx ι₀ ιₚ → ℝ) :
    d ⬝ᵥ (bilinearMatrix nu0 *ᵥ d) =
      2 * ∑ k : ιₚ, nu0 k * d (.inr (.inl k)) * d (.inr (.inr k)) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, bilinearMatrix_def, Matrix.of_apply,
    zero_mul, mul_zero, Finset.sum_const_zero, zero_add, add_zero]
  have h1 : ∀ k : ιₚ, (∑ l : ιₚ, (if k = l then nu0 k else 0) * d (.inr (.inr l))) =
      nu0 k * d (.inr (.inr k)) := fun k ↦ by
    rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [Ne.symm hlk]) (by simp)]
    simp only [↓reduceIte]
  have h2 : ∀ k : ιₚ, (∑ l : ιₚ, (if k = l then nu0 k else 0) * d (.inr (.inl l))) =
      nu0 k * d (.inr (.inl k)) := fun k ↦ by
    rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [Ne.symm hlk]) (by simp)]
    simp only [↓reduceIte]
  simp_rw [h1, h2, ← mul_assoc, ← Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Indefiniteness of `bilinearMatrix nu0` in ambient space**:
whenever `0 < nu0 k₀`, `bilinearMatrix nu0` takes strictly positive and strictly negative
quadratic values `±2 * nu0 k₀`. -/
theorem bilinearMatrix_indefinite [Fintype ι₀] [Fintype ιₚ] [DecidableEq ιₚ]
    {nu0 : ιₚ → ℝ} {k₀ : ιₚ} (hpos : 0 < nu0 k₀) :
    ∃ dPos dNeg : MPCC.VarIdx ι₀ ιₚ → ℝ,
      0 < dPos ⬝ᵥ (bilinearMatrix nu0 *ᵥ dPos) ∧
      dNeg ⬝ᵥ (bilinearMatrix nu0 *ᵥ dNeg) < 0 := by
  classical
  let dPos : MPCC.VarIdx ι₀ ιₚ → ℝ :=
    Pi.single (.inr (.inl k₀)) 1 + Pi.single (.inr (.inr k₀)) 1
  let dNeg : MPCC.VarIdx ι₀ ιₚ → ℝ :=
    Pi.single (.inr (.inl k₀)) 1 - Pi.single (.inr (.inr k₀)) 1
  refine ⟨dPos, dNeg, ?_, ?_⟩
  · rw [dotProduct_bilinearMatrix_mulVec, Finset.sum_eq_single k₀]
    · simp [dPos]; linarith
    · intro k _ hk; simp [dPos, hk]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  · rw [dotProduct_bilinearMatrix_mulVec, Finset.sum_eq_single k₀]
    · simp [dNeg]; linarith
    · intro k _ hk; simp [dNeg, hk]
    · intro h; exact absurd (Finset.mem_univ k₀) h

/-- Vanishing of `bilinearMatrix nu0` on any direction `d` satisfying `d₁ k = 0 ∨ d₂ k = 0` for
all `k`. -/
theorem dotProduct_bilinearMatrix_eq_zero_of_branch_nullspace
    [Fintype ι₀] [Fintype ιₚ] [DecidableEq ιₚ]
    (nu0 : ιₚ → ℝ) {d : MPCC.VarIdx ι₀ ιₚ → ℝ}
    (hbranch : ∀ k, d (.inr (.inl k)) = 0 ∨ d (.inr (.inr k)) = 0) :
    d ⬝ᵥ (bilinearMatrix nu0 *ᵥ d) = 0 := by
  rw [dotProduct_bilinearMatrix_mulVec]
  have hzero : ∑ k : ιₚ, nu0 k * d (.inr (.inl k)) * d (.inr (.inr k)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rcases hbranch k with h | h <;> simp [h]
  rw [hzero, mul_zero]

private lemma ker_blockB_branch_of_strictComplementarity
    [Fintype ι₀] [Fintype ιₚ] [DecidableEq ιₚ]
    (J : Matrix ιEq (MPCC.VarIdx ι₀ ιₚ) ℝ) {w₁ w₂ : ιₚ → ℝ}
    (hcomp : SCOPF.VecComplements w₁ w₂)
    (hstrict : ∀ k, 0 < w₁ k ∨ 0 < w₂ k)
    {d : MPCC.VarIdx ι₀ ιₚ → ℝ} (hker : blockB J w₁ w₂ *ᵥ d = 0) (k : ιₚ) :
    (0 < w₁ k ∧ d (.inr (.inr k)) = 0) ∨ (0 < w₂ k ∧ d (.inr (.inl k)) = 0) := by
  have hrow := congr_fun hker (.inr k)
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, blockB_def, Matrix.of_apply,
    zero_mul, Finset.sum_const_zero, zero_add, Pi.zero_apply] at hrow
  rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [Ne.symm hlk]) (by simp),
    Finset.sum_eq_single k (fun l _ hlk ↦ by simp [Ne.symm hlk]) (by simp)] at hrow
  simp only [↓reduceIte] at hrow
  rcases hstrict k with hw1_pos | hw2_pos
  · have hw2_0 : w₂ k = 0 := (hcomp k).right_eq_zero_of_pos hw1_pos
    rw [hw2_0, zero_mul, zero_add] at hrow
    exact Or.inl ⟨hw1_pos, (mul_eq_zero.mp hrow).resolve_left hw1_pos.ne'⟩
  · have hw1_0 : w₁ k = 0 := (hcomp k).left_eq_zero_of_pos hw2_pos
    rw [hw1_0, zero_mul, add_zero] at hrow
    exact Or.inr ⟨hw2_pos, (mul_eq_zero.mp hrow).resolve_left hw2_pos.ne'⟩

/-- **Reduced-Hessian bilinear vanishing on `ker (blockB J w₁ w₂)` under strict complementarity**:
if `(w₁, w₂)` satisfies `SCOPF.VecComplements w₁ w₂` and strict complementarity
(`∀ k, 0 < w₁ k ∨ 0 < w₂ k`, i.e., `indexZeroZero = ∅`), then for every nullspace direction `d`
with `blockB J w₁ w₂ *ᵥ d = 0`, we have `d ⬝ᵥ (bilinearMatrix nu0 *ᵥ d) = 0` — hence
`d ⬝ᵥ ((M + bilinearMatrix nu0) *ᵥ d) = d ⬝ᵥ (M *ᵥ d)` on `ker (blockB J w₁ w₂)`. -/
theorem dotProduct_bilinearMatrix_eq_zero_of_strictComplementarity_ker_blockB
    [Fintype ι₀] [Fintype ιₚ] [DecidableEq ιₚ]
    (J : Matrix ιEq (MPCC.VarIdx ι₀ ιₚ) ℝ) {w₁ w₂ : ιₚ → ℝ}
    (hcomp : SCOPF.VecComplements w₁ w₂)
    (hstrict : ∀ k, 0 < w₁ k ∨ 0 < w₂ k)
    (nu0 : ιₚ → ℝ) (M : Matrix (MPCC.VarIdx ι₀ ιₚ) (MPCC.VarIdx ι₀ ιₚ) ℝ)
    {d : MPCC.VarIdx ι₀ ιₚ → ℝ}
    (hker : blockB J w₁ w₂ *ᵥ d = 0) :
    d ⬝ᵥ (bilinearMatrix nu0 *ᵥ d) = 0 ∧
      d ⬝ᵥ ((M + bilinearMatrix nu0) *ᵥ d) = d ⬝ᵥ (M *ᵥ d) := by
  have hz := dotProduct_bilinearMatrix_eq_zero_of_branch_nullspace nu0 fun k ↦
    (ker_blockB_branch_of_strictComplementarity J hcomp hstrict hker k).elim
      (fun h ↦ Or.inr h.2) (fun h ↦ Or.inl h.2)
  refine ⟨hz, ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add, hz, add_zero]

/-- **Reduced-Hessian positive definiteness on `ker (blockB J w₁ w₂)` for arbitrary
nonnegative diagonal barrier/penalty perturbation**:
when `(w₁, w₂)` satisfies `SCOPF.VecComplements w₁ w₂` and strict complementarity
(`∀ k, 0 < w₁ k ∨ 0 < w₂ k`), `0 ≤ dDiag`, and `H` is strictly positive definite on
`ker (blockB J w₁ w₂)`, `H + Matrix.diagonal dDiag + bilinearMatrix nu0` remains strictly positive
definite on `ker (blockB J w₁ w₂)` without any division. -/
theorem reducedHessian_posDef_of_strictComplementarity_diag
    [Fintype ι₀] [Fintype ιₚ] [DecidableEq ι₀] [DecidableEq ιₚ]
    (H : Matrix (MPCC.VarIdx ι₀ ιₚ) (MPCC.VarIdx ι₀ ιₚ) ℝ)
    (J : Matrix ιEq (MPCC.VarIdx ι₀ ιₚ) ℝ)
    {w₁ w₂ : ιₚ → ℝ}
    (hcomp : SCOPF.VecComplements w₁ w₂)
    (hstrict : ∀ k, 0 < w₁ k ∨ 0 < w₂ k)
    (nu0 : ιₚ → ℝ) (dDiag : MPCC.VarIdx ι₀ ιₚ → ℝ) (hdDiag : ∀ idx, 0 ≤ dDiag idx)
    (hH : ∀ d : MPCC.VarIdx ι₀ ιₚ → ℝ, d ≠ 0 → blockB J w₁ w₂ *ᵥ d = 0 →
      0 < d ⬝ᵥ (H *ᵥ d)) :
    ∀ d : MPCC.VarIdx ι₀ ιₚ → ℝ, d ≠ 0 → blockB J w₁ w₂ *ᵥ d = 0 →
      0 < d ⬝ᵥ ((H + Matrix.diagonal dDiag + bilinearMatrix nu0) *ᵥ d) := by
  intro d hd_ne hker
  have hbilin := (dotProduct_bilinearMatrix_eq_zero_of_strictComplementarity_ker_blockB
    J hcomp hstrict nu0 (H + Matrix.diagonal dDiag) hker).2
  have hD_nn : 0 ≤ d ⬝ᵥ (Matrix.diagonal dDiag *ᵥ d) := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_nonneg fun idx _ ↦ ?_
    rw [mul_left_comm]
    exact mul_nonneg (hdDiag idx) (mul_self_nonneg _)
  have hHD : d ⬝ᵥ ((H + Matrix.diagonal dDiag) *ᵥ d) =
      d ⬝ᵥ (H *ᵥ d) + d ⬝ᵥ (Matrix.diagonal dDiag *ᵥ d) := by
    rw [Matrix.add_mulVec, dotProduct_add]
  linarith [hH d hd_ne hker]

/-- **Positive definiteness of the reduced primal Hessian on `ker (blockB J w₁ w₂)` under strict
complementarity (`arxiv.tex` lines 780–784)**:
when `(w₁, w₂)` satisfies `SCOPF.VecComplements w₁ w₂` and strict complementarity
(`∀ k, 0 < w₁ k ∨ 0 < w₂ k`, so `indexZeroZero = ∅`), `(w₀, w₁Int, w₂Int)` is any strictly
positive interior point (`0 < w₀, w₁Int, w₂Int`, avoiding division by zero), `0 ≤ xi, nu1, nu2`,
and `H` is strictly positive definite on `ker (blockB J w₁ w₂)`, the full primal Hessian block
`blockA H w₀ w₁Int w₂Int xi nu0 nu1 nu2` remains strictly positive definite on
`ker (blockB J w₁ w₂)` despite the ambient indefiniteness of `bilinearMatrix nu0`. -/
theorem reducedHessian_posDef_of_strictComplementarity
    [Fintype ι₀] [Fintype ιₚ] [DecidableEq ι₀] [DecidableEq ιₚ]
    (H : Matrix (MPCC.VarIdx ι₀ ιₚ) (MPCC.VarIdx ι₀ ιₚ) ℝ)
    (J : Matrix ιEq (MPCC.VarIdx ι₀ ιₚ) ℝ)
    {w₀ : ι₀ → ℝ} {w₁ w₂ w₁Int w₂Int : ιₚ → ℝ} {xi : ι₀ → ℝ} {nu0 nu1 nu2 : ιₚ → ℝ}
    (hcomp : SCOPF.VecComplements w₁ w₂)
    (hstrict : ∀ k, 0 < w₁ k ∨ 0 < w₂ k)
    (hw₀ : ∀ j, 0 < w₀ j) (hw₁Int : ∀ k, 0 < w₁Int k) (hw₂Int : ∀ k, 0 < w₂Int k)
    (hxi : ∀ j, 0 ≤ xi j) (hnu1 : ∀ k, 0 ≤ nu1 k) (hnu2 : ∀ k, 0 ≤ nu2 k)
    (hH : ∀ d : MPCC.VarIdx ι₀ ιₚ → ℝ, d ≠ 0 → blockB J w₁ w₂ *ᵥ d = 0 →
      0 < d ⬝ᵥ (H *ᵥ d)) :
    ∀ d : MPCC.VarIdx ι₀ ιₚ → ℝ, d ≠ 0 → blockB J w₁ w₂ *ᵥ d = 0 →
      0 < d ⬝ᵥ (blockA H w₀ w₁Int w₂Int xi nu0 nu1 nu2 *ᵥ d) := by
  rw [blockA_def]
  refine reducedHessian_posDef_of_strictComplementarity_diag H J hcomp hstrict nu0 _ ?_ hH
  rintro (j | k | k)
  · exact div_nonneg (hxi j) (hw₀ j).le
  · exact div_nonneg (hnu1 k) (hw₁Int k).le
  · exact div_nonneg (hnu2 k) (hw₂Int k).le

end BilinearReducedHessian

end NCL

end Papers.arxiv_2510_13333
