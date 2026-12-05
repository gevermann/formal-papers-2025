module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S Coombes, H G E Meijer, "Synchrony in
   firing rate neural networks with multiple delays: A harmonic balance approach",
   arXiv:2509.22495, https://arxiv.org/abs/2509.22495. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2509_22495.HarmonicBalancePrimer
public import Papers.arxiv_2509_22495.NetworkModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic

/-!
# Kronecker Tensor Harmonic Balance and Single Wilson-Cowan Node

This module formalizes Section 3.2 of S. Coombes and H. G. E. Meijer, *"Synchrony in firing rate
neural networks with multiple delays: A harmonic balance approach"* (`arXiv:2509.22495`), under
standard Lean axioms:

1. **Kronecker tensor harmonic balance operators**: Lifting `S`, `S⁻¹`, `L`, `Γ(τ)`, and `ℒ(λ)`
   to `p`-dimensional state vectors via `A ↦ A ⊗ I_p` (`hbVandermondeKron`,
   `hbVandermondeInvKron`, `hbDiffLKron`, `hbDelayGammaKron`, `hbVecFloquetL`, `hbFloquetLKron`),
   together with Kronecker inverse, similarity, and component-slice action identities.
2. **Vector trigonometric polynomials, harmonic balance, and phase condition**: Truncated
   `T`-periodic `ℂ^p`-valued Fourier series (`vecTrigPoly`), collocation identities at `t_n`,
   componentwise phase condition (`vecPhaseCondition`), and equivalence between vanishing
   `vecHBResidual` and solving `x'(t) = G(x(t), x(t - τ))` at all collocation nodes.
3. **Block-diagonal Jacobians and vector Floquet collocation determinant**: Block-diagonal assembly
   (`hbBlockDiag`), vector Floquet matrix and determinant `ℰ(λ)` (`vectorFloquetMatrix`,
   `vectorFloquetDet`), nullspace and nodal variational equivalences, conjugate symmetry, and
   fold-threshold zero modes.
4. **Single Wilson-Cowan node (`p = 2`) and scalar primer (`p = 1`) reduction**: Vector DDE form
   `wcSingleNodeRHS` of `SolvesSingleNode`, exact Fréchet derivative Jacobian theorems
   `hasFDerivAt_wcSingleNodeRHS_fst` and `hasFDerivAt_wcSingleNodeRHS_snd`, single-node harmonic
   balance and Floquet determinant APIs, and exact reduction of `p = 1` `vectorFloquetDet` to
   `primerFloquetDet`.

## Main declarations

- `Papers.arxiv_2509_22495.hbVandermondeKron`, `Papers.arxiv_2509_22495.hbVandermondeInvKron`,
  `Papers.arxiv_2509_22495.hbDiffLKron`, `Papers.arxiv_2509_22495.hbDelayGammaKron`,
  `Papers.arxiv_2509_22495.hbVecFloquetL`, `Papers.arxiv_2509_22495.hbFloquetLKron`,
  `Papers.arxiv_2509_22495.kronecker_one_mulVec_slice`, `Papers.arxiv_2509_22495.vecTrigPoly`,
  `Papers.arxiv_2509_22495.vecPhaseCondition`, `Papers.arxiv_2509_22495.vecHBResidual`,
  `Papers.arxiv_2509_22495.vecTrigPoly_solvesDDE_at_nodes_iff`.
- `Papers.arxiv_2509_22495.hbBlockDiag`, `Papers.arxiv_2509_22495.vectorFloquetMatrix`,
  `Papers.arxiv_2509_22495.vectorFloquetDet`,
  `Papers.arxiv_2509_22495.exists_ne_zero_vectorFloquetMatrix_mulVec_iff`,
  `Papers.arxiv_2509_22495.vecTrigPoly_solvesLinearized_at_nodes_iff`.
- `Papers.arxiv_2509_22495.wcSingleNodeRHS`,
  `Papers.arxiv_2509_22495.solvesSingleNode_iff_wcSingleNodeRHS`,
  `Papers.arxiv_2509_22495.wcUpsilon`, `Papers.arxiv_2509_22495.wcSingleNodeJac1`,
  `Papers.arxiv_2509_22495.wcSingleNodeJac2`,
  `Papers.arxiv_2509_22495.hasFDerivAt_wcSingleNodeRHS_fst`,
  `Papers.arxiv_2509_22495.hasFDerivAt_wcSingleNodeRHS_snd`,
  `Papers.arxiv_2509_22495.vectorFloquetDet_fin_one_eq_primerFloquetDet`.

## Source correspondence

From `mnaHarmonicBalance.tex`, Section 3.2:
Kronecker operators `S_p, L_p, Γ_p`, harmonic balance `\label{Xaa}`, phase condition
`\label{origin}`, Floquet determinant `ℰ(λ)`, and single-node specialization `\label{Upsilon}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_22495

open scoped Kronecker Matrix

private lemma hbDiffL_eq_diagonal (M : ℕ) (T : ℝ) :
    hbDiffL M T = Matrix.diagonal fun m ↦ Complex.I * (modeFreq M T m : ℂ) := by
  ext n m; rw [hbDiffL_apply, Matrix.diagonal_apply]

private lemma hbDelayGamma_eq_diagonal (M : ℕ) (T τ : ℝ) :
    hbDelayGamma M T τ =
      Matrix.diagonal fun m ↦ Complex.exp (-Complex.I * (modeFreq M T m : ℂ) * (τ : ℂ)) := by
  ext n m; rw [hbDelayGamma_apply, Matrix.diagonal_apply]

/-! ### Section 1: Kronecker Tensor Harmonic Balance Operators -/

/-- Kronecker-lifted DFT collocation matrix `S_p = S ⊗ I_p` on `(2M + 1) × p` coordinates. -/
noncomputable def hbVandermondeKron (M p : ℕ) :
    Matrix (Fin (2 * M + 1) × Fin p) (Fin (2 * M + 1) × Fin p) ℂ :=
  hbVandermonde M ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)

@[simp] theorem hbVandermondeKron_apply (M p : ℕ) (n m : Fin (2 * M + 1)) (α β : Fin p) :
    hbVandermondeKron M p (n, α) (m, β) =
      hbVandermonde M n m * (1 : Matrix (Fin p) (Fin p) ℂ) α β := rfl

/-- Kronecker-lifted inverse DFT matrix `S_p⁻¹ = S⁻¹ ⊗ I_p` on `(2M + 1) × p` coordinates. -/
noncomputable def hbVandermondeInvKron (M p : ℕ) :
    Matrix (Fin (2 * M + 1) × Fin p) (Fin (2 * M + 1) × Fin p) ℂ :=
  hbVandermondeInv M ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)

@[simp] theorem hbVandermondeInvKron_apply (M p : ℕ) (m n : Fin (2 * M + 1)) (α β : Fin p) :
    hbVandermondeInvKron M p (m, α) (n, β) =
      hbVandermondeInv M m n * (1 : Matrix (Fin p) (Fin p) ℂ) α β := rfl

/-- Kronecker-lifted spectral differentiation matrix `L_p = L ⊗ I_p`. -/
noncomputable def hbDiffLKron (M p : ℕ) (T : ℝ) :
    Matrix (Fin (2 * M + 1) × Fin p) (Fin (2 * M + 1) × Fin p) ℂ :=
  hbDiffL M T ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)

@[simp] theorem hbDiffLKron_apply (M p : ℕ) (T : ℝ) (n m : Fin (2 * M + 1)) (α β : Fin p) :
    hbDiffLKron M p T (n, α) (m, β) =
      hbDiffL M T n m * (1 : Matrix (Fin p) (Fin p) ℂ) α β := rfl

/-- Kronecker-lifted spectral delay operator `Γ_p(τ) = Γ(τ) ⊗ I_p`. -/
noncomputable def hbDelayGammaKron (M p : ℕ) (T τ : ℝ) :
    Matrix (Fin (2 * M + 1) × Fin p) (Fin (2 * M + 1) × Fin p) ℂ :=
  hbDelayGamma M T τ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)

@[simp] theorem hbDelayGammaKron_apply (M p : ℕ) (T τ : ℝ) (n m : Fin (2 * M + 1))
    (α β : Fin p) : hbDelayGammaKron M p T τ (n, α) (m, β) =
      hbDelayGamma M T τ n m * (1 : Matrix (Fin p) (Fin p) ℂ) α β := rfl

/-- Diagonal Floquet spectral operator `ℒ(λ)` for general vector systems with entries
`[ℒ(λ)]_{mm} = λ + i ω_m` (keeping the instantaneous Jacobian `-J₁` separate). -/
noncomputable def hbVecFloquetL (M : ℕ) (T : ℝ) (lam : ℂ) :
    Matrix (Fin (2 * M + 1)) (Fin (2 * M + 1)) ℂ :=
  Matrix.diagonal fun m ↦ lam + Complex.I * (modeFreq M T m : ℂ)

@[simp] theorem hbVecFloquetL_apply (M : ℕ) (T : ℝ) (lam : ℂ) (n m : Fin (2 * M + 1)) :
    hbVecFloquetL M T lam n m =
      if n = m then lam + Complex.I * (modeFreq M T n : ℂ) else 0 :=
  Matrix.diagonal_apply _ n m

/-- Relation between `hbVecFloquetL` (`λ + i ω_m`) and `hbFloquetL` (`λ + 1 + i ω_m`). -/
theorem hbVecFloquetL_add_one (M : ℕ) (T : ℝ) (lam : ℂ) :
    hbVecFloquetL M T lam + 1 = hbFloquetL M T lam := by
  ext n m; by_cases h : n = m
  · subst h; simp [hbVecFloquetL_apply, hbFloquetL_apply]; ring
  · simp [hbVecFloquetL_apply, hbFloquetL_apply, h]

/-- Kronecker-lifted Floquet spectral operator `ℒ_p(λ) = ℒ(λ) ⊗ I_p`. -/
noncomputable def hbFloquetLKron (M p : ℕ) (T : ℝ) (lam : ℂ) :
    Matrix (Fin (2 * M + 1) × Fin p) (Fin (2 * M + 1) × Fin p) ℂ :=
  hbVecFloquetL M T lam ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ)

@[simp] theorem hbFloquetLKron_apply (M p : ℕ) (T : ℝ) (lam : ℂ) (n m : Fin (2 * M + 1))
    (α β : Fin p) : hbFloquetLKron M p T lam (n, α) (m, β) =
      hbVecFloquetL M T lam n m * (1 : Matrix (Fin p) (Fin p) ℂ) α β := rfl

/-- Right inverse identity `S_p * S_p⁻¹ = 1`. -/
@[simp] theorem hbVandermondeKron_mul_inv (M p : ℕ) :
    hbVandermondeKron M p * hbVandermondeInvKron M p = 1 := by
  rw [hbVandermondeKron, hbVandermondeInvKron, ← Matrix.mul_kronecker_mul,
    hbVandermonde_mul_inv, Matrix.mul_one, Matrix.one_kronecker_one]

/-- Left inverse identity `S_p⁻¹ * S_p = 1`. -/
@[simp] theorem hbVandermondeInvKron_mul (M p : ℕ) :
    hbVandermondeInvKron M p * hbVandermondeKron M p = 1 := by
  rw [hbVandermondeInvKron, hbVandermondeKron, ← Matrix.mul_kronecker_mul,
    hbVandermondeInv_mul, Matrix.mul_one, Matrix.one_kronecker_one]

/-- `hbVandermondeKron M p` is invertible in the matrix ring. -/
theorem isUnit_hbVandermondeKron (M p : ℕ) : IsUnit (hbVandermondeKron M p) :=
  ⟨⟨hbVandermondeKron M p, hbVandermondeInvKron M p,
    hbVandermondeKron_mul_inv M p, hbVandermondeInvKron_mul M p⟩, rfl⟩

/-- Matrix inverse equality `(hbVandermondeKron M p)⁻¹ = hbVandermondeInvKron M p`. -/
@[simp] theorem inv_hbVandermondeKron_eq (M p : ℕ) :
    (hbVandermondeKron M p)⁻¹ = hbVandermondeInvKron M p :=
  Matrix.inv_eq_right_inv (hbVandermondeKron_mul_inv M p)

/-- Kronecker similarity `S_p * L_p * S_p⁻¹ = (S * L * S⁻¹) ⊗ I_p`. -/
theorem hbVandermondeKron_mul_diffLKron_mul_inv (M p : ℕ) (T : ℝ) :
    hbVandermondeKron M p * hbDiffLKron M p T * hbVandermondeInvKron M p =
      (hbVandermonde M * hbDiffL M T * hbVandermondeInv M) ⊗ₖ
        (1 : Matrix (Fin p) (Fin p) ℂ) := by
  rw [hbVandermondeKron, hbDiffLKron, hbVandermondeInvKron,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]

/-- Kronecker similarity `S_p * Γ_p(τ) * S_p⁻¹ = (S * Γ(τ) * S⁻¹) ⊗ I_p`. -/
theorem hbVandermondeKron_mul_delayGammaKron_mul_inv (M p : ℕ) (T τ : ℝ) :
    hbVandermondeKron M p * hbDelayGammaKron M p T τ * hbVandermondeInvKron M p =
      (hbVandermonde M * hbDelayGamma M T τ * hbVandermondeInv M) ⊗ₖ
        (1 : Matrix (Fin p) (Fin p) ℂ) := by
  rw [hbVandermondeKron, hbDelayGammaKron, hbVandermondeInvKron,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]

/-- Kronecker similarity `S_p * ℒ_p(λ) * S_p⁻¹ = (S * ℒ(λ) * S⁻¹) ⊗ I_p`. -/
theorem hbVandermondeKron_mul_floquetLKron_mul_inv (M p : ℕ) (T : ℝ) (lam : ℂ) :
    hbVandermondeKron M p * hbFloquetLKron M p T lam * hbVandermondeInvKron M p =
      (hbVandermonde M * hbVecFloquetL M T lam * hbVandermondeInv M) ⊗ₖ
        (1 : Matrix (Fin p) (Fin p) ℂ) := by
  rw [hbVandermondeKron, hbFloquetLKron, hbVandermondeInvKron,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]

/-- Component-slice action of `A ⊗ I_n` on vectors `v : m × n → R`. -/
theorem kronecker_one_mulVec_slice {l m n R : Type*} [CommSemiring R]
    [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix l m R) (v : m × n → R) (i : l) (α : n) :
    ((A ⊗ₖ (1 : Matrix n n R)) *ᵥ v) (i, α) = (A *ᵥ fun j ↦ v (j, α)) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.one_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

/-- Component-slice action of `hbVandermondeKron M p` along state component `α : Fin p`. -/
theorem hbVandermondeKron_mulVec_slice (M p : ℕ)
    (A : Fin (2 * M + 1) × Fin p → ℂ) (n : Fin (2 * M + 1)) (α : Fin p) :
    (hbVandermondeKron M p *ᵥ A) (n, α) = (hbVandermonde M *ᵥ fun m ↦ A (m, α)) n :=
  kronecker_one_mulVec_slice (hbVandermonde M) A n α

/-- Component-slice action of `hbVandermondeInvKron M p` along state component `α : Fin p`. -/
theorem hbVandermondeInvKron_mulVec_slice (M p : ℕ)
    (X : Fin (2 * M + 1) × Fin p → ℂ) (m : Fin (2 * M + 1)) (α : Fin p) :
    (hbVandermondeInvKron M p *ᵥ X) (m, α) = (hbVandermondeInv M *ᵥ fun n ↦ X (n, α)) m :=
  kronecker_one_mulVec_slice (hbVandermondeInv M) X m α

/-! ### Section 2: Vector Trigonometric Polynomial, Harmonic Balance, and Phase Condition -/

/-- Truncated `T`-periodic `ℂ^p`-valued trigonometric polynomial
`x₀(t)_α = ∑_{m = -M}^M A_{m,α} exp(i ω_m t)`. -/
noncomputable def vecTrigPoly (M p : ℕ) (T : ℝ) (A : Fin (2 * M + 1) × Fin p → ℂ)
    (t : ℝ) (α : Fin p) : ℂ := trigPoly M T (fun m ↦ A (m, α)) t

theorem vecTrigPoly_def (M p : ℕ) (T : ℝ) (A : Fin (2 * M + 1) × Fin p → ℂ)
    (t : ℝ) (α : Fin p) : vecTrigPoly M p T A t α = trigPoly M T (fun m ↦ A (m, α)) t := rfl

/-- For `T ≠ 0`, `vecTrigPoly M p T A` is `T`-periodic. -/
theorem vecTrigPoly_periodic (M p : ℕ) {T : ℝ} (hT : T ≠ 0)
    (A : Fin (2 * M + 1) × Fin p → ℂ) : Function.Periodic (vecTrigPoly M p T A) T :=
  fun t ↦ funext fun α ↦ trigPoly_periodic M hT (fun m ↦ A (m, α)) t

/-- Vector collocation identity `X = S_p A` at `sampleTime M T n` whenever `T ≠ 0`. -/
theorem vecTrigPoly_sample_eq (M p : ℕ) {T : ℝ} (hT : T ≠ 0)
    (A : Fin (2 * M + 1) × Fin p → ℂ) (n : Fin (2 * M + 1)) (α : Fin p) :
    vecTrigPoly M p T A (sampleTime M T n) α = (hbVandermondeKron M p *ᵥ A) (n, α) := by
  rw [vecTrigPoly_def, hbVandermondeKron_mulVec_slice]
  exact congrFun (trigPoly_sample_eq M hT (fun m ↦ A (m, α))) n

/-- Componentwise differentiability of `vecTrigPoly M p T A`. -/
theorem hasDerivAt_vecTrigPoly_component (M p : ℕ) (T : ℝ)
    (A : Fin (2 * M + 1) × Fin p → ℂ) (t : ℝ) (α : Fin p) :
    HasDerivAt (fun s ↦ vecTrigPoly M p T A s α)
      (∑ m : Fin (2 * M + 1),
        A (m, α) * (Complex.I * (modeFreq M T m : ℂ)) *
          Complex.exp (Complex.I * (modeFreq M T m : ℂ) * (t : ℂ))) t :=
  hasDerivAt_trigPoly M T (fun m ↦ A (m, α)) t

private lemma vecTrigPoly_invKron_slice (M p : ℕ) (T : ℝ)
    (X : Fin (2 * M + 1) × Fin p → ℂ) (α : Fin p) :
    (fun t ↦ vecTrigPoly M p T (hbVandermondeInvKron M p *ᵥ X) t α) =
      trigPoly M T (hbVandermondeInv M *ᵥ fun k ↦ X (k, α)) := by
  ext t; simp only [vecTrigPoly_def, hbVandermondeInvKron_mulVec_slice]

/-- Vector spectral differentiation identity at collocation nodes: for `A = S_p⁻¹ X`,
`deriv (fun t ↦ vecTrigPoly M p T A t α) t_n = ((S_p L_p S_p⁻¹) *ᵥ X) (n, α)`. -/
theorem deriv_vecTrigPoly_sample_eq (M p : ℕ) {T : ℝ} (hT : T ≠ 0)
    (X : Fin (2 * M + 1) × Fin p → ℂ) (n : Fin (2 * M + 1)) (α : Fin p) :
    let A := hbVandermondeInvKron M p *ᵥ X
    deriv (fun t ↦ vecTrigPoly M p T A t α) (sampleTime M T n) =
      ((hbVandermondeKron M p * hbDiffLKron M p T * hbVandermondeInvKron M p) *ᵥ X) (n, α) := by
  dsimp only
  rw [hbVandermondeKron_mul_diffLKron_mul_inv, kronecker_one_mulVec_slice,
    vecTrigPoly_invKron_slice]
  exact deriv_trigPoly_sample_eq M hT (fun k ↦ X (k, α)) n

/-- Vector delayed evaluation identity at collocation nodes: for `A = S_p⁻¹ X`,
`vecTrigPoly M p T A (t_n - τ) α = ((S_p Γ_p(τ) S_p⁻¹) *ᵥ X) (n, α)`. -/
theorem vecTrigPoly_delay_sample_eq (M p : ℕ) {T : ℝ} (hT : T ≠ 0) (τ : ℝ)
    (X : Fin (2 * M + 1) × Fin p → ℂ) (n : Fin (2 * M + 1)) (α : Fin p) :
    let A := hbVandermondeInvKron M p *ᵥ X
    vecTrigPoly M p T A (sampleTime M T n - τ) α =
      ((hbVandermondeKron M p * hbDelayGammaKron M p T τ * hbVandermondeInvKron M p) *ᵥ X)
        (n, α) := by
  rw [hbVandermondeKron_mul_delayGammaKron_mul_inv, kronecker_one_mulVec_slice]
  exact (congrFun (vecTrigPoly_invKron_slice M p T X α) (sampleTime M T n - τ)).trans
    (trigPoly_delay_sample_eq M hT τ (fun k ↦ X (k, α)) n)

/-- For real sampled vectors `X : Fin (2 * M + 1) × Fin p → ℝ`, every component of
`vecTrigPoly M p T (S_p⁻¹ X) t` has zero imaginary part. -/
theorem vecTrigPoly_real_im_eq_zero (M p : ℕ) (T : ℝ)
    (X : Fin (2 * M + 1) × Fin p → ℝ) (t : ℝ) (α : Fin p) :
    (vecTrigPoly M p T (hbVandermondeInvKron M p *ᵥ (Complex.ofReal ∘ X)) t α).im = 0 := by
  rw [congrFun (vecTrigPoly_invKron_slice M p T (Complex.ofReal ∘ X) α) t]
  exact trigPoly_real_im_eq_zero M T (fun k ↦ X (k, α)) t

/-- For `T ≠ 0` and real sampled vectors `X`, evaluating the real part of
`vecTrigPoly M p T (S_p⁻¹ X)` at `sampleTime M T n` recovers `X (n, α)`. -/
theorem vecTrigPoly_real_sample_re (M p : ℕ) {T : ℝ} (hT : T ≠ 0)
    (X : Fin (2 * M + 1) × Fin p → ℝ) (n : Fin (2 * M + 1)) (α : Fin p) :
    (vecTrigPoly M p T (hbVandermondeInvKron M p *ᵥ (Complex.ofReal ∘ X))
      (sampleTime M T n) α).re = X (n, α) := by
  rw [vecTrigPoly_sample_eq M p hT, Matrix.mulVec_mulVec, hbVandermondeKron_mul_inv,
    Matrix.one_mulVec]; rfl

/-- Componentwise phase condition functional
`e_αᵀ { (-M, ..., 0, ..., M)ᵀ S_p⁻¹ X } = ∑_m m (S_p⁻¹ X)_{m,α}`. -/
noncomputable def vecPhaseCondition (M p : ℕ) (α : Fin p)
    (X : Fin (2 * M + 1) × Fin p → ℂ) : ℂ :=
  ∑ m : Fin (2 * M + 1), (modeIndex M m : ℂ) * (hbVandermondeInvKron M p *ᵥ X) (m, α)

theorem vecPhaseCondition_def (M p : ℕ) (α : Fin p) (X : Fin (2 * M + 1) × Fin p → ℂ) :
    vecPhaseCondition M p α X =
      ∑ m : Fin (2 * M + 1), (modeIndex M m : ℂ) * (hbVandermondeInvKron M p *ᵥ X) (m, α) := rfl

/-- Relation between `vecPhaseCondition` on slice `α` and `primerPhaseCondition`. -/
theorem vecPhaseCondition_eq_primerPhaseCondition (M p : ℕ) (α : Fin p)
    (X : Fin (2 * M + 1) × Fin p → ℂ) :
    vecPhaseCondition M p α X = primerPhaseCondition M (fun k ↦ X (k, α)) := by
  simp only [vecPhaseCondition_def, primerPhaseCondition_def, hbVandermondeInvKron_mulVec_slice]

/-- For `T ≠ 0`, the derivative of the `α`-th component of the vector trigonometric interpolant
vanishes at `t = 0` iff `vecPhaseCondition M p α X = 0`. -/
theorem vecPhaseCondition_iff (M p : ℕ) {T : ℝ} (hT : T ≠ 0) (α : Fin p)
    (X : Fin (2 * M + 1) × Fin p → ℂ) :
    deriv (fun t ↦ vecTrigPoly M p T (hbVandermondeInvKron M p *ᵥ X) t α) 0 = 0 ↔
      vecPhaseCondition M p α X = 0 := by
  rw [vecTrigPoly_invKron_slice, vecPhaseCondition_eq_primerPhaseCondition]
  exact primerPhaseCondition_iff M hT (fun k ↦ X (k, α))

/-- Vector harmonic balance algebraic residual
`S_p L_p S_p⁻¹ X - G(X, S_p Γ_p(τ) S_p⁻¹ X)` for `dx/dt = G(x(t), x(t - τ))`. -/
noncomputable def vecHBResidual (M p : ℕ) (G : (Fin p → ℝ) → (Fin p → ℝ) → (Fin p → ℝ))
    (τ T : ℝ) (X : Fin (2 * M + 1) × Fin p → ℝ) : Fin (2 * M + 1) × Fin p → ℂ :=
  let Xc : Fin (2 * M + 1) × Fin p → ℂ := Complex.ofReal ∘ X
  let lhs := (hbVandermondeKron M p * hbDiffLKron M p T * hbVandermondeInvKron M p) *ᵥ Xc
  let delayed :=
    (hbVandermondeKron M p * hbDelayGammaKron M p T τ * hbVandermondeInvKron M p) *ᵥ Xc
  fun (n, α) ↦ lhs (n, α) - (G (fun β ↦ X (n, β)) (fun β ↦ (delayed (n, β)).re) α : ℂ)

theorem vecHBResidual_def (M p : ℕ) (G : (Fin p → ℝ) → (Fin p → ℝ) → (Fin p → ℝ))
    (τ T : ℝ) (X : Fin (2 * M + 1) × Fin p → ℝ) :
    vecHBResidual M p G τ T X =
      let Xc : Fin (2 * M + 1) × Fin p → ℂ := Complex.ofReal ∘ X
      let lhs := (hbVandermondeKron M p * hbDiffLKron M p T * hbVandermondeInvKron M p) *ᵥ Xc
      let delayed :=
        (hbVandermondeKron M p * hbDelayGammaKron M p T τ * hbVandermondeInvKron M p) *ᵥ Xc
      fun (n, α) ↦
        lhs (n, α) - (G (fun β ↦ X (n, β)) (fun β ↦ (delayed (n, β)).re) α : ℂ) := rfl

/-- Collocation equivalence for the vector harmonic balance equation: for `T ≠ 0`,
`vecHBResidual M p G τ T X = 0` iff `x₀ = vecTrigPoly M p T (S_p⁻¹ X)` satisfies
`x₀'(t_n) = G(x₀(t_n), x₀(t_n - τ))` at every collocation node `t_n` and component `α`. -/
theorem vecTrigPoly_solvesDDE_at_nodes_iff (M p : ℕ)
    (G : (Fin p → ℝ) → (Fin p → ℝ) → (Fin p → ℝ))
    (τ : ℝ) {T : ℝ} (hT : T ≠ 0) (X : Fin (2 * M + 1) × Fin p → ℝ) :
    vecHBResidual M p G τ T X = 0 ↔
      let x₀ := vecTrigPoly M p T (hbVandermondeInvKron M p *ᵥ (Complex.ofReal ∘ X))
      ∀ (n : Fin (2 * M + 1)) (α : Fin p),
        deriv (fun t ↦ x₀ t α) (sampleTime M T n) =
          (G (fun β ↦ (x₀ (sampleTime M T n) β).re)
            (fun β ↦ (x₀ (sampleTime M T n - τ) β).re) α : ℂ) := by
  dsimp only
  set Xc : Fin (2 * M + 1) × Fin p → ℂ := Complex.ofReal ∘ X
  set x₀ := vecTrigPoly M p T (hbVandermondeInvKron M p *ᵥ Xc)
  rw [funext_iff, Prod.forall]
  refine forall_congr' fun n ↦ forall_congr' fun α ↦ ?_
  rw [Pi.zero_apply, vecHBResidual_def, sub_eq_zero]
  have hcur : (fun β ↦ (x₀ (sampleTime M T n) β).re) = fun β ↦ X (n, β) :=
    funext fun β ↦ vecTrigPoly_real_sample_re M p hT X n β
  have hdel : (fun β ↦ (x₀ (sampleTime M T n - τ) β).re) =
      fun β ↦ (((hbVandermondeKron M p * hbDelayGammaKron M p T τ *
        hbVandermondeInvKron M p) *ᵥ Xc) (n, β)).re :=
    funext fun β ↦ congrArg Complex.re (vecTrigPoly_delay_sample_eq M p hT τ Xc n β)
  rw [deriv_vecTrigPoly_sample_eq M p hT Xc n α, hcur, hdel]

private lemma hbVandermondeInv_mulVec_const' (M : ℕ) (c : ℂ) :
    ∃ m₀ : Fin (2 * M + 1), modeIndex M m₀ = 0 ∧
      hbVandermondeInv M *ᵥ (fun _ : Fin (2 * M + 1) ↦ c) =
        fun k ↦ if k = m₀ then c else 0 := by
  refine ⟨⟨M, by omega⟩, by simp [modeIndex_def], ?_⟩
  have hm₀ : modeIndex M ⟨M, by omega⟩ = 0 := by simp [modeIndex_def]
  have hcol : (fun _ : Fin (2 * M + 1) ↦ c) =
      hbVandermonde M *ᵥ fun k ↦ if k = ⟨M, by omega⟩ then c else 0 := by
    ext n; simp [Matrix.mulVec, dotProduct, hbVandermonde_apply, hm₀]
  rw [hcol, Matrix.mulVec_mulVec, hbVandermondeInv_mul, Matrix.one_mulVec]

private lemma hbConj_diag_mulVec_const_eq (M : ℕ) (d : Fin (2 * M + 1) → ℂ) (c₀ c : ℂ)
    (hd : ∀ m, modeIndex M m = 0 → d m = c₀) :
    (hbVandermonde M * Matrix.diagonal d * hbVandermondeInv M) *ᵥ
      (fun _ : Fin (2 * M + 1) ↦ c) = fun _ ↦ c₀ * c := by
  obtain ⟨m₀, hm₀, hinv⟩ := hbVandermondeInv_mulVec_const' M c
  have hdiag : Matrix.diagonal d *ᵥ (hbVandermondeInv M *ᵥ fun _ : Fin (2 * M + 1) ↦ c) =
      fun m ↦ d m * (hbVandermondeInv M *ᵥ fun _ : Fin (2 * M + 1) ↦ c) m :=
    funext fun m ↦ Matrix.mulVec_diagonal d _ m
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hdiag]
  have hvec : (fun m ↦ d m * (hbVandermondeInv M *ᵥ fun _ : Fin (2 * M + 1) ↦ c) m) =
      fun k ↦ if k = m₀ then c₀ * c else 0 := by
    ext m; rw [hinv]; by_cases hm : m = m₀
    · subst hm; simp [hd m hm₀]
    · simp [hm]
  rw [hvec]; ext n; simp [Matrix.mulVec, dotProduct, hbVandermonde_apply, hm₀]

private lemma hbConj_delayGammaKron_mulVec_const (M p : ℕ) (T τ : ℝ) (w : Fin p → ℂ) :
    (hbVandermondeKron M p * hbDelayGammaKron M p T τ * hbVandermondeInvKron M p) *ᵥ
      (fun q : Fin (2 * M + 1) × Fin p ↦ w q.2) = fun q ↦ w q.2 := by
  ext ⟨n, α⟩
  rw [hbVandermondeKron_mul_delayGammaKron_mul_inv, kronecker_one_mulVec_slice,
    hbDelayGamma_eq_diagonal]
  have h1 := hbConj_diag_mulVec_const_eq M
    (fun m ↦ Complex.exp (-Complex.I * (modeFreq M T m : ℂ) * (τ : ℂ))) 1 (w α)
    (fun m hm ↦ by simp [modeFreq_def, hm])
  exact (congrFun h1 n).trans (one_mul _)

/-- At any steady state `G x₀ x₀ = 0`, the constant sample vector `X (n, α) = x₀ α` solves both
`vecHBResidual = 0` and `vecPhaseCondition = 0` for every `M` and `T`. -/
theorem vecHBResidual_const_eq_zero (M p : ℕ)
    (G : (Fin p → ℝ) → (Fin p → ℝ) → (Fin p → ℝ))
    (τ T : ℝ) {x₀ : Fin p → ℝ} (hx₀ : G x₀ x₀ = 0) :
    let X : Fin (2 * M + 1) × Fin p → ℝ := fun q ↦ x₀ q.2
    vecHBResidual M p G τ T X = 0 ∧
      ∀ α : Fin p, vecPhaseCondition M p α (Complex.ofReal ∘ X) = 0 := by
  intro X
  set Xc : Fin (2 * M + 1) × Fin p → ℂ := Complex.ofReal ∘ X
  have hlhs : (hbVandermondeKron M p * hbDiffLKron M p T * hbVandermondeInvKron M p) *ᵥ Xc =
      0 := by
    ext ⟨n, α⟩
    rw [hbVandermondeKron_mul_diffLKron_mul_inv, kronecker_one_mulVec_slice, hbDiffL_eq_diagonal]
    have h0 := hbConj_diag_mulVec_const_eq M (fun m ↦ Complex.I * (modeFreq M T m : ℂ)) 0
      (x₀ α : ℂ) (fun m hm ↦ by simp [modeFreq_def, hm])
    exact (congrFun h0 n).trans (zero_mul _)
  have hdel : (hbVandermondeKron M p * hbDelayGammaKron M p T τ * hbVandermondeInvKron M p) *ᵥ Xc =
      Xc := hbConj_delayGammaKron_mulVec_const M p T τ (fun α ↦ (x₀ α : ℂ))
  refine ⟨?_, fun α ↦ ?_⟩
  · ext ⟨n, α⟩; rw [vecHBResidual_def]; dsimp only; rw [hlhs, hdel]
    have hx₀α : G (fun β ↦ X (n, β)) (fun β ↦ (Xc (n, β)).re) α = 0 := congrFun hx₀ α
    rw [hx₀α]; simp
  · rw [vecPhaseCondition_eq_primerPhaseCondition, primerPhaseCondition_def]
    obtain ⟨m₀, hm₀, hinv⟩ := hbVandermondeInv_mulVec_const' M (x₀ α : ℂ)
    have hslice : (fun k ↦ Xc (k, α)) = fun _ ↦ (x₀ α : ℂ) := rfl
    rw [hslice, hinv]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hm : m = m₀ <;> simp [hm, hm₀]

/-! ### Section 3: Block-Diagonal Jacobians and Vector Floquet Collocation Determinant -/

/-- Block-diagonal matrix on `Fin (2 * M + 1) × Fin p` placing `J m` in block `(m, m)`. -/
def hbBlockDiag (M p : ℕ) (J : Fin (2 * M + 1) → Matrix (Fin p) (Fin p) ℂ) :
    Matrix (Fin (2 * M + 1) × Fin p) (Fin (2 * M + 1) × Fin p) ℂ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then J i.1 i.2 j.2 else 0

@[simp] theorem hbBlockDiag_apply (M p : ℕ) (J : Fin (2 * M + 1) → Matrix (Fin p) (Fin p) ℂ)
    (n m : Fin (2 * M + 1)) (α β : Fin p) :
    hbBlockDiag M p J (n, α) (m, β) = if n = m then J n α β else 0 := rfl

theorem hbBlockDiag_apply_eq (M p : ℕ) (J : Fin (2 * M + 1) → Matrix (Fin p) (Fin p) ℂ)
    (n : Fin (2 * M + 1)) (α β : Fin p) : hbBlockDiag M p J (n, α) (n, β) = J n α β :=
  ite_eq_left rfl

theorem hbBlockDiag_apply_ne (M p : ℕ) (J : Fin (2 * M + 1) → Matrix (Fin p) (Fin p) ℂ)
    {n m : Fin (2 * M + 1)} (α β : Fin p) (h : n ≠ m) :
    hbBlockDiag M p J (n, α) (m, β) = 0 := ite_eq_right h

/-- Reindexing relation between `hbBlockDiag` and `Matrix.blockDiagonal`. -/
theorem hbBlockDiag_eq_reindex_blockDiagonal (M p : ℕ)
    (J : Fin (2 * M + 1) → Matrix (Fin p) (Fin p) ℂ) : hbBlockDiag M p J =
      Matrix.reindex (Equiv.prodComm (Fin p) (Fin (2 * M + 1)))
        (Equiv.prodComm (Fin p) (Fin (2 * M + 1))) (Matrix.blockDiagonal J) := rfl

/-- Determinant of a block-diagonal Jacobian matrix `hbBlockDiag M p J`. -/
@[simp] theorem det_hbBlockDiag (M p : ℕ) (J : Fin (2 * M + 1) → Matrix (Fin p) (Fin p) ℂ) :
    (hbBlockDiag M p J).det = ∏ m : Fin (2 * M + 1), (J m).det := by
  rw [hbBlockDiag_eq_reindex_blockDiagonal, Matrix.det_reindex_self, Matrix.det_blockDiagonal]

@[simp] theorem hbBlockDiag_one (M p : ℕ) :
    hbBlockDiag M p (fun _ ↦ (1 : Matrix (Fin p) (Fin p) ℂ)) = 1 := by
  ext ⟨n, α⟩ ⟨m, β⟩; by_cases h : n = m <;> simp [h, Matrix.one_apply]

@[simp] theorem hbBlockDiag_neg (M p : ℕ) (J : Fin (2 * M + 1) → Matrix (Fin p) (Fin p) ℂ) :
    hbBlockDiag M p (fun m ↦ -J m) = -hbBlockDiag M p J := by
  ext ⟨n, α⟩ ⟨m, β⟩; by_cases h : n = m <;> simp [h]

theorem hbBlockDiag_mul (M p : ℕ) (J₁ J₂ : Fin (2 * M + 1) → Matrix (Fin p) (Fin p) ℂ) :
    hbBlockDiag M p (fun m ↦ J₁ m * J₂ m) = hbBlockDiag M p J₁ * hbBlockDiag M p J₂ := by
  ext ⟨n, α⟩ ⟨m, β⟩
  simp only [hbBlockDiag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  split_ifs with h
  · subst h; rw [Finset.sum_eq_single_of_mem n (Finset.mem_univ n)]
    · simp
    · intro k _ hkn; exact Finset.sum_eq_zero fun γ _ ↦ by simp [hkn.symm]
  · symm; refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun γ _ ↦ ?_
    by_cases hnk : n = k
    · subst hnk; simp [h]
    · simp [hnk]

/-- Matrix-vector product with `hbBlockDiag M p J` acts blockwise at each collocation node `n`. -/
@[simp] theorem hbBlockDiag_mulVec (M p : ℕ) (J : Fin (2 * M + 1) → Matrix (Fin p) (Fin p) ℂ)
    (Y : Fin (2 * M + 1) × Fin p → ℂ) (n : Fin (2 * M + 1)) (α : Fin p) :
    (hbBlockDiag M p J *ᵥ Y) (n, α) = (J n *ᵥ fun β ↦ Y (n, β)) α := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, hbBlockDiag_apply]
  rw [Finset.sum_eq_single_of_mem n (Finset.mem_univ n)]
  · simp
  · intro m _ hmn; exact Finset.sum_eq_zero fun β _ ↦ by simp [hmn.symm]

private lemma hbBlockDiag_mul_kronecker_one (M p : ℕ)
    (J : Fin (2 * M + 1) → Matrix (Fin p) (Fin p) ℂ)
    (A : Matrix (Fin (2 * M + 1)) (Fin (2 * M + 1)) ℂ)
    (n k : Fin (2 * M + 1)) (α β : Fin p) :
    (hbBlockDiag M p J * (A ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ))) (n, α) (k, β) =
      J n α β * A n k := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single_of_mem n (Finset.mem_univ n)]
  · rw [Finset.sum_eq_single_of_mem β (Finset.mem_univ β)]
    · simp
    · intro γ _ hγβ; simp [hγβ]
  · intro m _ hmn; exact Finset.sum_eq_zero fun γ _ ↦ by simp [hmn.symm]

/-- Vector Floquet collocation matrix
`S_p ℒ_p(λ) S_p⁻¹ - D J₁ - exp(-λ τ) D J₂ S_p Γ_p(τ) S_p⁻¹` for `p`-dimensional DDEs. -/
noncomputable def vectorFloquetMatrix (M p : ℕ)
    (J₁ J₂ : Fin (2 * M + 1) → Matrix (Fin p) (Fin p) ℂ) (τ T : ℝ) (lam : ℂ) :
    Matrix (Fin (2 * M + 1) × Fin p) (Fin (2 * M + 1) × Fin p) ℂ :=
  hbVandermondeKron M p * hbFloquetLKron M p T lam * hbVandermondeInvKron M p -
    hbBlockDiag M p J₁ - Complex.exp (-lam * (τ : ℂ)) •
      (hbBlockDiag M p J₂ * hbVandermondeKron M p * hbDelayGammaKron M p T τ *
        hbVandermondeInvKron M p)

theorem vectorFloquetMatrix_def (M p : ℕ) (J₁ J₂ : Fin (2 * M + 1) → Matrix (Fin p) (Fin p) ℂ)
    (τ T : ℝ) (lam : ℂ) : vectorFloquetMatrix M p J₁ J₂ τ T lam =
      hbVandermondeKron M p * hbFloquetLKron M p T lam * hbVandermondeInvKron M p -
        hbBlockDiag M p J₁ - Complex.exp (-lam * (τ : ℂ)) •
          (hbBlockDiag M p J₂ * hbVandermondeKron M p * hbDelayGammaKron M p T τ *
            hbVandermondeInvKron M p) := rfl

/-- Vector Floquet collocation determinant `ℰ(λ) = det(vectorFloquetMatrix M p J₁ J₂ τ T lam)`. -/
noncomputable def vectorFloquetDet (M p : ℕ) (J₁ J₂ : Fin (2 * M + 1) → Matrix (Fin p) (Fin p) ℂ)
    (τ T : ℝ) (lam : ℂ) : ℂ := (vectorFloquetMatrix M p J₁ J₂ τ T lam).det

theorem vectorFloquetDet_def (M p : ℕ) (J₁ J₂ : Fin (2 * M + 1) → Matrix (Fin p) (Fin p) ℂ)
    (τ T : ℝ) (lam : ℂ) :
    vectorFloquetDet M p J₁ J₂ τ T lam = (vectorFloquetMatrix M p J₁ J₂ τ T lam).det := rfl

/-- Nontrivial nullspace characterization: `vectorFloquetMatrix` has a nonzero nullvector `Z` iff
`vectorFloquetDet M p J₁ J₂ τ T lam = 0`. -/
theorem exists_ne_zero_vectorFloquetMatrix_mulVec_iff (M p : ℕ)
    (J₁ J₂ : Fin (2 * M + 1) → Matrix (Fin p) (Fin p) ℂ) (τ T : ℝ) (lam : ℂ) :
    (∃ Z ≠ 0, vectorFloquetMatrix M p J₁ J₂ τ T lam *ᵥ Z = 0) ↔
      vectorFloquetDet M p J₁ J₂ τ T lam = 0 :=
  Matrix.exists_mulVec_eq_zero_iff

private lemma trigPoly_vecFloquetL_sample_eq (M : ℕ) {T : ℝ} (hT : T ≠ 0)
    (lam : ℂ) (Z : Fin (2 * M + 1) → ℂ) (n : Fin (2 * M + 1)) :
    let z := trigPoly M T (hbVandermondeInv M *ᵥ Z)
    lam * z (sampleTime M T n) + deriv z (sampleTime M T n) =
      ((hbVandermonde M * hbVecFloquetL M T lam * hbVandermondeInv M) *ᵥ Z) n := by
  intro z
  have hdiag : Matrix.diagonal (fun m ↦ lam + Complex.I * (modeFreq M T m : ℂ)) *ᵥ
      (hbVandermondeInv M *ᵥ Z) =
      fun m ↦ (lam + Complex.I * (modeFreq M T m : ℂ)) * (hbVandermondeInv M *ᵥ Z) m :=
    funext fun m ↦ Matrix.mulVec_diagonal _ _ m
  have hsample := congrFun (trigPoly_sample_eq M hT
    (fun m ↦ (lam + Complex.I * (modeFreq M T m : ℂ)) * (hbVandermondeInv M *ᵥ Z) m)) n
  rw [hbVecFloquetL, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hdiag, ← hsample,
    deriv_trigPoly_eq]
  simp only [z, trigPoly_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- Collocation equivalence for the linearized vector Floquet equation: for `T ≠ 0`,
`vectorFloquetMatrix M p J₁ J₂ τ T lam *ᵥ Z = 0` iff `z = vecTrigPoly M p T (S_p⁻¹ Z)` satisfies
`(λ + d/dt) z(t_n) = J₁(n) z(t_n) + exp(-λ τ) J₂(n) z(t_n - τ)` at every node `t_n` and `α`. -/
theorem vecTrigPoly_solvesLinearized_at_nodes_iff (M p : ℕ)
    (J₁ J₂ : Fin (2 * M + 1) → Matrix (Fin p) (Fin p) ℂ) (τ : ℝ) {T : ℝ} (hT : T ≠ 0)
    (lam : ℂ) (Z : Fin (2 * M + 1) × Fin p → ℂ) :
    vectorFloquetMatrix M p J₁ J₂ τ T lam *ᵥ Z = 0 ↔
      let z := vecTrigPoly M p T (hbVandermondeInvKron M p *ᵥ Z)
      ∀ (n : Fin (2 * M + 1)) (α : Fin p),
        HasDerivAt (fun t ↦ z t α)
          (-lam * z (sampleTime M T n) α +
            (J₁ n *ᵥ fun β ↦ z (sampleTime M T n) β) α +
            Complex.exp (-lam * (τ : ℂ)) * (J₂ n *ᵥ fun β ↦ z (sampleTime M T n - τ) β) α)
          (sampleTime M T n) := by
  dsimp only
  set z := vecTrigPoly M p T (hbVandermondeInvKron M p *ᵥ Z)
  have hz_deriv : ∀ (α : Fin p) (t : ℝ), HasDerivAt (fun s ↦ z s α) (deriv (fun s ↦ z s α) t) t :=
    fun α t ↦ (hasDerivAt_vecTrigPoly_component M p T
      (hbVandermondeInvKron M p *ᵥ Z) t α).differentiableAt.hasDerivAt
  have hz_cur : ∀ (n : Fin (2 * M + 1)) (β : Fin p), z (sampleTime M T n) β = Z (n, β) :=
    fun n β ↦ by
      dsimp only [z]; rw [vecTrigPoly_sample_eq M p hT, Matrix.mulVec_mulVec,
        hbVandermondeKron_mul_inv, Matrix.one_mulVec]
  have hz_del : ∀ (n : Fin (2 * M + 1)) (β : Fin p), z (sampleTime M T n - τ) β =
      ((hbVandermondeKron M p * hbDelayGammaKron M p T τ * hbVandermondeInvKron M p) *ᵥ Z)
        (n, β) := fun n β ↦ vecTrigPoly_delay_sample_eq M p hT τ Z n β
  have hz_lhs : ∀ (n : Fin (2 * M + 1)) (α : Fin p),
      lam * z (sampleTime M T n) α + deriv (fun s ↦ z s α) (sampleTime M T n) =
        ((hbVandermondeKron M p * hbFloquetLKron M p T lam * hbVandermondeInvKron M p) *ᵥ Z)
          (n, α) := fun n α ↦ by
    have hslice : (fun m ↦ (hbVandermondeInvKron M p *ᵥ Z) (m, α)) =
        hbVandermondeInv M *ᵥ fun k ↦ Z (k, α) :=
      funext fun m ↦ hbVandermondeInvKron_mulVec_slice M p Z m α
    rw [hbVandermondeKron_mul_floquetLKron_mul_inv, kronecker_one_mulVec_slice]
    simp only [z, vecTrigPoly_def, hslice]; exact trigPoly_vecFloquetL_sample_eq M hT lam _ n
  rw [funext_iff, Prod.forall]
  refine forall_congr' fun n ↦ forall_congr' fun α ↦ ?_; rw [Pi.zero_apply]
  have hhas : ∀ rhs : ℂ, HasDerivAt (fun s ↦ z s α) rhs (sampleTime M T n) ↔
      deriv (fun s ↦ z s α) (sampleTime M T n) = rhs :=
    fun rhs ↦ ⟨fun h ↦ (hz_deriv α (sampleTime M T n)).unique h,
      fun h ↦ h ▸ hz_deriv α (sampleTime M T n)⟩
  rw [hhas]
  have hJ₂ : ((hbBlockDiag M p J₂ *
      (hbVandermondeKron M p * hbDelayGammaKron M p T τ * hbVandermondeInvKron M p)) *ᵥ Z)
      (n, α) = (J₂ n *ᵥ fun β ↦ z (sampleTime M T n - τ) β) α := by
    rw [← Matrix.mulVec_mulVec, hbBlockDiag_mulVec]; simp_rw [hz_del]
  have hmul : hbBlockDiag M p J₂ * hbVandermondeKron M p * hbDelayGammaKron M p T τ *
      hbVandermondeInvKron M p = hbBlockDiag M p J₂ * (hbVandermondeKron M p *
        hbDelayGammaKron M p T τ * hbVandermondeInvKron M p) := by simp only [Matrix.mul_assoc]
  have hrow : (vectorFloquetMatrix M p J₁ J₂ τ T lam *ᵥ Z) (n, α) =
      ((hbVandermondeKron M p * hbFloquetLKron M p T lam * hbVandermondeInvKron M p) *ᵥ Z)
          (n, α) -
        (J₁ n *ᵥ fun β ↦ z (sampleTime M T n) β) α -
        Complex.exp (-lam * (τ : ℂ)) * (J₂ n *ᵥ fun β ↦ z (sampleTime M T n - τ) β) α := by
    rw [vectorFloquetMatrix_def, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hmul, hJ₂, hbBlockDiag_mulVec]
    simp_rw [hz_cur]
  rw [hrow, ← hz_lhs n α]; constructor <;> intro h <;> linear_combination h

private lemma star_hbConj_diag_entry' (M : ℕ) (d₁ d₂ : Fin (2 * M + 1) → ℂ)
    (hrev : ∀ m, starRingEnd ℂ (d₁ m) = d₂ (revMode M m)) (n k : Fin (2 * M + 1)) :
    starRingEnd ℂ ((hbVandermonde M * Matrix.diagonal d₁ * hbVandermondeInv M) n k) =
      (hbVandermonde M * Matrix.diagonal d₂ * hbVandermondeInv M) n k := by
  have hS : ∀ a b : Fin (2 * M + 1),
      starRingEnd ℂ (hbVandermonde M a b) = hbVandermonde M a (revMode M b) := fun a b ↦ by
    rw [hbVandermonde_apply, hbVandermonde_apply, modeIndex_revMode, Int.cast_neg,
      ← Complex.exp_conj]
    congr 1; simp only [map_div₀, map_mul, map_add, map_ofNat, map_one, ← Complex.ofReal_intCast,
      ← Complex.ofReal_natCast, Complex.conj_ofReal, Complex.conj_I]; ring
  have hSinv : ∀ a b : Fin (2 * M + 1),
      starRingEnd ℂ (hbVandermondeInv M a b) = hbVandermondeInv M (revMode M a) b := fun a b ↦ by
    rw [hbVandermondeInv_apply, hbVandermondeInv_apply, modeIndex_revMode, Int.cast_neg]
    simp only [map_mul, map_inv₀, map_neg, map_add, map_ofNat, map_one, ← Complex.ofReal_natCast,
      ← Complex.ofReal_intCast, ← Complex.exp_conj, map_div₀, Complex.conj_ofReal, Complex.conj_I]
    ring_nf
  have happly : ∀ d : Fin (2 * M + 1) → ℂ,
      (hbVandermonde M * Matrix.diagonal d * hbVandermondeInv M) n k =
        ∑ m : Fin (2 * M + 1), hbVandermonde M n m * d m * hbVandermondeInv M m k := fun d ↦ by
    rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [Matrix.mul_diagonal]
  rw [happly d₁, happly d₂, map_sum]
  have hterm : ∀ m : Fin (2 * M + 1),
      starRingEnd ℂ (hbVandermonde M n m * d₁ m * hbVandermondeInv M m k) =
        hbVandermonde M n (revMode M m) * d₂ (revMode M m) *
          hbVandermondeInv M (revMode M m) k := fun m ↦ by
    simp only [map_mul, hS n m, hrev m, hSinv m k]
  simp_rw [hterm]
  exact Fintype.sum_equiv ⟨revMode M, revMode M, revMode_revMode M, revMode_revMode M⟩
    _ _ fun _ ↦ rfl

private lemma vectorFloquetMatrix_conj_eq_map (M p : ℕ)
    (J₁ J₂ : Fin (2 * M + 1) → Matrix (Fin p) (Fin p) ℝ) (τ T : ℝ) (lam : ℂ) :
    vectorFloquetMatrix M p (fun m ↦ (J₁ m).map Complex.ofReal)
      (fun m ↦ (J₂ m).map Complex.ofReal) τ T (starRingEnd ℂ lam) =
      (vectorFloquetMatrix M p (fun m ↦ (J₁ m).map Complex.ofReal)
        (fun m ↦ (J₂ m).map Complex.ofReal) τ T lam).map (starRingEnd ℂ) := by
  have hL : ∀ n k : Fin (2 * M + 1),
      (hbVandermonde M * hbVecFloquetL M T (starRingEnd ℂ lam) * hbVandermondeInv M) n k =
        starRingEnd ℂ ((hbVandermonde M * hbVecFloquetL M T lam * hbVandermondeInv M) n k) := by
    intro n k; refine (star_hbConj_diag_entry' M _ _ (fun m ↦ ?_) n k).symm
    simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, modeFreq_revMode,
      Complex.ofReal_neg]; ring
  have hgamma : ∀ n k : Fin (2 * M + 1),
      (hbVandermonde M * hbDelayGamma M T τ * hbVandermondeInv M) n k =
        starRingEnd ℂ ((hbVandermonde M * hbDelayGamma M T τ * hbVandermondeInv M) n k) := by
    intro n k; refine (star_hbConj_diag_entry' M _ _ (fun m ↦ ?_) n k).symm
    rw [← Complex.exp_conj]
    simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, modeFreq_revMode,
      Complex.ofReal_neg]; ring_nf
  have hexp : Complex.exp (-(starRingEnd ℂ lam) * (τ : ℂ)) =
      starRingEnd ℂ (Complex.exp (-lam * (τ : ℂ))) := by rw [← Complex.exp_conj]; simp
  ext ⟨n, α⟩ ⟨k, β⟩; rw [Matrix.map_apply, vectorFloquetMatrix_def, vectorFloquetMatrix_def]
  have hmul_assoc : hbBlockDiag M p (fun m ↦ (J₂ m).map Complex.ofReal) * hbVandermondeKron M p *
      hbDelayGammaKron M p T τ * hbVandermondeInvKron M p =
      hbBlockDiag M p (fun m ↦ (J₂ m).map Complex.ofReal) *
        (hbVandermondeKron M p * hbDelayGammaKron M p T τ * hbVandermondeInvKron M p) := by
    simp only [Matrix.mul_assoc]
  rw [hmul_assoc, hbVandermondeKron_mul_floquetLKron_mul_inv,
    hbVandermondeKron_mul_floquetLKron_mul_inv, hbVandermondeKron_mul_delayGammaKron_mul_inv]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hbBlockDiag_mul_kronecker_one,
    Matrix.kronecker_apply, Matrix.one_apply, map_sub, map_mul, Matrix.map_apply,
    Complex.conj_ofReal]
  have hJ₁ : starRingEnd ℂ (hbBlockDiag M p (fun m ↦ (J₁ m).map Complex.ofReal) (n, α) (k, β)) =
      hbBlockDiag M p (fun m ↦ (J₁ m).map Complex.ofReal) (n, α) (k, β) := by
    by_cases hnk : n = k <;> simp [hnk]
  have hone : starRingEnd ℂ (if α = β then (1 : ℂ) else 0) = if α = β then 1 else 0 := by
    split_ifs <;> simp
  rw [hJ₁, hone, hexp]; conv_lhs => rw [hL n k, hgamma n k]

/-- Complex-conjugate symmetry of the vector Floquet collocation determinant for real Jacobian
families: `ℰ(conj λ) = conj (ℰ(λ))` for all `λ ∈ ℂ`. -/
theorem vectorFloquetDet_conj (M p : ℕ)
    (J₁ J₂ : Fin (2 * M + 1) → Matrix (Fin p) (Fin p) ℝ) (τ T : ℝ) (lam : ℂ) :
    vectorFloquetDet M p (fun m ↦ (J₁ m).map Complex.ofReal)
      (fun m ↦ (J₂ m).map Complex.ofReal) τ T (starRingEnd ℂ lam) =
      starRingEnd ℂ (vectorFloquetDet M p (fun m ↦ (J₁ m).map Complex.ofReal)
        (fun m ↦ (J₂ m).map Complex.ofReal) τ T lam) := by
  simpa [vectorFloquetDet, vectorFloquetMatrix_conj_eq_map] using
    (RingHom.map_det (starRingEnd ℂ) (vectorFloquetMatrix M p
      (fun m ↦ (J₁ m).map Complex.ofReal) (fun m ↦ (J₂ m).map Complex.ofReal) τ T lam)).symm

/-- Fold / saddle-node steady-state zero eigenvalue theorem: for constant `p × p` Jacobian blocks
`A₁, A₂`, if `(-A₁ - A₂).det = 0`, then `λ = 0` is a root of `vectorFloquetDet`. -/
theorem vectorFloquetDet_zero_const_eq_zero (M p : ℕ)
    (A₁ A₂ : Matrix (Fin p) (Fin p) ℂ) (τ T : ℝ) (hdet : (-A₁ - A₂).det = 0) :
    vectorFloquetDet M p (fun _ ↦ A₁) (fun _ ↦ A₂) τ T 0 = 0 := by
  obtain ⟨w, hw_ne, hw_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  rw [← exists_ne_zero_vectorFloquetMatrix_mulVec_iff]
  refine ⟨fun q ↦ w q.2, fun h ↦ hw_ne (funext fun α ↦ congrFun h (⟨0, by omega⟩, α)), ?_⟩
  ext ⟨n, α⟩; rw [Pi.zero_apply]
  have hL : ((hbVandermondeKron M p * hbFloquetLKron M p T 0 * hbVandermondeInvKron M p) *ᵥ
      fun q : Fin (2 * M + 1) × Fin p ↦ w q.2) (n, α) = 0 := by
    rw [hbVandermondeKron_mul_floquetLKron_mul_inv, kronecker_one_mulVec_slice, hbVecFloquetL]
    have h0 := hbConj_diag_mulVec_const_eq M
      (fun m ↦ (0 : ℂ) + Complex.I * (modeFreq M T m : ℂ)) 0 (w α)
      (fun m hm ↦ by simp [modeFreq_def, hm])
    exact (congrFun h0 n).trans (zero_mul _)
  have hGvec := hbConj_delayGammaKron_mulVec_const M p T τ w
  have hmul_assoc : hbBlockDiag M p (fun _ ↦ A₂) * hbVandermondeKron M p *
      hbDelayGammaKron M p T τ * hbVandermondeInvKron M p =
      hbBlockDiag M p (fun _ ↦ A₂) * (hbVandermondeKron M p * hbDelayGammaKron M p T τ *
        hbVandermondeInvKron M p) := by simp only [Matrix.mul_assoc]
  rw [vectorFloquetMatrix_def, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hL, hmul_assoc, ← Matrix.mulVec_mulVec,
    hGvec, hbBlockDiag_mulVec, hbBlockDiag_mulVec]
  simpa [Matrix.sub_mulVec, Matrix.neg_mulVec] using congrFun hw_ker α

/-! ### Section 4: Single Wilson-Cowan Node (`p = 2`) and Scalar Primer Reduction (`p = 1`) -/

/-- Right-hand side `G(x₁, x₂) ∈ ℝ²` of a single delayed Wilson-Cowan node (`ε = 0`). -/
noncomputable def wcSingleNodeRHS (κ β Iu Iv wuu wvu wuv wvv : ℝ)
    (x₁ x₂ : Fin 2 → ℝ) : Fin 2 → ℝ
  | 0 => -x₁ 0 + activation β (Iu + wuu * x₂ 0 - wvu * x₂ 1)
  | 1 => (-x₁ 1 + activation β (Iv + wuv * x₂ 0 - wvv * x₂ 1)) / κ

@[simp, grind =] theorem wcSingleNodeRHS_zero (κ β Iu Iv wuu wvu wuv wvv : ℝ) (x₁ x₂ : Fin 2 → ℝ) :
    wcSingleNodeRHS κ β Iu Iv wuu wvu wuv wvv x₁ x₂ 0 =
      -x₁ 0 + activation β (Iu + wuu * x₂ 0 - wvu * x₂ 1) := rfl

@[simp, grind =] theorem wcSingleNodeRHS_one (κ β Iu Iv wuu wvu wuv wvv : ℝ) (x₁ x₂ : Fin 2 → ℝ) :
    wcSingleNodeRHS κ β Iu Iv wuu wvu wuv wvv x₁ x₂ 1 =
      (-x₁ 1 + activation β (Iv + wuv * x₂ 0 - wvv * x₂ 1)) / κ := rfl

private noncomputable def wcProj (i : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) i

private lemma hasFDerivAt_fin_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → Fin 2 → ℝ) (L : E →L[ℝ] (Fin 2 → ℝ)) (x : E)
    (h0 : HasFDerivAt (fun y ↦ g y 0) ((wcProj 0).comp L) x)
    (h1 : HasFDerivAt (fun y ↦ g y 1) ((wcProj 1).comp L) x) : HasFDerivAt g L x := by
  have hpi : L = ContinuousLinearMap.pi (fun i : Fin 2 ↦ (wcProj i).comp L) := by
    ext y i; simp [wcProj]
  rw [hpi, hasFDerivAt_pi, Fin.forall_fin_two]; exact ⟨h0, h1⟩

/-- Equivalence between `SolvesSingleNode` and
`d/dt (u, v) = G((u(t), v(t)), (u(t - τ₀), v(t - τ₀)))`. -/
theorem solvesSingleNode_iff_wcSingleNodeRHS (κ β Iu Iv wuu wvu wuv wvv τ₀ : ℝ) (u v : ℝ → ℝ) :
    SolvesSingleNode κ β Iu Iv wuu wvu wuv wvv τ₀ u v ↔
      ∀ t : ℝ, HasDerivAt (fun s ↦ ![u s, v s])
        (wcSingleNodeRHS κ β Iu Iv wuu wvu wuv wvv ![u t, v t] ![u (t - τ₀), v (t - τ₀)]) t := by
  refine forall_congr' fun t ↦ ?_; simp only [hasDerivAt_iff_hasFDerivAt]; constructor
  · rintro ⟨hu, hv⟩
    exact hasFDerivAt_fin_two _ _ t (hu.congr_fderiv (by ext; simp [wcProj]))
      (hv.congr_fderiv (by ext; simp [wcProj]))
  · intro h
    exact ⟨((wcProj 0).hasFDerivAt.comp t h).congr_fderiv (by ext; simp [wcProj]),
      ((wcProj 1).hasFDerivAt.comp t h).congr_fderiv (by ext; simp [wcProj])⟩

/-- Time-scale scaling matrix `Υ = diag(1, κ⁻¹)` for a single Wilson-Cowan node. -/
noncomputable def wcUpsilon (κ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, κ⁻¹]

@[simp, grind =] theorem wcUpsilon_zero_zero (κ : ℝ) : wcUpsilon κ 0 0 = 1 := rfl
@[simp, grind =] theorem wcUpsilon_zero_one (κ : ℝ) : wcUpsilon κ 0 1 = 0 := rfl
@[simp, grind =] theorem wcUpsilon_one_zero (κ : ℝ) : wcUpsilon κ 1 0 = 0 := rfl
@[simp, grind =] theorem wcUpsilon_one_one (κ : ℝ) : wcUpsilon κ 1 1 = κ⁻¹ := rfl

/-- Instantaneous Jacobian `J₁ = -Υ = -diag(1, κ⁻¹)` of `wcSingleNodeRHS` with respect to `x₁`.
-/
noncomputable def wcSingleNodeJac1 (κ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := -wcUpsilon κ

@[simp, grind =] theorem wcSingleNodeJac1_zero_zero (κ : ℝ) : wcSingleNodeJac1 κ 0 0 = -1 := rfl
@[simp, grind =] theorem wcSingleNodeJac1_zero_one (κ : ℝ) : wcSingleNodeJac1 κ 0 1 = -0 := rfl
@[simp, grind =] theorem wcSingleNodeJac1_one_zero (κ : ℝ) : wcSingleNodeJac1 κ 1 0 = -0 := rfl
@[simp, grind =] theorem wcSingleNodeJac1_one_one (κ : ℝ) : wcSingleNodeJac1 κ 1 1 = -κ⁻¹ := rfl

/-- Delayed Jacobian `J₂(x₂) = ∂G/∂x₂(x₁, x₂)` of `wcSingleNodeRHS` with respect to `x₂`. -/
noncomputable def wcSingleNodeJac2 (κ β Iu Iv wuu wvu wuv wvv : ℝ)
    (x₂ : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![wuu * deriv (activation β) (Iu + wuu * x₂ 0 - wvu * x₂ 1),
     -wvu * deriv (activation β) (Iu + wuu * x₂ 0 - wvu * x₂ 1);
     wuv * deriv (activation β) (Iv + wuv * x₂ 0 - wvv * x₂ 1) / κ,
     -wvv * deriv (activation β) (Iv + wuv * x₂ 0 - wvv * x₂ 1) / κ]

@[simp, grind =] theorem wcSingleNodeJac2_zero_zero (κ β Iu Iv wuu wvu wuv wvv : ℝ)
    (x₂ : Fin 2 → ℝ) : wcSingleNodeJac2 κ β Iu Iv wuu wvu wuv wvv x₂ 0 0 =
      wuu * deriv (activation β) (Iu + wuu * x₂ 0 - wvu * x₂ 1) := rfl

@[simp, grind =] theorem wcSingleNodeJac2_zero_one (κ β Iu Iv wuu wvu wuv wvv : ℝ)
    (x₂ : Fin 2 → ℝ) : wcSingleNodeJac2 κ β Iu Iv wuu wvu wuv wvv x₂ 0 1 =
      -wvu * deriv (activation β) (Iu + wuu * x₂ 0 - wvu * x₂ 1) := rfl

@[simp, grind =] theorem wcSingleNodeJac2_one_zero (κ β Iu Iv wuu wvu wuv wvv : ℝ)
    (x₂ : Fin 2 → ℝ) : wcSingleNodeJac2 κ β Iu Iv wuu wvu wuv wvv x₂ 1 0 =
      wuv * deriv (activation β) (Iv + wuv * x₂ 0 - wvv * x₂ 1) / κ := rfl

@[simp, grind =] theorem wcSingleNodeJac2_one_one (κ β Iu Iv wuu wvu wuv wvv : ℝ)
    (x₂ : Fin 2 → ℝ) : wcSingleNodeJac2 κ β Iu Iv wuu wvu wuv wvv x₂ 1 1 =
      -wvv * deriv (activation β) (Iv + wuv * x₂ 0 - wvv * x₂ 1) / κ := rfl

private lemma hasFDerivAt_wcAct (β I a b c : ℝ) (x₂ : Fin 2 → ℝ) :
    HasFDerivAt (fun y : Fin 2 → ℝ ↦ c + activation β (I + a * y 0 - b * y 1))
      ((deriv (activation β) (I + a * x₂ 0 - b * x₂ 1)) • (a • wcProj 0 - b • wcProj 1)) x₂ := by
  have hL : HasFDerivAt (fun y : Fin 2 → ℝ ↦ I + a * y 0 - b * y 1)
      (a • wcProj 0 - b • wcProj 1) x₂ := by
    have hlin : (fun y : Fin 2 → ℝ ↦ I + a * y 0 - b * y 1) =
        fun y ↦ I + (a • wcProj 0 - b • wcProj 1) y := by ext y; simp [wcProj]; ring
    rw [hlin]; exact (a • wcProj 0 - b • wcProj 1).hasFDerivAt.const_add I
  have hd : HasDerivAt (activation β) (deriv (activation β) (I + a * x₂ 0 - b * x₂ 1))
      (I + a * x₂ 0 - b * x₂ 1) := by rw [deriv_activation]; exact hasDerivAt_activation β _
  exact (hd.comp_hasFDerivAt x₂ hL).const_add c

/-- Exact Fréchet derivative of `wcSingleNodeRHS` with respect to `x₁`:
`D_{x₁} G(x₁, x₂) = -Υ = wcSingleNodeJac1 κ`. -/
theorem hasFDerivAt_wcSingleNodeRHS_fst (κ β Iu Iv wuu wvu wuv wvv : ℝ) (x₁ x₂ : Fin 2 → ℝ) :
    HasFDerivAt (fun y ↦ wcSingleNodeRHS κ β Iu Iv wuu wvu wuv wvv y x₂)
      (Matrix.toLin' (wcSingleNodeJac1 κ)).toContinuousLinearMap x₁ := by
  refine hasFDerivAt_fin_two _ _ x₁ ?_ ?_
  · simp only [wcSingleNodeRHS_zero]
    refine ((wcProj 0).hasFDerivAt.neg.add_const _).congr_fderiv ?_
    ext dy; simp [wcProj, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp only [wcSingleNodeRHS_one]
    have hdiv : (fun y : Fin 2 → ℝ ↦
        (-y 1 + activation β (Iv + wuv * x₂ 0 - wvv * x₂ 1)) / κ) =
        fun y ↦ κ⁻¹ • (-y 1 + activation β (Iv + wuv * x₂ 0 - wvv * x₂ 1)) := by
      ext y; simp [div_eq_inv_mul]
    rw [hdiv]
    refine (((wcProj 1).hasFDerivAt.neg.add_const _).const_smul κ⁻¹).congr_fderiv ?_
    ext dy; simp [wcProj, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Exact Fréchet derivative of `wcSingleNodeRHS` with respect to `x₂`:
`D_{x₂} G(x₁, x₂) = wcSingleNodeJac2 κ β Iu Iv wuu wvu wuv wvv x₂`. -/
theorem hasFDerivAt_wcSingleNodeRHS_snd (κ β Iu Iv wuu wvu wuv wvv : ℝ) (x₁ x₂ : Fin 2 → ℝ) :
    HasFDerivAt (fun y ↦ wcSingleNodeRHS κ β Iu Iv wuu wvu wuv wvv x₁ y)
      (Matrix.toLin' (wcSingleNodeJac2 κ β Iu Iv wuu wvu wuv wvv x₂)).toContinuousLinearMap x₂ := by
  refine hasFDerivAt_fin_two _ _ x₂ ?_ ?_
  · simp only [wcSingleNodeRHS_zero]
    refine (hasFDerivAt_wcAct β Iu wuu wvu (-x₁ 0) x₂).congr_fderiv ?_
    ext dy; simp [wcProj, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  · simp only [wcSingleNodeRHS_one]
    have hdiv : (fun y : Fin 2 → ℝ ↦
        (-x₁ 1 + activation β (Iv + wuv * y 0 - wvv * y 1)) / κ) =
        fun y ↦ κ⁻¹ • (-x₁ 1 + activation β (Iv + wuv * y 0 - wvv * y 1)) := by
      ext y; simp [div_eq_inv_mul]
    rw [hdiv]
    refine ((hasFDerivAt_wcAct β Iv wuv wvv (-x₁ 1) x₂).const_smul κ⁻¹).congr_fderiv ?_
    ext dy; simp [wcProj, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- Harmonic balance algebraic residual for a single Wilson-Cowan node (`p = 2`). -/
noncomputable def wcSingleNodeHBResidual (M : ℕ) (κ β Iu Iv wuu wvu wuv wvv τ₀ T : ℝ)
    (X : Fin (2 * M + 1) × Fin 2 → ℝ) : Fin (2 * M + 1) × Fin 2 → ℂ :=
  vecHBResidual M 2 (wcSingleNodeRHS κ β Iu Iv wuu wvu wuv wvv) τ₀ T X

/-- Collocation equivalence for a single Wilson-Cowan node (`p = 2`) at `t_n` for `T ≠ 0`. -/
theorem wcSingleNode_trigPoly_solves_at_nodes_iff (M : ℕ) (κ β Iu Iv wuu wvu wuv wvv τ₀ : ℝ)
    {T : ℝ} (hT : T ≠ 0) (X : Fin (2 * M + 1) × Fin 2 → ℝ) :
    wcSingleNodeHBResidual M κ β Iu Iv wuu wvu wuv wvv τ₀ T X = 0 ↔
      let x₀ := vecTrigPoly M 2 T (hbVandermondeInvKron M 2 *ᵥ (Complex.ofReal ∘ X))
      let u₀ : ℝ → ℝ := fun t ↦ (x₀ t 0).re
      let v₀ : ℝ → ℝ := fun t ↦ (x₀ t 1).re
      ∀ n : Fin (2 * M + 1),
        deriv (fun t ↦ x₀ t 0) (sampleTime M T n) =
          ((-u₀ (sampleTime M T n) +
            activation β (Iu + wuu * u₀ (sampleTime M T n - τ₀) -
              wvu * v₀ (sampleTime M T n - τ₀))) : ℂ) ∧
        deriv (fun t ↦ x₀ t 1) (sampleTime M T n) =
          (((-v₀ (sampleTime M T n) +
            activation β (Iv + wuv * u₀ (sampleTime M T n - τ₀) -
              wvv * v₀ (sampleTime M T n - τ₀))) / κ) : ℂ) := by
  rw [wcSingleNodeHBResidual, vecTrigPoly_solvesDDE_at_nodes_iff M 2 _ τ₀ hT X]
  simp only [Fin.forall_fin_two, wcSingleNodeRHS_zero, wcSingleNodeRHS_one,
    Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_div]

/-- Floquet collocation matrix for a single Wilson-Cowan node (`p = 2`). -/
noncomputable def wcSingleNodeFloquetMatrix (M : ℕ) (κ β Iu Iv wuu wvu wuv wvv τ₀ T : ℝ)
    (X : Fin (2 * M + 1) × Fin 2 → ℝ) (lam : ℂ) :
    Matrix (Fin (2 * M + 1) × Fin 2) (Fin (2 * M + 1) × Fin 2) ℂ :=
  let delayed :=
    (hbVandermondeKron M 2 * hbDelayGammaKron M 2 T τ₀ * hbVandermondeInvKron M 2) *ᵥ
      (Complex.ofReal ∘ X)
  vectorFloquetMatrix M 2 (fun _ ↦ (wcSingleNodeJac1 κ).map Complex.ofReal)
    (fun n ↦ (wcSingleNodeJac2 κ β Iu Iv wuu wvu wuv wvv
      (fun α ↦ (delayed (n, α)).re)).map Complex.ofReal) τ₀ T lam

/-- Floquet collocation determinant `ℰ(λ)` for a single Wilson-Cowan node (`p = 2`). -/
noncomputable def wcSingleNodeFloquetDet (M : ℕ) (κ β Iu Iv wuu wvu wuv wvv τ₀ T : ℝ)
    (X : Fin (2 * M + 1) × Fin 2 → ℝ) (lam : ℂ) : ℂ :=
  (wcSingleNodeFloquetMatrix M κ β Iu Iv wuu wvu wuv wvv τ₀ T X lam).det

/-- Complex-conjugate symmetry `ℰ(conj λ) = conj (ℰ(λ))` for `wcSingleNodeFloquetDet`. -/
theorem wcSingleNodeFloquetDet_conj (M : ℕ) (κ β Iu Iv wuu wvu wuv wvv τ₀ T : ℝ)
    (X : Fin (2 * M + 1) × Fin 2 → ℝ) (lam : ℂ) :
    wcSingleNodeFloquetDet M κ β Iu Iv wuu wvu wuv wvv τ₀ T X (starRingEnd ℂ lam) =
      starRingEnd ℂ (wcSingleNodeFloquetDet M κ β Iu Iv wuu wvu wuv wvv τ₀ T X lam) := by
  let delayed :=
    (hbVandermondeKron M 2 * hbDelayGammaKron M 2 T τ₀ * hbVandermondeInvKron M 2) *ᵥ
      (Complex.ofReal ∘ X)
  exact vectorFloquetDet_conj M 2 (fun _ ↦ wcSingleNodeJac1 κ)
    (fun n ↦ wcSingleNodeJac2 κ β Iu Iv wuu wvu wuv wvv (fun α ↦ (delayed (n, α)).re)) τ₀ T lam

/-- Steady-state fold zero-eigenvalue property for the single Wilson-Cowan node: at any constant
state `x₀ ∈ ℝ²` where `det(Υ - J₂(x₀)) = 0`, `λ = 0` is a root of `wcSingleNodeFloquetDet`. -/
theorem wcSingleNodeFloquetDet_zero_const_eq_zero (M : ℕ) (κ β Iu Iv wuu wvu wuv wvv τ₀ T : ℝ)
    {x₀ : Fin 2 → ℝ}
    (hdet : (wcUpsilon κ - wcSingleNodeJac2 κ β Iu Iv wuu wvu wuv wvv x₀).det = 0) :
    wcSingleNodeFloquetDet M κ β Iu Iv wuu wvu wuv wvv τ₀ T (fun q ↦ x₀ q.2) 0 = 0 := by
  set X : Fin (2 * M + 1) × Fin 2 → ℝ := fun q ↦ x₀ q.2
  have hdel : ∀ n α, (((hbVandermondeKron M 2 * hbDelayGammaKron M 2 T τ₀ *
      hbVandermondeInvKron M 2) *ᵥ (Complex.ofReal ∘ X)) (n, α)).re = x₀ α := fun n α ↦
    congrArg Complex.re
      (congrFun (hbConj_delayGammaKron_mulVec_const M 2 T τ₀ (fun α ↦ (x₀ α : ℂ))) (n, α))
  have hmat : wcSingleNodeFloquetMatrix M κ β Iu Iv wuu wvu wuv wvv τ₀ T X 0 =
      vectorFloquetMatrix M 2 (fun _ ↦ (wcSingleNodeJac1 κ).map Complex.ofReal)
        (fun _ ↦ (wcSingleNodeJac2 κ β Iu Iv wuu wvu wuv wvv x₀).map Complex.ofReal)
        τ₀ T 0 := by simp only [wcSingleNodeFloquetMatrix, hdel]
  rw [wcSingleNodeFloquetDet, hmat]
  refine vectorFloquetDet_zero_const_eq_zero M 2 _ _ τ₀ T ?_
  have hsub : -((wcSingleNodeJac1 κ).map Complex.ofReal) -
      (wcSingleNodeJac2 κ β Iu Iv wuu wvu wuv wvv x₀).map Complex.ofReal =
      Complex.ofRealHom.mapMatrix
        (wcUpsilon κ - wcSingleNodeJac2 κ β Iu Iv wuu wvu wuv wvv x₀) := by
    ext i j; simp [wcSingleNodeJac1]
  rw [hsub, ← RingHom.map_det Complex.ofRealHom, hdet, map_zero]

private def prodFinOneEquiv (M : ℕ) : Fin (2 * M + 1) × Fin 1 ≃ Fin (2 * M + 1) where
  toFun q := q.1; invFun n := (n, 0)
  left_inv _ := Prod.ext rfl (Subsingleton.elim _ _); right_inv _ := rfl

/-- Reduction of `p = 1` `vectorFloquetDet` to `(2M + 1) × (2M + 1)` determinant form. -/
theorem vectorFloquetDet_fin_one_eq (M : ℕ)
    (J₁ J₂ : Fin (2 * M + 1) → Matrix (Fin 1) (Fin 1) ℂ) (τ T : ℝ) (lam : ℂ) :
    vectorFloquetDet M 1 J₁ J₂ τ T lam =
      (hbVandermonde M * hbVecFloquetL M T lam * hbVandermondeInv M -
        Matrix.diagonal (fun n ↦ J₁ n 0 0) -
        Complex.exp (-lam * (τ : ℂ)) • (Matrix.diagonal (fun n ↦ J₂ n 0 0) *
          (hbVandermonde M * hbDelayGamma M T τ * hbVandermondeInv M))).det := by
  rw [vectorFloquetDet_def, ← Matrix.det_reindex_self (prodFinOneEquiv M)]
  congr 1; ext n k
  have hmul : hbBlockDiag M 1 J₂ * hbVandermondeKron M 1 * hbDelayGammaKron M 1 T τ *
      hbVandermondeInvKron M 1 = hbBlockDiag M 1 J₂ * (hbVandermondeKron M 1 *
        hbDelayGammaKron M 1 T τ * hbVandermondeInvKron M 1) := by simp only [Matrix.mul_assoc]
  rw [Matrix.reindex_apply]; change vectorFloquetMatrix M 1 J₁ J₂ τ T lam (n, 0) (k, 0) = _
  rw [vectorFloquetMatrix_def, hmul, hbVandermondeKron_mul_floquetLKron_mul_inv,
    hbVandermondeKron_mul_delayGammaKron_mul_inv]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hbBlockDiag_mul_kronecker_one,
    Matrix.kronecker_apply, Matrix.one_apply_eq, mul_one, hbBlockDiag_apply, Matrix.diagonal_apply]
  by_cases hnk : n = k <;> simp [hnk]

/-- Exact specialization to `p = 1`: when `J₁ = -1` and `J₂` is `primerDeriv β w I`,
`vectorFloquetDet M 1 J₁ J₂ τ T lam` reduces identically to `primerFloquetDet M β w I τ T X lam`.
-/
theorem vectorFloquetDet_fin_one_eq_primerFloquetDet (M : ℕ) (β w I τ T : ℝ)
    (X : Fin (2 * M + 1) → ℝ) (lam : ℂ) :
    let delayed := (hbVandermonde M * hbDelayGamma M T τ * hbVandermondeInv M) *ᵥ
      (Complex.ofReal ∘ X)
    let J₁ : Fin (2 * M + 1) → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ -1
    let J₂ : Fin (2 * M + 1) → Matrix (Fin 1) (Fin 1) ℂ :=
      fun n ↦ Matrix.of fun _ _ ↦ (primerDeriv β w I (delayed n).re : ℂ)
    vectorFloquetDet M 1 J₁ J₂ τ T lam = primerFloquetDet M β w I τ T X lam := by
  intro delayed J₁ J₂; rw [vectorFloquetDet_fin_one_eq, primerFloquetDet_def]; congr 1
  have hJ₁ : Matrix.diagonal (fun n ↦ J₁ n 0 0) = -1 := by
    ext n k; by_cases hnk : n = k <;> simp [J₁, hnk]
  have hL : hbVandermonde M * hbVecFloquetL M T lam * hbVandermondeInv M -
      Matrix.diagonal (fun n ↦ J₁ n 0 0) =
      hbVandermonde M * hbFloquetL M T lam * hbVandermondeInv M := by
    rw [hJ₁, sub_neg_eq_add, ← hbVecFloquetL_add_one, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, hbVandermonde_mul_inv]
  rw [hL]; rfl

end Papers.arxiv_2509_22495

end
