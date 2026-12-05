module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyao Cui, Qunsong Zeng, Minze Chen,
   Zhanwei Wang, Tianqi Mao, Dezhi Zheng, Kaibin Huang, "Rydberg Atomic Receivers for Multi-Band
   Communications and Sensing", arXiv:2505.24168 (v3), https://arxiv.org/abs/2505.24168. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_24168/README.md.
-/

public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2505_24168.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Level Rydberg Lindblad Master Equation and Closed-Form Steady States

Quantum-dynamical properties and closed-form steady-state solutions of the `(N + 3)`-level Rydberg
Lindblad master equation from Sections II-B and III-A and Appendix A of Mingyao Cui, Qunsong Zeng,
Minze Chen, Zhanwei Wang, Tianqi Mao, Dezhi Zheng, and Kaibin Huang, *Rydberg Atomic Receivers for
Multi-Band Communications and Sensing* (`arXiv:2505.24168v3`, `manuscript_arxiv.tex`), proved under
standard Lean axioms:

1. **Hamiltonian Symmetry and Lindblad Trace/Hermiticity Preservation**:
   - `Papers.arxiv_2505_24168.rydbergHamiltonian_isHermitian`,
     `trace_lindbladRelaxation_eq_zero`, `trace_fullLindbladRelaxation_eq_zero`,
     `trace_lindbladRHS_eq_zero`, `lindbladRHS_isHermitian`, and `commutator_hamiltonian_apply`.
2. **Closed-Form Bright-Subspace Steady-State Density Matrix**:
   - `Papers.arxiv_2505_24168.steadyStateDenom` and `steadyStateRho`: closed-form
     `(N + 3) × (N + 3)` steady-state density matrix, with Hermiticity
     (`steadyStateRho_isHermitian`), unit trace (`steadyStateRho_trace_eq_one`), positive
     semidefiniteness via explicit rank-4 outer-product decomposition
     (`steadyStateRho_posSemidef`), and exact Lindblad stationarity
     (`lindbladRHS_steadyStateRho_eq_zero`).
3. **Probe Coherence, Single-Band Recovery, Appendix A Entries, and Zero-RF EIT State**:
   - `Papers.arxiv_2505_24168.steadyState_coherence`, `im_steadyStateRho_zero_one`,
     `steadyState_dual_coherence`, `steadyState_dual_zero_second_band`,
     `steadyState_singleBand_coherence`, `steadyState_singleActiveBand_coherence`,
     `steadyState_appendixA_entries`, `steadyState_dual_entries`, and `zeroRfSteadyStateRho`.

## Main declarations

- `Papers.arxiv_2505_24168.rydbergHamiltonian_isHermitian`
- `Papers.arxiv_2505_24168.trace_lindbladRHS_eq_zero`,
  `Papers.arxiv_2505_24168.lindbladRHS_isHermitian`
- `Papers.arxiv_2505_24168.steadyStateDenom`, `Papers.arxiv_2505_24168.steadyStateRho`
- `Papers.arxiv_2505_24168.steadyStateRho_isHermitian`,
  `Papers.arxiv_2505_24168.steadyStateRho_trace_eq_one`,
  `Papers.arxiv_2505_24168.steadyStateRho_posSemidef`
- `Papers.arxiv_2505_24168.lindbladRHS_steadyStateRho_eq_zero`
- `Papers.arxiv_2505_24168.steadyState_coherence`,
  `Papers.arxiv_2505_24168.steadyState_dual_coherence`
- `Papers.arxiv_2505_24168.steadyState_dual_zero_second_band`,
  `Papers.arxiv_2505_24168.steadyState_singleBand_coherence`,
  `Papers.arxiv_2505_24168.steadyState_singleActiveBand_coherence`
- `Papers.arxiv_2505_24168.steadyState_appendixA_entries`,
  `Papers.arxiv_2505_24168.steadyState_dual_entries`
- `Papers.arxiv_2505_24168.zeroRfSteadyStateRho`,
  `Papers.arxiv_2505_24168.zeroRfSteadyStateRho_isSteadyState`

## Source correspondence

- Section II-B.1–3, Eqs.,,,
  and simplified $\mathcal{L}$ (`manuscript_arxiv.tex:315-392`): `rydbergHamiltonian_isHermitian`,
  `trace_fullLindbladRelaxation_eq_zero`, `trace_lindbladRelaxation_eq_zero`,
  `trace_lindbladRHS_eq_zero`, `lindbladRHS_isHermitian`.
- Section III-A, Theorem 1 (`\label{eq:state}`, `manuscript_arxiv.tex:437-443`) for general `N`
  (`∑ n, Ω n ^ 2`): `lindbladRHS_steadyStateRho_eq_zero`, `steadyState_coherence`,
  `im_steadyStateRho_zero_one`, `steadyState_dual_coherence`.
- Section III-A, single-band specialization (`\label{eq:rho21_2}`,
  `manuscript_arxiv.tex:452-455`), noting that setting only one Rabi frequency nonzero
  (`Ω n ≠ 0`, `∀ n' ≠ n, Ω n' = 0`) recovers the single-band solution:
  `steadyState_singleBand_coherence`, `steadyState_singleActiveBand_coherence`,
  `steadyState_dual_zero_second_band`.
- Appendix A (`\label{app:solution}`, `manuscript_arxiv.tex:1234-1253`) closed-form solution of
  `ρ` for general `N`: `steadyState_appendixA_entries`, `steadyState_dual_entries`,
  `steadyStateRho_isHermitian`, `zeroRfSteadyStateRho_isSteadyState`.

## Formalization notes

- Under the simplified relaxation operator `lindbladRelaxation` (`γ₃ = ... = γ_{N+3} = 0`),
  `steadyStateRho` is a valid positive-semidefinite unit-trace steady state (`lindbladRHS = 0`),
  while uniqueness requires vanishing population on `darkRydbergSubspace` for `N ≥ 2` (proved with
  explicit dark-state counterexample in `Papers.arxiv_2505_24168.SteadyStateUniqueness`; see
  `Papers/arxiv_2505_24168/README.md` `## Formalization Notes` and `SteadyStateUniqueness.lean`).
-/

public section

namespace Papers.arxiv_2505_24168

open Complex Matrix
open scoped BigOperators Matrix ComplexOrder

/-! ### Hamiltonian Hermiticity and Lindblad Structure -/

/-- Hermiticity of the `(N + 3) × (N + 3)` resonant rotating-wave Rydberg Hamiltonian. -/
theorem rydbergHamiltonian_isHermitian {N : ℕ} (ħ Ωp Ωc : ℝ) (Ω : Fin N → ℝ) :
    (rydbergHamiltonian ħ Ωp Ωc Ω).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, rydbergHamiltonian_def]
  induction i using fin_add_three_rec <;> induction j using fin_add_three_rec <;> simp

/-- Trace annihilation `tr(lindbladRelaxation γ₂ ρ) = 0` for the simplified relaxation operator. -/
theorem trace_lindbladRelaxation_eq_zero {N : ℕ} (γ₂ : ℝ)
    (ρ : Matrix (Fin (N + 3)) (Fin (N + 3)) ℂ) :
    Matrix.trace (lindbladRelaxation γ₂ ρ) = 0 := by
  simp only [Matrix.trace, Matrix.diag]
  rw [sum_fin_add_three]
  simp [lindbladRelaxation_def]

/-- Trace annihilation `tr(fullLindbladRelaxation γ₂ γTail ρ) = 0` for the full relaxation
operator. -/
theorem trace_fullLindbladRelaxation_eq_zero {N : ℕ} (γ₂ : ℝ) (γTail : Fin (N + 1) → ℝ)
    (ρ : Matrix (Fin (N + 3)) (Fin (N + 3)) ℂ) :
    Matrix.trace (fullLindbladRelaxation γ₂ γTail ρ) = 0 := by
  simp only [Matrix.trace, Matrix.diag]
  rw [sum_fin_add_three]
  simp [fullLindbladRelaxation_def, Finset.sum_neg_distrib]
  ring

/-- Trace preservation `tr(lindbladRHS ħ Ωp Ωc γ₂ Ω ρ) = 0` of the `(N + 3)`-level Lindblad master
equation. -/
theorem trace_lindbladRHS_eq_zero {N : ℕ} (ħ Ωp Ωc γ₂ : ℝ) (Ω : Fin N → ℝ)
    (ρ : Matrix (Fin (N + 3)) (Fin (N + 3)) ℂ) :
    Matrix.trace (lindbladRHS ħ Ωp Ωc γ₂ Ω ρ) = 0 := by
  rw [lindbladRHS_def, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub,
    Matrix.trace_mul_comm ρ (rydbergHamiltonian ħ Ωp Ωc Ω), sub_self, smul_zero, zero_add,
    trace_lindbladRelaxation_eq_zero]

/-- Hermiticity preservation of the Lindblad generator: if `ρ` is Hermitian, then
`lindbladRHS ħ Ωp Ωc γ₂ Ω ρ` is Hermitian. -/
theorem lindbladRHS_isHermitian {N : ℕ} (ħ Ωp Ωc γ₂ : ℝ) (Ω : Fin N → ℝ)
    {ρ : Matrix (Fin (N + 3)) (Fin (N + 3)) ℂ} (hρ : ρ.IsHermitian) :
    (lindbladRHS ħ Ωp Ωc γ₂ Ω ρ).IsHermitian := by
  rw [lindbladRHS_def]
  have hH := rydbergHamiltonian_isHermitian ħ Ωp Ωc Ω
  have hcomm : ((Complex.I / (ħ : ℂ)) •
      (ρ * rydbergHamiltonian ħ Ωp Ωc Ω - rydbergHamiltonian ħ Ωp Ωc Ω * ρ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hρ.eq, hH.eq]
    have hstar : star (Complex.I / (ħ : ℂ)) = -(Complex.I / (ħ : ℂ)) := by
      simp [div_eq_mul_inv]
    rw [hstar, neg_smul, ← smul_neg, neg_sub]
  have hrel : (lindbladRelaxation γ₂ ρ).IsHermitian := by
    ext i j
    simp only [conjTranspose_apply, lindbladRelaxation_def]
    have hij : ∀ a b : Fin (N + 3), star (ρ b a) = ρ a b := fun a b ↦
      congrArg (fun M ↦ M a b) hρ.eq
    induction i using fin_add_three_rec <;> induction j using fin_add_three_rec <;>
      simp [hij]
  exact hcomm.add hrel

/-- Entrywise sparse expansion of the commutator `ρ * H - H * ρ` with `rydbergHamiltonian`. -/
theorem commutator_hamiltonian_apply {N : ℕ} (ħ Ωp Ωc : ℝ) (Ω : Fin N → ℝ)
    (ρ : Matrix (Fin (N + 3)) (Fin (N + 3)) ℂ) (i j : Fin (N + 3)) :
    (ρ * rydbergHamiltonian ħ Ωp Ωc Ω - rydbergHamiltonian ħ Ωp Ωc Ω * ρ) i j =
      ((ħ / 2 : ℝ) : ℂ) *
        (ρ i 0 * (if j.1 = 1 then (Ωp : ℂ) else 0) +
         ρ i 1 * (if j.1 = 0 then (Ωp : ℂ) else if j.1 = 2 then (Ωc : ℂ) else 0) +
         ρ i 2 * (if j.1 = 1 then (Ωc : ℂ)
           else if 3 ≤ j.1 then (rfEntry Ω j : ℂ) else 0) +
         (if j.1 = 2 then ∑ n : Fin N, ρ i (rfLevelIndex n) * (Ω n : ℂ) else 0) -
         ((if i.1 = 1 then (Ωp : ℂ) else 0) * ρ 0 j +
          (if i.1 = 0 then (Ωp : ℂ) else if i.1 = 2 then (Ωc : ℂ) else 0) * ρ 1 j +
          (if i.1 = 1 then (Ωc : ℂ)
            else if 3 ≤ i.1 then (rfEntry Ω i : ℂ) else 0) * ρ 2 j +
          (if i.1 = 2 then ∑ n : Fin N, (Ω n : ℂ) * ρ (rfLevelIndex n) j else 0))) := by
  simp only [Matrix.sub_apply, Matrix.mul_apply]
  rw [sum_fin_add_three N (fun k ↦ ρ i k * rydbergHamiltonian ħ Ωp Ωc Ω k j),
    sum_fin_add_three N (fun k ↦ rydbergHamiltonian ħ Ωp Ωc Ω i k * ρ k j)]
  have hH0 : rydbergHamiltonian ħ Ωp Ωc Ω 0 j =
      ((ħ / 2 : ℝ) : ℂ) * (if j.1 = 1 then (Ωp : ℂ) else 0) := by
    induction j using fin_add_three_rec <;> simp
  have hH1 : rydbergHamiltonian ħ Ωp Ωc Ω 1 j =
      ((ħ / 2 : ℝ) : ℂ) *
        (if j.1 = 0 then (Ωp : ℂ) else if j.1 = 2 then (Ωc : ℂ) else 0) := by
    induction j using fin_add_three_rec <;> simp
  have hH2 : rydbergHamiltonian ħ Ωp Ωc Ω 2 j =
      ((ħ / 2 : ℝ) : ℂ) * (if j.1 = 1 then (Ωc : ℂ)
        else if 3 ≤ j.1 then (rfEntry Ω j : ℂ) else 0) := by
    induction j using fin_add_three_rec <;> simp
  have hHrf : ∀ n : Fin N, rydbergHamiltonian ħ Ωp Ωc Ω (rfLevelIndex n) j =
      ((ħ / 2 : ℝ) : ℂ) * (if j.1 = 2 then (Ω n : ℂ) else 0) := by
    intro n
    induction j using fin_add_three_rec <;> simp
  have hL0 : rydbergHamiltonian ħ Ωp Ωc Ω i 0 =
      ((ħ / 2 : ℝ) : ℂ) * (if i.1 = 1 then (Ωp : ℂ) else 0) := by
    induction i using fin_add_three_rec <;> simp
  have hL1 : rydbergHamiltonian ħ Ωp Ωc Ω i 1 =
      ((ħ / 2 : ℝ) : ℂ) *
        (if i.1 = 0 then (Ωp : ℂ) else if i.1 = 2 then (Ωc : ℂ) else 0) := by
    induction i using fin_add_three_rec <;> simp
  have hL2 : rydbergHamiltonian ħ Ωp Ωc Ω i 2 =
      ((ħ / 2 : ℝ) : ℂ) * (if i.1 = 1 then (Ωc : ℂ)
        else if 3 ≤ i.1 then (rfEntry Ω i : ℂ) else 0) := by
    induction i using fin_add_three_rec <;> simp
  have hLrf : ∀ n : Fin N, rydbergHamiltonian ħ Ωp Ωc Ω i (rfLevelIndex n) =
      ((ħ / 2 : ℝ) : ℂ) * (if i.1 = 2 then (Ω n : ℂ) else 0) := by
    intro n
    induction i using fin_add_three_rec <;> simp
  have hS1 : ∑ n : Fin N, ρ i (rfLevelIndex n) * rydbergHamiltonian ħ Ωp Ωc Ω (rfLevelIndex n) j =
      ((ħ / 2 : ℝ) : ℂ) *
        (if j.1 = 2 then ∑ n : Fin N, ρ i (rfLevelIndex n) * (Ω n : ℂ) else 0) := by
    simp_rw [hHrf]
    split_ifs
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    · simp
  have hS2 : ∑ n : Fin N, rydbergHamiltonian ħ Ωp Ωc Ω i (rfLevelIndex n) * ρ (rfLevelIndex n) j =
      ((ħ / 2 : ℝ) : ℂ) *
        (if i.1 = 2 then ∑ n : Fin N, (Ω n : ℂ) * ρ (rfLevelIndex n) j else 0) := by
    simp_rw [hLrf]
    split_ifs
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    · simp
  rw [hH0, hH1, hH2, hL0, hL1, hL2, hS1, hS2]
  ring

/-! ### Closed-Form Steady-State Density Matrix -/

/-- Common normalizing denominator
`(γ₂ ^ 2 + 2 * Ωp ^ 2) * (∑ n, Ω n ^ 2) + 2 * Ωp ^ 2 * (Ωc ^ 2 + Ωp ^ 2)` of the closed-form
`(N + 3)`-level steady-state density matrix. -/
noncomputable def steadyStateDenom {N : ℕ} (Ωp Ωc γ₂ : ℝ) (Ω : Fin N → ℝ) : ℝ :=
  (γ₂ ^ 2 + 2 * Ωp ^ 2) * (∑ n : Fin N, Ω n ^ 2) +
    2 * Ωp ^ 2 * (Ωc ^ 2 + Ωp ^ 2)

/-- Definitional unfolding of `steadyStateDenom`. -/
theorem steadyStateDenom_def {N : ℕ} (Ωp Ωc γ₂ : ℝ) (Ω : Fin N → ℝ) :
    steadyStateDenom Ωp Ωc γ₂ Ω =
      (γ₂ ^ 2 + 2 * Ωp ^ 2) * (∑ n : Fin N, Ω n ^ 2) +
        2 * Ωp ^ 2 * (Ωc ^ 2 + Ωp ^ 2) := by rfl

/-- Strict positivity of `steadyStateDenom Ωp Ωc γ₂ Ω` whenever `0 < Ωp`. -/
theorem steadyStateDenom_pos {N : ℕ} {Ωp : ℝ} (hΩp : 0 < Ωp) (Ωc γ₂ : ℝ) (Ω : Fin N → ℝ) :
    0 < steadyStateDenom Ωp Ωc γ₂ Ω := by
  rw [steadyStateDenom_def]
  have hsum : 0 ≤ ∑ n : Fin N, Ω n ^ 2 := Finset.sum_nonneg fun n _ ↦ sq_nonneg (Ω n)
  have hterm1 : 0 ≤ (γ₂ ^ 2 + 2 * Ωp ^ 2) * (∑ n : Fin N, Ω n ^ 2) :=
    mul_nonneg (add_nonneg (sq_nonneg γ₂) (mul_nonneg zero_le_two (sq_nonneg Ωp))) hsum
  have hterm2 : 0 < 2 * Ωp ^ 2 * (Ωc ^ 2 + Ωp ^ 2) :=
    mul_pos (mul_pos zero_lt_two (pow_pos hΩp 2))
      (add_pos_of_nonneg_of_pos (sq_nonneg Ωc) (pow_pos hΩp 2))
  exact add_pos_of_nonneg_of_pos hterm1 hterm2

/-- Closed-form `(N + 3) × (N + 3)` bright-subspace steady-state density matrix parameterized by
probe Rabi frequency `Ωp`, coupling Rabi frequency `Ωc`, excited-state decay rate `γ₂`, and
`N`-band radio-frequency Rabi vector `Ω`. -/
noncomputable def steadyStateRho {N : ℕ} (Ωp Ωc γ₂ : ℝ) (Ω : Fin N → ℝ) :
    Matrix (Fin (N + 3)) (Fin (N + 3)) ℂ :=
  let S : ℝ := ∑ n : Fin N, Ω n ^ 2
  let D : ℝ := steadyStateDenom Ωp Ωc γ₂ Ω
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 0 then
      ((((Ωp ^ 2 + γ₂ ^ 2) * S + Ωc ^ 2 * Ωp ^ 2) / D : ℝ) : ℂ)
    else if i.1 = 0 ∧ j.1 = 1 then
      Complex.I * ((γ₂ * Ωp * S / D : ℝ) : ℂ)
    else if i.1 = 1 ∧ j.1 = 0 then
      -Complex.I * ((γ₂ * Ωp * S / D : ℝ) : ℂ)
    else if (i.1 = 0 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 0) then
      ((-(Ωc * Ωp ^ 3 / D) : ℝ) : ℂ)
    else if i.1 = 0 ∧ 3 ≤ j.1 then
      -Complex.I * ((γ₂ * rfEntry Ω j * Ωc * Ωp / D : ℝ) : ℂ)
    else if 3 ≤ i.1 ∧ j.1 = 0 then
      Complex.I * ((γ₂ * rfEntry Ω i * Ωc * Ωp / D : ℝ) : ℂ)
    else if i.1 = 1 ∧ j.1 = 1 then
      ((Ωp ^ 2 * S / D : ℝ) : ℂ)
    else if i.1 = 1 ∧ 3 ≤ j.1 then
      ((-(rfEntry Ω j * Ωc * Ωp ^ 2 / D) : ℝ) : ℂ)
    else if 3 ≤ i.1 ∧ j.1 = 1 then
      ((-(rfEntry Ω i * Ωc * Ωp ^ 2 / D) : ℝ) : ℂ)
    else if i.1 = 2 ∧ j.1 = 2 then
      ((Ωp ^ 4 / D : ℝ) : ℂ)
    else if 3 ≤ i.1 ∧ 3 ≤ j.1 then
      ((rfEntry Ω i * rfEntry Ω j * Ωp ^ 2 * (Ωp ^ 2 + Ωc ^ 2) / (S * D) : ℝ) : ℂ)
    else 0

/-- Entrywise unfolding of `steadyStateRho`. -/
theorem steadyStateRho_def {N : ℕ} (Ωp Ωc γ₂ : ℝ) (Ω : Fin N → ℝ) (i j : Fin (N + 3)) :
    steadyStateRho Ωp Ωc γ₂ Ω i j =
      let S : ℝ := ∑ n : Fin N, Ω n ^ 2
      let D : ℝ := steadyStateDenom Ωp Ωc γ₂ Ω
      if i.1 = 0 ∧ j.1 = 0 then
        ((((Ωp ^ 2 + γ₂ ^ 2) * S + Ωc ^ 2 * Ωp ^ 2) / D : ℝ) : ℂ)
      else if i.1 = 0 ∧ j.1 = 1 then
        Complex.I * ((γ₂ * Ωp * S / D : ℝ) : ℂ)
      else if i.1 = 1 ∧ j.1 = 0 then
        -Complex.I * ((γ₂ * Ωp * S / D : ℝ) : ℂ)
      else if (i.1 = 0 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 0) then
        ((-(Ωc * Ωp ^ 3 / D) : ℝ) : ℂ)
      else if i.1 = 0 ∧ 3 ≤ j.1 then
        -Complex.I * ((γ₂ * rfEntry Ω j * Ωc * Ωp / D : ℝ) : ℂ)
      else if 3 ≤ i.1 ∧ j.1 = 0 then
        Complex.I * ((γ₂ * rfEntry Ω i * Ωc * Ωp / D : ℝ) : ℂ)
      else if i.1 = 1 ∧ j.1 = 1 then
        ((Ωp ^ 2 * S / D : ℝ) : ℂ)
      else if i.1 = 1 ∧ 3 ≤ j.1 then
        ((-(rfEntry Ω j * Ωc * Ωp ^ 2 / D) : ℝ) : ℂ)
      else if 3 ≤ i.1 ∧ j.1 = 1 then
        ((-(rfEntry Ω i * Ωc * Ωp ^ 2 / D) : ℝ) : ℂ)
      else if i.1 = 2 ∧ j.1 = 2 then
        ((Ωp ^ 4 / D : ℝ) : ℂ)
      else if 3 ≤ i.1 ∧ 3 ≤ j.1 then
        ((rfEntry Ω i * rfEntry Ω j * Ωp ^ 2 * (Ωp ^ 2 + Ωc ^ 2) / (S * D) : ℝ) : ℂ)
      else 0 := by rfl

@[simp] theorem steadyStateRho_zero_zero {N : ℕ} (Ωp Ωc γ₂ : ℝ) (Ω : Fin N → ℝ) :
    steadyStateRho Ωp Ωc γ₂ Ω 0 0 =
      ((((Ωp ^ 2 + γ₂ ^ 2) * (∑ n : Fin N, Ω n ^ 2) + Ωc ^ 2 * Ωp ^ 2) /
        steadyStateDenom Ωp Ωc γ₂ Ω : ℝ) : ℂ) := by simp [steadyStateRho_def]

@[simp] theorem steadyStateRho_zero_one {N : ℕ} (Ωp Ωc γ₂ : ℝ) (Ω : Fin N → ℝ) :
    steadyStateRho Ωp Ωc γ₂ Ω 0 1 =
      Complex.I * ((γ₂ * Ωp * (∑ n : Fin N, Ω n ^ 2) /
        steadyStateDenom Ωp Ωc γ₂ Ω : ℝ) : ℂ) := by simp [steadyStateRho_def]

@[simp] theorem steadyStateRho_one_zero {N : ℕ} (Ωp Ωc γ₂ : ℝ) (Ω : Fin N → ℝ) :
    steadyStateRho Ωp Ωc γ₂ Ω 1 0 =
      -Complex.I * ((γ₂ * Ωp * (∑ n : Fin N, Ω n ^ 2) /
        steadyStateDenom Ωp Ωc γ₂ Ω : ℝ) : ℂ) := by simp [steadyStateRho_def]

@[simp] theorem steadyStateRho_zero_two {N : ℕ} (Ωp Ωc γ₂ : ℝ) (Ω : Fin N → ℝ) :
    steadyStateRho Ωp Ωc γ₂ Ω 0 2 =
      ((-(Ωc * Ωp ^ 3 / steadyStateDenom Ωp Ωc γ₂ Ω) : ℝ) : ℂ) := by simp [steadyStateRho_def]

@[simp] theorem steadyStateRho_two_zero {N : ℕ} (Ωp Ωc γ₂ : ℝ) (Ω : Fin N → ℝ) :
    steadyStateRho Ωp Ωc γ₂ Ω 2 0 =
      ((-(Ωc * Ωp ^ 3 / steadyStateDenom Ωp Ωc γ₂ Ω) : ℝ) : ℂ) := by simp [steadyStateRho_def]

@[simp] theorem steadyStateRho_zero_rf {N : ℕ} (Ωp Ωc γ₂ : ℝ) (Ω : Fin N → ℝ) (n : Fin N) :
    steadyStateRho Ωp Ωc γ₂ Ω 0 (rfLevelIndex n) =
      -Complex.I * ((γ₂ * Ω n * Ωc * Ωp / steadyStateDenom Ωp Ωc γ₂ Ω : ℝ) : ℂ) := by
  simp [steadyStateRho_def]

@[simp] theorem steadyStateRho_rf_zero {N : ℕ} (Ωp Ωc γ₂ : ℝ) (Ω : Fin N → ℝ) (n : Fin N) :
    steadyStateRho Ωp Ωc γ₂ Ω (rfLevelIndex n) 0 =
      Complex.I * ((γ₂ * Ω n * Ωc * Ωp / steadyStateDenom Ωp Ωc γ₂ Ω : ℝ) : ℂ) := by
  simp [steadyStateRho_def]

@[simp] theorem steadyStateRho_one_one {N : ℕ} (Ωp Ωc γ₂ : ℝ) (Ω : Fin N → ℝ) :
    steadyStateRho Ωp Ωc γ₂ Ω 1 1 =
      ((Ωp ^ 2 * (∑ n : Fin N, Ω n ^ 2) / steadyStateDenom Ωp Ωc γ₂ Ω : ℝ) : ℂ) := by
  simp [steadyStateRho_def]

@[simp] theorem steadyStateRho_one_two {N : ℕ} (Ωp Ωc γ₂ : ℝ) (Ω : Fin N → ℝ) :
    steadyStateRho Ωp Ωc γ₂ Ω 1 2 = 0 := by simp [steadyStateRho_def]

@[simp] theorem steadyStateRho_two_one {N : ℕ} (Ωp Ωc γ₂ : ℝ) (Ω : Fin N → ℝ) :
    steadyStateRho Ωp Ωc γ₂ Ω 2 1 = 0 := by simp [steadyStateRho_def]

@[simp] theorem steadyStateRho_one_rf {N : ℕ} (Ωp Ωc γ₂ : ℝ) (Ω : Fin N → ℝ) (n : Fin N) :
    steadyStateRho Ωp Ωc γ₂ Ω 1 (rfLevelIndex n) =
      ((-(Ω n * Ωc * Ωp ^ 2 / steadyStateDenom Ωp Ωc γ₂ Ω) : ℝ) : ℂ) := by
  simp [steadyStateRho_def]

@[simp] theorem steadyStateRho_rf_one {N : ℕ} (Ωp Ωc γ₂ : ℝ) (Ω : Fin N → ℝ) (n : Fin N) :
    steadyStateRho Ωp Ωc γ₂ Ω (rfLevelIndex n) 1 =
      ((-(Ω n * Ωc * Ωp ^ 2 / steadyStateDenom Ωp Ωc γ₂ Ω) : ℝ) : ℂ) := by
  simp [steadyStateRho_def]

@[simp] theorem steadyStateRho_two_two {N : ℕ} (Ωp Ωc γ₂ : ℝ) (Ω : Fin N → ℝ) :
    steadyStateRho Ωp Ωc γ₂ Ω 2 2 =
      ((Ωp ^ 4 / steadyStateDenom Ωp Ωc γ₂ Ω : ℝ) : ℂ) := by simp [steadyStateRho_def]

@[simp] theorem steadyStateRho_two_rf {N : ℕ} (Ωp Ωc γ₂ : ℝ) (Ω : Fin N → ℝ) (n : Fin N) :
    steadyStateRho Ωp Ωc γ₂ Ω 2 (rfLevelIndex n) = 0 := by simp [steadyStateRho_def]

@[simp] theorem steadyStateRho_rf_two {N : ℕ} (Ωp Ωc γ₂ : ℝ) (Ω : Fin N → ℝ) (n : Fin N) :
    steadyStateRho Ωp Ωc γ₂ Ω (rfLevelIndex n) 2 = 0 := by simp [steadyStateRho_def]

@[simp] theorem steadyStateRho_rf_rf {N : ℕ} (Ωp Ωc γ₂ : ℝ) (Ω : Fin N → ℝ) (m n : Fin N) :
    steadyStateRho Ωp Ωc γ₂ Ω (rfLevelIndex m) (rfLevelIndex n) =
      ((Ω m * Ω n * Ωp ^ 2 * (Ωp ^ 2 + Ωc ^ 2) /
        ((∑ k : Fin N, Ω k ^ 2) * steadyStateDenom Ωp Ωc γ₂ Ω) : ℝ) : ℂ) := by
  simp [steadyStateRho_def]

/-- Column entry formula for `steadyStateRho Ωp Ωc γ₂ Ω` at any radio-frequency Rydberg column
`rfLevelIndex n`. -/
theorem steadyStateRho_col_rf {N : ℕ} (Ωp Ωc γ₂ : ℝ) (Ω : Fin N → ℝ)
    (i : Fin (N + 3)) (n : Fin N) :
    let S : ℝ := ∑ m : Fin N, Ω m ^ 2
    let D : ℝ := steadyStateDenom Ωp Ωc γ₂ Ω
    steadyStateRho Ωp Ωc γ₂ Ω i (rfLevelIndex n) =
      if i.1 = 0 then -Complex.I * ((γ₂ * Ω n * Ωc * Ωp / D : ℝ) : ℂ)
      else if i.1 = 1 then ((-(Ω n * Ωc * Ωp ^ 2 / D) : ℝ) : ℂ)
      else if i.1 = 2 then 0
      else if 3 ≤ i.1 then
        ((rfEntry Ω i * Ω n * Ωp ^ 2 * (Ωp ^ 2 + Ωc ^ 2) / (S * D) : ℝ) : ℂ)
      else 0 := by
  induction i using fin_add_three_rec <;> simp

/-- Hermiticity of the closed-form steady-state matrix `steadyStateRho Ωp Ωc γ₂ Ω`. -/
theorem steadyStateRho_isHermitian {N : ℕ} (Ωp Ωc γ₂ : ℝ) (Ω : Fin N → ℝ) :
    (steadyStateRho Ωp Ωc γ₂ Ω).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply]
  induction i using fin_add_three_rec <;> induction j using fin_add_three_rec <;>
    simp [mul_comm]

/-- Unit trace `tr(steadyStateRho Ωp Ωc γ₂ Ω) = 1` whenever `0 < Ωp` and `∑ n, Ω n ^ 2 ≠ 0`. -/
theorem steadyStateRho_trace_eq_one {N : ℕ} {Ωp : ℝ} (hΩp : 0 < Ωp) (Ωc γ₂ : ℝ)
    {Ω : Fin N → ℝ} (hΩ : ∑ n : Fin N, Ω n ^ 2 ≠ 0) :
    Matrix.trace (steadyStateRho Ωp Ωc γ₂ Ω) = 1 := by
  simp only [Matrix.trace, Matrix.diag]
  rw [sum_fin_add_three]
  set S : ℝ := ∑ n : Fin N, Ω n ^ 2
  set D : ℝ := steadyStateDenom Ωp Ωc γ₂ Ω
  have hD_pos : 0 < D := steadyStateDenom_pos hΩp Ωc γ₂ Ω
  have hS_ne : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΩ
  have hD_ne : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD_pos.ne'
  have hrf : ∑ x : Fin N, steadyStateRho Ωp Ωc γ₂ Ω (rfLevelIndex x) (rfLevelIndex x) =
      ((S * Ωp ^ 2 * (Ωp ^ 2 + Ωc ^ 2) / (S * D) : ℝ) : ℂ) := by
    have hterm : ∀ x : Fin N, steadyStateRho Ωp Ωc γ₂ Ω (rfLevelIndex x) (rfLevelIndex x) =
        ((Ω x ^ 2 * (Ωp ^ 2 * (Ωp ^ 2 + Ωc ^ 2) / (S * D)) : ℝ) : ℂ) := fun x ↦ by
      rw [steadyStateRho_rf_rf]
      congr 1
      change Ω x * Ω x * Ωp ^ 2 * (Ωp ^ 2 + Ωc ^ 2) / (S * D) = _
      ring
    simp_rw [hterm, ← Complex.ofReal_sum, ← Finset.sum_mul]
    congr 1
    change S * (Ωp ^ 2 * (Ωp ^ 2 + Ωc ^ 2) / (S * D)) = _
    ring
  rw [steadyStateRho_zero_zero, steadyStateRho_one_one, steadyStateRho_two_two, hrf]
  change ((((Ωp ^ 2 + γ₂ ^ 2) * S + Ωc ^ 2 * Ωp ^ 2) / D : ℝ) : ℂ) +
      ((Ωp ^ 2 * S / D : ℝ) : ℂ) + ((Ωp ^ 4 / D : ℝ) : ℂ) +
      ((S * Ωp ^ 2 * (Ωp ^ 2 + Ωc ^ 2) / (S * D) : ℝ) : ℂ) = 1
  push_cast
  field_simp [hS_ne, hD_ne]
  dsimp only [D]
  rw [steadyStateDenom_def, show (∑ n : Fin N, Ω n ^ 2) = S from rfl]
  push_cast
  ring

/-- Positive semidefiniteness of `steadyStateRho Ωp Ωc γ₂ Ω` for `0 < Ωp` via an explicit rank-4
outer-product decomposition `∑ k ∈ {1, 2, 3, 4}, uₖ uₖᴴ`. -/
theorem steadyStateRho_posSemidef {N : ℕ} {Ωp : ℝ} (hΩp : 0 < Ωp) (Ωc γ₂ : ℝ) (Ω : Fin N → ℝ) :
    (steadyStateRho Ωp Ωc γ₂ Ω).PosSemidef := by
  set S : ℝ := ∑ n : Fin N, Ω n ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun n _ ↦ sq_nonneg (Ω n)
  have hD_pos : 0 < steadyStateDenom Ωp Ωc γ₂ Ω := steadyStateDenom_pos hΩp Ωc γ₂ Ω
  have hD_ne : steadyStateDenom Ωp Ωc γ₂ Ω ≠ 0 := hD_pos.ne'
  set sD : ℝ := Real.sqrt (steadyStateDenom Ωp Ωc γ₂ Ω)
  have hsD_pos : 0 < sD := Real.sqrt_pos.mpr hD_pos
  have hsD_sq : sD * sD = steadyStateDenom Ωp Ωc γ₂ Ω := Real.mul_self_sqrt hD_pos.le
  have hsS_sq : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS_nn
  let v₁ : Fin (N + 3) → ℝ := fun i ↦
    if i.1 = 0 then Ωc * Ωp / sD
    else if i.1 = 2 then -(Ωp ^ 2 / sD)
    else 0
  let v₂r : Fin (N + 3) → ℝ := fun i ↦
    if i.1 = 1 then Ωp * Real.sqrt S / sD
    else if 3 ≤ i.1 then -(rfEntry Ω i * Ωc * Ωp / (Real.sqrt S * sD))
    else 0
  let u₁ : Fin (N + 3) → ℂ := fun i ↦ (v₁ i : ℂ)
  let u₂ : Fin (N + 3) → ℂ := fun i ↦
    if i.1 = 0 then Complex.I * ((γ₂ * Real.sqrt S / sD : ℝ) : ℂ) else (v₂r i : ℂ)
  let u₃ : Fin (N + 3) → ℂ := fun i ↦
    (((if i.1 = 0 then Ωp * Real.sqrt S / sD else 0 : ℝ)) : ℂ)
  let u₄ : Fin (N + 3) → ℂ := fun i ↦
    (((if 3 ≤ i.1 then rfEntry Ω i * Ωp ^ 2 / (Real.sqrt S * sD) else 0 : ℝ)) : ℂ)
  have hdecomp : steadyStateRho Ωp Ωc γ₂ Ω =
      Matrix.vecMulVec u₁ (star u₁) + Matrix.vecMulVec u₂ (star u₂) +
        Matrix.vecMulVec u₃ (star u₃) + Matrix.vecMulVec u₄ (star u₄) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    have hD_eq : steadyStateDenom Ωp Ωc γ₂ Ω = sD * sD := hsD_sq.symm
    by_cases hS0 : S = 0
    · have hΩ0 : ∀ n : Fin N, Ω n = 0 := fun n ↦
        sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ sq_nonneg (Ω m)).mp
          hS0 n (Finset.mem_univ n))
      induction i using fin_add_three_rec <;> induction j using fin_add_three_rec
      all_goals
        simp only [steadyStateRho_zero_zero, steadyStateRho_zero_one, steadyStateRho_one_zero,
          steadyStateRho_zero_two, steadyStateRho_two_zero, steadyStateRho_zero_rf,
          steadyStateRho_rf_zero, steadyStateRho_one_one, steadyStateRho_one_two,
          steadyStateRho_two_one, steadyStateRho_one_rf, steadyStateRho_rf_one,
          steadyStateRho_two_two, steadyStateRho_two_rf, steadyStateRho_rf_two,
          steadyStateRho_rf_rf, u₁, u₂, u₃, u₄, v₁, v₂r, Fin.val_zero, Fin.val_one,
          fin_val_two_add_three, rfLevelIndex_val, rfEntry_rf, hS0, hΩ0, Real.sqrt_zero]
        first
        | (norm_num [Complex.star_def, hD_eq]; done)
        | (norm_num [Complex.star_def, hD_eq]; ring)
    · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
      have hsS_pos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS_pos
      have hS_eq : S = Real.sqrt S * Real.sqrt S := hsS_sq.symm
      have hsS_c : (Real.sqrt S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsS_pos.ne'
      have hsD_c : (sD : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsD_pos.ne'
      induction i using fin_add_three_rec <;> induction j using fin_add_three_rec
      all_goals
        simp only [steadyStateRho_zero_zero, steadyStateRho_zero_one, steadyStateRho_one_zero,
          steadyStateRho_zero_two, steadyStateRho_two_zero, steadyStateRho_zero_rf,
          steadyStateRho_rf_zero, steadyStateRho_one_one, steadyStateRho_one_two,
          steadyStateRho_two_one, steadyStateRho_one_rf, steadyStateRho_rf_one,
          steadyStateRho_two_two, steadyStateRho_two_rf, steadyStateRho_rf_two,
          steadyStateRho_rf_rf, u₁, u₂, u₃, u₄, v₁, v₂r, Fin.val_zero, Fin.val_one,
          fin_val_two_add_three, rfLevelIndex_val, rfEntry_rf]
        (try rw [show (∑ n : Fin N, Ω n ^ 2) = S from rfl])
        (try rw [hD_eq])
        rw [hS_eq]
        first
        | (norm_num [Complex.star_def]; done)
        | (norm_num [Complex.star_def]; field_simp [hsS_c, hsD_c]; done)
        | (norm_num [Complex.star_def]; field_simp [hsS_c, hsD_c];
           first | (ring; done) | (ring_nf; simp only [Complex.I_sq]; ring))
  rw [hdecomp]
  exact (((Matrix.posSemidef_vecMulVec_self_star u₁).add
    (Matrix.posSemidef_vecMulVec_self_star u₂)).add
    (Matrix.posSemidef_vecMulVec_self_star u₃)).add
    (Matrix.posSemidef_vecMulVec_self_star u₄)

/-- Exact Lindblad stationarity: for `0 < ħ`, `0 < Ωp`, and any nonzero radio-frequency Rabi vector
`Ω : Fin N → ℝ` (`∑ n, Ω n ^ 2 ≠ 0`), `steadyStateRho Ωp Ωc γ₂ Ω` satisfies
`lindbladRHS ħ Ωp Ωc γ₂ Ω (steadyStateRho Ωp Ωc γ₂ Ω) = 0`. -/
theorem lindbladRHS_steadyStateRho_eq_zero {N : ℕ} {ħ Ωp : ℝ}
    (hħ : 0 < ħ) (hΩp : 0 < Ωp) (Ωc γ₂ : ℝ) {Ω : Fin N → ℝ}
    (hΩ : ∑ n : Fin N, Ω n ^ 2 ≠ 0) :
    lindbladRHS ħ Ωp Ωc γ₂ Ω (steadyStateRho Ωp Ωc γ₂ Ω) = 0 := by
  ext i j
  simp only [Matrix.zero_apply, lindbladRHS_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    commutator_hamiltonian_apply, lindbladRelaxation_def]
  have hħ_ne : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ.ne'
  set S : ℝ := ∑ n : Fin N, Ω n ^ 2
  set D : ℝ := steadyStateDenom Ωp Ωc γ₂ Ω
  have hD : (D : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (steadyStateDenom_pos hΩp Ωc γ₂ Ω).ne'
  have hS : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΩ
  have hD_def : (D : ℂ) =
      ((γ₂ : ℂ) ^ 2 + 2 * (Ωp : ℂ) ^ 2) * (S : ℂ) +
        2 * (Ωp : ℂ) ^ 2 * ((Ωc : ℂ) ^ 2 + (Ωp : ℂ) ^ 2) := by
    dsimp only [D]
    rw [steadyStateDenom_def, show (∑ n : Fin N, Ω n ^ 2) = S from rfl]
    push_cast; rfl
  have hpref : (Complex.I / (ħ : ℂ)) * ((ħ / 2 : ℝ) : ℂ) = Complex.I / 2 := by
    push_cast; field_simp [hħ_ne]
  rw [← mul_assoc, hpref]
  have hsum_0r : ∀ k : Fin (N + 3),
      ∑ n : Fin N, steadyStateRho Ωp Ωc γ₂ Ω k (rfLevelIndex n) * (Ω n : ℂ) =
      if k.1 = 0 then -Complex.I * ((γ₂ * Ωc * Ωp * S / D : ℝ) : ℂ)
      else if k.1 = 1 then ((-(Ωc * Ωp ^ 2 * S / D) : ℝ) : ℂ)
      else if k.1 = 2 then 0
      else if 3 ≤ k.1 then ((rfEntry Ω k * Ωp ^ 2 * (Ωp ^ 2 + Ωc ^ 2) / D : ℝ) : ℂ)
      else 0 := by
    intro k
    have hterm : ∀ n : Fin N, steadyStateRho Ωp Ωc γ₂ Ω k (rfLevelIndex n) * (Ω n : ℂ) =
        ((Ω n ^ 2 : ℝ) : ℂ) *
          (if k.1 = 0 then -Complex.I * ((γ₂ * Ωc * Ωp / D : ℝ) : ℂ)
           else if k.1 = 1 then ((-(Ωc * Ωp ^ 2 / D) : ℝ) : ℂ)
           else if k.1 = 2 then 0
           else if 3 ≤ k.1 then ((rfEntry Ω k * Ωp ^ 2 * (Ωp ^ 2 + Ωc ^ 2) / (S * D) : ℝ) : ℂ)
           else 0) := by
      intro n
      induction k using fin_add_three_rec
      all_goals
        simp only [steadyStateRho_zero_rf, steadyStateRho_one_rf, steadyStateRho_two_rf,
          steadyStateRho_rf_rf, Fin.val_zero, Fin.val_one, fin_val_two_add_three, rfLevelIndex_val,
          rfEntry_rf]
        (try rw [show (∑ k : Fin N, Ω k ^ 2) = S from rfl])
        (try rw [show steadyStateDenom Ωp Ωc γ₂ Ω = D from rfl])
        first | (norm_num; done) | (norm_num; ring)
    rw [Finset.sum_congr rfl (fun n _ ↦ hterm n), ← Finset.sum_mul, ← Complex.ofReal_sum]
    change (S : ℂ) * _ = _
    induction k using fin_add_three_rec
    · simp only [Fin.val_zero, ↓reduceIte]; push_cast; ring
    · simp only [Fin.val_one, one_ne_zero, ↓reduceIte]; push_cast; ring
    · simp only [fin_val_two_add_three]; norm_num
    · simp only [rfLevelIndex_val, rfEntry_rf]
      have h0 : ∀ m : Fin N, m.1 + 3 ≠ 0 := fun _ ↦ by omega
      have h1 : ∀ m : Fin N, m.1 + 3 ≠ 1 := fun _ ↦ by omega
      have h2 : ∀ m : Fin N, m.1 + 3 ≠ 2 := fun _ ↦ by omega
      have h3 : ∀ m : Fin N, 3 ≤ m.1 + 3 := fun _ ↦ by omega
      simp only [h0, h1, h2, h3, ↓reduceIte]
      push_cast
      field_simp [hS]
  have hsum_r0 : ∑ n : Fin N, (Ω n : ℂ) * steadyStateRho Ωp Ωc γ₂ Ω (rfLevelIndex n) j =
      if j.1 = 0 then Complex.I * ((γ₂ * Ωc * Ωp * S / D : ℝ) : ℂ)
      else if j.1 = 1 then ((-(Ωc * Ωp ^ 2 * S / D) : ℝ) : ℂ)
      else if j.1 = 2 then 0
      else if 3 ≤ j.1 then ((rfEntry Ω j * Ωp ^ 2 * (Ωp ^ 2 + Ωc ^ 2) / D : ℝ) : ℂ)
      else 0 := by
    have hconj := (steadyStateRho_isHermitian Ωp Ωc γ₂ Ω).eq
    have htr : ∀ n : Fin N, (Ω n : ℂ) * steadyStateRho Ωp Ωc γ₂ Ω (rfLevelIndex n) j =
        star (steadyStateRho Ωp Ωc γ₂ Ω j (rfLevelIndex n) * (Ω n : ℂ)) := by
      intro n
      have hij : steadyStateRho Ωp Ωc γ₂ Ω (rfLevelIndex n) j =
          star (steadyStateRho Ωp Ωc γ₂ Ω j (rfLevelIndex n)) := by
        simpa only [Matrix.conjTranspose_apply] using
          (congrArg (fun M ↦ M (rfLevelIndex n) j) hconj).symm
      rw [hij, star_mul]
      simp
    rw [Finset.sum_congr rfl (fun n _ ↦ htr n), ← star_sum, hsum_0r j]
    induction j using fin_add_three_rec <;> simp
  rw [hsum_0r i, hsum_r0]
  induction i using fin_add_three_rec <;> induction j using fin_add_three_rec
  all_goals
    simp only [steadyStateRho_zero_zero, steadyStateRho_zero_one, steadyStateRho_one_zero,
      steadyStateRho_zero_two, steadyStateRho_two_zero, steadyStateRho_zero_rf,
      steadyStateRho_rf_zero, steadyStateRho_one_one, steadyStateRho_one_two,
      steadyStateRho_two_one, steadyStateRho_one_rf, steadyStateRho_rf_one,
      steadyStateRho_two_two, steadyStateRho_two_rf, steadyStateRho_rf_two,
      steadyStateRho_rf_rf, Fin.val_zero, Fin.val_one, fin_val_two_add_three, rfLevelIndex_val,
      rfEntry_rf]
    (try simp only [show ∀ m : Fin N, ¬(m.1 + 3 = 0) from fun _ ↦ by omega,
      show ∀ m : Fin N, ¬(m.1 + 3 = 1) from fun _ ↦ by omega,
      show ∀ m : Fin N, ¬(m.1 + 3 = 2) from fun _ ↦ by omega,
      show ∀ m : Fin N, 3 ≤ m.1 + 3 from fun _ ↦ by omega])
    rw [show (∑ n : Fin N, Ω n ^ 2) = S from rfl,
      show steadyStateDenom Ωp Ωc γ₂ Ω = D from rfl]
    first
    | (norm_num; done)
    | (norm_num; field_simp [hD, hS]; rw [hD_def];
       first | (ring; done) | (ring_nf; simp only [Complex.I_sq]; ring))

/-! ### Probe Coherence, Single-Band Recovery, Appendix A Entries, and Zero-RF EIT State -/

/-- Closed-form multi-band probe coherence: for `0 < Ωp` and `0 < γ₂`, the `(0, 1)` entry of
`steadyStateRho Ωp Ωc γ₂ Ω` equals
`I * (rho0 Ωp γ₂ * (∑ n, Ω n ^ 2) / ((∑ n, Ω n ^ 2) + saturationGamma Ωp Ωc γ₂ ^ 2))`. -/
theorem steadyState_coherence {N : ℕ} {Ωp γ₂ : ℝ}
    (hΩp : 0 < Ωp) (hγ₂ : 0 < γ₂) (Ωc : ℝ) (Ω : Fin N → ℝ) :
    steadyStateRho Ωp Ωc γ₂ Ω 0 1 =
      Complex.I * ((rho0 Ωp γ₂ * (∑ n : Fin N, Ω n ^ 2) /
        ((∑ n : Fin N, Ω n ^ 2) + saturationGamma Ωp Ωc γ₂ ^ 2) : ℝ) : ℂ) := by
  rw [steadyStateRho_zero_one]
  congr 2
  rw [rho0_def, saturationGamma_sq hΩp hγ₂, steadyStateDenom_def]
  have hDen1 : γ₂ ^ 2 + 2 * Ωp ^ 2 ≠ 0 := by positivity
  have hDen2 : (γ₂ ^ 2 + 2 * Ωp ^ 2) * (∑ n : Fin N, Ω n ^ 2) +
      2 * Ωp ^ 2 * (Ωc ^ 2 + Ωp ^ 2) ≠ 0 :=
    (steadyStateDenom_pos hΩp Ωc γ₂ Ω).ne'
  have hS_nn : 0 ≤ ∑ n : Fin N, Ω n ^ 2 := Finset.sum_nonneg fun n _ ↦ sq_nonneg (Ω n)
  have hDen3 : (∑ n : Fin N, Ω n ^ 2) +
      2 * Ωp ^ 2 * (Ωc ^ 2 + Ωp ^ 2) / (γ₂ ^ 2 + 2 * Ωp ^ 2) ≠ 0 := by
    positivity
  field_simp [hDen1, hDen2, hDen3]

/-- Imaginary part of the `(0, 1)` probe coherence entry of `steadyStateRho Ωp Ωc γ₂ Ω`. -/
theorem im_steadyStateRho_zero_one {N : ℕ} {Ωp γ₂ : ℝ}
    (hΩp : 0 < Ωp) (hγ₂ : 0 < γ₂) (Ωc : ℝ) (Ω : Fin N → ℝ) :
    (steadyStateRho Ωp Ωc γ₂ Ω 0 1).im =
      rho0 Ωp γ₂ * (∑ n : Fin N, Ω n ^ 2) /
        ((∑ n : Fin N, Ω n ^ 2) + saturationGamma Ωp Ωc γ₂ ^ 2) := by
  rw [steadyState_coherence hΩp hγ₂ Ωc Ω, Complex.I_mul_im, Complex.ofReal_re]

/-- Dual-band (`N = 2`) steady-state probe coherence
`I * (rho0 Ωp γ₂ * (Ω 0 ^ 2 + Ω 1 ^ 2) / (Ω 0 ^ 2 + Ω 1 ^ 2 + saturationGamma Ωp Ωc γ₂ ^ 2))`. -/
theorem steadyState_dual_coherence {Ωp γ₂ : ℝ}
    (hΩp : 0 < Ωp) (hγ₂ : 0 < γ₂) (Ωc : ℝ) (Ω : Fin 2 → ℝ) :
    steadyStateRho Ωp Ωc γ₂ Ω 0 1 =
      Complex.I * ((rho0 Ωp γ₂ * (Ω 0 ^ 2 + Ω 1 ^ 2) /
        (Ω 0 ^ 2 + Ω 1 ^ 2 + saturationGamma Ωp Ωc γ₂ ^ 2) : ℝ) : ℂ) := by
  have hS : (∑ n : Fin 2, Ω n ^ 2) = Ω 0 ^ 2 + Ω 1 ^ 2 := Fin.sum_univ_two _
  simpa only [hS] using steadyState_coherence hΩp hγ₂ Ωc Ω

/-- Single-band (`N = 1`) steady-state probe coherence
`I * (rho0 Ωp γ₂ * Ω 0 ^ 2 / (Ω 0 ^ 2 + saturationGamma Ωp Ωc γ₂ ^ 2))`. -/
theorem steadyState_singleBand_coherence {Ωp γ₂ : ℝ}
    (hΩp : 0 < Ωp) (hγ₂ : 0 < γ₂) (Ωc : ℝ) (Ω : Fin 1 → ℝ) :
    steadyStateRho Ωp Ωc γ₂ Ω 0 1 =
      Complex.I * ((rho0 Ωp γ₂ * Ω 0 ^ 2 /
        (Ω 0 ^ 2 + saturationGamma Ωp Ωc γ₂ ^ 2) : ℝ) : ℂ) := by
  have hS : (∑ n : Fin 1, Ω n ^ 2) = Ω 0 ^ 2 := Fin.sum_univ_one _
  simpa only [hS] using steadyState_coherence hΩp hγ₂ Ωc Ω

/-- Setting the second band Rabi frequency `Ω 1 = 0` in the dual-band (`N = 2`) steady state
recovers the single-band probe coherence formula. -/
theorem steadyState_dual_zero_second_band {Ωp γ₂ : ℝ}
    (hΩp : 0 < Ωp) (hγ₂ : 0 < γ₂) (Ωc : ℝ) {Ω : Fin 2 → ℝ} (hΩ1 : Ω 1 = 0) :
    steadyStateRho Ωp Ωc γ₂ Ω 0 1 =
      Complex.I * ((rho0 Ωp γ₂ * Ω 0 ^ 2 /
        (Ω 0 ^ 2 + saturationGamma Ωp Ωc γ₂ ^ 2) : ℝ) : ℂ) := by
  rw [steadyState_dual_coherence hΩp hγ₂ Ωc Ω, hΩ1]
  simp

/-- Setting only a single band's Rabi frequency `Ω n₀` nonzero (`Ω n = 0` for all `n ≠ n₀`) in the
general `N`-band steady state recovers the single-band probe coherence formula. -/
theorem steadyState_singleActiveBand_coherence {N : ℕ} {Ωp γ₂ : ℝ}
    (hΩp : 0 < Ωp) (hγ₂ : 0 < γ₂) (Ωc : ℝ) {Ω : Fin N → ℝ} {n₀ : Fin N}
    (hΩ : ∀ n : Fin N, n ≠ n₀ → Ω n = 0) :
    steadyStateRho Ωp Ωc γ₂ Ω 0 1 =
      Complex.I * ((rho0 Ωp γ₂ * Ω n₀ ^ 2 /
        (Ω n₀ ^ 2 + saturationGamma Ωp Ωc γ₂ ^ 2) : ℝ) : ℂ) := by
  have hS : (∑ n : Fin N, Ω n ^ 2) = Ω n₀ ^ 2 := by
    refine Finset.sum_eq_single n₀ ?_ ?_
    · intro n _ hn
      simp [hΩ n hn]
    · intro hn₀
      exact absurd (Finset.mem_univ n₀) hn₀
  simpa only [hS] using steadyState_coherence hΩp hγ₂ Ωc Ω

/-- Closed-form general `N`-band Appendix A density-matrix entries and Hermitian symmetry of
`steadyStateRho Ωp Ωc γ₂ Ω` for `0 < Ωp` and `∑ m, Ω m ^ 2 ≠ 0`. -/
theorem steadyState_appendixA_entries {N : ℕ} {Ωp : ℝ} (hΩp : 0 < Ωp) (Ωc γ₂ : ℝ)
    {Ω : Fin N → ℝ} (hΩ : ∑ m : Fin N, Ω m ^ 2 ≠ 0) :
    let S : ℝ := ∑ m : Fin N, Ω m ^ 2
    let D : ℝ := steadyStateDenom Ωp Ωc γ₂ Ω
    let ρ := steadyStateRho Ωp Ωc γ₂ Ω
    0 < D ∧ S * D ≠ 0 ∧
    ρ 0 0 = ((((Ωp ^ 2 + γ₂ ^ 2) * S + Ωc ^ 2 * Ωp ^ 2) / D : ℝ) : ℂ) ∧
    ρ 0 1 = Complex.I * ((γ₂ * Ωp * S / D : ℝ) : ℂ) ∧
    ρ 0 2 = ((-(Ωc * Ωp ^ 3 / D) : ℝ) : ℂ) ∧
    ρ 1 1 = ((Ωp ^ 2 * S / D : ℝ) : ℂ) ∧
    ρ 1 2 = 0 ∧
    ρ 2 2 = ((Ωp ^ 4 / D : ℝ) : ℂ) ∧
    (∀ n : Fin N,
      ρ 0 (rfLevelIndex n) = -Complex.I * ((γ₂ * Ω n * Ωc * Ωp / D : ℝ) : ℂ) ∧
      ρ 1 (rfLevelIndex n) = ((-(Ω n * Ωc * Ωp ^ 2 / D) : ℝ) : ℂ) ∧
      ρ 2 (rfLevelIndex n) = 0) ∧
    (∀ n n' : Fin N,
      ρ (rfLevelIndex n) (rfLevelIndex n') =
        ((Ω n * Ω n' * Ωp ^ 2 * (Ωp ^ 2 + Ωc ^ 2) / (S * D) : ℝ) : ℂ)) ∧
    (∀ i j : Fin (N + 3), ρ i j = star (ρ j i)) := by
  intro S D ρ
  have hD_pos : 0 < D := steadyStateDenom_pos hΩp Ωc γ₂ Ω
  have hSD_ne : S * D ≠ 0 := mul_ne_zero hΩ hD_pos.ne'
  have hherm : ∀ i j : Fin (N + 3), ρ i j = star (ρ j i) := fun i j ↦ by
    simpa only [Matrix.conjTranspose_apply] using
      (congrArg (fun M ↦ M i j) (steadyStateRho_isHermitian Ωp Ωc γ₂ Ω).eq).symm
  refine ⟨hD_pos, hSD_ne, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hherm⟩
  · exact steadyStateRho_zero_zero Ωp Ωc γ₂ Ω
  · exact steadyStateRho_zero_one Ωp Ωc γ₂ Ω
  · exact steadyStateRho_zero_two Ωp Ωc γ₂ Ω
  · exact steadyStateRho_one_one Ωp Ωc γ₂ Ω
  · exact steadyStateRho_one_two Ωp Ωc γ₂ Ω
  · exact steadyStateRho_two_two Ωp Ωc γ₂ Ω
  · intro n
    exact ⟨steadyStateRho_zero_rf Ωp Ωc γ₂ Ω n,
      steadyStateRho_one_rf Ωp Ωc γ₂ Ω n,
      steadyStateRho_two_rf Ωp Ωc γ₂ Ω n⟩
  · intro n n'
    exact steadyStateRho_rf_rf Ωp Ωc γ₂ Ω n n'

/-- Closed-form upper-triangular entries and Hermitian lower-triangular symmetry of the `5 × 5`
dual-band (`N = 2`) steady-state density matrix for `0 < Ωp` and `Ω 0 ^ 2 + Ω 1 ^ 2 ≠ 0`. -/
theorem steadyState_dual_entries {Ωp : ℝ} (hΩp : 0 < Ωp) (Ωc γ₂ : ℝ)
    {Ω : Fin 2 → ℝ} (hΩ : Ω 0 ^ 2 + Ω 1 ^ 2 ≠ 0) :
    let S : ℝ := Ω 0 ^ 2 + Ω 1 ^ 2
    let D : ℝ := (γ₂ ^ 2 + 2 * Ωp ^ 2) * S + 2 * Ωp ^ 2 * (Ωc ^ 2 + Ωp ^ 2)
    let ρ := steadyStateRho Ωp Ωc γ₂ Ω
    0 < D ∧ S * D ≠ 0 ∧
    ρ 0 0 = ((((Ωp ^ 2 + γ₂ ^ 2) * S + Ωc ^ 2 * Ωp ^ 2) / D : ℝ) : ℂ) ∧
    ρ 0 1 = Complex.I * ((γ₂ * Ωp * S / D : ℝ) : ℂ) ∧
    ρ 0 2 = ((-(Ωc * Ωp ^ 3 / D) : ℝ) : ℂ) ∧
    ρ 0 3 = -Complex.I * ((γ₂ * Ω 0 * Ωc * Ωp / D : ℝ) : ℂ) ∧
    ρ 0 4 = -Complex.I * ((γ₂ * Ω 1 * Ωc * Ωp / D : ℝ) : ℂ) ∧
    ρ 1 1 = ((Ωp ^ 2 * S / D : ℝ) : ℂ) ∧
    ρ 1 2 = 0 ∧
    ρ 1 3 = ((-(Ω 0 * Ωc * Ωp ^ 2 / D) : ℝ) : ℂ) ∧
    ρ 1 4 = ((-(Ω 1 * Ωc * Ωp ^ 2 / D) : ℝ) : ℂ) ∧
    ρ 2 2 = ((Ωp ^ 4 / D : ℝ) : ℂ) ∧
    ρ 2 3 = 0 ∧
    ρ 2 4 = 0 ∧
    ρ 3 3 = ((Ω 0 ^ 2 * Ωp ^ 2 * (Ωp ^ 2 + Ωc ^ 2) / (S * D) : ℝ) : ℂ) ∧
    ρ 3 4 = ((Ω 0 * Ω 1 * Ωp ^ 2 * (Ωp ^ 2 + Ωc ^ 2) / (S * D) : ℝ) : ℂ) ∧
    ρ 4 4 = ((Ω 1 ^ 2 * Ωp ^ 2 * (Ωp ^ 2 + Ωc ^ 2) / (S * D) : ℝ) : ℂ) ∧
    (∀ m n : Fin 5, ρ m n = star (ρ n m)) := by
  have hS : (∑ n : Fin 2, Ω n ^ 2) = Ω 0 ^ 2 + Ω 1 ^ 2 := Fin.sum_univ_two _
  have hD_eq : steadyStateDenom Ωp Ωc γ₂ Ω =
      (γ₂ ^ 2 + 2 * Ωp ^ 2) * (Ω 0 ^ 2 + Ω 1 ^ 2) + 2 * Ωp ^ 2 * (Ωc ^ 2 + Ωp ^ 2) := by
    rw [steadyStateDenom_def, hS]
  have hD_pos : 0 < (γ₂ ^ 2 + 2 * Ωp ^ 2) * (Ω 0 ^ 2 + Ω 1 ^ 2) +
      2 * Ωp ^ 2 * (Ωc ^ 2 + Ωp ^ 2) := by
    rw [← hD_eq]
    exact steadyStateDenom_pos hΩp Ωc γ₂ Ω
  have hSD_ne : (Ω 0 ^ 2 + Ω 1 ^ 2) *
      ((γ₂ ^ 2 + 2 * Ωp ^ 2) * (Ω 0 ^ 2 + Ω 1 ^ 2) + 2 * Ωp ^ 2 * (Ωc ^ 2 + Ωp ^ 2)) ≠ 0 :=
    mul_ne_zero hΩ hD_pos.ne'
  have h3 : (3 : Fin 5) = rfLevelIndex 0 := by ext; simp
  have h4 : (4 : Fin 5) = rfLevelIndex 1 := by ext; simp
  have hherm : ∀ m n : Fin 5, steadyStateRho Ωp Ωc γ₂ Ω m n =
      star (steadyStateRho Ωp Ωc γ₂ Ω n m) := fun m n ↦ by
    simpa only [Matrix.conjTranspose_apply] using
      (congrArg (fun M ↦ M m n) (steadyStateRho_isHermitian Ωp Ωc γ₂ Ω).eq).symm
  refine ⟨hD_pos, hSD_ne, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hherm⟩ <;>
    simp [h3, h4, hD_eq, sq]

/-- Pure electromagnetically induced transparency dark-state density matrix `|ψ₀⟩⟨ψ₀|` at zero
radio-frequency drive (`Ω = 0`), supported on `|g₀⟩` and `|e₀⟩` with amplitudes proportional to
`Ωc` and `-Ωp`. -/
noncomputable def zeroRfSteadyStateRho (N : ℕ) (Ωp Ωc : ℝ) :
    Matrix (Fin (N + 3)) (Fin (N + 3)) ℂ :=
  let s : ℝ := Real.sqrt (Ωp ^ 2 + Ωc ^ 2)
  let ψ : Fin (N + 3) → ℂ := fun i ↦
    (((if i.1 = 0 then Ωc / s else if i.1 = 2 then -(Ωp / s) else 0 : ℝ)) : ℂ)
  Matrix.vecMulVec ψ (star ψ)

/-- Definitional unfolding of `zeroRfSteadyStateRho`. -/
theorem zeroRfSteadyStateRho_def (N : ℕ) (Ωp Ωc : ℝ) :
    zeroRfSteadyStateRho N Ωp Ωc =
      let s : ℝ := Real.sqrt (Ωp ^ 2 + Ωc ^ 2)
      let ψ : Fin (N + 3) → ℂ := fun i ↦
        (((if i.1 = 0 then Ωc / s else if i.1 = 2 then -(Ωp / s) else 0 : ℝ)) : ℂ)
      Matrix.vecMulVec ψ (star ψ) := by rfl

/-- At zero radio-frequency drive (`Ω = 0`), `zeroRfSteadyStateRho N Ωp Ωc` is a Hermitian,
positive-semidefinite, unit-trace steady state of `lindbladRHS ħ Ωp Ωc γ₂ 0` with vanishing probe
coherence `ρ 0 1 = 0`. -/
theorem zeroRfSteadyStateRho_isSteadyState {N : ℕ} {ħ Ωp Ωc : ℝ}
    (hħ : 0 < ħ) (hΩ : Ωp ^ 2 + Ωc ^ 2 ≠ 0) (γ₂ : ℝ) :
    let ρ := zeroRfSteadyStateRho N Ωp Ωc
    ρ.IsHermitian ∧ ρ.PosSemidef ∧ Matrix.trace ρ = 1 ∧
      lindbladRHS ħ Ωp Ωc γ₂ 0 ρ = 0 ∧ ρ 0 1 = 0 := by
  intro ρ
  have hpos : 0 < Ωp ^ 2 + Ωc ^ 2 :=
    lt_of_le_of_ne (add_nonneg (sq_nonneg Ωp) (sq_nonneg Ωc)) (Ne.symm hΩ)
  set s : ℝ := Real.sqrt (Ωp ^ 2 + Ωc ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
  have hs_sq : s * s = Ωp ^ 2 + Ωc ^ 2 := Real.mul_self_sqrt hpos.le
  have hpsd : ρ.PosSemidef := by
    dsimp only [ρ, zeroRfSteadyStateRho]
    exact Matrix.posSemidef_vecMulVec_self_star _
  refine ⟨hpsd.isHermitian, hpsd, ?_, ?_, ?_⟩
  · dsimp only [ρ, zeroRfSteadyStateRho]
    simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply,
      Complex.star_def, Complex.conj_ofReal]
    rw [sum_fin_add_three]
    have hrf0 : ∑ n : Fin N,
        (((if (rfLevelIndex n).1 = 0 then Ωc / s
           else if (rfLevelIndex n).1 = 2 then -(Ωp / s) else 0 : ℝ)) : ℂ) *
        (((if (rfLevelIndex n).1 = 0 then Ωc / s
           else if (rfLevelIndex n).1 = 2 then -(Ωp / s) else 0 : ℝ)) : ℂ) = 0 := by
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      simp
    rw [hrf0, add_zero]
    simp only [Fin.val_zero, Fin.val_one, fin_val_two_add_three]
    norm_num
    have hs_c : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    have hs_sq_c : (s : ℂ) * (s : ℂ) = ((Ωp ^ 2 + Ωc ^ 2 : ℝ) : ℂ) := by exact_mod_cast hs_sq
    field_simp [hs_c]
    calc (Ωc : ℂ) ^ 2 + (Ωp : ℂ) ^ 2
        = ((Ωp ^ 2 + Ωc ^ 2 : ℝ) : ℂ) := by push_cast; ring
      _ = (s : ℂ) * (s : ℂ) := hs_sq_c.symm
      _ = (s : ℂ) ^ 2 := (sq (s : ℂ)).symm
  · ext i j
    simp only [Matrix.zero_apply, lindbladRHS_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      commutator_hamiltonian_apply, lindbladRelaxation_def, Pi.zero_apply, Complex.ofReal_zero,
      mul_zero, Finset.sum_const_zero]
    have hħ_c : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ.ne'
    have hpref : (Complex.I / (ħ : ℂ)) * ((ħ / 2 : ℝ) : ℂ) = Complex.I / 2 := by
      push_cast; field_simp [hħ_c]
    rw [← mul_assoc, hpref]
    dsimp only [ρ, zeroRfSteadyStateRho]
    induction i using fin_add_three_rec <;> induction j using fin_add_three_rec
    all_goals
      simp only [Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
        Fin.val_zero, Fin.val_one, fin_val_two_add_three, rfLevelIndex_val, rfEntry_rf,
        Pi.zero_apply,
        show ∀ m : Fin N, ¬(m.1 + 3 = 0) from fun _ ↦ by omega,
        show ∀ m : Fin N, ¬(m.1 + 3 = 1) from fun _ ↦ by omega,
        show ∀ m : Fin N, ¬(m.1 + 3 = 2) from fun _ ↦ by omega,
        show ∀ m : Fin N, 3 ≤ m.1 + 3 from fun _ ↦ by omega]
      first | (norm_num; done) | (norm_num; ring)
  · dsimp only [ρ, zeroRfSteadyStateRho]
    simp [Matrix.vecMulVec_apply]

end Papers.arxiv_2505_24168
