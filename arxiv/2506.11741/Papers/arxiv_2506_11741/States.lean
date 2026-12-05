module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin K. Edmondson, "Quantum Resource
   Complementarity in Finite-Dimensional Systems", arXiv:2506.11741 (v1),
   https://arxiv.org/abs/2506.11741. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import TauCeti.LinearAlgebra.Matrix.Pauli

import TauCeti.Analysis.Matrix.Spectrum

/-!
# Finite-Dimensional Quantum States, Tripartite Marginals, and Entropic Measures

This module formalizes the foundational finite-dimensional quantum state spaces, tripartite
partial-trace marginals, local unitary equivariance, canonical quantum states, and information-
theoretic measures used in Justin K. Edmondson's *Quantum Resource Complementarity in
Finite-Dimensional Systems* (`arXiv:2506.11741v1`, Appendices A.1–A.2).

## Main declarations

- **Tripartite partial-trace marginals**: `marginalAB`, `marginalC`, `marginalA`, `marginalB`,
  `swapBCequiv`, `marginalAC`, and `marginalBC` on `Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ`,
  with linearity, conjugate-transpose, trace, continuity, marginal-compatibility, and
  `Matrix.IsDensityMatrix` preservation theorems.
- **Unitary Kronecker products and local `A`-unitary equivariance**:
  `kronecker_mem_unitaryGroup`, `isDensityMatrix_conj_unitary`, `localUnitA`,
  `localUnitA_mem_unitaryGroup`, and marginal transformation laws under `localUnitA`.
- **Rank-one pure states and canonical states**: `ketVec` (with Hermiticity, positive
  semidefiniteness, trace, density-matrix, multiplication, and zero-entropy theorems), `bellKet`,
  `bellState`, `wernerState`, `ghzKet`, `ghzState`, `wKet`, `wState`, and `thermalGibbsState`.
- **Information-theoretic quantities**: `quantumMutualInfo` and `quantumMutualInfo_nonneg`,
  `measurementEntropy` (with nonnegativity and equality with `S(Δ(ρ))` in the computational basis),
  `dephaseDiag` and `isDensityMatrix_dephaseDiag`, and `relativeEntropyOfCoherence` with
  `relativeEntropyOfCoherence_eq_relativeEntropy` and `relativeEntropyOfCoherence_nonneg`.

## Source correspondence

Corresponds to `QRC_Finite_Dimensional_Case.tex`,
Appendix `\label{A1}`:
- `\label{A11}` (Quantum Systems and States): tripartite reduced states (`marginalAB`, `marginalAC`,
  `marginalBC`, `marginalA`, `marginalB`, `marginalC`), `bellState`, `wernerState`, `ghzState`,
  `wState`, and `thermalGibbsState`.
- `\label{A12}` (General Information-Theoretic Quantities): `measurementEntropy`,
  `quantumMutualInfo`, `dephaseDiag`, and `relativeEntropyOfCoherence`.
- Section `\label{S5}`: local unitary action `localUnitA` and its marginal equivariance.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2506_11741

open scoped ComplexOrder Kronecker Matrix
open Matrix

/-! ### Section 1: Tripartite Partial-Trace Marginals -/

section TripartiteMarginals

/-- Partial trace over the right factor preserves density-matrix membership. -/
theorem IsDensityMatrix.partialTraceRight {m n : Type*} [Fintype m] [Fintype n]
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : ρ.IsDensityMatrix) :
    ρ.partialTraceRight.IsDensityMatrix := by
  rw [isDensityMatrix_iff]
  exact ⟨hρ.posSemidef.partialTraceRight, (trace_partialTraceRight ρ).trans hρ.trace⟩

/-- Partial trace over the left factor preserves density-matrix membership. -/
theorem IsDensityMatrix.partialTraceLeft {m n : Type*} [Fintype m] [Fintype n]
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : ρ.IsDensityMatrix) :
    ρ.partialTraceLeft.IsDensityMatrix := by
  rw [isDensityMatrix_iff]
  exact ⟨hρ.posSemidef.partialTraceLeft, (trace_partialTraceLeft ρ).trans hρ.trace⟩

section MarginalAB
variable {dA dB dC : Type*} [Fintype dC]

/-- The bipartite reduced operator `ρ_AB = Tr_C(ρ_ABC)` of a tripartite matrix on
`(dA × dB) × dC`. -/
def marginalAB (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    Matrix (dA × dB) (dA × dB) ℂ :=
  ρ.partialTraceRight

theorem marginalAB_def (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    marginalAB ρ = ρ.partialTraceRight := by rfl

@[simp, grind =]
theorem marginalAB_apply (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) (i j : dA × dB) :
    marginalAB ρ i j = ∑ c : dC, ρ (i, c) (j, c) := by
  rw [marginalAB_def, partialTraceRight_apply]

@[simp]
theorem marginalAB_zero :
    marginalAB (0 : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) = 0 := by
  rw [marginalAB_def, partialTraceRight_zero]

@[simp]
theorem marginalAB_add (ρ σ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    marginalAB (ρ + σ) = marginalAB ρ + marginalAB σ := by
  rw [marginalAB_def, partialTraceRight_add, marginalAB_def, marginalAB_def]

@[simp]
theorem marginalAB_smul {S : Type*} [DistribSMul S ℂ] (c : S)
    (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    marginalAB (c • ρ) = c • marginalAB ρ := by
  rw [marginalAB_def, partialTraceRight_smul, marginalAB_def]

@[simp]
theorem marginalAB_conjTranspose (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    marginalAB ρᴴ = (marginalAB ρ)ᴴ := by
  rw [marginalAB_def, partialTraceRight_conjTranspose, marginalAB_def]

@[simp]
theorem trace_marginalAB [Fintype dA] [Fintype dB]
    (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    (marginalAB ρ).trace = ρ.trace := by
  rw [marginalAB_def, trace_partialTraceRight]

@[continuity, fun_prop]
theorem continuous_marginalAB :
    Continuous (marginalAB (dA := dA) (dB := dB) (dC := dC)) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [marginalAB_apply]
  fun_prop

end MarginalAB

section MarginalC
variable {dA dB dC : Type*} [Fintype dA] [Fintype dB]

/-- The single-system reduced operator `ρ_C = Tr_AB(ρ_ABC)` of a tripartite matrix on
`(dA × dB) × dC`. -/
def marginalC (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) : Matrix dC dC ℂ :=
  ρ.partialTraceLeft

theorem marginalC_def (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    marginalC ρ = ρ.partialTraceLeft := by rfl

@[simp, grind =]
theorem marginalC_apply (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) (c₁ c₂ : dC) :
    marginalC ρ c₁ c₂ = ∑ a : dA, ∑ b : dB, ρ ((a, b), c₁) ((a, b), c₂) := by
  rw [marginalC_def, partialTraceLeft_apply, Fintype.sum_prod_type]

@[simp]
theorem marginalC_zero :
    marginalC (0 : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) = 0 := by
  rw [marginalC_def, partialTraceLeft_zero]

@[simp]
theorem marginalC_add (ρ σ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    marginalC (ρ + σ) = marginalC ρ + marginalC σ := by
  rw [marginalC_def, partialTraceLeft_add, marginalC_def, marginalC_def]

@[simp]
theorem marginalC_smul {S : Type*} [DistribSMul S ℂ] (c : S)
    (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    marginalC (c • ρ) = c • marginalC ρ := by
  rw [marginalC_def, partialTraceLeft_smul, marginalC_def]

@[simp]
theorem marginalC_conjTranspose (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    marginalC ρᴴ = (marginalC ρ)ᴴ := by
  rw [marginalC_def, partialTraceLeft_conjTranspose, marginalC_def]

@[simp]
theorem trace_marginalC [Fintype dC]
    (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    (marginalC ρ).trace = ρ.trace := by
  rw [marginalC_def, trace_partialTraceLeft]

@[continuity, fun_prop]
theorem continuous_marginalC :
    Continuous (marginalC (dA := dA) (dB := dB) (dC := dC)) := by
  refine continuous_matrix fun c₁ c₂ ↦ ?_
  simp only [marginalC_apply]
  fun_prop

end MarginalC

section MarginalA
variable {dA dB dC : Type*} [Fintype dB] [Fintype dC]

/-- The single-system reduced operator `ρ_A = Tr_BC(ρ_ABC)` of a tripartite matrix on
`(dA × dB) × dC`. -/
def marginalA (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) : Matrix dA dA ℂ :=
  (marginalAB ρ).partialTraceRight

theorem marginalA_def (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    marginalA ρ = (marginalAB ρ).partialTraceRight := by rfl

@[simp, grind =]
theorem marginalA_apply (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) (a₁ a₂ : dA) :
    marginalA ρ a₁ a₂ = ∑ b : dB, ∑ c : dC, ρ ((a₁, b), c) ((a₂, b), c) := by
  rw [marginalA_def, partialTraceRight_apply]
  simp only [marginalAB_apply]

@[simp]
theorem marginalA_zero :
    marginalA (0 : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) = 0 := by
  rw [marginalA_def, marginalAB_zero, partialTraceRight_zero]

@[simp]
theorem marginalA_add (ρ σ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    marginalA (ρ + σ) = marginalA ρ + marginalA σ := by
  rw [marginalA_def, marginalAB_add, partialTraceRight_add, marginalA_def, marginalA_def]

@[simp]
theorem marginalA_smul {S : Type*} [DistribSMul S ℂ] (c : S)
    (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    marginalA (c • ρ) = c • marginalA ρ := by
  rw [marginalA_def, marginalAB_smul, partialTraceRight_smul, marginalA_def]

@[simp]
theorem marginalA_conjTranspose (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    marginalA ρᴴ = (marginalA ρ)ᴴ := by
  rw [marginalA_def, marginalAB_conjTranspose, partialTraceRight_conjTranspose, marginalA_def]

@[simp]
theorem trace_marginalA [Fintype dA]
    (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    (marginalA ρ).trace = ρ.trace := by
  rw [marginalA_def, trace_partialTraceRight, trace_marginalAB]

@[continuity, fun_prop]
theorem continuous_marginalA :
    Continuous (marginalA (dA := dA) (dB := dB) (dC := dC)) := by
  refine continuous_matrix fun a₁ a₂ ↦ ?_
  simp only [marginalA_apply]
  fun_prop

end MarginalA

section MarginalB
variable {dA dB dC : Type*} [Fintype dA] [Fintype dC]

/-- The single-system reduced operator `ρ_B = Tr_AC(ρ_ABC)` of a tripartite matrix on
`(dA × dB) × dC`. -/
def marginalB (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) : Matrix dB dB ℂ :=
  (marginalAB ρ).partialTraceLeft

theorem marginalB_def (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    marginalB ρ = (marginalAB ρ).partialTraceLeft := by rfl

@[simp, grind =]
theorem marginalB_apply (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) (b₁ b₂ : dB) :
    marginalB ρ b₁ b₂ = ∑ a : dA, ∑ c : dC, ρ ((a, b₁), c) ((a, b₂), c) := by
  rw [marginalB_def, partialTraceLeft_apply]
  simp only [marginalAB_apply]

@[simp]
theorem marginalB_zero :
    marginalB (0 : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) = 0 := by
  rw [marginalB_def, marginalAB_zero, partialTraceLeft_zero]

@[simp]
theorem marginalB_add (ρ σ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    marginalB (ρ + σ) = marginalB ρ + marginalB σ := by
  rw [marginalB_def, marginalAB_add, partialTraceLeft_add, marginalB_def, marginalB_def]

@[simp]
theorem marginalB_smul {S : Type*} [DistribSMul S ℂ] (c : S)
    (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    marginalB (c • ρ) = c • marginalB ρ := by
  rw [marginalB_def, marginalAB_smul, partialTraceLeft_smul, marginalB_def]

@[simp]
theorem marginalB_conjTranspose (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    marginalB ρᴴ = (marginalB ρ)ᴴ := by
  rw [marginalB_def, marginalAB_conjTranspose, partialTraceLeft_conjTranspose, marginalB_def]

@[simp]
theorem trace_marginalB [Fintype dB]
    (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    (marginalB ρ).trace = ρ.trace := by
  rw [marginalB_def, trace_partialTraceLeft, trace_marginalAB]

@[continuity, fun_prop]
theorem continuous_marginalB :
    Continuous (marginalB (dA := dA) (dB := dB) (dC := dC)) := by
  refine continuous_matrix fun b₁ b₂ ↦ ?_
  simp only [marginalB_apply]
  fun_prop

end MarginalB

section SwapBCAndMarginalAC
variable {dA dB dC : Type*}

/-- Canonical index equivalence `(dA × dB) × dC ≃ (dA × dC) × dB` swapping subsystems `B` and `C`.
-/
def swapBCequiv (dA dB dC : Type*) : (dA × dB) × dC ≃ (dA × dC) × dB where
  toFun x := ((x.1.1, x.2), x.1.2)
  invFun x := ((x.1.1, x.2), x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem swapBCequiv_def (dA dB dC : Type*) :
    swapBCequiv dA dB dC =
      { toFun := fun x ↦ ((x.1.1, x.2), x.1.2)
        invFun := fun x ↦ ((x.1.1, x.2), x.1.2)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } := by rfl

@[simp, grind =]
theorem swapBCequiv_apply (dA dB dC : Type*) (x : (dA × dB) × dC) :
    swapBCequiv dA dB dC x = ((x.1.1, x.2), x.1.2) := by rfl

@[simp, grind =]
theorem swapBCequiv_symm_apply (dA dB dC : Type*) (x : (dA × dC) × dB) :
    (swapBCequiv dA dB dC).symm x = ((x.1.1, x.2), x.1.2) := by rfl

variable [Fintype dB]

/-- The bipartite reduced operator `ρ_AC = Tr_B(ρ_ABC)` of a tripartite matrix on
`(dA × dB) × dC`. -/
def marginalAC (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    Matrix (dA × dC) (dA × dC) ℂ :=
  (ρ.submatrix (swapBCequiv dA dB dC).symm (swapBCequiv dA dB dC).symm).partialTraceRight

theorem marginalAC_def (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    marginalAC ρ =
      (ρ.submatrix (swapBCequiv dA dB dC).symm (swapBCequiv dA dB dC).symm).partialTraceRight := by
  rfl

@[simp, grind =]
theorem marginalAC_apply (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) (i j : dA × dC) :
    marginalAC ρ i j = ∑ b : dB, ρ ((i.1, b), i.2) ((j.1, b), j.2) := by
  rw [marginalAC_def, partialTraceRight_apply]
  simp only [submatrix_apply, swapBCequiv_symm_apply]

@[simp]
theorem marginalAC_zero :
    marginalAC (0 : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) = 0 := by
  ext i j; simp

@[simp]
theorem marginalAC_add (ρ σ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    marginalAC (ρ + σ) = marginalAC ρ + marginalAC σ := by
  ext i j; simp [Finset.sum_add_distrib]

@[simp]
theorem marginalAC_smul {S : Type*} [DistribSMul S ℂ] (c : S)
    (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    marginalAC (c • ρ) = c • marginalAC ρ := by
  ext i j; simp [Finset.smul_sum]

@[simp]
theorem marginalAC_conjTranspose (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    marginalAC ρᴴ = (marginalAC ρ)ᴴ := by
  ext i j; simp [star_sum]

@[simp]
theorem trace_marginalAC [Fintype dA] [Fintype dC]
    (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    (marginalAC ρ).trace = ρ.trace := by
  rw [marginalAC_def, trace_partialTraceRight]
  simp only [trace, diag_apply, submatrix_apply]
  exact Equiv.sum_comp (swapBCequiv dA dB dC).symm fun x ↦ ρ x x

@[continuity, fun_prop]
theorem continuous_marginalAC :
    Continuous (marginalAC (dA := dA) (dB := dB) (dC := dC)) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [marginalAC_apply]
  fun_prop

end SwapBCAndMarginalAC

section MarginalBC
variable {dA dB dC : Type*} [Fintype dA]

/-- The bipartite reduced operator `ρ_BC = Tr_A(ρ_ABC)` of a tripartite matrix on
`(dA × dB) × dC`. -/
def marginalBC (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    Matrix (dB × dC) (dB × dC) ℂ :=
  (ρ.submatrix (Equiv.prodAssoc dA dB dC).symm (Equiv.prodAssoc dA dB dC).symm).partialTraceLeft

theorem marginalBC_def (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    marginalBC ρ =
      (ρ.submatrix (Equiv.prodAssoc dA dB dC).symm
        (Equiv.prodAssoc dA dB dC).symm).partialTraceLeft := by
  rfl

@[simp, grind =]
theorem marginalBC_apply (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) (i j : dB × dC) :
    marginalBC ρ i j = ∑ a : dA, ρ ((a, i.1), i.2) ((a, j.1), j.2) := by
  rw [marginalBC_def, partialTraceLeft_apply]
  simp only [submatrix_apply, Equiv.prodAssoc_symm_apply]

@[simp]
theorem marginalBC_zero :
    marginalBC (0 : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) = 0 := by
  ext i j; simp

@[simp]
theorem marginalBC_add (ρ σ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    marginalBC (ρ + σ) = marginalBC ρ + marginalBC σ := by
  ext i j; simp [Finset.sum_add_distrib]

@[simp]
theorem marginalBC_smul {S : Type*} [DistribSMul S ℂ] (c : S)
    (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    marginalBC (c • ρ) = c • marginalBC ρ := by
  ext i j; simp [Finset.smul_sum]

@[simp]
theorem marginalBC_conjTranspose (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    marginalBC ρᴴ = (marginalBC ρ)ᴴ := by
  ext i j; simp [star_sum]

@[simp]
theorem trace_marginalBC [Fintype dB] [Fintype dC]
    (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    (marginalBC ρ).trace = ρ.trace := by
  rw [marginalBC_def, trace_partialTraceLeft]
  simp only [trace, diag_apply, submatrix_apply]
  exact Equiv.sum_comp (Equiv.prodAssoc dA dB dC).symm fun x ↦ ρ x x

@[continuity, fun_prop]
theorem continuous_marginalBC :
    Continuous (marginalBC (dA := dA) (dB := dB) (dC := dC)) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [marginalBC_apply]
  fun_prop

end MarginalBC

section CompatibilityAndDensity
variable {dA dB dC : Type*}

@[simp]
theorem partialTraceRight_marginalAC [Fintype dB] [Fintype dC]
    (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    (marginalAC ρ).partialTraceRight = marginalA ρ := by
  ext a₁ a₂
  rw [partialTraceRight_apply, marginalA_apply]
  simp only [marginalAC_apply]
  exact Finset.sum_comm

@[simp]
theorem partialTraceLeft_marginalAC [Fintype dA] [Fintype dB]
    (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    (marginalAC ρ).partialTraceLeft = marginalC ρ := by
  ext c₁ c₂
  rw [partialTraceLeft_apply, marginalC_apply]
  simp only [marginalAC_apply]

@[simp]
theorem partialTraceRight_marginalBC [Fintype dA] [Fintype dC]
    (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    (marginalBC ρ).partialTraceRight = marginalB ρ := by
  ext b₁ b₂
  rw [partialTraceRight_apply, marginalB_apply]
  simp only [marginalBC_apply]
  exact Finset.sum_comm

@[simp]
theorem partialTraceLeft_marginalBC [Fintype dA] [Fintype dB]
    (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    (marginalBC ρ).partialTraceLeft = marginalC ρ := by
  ext c₁ c₂
  rw [partialTraceLeft_apply, marginalC_apply]
  simp only [marginalBC_apply]
  exact Finset.sum_comm

variable [Fintype dA] [Fintype dB] [Fintype dC]

theorem IsDensityMatrix.marginalAB
    {ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ} (hρ : ρ.IsDensityMatrix) :
    (marginalAB ρ).IsDensityMatrix :=
  IsDensityMatrix.partialTraceRight hρ

theorem IsDensityMatrix.marginalAC
    {ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ} (hρ : ρ.IsDensityMatrix) :
    (marginalAC ρ).IsDensityMatrix := by
  rw [marginalAC_def]
  exact IsDensityMatrix.partialTraceRight
    ((isDensityMatrix_submatrix_equiv (swapBCequiv dA dB dC).symm).mpr hρ)

theorem IsDensityMatrix.marginalBC
    {ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ} (hρ : ρ.IsDensityMatrix) :
    (marginalBC ρ).IsDensityMatrix := by
  rw [marginalBC_def]
  exact IsDensityMatrix.partialTraceLeft
    ((isDensityMatrix_submatrix_equiv (Equiv.prodAssoc dA dB dC).symm).mpr hρ)

theorem IsDensityMatrix.marginalA
    {ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ} (hρ : ρ.IsDensityMatrix) :
    (marginalA ρ).IsDensityMatrix :=
  IsDensityMatrix.partialTraceRight (IsDensityMatrix.marginalAB hρ)

theorem IsDensityMatrix.marginalB
    {ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ} (hρ : ρ.IsDensityMatrix) :
    (marginalB ρ).IsDensityMatrix :=
  IsDensityMatrix.partialTraceLeft (IsDensityMatrix.marginalAB hρ)

theorem IsDensityMatrix.marginalC
    {ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ} (hρ : ρ.IsDensityMatrix) :
    (marginalC ρ).IsDensityMatrix :=
  IsDensityMatrix.partialTraceLeft hρ

end CompatibilityAndDensity

end TripartiteMarginals

/-! ### Section 2: Unitary Kronecker Products and Local-A Unitary Equivariance -/

section UnitaryEquivariance

private lemma unitary_conjTranspose_mul_self {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) :
    (U : Matrix d d ℂ)ᴴ * (U : Matrix d d ℂ) = 1 := by
  simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2

/-- The Kronecker product of two unitary matrices is unitary. -/
theorem kronecker_mem_unitaryGroup {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB]
    (U : Matrix.unitaryGroup dA ℂ) (V : Matrix.unitaryGroup dB ℂ) :
    (U : Matrix dA dA ℂ) ⊗ₖ (V : Matrix dB dB ℂ) ∈ Matrix.unitaryGroup (dA × dB) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hU : (U : Matrix dA dA ℂ) * star (U : Matrix dA dA ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.2
  have hV : (V : Matrix dB dB ℂ) * star (V : Matrix dB dB ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp V.2
  rw [star_eq_conjTranspose, conjTranspose_kronecker, ← star_eq_conjTranspose,
    ← star_eq_conjTranspose, ← mul_kronecker_mul, hU, hV, one_kronecker_one]

/-- Unitary conjugation preserves density-matrix membership. -/
theorem isDensityMatrix_conj_unitary {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) :
    ((U : Matrix d d ℂ) * ρ * (U : Matrix d d ℂ)ᴴ).IsDensityMatrix :=
  hρ.conj_of_conjTranspose_mul_self (unitary_conjTranspose_mul_self U)

/-- Unitary conjugation preserves von Neumann entropy. -/
theorem vonNeumannEntropy_conj_unitary {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) (ρ : Matrix d d ℂ) :
    ((U : Matrix d d ℂ) * ρ * (U : Matrix d d ℂ)ᴴ).vonNeumannEntropy = ρ.vonNeumannEntropy :=
  vonNeumannEntropy_conj_of_conjTranspose_mul_self (unitary_conjTranspose_mul_self U) ρ

section LocalUnitA
variable {dA dB dC : Type*} [DecidableEq dB] [DecidableEq dC]

/-- Local operation `(U ⊗ I_B) ⊗ I_C` acting on subsystem `A` of a tripartite system
`(dA × dB) × dC`. -/
def localUnitA (U : Matrix dA dA ℂ) :
    Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ :=
  (U ⊗ₖ 1) ⊗ₖ 1

theorem localUnitA_def (U : Matrix dA dA ℂ) :
    localUnitA (dB := dB) (dC := dC) U =
      (U ⊗ₖ (1 : Matrix dB dB ℂ)) ⊗ₖ (1 : Matrix dC dC ℂ) := by rfl

@[simp, grind =]
theorem localUnitA_apply (U : Matrix dA dA ℂ) (i j : (dA × dB) × dC) :
    localUnitA (dB := dB) (dC := dC) U i j =
      if i.1.2 = j.1.2 ∧ i.2 = j.2 then U i.1.1 j.1.1 else 0 := by
  by_cases h1 : i.1.2 = j.1.2 <;> by_cases h2 : i.2 = j.2 <;>
    simp [localUnitA_def, Matrix.one_apply, h1, h2]

@[simp]
theorem localUnitA_one [DecidableEq dA] :
    localUnitA (1 : Matrix dA dA ℂ) =
      (1 : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) := by
  rw [localUnitA_def, one_kronecker_one, one_kronecker_one]

@[simp]
theorem localUnitA_mul [Fintype dA] [Fintype dB] [Fintype dC] (U V : Matrix dA dA ℂ) :
    localUnitA (dB := dB) (dC := dC) (U * V) =
      localUnitA (dB := dB) (dC := dC) U * localUnitA (dB := dB) (dC := dC) V := by
  rw [localUnitA_def, localUnitA_def, localUnitA_def, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.mul_one, Matrix.mul_one]

@[simp]
theorem localUnitA_conjTranspose (U : Matrix dA dA ℂ) :
    (localUnitA (dB := dB) (dC := dC) U)ᴴ = localUnitA (dB := dB) (dC := dC) Uᴴ := by
  rw [localUnitA_def, localUnitA_def, conjTranspose_kronecker, conjTranspose_kronecker,
    conjTranspose_one, conjTranspose_one]

/-- Lifting a unitary on subsystem `A` via `localUnitA` produces a tripartite unitary. -/
theorem localUnitA_mem_unitaryGroup [Fintype dA] [DecidableEq dA] [Fintype dB] [Fintype dC]
    (U : Matrix.unitaryGroup dA ℂ) :
    localUnitA (dB := dB) (dC := dC) (U : Matrix dA dA ℂ) ∈
      Matrix.unitaryGroup ((dA × dB) × dC) ℂ := by
  let UV : Matrix.unitaryGroup (dA × dB) ℂ :=
    ⟨(U : Matrix dA dA ℂ) ⊗ₖ (1 : Matrix dB dB ℂ),
      kronecker_mem_unitaryGroup U (1 : Matrix.unitaryGroup dB ℂ)⟩
  exact kronecker_mem_unitaryGroup UV (1 : Matrix.unitaryGroup dC ℂ)

private lemma localUnitA_mul_mul_conjTranspose_apply [Fintype dA] [Fintype dB] [Fintype dC]
    (U : Matrix dA dA ℂ) (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ)
    (a₁ a₂ : dA) (b₁ b₂ : dB) (c₁ c₂ : dC) :
    (localUnitA (dB := dB) (dC := dC) U * ρ *
        (localUnitA (dB := dB) (dC := dC) U)ᴴ) ((a₁, b₁), c₁) ((a₂, b₂), c₂) =
      ∑ x : dA, ∑ z : dA, U a₁ x * ρ ((x, b₁), c₁) ((z, b₂), c₂) * star (U a₂ z) := by
  let LU : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ := localUnitA U
  have hL (k : (dA × dB) × dC) :
      (∑ m : (dA × dB) × dC, LU ((a₁, b₁), c₁) m * ρ m k) =
        ∑ x : dA, U a₁ x * ρ ((x, b₁), c₁) k := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hb :
        (∑ b' : dB, ∑ c' : dC, LU ((a₁, b₁), c₁) ((x, b'), c') * ρ ((x, b'), c') k) =
          ∑ c' : dC, LU ((a₁, b₁), c₁) ((x, b₁), c') * ρ ((x, b₁), c') k :=
      Finset.sum_eq_single_of_mem b₁ (Finset.mem_univ _) fun b' _ hb' ↦
        Finset.sum_eq_zero fun c' _ ↦ by simp [LU, hb'.symm]
    have hc :
        (∑ c' : dC, LU ((a₁, b₁), c₁) ((x, b₁), c') * ρ ((x, b₁), c') k) =
          LU ((a₁, b₁), c₁) ((x, b₁), c₁) * ρ ((x, b₁), c₁) k :=
      Finset.sum_eq_single_of_mem c₁ (Finset.mem_univ _) fun c' _ hc' ↦ by
        simp [LU, hc'.symm]
    rw [hb, hc]
    simp [LU]
  change (LU * ρ * LUᴴ) ((a₁, b₁), c₁) ((a₂, b₂), c₂) = _
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, hL]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hR :
      (∑ z : dA, ∑ b' : dB, ∑ c' : dC,
        (∑ x : dA, U a₁ x * ρ ((x, b₁), c₁) ((z, b'), c')) * LUᴴ ((z, b'), c') ((a₂, b₂), c₂)) =
      ∑ z : dA, ∑ x : dA, U a₁ x * ρ ((x, b₁), c₁) ((z, b₂), c₂) * star (U a₂ z) := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hb :
        (∑ b' : dB, ∑ c' : dC,
          (∑ x : dA, U a₁ x * ρ ((x, b₁), c₁) ((z, b'), c')) * LUᴴ ((z, b'), c') ((a₂, b₂), c₂)) =
        ∑ c' : dC,
          (∑ x : dA, U a₁ x * ρ ((x, b₁), c₁) ((z, b₂), c')) * LUᴴ ((z, b₂), c') ((a₂, b₂), c₂) :=
      Finset.sum_eq_single_of_mem b₂ (Finset.mem_univ _) fun b' _ hb' ↦
        Finset.sum_eq_zero fun c' _ ↦ by simp [LU, hb'.symm]
    have hc :
        (∑ c' : dC,
          (∑ x : dA, U a₁ x * ρ ((x, b₁), c₁) ((z, b₂), c')) * LUᴴ ((z, b₂), c') ((a₂, b₂), c₂)) =
        (∑ x : dA, U a₁ x * ρ ((x, b₁), c₁) ((z, b₂), c₂)) * LUᴴ ((z, b₂), c₂) ((a₂, b₂), c₂) :=
      Finset.sum_eq_single_of_mem c₂ (Finset.mem_univ _) fun c' _ hc' ↦ by
        simp [LU, hc'.symm]
    rw [hb, hc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [LU]
  rw [hR, Finset.sum_comm]

theorem marginalAB_conj_localUnitA [Fintype dA] [Fintype dB] [Fintype dC]
    (U : Matrix dA dA ℂ) (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    marginalAB (localUnitA U * ρ * (localUnitA U)ᴴ) =
      (U ⊗ₖ (1 : Matrix dB dB ℂ)) * marginalAB ρ * (U ⊗ₖ (1 : Matrix dB dB ℂ))ᴴ := by
  rw [marginalAB_def, localUnitA_conjTranspose, localUnitA_def, localUnitA_def,
    partialTraceRight_mul_kronecker_one, partialTraceRight_kronecker_one_mul,
    conjTranspose_kronecker, conjTranspose_one, marginalAB_def]

theorem marginalAC_conj_localUnitA [Fintype dA] [Fintype dB] [Fintype dC]
    (U : Matrix dA dA ℂ) (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    marginalAC (localUnitA U * ρ * (localUnitA U)ᴴ) =
      (U ⊗ₖ (1 : Matrix dC dC ℂ)) * marginalAC ρ * (U ⊗ₖ (1 : Matrix dC dC ℂ))ᴴ := by
  ext ⟨a₁, c₁⟩ ⟨a₂, c₂⟩
  rw [marginalAC_apply]
  simp_rw [localUnitA_mul_mul_conjTranspose_apply (dB := dB) (dC := dC)]
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Fintype.sum_prod_type]
  let UI : Matrix (dA × dC) (dA × dC) ℂ := U ⊗ₖ (1 : Matrix dC dC ℂ)
  change _ = ∑ z : dA, ∑ c'' : dC, (∑ x : dA, ∑ c' : dC,
    UI (a₁, c₁) (x, c') * marginalAC ρ (x, c') (z, c'')) * UIᴴ (z, c'') (a₂, c₂)
  have hR1 (z : dA) :
      (∑ c'' : dC, (∑ x : dA, ∑ c' : dC,
        UI (a₁, c₁) (x, c') * marginalAC ρ (x, c') (z, c'')) * UIᴴ (z, c'') (a₂, c₂)) =
      (∑ x : dA, ∑ c' : dC,
        UI (a₁, c₁) (x, c') * marginalAC ρ (x, c') (z, c₂)) * UIᴴ (z, c₂) (a₂, c₂) :=
    Finset.sum_eq_single_of_mem c₂ (Finset.mem_univ _) fun c'' _ hc'' ↦ by
      simp [UI, hc''.symm]
  have hR2 (z x : dA) :
      (∑ c' : dC, UI (a₁, c₁) (x, c') * marginalAC ρ (x, c') (z, c₂)) =
        UI (a₁, c₁) (x, c₁) * marginalAC ρ (x, c₁) (z, c₂) :=
    Finset.sum_eq_single_of_mem c₁ (Finset.mem_univ _) fun c' _ hc' ↦ by
      simp [UI, hc'.symm]
  simp_rw [hR1, hR2, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [UI, kronecker_apply, Matrix.one_apply, ↓reduceIte, mul_one, conjTranspose_apply,
    marginalAC_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]

theorem marginalA_conj_localUnitA [Fintype dA] [Fintype dB] [Fintype dC]
    (U : Matrix dA dA ℂ) (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    marginalA (localUnitA U * ρ * (localUnitA U)ᴴ) = U * marginalA ρ * Uᴴ := by
  rw [marginalA_def, marginalAB_conj_localUnitA, conjTranspose_kronecker, conjTranspose_one,
    partialTraceRight_mul_kronecker_one, partialTraceRight_kronecker_one_mul, marginalA_def]

theorem marginalB_conj_localUnitA [Fintype dA] [DecidableEq dA] [Fintype dB] [Fintype dC]
    (U : Matrix.unitaryGroup dA ℂ) (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    marginalB (localUnitA (U : Matrix dA dA ℂ) * ρ *
      (localUnitA (U : Matrix dA dA ℂ))ᴴ) = marginalB ρ := by
  have hU : (U : Matrix dA dA ℂ)ᴴ * (U : Matrix dA dA ℂ) = 1 :=
    unitary_conjTranspose_mul_self U
  ext b₁ b₂
  have hL := localUnitA_mul_mul_conjTranspose_apply (dB := dB) (dC := dC) (U : Matrix dA dA ℂ) ρ
  simp only [marginalB_apply, hL]
  have h1 :
      (∑ a : dA, ∑ c : dC, ∑ x : dA, ∑ z : dA,
        (U : Matrix dA dA ℂ) a x * ρ ((x, b₁), c) ((z, b₂), c) *
          star ((U : Matrix dA dA ℂ) a z)) =
      ∑ x : dA, ∑ z : dA,
        ((U : Matrix dA dA ℂ)ᴴ * (U : Matrix dA dA ℂ)) z x *
          ∑ c : dC, ρ ((x, b₁), c) ((z, b₂), c) := by
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_comm]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [conjTranspose_apply]
    ring
  rw [h1, hU]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  refine (Finset.sum_eq_single_of_mem x (Finset.mem_univ _) fun z _ hz ↦ ?_).trans ?_
  · simp [hz]
  · simp

theorem marginalC_conj_localUnitA [Fintype dA] [DecidableEq dA] [Fintype dB] [Fintype dC]
    (U : Matrix.unitaryGroup dA ℂ) (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    marginalC (localUnitA (U : Matrix dA dA ℂ) * ρ *
      (localUnitA (U : Matrix dA dA ℂ))ᴴ) = marginalC ρ := by
  have hU : (U : Matrix dA dA ℂ)ᴴ * (U : Matrix dA dA ℂ) = 1 :=
    unitary_conjTranspose_mul_self U
  ext c₁ c₂
  have hL := localUnitA_mul_mul_conjTranspose_apply (dB := dB) (dC := dC) (U : Matrix dA dA ℂ) ρ
  simp only [marginalC_apply, hL]
  have h1 :
      (∑ a : dA, ∑ b : dB, ∑ x : dA, ∑ z : dA,
        (U : Matrix dA dA ℂ) a x * ρ ((x, b), c₁) ((z, b), c₂) *
          star ((U : Matrix dA dA ℂ) a z)) =
      ∑ x : dA, ∑ z : dA,
        ((U : Matrix dA dA ℂ)ᴴ * (U : Matrix dA dA ℂ)) z x *
          ∑ b : dB, ρ ((x, b), c₁) ((z, b), c₂) := by
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_comm]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [conjTranspose_apply]
    ring
  rw [h1, hU]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  refine (Finset.sum_eq_single_of_mem x (Finset.mem_univ _) fun z _ hz ↦ ?_).trans ?_
  · simp [hz]
  · simp

theorem marginalBC_conj_localUnitA [Fintype dA] [DecidableEq dA] [Fintype dB] [Fintype dC]
    (U : Matrix.unitaryGroup dA ℂ) (ρ : Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    marginalBC (localUnitA (U : Matrix dA dA ℂ) * ρ *
      (localUnitA (U : Matrix dA dA ℂ))ᴴ) = marginalBC ρ := by
  have hU : (U : Matrix dA dA ℂ)ᴴ * (U : Matrix dA dA ℂ) = 1 :=
    unitary_conjTranspose_mul_self U
  ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩
  have hL := localUnitA_mul_mul_conjTranspose_apply (dB := dB) (dC := dC) (U : Matrix dA dA ℂ) ρ
  simp only [marginalBC_apply, hL]
  have h1 :
      (∑ a : dA, ∑ x : dA, ∑ z : dA,
        (U : Matrix dA dA ℂ) a x * ρ ((x, b₁), c₁) ((z, b₂), c₂) *
          star ((U : Matrix dA dA ℂ) a z)) =
      ∑ x : dA, ∑ z : dA,
        ((U : Matrix dA dA ℂ)ᴴ * (U : Matrix dA dA ℂ)) z x * ρ ((x, b₁), c₁) ((z, b₂), c₂) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  rw [h1, hU]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  refine (Finset.sum_eq_single_of_mem x (Finset.mem_univ _) fun z _ hz ↦ ?_).trans ?_
  · simp [hz]
  · simp

end LocalUnitA

end UnitaryEquivariance

/-! ### Section 3: Pure Rank-One State Projectors and Canonical Quantum States -/

section CanonicalStates

section KetVec
variable {d : Type*}

/-- Outer-product rank-one operator `|ψ⟩⟨ψ|` associated to a state vector `ψ : d → ℂ`. -/
def ketVec (ψ : d → ℂ) : Matrix d d ℂ :=
  Matrix.of fun i j ↦ ψ i * star (ψ j)

theorem ketVec_def (ψ : d → ℂ) :
    ketVec ψ = Matrix.of fun i j ↦ ψ i * star (ψ j) := by rfl

@[simp, grind =]
theorem ketVec_apply (ψ : d → ℂ) (i j : d) :
    ketVec ψ i j = ψ i * star (ψ j) := by rfl

theorem isHermitian_ketVec (ψ : d → ℂ) : (ketVec ψ).IsHermitian := by
  ext i j
  simp [mul_comm]

theorem posSemidef_ketVec [Finite d] (ψ : d → ℂ) : (ketVec ψ).PosSemidef := by
  have := Fintype.ofFinite d
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨isHermitian_ketVec ψ, fun x ↦ ?_⟩
  have hsum :
      star x ⬝ᵥ (ketVec ψ *ᵥ x) =
        star (∑ i, star (ψ i) * x i) * (∑ j, star (ψ j) * x j) := by
    simp only [dotProduct, mulVec, ketVec_apply, Pi.star_apply, Finset.mul_sum, star_sum,
      star_mul, star_star]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum]
  exact star_mul_self_nonneg _

theorem trace_ketVec [Fintype d] (ψ : d → ℂ) :
    (ketVec ψ).trace = ((∑ i, ‖ψ i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [trace, diag_apply, ketVec_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

theorem isDensityMatrix_ketVec [Fintype d] {ψ : d → ℂ} (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1) :
    (ketVec ψ).IsDensityMatrix := by
  rw [isDensityMatrix_iff]
  exact ⟨posSemidef_ketVec ψ, by rw [trace_ketVec, hψ, Complex.ofReal_one]⟩

theorem ketVec_mul_ketVec [Fintype d] (ψ φ : d → ℂ) :
    ketVec ψ * ketVec φ =
      (∑ k, star (ψ k) * φ k) • Matrix.of fun i j ↦ ψ i * star (φ j) := by
  ext i j
  change ∑ k, ketVec ψ i k * ketVec φ k j = (∑ k, star (ψ k) * φ k) * (ψ i * star (φ j))
  simp only [ketVec_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

theorem ketVec_mul_self [Fintype d] (ψ : d → ℂ) :
    ketVec ψ * ketVec ψ = ((∑ k, ‖ψ k‖ ^ 2 : ℝ) : ℂ) • ketVec ψ := by
  rw [ketVec_mul_ketVec]
  congr 1
  simp only [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

theorem trace_ketVec_mul [Fintype d] (ψ : d → ℂ) (A : Matrix d d ℂ) :
    (ketVec ψ * A).trace = star ψ ⬝ᵥ A *ᵥ ψ := by
  simp only [trace, diag_apply, Matrix.mul_apply, ketVec_apply, dotProduct, mulVec, Pi.star_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem vonNeumannEntropy_ketVec [Fintype d] [DecidableEq d] {ψ : d → ℂ}
    (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1) :
    (ketVec ψ).vonNeumannEntropy = 0 := by
  have hP : (ketVec ψ).IsHermitian := isHermitian_ketVec ψ
  have hsq : ketVec ψ * ketVec ψ = ketVec ψ := by
    rw [ketVec_mul_self, hψ, Complex.ofReal_one, one_smul]
  rw [hP.vonNeumannEntropy_eq_sum_negMulLog]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  let v := hP.eigenvectorBasis i
  have hv1 : ketVec ψ *ᵥ v = (hP.eigenvalues i : ℂ) • v := hP.mulVec_eigenvectorBasis i
  have hv2 : ketVec ψ *ᵥ (ketVec ψ *ᵥ v) = (hP.eigenvalues i : ℂ) • v := by
    rw [mulVec_mulVec, hsq, hv1]
  rw [hv1, mulVec_smul, hv1, smul_smul] at hv2
  have hv_ne : (v : d → ℂ) ≠ 0 :=
    fun h ↦ hP.eigenvectorBasis.orthonormal.ne_zero i (PiLp.ext fun j ↦ congrFun h j)
  have hmul : (hP.eigenvalues i : ℂ) * (hP.eigenvalues i : ℂ) = (hP.eigenvalues i : ℂ) :=
    smul_left_injective ℂ hv_ne hv2
  have hmulR : hP.eigenvalues i * hP.eigenvalues i = hP.eigenvalues i :=
    Complex.ofReal_injective (by simpa [Complex.ofReal_mul] using hmul)
  have hsub : hP.eigenvalues i * (hP.eigenvalues i - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hsub with h0 | h1
  · simp [h0]
  · simp [sub_eq_zero.mp h1]

end KetVec

section BellAndWerner

private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 2⁻¹ := by
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_inv, Complex.ofReal_ofNat]

private lemma inv_sqrt_three_mul_self :
    ((Real.sqrt 3)⁻¹ : ℂ) * ((Real.sqrt 3)⁻¹ : ℂ) = 3⁻¹ := by
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3), Complex.ofReal_inv, Complex.ofReal_ofNat]

/-- The maximally entangled Bell state vector `|Φ⁺⟩ = (|00⟩ + |11⟩) / √2` on `Fin 2 × Fin 2`. -/
def bellKet : Fin 2 × Fin 2 → ℂ :=
  fun i ↦ if i.1 = i.2 then ((Real.sqrt 2)⁻¹ : ℂ) else 0

theorem bellKet_def :
    bellKet = fun i : Fin 2 × Fin 2 ↦ if i.1 = i.2 then ((Real.sqrt 2)⁻¹ : ℂ) else 0 := by rfl

@[simp, grind =]
theorem bellKet_apply (i : Fin 2 × Fin 2) :
    bellKet i = if i.1 = i.2 then ((Real.sqrt 2)⁻¹ : ℂ) else 0 := by rfl

/-- The maximally entangled Bell density matrix `|Φ⁺⟩⟨Φ⁺|` on `Fin 2 × Fin 2`. -/
def bellState : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ketVec bellKet

theorem bellState_def : bellState = ketVec bellKet := by rfl

@[simp, grind =]
theorem bellState_apply (i j : Fin 2 × Fin 2) :
    bellState i j = bellKet i * star (bellKet j) := by rfl

theorem isDensityMatrix_bellState : bellState.IsDensityMatrix := by
  rw [bellState_def]
  refine isDensityMatrix_ketVec ?_
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, bellKet_apply]
  norm_num

@[simp]
theorem partialTraceRight_bellState :
    bellState.partialTraceRight = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [partialTraceRight_apply, bellState_def, ketVec_apply, bellKet_apply,
      inv_sqrt_two_mul_self]

@[simp]
theorem partialTraceLeft_bellState :
    bellState.partialTraceLeft = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [partialTraceLeft_apply, bellState_def, ketVec_apply, bellKet_apply,
      inv_sqrt_two_mul_self]

/-- The two-qubit Werner state `p |Φ⁺⟩⟨Φ⁺| + (1 - p) (I / 4)` parameterized by `p : ℝ`. -/
def wernerState (p : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  p • bellState + (1 - p) • ((4 : ℝ)⁻¹ • 1)

theorem wernerState_def (p : ℝ) :
    wernerState p = p • bellState + (1 - p) • ((4 : ℝ)⁻¹ • 1) := by rfl

@[simp, grind =]
theorem wernerState_apply (p : ℝ) (i j : Fin 2 × Fin 2) :
    wernerState p i j =
      p • bellState i j +
        (1 - p) • ((4 : ℝ)⁻¹ • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) i j) := by
  rfl

theorem isDensityMatrix_wernerState {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (wernerState p).IsDensityMatrix := by
  have hmix : ((4 : ℝ)⁻¹ • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)).IsDensityMatrix := by
    simpa [Fintype.card_prod] using
      (isDensityMatrix_inv_card_smul_one (𝕜 := ℂ) (m := Fin 2 × Fin 2))
  exact convex_setOf_isDensityMatrix isDensityMatrix_bellState hmix hp0 (sub_nonneg.mpr hp1)
    (add_sub_cancel p 1)

@[simp]
theorem partialTraceRight_wernerState (p : ℝ) :
    (wernerState p).partialTraceRight = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  simp only [wernerState_def, partialTraceRight_add, partialTraceRight_smul,
    partialTraceRight_bellState, partialTraceRight_one, Fintype.card_fin]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

@[simp]
theorem partialTraceLeft_wernerState (p : ℝ) :
    (wernerState p).partialTraceLeft = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  simp only [wernerState_def, partialTraceLeft_add, partialTraceLeft_smul,
    partialTraceLeft_bellState, partialTraceLeft_one, Fintype.card_fin]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

end BellAndWerner

section GHZAndW

/-- The three-qubit GHZ state vector `|GHZ⟩ = (|000⟩ + |111⟩) / √2` on `(Fin 2 × Fin 2) × Fin 2`.
-/
def ghzKet : (Fin 2 × Fin 2) × Fin 2 → ℂ :=
  fun i ↦ if i = ((0, 0), 0) ∨ i = ((1, 1), 1) then ((Real.sqrt 2)⁻¹ : ℂ) else 0

theorem ghzKet_def :
    ghzKet = fun i : (Fin 2 × Fin 2) × Fin 2 ↦
      if i = ((0, 0), 0) ∨ i = ((1, 1), 1) then ((Real.sqrt 2)⁻¹ : ℂ) else 0 := by rfl

@[simp, grind =]
theorem ghzKet_apply (i : (Fin 2 × Fin 2) × Fin 2) :
    ghzKet i = if i = ((0, 0), 0) ∨ i = ((1, 1), 1) then ((Real.sqrt 2)⁻¹ : ℂ) else 0 := by rfl

/-- The three-qubit GHZ density matrix `|GHZ⟩⟨GHZ|` on `(Fin 2 × Fin 2) × Fin 2`. -/
def ghzState : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ :=
  ketVec ghzKet

theorem ghzState_def : ghzState = ketVec ghzKet := by rfl

@[simp, grind =]
theorem ghzState_apply (i j : (Fin 2 × Fin 2) × Fin 2) :
    ghzState i j = ghzKet i * star (ghzKet j) := by rfl

theorem isDensityMatrix_ghzState : ghzState.IsDensityMatrix := by
  rw [ghzState_def]
  refine isDensityMatrix_ketVec ?_
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, ghzKet_apply]
  norm_num

@[simp]
theorem marginalA_ghzState :
    marginalA ghzState = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext a₁ a₂
  fin_cases a₁ <;> fin_cases a₂ <;>
    simp [marginalA_apply, ghzState_def, ketVec_apply, ghzKet_apply, inv_sqrt_two_mul_self]

@[simp]
theorem marginalAB_ghzState :
    marginalAB ghzState =
      Matrix.diagonal fun i : Fin 2 × Fin 2 ↦ if i.1 = i.2 then (2⁻¹ : ℂ) else 0 := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp [marginalAB_apply, ghzState_def, ketVec_apply, ghzKet_apply, inv_sqrt_two_mul_self]

@[simp]
theorem marginalAC_ghzState :
    marginalAC ghzState =
      Matrix.diagonal fun i : Fin 2 × Fin 2 ↦ if i.1 = i.2 then (2⁻¹ : ℂ) else 0 := by
  ext ⟨a₁, c₁⟩ ⟨a₂, c₂⟩
  fin_cases a₁ <;> fin_cases c₁ <;> fin_cases a₂ <;> fin_cases c₂ <;>
    simp [marginalAC_apply, ghzState_def, ketVec_apply, ghzKet_apply, inv_sqrt_two_mul_self]

/-- The three-qubit W state vector `|W⟩ = (|001⟩ + |010⟩ + |100⟩) / √3` on
`(Fin 2 × Fin 2) × Fin 2`. -/
def wKet : (Fin 2 × Fin 2) × Fin 2 → ℂ :=
  fun i ↦
    if i = ((0, 0), 1) ∨ i = ((0, 1), 0) ∨ i = ((1, 0), 0) then ((Real.sqrt 3)⁻¹ : ℂ) else 0

theorem wKet_def :
    wKet = fun i : (Fin 2 × Fin 2) × Fin 2 ↦
      if i = ((0, 0), 1) ∨ i = ((0, 1), 0) ∨ i = ((1, 0), 0) then ((Real.sqrt 3)⁻¹ : ℂ) else 0 := by
  rfl

@[simp, grind =]
theorem wKet_apply (i : (Fin 2 × Fin 2) × Fin 2) :
    wKet i =
      if i = ((0, 0), 1) ∨ i = ((0, 1), 0) ∨ i = ((1, 0), 0) then ((Real.sqrt 3)⁻¹ : ℂ) else 0 := by
  rfl

/-- The three-qubit W density matrix `|W⟩⟨W|` on `(Fin 2 × Fin 2) × Fin 2`. -/
def wState : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ :=
  ketVec wKet

theorem wState_def : wState = ketVec wKet := by rfl

@[simp, grind =]
theorem wState_apply (i j : (Fin 2 × Fin 2) × Fin 2) :
    wState i j = wKet i * star (wKet j) := by rfl

theorem isDensityMatrix_wState : wState.IsDensityMatrix := by
  rw [wState_def]
  refine isDensityMatrix_ketVec ?_
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, wKet_apply]
  norm_num

@[simp]
theorem marginalA_wState :
    marginalA wState = Matrix.diagonal ![(2 / 3 : ℂ), (1 / 3 : ℂ)] := by
  ext a₁ a₂
  fin_cases a₁ <;> fin_cases a₂ <;>
    simp [marginalA_apply, wState_def, ketVec_apply, wKet_apply, inv_sqrt_three_mul_self]
  norm_num

@[simp]
theorem marginalAB_wState :
    marginalAB wState =
      Matrix.of fun i j : Fin 2 × Fin 2 ↦
        if (i = (0, 0) ∧ j = (0, 0)) ∨
            ((i = (0, 1) ∨ i = (1, 0)) ∧ (j = (0, 1) ∨ j = (1, 0))) then
          (3⁻¹ : ℂ)
        else 0 := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp [marginalAB_apply, wState_def, ketVec_apply, wKet_apply, inv_sqrt_three_mul_self]

@[simp]
theorem marginalAC_wState :
    marginalAC wState =
      Matrix.of fun i j : Fin 2 × Fin 2 ↦
        if (i = (0, 0) ∧ j = (0, 0)) ∨
            ((i = (0, 1) ∨ i = (1, 0)) ∧ (j = (0, 1) ∨ j = (1, 0))) then
          (3⁻¹ : ℂ)
        else 0 := by
  ext ⟨a₁, c₁⟩ ⟨a₂, c₂⟩
  fin_cases a₁ <;> fin_cases c₁ <;> fin_cases a₂ <;> fin_cases c₂ <;>
    simp [marginalAC_apply, wState_def, ketVec_apply, wKet_apply, inv_sqrt_three_mul_self]

end GHZAndW

section ThermalGibbs

/-- The thermal Gibbs state `exp (-β H) / Tr (exp (-β H))` of a Hamiltonian `H` at inverse
temperature `β : ℝ`. -/
def thermalGibbsState {d : Type*} [Fintype d] [DecidableEq d]
    (H : Matrix d d ℂ) (β : ℝ) : Matrix d d ℂ :=
  Matrix.gibbsDensity H β⁻¹

theorem thermalGibbsState_def {d : Type*} [Fintype d] [DecidableEq d]
    (H : Matrix d d ℂ) (β : ℝ) :
    thermalGibbsState H β = Matrix.gibbsDensity H β⁻¹ := by rfl

theorem isDensityMatrix_thermalGibbsState {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (thermalGibbsState H β).IsDensityMatrix :=
  hH.isDensityMatrix_gibbsDensity β⁻¹

end ThermalGibbs

end CanonicalStates

/-! ### Section 4: Quantum Mutual Information and Relative Entropy of Coherence -/

section EntropicMeasures

section MutualInformation
variable {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]

/-- Quantum mutual information `I(A : B) = S(ρ_A) + S(ρ_B) - S(ρ_AB)` of a bipartite matrix `ρ`.
-/
def quantumMutualInfo (ρ : Matrix (dA × dB) (dA × dB) ℂ) : ℝ :=
  ρ.partialTraceRight.vonNeumannEntropy + ρ.partialTraceLeft.vonNeumannEntropy -
    ρ.vonNeumannEntropy

theorem quantumMutualInfo_def (ρ : Matrix (dA × dB) (dA × dB) ℂ) :
    quantumMutualInfo ρ =
      ρ.partialTraceRight.vonNeumannEntropy + ρ.partialTraceLeft.vonNeumannEntropy -
        ρ.vonNeumannEntropy := by rfl

/-- Nonnegativity of quantum mutual information for bipartite density matrices (subadditivity of
von Neumann entropy). -/
theorem quantumMutualInfo_nonneg {ρ : Matrix (dA × dB) (dA × dB) ℂ} (hρ : ρ.IsDensityMatrix) :
    0 ≤ quantumMutualInfo ρ :=
  sub_nonneg.mpr
    (hρ.posSemidef.vonNeumannEntropy_le_partialTraceRight_add_partialTraceLeft hρ.trace)

end MutualInformation

section Coherence
variable {d : Type*}

/-- Full dephasing channel `Δ(ρ) = diag(ρ)` in the computational basis. -/
def dephaseDiag [DecidableEq d] (ρ : Matrix d d ℂ) : Matrix d d ℂ :=
  Matrix.diagonal (Matrix.diag ρ)

theorem dephaseDiag_def [DecidableEq d] (ρ : Matrix d d ℂ) :
    dephaseDiag ρ = Matrix.diagonal (Matrix.diag ρ) := by rfl

@[simp, grind =]
theorem dephaseDiag_apply [DecidableEq d] (ρ : Matrix d d ℂ) (i j : d) :
    dephaseDiag ρ i j = if i = j then ρ i i else 0 := by
  simp [dephaseDiag_def, Matrix.diagonal_apply]

@[simp]
theorem trace_dephaseDiag [Fintype d] [DecidableEq d] (ρ : Matrix d d ℂ) :
    (dephaseDiag ρ).trace = ρ.trace := by
  simp [dephaseDiag_def, Matrix.trace]

theorem isDensityMatrix_dephaseDiag [Fintype d] [DecidableEq d]
    {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) :
    (dephaseDiag ρ).IsDensityMatrix := by
  rw [isDensityMatrix_iff]
  refine ⟨?_, (trace_dephaseDiag ρ).trans hρ.trace⟩
  rw [dephaseDiag_def, posSemidef_diagonal_iff]
  intro i
  exact hρ.posSemidef.diag_nonneg

private lemma cfc_diagonal_ofReal {n : Type*} [Fintype n] [DecidableEq n]
    (f : ℝ → ℝ) (a : n → ℝ) :
    cfc f (Matrix.diagonal fun i ↦ (a i : ℂ)) = Matrix.diagonal fun i ↦ (f (a i) : ℂ) := by
  let D : Matrix n n ℂ := Matrix.diagonal fun i ↦ (a i : ℂ)
  have hD : D.IsHermitian := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [D]
    · simp [D, hij, Ne.symm hij]
  ext i j
  have heig : D.toEuclideanLin (EuclideanSpace.single j (1 : ℂ)) =
      (a j : ℂ) • EuclideanSpace.single j (1 : ℂ) := by
    ext k
    simp only [toLpLin_apply, PiLp.smul_apply, smul_eq_mul, D]
    rw [mulVec_diagonal, PiLp.single_apply]
    by_cases hkj : k = j
    · subst hkj
      simp
    · simp [hkj]
  have hcfc := hD.toEuclideanLin_cfc_apply_of_apply_eq_smul f heig
  have hij_eq : cfc f D i j = (cfc f D).toEuclideanLin (EuclideanSpace.single j (1 : ℂ)) i := by
    simp [toLpLin_apply, mulVec_single]
  rw [hij_eq, hcfc]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

private lemma eq_zero_of_posSemidef_diag_eq_zero [Finite d]
    {ρ : Matrix d d ℂ} (hρ : ρ.PosSemidef) {i : d} (hii : ρ i i = 0) (j : d) :
    ρ i j = 0 := by
  have := Fintype.ofFinite d
  classical
  by_contra hij
  have hnsq : 0 < Complex.normSq (ρ i j) := Complex.normSq_pos.mpr hij
  let r : ℝ := ((ρ j j).re + 1) / (2 * Complex.normSq (ρ i j))
  let c : ℂ := -((r : ℂ) * ρ i j)
  let v : d → ℂ := fun k ↦ (if k = i then c else 0) + (if k = j then 1 else 0)
  have hre : 0 ≤ Complex.re (star v ⬝ᵥ (ρ *ᵥ v)) := hρ.re_dotProduct_nonneg v
  have hji : ρ j i = star (ρ i j) := (hρ.isHermitian.apply j i).symm
  have hquad :
      star v ⬝ᵥ (ρ *ᵥ v) =
        star c * c * ρ i i + star c * ρ i j + c * ρ j i + ρ j j := by
    have hmulv (k : d) : (ρ *ᵥ v) k = c * ρ k i + ρ k j := by
      simp only [v, mulVec, dotProduct, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]
      ring
    have hstarv (k : d) :
        star (v k) = (if k = i then star c else 0) + (if k = j then 1 else 0) := by
      simp only [v, star_add, apply_ite star, star_one, star_zero]
    simp only [dotProduct, Pi.star_apply, hmulv, hstarv, add_mul, Finset.sum_add_distrib, ite_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, one_mul]
    ring
  rw [hquad, hii, hji] at hre
  have hre_calc :
      Complex.re (star c * c * 0 + star c * ρ i j + c * star (ρ i j) + ρ j j) = -1 := by
    have h1 : star c * ρ i j = -((r * Complex.normSq (ρ i j) : ℝ) : ℂ) := by
      dsimp only [c]
      rw [star_neg, star_mul, Complex.star_def, Complex.conj_ofReal, neg_mul,
        mul_comm ((starRingEnd ℂ) (ρ i j)) (r : ℂ), mul_assoc,
        mul_comm ((starRingEnd ℂ) (ρ i j)) (ρ i j), Complex.mul_conj, ← Complex.ofReal_mul]
    have h2 : c * star (ρ i j) = -((r * Complex.normSq (ρ i j) : ℝ) : ℂ) := by
      dsimp only [c]
      rw [Complex.star_def, neg_mul, mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul]
    rw [mul_zero, zero_add, h1, h2]
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re]
    have h2r : 2 * r * Complex.normSq (ρ i j) = (ρ j j).re + 1 := by
      dsimp only [r]
      have hden : 2 * Complex.normSq (ρ i j) ≠ 0 := by positivity
      field_simp [hden]
    linarith
  linarith

private lemma ker_dephaseDiag_le [Fintype d] [DecidableEq d]
    {ρ : Matrix d d ℂ} (hρ : ρ.PosSemidef) :
    LinearMap.ker (dephaseDiag ρ).mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
  intro x hx
  rw [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
  ext i
  rw [mulVec, dotProduct, Pi.zero_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hxj : ρ j j * x j = 0 := by
    have := congrFun hx j
    rw [dephaseDiag_def, mulVec_diagonal] at this
    exact this
  rcases mul_eq_zero.mp hxj with hj0 | hx0
  · have hij0 : ρ i j = 0 := by
      simpa [eq_zero_of_posSemidef_diag_eq_zero hρ hj0 i] using (hρ.isHermitian.apply i j).symm
    rw [hij0, zero_mul]
  · rw [hx0, mul_zero]

/-- Relative entropy of coherence `C_rel.ent(ρ) = S(Δ(ρ)) - S(ρ)` in the computational basis. -/
def relativeEntropyOfCoherence [Fintype d] [DecidableEq d] (ρ : Matrix d d ℂ) : ℝ :=
  (dephaseDiag ρ).vonNeumannEntropy - ρ.vonNeumannEntropy

theorem relativeEntropyOfCoherence_def [Fintype d] [DecidableEq d] (ρ : Matrix d d ℂ) :
    relativeEntropyOfCoherence ρ =
      (dephaseDiag ρ).vonNeumannEntropy - ρ.vonNeumannEntropy := by rfl

/-- The relative entropy of coherence equals the Umegaki relative entropy `D(ρ ‖ Δ(ρ))` with
respect to the dephased state `Δ(ρ)`. -/
theorem relativeEntropyOfCoherence_eq_relativeEntropy [Fintype d] [DecidableEq d]
    {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) :
    ((relativeEntropyOfCoherence ρ : ℝ) : EReal) =
      Matrix.relativeEntropy ρ (dephaseDiag ρ) := by
  have hker : LinearMap.ker (dephaseDiag ρ).mulVecLin ≤ LinearMap.ker ρ.mulVecLin :=
    ker_dephaseDiag_le hρ.posSemidef
  rw [hρ.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker, EReal.coe_eq_coe_iff,
    relativeEntropyOfCoherence_def]
  let a : d → ℝ := fun i ↦ (ρ i i).re
  have ha_eq : ∀ i, ((a i : ℝ) : ℂ) = ρ i i := fun i ↦ by
    have h0 : 0 ≤ ρ i i := hρ.posSemidef.diag_nonneg
    exact Complex.ext rfl (by simp [(Complex.nonneg_iff.mp h0).2])
  have hdiag : dephaseDiag ρ = Matrix.diagonal fun i ↦ (a i : ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [dephaseDiag_apply, hij, ha_eq]
  have hlog :
      RCLike.re (ρ * cfc Real.log (dephaseDiag ρ)).trace =
        ∑ i, a i * Real.log (a i) := by
    rw [hdiag, cfc_diagonal_ofReal, trace, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [diag_apply, mul_diagonal, ← ha_eq i, ← Complex.ofReal_mul]
    exact RCLike.ofReal_re _
  have hent :
      (dephaseDiag ρ).vonNeumannEntropy = -∑ i, a i * Real.log (a i) := by
    rw [vonNeumannEntropy_def, hdiag, cfc_diagonal_ofReal, trace_diagonal, map_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.negMulLog_eq_neg]
  linarith

/-- Nonnegativity of the relative entropy of coherence for density matrices. -/
theorem relativeEntropyOfCoherence_nonneg [Fintype d] [DecidableEq d]
    {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) :
    0 ≤ relativeEntropyOfCoherence ρ := by
  have hnn := hρ.relativeEntropy_nonneg (isDensityMatrix_dephaseDiag hρ)
  rw [← relativeEntropyOfCoherence_eq_relativeEntropy hρ, ← EReal.coe_zero,
    EReal.coe_le_coe_iff] at hnn
  exact hnn

/-- Variational optimality of dephasing: `D(ρ ‖ Δ(ρ)) ≤ D(ρ ‖ δ)` for every diagonal density
matrix `δ = Matrix.diagonal p`. -/
theorem relativeEntropyOfCoherence_le_relativeEntropy_diagonal [Fintype d] [DecidableEq d]
    {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) {p : d → ℂ}
    (hδ : (Matrix.diagonal p).IsDensityMatrix) :
    ((relativeEntropyOfCoherence ρ : ℝ) : EReal) ≤
      Matrix.relativeEntropy ρ (Matrix.diagonal p) := by
  by_cases hker :
      LinearMap.ker (Matrix.diagonal p).mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · have hkerΔ :
        LinearMap.ker (Matrix.diagonal p).mulVecLin ≤
          LinearMap.ker (dephaseDiag ρ).mulVecLin := by
      intro x hx
      rw [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
      ext i
      have hxi : p i * x i = 0 := by
        have := congrFun hx i
        rwa [mulVec_diagonal] at this
      rcases mul_eq_zero.mp hxi with hp0 | hx0
      · have hpi : (Matrix.diagonal p : Matrix d d ℂ) *ᵥ Pi.single i 1 = 0 := by
          ext j
          by_cases hij : j = i <;> simp [hij, hp0]
        have hρi : ρ *ᵥ Pi.single i 1 = 0 := hker (LinearMap.mem_ker.mpr hpi)
        have hρii : ρ i i = 0 := by
          have := congrFun hρi i
          rw [mulVec_single] at this
          simpa using this
        rw [dephaseDiag_def, mulVec_diagonal]
        simp [hρii]
      · rw [dephaseDiag_def, mulVec_diagonal]
        simp [hx0]
    let a : d → ℝ := fun i ↦ (ρ i i).re
    have ha_eq : ∀ i, ((a i : ℝ) : ℂ) = ρ i i := fun i ↦ by
      have h0 : 0 ≤ ρ i i := hρ.posSemidef.diag_nonneg
      exact Complex.ext rfl (by simp [(Complex.nonneg_iff.mp h0).2])
    let b : d → ℝ := fun i ↦ (p i).re
    have hb_eq : ∀ i, ((b i : ℝ) : ℂ) = p i := fun i ↦ by
      have h0 : 0 ≤ p i := by simpa using hδ.posSemidef.diag_nonneg (i := i)
      exact Complex.ext rfl (by simp [(Complex.nonneg_iff.mp h0).2])
    have hdiag_δ : Matrix.diagonal p = Matrix.diagonal fun i ↦ (b i : ℂ) := by
      ext i j
      by_cases hij : i = j <;> simp [hij, hb_eq]
    have hdiag_Δ : dephaseDiag ρ = Matrix.diagonal fun i ↦ (a i : ℂ) := by
      ext i j
      by_cases hij : i = j <;> simp [dephaseDiag_apply, hij, ha_eq]
    have hlog_eq :
        RCLike.re (ρ * cfc Real.log (Matrix.diagonal p)).trace =
          RCLike.re (dephaseDiag ρ * cfc Real.log (Matrix.diagonal p)).trace := by
      rw [hdiag_δ, cfc_diagonal_ofReal, hdiag_Δ, trace, trace, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [diag_apply, mul_diagonal, diagonal_apply_eq, ← ha_eq i]
    have hΔδ :
        Matrix.relativeEntropy (dephaseDiag ρ) (Matrix.diagonal p) =
          ((-(dephaseDiag ρ).vonNeumannEntropy -
            RCLike.re (dephaseDiag ρ * cfc Real.log (Matrix.diagonal p)).trace : ℝ) : EReal) :=
      (isDensityMatrix_dephaseDiag hρ).isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub
        hkerΔ
    have hρδ :
        Matrix.relativeEntropy ρ (Matrix.diagonal p) =
          ((-ρ.vonNeumannEntropy -
            RCLike.re (ρ * cfc Real.log (Matrix.diagonal p)).trace : ℝ) : EReal) :=
      hρ.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker
    have hnn := (isDensityMatrix_dephaseDiag hρ).relativeEntropy_nonneg hδ
    rw [hΔδ, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hnn
    rw [hρδ, hlog_eq, EReal.coe_le_coe_iff, relativeEntropyOfCoherence_def]
    linarith
  · rw [relativeEntropy_of_not_ker_le hker]
    exact le_top

end Coherence

section MeasurementEntropy

open scoped InnerProductSpace

/-- Shannon measurement entropy `H_b(ρ) = -∑ k, ⟨b_k|ρ|b_k⟩ log ⟨b_k|ρ|b_k⟩` of `ρ` with respect to
an orthonormal basis `b`. -/
def measurementEntropy {d : Type*} [Fintype d] [DecidableEq d]
    (b : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)) (ρ : Matrix d d ℂ) : ℝ :=
  ∑ k : d, Real.negMulLog (RCLike.re ⟪b k, ρ.toEuclideanLin (b k)⟫_ℂ)

theorem measurementEntropy_def {d : Type*} [Fintype d] [DecidableEq d]
    (b : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)) (ρ : Matrix d d ℂ) :
    measurementEntropy b ρ =
      ∑ k : d, Real.negMulLog (RCLike.re ⟪b k, ρ.toEuclideanLin (b k)⟫_ℂ) := rfl

private lemma sum_inner_toEuclideanLin_basis_eq_trace {d : Type*} [Fintype d] [DecidableEq d]
    (b : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)) (ρ : Matrix d d ℂ) :
    ∑ k : d, ⟪b k, ρ.toEuclideanLin (b k)⟫_ℂ = ρ.trace := by
  let e := EuclideanSpace.basisFun d ℂ
  have he1 (x k : d) : ⟪e x, b k⟫_ℂ = (b k).ofLp x := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact (Finset.sum_eq_single_of_mem x (Finset.mem_univ _) fun y _ hy ↦ by simp [e, hy]).trans
      (by simp [e])
  have hterm (k : d) : ⟪b k, ρ.toEuclideanLin (b k)⟫_ℂ =
      ∑ r : d, ∑ c : d, ρ r c * (⟪e c, b k⟫_ℂ * ⟪b k, e r⟫_ℂ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, dotProduct]
    simp only [toLpLin_apply, mulVec, dotProduct, Finset.mul_sum, Pi.star_apply]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    rw [he1 c k, ← inner_conj_symm (b k) (e r), he1 r k, RCLike.star_def]; ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
  have hparseval (r c : d) : (∑ k : d, ρ r c * (⟪e c, b k⟫_ℂ * ⟪b k, e r⟫_ℂ)) =
      ρ r c * (if c = r then (1 : ℂ) else 0) := by
    rw [← Finset.mul_sum, b.sum_inner_mul_inner (e c) (e r), e.inner_eq_ite]
  simp_rw [hparseval, Matrix.trace]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  exact (Finset.sum_eq_single_of_mem r (Finset.mem_univ _) fun c _ hc ↦ by simp [hc]).trans
    (by simp)

/-- Measurement entropy of a density matrix in any orthonormal basis is nonnegative. -/
theorem measurementEntropy_nonneg {d : Type*} [Fintype d] [DecidableEq d]
    (b : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)) {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) :
    0 ≤ measurementEntropy b ρ := by
  have hre : ∑ k : d, RCLike.re ⟪b k, ρ.toEuclideanLin (b k)⟫_ℂ = 1 := by
    have h := congrArg RCLike.re (sum_inner_toEuclideanLin_basis_eq_trace b ρ)
    rwa [map_sum, hρ.re_trace] at h
  have hnn : ∀ k : d, 0 ≤ RCLike.re ⟪b k, ρ.toEuclideanLin (b k)⟫_ℂ := fun k ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simpa [toLpLin_apply] using hρ.posSemidef.re_dotProduct_nonneg (b k).ofLp
  have hle : ∀ k : d, RCLike.re ⟪b k, ρ.toEuclideanLin (b k)⟫_ℂ ≤ 1 := fun k ↦
    hre ▸ Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ k)
  exact Finset.sum_nonneg fun k _ ↦ Real.negMulLog_nonneg (hnn k) (hle k)

/-- Measurement entropy in the computational basis equals `S(dephaseDiag ρ)`. -/
theorem measurementEntropy_basisFun_eq_vonNeumannEntropy_dephaseDiag
    {d : Type*} [Fintype d] [DecidableEq d] {ρ : Matrix d d ℂ} (hρ : ρ.IsHermitian) :
    measurementEntropy (EuclideanSpace.basisFun d ℂ) ρ = (dephaseDiag ρ).vonNeumannEntropy := by
  let b := EuclideanSpace.basisFun d ℂ
  have hdiag : dephaseDiag ρ = Matrix.diagonal fun k : d ↦ ((RCLike.re (ρ k k) : ℝ) : ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have h := hρ.apply i i
      simp only [RCLike.star_def, Complex.ext_iff, Complex.conj_im] at h
      simp only [dephaseDiag_apply, ↓reduceIte, diagonal_apply_eq]
      exact Complex.ext rfl (by simp; linarith [h.2])
    · simp [dephaseDiag_apply, hij]
  have hinner (k : d) : ⟪b k, ρ.toEuclideanLin (b k)⟫_ℂ = ρ k k := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, dotProduct]
    simp only [toLpLin_apply, mulVec, dotProduct, b]
    exact (Finset.sum_eq_single_of_mem k (Finset.mem_univ _) fun x _ hx ↦ by
      simp [PiLp.single_apply, hx]).trans (by simp [Finset.sum_ite_eq'])
  rw [measurementEntropy_def, vonNeumannEntropy_def, hdiag, cfc_diagonal_ofReal, trace_diagonal,
    map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hinner k]; exact (RCLike.ofReal_re _).symm

end MeasurementEntropy

end EntropicMeasures

end Papers.arxiv_2506_11741
