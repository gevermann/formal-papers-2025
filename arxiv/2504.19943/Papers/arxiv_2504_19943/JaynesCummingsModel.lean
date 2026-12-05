module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: İsmail Burak Ateş, Şengül Kuru, Javier
   Negro, "SUSY hierarchies of Jaynes-Cummings Hamiltonians with different detuning parameters",
   arXiv:2504.19943v2, https://arxiv.org/abs/2504.19943v2, DOI:
   https://doi.org/10.1088/1402-4896/adf5fd. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2504_19943.MatrixDarboux

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The Jaynes-Cummings Hamiltonian, Physical and Nonphysical Spectra, and Differential Realization

This module formalizes the Jaynes-Cummings Hamiltonian and its algebraic, spectral, and
differential-operator properties from Sections 2 and 3 of `arXiv:2504.19943v2`.

## Main declarations

* `atomExcitedKet`, `atomGroundKet`,
  `tensorOpSchwartz`: two-level atomic kets and tensor-product operators on
  `SpinorSchwartz`.
* `physicalJCOp`, `jcSchwartzOp`, `jcSmoothOp`:
  the dimensional Hamiltonian `H_JC` of Eq (2.1) and its dimensionless reduction `H_JC(δ, λ)` on
  `SpinorSchwartz` and `SpinorSmooth Ω` (Eqs (2.2)–(2.5)).
* `excitationNumberSchwartzOp`, `excitationNumberSmoothOp`,
  `vnSubmoduleSchwartz`: the excitation-number symmetry `N_e` (`[H_JC, N_e] = 0`),
  `L²` formal self-adjointness, and exact identification of the invariant subspaces `Vₙ` with the
  `n`-eigenspaces of `N_e`.
* `physGroundEnergy`, `physGroundSchwartz`,
  `physEnergy`, `physStateSchwartz`: physical eigenstates and
  eigenvalues of Eq (2.12), their pairwise `L²` orthogonality, and Hilbert-space completeness in
  `SpinorLp` for `λ ≠ 0`.
* `nonphysGroundSmooth`, `nonphysRad`,
  `nonphysEnergy`, `nonphysStateSmooth`: nonphysical eigenstates and
  eigenvalues in `𝒲_{-n}` (Eqs (2.13)–(2.14)), characterizing the real nonphysical spectrum
  `n λ² ≤ δ²`.
* `jcPotential`, `jcSmoothOp_eq_darbouxBaseHamiltonian`:
  differential-operator equivalence of `H_JC` with the Section 3 matrix Hamiltonian
  (Eqs (3.1)–(3.3)).

## Source correspondence

* Section 2 (`25_JC_13august_arxiv_V2.tex`, lines 105–248):
  * Tensor notation (lines 116–146): `atomExcitedKet`, `atomGroundKet`, `tensorOpSchwartz_sigmaX`.
  * Eqs (2.1)–(2.5):
    `physicalJCOp`, `physicalJCOp_eq_mat_num`, `physicalJCOp_eq_detuned_shift`,
    `physicalJCOp_eq_jcSchwartzOp`.
* Section 2.2 (`25_JC_13august_arxiv_V2.tex`, lines 321–413):
  * Eq (2.11): `vnSubmoduleSchwartz`, `vnSubmoduleSchwartz_eq_eigenspace`,
    `jcSchwartzOp_mem_vnSubmoduleSchwartz`.
  * Eq (2.12): `physGroundEnergy`, `physGroundSchwartz`,
    `jcSchwartzOp_physGroundSchwartz`, `physEnergy`, `physStateSchwartz`,
    `jcSchwartzOp_physStateSchwartz`, `inner_toSpinorLp_physState_eq_zero`,
    `topologicalClosure_span_phys_eq_top`.
  * Eqs (2.13)–(2.14): `wnZeroSubmoduleSmooth`, `wnSubmoduleSmooth`,
    `nonphysGroundSmooth`, `jcSmoothOp_nonphysGroundSmooth`, `nonphysStateSmooth`,
    `jcSmoothOp_nonphysStateSmooth`, `nonphysEnergy_im_eq_zero_iff`.
* Section 3 (`25_JC_13august_arxiv_V2.tex`, lines 417–465):
  * Eqs (3.1)–(3.3): `jcPotential`, `jcSmoothOp_eq_darbouxBaseHamiltonian`.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Matrix SchwartzMap SmoothMap TopologicalSpace
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2504_19943

/-! ### 1. Kets, Tensor Operators, and Physical Jaynes-Cummings Hamiltonian (Eqs. (2.1)–(2.5)) -/

section Hamiltonian

/-- Atomic excited ket `|e⟩ ⊗ ψ = (ψ, 0)^T` in `SpinorSchwartz`. -/
def atomExcitedKet (ψ : 𝓢(ℝ, ℂ)) : SpinorSchwartz :=
  spinorVec ψ 0

theorem atomExcitedKet_def (ψ : 𝓢(ℝ, ℂ)) : atomExcitedKet ψ = spinorVec ψ 0 :=
  rfl

@[simp, grind =]
theorem atomExcitedKet_zero (ψ : 𝓢(ℝ, ℂ)) : atomExcitedKet ψ 0 = ψ :=
  rfl

@[simp, grind =]
theorem atomExcitedKet_one (ψ : 𝓢(ℝ, ℂ)) : atomExcitedKet ψ 1 = 0 :=
  rfl

/-- Atomic ground ket `|g⟩ ⊗ ψ = (0, ψ)^T` in `SpinorSchwartz`. -/
def atomGroundKet (ψ : 𝓢(ℝ, ℂ)) : SpinorSchwartz :=
  spinorVec 0 ψ

theorem atomGroundKet_def (ψ : 𝓢(ℝ, ℂ)) : atomGroundKet ψ = spinorVec 0 ψ :=
  rfl

@[simp, grind =]
theorem atomGroundKet_zero (ψ : 𝓢(ℝ, ℂ)) : atomGroundKet ψ 0 = 0 :=
  rfl

@[simp, grind =]
theorem atomGroundKet_one (ψ : 𝓢(ℝ, ℂ)) : atomGroundKet ψ 1 = ψ :=
  rfl

/-- Tensor-product operator `A ⊗ T` acting on `SpinorSchwartz` via matrix entries `A i j • T`. -/
def tensorOpSchwartz (A : Matrix (Fin 2) (Fin 2) ℂ)
    (T : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) : SpinorSchwartz →L[ℂ] SpinorSchwartz :=
  matOpCLM (Matrix.of fun i j ↦ A i j • T)

theorem tensorOpSchwartz_def (A : Matrix (Fin 2) (Fin 2) ℂ) (T : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) :
    tensorOpSchwartz A T = matOpCLM (Matrix.of fun i j ↦ A i j • T) :=
  rfl

@[simp, grind =]
theorem tensorOpSchwartz_apply (A : Matrix (Fin 2) (Fin 2) ℂ)
    (T : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) (u : SpinorSchwartz) (i : Fin 2) :
    tensorOpSchwartz A T u i = ∑ j : Fin 2, A i j • T (u j) := by
  rw [tensorOpSchwartz_def, matOpCLM_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- Explicit `2 × 2` operator-matrix representation `σₓ ⊗ T = (0, T; T, 0)`. -/
theorem tensorOpSchwartz_sigmaX (T : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) :
    tensorOpSchwartz sigmaX T = matOpCLM (mat2 0 T T 0) := by
  rw [tensorOpSchwartz_def]
  congr 1
  apply mat2_ext <;> simp [sigmaX_def]

@[simp]
theorem tensorOpSchwartz_sigmaX_atomExcitedKet (T : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) (ψ : 𝓢(ℝ, ℂ)) :
    tensorOpSchwartz sigmaX T (atomExcitedKet ψ) = atomGroundKet (T ψ) := by
  ext i x
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    simp [Fin.sum_univ_two, sigmaX_def]

@[simp]
theorem tensorOpSchwartz_sigmaX_atomGroundKet (T : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) (ψ : 𝓢(ℝ, ℂ)) :
    tensorOpSchwartz sigmaX T (atomGroundKet ψ) = atomExcitedKet (T ψ) := by
  ext i x
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    simp [Fin.sum_univ_two, sigmaX_def]

/-- Dimensional Jaynes-Cummings Hamiltonian
`H_JC = (ħ ω₀ / 2) σ_z + ħ ω a⁺ a⁻ σ₀ + ħ μ (σ₋ a⁺ + σ₊ a⁻)` on `SpinorSchwartz`. -/
def physicalJCOp (hbar ω₀ ω μ : ℂ) : SpinorSchwartz →L[ℂ] SpinorSchwartz :=
  (hbar * ω₀ / 2) • tensorOpSchwartz sigmaZ (ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) +
    (hbar * ω) • tensorOpSchwartz sigma0 numberSchwartzCLM +
    (hbar * μ) •
      (tensorOpSchwartz sigmaMinus creatSchwartzCLM +
        tensorOpSchwartz sigmaPlus annihSchwartzCLM)

theorem physicalJCOp_def (hbar ω₀ ω μ : ℂ) :
    physicalJCOp hbar ω₀ ω μ =
      (hbar * ω₀ / 2) • tensorOpSchwartz sigmaZ (ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) +
        (hbar * ω) • tensorOpSchwartz sigma0 numberSchwartzCLM +
        (hbar * μ) •
          (tensorOpSchwartz sigmaMinus creatSchwartzCLM +
            tensorOpSchwartz sigmaPlus annihSchwartzCLM) :=
  rfl

/-- Explicit `2 × 2` operator-matrix form of `physicalJCOp`:
`(ħ ω a⁺ a⁻ + ħ ω₀ / 2, ħ μ a⁻; ħ μ a⁺, ħ ω a⁺ a⁻ - ħ ω₀ / 2)`. -/
theorem physicalJCOp_eq_mat_num (hbar ω₀ ω μ : ℂ) :
    physicalJCOp hbar ω₀ ω μ =
      matOpCLM
        (mat2 ((hbar * ω) • numberSchwartzCLM + (hbar * ω₀ / 2) •
            ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))
          ((hbar * μ) • annihSchwartzCLM)
          ((hbar * μ) • creatSchwartzCLM)
          ((hbar * ω) • numberSchwartzCLM - (hbar * ω₀ / 2) •
            ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))) := by
  ext1 u
  refine funext fun i ↦ ?_
  rw [physicalJCOp_def]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp only [add_apply, smul_apply, tensorOpSchwartz_apply, matOpCLM_apply, Fin.sum_univ_two,
      mat2_00, mat2_01, sigmaZ_def, sigma0_def, sigmaMinus_def, sigmaPlus_def,
      ContinuousLinearMap.id_apply, Pi.add_apply, Pi.smul_apply]
    ext x
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  · simp only [add_apply, sub_apply, smul_apply, tensorOpSchwartz_apply, matOpCLM_apply,
      Fin.sum_univ_two, mat2_10, mat2_11, sigmaZ_def, sigma0_def, sigmaMinus_def, sigmaPlus_def,
      ContinuousLinearMap.id_apply, Pi.add_apply, Pi.smul_apply]
    ext x
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
    ring

/-- Operator matrix of the dimensionless Jaynes-Cummings Hamiltonian `H_JC(δ, λ)` on `𝓢(ℝ, ℂ)²`. -/
def jcSchwartzMat (δ lam : ℂ) : Matrix (Fin 2) (Fin 2) (𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) :=
  mat2
    (antiNumberSchwartzCLM + δ • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))
    (lam • annihSchwartzCLM)
    (lam • creatSchwartzCLM)
    (numberSchwartzCLM - δ • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))

theorem jcSchwartzMat_def (δ lam : ℂ) :
    jcSchwartzMat δ lam =
      mat2
        (antiNumberSchwartzCLM + δ • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))
        (lam • annihSchwartzCLM)
        (lam • creatSchwartzCLM)
        (numberSchwartzCLM - δ • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) :=
  rfl

/-- Dimensionless Jaynes-Cummings Hamiltonian `H_JC(δ, λ)` on `SpinorSchwartz`. -/
def jcSchwartzOp (δ lam : ℂ) : SpinorSchwartz →L[ℂ] SpinorSchwartz :=
  matOpCLM (jcSchwartzMat δ lam)

theorem jcSchwartzOp_def (δ lam : ℂ) :
    jcSchwartzOp δ lam = matOpCLM (jcSchwartzMat δ lam) :=
  rfl

@[simp, grind =]
theorem jcSchwartzOp_apply_zero (δ lam : ℂ) (u : SpinorSchwartz) :
    jcSchwartzOp δ lam u 0 =
      antiNumberSchwartzCLM (u 0) + δ • u 0 + lam • annihSchwartzCLM (u 1) := by
  rw [jcSchwartzOp_def, jcSchwartzMat_def, matOpCLM_apply, Fin.sum_univ_two]
  simp

@[simp, grind =]
theorem jcSchwartzOp_apply_one (δ lam : ℂ) (u : SpinorSchwartz) :
    jcSchwartzOp δ lam u 1 =
      lam • creatSchwartzCLM (u 0) + (numberSchwartzCLM (u 1) - δ • u 1) := by
  rw [jcSchwartzOp_def, jcSchwartzMat_def, matOpCLM_apply, Fin.sum_univ_two]
  simp

/-- Operator matrix of `H_JC(δ, λ)` on `SmoothMap Ω ℂ`. -/
def jcSmoothMat (Ω : Opens ℝ) (δ lam : ℂ) :
    Matrix (Fin 2) (Fin 2) (SmoothMap Ω ℂ →L[ℂ] SmoothMap Ω ℂ) :=
  mat2
    (antiNumberSmoothCLM Ω + δ • ContinuousLinearMap.id ℂ (SmoothMap Ω ℂ))
    (lam • annihSmoothCLM Ω)
    (lam • creatSmoothCLM Ω)
    (numberSmoothCLM Ω - δ • ContinuousLinearMap.id ℂ (SmoothMap Ω ℂ))

theorem jcSmoothMat_def (Ω : Opens ℝ) (δ lam : ℂ) :
    jcSmoothMat Ω δ lam =
      mat2
        (antiNumberSmoothCLM Ω + δ • ContinuousLinearMap.id ℂ (SmoothMap Ω ℂ))
        (lam • annihSmoothCLM Ω)
        (lam • creatSmoothCLM Ω)
        (numberSmoothCLM Ω - δ • ContinuousLinearMap.id ℂ (SmoothMap Ω ℂ)) :=
  rfl

/-- Dimensionless Jaynes-Cummings Hamiltonian `H_JC(δ, λ)` acting on `SpinorSmooth Ω`. -/
def jcSmoothOp (Ω : Opens ℝ) (δ lam : ℂ) : SpinorSmooth Ω →L[ℂ] SpinorSmooth Ω :=
  matOpCLM (jcSmoothMat Ω δ lam)

theorem jcSmoothOp_def (Ω : Opens ℝ) (δ lam : ℂ) :
    jcSmoothOp Ω δ lam = matOpCLM (jcSmoothMat Ω δ lam) :=
  rfl

@[simp, grind =]
theorem jcSmoothOp_apply_zero (Ω : Opens ℝ) (δ lam : ℂ) (u : SpinorSmooth Ω) :
    jcSmoothOp Ω δ lam u 0 =
      antiNumberSmoothCLM Ω (u 0) + δ • u 0 + lam • annihSmoothCLM Ω (u 1) := by
  rw [jcSmoothOp_def, jcSmoothMat_def, matOpCLM_apply, Fin.sum_univ_two]
  simp

@[simp, grind =]
theorem jcSmoothOp_apply_one (Ω : Opens ℝ) (δ lam : ℂ) (u : SpinorSmooth Ω) :
    jcSmoothOp Ω δ lam u 1 =
      lam • creatSmoothCLM Ω (u 0) + (numberSmoothCLM Ω (u 1) - δ • u 1) := by
  rw [jcSmoothOp_def, jcSmoothMat_def, matOpCLM_apply, Fin.sum_univ_two]
  simp

/-- `toSpinorSmoothTopCLM` intertwines `jcSchwartzOp δ λ` with `jcSmoothOp ⊤ δ λ`. -/
@[simp]
theorem toSpinorSmoothTopCLM_jcSchwartzOp (δ lam : ℂ) (u : SpinorSchwartz) :
    toSpinorSmoothTopCLM (jcSchwartzOp δ lam u) = jcSmoothOp ⊤ δ lam (toSpinorSmoothTopCLM u) := by
  refine funext fun i ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    simp [map_add, map_sub, map_smul]

/-- Using `[a⁻, a⁺] = 1`, `physicalJCOp` rewrites in terms of `a⁻ a⁺`, `β = ħ μ`,
`α = ħ (ω₀ - ω)`, and the constant scalar offset `-(ħ ω / 2) σ₀`. -/
theorem physicalJCOp_eq_detuned_shift (hbar ω₀ ω μ : ℂ) :
    let β := hbar * μ
    let α := hbar * (ω₀ - ω)
    physicalJCOp hbar ω₀ ω μ =
      matOpCLM
        (mat2 ((hbar * ω) • antiNumberSchwartzCLM + (α / 2) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))
          (β • annihSchwartzCLM)
          (β • creatSchwartzCLM)
          ((hbar * ω) • numberSchwartzCLM - (α / 2) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))) -
        (hbar * ω / 2) • ContinuousLinearMap.id ℂ SpinorSchwartz := by
  intro β α
  rw [physicalJCOp_eq_mat_num]
  ext1 u
  refine funext fun i ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp only [matOpCLM_apply, Fin.sum_univ_two, mat2_00, mat2_01, sub_apply, add_apply,
      smul_apply, ContinuousLinearMap.id_apply, Pi.sub_apply, Pi.smul_apply,
      antiNumberSchwartzCLM_eq_numberSchwartzCLM_add_one]
    ext x
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, α, β]
    ring
  · simp only [matOpCLM_apply, Fin.sum_univ_two, mat2_10, mat2_11, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, Pi.sub_apply, Pi.smul_apply]
    ext x
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, α, β]
    ring

/-- Modulo the constant energy offset `-(ħ ω / 2) σ₀`, for `ħ ≠ 0` and `ω ≠ 0`,
`physicalJCOp` equals `(ħ ω) • jcSchwartzOp δ λ` with `δ = (ω₀ - ω) / (2 ω)` and `λ = μ / ω`. -/
theorem physicalJCOp_eq_jcSchwartzOp {hbar ω₀ ω μ : ℂ} (hℏ : hbar ≠ 0) (hω : ω ≠ 0) :
    let β := hbar * μ
    let α := hbar * (ω₀ - ω)
    let lam := β / (hbar * ω)
    let δ := α / (2 * (hbar * ω))
    lam = μ / ω ∧ δ = (ω₀ - ω) / (2 * ω) ∧
      physicalJCOp hbar ω₀ ω μ + (hbar * ω / 2) • ContinuousLinearMap.id ℂ SpinorSchwartz =
        (hbar * ω) • jcSchwartzOp δ lam := by
  intro β α lam δ
  have hlam : lam = μ / ω := by
    dsimp [lam, β]
    field_simp [hℏ, hω]
  have hδ : δ = (ω₀ - ω) / (2 * ω) := by
    dsimp [δ, α]
    field_simp [hℏ, hω]
  refine ⟨hlam, hδ, ?_⟩
  have hdet := physicalJCOp_eq_detuned_shift hbar ω₀ ω μ
  have hdet' : physicalJCOp hbar ω₀ ω μ +
      (hbar * ω / 2) • ContinuousLinearMap.id ℂ SpinorSchwartz =
      matOpCLM
        (mat2 ((hbar * ω) • antiNumberSchwartzCLM + (α / 2) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))
          (β • annihSchwartzCLM)
          (β • creatSchwartzCLM)
          ((hbar * ω) • numberSchwartzCLM - (α / 2) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))) :=
    add_eq_of_eq_sub hdet
  rw [hdet']
  have hhw : hbar * ω ≠ 0 := mul_ne_zero hℏ hω
  ext1 u
  refine funext fun i ↦ ?_
  have h1 : (hbar * ω) * δ = α / 2 := by
    dsimp [δ]
    field_simp [hhw]
  have h2 : (hbar * ω) * lam = β := by
    dsimp [lam]
    field_simp [hhw]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp only [matOpCLM_apply, Fin.sum_univ_two, mat2_00, mat2_01, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, Pi.smul_apply, jcSchwartzOp_apply_zero]
    ext x
    simp only [add_apply, smul_apply, smul_eq_mul]
    linear_combination (u 0 x) * h1.symm + (annihSchwartzCLM (u 1) x) * h2.symm
  · simp only [matOpCLM_apply, Fin.sum_univ_two, mat2_10, mat2_11, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, Pi.smul_apply, jcSchwartzOp_apply_one]
    ext x
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
    linear_combination -(u 1 x) * h1.symm + (creatSchwartzCLM (u 0) x) * h2.symm

end Hamiltonian

/-! ### 2. Excitation Number `N_e`, `L²` Self-Adjointness, and Subspaces `Vₙ` (Eq. (2.11)) -/

section ExcitationNumber

/-- Operator matrix of the excitation number `N_e = diag(a⁻ a⁺, a⁺ a⁻)` on `𝓢(ℝ, ℂ)`. -/
def excitationNumberSchwartzMat : Matrix (Fin 2) (Fin 2) (𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) :=
  mat2 antiNumberSchwartzCLM 0 0 numberSchwartzCLM

/-- Excitation number operator `N_e = diag(a⁻ a⁺, a⁺ a⁻)` on `SpinorSchwartz`. -/
def excitationNumberSchwartzOp : SpinorSchwartz →L[ℂ] SpinorSchwartz :=
  matOpCLM excitationNumberSchwartzMat

theorem excitationNumberSchwartzOp_def :
    excitationNumberSchwartzOp = matOpCLM excitationNumberSchwartzMat :=
  rfl

@[simp, grind =]
theorem excitationNumberSchwartzOp_apply_zero (u : SpinorSchwartz) :
    excitationNumberSchwartzOp u 0 = antiNumberSchwartzCLM (u 0) := by
  rw [excitationNumberSchwartzOp_def, excitationNumberSchwartzMat, matOpCLM_apply, Fin.sum_univ_two]
  simp

@[simp, grind =]
theorem excitationNumberSchwartzOp_apply_one (u : SpinorSchwartz) :
    excitationNumberSchwartzOp u 1 = numberSchwartzCLM (u 1) := by
  rw [excitationNumberSchwartzOp_def, excitationNumberSchwartzMat, matOpCLM_apply, Fin.sum_univ_two]
  simp

/-- Operator matrix of `N_e = diag(a⁻ a⁺, a⁺ a⁻)` on `SmoothMap Ω ℂ`. -/
def excitationNumberSmoothMat (Ω : Opens ℝ) :
    Matrix (Fin 2) (Fin 2) (SmoothMap Ω ℂ →L[ℂ] SmoothMap Ω ℂ) :=
  mat2 (antiNumberSmoothCLM Ω) 0 0 (numberSmoothCLM Ω)

/-- Excitation number operator `N_e = diag(a⁻ a⁺, a⁺ a⁻)` on `SpinorSmooth Ω`. -/
def excitationNumberSmoothOp (Ω : Opens ℝ) : SpinorSmooth Ω →L[ℂ] SpinorSmooth Ω :=
  matOpCLM (excitationNumberSmoothMat Ω)

theorem excitationNumberSmoothOp_def (Ω : Opens ℝ) :
    excitationNumberSmoothOp Ω = matOpCLM (excitationNumberSmoothMat Ω) :=
  rfl

@[simp, grind =]
theorem excitationNumberSmoothOp_apply_zero (Ω : Opens ℝ) (u : SpinorSmooth Ω) :
    excitationNumberSmoothOp Ω u 0 = antiNumberSmoothCLM Ω (u 0) := by
  rw [excitationNumberSmoothOp_def, excitationNumberSmoothMat, matOpCLM_apply, Fin.sum_univ_two]
  simp

@[simp, grind =]
theorem excitationNumberSmoothOp_apply_one (Ω : Opens ℝ) (u : SpinorSmooth Ω) :
    excitationNumberSmoothOp Ω u 1 = numberSmoothCLM Ω (u 1) := by
  rw [excitationNumberSmoothOp_def, excitationNumberSmoothMat, matOpCLM_apply, Fin.sum_univ_two]
  simp

@[simp]
theorem toSpinorSmoothTopCLM_excitationNumberSchwartzOp (u : SpinorSchwartz) :
    toSpinorSmoothTopCLM (excitationNumberSchwartzOp u) =
      excitationNumberSmoothOp ⊤ (toSpinorSmoothTopCLM u) := by
  refine funext fun i ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp

private lemma antiNumberSmoothCLM_comp_annihSmoothCLM (Ω : Opens ℝ) :
    (antiNumberSmoothCLM Ω).comp (annihSmoothCLM Ω) =
      (annihSmoothCLM Ω).comp (numberSmoothCLM Ω) := by
  rw [antiNumberSmoothCLM_def, numberSmoothCLM_def, ContinuousLinearMap.comp_assoc]

private lemma numberSmoothCLM_comp_creatSmoothCLM (Ω : Opens ℝ) :
    (numberSmoothCLM Ω).comp (creatSmoothCLM Ω) =
      (creatSmoothCLM Ω).comp (antiNumberSmoothCLM Ω) := by
  rw [numberSmoothCLM_def, antiNumberSmoothCLM_def, ContinuousLinearMap.comp_assoc]

private lemma antiNumberSchwartzCLM_comp_annihSchwartzCLM :
    antiNumberSchwartzCLM.comp annihSchwartzCLM = annihSchwartzCLM.comp numberSchwartzCLM := by
  rw [antiNumberSchwartzCLM_def, numberSchwartzCLM_def, ContinuousLinearMap.comp_assoc]

private lemma numberSchwartzCLM_comp_creatSchwartzCLM :
    numberSchwartzCLM.comp creatSchwartzCLM = creatSchwartzCLM.comp antiNumberSchwartzCLM := by
  rw [numberSchwartzCLM_def, antiNumberSchwartzCLM_def, ContinuousLinearMap.comp_assoc]

/-- The Jaynes-Cummings Hamiltonian commutes with `N_e` on `SpinorSchwartz`: `[H_JC, N_e] = 0`. -/
theorem jcSchwartzOp_comm_excitationNumber (δ lam : ℂ) :
    (jcSchwartzOp δ lam).comp excitationNumberSchwartzOp =
      excitationNumberSchwartzOp.comp (jcSchwartzOp δ lam) := by
  ext1 u
  refine funext fun i ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · have h1 := congrArg (fun T : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) ↦ T (u 1))
      antiNumberSchwartzCLM_comp_annihSchwartzCLM
    simp only [ContinuousLinearMap.comp_apply] at h1
    simp only [ContinuousLinearMap.comp_apply, jcSchwartzOp_apply_zero,
      excitationNumberSchwartzOp_apply_zero, excitationNumberSchwartzOp_apply_one,
      map_add, map_smul, h1]
  · have h2 := congrArg (fun T : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) ↦ T (u 0))
      numberSchwartzCLM_comp_creatSchwartzCLM
    simp only [ContinuousLinearMap.comp_apply] at h2
    simp only [ContinuousLinearMap.comp_apply, jcSchwartzOp_apply_one,
      excitationNumberSchwartzOp_apply_zero, excitationNumberSchwartzOp_apply_one,
      map_add, map_sub, map_smul, h2]

/-- The Jaynes-Cummings Hamiltonian commutes with `N_e` on `SpinorSmooth Ω`: `[H_JC, N_e] = 0`. -/
theorem jcSmoothOp_comm_excitationNumber (Ω : Opens ℝ) (δ lam : ℂ) :
    (jcSmoothOp Ω δ lam).comp (excitationNumberSmoothOp Ω) =
      (excitationNumberSmoothOp Ω).comp (jcSmoothOp Ω δ lam) := by
  ext1 u
  refine funext fun i ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · have h1 := congrArg (fun T : SmoothMap Ω ℂ →L[ℂ] SmoothMap Ω ℂ ↦ T (u 1))
      (antiNumberSmoothCLM_comp_annihSmoothCLM Ω)
    simp only [ContinuousLinearMap.comp_apply] at h1
    simp only [ContinuousLinearMap.comp_apply, jcSmoothOp_apply_zero,
      excitationNumberSmoothOp_apply_zero, excitationNumberSmoothOp_apply_one,
      map_add, map_smul, h1]
  · have h2 := congrArg (fun T : SmoothMap Ω ℂ →L[ℂ] SmoothMap Ω ℂ ↦ T (u 0))
      (numberSmoothCLM_comp_creatSmoothCLM Ω)
    simp only [ContinuousLinearMap.comp_apply] at h2
    simp only [ContinuousLinearMap.comp_apply, jcSmoothOp_apply_one,
      excitationNumberSmoothOp_apply_zero, excitationNumberSmoothOp_apply_one,
      map_add, map_sub, map_smul, h2]

/-- `L²(ℝ; ℂ)²` formal self-adjointness of `excitationNumberSchwartzOp` on `SpinorSchwartz`. -/
theorem inner_toSpinorLp_excitationNumberSchwartzOp (u v : SpinorSchwartz) :
    inner ℂ (toSpinorLpCLM u) (toSpinorLpCLM (excitationNumberSchwartzOp v)) =
      inner ℂ (toSpinorLpCLM (excitationNumberSchwartzOp u)) (toSpinorLpCLM v) := by
  refine inner_toSpinorLp_matOpCLM excitationNumberSchwartzMat excitationNumberSchwartzMat ?_ u v
  intro i j f g
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · exact inner_toLp_antiNumberSchwartzCLM f g
  · simp [excitationNumberSchwartzMat]
  · simp [excitationNumberSchwartzMat]
  · exact inner_toLp_numberSchwartzCLM f g

/-- `L²(ℝ; ℂ)²` formal self-adjointness of `jcSchwartzOp (δ : ℝ) (λ : ℝ)` on `SpinorSchwartz`. -/
theorem inner_toSpinorLp_jcSchwartzOp (δ lam : ℝ) (u v : SpinorSchwartz) :
    inner ℂ (toSpinorLpCLM u) (toSpinorLpCLM (jcSchwartzOp (δ : ℂ) (lam : ℂ) v)) =
      inner ℂ (toSpinorLpCLM (jcSchwartzOp (δ : ℂ) (lam : ℂ) u)) (toSpinorLpCLM v) := by
  refine inner_toSpinorLp_matOpCLM (jcSchwartzMat (δ : ℂ) (lam : ℂ))
    (jcSchwartzMat (δ : ℂ) (lam : ℂ)) ?_ u v
  intro i j f g
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · simp only [jcSchwartzMat, mat2_00, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      map_add, map_smul, inner_add_right, inner_add_left, inner_smul_right, inner_smul_left,
      Complex.conj_ofReal, inner_toLp_antiNumberSchwartzCLM]
  · simp only [jcSchwartzMat, mat2_01, mat2_10, smul_apply, map_smul,
      inner_smul_right, inner_smul_left, Complex.conj_ofReal, inner_toLp_annihSchwartzCLM]
  · simp only [jcSchwartzMat, mat2_10, mat2_01, smul_apply, map_smul,
      inner_smul_right, inner_smul_left, Complex.conj_ofReal, inner_toLp_creatSchwartzCLM]
  · simp only [jcSchwartzMat, mat2_11, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
      map_sub, map_smul, inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left,
      Complex.conj_ofReal, inner_toLp_numberSchwartzCLM]

/-- Invariant Jaynes-Cummings excitation subspace `Vₙ`:
`V₀ = {(0, c₂ ψ₀)^T}` and `V_{k+1} = {(c₁ ψ_k, c₂ ψ_{k+1})^T}`. -/
def vnSubmoduleSchwartz : ℕ → Submodule ℂ SpinorSchwartz
  | 0 => Submodule.span ℂ {spinorVec 0 (hermiteSchwartzC 0)}
  | k + 1 => Submodule.span ℂ {spinorVec (hermiteSchwartzC k) 0,
      spinorVec 0 (hermiteSchwartzC (k + 1))}

theorem mem_vnSubmoduleSchwartz_zero_iff (u : SpinorSchwartz) :
    u ∈ vnSubmoduleSchwartz 0 ↔ ∃ c₂ : ℂ, u = spinorVec 0 (c₂ • hermiteSchwartzC 0) := by
  rw [vnSubmoduleSchwartz, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c₂, rfl⟩
    refine ⟨c₂, funext fun i ↦ ?_⟩
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp
  · rintro ⟨c₂, rfl⟩
    refine ⟨c₂, funext fun i ↦ ?_⟩
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp

theorem mem_vnSubmoduleSchwartz_succ_iff (k : ℕ) (u : SpinorSchwartz) :
    u ∈ vnSubmoduleSchwartz (k + 1) ↔
      ∃ c₁ c₂ : ℂ, u = spinorVec (c₁ • hermiteSchwartzC k) (c₂ • hermiteSchwartzC (k + 1)) := by
  rw [vnSubmoduleSchwartz, Submodule.mem_span_pair]
  constructor
  · rintro ⟨c₁, c₂, rfl⟩
    refine ⟨c₁, c₂, funext fun i ↦ ?_⟩
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp
  · rintro ⟨c₁, c₂, rfl⟩
    refine ⟨c₁, c₂, funext fun i ↦ ?_⟩
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp

/-- `dim V₀ = 1`. -/
theorem finrank_vnSubmoduleSchwartz_zero : Module.finrank ℂ (vnSubmoduleSchwartz 0) = 1 := by
  rw [vnSubmoduleSchwartz, finrank_span_singleton]
  intro h
  have h1 := congrFun h 1
  simp [hermiteSchwartzC_ne_zero 0] at h1

/-- `dim V_{k+1} = 2`. -/
theorem finrank_vnSubmoduleSchwartz_succ (k : ℕ) :
    Module.finrank ℂ (vnSubmoduleSchwartz (k + 1)) = 2 := by
  rw [vnSubmoduleSchwartz]
  have hli : LinearIndependent ℂ ![spinorVec (hermiteSchwartzC k) 0,
      spinorVec 0 (hermiteSchwartzC (k + 1))] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc0 := congrFun hc 0
    have hc1 := congrFun hc 1
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.add_apply, Pi.smul_apply, spinorVec_zero, spinorVec_one, smul_zero, add_zero, zero_add,
      Pi.zero_apply, smul_eq_zero] at hc0 hc1
    intro i
    fin_cases i
    · exact hc0.resolve_right (hermiteSchwartzC_ne_zero k)
    · exact hc1.resolve_right (hermiteSchwartzC_ne_zero (k + 1))
  have hrange : Set.range ![spinorVec (hermiteSchwartzC k) 0,
      spinorVec 0 (hermiteSchwartzC (k + 1))] =
      ({spinorVec (hermiteSchwartzC k) 0, spinorVec 0 (hermiteSchwartzC (k + 1))} :
        Set SpinorSchwartz) := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]

private lemma toLp_eq_single_hermite (f : 𝓢(ℝ, ℂ)) (m : ℕ)
    (hzero : ∀ n : ℕ, n ≠ m →
      inner ℂ (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ) (hermiteSchwartzC n))
        (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ) f) = 0) :
    ∃ c : ℂ, f = c • hermiteSchwartzC m := by
  let L := SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ)
  let c : ℂ := inner ℂ (L (hermiteSchwartzC m)) (L f)
  have hs1 := hasSum_inner_toLp_hermiteSchwartzC (L f)
  have hs2 : HasSum (fun n ↦ inner ℂ (L (hermiteSchwartzC n)) (L f) • L (hermiteSchwartzC n))
      (c • L (hermiteSchwartzC m)) := by
    refine hasSum_single m fun n hnm ↦ ?_
    rw [hzero n hnm, zero_smul]
  have hLp : L f = L (c • hermiteSchwartzC m) := by
    rw [map_smul]
    exact hs1.unique hs2
  refine ⟨c, SchwartzMap.injective_toLp 2 (volume : Measure ℝ) ?_⟩
  simpa only [L, SchwartzMap.toLpCLM_apply] using hLp

private lemma eq_zero_of_antiNumberSchwartzCLM_eq_zero {f : 𝓢(ℝ, ℂ)}
    (hf : antiNumberSchwartzCLM f = 0) : f = 0 := by
  let L := SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ)
  have hzero : ∀ n : ℕ, inner ℂ (L (hermiteSchwartzC n)) (L f) = 0 := by
    intro n
    have hadj := inner_toLp_antiNumberSchwartzCLM (hermiteSchwartzC n) f
    rw [hf, map_zero, inner_zero_right, antiNumberSchwartzCLM_hermiteSchwartzC, map_smul,
      inner_smul_left] at hadj
    have hconj : conj (((n + 1 : ℕ) : ℂ)) = ((n + 1 : ℕ) : ℂ) := by
      exact_mod_cast Complex.conj_ofReal ((n + 1 : ℕ) : ℝ)
    rw [hconj] at hadj
    have hnz : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    exact (mul_eq_zero.mp hadj.symm).resolve_left hnz
  have hs1 := hasSum_inner_toLp_hermiteSchwartzC (L f)
  have hs2 : HasSum (fun n ↦ inner ℂ (L (hermiteSchwartzC n)) (L f) • L (hermiteSchwartzC n))
      (0 : Lp ℂ 2 (volume : Measure ℝ)) := by
    simp [hzero]
  have hLp : L f = L 0 := by
    rw [map_zero]
    exact hs1.unique hs2
  exact SchwartzMap.injective_toLp 2 (volume : Measure ℝ) (by
    simpa only [L, SchwartzMap.toLpCLM_apply] using hLp)

private lemma eq_smul_hermiteSchwartzC_of_numberSchwartzCLM_eq {m : ℕ} {f : 𝓢(ℝ, ℂ)}
    (hf : numberSchwartzCLM f = (m : ℂ) • f) :
    ∃ c : ℂ, f = c • hermiteSchwartzC m := by
  refine toLp_eq_single_hermite f m fun n hnm ↦ ?_
  have hadj := inner_toLp_numberSchwartzCLM (hermiteSchwartzC n) f
  rw [hf, map_smul, inner_smul_right, numberSchwartzCLM_hermiteSchwartzC, map_smul,
    inner_smul_left] at hadj
  have hconj : conj (n : ℂ) = (n : ℂ) := by exact_mod_cast Complex.conj_ofReal (n : ℝ)
  rw [hconj] at hadj
  have hdiff : ((m : ℂ) - (n : ℂ)) *
      inner ℂ (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ) (hermiteSchwartzC n))
        (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ) f) = 0 := by
    rw [sub_mul, sub_eq_zero]
    exact hadj
  have hnz : (m : ℂ) - (n : ℂ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hnm.symm)
  exact (mul_eq_zero.mp hdiff).resolve_left hnz

private lemma eq_smul_hermiteSchwartzC_of_antiNumberSchwartzCLM_eq {k : ℕ} {f : 𝓢(ℝ, ℂ)}
    (hf : antiNumberSchwartzCLM f = ((k + 1 : ℕ) : ℂ) • f) :
    ∃ c : ℂ, f = c • hermiteSchwartzC k := by
  refine toLp_eq_single_hermite f k fun n hnk ↦ ?_
  have hadj := inner_toLp_antiNumberSchwartzCLM (hermiteSchwartzC n) f
  rw [hf, map_smul, inner_smul_right, antiNumberSchwartzCLM_hermiteSchwartzC, map_smul,
    inner_smul_left] at hadj
  have hconj : conj ((n + 1 : ℕ) : ℂ) = ((n + 1 : ℕ) : ℂ) := by
    exact_mod_cast Complex.conj_ofReal ((n + 1 : ℕ) : ℝ)
  rw [hconj] at hadj
  have hdiff : (((k + 1 : ℕ) : ℂ) - ((n + 1 : ℕ) : ℂ)) *
      inner ℂ (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ) (hermiteSchwartzC n))
        (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ) f) = 0 := by
    rw [sub_mul, sub_eq_zero]
    exact hadj
  have hnz : ((k + 1 : ℕ) : ℂ) - ((n + 1 : ℕ) : ℂ) ≠ 0 := by
    refine sub_ne_zero.mpr (Nat.cast_injective.ne ?_)
    omega
  exact (mul_eq_zero.mp hdiff).resolve_left hnz

/-- For every `n : ℕ`, the invariant subspace `Vₙ` coincides with the `n`-eigenspace of the
excitation-number operator `N_e` on `SpinorSchwartz`. -/
theorem vnSubmoduleSchwartz_eq_eigenspace (n : ℕ) :
    vnSubmoduleSchwartz n =
      Module.End.eigenspace excitationNumberSchwartzOp.toLinearMap (n : ℂ) := by
  ext u
  rw [Module.End.mem_eigenspace_iff]
  rcases n with _ | k
  · rw [mem_vnSubmoduleSchwartz_zero_iff]
    constructor
    · rintro ⟨c₂, rfl⟩
      refine funext fun i ↦ ?_
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp
    · intro hu
      have h0 := congrFun hu 0
      have h1 := congrFun hu 1
      simp only [ContinuousLinearMap.coe_coe, excitationNumberSchwartzOp_apply_zero,
        excitationNumberSchwartzOp_apply_one, Nat.cast_zero, zero_smul, Pi.zero_apply] at h0 h1
      have hu0 : u 0 = 0 := eq_zero_of_antiNumberSchwartzCLM_eq_zero h0
      obtain ⟨c₂, hu1⟩ := eq_smul_hermiteSchwartzC_of_numberSchwartzCLM_eq
        (m := 0) (by simpa using h1)
      refine ⟨c₂, funext fun i ↦ ?_⟩
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [hu0, hu1]
  · rw [mem_vnSubmoduleSchwartz_succ_iff]
    constructor
    · rintro ⟨c₁, c₂, rfl⟩
      refine funext fun i ↦ ?_
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [smul_smul, mul_comm]
    · intro hu
      have h0 := congrFun hu 0
      have h1 := congrFun hu 1
      simp only [ContinuousLinearMap.coe_coe, excitationNumberSchwartzOp_apply_zero,
        excitationNumberSchwartzOp_apply_one, Pi.smul_apply] at h0 h1
      obtain ⟨c₁, hu0⟩ := eq_smul_hermiteSchwartzC_of_antiNumberSchwartzCLM_eq h0
      obtain ⟨c₂, hu1⟩ := eq_smul_hermiteSchwartzC_of_numberSchwartzCLM_eq h1
      refine ⟨c₁, c₂, funext fun i ↦ ?_⟩
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [hu0, hu1]

/-- Every subspace `Vₙ` is invariant under `jcSchwartzOp δ λ`. -/
theorem jcSchwartzOp_mem_vnSubmoduleSchwartz (δ lam : ℂ) {n : ℕ} {u : SpinorSchwartz}
    (hu : u ∈ vnSubmoduleSchwartz n) :
    jcSchwartzOp δ lam u ∈ vnSubmoduleSchwartz n := by
  rw [vnSubmoduleSchwartz_eq_eigenspace, Module.End.mem_eigenspace_iff] at hu ⊢
  have hcomm := congrArg (fun T : SpinorSchwartz →L[ℂ] SpinorSchwartz ↦ T u)
    (jcSchwartzOp_comm_excitationNumber δ lam)
  simp only [ContinuousLinearMap.comp_apply] at hcomm
  change excitationNumberSchwartzOp (jcSchwartzOp δ lam u) = (n : ℂ) • jcSchwartzOp δ lam u
  rw [← hcomm, show excitationNumberSchwartzOp u = (n : ℂ) • u from hu, map_smul]

end ExcitationNumber

/-! ### 3. Physical Eigenstates, `L²` Orthogonality, and Hilbert Completeness (Eq. (2.12)) -/

section PhysicalStates

/-- Physical ground-state energy `ε₀⁻ = -δ` of `H_JC(δ, λ)`. -/
def physGroundEnergy (δ : ℝ) : ℝ :=
  -δ

theorem physGroundEnergy_def (δ : ℝ) : physGroundEnergy δ = -δ :=
  rfl

/-- Physical ground-state spinor `Ψ₀⁻ = (0, ψ₀)^T` in `SpinorSchwartz`. -/
def physGroundSchwartz : SpinorSchwartz :=
  spinorVec 0 (hermiteSchwartzC 0)

theorem physGroundSchwartz_def : physGroundSchwartz = spinorVec 0 (hermiteSchwartzC 0) :=
  rfl

@[simp, grind =]
theorem physGroundSchwartz_zero : physGroundSchwartz 0 = 0 :=
  rfl

@[simp, grind =]
theorem physGroundSchwartz_one : physGroundSchwartz 1 = hermiteSchwartzC 0 :=
  rfl

/-- Smooth counterpart of `physGroundSchwartz` in `SpinorSmooth ⊤`. -/
def physGroundSmooth : SpinorSmooth ⊤ :=
  toSpinorSmoothTopCLM physGroundSchwartz

theorem physGroundSmooth_def : physGroundSmooth = toSpinorSmoothTopCLM physGroundSchwartz :=
  rfl

@[simp, grind =]
theorem physGroundSmooth_zero : physGroundSmooth 0 = 0 := by
  ext x; rfl

@[simp, grind =]
theorem physGroundSmooth_one : physGroundSmooth 1 = hermiteSmooth 0 :=
  rfl

/-- The physical ground-state spinor `Ψ₀⁻` is nonzero. -/
theorem physGroundSchwartz_ne_zero : physGroundSchwartz ≠ 0 := by
  intro h
  have h1 := congrFun h 1
  simp [hermiteSchwartzC_ne_zero 0] at h1

/-- The physical ground-state spinor `Ψ₀⁻` belongs to `V₀`. -/
theorem physGroundSchwartz_mem_vnSubmoduleSchwartz :
    physGroundSchwartz ∈ vnSubmoduleSchwartz 0 := by
  rw [mem_vnSubmoduleSchwartz_zero_iff]
  exact ⟨1, funext fun i ↦ by rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp⟩

/-- Ground-state eigenvalue equation `H_JC Ψ₀⁻ = (-δ) • Ψ₀⁻` on `SpinorSchwartz`. -/
@[simp, grind =]
theorem jcSchwartzOp_physGroundSchwartz (δ lam : ℝ) :
    jcSchwartzOp (δ : ℂ) (lam : ℂ) physGroundSchwartz =
      (physGroundEnergy δ : ℂ) • physGroundSchwartz := by
  refine funext fun i ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    simp [physGroundEnergy_def]

/-- Ground-state eigenvalue equation `H_JC Ψ₀⁻ = (-δ) • Ψ₀⁻` on `SpinorSmooth ⊤`. -/
@[simp, grind =]
theorem jcSmoothOp_physGroundSmooth (δ lam : ℝ) :
    jcSmoothOp ⊤ (δ : ℂ) (lam : ℂ) physGroundSmooth =
      (physGroundEnergy δ : ℂ) • physGroundSmooth := by
  rw [physGroundSmooth_def, ← toSpinorSmoothTopCLM_jcSchwartzOp,
    jcSchwartzOp_physGroundSchwartz, map_smul]

/-- Physical excited-state energies `ε_{k+1}^± = (k + 1) ± √(δ² + (k + 1) λ²)` indexed by
`k : ℕ` (`n = k + 1 ≥ 1`). -/
def physEnergy (δ lam : ℝ) (k : ℕ) (plus : Bool) : ℝ :=
  ((k + 1 : ℕ) : ℝ) + (if plus then 1 else -1) * Real.sqrt (δ ^ 2 + ((k + 1 : ℕ) : ℝ) * lam ^ 2)

theorem physEnergy_def (δ lam : ℝ) (k : ℕ) (plus : Bool) :
    physEnergy δ lam k plus =
      ((k + 1 : ℕ) : ℝ) +
        (if plus then 1 else -1) * Real.sqrt (δ ^ 2 + ((k + 1 : ℕ) : ℝ) * lam ^ 2) :=
  rfl

/-- Physical excited eigenstates `Ψ_{k+1}^±` in `SpinorSchwartz` indexed by `k : ℕ`
(`n = k + 1 ≥ 1`). -/
def physStateSchwartz (δ lam : ℝ) (k : ℕ) (plus : Bool) : SpinorSchwartz :=
  spinorVec
    ((δ + (if plus then 1 else -1) *
        Real.sqrt (δ ^ 2 + ((k + 1 : ℕ) : ℝ) * lam ^ 2) : ℝ) • hermiteSchwartzC k)
    ((Real.sqrt ((k + 1 : ℕ) : ℝ) * lam : ℝ) • hermiteSchwartzC (k + 1))

theorem physStateSchwartz_def (δ lam : ℝ) (k : ℕ) (plus : Bool) :
    physStateSchwartz δ lam k plus =
      spinorVec
        ((δ + (if plus then 1 else -1) *
            Real.sqrt (δ ^ 2 + ((k + 1 : ℕ) : ℝ) * lam ^ 2) : ℝ) • hermiteSchwartzC k)
        ((Real.sqrt ((k + 1 : ℕ) : ℝ) * lam : ℝ) • hermiteSchwartzC (k + 1)) :=
  rfl

@[simp, grind =]
theorem physStateSchwartz_zero (δ lam : ℝ) (k : ℕ) (plus : Bool) :
    physStateSchwartz δ lam k plus 0 =
      ((δ + (if plus then 1 else -1) *
          Real.sqrt (δ ^ 2 + ((k + 1 : ℕ) : ℝ) * lam ^ 2) : ℝ) : ℂ) • hermiteSchwartzC k :=
  rfl

@[simp, grind =]
theorem physStateSchwartz_one (δ lam : ℝ) (k : ℕ) (plus : Bool) :
    physStateSchwartz δ lam k plus 1 =
      ((Real.sqrt ((k + 1 : ℕ) : ℝ) * lam : ℝ) : ℂ) • hermiteSchwartzC (k + 1) :=
  rfl

/-- Smooth counterpart of `physStateSchwartz` in `SpinorSmooth ⊤`. -/
def physStateSmooth (δ lam : ℝ) (k : ℕ) (plus : Bool) : SpinorSmooth ⊤ :=
  toSpinorSmoothTopCLM (physStateSchwartz δ lam k plus)

theorem physStateSmooth_def (δ lam : ℝ) (k : ℕ) (plus : Bool) :
    physStateSmooth δ lam k plus = toSpinorSmoothTopCLM (physStateSchwartz δ lam k plus) :=
  rfl

@[simp, grind =]
theorem physStateSmooth_zero (δ lam : ℝ) (k : ℕ) (plus : Bool) :
    physStateSmooth δ lam k plus 0 =
      ((δ + (if plus then 1 else -1) *
          Real.sqrt (δ ^ 2 + ((k + 1 : ℕ) : ℝ) * lam ^ 2) : ℝ) : ℂ) • hermiteSmooth k := by
  ext x
  simp [physStateSmooth_def, hermiteSmooth_def]

@[simp, grind =]
theorem physStateSmooth_one (δ lam : ℝ) (k : ℕ) (plus : Bool) :
    physStateSmooth δ lam k plus 1 =
      ((Real.sqrt ((k + 1 : ℕ) : ℝ) * lam : ℝ) : ℂ) • hermiteSmooth (k + 1) := by
  ext x
  simp [physStateSmooth_def, hermiteSmooth_def]

/-- Every physical excited eigenstate `Ψ_{k+1}^±` belongs to `V_{k+1}`. -/
theorem physStateSchwartz_mem_vnSubmoduleSchwartz (δ lam : ℝ) (k : ℕ) (plus : Bool) :
    physStateSchwartz δ lam k plus ∈ vnSubmoduleSchwartz (k + 1) := by
  rw [mem_vnSubmoduleSchwartz_succ_iff]
  refine ⟨((δ + (if plus then 1 else -1) *
      Real.sqrt (δ ^ 2 + ((k + 1 : ℕ) : ℝ) * lam ^ 2) : ℝ) : ℂ),
    ((Real.sqrt ((k + 1 : ℕ) : ℝ) * lam : ℝ) : ℂ), funext fun i ↦ ?_⟩
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp

/-- For nonzero coupling `λ ≠ 0`, every excited eigenstate `Ψ_{k+1}^±` is nonzero.
(When `λ = 0` and `δ ≥ 0`, `physStateSchwartz δ 0 k false` vanishes.) -/
theorem physStateSchwartz_ne_zero (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) (k : ℕ) (plus : Bool) :
    physStateSchwartz δ lam k plus ≠ 0 := by
  intro h
  have h1 := congrFun h 1
  simp only [physStateSchwartz_one, Pi.zero_apply, smul_eq_zero] at h1
  rcases h1 with hcoeff | hpsi
  · have hrt : Real.sqrt ((k + 1 : ℕ) : ℝ) * lam ≠ 0 :=
      mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' hlam
    exact hrt (Complex.ofReal_eq_zero.mp hcoeff)
  · exact hermiteSchwartzC_ne_zero (k + 1) hpsi

/-- At zero coupling `λ = 0` and nonnegative detuning `δ ≥ 0`, the unnormalized minus-branch
spinor formula `physStateSchwartz δ 0 k false` vanishes identically. -/
theorem physStateSchwartz_zero_coupling_false {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    physStateSchwartz δ 0 k false = 0 := by
  refine funext fun i ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp [Real.sqrt_sq hδ]
  · simp

/-- Physical excited-state eigenvalue equation `H_JC Ψ_{k+1}^± = ε_{k+1}^± • Ψ_{k+1}^±`
on `SpinorSchwartz`. -/
@[simp, grind =]
theorem jcSchwartzOp_physStateSchwartz (δ lam : ℝ) (k : ℕ) (plus : Bool) :
    jcSchwartzOp (δ : ℂ) (lam : ℂ) (physStateSchwartz δ lam k plus) =
      (physEnergy δ lam k plus : ℂ) • physStateSchwartz δ lam k plus := by
  have hsqkc : (Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ) * (Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ) =
      ((k + 1 : ℕ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))
  have hr2c : (Real.sqrt (δ ^ 2 + ((k + 1 : ℕ) : ℝ) * lam ^ 2) : ℂ) ^ 2 =
      (δ : ℂ) ^ 2 + ((k + 1 : ℕ) : ℂ) * (lam : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ δ ^ 2 + ((k + 1 : ℕ) : ℝ) * lam ^ 2)
  push_cast at hsqkc hr2c
  have hk_real : (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  refine funext fun i ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · cases plus
    · simp only [jcSchwartzOp_apply_zero, Pi.smul_apply, physStateSchwartz_zero,
        physStateSchwartz_one, physEnergy_def, map_smul, antiNumberSchwartzCLM_hermiteSchwartzC,
        annihSchwartzCLM_hermiteSchwartzC, Nat.add_sub_cancel, smul_smul, ← add_smul,
        Bool.false_eq_true, ↓reduceIte]
      congr 1
      push_cast
      linear_combination -hr2c + (lam : ℂ) ^ 2 * hsqkc
    · simp only [jcSchwartzOp_apply_zero, Pi.smul_apply, physStateSchwartz_zero,
        physStateSchwartz_one, physEnergy_def, map_smul, antiNumberSchwartzCLM_hermiteSchwartzC,
        annihSchwartzCLM_hermiteSchwartzC, Nat.add_sub_cancel, smul_smul, ← add_smul, ↓reduceIte]
      congr 1
      push_cast
      linear_combination -hr2c + (lam : ℂ) ^ 2 * hsqkc
  · simp only [jcSchwartzOp_apply_one, Pi.smul_apply, physStateSchwartz_zero,
      physStateSchwartz_one, physEnergy_def, map_smul, creatSchwartzCLM_hermiteSchwartzC,
      numberSchwartzCLM_hermiteSchwartzC, smul_smul]
    rw [hk_real, ← sub_smul, ← add_smul]
    congr 1
    push_cast
    ring

/-- Physical excited-state eigenvalue equation `H_JC Ψ_{k+1}^± = ε_{k+1}^± • Ψ_{k+1}^±`
on `SpinorSmooth ⊤`. -/
@[simp, grind =]
theorem jcSmoothOp_physStateSmooth (δ lam : ℝ) (k : ℕ) (plus : Bool) :
    jcSmoothOp ⊤ (δ : ℂ) (lam : ℂ) (physStateSmooth δ lam k plus) =
      (physEnergy δ lam k plus : ℂ) • physStateSmooth δ lam k plus := by
  rw [physStateSmooth_def, ← toSpinorSmoothTopCLM_jcSchwartzOp,
    jcSchwartzOp_physStateSchwartz, map_smul]

/-- `Ψ₀⁻` is `L²`-orthogonal to every `Ψ_{k+1}^±`. -/
theorem inner_toSpinorLp_physGround_physState (δ lam : ℝ) (k : ℕ) (plus : Bool) :
    inner ℂ (toSpinorLpCLM physGroundSchwartz)
        (toSpinorLpCLM (physStateSchwartz δ lam k plus)) = 0 := by
  rw [inner_spinorLp]
  simp only [toSpinorLpCLM_apply, physGroundSchwartz_zero, physGroundSchwartz_one,
    physStateSchwartz_zero, physStateSchwartz_one]
  rw [map_zero, inner_zero_left, zero_add, map_smul, inner_smul_right,
    inner_toLp_hermiteSchwartzC]
  simp

/-- Distinct physical excited eigenstates `Ψ_{k₁+1}^{b₁}` and `Ψ_{k₂+1}^{b₂}` are
`L²`-orthogonal. -/
theorem inner_toSpinorLp_physState_eq_zero {δ lam : ℝ} {k₁ k₂ : ℕ} {b₁ b₂ : Bool}
    (h : (k₁, b₁) ≠ (k₂, b₂)) :
    inner ℂ (toSpinorLpCLM (physStateSchwartz δ lam k₁ b₁))
        (toSpinorLpCLM (physStateSchwartz δ lam k₂ b₂)) = 0 := by
  rw [inner_spinorLp]
  simp only [toSpinorLpCLM_apply, physStateSchwartz_zero, physStateSchwartz_one, map_smul,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_toLp_hermiteSchwartzC]
  by_cases hk : k₁ = k₂
  · subst hk
    have hb : b₁ ≠ b₂ := fun hbeq ↦ h (by rw [hbeq])
    simp only [↓reduceIte, mul_one]
    have hsq : (Real.sqrt (δ ^ 2 + ((k₁ + 1 : ℕ) : ℝ) * lam ^ 2) : ℂ) ^ 2 =
        (δ : ℂ) ^ 2 + ((k₁ + 1 : ℕ) : ℂ) * (lam : ℂ) ^ 2 := by
      exact_mod_cast Real.sq_sqrt (by positivity)
    have hsqk : (Real.sqrt ((k₁ + 1 : ℕ) : ℝ) : ℂ) ^ 2 = ((k₁ + 1 : ℕ) : ℂ) := by
      exact_mod_cast Real.sq_sqrt (by positivity)
    push_cast at hsq hsqk
    cases b₁ <;> cases b₂
    · exact absurd rfl hb
    · simp only [Bool.false_eq_true, ↓reduceIte]
      push_cast
      linear_combination -hsq + (lam : ℂ) ^ 2 * hsqk
    · simp only [Bool.false_eq_true, ↓reduceIte]
      push_cast
      linear_combination -hsq + (lam : ℂ) ^ 2 * hsqk
    · exact absurd rfl hb
  · simp [hk]

private def leftLpCLM : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] SpinorLp where
  toFun f := spinorLpVec f 0
  map_add' f g := PiLp.ext fun i ↦ by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp
  map_smul' c f := PiLp.ext fun i ↦ by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp
  cont :=
    let eqv :=
      PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 ↦ Lp ℂ 2 (volume : Measure ℝ))
    eqv.symm.continuous.comp
      (continuous_pi fun i ↦ by
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · exact continuous_id
        · exact continuous_const)

private lemma leftLpCLM_apply (f : Lp ℂ 2 (volume : Measure ℝ)) (i : Fin 2) :
    leftLpCLM f i = if i = 0 then f else 0 :=
  rfl

private def rightLpCLM : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] SpinorLp where
  toFun f := spinorLpVec 0 f
  map_add' f g := PiLp.ext fun i ↦ by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp
  map_smul' c f := PiLp.ext fun i ↦ by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp
  cont :=
    let eqv :=
      PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 ↦ Lp ℂ 2 (volume : Measure ℝ))
    eqv.symm.continuous.comp
      (continuous_pi fun i ↦ by
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · exact continuous_const
        · exact continuous_id)

private lemma rightLpCLM_apply (f : Lp ℂ 2 (volume : Measure ℝ)) (i : Fin 2) :
    rightLpCLM f i = if i = 0 then 0 else f :=
  rfl

/-- Hilbert-space `L²(ℝ; ℂ)²` completeness of the physical Jaynes-Cummings eigenbasis
`{Ψ₀⁻} ∪ {Ψ_{k+1}^±}` whenever the coupling `λ ≠ 0`. -/
theorem topologicalClosure_span_phys_eq_top (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    Submodule.topologicalClosure
      (Submodule.span ℂ ({toSpinorLpCLM physGroundSchwartz} ∪
        Set.range (fun p : ℕ × Bool ↦
          toSpinorLpCLM (physStateSchwartz δ lam p.1 p.2)))) = ⊤ := by
  let S : Submodule ℂ SpinorLp := Submodule.span ℂ ({toSpinorLpCLM physGroundSchwartz} ∪
    Set.range (fun p : ℕ × Bool ↦ toSpinorLpCLM (physStateSchwartz δ lam p.1 p.2)))
  have hground_mem : toSpinorLpCLM physGroundSchwartz ∈ S :=
    Submodule.subset_span (Or.inl rfl)
  have hstate_mem : ∀ k plus, toSpinorLpCLM (physStateSchwartz δ lam k plus) ∈ S :=
    fun k plus ↦ Submodule.subset_span (Or.inr ⟨(k, plus), rfl⟩)
  have hleft_mem : ∀ m : ℕ, leftLpCLM (SchwartzMap.toLpCLM ℂ ℂ 2 volume (hermiteSchwartzC m)) ∈
      S := fun m ↦ by
    let r : ℝ := Real.sqrt (δ ^ 2 + ((m + 1 : ℕ) : ℝ) * lam ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by
      have hpos : 0 < ((m + 1 : ℕ) : ℝ) * lam ^ 2 :=
        mul_pos (by positivity) (sq_pos_of_ne_zero hlam)
      linarith [sq_nonneg δ])
    have hc : ((2 * r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : 2 * r ≠ 0)
    have hdiff : toSpinorLpCLM (physStateSchwartz δ lam m true) -
        toSpinorLpCLM (physStateSchwartz δ lam m false) =
        ((2 * r : ℝ) : ℂ) •
          leftLpCLM (SchwartzMap.toLpCLM ℂ ℂ 2 volume (hermiteSchwartzC m)) := by
      refine PiLp.ext fun i ↦ ?_
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · simp only [PiLp.sub_apply, PiLp.smul_apply, toSpinorLpCLM_apply, physStateSchwartz_zero,
          map_smul, leftLpCLM_apply, ↓reduceIte]
        rw [← sub_smul]
        congr 1
        push_cast [r]
        ring
      · simp [leftLpCLM_apply]
    have hcomb : ((2 * r : ℝ) : ℂ)⁻¹ •
        (toSpinorLpCLM (physStateSchwartz δ lam m true) -
          toSpinorLpCLM (physStateSchwartz δ lam m false)) ∈ S :=
      S.smul_mem _ (S.sub_mem (hstate_mem m true) (hstate_mem m false))
    rw [hdiff, smul_smul, inv_mul_cancel₀ hc, one_smul] at hcomb
    exact hcomb
  have hright_mem : ∀ m : ℕ, rightLpCLM (SchwartzMap.toLpCLM ℂ ℂ 2 volume (hermiteSchwartzC m)) ∈
      S := fun m ↦ by
    rcases m with _ | k
    · convert hground_mem using 1
      refine PiLp.ext fun i ↦ ?_
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · simp only [rightLpCLM_apply, ↓reduceIte, toSpinorLpCLM_apply, physGroundSchwartz_zero]
        exact (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ)).map_zero.symm
      · simp [rightLpCLM_apply]
    · let r : ℝ := Real.sqrt (δ ^ 2 + ((k + 1 : ℕ) : ℝ) * lam ^ 2)
      let c₂ : ℝ := Real.sqrt ((k + 1 : ℕ) : ℝ) * lam
      have hc₂ : (c₂ : ℂ) ≠ 0 := by
        exact_mod_cast mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' hlam
      have hsub : toSpinorLpCLM (physStateSchwartz δ lam k true) -
          ((δ + r : ℝ) : ℂ) •
            leftLpCLM (SchwartzMap.toLpCLM ℂ ℂ 2 volume (hermiteSchwartzC k)) =
          (c₂ : ℂ) • rightLpCLM (SchwartzMap.toLpCLM ℂ ℂ 2 volume (hermiteSchwartzC (k + 1))) := by
        refine PiLp.ext fun i ↦ ?_
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · simp only [PiLp.sub_apply, PiLp.smul_apply, toSpinorLpCLM_apply, physStateSchwartz_zero,
            map_smul, leftLpCLM_apply, rightLpCLM_apply, ↓reduceIte, smul_zero, r]
          simp [sub_self]
        · simp [leftLpCLM_apply, rightLpCLM_apply, map_smul, c₂]
      have hcomb : (c₂ : ℂ)⁻¹ •
          (toSpinorLpCLM (physStateSchwartz δ lam k true) -
            ((δ + r : ℝ) : ℂ) •
              leftLpCLM (SchwartzMap.toLpCLM ℂ ℂ 2 volume (hermiteSchwartzC k))) ∈ S :=
        S.smul_mem _ (S.sub_mem (hstate_mem k true) (S.smul_mem _ (hleft_mem k)))
      rw [hsub, smul_smul, inv_mul_cancel₀ hc₂, one_smul] at hcomb
      exact hcomb
  rw [eq_top_iff]
  intro w _
  have hw0 : leftLpCLM (w 0) ∈ S.topologicalClosure := by
    have hs := (hasSum_inner_toLp_hermiteSchwartzC (w 0)).mapL leftLpCLM
    refine S.isClosed_topologicalClosure.mem_of_tendsto hs.tendsto_sum_nat ?_
    refine Filter.Eventually.of_forall fun N ↦ S.topologicalClosure.sum_mem fun m _ ↦ ?_
    rw [map_smul]
    exact S.topologicalClosure.smul_mem _ (Submodule.le_topologicalClosure S (hleft_mem m))
  have hw1 : rightLpCLM (w 1) ∈ S.topologicalClosure := by
    have hs := (hasSum_inner_toLp_hermiteSchwartzC (w 1)).mapL rightLpCLM
    refine S.isClosed_topologicalClosure.mem_of_tendsto hs.tendsto_sum_nat ?_
    refine Filter.Eventually.of_forall fun N ↦ S.topologicalClosure.sum_mem fun m _ ↦ ?_
    rw [map_smul]
    exact S.topologicalClosure.smul_mem _ (Submodule.le_topologicalClosure S (hright_mem m))
  have hw_eq : w = leftLpCLM (w 0) + rightLpCLM (w 1) := by
    refine PiLp.ext fun i ↦ ?_
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [leftLpCLM_apply, rightLpCLM_apply]
  rw [hw_eq]
  exact S.topologicalClosure.add_mem hw0 hw1

end PhysicalStates

/-! ### 4. Nonphysical Subspaces and Eigenstates (Eqs. (2.13)–(2.14)) -/

section NonphysicalStates

/-- Nonphysical `n = 0` subspace `𝒲₀ = {(c₁ ϕ_{-1}, 0)^T}` in `SpinorSmooth ⊤`. -/
def wnZeroSubmoduleSmooth : Submodule ℂ (SpinorSmooth ⊤) :=
  Submodule.span ℂ {spinorVec (nonphysHermiteSmooth 0) 0}

/-- Nonphysical excited subspace `𝒲_{-(k+1)} = {(c₁ ϕ_{-(k+2)}, c₂ ϕ_{-(k+1)})^T}` indexed by
`k : ℕ` (`n = k + 1 ≥ 1`). -/
def wnSubmoduleSmooth (k : ℕ) : Submodule ℂ (SpinorSmooth ⊤) :=
  Submodule.span ℂ {spinorVec (nonphysHermiteSmooth (k + 1)) 0,
    spinorVec 0 (nonphysHermiteSmooth k)}

/-- Nonphysical ground energy `ε₀⁺ = δ` of `H_JC(δ, λ)`. -/
def nonphysGroundEnergy (δ : ℂ) : ℂ :=
  δ

theorem nonphysGroundEnergy_def (δ : ℂ) : nonphysGroundEnergy δ = δ :=
  rfl

/-- Nonphysical ground spinor `Φ₀⁺ = (ϕ_{-1}, 0)^T` in `SpinorSmooth ⊤`. -/
def nonphysGroundSmooth : SpinorSmooth ⊤ :=
  spinorVec (nonphysHermiteSmooth 0) 0

theorem nonphysGroundSmooth_def : nonphysGroundSmooth = spinorVec (nonphysHermiteSmooth 0) 0 :=
  rfl

@[simp, grind =]
theorem nonphysGroundSmooth_zero : nonphysGroundSmooth 0 = nonphysHermiteSmooth 0 :=
  rfl

@[simp, grind =]
theorem nonphysGroundSmooth_one : nonphysGroundSmooth 1 = 0 :=
  rfl

/-- The nonphysical ground spinor `Φ₀⁺` is nonzero on `SpinorSmooth ⊤`. -/
theorem nonphysGroundSmooth_ne_zero : nonphysGroundSmooth ≠ 0 := by
  intro h
  exact nonphysHermiteSmooth_ne_zero 0 (congrFun h 0)

/-- Nonphysical ground eigenvalue equation `H_JC Φ₀⁺ = δ • Φ₀⁺` on `SpinorSmooth ⊤`. -/
@[simp, grind =]
theorem jcSmoothOp_nonphysGroundSmooth (δ lam : ℂ) :
    jcSmoothOp ⊤ δ lam nonphysGroundSmooth = nonphysGroundEnergy δ • nonphysGroundSmooth := by
  refine funext fun i ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    simp [nonphysGroundEnergy_def, antiNumberSmoothCLM_def]

/-- Branchless complex square root of `δ² - n λ²`: real when `n λ² ≤ δ²` and purely imaginary
`i √(n λ² - δ²)` when `δ² < n λ²`. -/
def nonphysRad (δ lam : ℝ) (n : ℕ) : ℂ :=
  if (n : ℝ) * lam ^ 2 ≤ δ ^ 2 then (Real.sqrt (δ ^ 2 - (n : ℝ) * lam ^ 2) : ℂ)
  else Complex.I * (Real.sqrt ((n : ℝ) * lam ^ 2 - δ ^ 2) : ℂ)

theorem nonphysRad_def (δ lam : ℝ) (n : ℕ) :
    nonphysRad δ lam n =
      if (n : ℝ) * lam ^ 2 ≤ δ ^ 2 then (Real.sqrt (δ ^ 2 - (n : ℝ) * lam ^ 2) : ℂ)
      else Complex.I * (Real.sqrt ((n : ℝ) * lam ^ 2 - δ ^ 2) : ℂ) :=
  rfl

@[simp]
theorem nonphysRad_sq (δ lam : ℝ) (n : ℕ) :
    nonphysRad δ lam n ^ 2 = ((δ ^ 2 - (n : ℝ) * lam ^ 2 : ℝ) : ℂ) := by
  by_cases h : (n : ℝ) * lam ^ 2 ≤ δ ^ 2
  · simp only [nonphysRad_def, h, ↓reduceIte]
    exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr h)
  · simp only [nonphysRad_def, h, ↓reduceIte, mul_pow, Complex.I_sq, neg_one_mul]
    have hlt : δ ^ 2 < (n : ℝ) * lam ^ 2 := lt_of_not_ge h
    have hsq : (Real.sqrt ((n : ℝ) * lam ^ 2 - δ ^ 2) : ℂ) ^ 2 =
        (((n : ℝ) * lam ^ 2 - δ ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr hlt.le)
    rw [hsq]
    push_cast
    ring

/-- When `n λ² ≤ δ²`, `nonphysRad δ lam n` reduces to the real square root `√(δ² - n λ²)`. -/
theorem nonphysRad_of_le {δ lam : ℝ} {n : ℕ} (h : (n : ℝ) * lam ^ 2 ≤ δ ^ 2) :
    nonphysRad δ lam n = (Real.sqrt (δ ^ 2 - (n : ℝ) * lam ^ 2) : ℂ) := by
  simp only [nonphysRad_def, h, ↓reduceIte]

/-- Nonphysical excited energies `ε_{-(k+1)}^± = -(k + 1) ± √(δ² - (k + 1) λ²)` indexed by
`k : ℕ` (`n = k + 1 ≥ 1`). -/
def nonphysEnergy (δ lam : ℝ) (k : ℕ) (plus : Bool) : ℂ :=
  -((k + 1 : ℕ) : ℂ) + (if plus then 1 else -1) * nonphysRad δ lam (k + 1)

theorem nonphysEnergy_def (δ lam : ℝ) (k : ℕ) (plus : Bool) :
    nonphysEnergy δ lam k plus =
      -((k + 1 : ℕ) : ℂ) + (if plus then 1 else -1) * nonphysRad δ lam (k + 1) :=
  rfl

/-- Nonphysical excited eigenstates `Φ_{-(k+1)}^±` in `SpinorSmooth ⊤` indexed by `k : ℕ`
(`n = k + 1 ≥ 1`, with principal branch `√(-(k + 1)) = i √(k + 1)`). -/
def nonphysStateSmooth (δ lam : ℝ) (k : ℕ) (plus : Bool) : SpinorSmooth ⊤ :=
  spinorVec
    (((δ : ℂ) + (if plus then 1 else -1) * nonphysRad δ lam (k + 1)) •
      nonphysHermiteSmooth (k + 1))
    ((Complex.I * (Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ) * (lam : ℂ)) • nonphysHermiteSmooth k)

theorem nonphysStateSmooth_def (δ lam : ℝ) (k : ℕ) (plus : Bool) :
    nonphysStateSmooth δ lam k plus =
      spinorVec
        (((δ : ℂ) + (if plus then 1 else -1) * nonphysRad δ lam (k + 1)) •
          nonphysHermiteSmooth (k + 1))
        ((Complex.I * (Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ) * (lam : ℂ)) •
          nonphysHermiteSmooth k) :=
  rfl

@[simp, grind =]
theorem nonphysStateSmooth_zero (δ lam : ℝ) (k : ℕ) (plus : Bool) :
    nonphysStateSmooth δ lam k plus 0 =
      (((δ : ℂ) + (if plus then 1 else -1) * nonphysRad δ lam (k + 1)) •
        nonphysHermiteSmooth (k + 1)) :=
  rfl

@[simp, grind =]
theorem nonphysStateSmooth_one (δ lam : ℝ) (k : ℕ) (plus : Bool) :
    nonphysStateSmooth δ lam k plus 1 =
      (Complex.I * (Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ) * (lam : ℂ)) •
        nonphysHermiteSmooth k :=
  rfl

/-- Every nonphysical excited eigenstate `Φ_{-(k+1)}^±` belongs to `𝒲_{-(k+1)}`. -/
theorem nonphysStateSmooth_mem_wnSubmoduleSmooth (δ lam : ℝ) (k : ℕ) (plus : Bool) :
    nonphysStateSmooth δ lam k plus ∈ wnSubmoduleSmooth k := by
  rw [wnSubmoduleSmooth, Submodule.mem_span_pair]
  refine ⟨(δ : ℂ) + (if plus then 1 else -1) * nonphysRad δ lam (k + 1),
    Complex.I * (Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ) * (lam : ℂ), funext fun i ↦ ?_⟩
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp

/-- For nonzero coupling `λ ≠ 0`, every nonphysical excited eigenstate `Φ_{-(k+1)}^±`
is nonzero. -/
theorem nonphysStateSmooth_ne_zero (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) (k : ℕ) (plus : Bool) :
    nonphysStateSmooth δ lam k plus ≠ 0 := by
  intro h
  have h1 := congrFun h 1
  simp only [nonphysStateSmooth_one, Pi.zero_apply, smul_eq_zero] at h1
  rcases h1 with hcoeff | hphi
  · have hnz : Complex.I * (Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ) * (lam : ℂ) ≠ 0 :=
      mul_ne_zero
        (mul_ne_zero Complex.I_ne_zero
          (by exact_mod_cast (Real.sqrt_pos.mpr (by positivity)).ne'))
        (Complex.ofReal_ne_zero.mpr hlam)
    exact hnz hcoeff
  · exact nonphysHermiteSmooth_ne_zero k hphi

/-- Nonphysical excited-state eigenvalue equation
`H_JC Φ_{-(k+1)}^± = ε_{-(k+1)}^± • Φ_{-(k+1)}^±` on `SpinorSmooth ⊤`. -/
@[simp, grind =]
theorem jcSmoothOp_nonphysStateSmooth (δ lam : ℝ) (k : ℕ) (plus : Bool) :
    jcSmoothOp ⊤ (δ : ℂ) (lam : ℂ) (nonphysStateSmooth δ lam k plus) =
      nonphysEnergy δ lam k plus • nonphysStateSmooth δ lam k plus := by
  let s : ℂ := if plus then 1 else -1
  let R : ℂ := nonphysRad δ lam (k + 1)
  have hs2 : s ^ 2 = 1 := by
    cases plus <;> simp [s]
  have hR2 : R ^ 2 = (δ : ℂ) ^ 2 - ((k + 1 : ℕ) : ℂ) * (lam : ℂ) ^ 2 := by
    dsimp [R]
    rw [nonphysRad_sq]
    push_cast
    ring
  have hk_real : (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  have hsqk : (Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ) * (Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ) =
      ((k + 1 : ℕ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))
  have ha1 : antiNumberSmoothCLM ⊤ (nonphysHermiteSmooth (k + 1)) =
      -((k + 1 : ℕ) : ℂ) • nonphysHermiteSmooth (k + 1) := by
    rw [antiNumberSmoothCLM_eq_numberSmoothCLM_add_one, add_apply,
      ContinuousLinearMap.id_apply, numberSmoothCLM_nonphysHermiteSmooth]
    nth_rw 2 [← one_smul ℂ (nonphysHermiteSmooth (k + 1))]
    rw [← add_smul]
    congr 1
    push_cast
    ring
  refine funext fun i ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp only [jcSmoothOp_apply_zero, Pi.smul_apply, nonphysStateSmooth_zero,
      nonphysStateSmooth_one, nonphysEnergy_def, map_smul, ha1,
      annihSmoothCLM_nonphysHermiteSmooth, smul_smul, ← add_smul]
    congr 1
    rw [hk_real]
    calc
      ((δ : ℂ) + s * R) * -((k + 1 : ℕ) : ℂ) + (δ : ℂ) * ((δ : ℂ) + s * R) +
          (lam : ℂ) * (Complex.I * (Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ) * (lam : ℂ) *
            (Complex.I * (Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ)))
          = ((δ : ℂ) ^ 2 + (lam : ℂ) ^ 2 * Complex.I ^ 2 *
              ((Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ) * (Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ))) -
              ((k + 1 : ℕ) : ℂ) * ((δ : ℂ) + s * R) + (δ : ℂ) * s * R := by ring
      _ = ((δ : ℂ) ^ 2 - ((k + 1 : ℕ) : ℂ) * (lam : ℂ) ^ 2) -
              ((k + 1 : ℕ) : ℂ) * ((δ : ℂ) + s * R) + (δ : ℂ) * s * R := by
            rw [hsqk, Complex.I_sq]; ring
      _ = (-((k + 1 : ℕ) : ℂ) + s * R) * ((δ : ℂ) + s * R) := by
            linear_combination -hR2 - (R ^ 2) * hs2
  · simp only [jcSmoothOp_apply_one, Pi.smul_apply, nonphysStateSmooth_zero,
      nonphysStateSmooth_one, nonphysEnergy_def, map_smul,
      creatSmoothCLM_nonphysHermiteSmooth_succ, numberSmoothCLM_nonphysHermiteSmooth,
      smul_smul]
    rw [hk_real, ← sub_smul, ← add_smul]
    congr 1
    ring

/-- The nonphysical eigenvalue `ε_{-(k+1)}^±` is real if and only if `(k + 1) λ² ≤ δ²`. -/
theorem nonphysEnergy_im_eq_zero_iff (δ lam : ℝ) (k : ℕ) (plus : Bool) :
    (nonphysEnergy δ lam k plus).im = 0 ↔ ((k + 1 : ℕ) : ℝ) * lam ^ 2 ≤ δ ^ 2 := by
  rw [nonphysEnergy_def, Complex.add_im, Complex.neg_im, Complex.natCast_im, neg_zero, zero_add]
  by_cases h : ((k + 1 : ℕ) : ℝ) * lam ^ 2 ≤ δ ^ 2
  · rw [nonphysRad_of_le h]
    have him : ((if plus then (1 : ℂ) else -1) *
        (Real.sqrt (δ ^ 2 - ((k + 1 : ℕ) : ℝ) * lam ^ 2) : ℂ)).im = 0 := by
      cases plus <;> simp
    exact iff_of_true him h
  · simp only [nonphysRad_def, h, ↓reduceIte]
    have hlt : δ ^ 2 < ((k + 1 : ℕ) : ℝ) * lam ^ 2 := lt_of_not_ge h
    have hpos : Real.sqrt (((k : ℝ) + 1) * lam ^ 2 - δ ^ 2) ≠ 0 := by
      refine (Real.sqrt_pos.mpr (sub_pos.mpr ?_)).ne'
      push_cast at hlt
      exact hlt
    have hne : ((if plus then (1 : ℂ) else -1) *
        (Complex.I * (Real.sqrt (((k + 1 : ℕ) : ℝ) * lam ^ 2 - δ ^ 2) : ℂ))).im ≠ 0 := by
      cases plus <;> simp [hpos]
    exact ⟨hne, False.elim⟩

end NonphysicalStates

/-! ### 5. Differential Realization Equivalence (Section 3, Eqs. (3.1)–(3.3)) -/

section DifferentialRealization

/-- Smooth `2 × 2` Jaynes-Cummings potential matrix
`V(x) = ((x² + 1)/2 + δ, λ x / √2; λ x / √2, (x² - 1)/2 - δ)`. -/
def jcPotential (Ω : Opens ℝ) (δ lam : ℂ) : SmoothMat2 Ω :=
  let c : SmoothMap Ω ℂ := coordSmooth Ω
  let halfX2 : SmoothMap Ω ℂ := (1 / 2 : ℂ) • (c * c)
  let off : SmoothMap Ω ℂ := (lam / (Real.sqrt 2 : ℂ)) • c
  mat2
    (halfX2 + SmoothMap.const ((1 / 2 : ℂ) + δ))
    off
    off
    (halfX2 + SmoothMap.const (-(1 / 2 : ℂ) - δ))

theorem jcPotential_def (Ω : Opens ℝ) (δ lam : ℂ) :
    jcPotential Ω δ lam =
      let c := coordSmooth Ω
      let halfX2 := (1 / 2 : ℂ) • (c * c)
      let off := (lam / (Real.sqrt 2 : ℂ)) • c
      mat2
        (halfX2 + SmoothMap.const ((1 / 2 : ℂ) + δ))
        off
        off
        (halfX2 + SmoothMap.const (-(1 / 2 : ℂ) - δ)) :=
  rfl

@[simp, grind =]
theorem jcPotential_00 (Ω : Opens ℝ) (δ lam : ℂ) (x : Ω) :
    jcPotential Ω δ lam 0 0 x = (1 / 2 : ℂ) * ((x.1 : ℂ) ^ 2 + 1) + δ := by
  simp only [jcPotential_def, mat2_00, _root_.add_apply, _root_.smul_apply, _root_.mul_apply,
    coordSmooth_apply, SmoothMap.const_apply, smul_eq_mul]
  ring

@[simp, grind =]
theorem jcPotential_01 (Ω : Opens ℝ) (δ lam : ℂ) (x : Ω) :
    jcPotential Ω δ lam 0 1 x = lam / (Real.sqrt 2 : ℂ) * (x.1 : ℂ) := by
  simp only [jcPotential_def, mat2_01, _root_.smul_apply, coordSmooth_apply, smul_eq_mul]

@[simp, grind =]
theorem jcPotential_10 (Ω : Opens ℝ) (δ lam : ℂ) (x : Ω) :
    jcPotential Ω δ lam 1 0 x = lam / (Real.sqrt 2 : ℂ) * (x.1 : ℂ) := by
  simp only [jcPotential_def, mat2_10, _root_.smul_apply, coordSmooth_apply, smul_eq_mul]

@[simp, grind =]
theorem jcPotential_11 (Ω : Opens ℝ) (δ lam : ℂ) (x : Ω) :
    jcPotential Ω δ lam 1 1 x = (1 / 2 : ℂ) * ((x.1 : ℂ) ^ 2 - 1) - δ := by
  simp only [jcPotential_def, mat2_11, _root_.add_apply, _root_.smul_apply, _root_.mul_apply,
    coordSmooth_apply, SmoothMap.const_apply, smul_eq_mul]
  ring

/-- On every open set `Ω ⊆ ℝ`, `jcSmoothOp Ω δ λ` agrees with the matrix differential
Hamiltonian `-(1/2) ∂ₓ² + (λ / √2) γ ∂ₓ + jcPotential Ω δ λ`. -/
theorem jcSmoothOp_eq_darbouxBaseHamiltonian (Ω : Opens ℝ) (δ lam : ℂ) :
    jcSmoothOp Ω δ lam =
      darbouxBaseHamiltonian Ω (lam / (Real.sqrt 2 : ℂ)) (jcPotential Ω δ lam) := by
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  ext1 u
  refine funext fun i ↦ ?_
  ext x
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · rw [darbouxBaseHamiltonian_def, pow_two]
    simp only [jcSmoothOp_apply_zero, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_def, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, antiNumberSmoothCLM_apply, annihSmoothCLM_apply, derivSmoothCLM_apply_eq_deriv,
      mulSmoothMatOp_apply, Fin.sum_univ_two, constSmoothMat_apply, SmoothMap.mulLeftCLM_apply,
      gammaMat_def, mat2_00, mat2_01, diagDerivOp_apply, zero_mul, one_mul, zero_add,
      jcPotential_00, jcPotential_01]
    change (-(deriv (derivSmoothCLM Ω (u 0)).extend x.1) +
        ((x.1 : ℂ) ^ 2 + 1) * u 0 x) / 2 + δ * u 0 x +
        lam * ((Real.sqrt 2 : ℂ)⁻¹ * (deriv (u 1).extend x.1 + (x.1 : ℂ) * u 1 x)) =
      -(1 / 2) * deriv (derivSmoothCLM Ω (u 0)).extend x.1 +
        lam / (Real.sqrt 2 : ℂ) * deriv (u 1).extend x.1 +
        (((1 / 2 : ℂ) * ((x.1 : ℂ) ^ 2 + 1) + δ) * u 0 x +
          lam / (Real.sqrt 2 : ℂ) * (x.1 : ℂ) * u 1 x)
    rw [inv_eq_one_div]
    ring
  · rw [darbouxBaseHamiltonian_def, pow_two]
    simp only [jcSmoothOp_apply_one, add_apply, sub_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_def, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, numberSmoothCLM_apply, creatSmoothCLM_apply, derivSmoothCLM_apply_eq_deriv,
      mulSmoothMatOp_apply, Fin.sum_univ_two, constSmoothMat_apply, SmoothMap.mulLeftCLM_apply,
      gammaMat_def, mat2_10, mat2_11, diagDerivOp_apply, zero_mul, add_zero,
      jcPotential_10, jcPotential_11]
    change lam * ((Real.sqrt 2 : ℂ)⁻¹ * (-deriv (u 0).extend x.1 + (x.1 : ℂ) * u 0 x)) +
        ((-(deriv (derivSmoothCLM Ω (u 1)).extend x.1) +
          ((x.1 : ℂ) ^ 2 - 1) * u 1 x) / 2 - δ * u 1 x) =
      -(1 / 2) * deriv (derivSmoothCLM Ω (u 1)).extend x.1 +
        lam / (Real.sqrt 2 : ℂ) * (-1 * deriv (u 0).extend x.1) +
        (lam / (Real.sqrt 2 : ℂ) * (x.1 : ℂ) * u 0 x +
          ((1 / 2 : ℂ) * ((x.1 : ℂ) ^ 2 - 1) - δ) * u 1 x)
    rw [inv_eq_one_div]
    ring

end DifferentialRealization

end Papers.arxiv_2504_19943
