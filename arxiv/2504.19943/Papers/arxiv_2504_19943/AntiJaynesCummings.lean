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

public import Papers.arxiv_2504_19943.JaynesCummingsModel

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Anti-Jaynes-Cummings Hamiltonian and First SUSY Intertwining

This module formalizes Section 4 of `arXiv:2504.19943v2`: constructing the anti-Jaynes-Cummings
Hamiltonian `H_aJC` from the Jaynes-Cummings Hamiltonian `H_JC` via the seed pair
`(Ψ₀⁻, Φ₀⁺)`, establishing its unitary equivalences under `σ_z` and `σ_y`, determining its exact
spectrum and eigenstates (with the counterexample `erratum_eq47_ajc_eigenstate`), characterizing
the kernels and `L²` adjointness of `L` and `L⁺`, proving commutation with the symmetry
`L L⁺`, and recovering `H_JC` as the anti-partner of `H_aJC`.

## Main declarations

* `ajcSchwartzMat`, `ajcSchwartzOp`,
  `ajcSmoothMat`, `ajcSmoothOp`:
  the anti-Jaynes-Cummings Hamiltonian `H_aJC(δ, λ)` on `SpinorSchwartz` and `SpinorSmooth Ω`.
* `ajcIntertwinerSchwartz`, `ajcIntertwinerSmooth`,
  `ajcAdjointIntertwinerSchwartz`, `ajcAdjointIntertwinerSmooth`:
  the intertwining operator `L = diag(-a⁺, a⁻)` and its formal adjoint `L⁺ = diag(-a⁻, a⁺)`.
* `ajcSeedMat`, `ajcSeedMat_det_ne_zero`,
  `darbouxSuperpotential_ajcSeedMat`, `ajc_darboux_intertwine`:
  Section 4 derivation of `L` and `H_aJC` from `darboux_intertwine` using seed `(Ψ₀⁻, Φ₀⁺)`.
* `ajcTildeTSchwartzOp`, `sigmaZ_conj_ajcSchwartzOp`,
  `sigmaY_conj_ajcSchwartzOp`, `inner_toSpinorLp_sigmaY`:
  unitary equivalences via `T = σ_z` and `S = σ_y` relating `H_aJC(δ, λ)` to `H_JC(-δ, λ)`.
* `ajcGroundEnergy`, `ajcGroundSchwartz`,
  `ajcStateSchwartz`, `ajcPrintedStateSchwartz`,
  `erratum_eq47_ajc_eigenstate`:
  ground and excited eigenstates of `H_aJC`, with the counterexample to the printed `-δ ± ...`
  amplitude formula.
* `finrank_ker_ajcIntertwinerSchwartz`,
  `finrank_ker_ajcIntertwinerSmooth`,
  `ajcAdjointIntertwinerSchwartz_comp_ajcIntertwinerSchwartz`,
  `ajcExcitationNumberSchwartzOp`,
  `ajcSmoothOp_reverse_darboux_intertwine`:
  exact kernels, `L⁺ L = N_e`, symmetry `[H_aJC, L L⁺] = 0`, and recovery of `H_JC` from `H_aJC`.

## Source correspondence

* Section 4 (`25_JC_13august_arxiv_V2.tex`, lines 517–674):
  * Eq (4.1)–(4.3): `ajcSeedMat`, `ajcIntertwinerSmooth`, `ajcSmoothOp`,
    `ajc_darboux_intertwine`.
  * Eqs (4.4)–(4.6): `ajcTildeTSchwartzOp`,
    `sigmaZ_conj_ajcSchwartzOp`, `sigmaY_conj_ajcSchwartzOp`.
  * Eqs (4.7)–(4.8): `ajcGroundSchwartz`, `ajcSchwartzOp_ajcGroundSchwartz`, `ajcStateSchwartz`,
    `ajcSchwartzOp_ajcStateSchwartz`, `erratum_eq47_ajc_eigenstate`.
  * Eqs (4.9)–(4.10): `ajcIntertwinerSchwartz_physState`,
    `ajcAdjointIntertwinerSchwartz_ajcState`, `ajcIntertwinerSchwartz_physGround`,
    `ajcAdjointIntertwinerSchwartz_ajcGround`, `finrank_ker_ajcIntertwinerSchwartz`.
  * Eqs (4.11)–(4.13): `ajcAdjointIntertwinerSchwartz`, `inner_toSpinorLp_ajcIntertwiner`,
    `ajcAdjointIntertwinerSchwartz_comp_ajcIntertwinerSchwartz`,
    `ajcExcitationNumberSchwartzOp`, `ajcSchwartzOp_comm_ajcExcitationNumber`.
  * Anti-anti-JC (lines 672–673): `ajcSeedMatRev`, `ajcSmoothOp_reverse_darboux_intertwine`.

## Formalization Notes

* Eq (4.7) (line 590): the upper component of the printed eigenstate `\widetilde\Psi_n^\pm` carries
  the coefficient `-\delta \pm \sqrt{\delta^2 + n\lambda^2}` instead of
  `-(\delta \pm \sqrt{\delta^2 + n\lambda^2}) = -\delta \mp \sqrt{\delta^2 + n\lambda^2}`.
  For every `λ ≠ 0`, `δ ∈ ℝ`, and `n ≥ 1`, the printed spinor fails the eigenvalue equation with
  `\widetilde\varepsilon_n^\pm` (`erratum_eq47_ajc_eigenstate`).
-/

@[expose] public noncomputable section

open Complex MeasureTheory Matrix SchwartzMap SmoothMap TopologicalSpace
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2504_19943

/-! ### 1. Anti-JC Hamiltonian and Intertwining Operators (Eqs. (4.2)–(4.3), (4.11)) -/

section Operators

/-- Operator matrix of `H_aJC(δ, λ) = (a⁺ a⁻ + δ, -λ a⁺; -λ a⁻, a⁻ a⁺ - δ)` on `𝓢(ℝ, ℂ)`. -/
def ajcSchwartzMat (δ lam : ℂ) : Matrix (Fin 2) (Fin 2) (𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) :=
  mat2
    (numberSchwartzCLM + δ • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))
    (-lam • creatSchwartzCLM)
    (-lam • annihSchwartzCLM)
    (antiNumberSchwartzCLM - δ • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))

theorem ajcSchwartzMat_def (δ lam : ℂ) :
    ajcSchwartzMat δ lam =
      mat2
        (numberSchwartzCLM + δ • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))
        (-lam • creatSchwartzCLM)
        (-lam • annihSchwartzCLM)
        (antiNumberSchwartzCLM - δ • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) :=
  rfl

/-- Anti-Jaynes-Cummings Hamiltonian `H_aJC(δ, λ)` on `SpinorSchwartz`. -/
def ajcSchwartzOp (δ lam : ℂ) : SpinorSchwartz →L[ℂ] SpinorSchwartz :=
  matOpCLM (ajcSchwartzMat δ lam)

theorem ajcSchwartzOp_def (δ lam : ℂ) :
    ajcSchwartzOp δ lam = matOpCLM (ajcSchwartzMat δ lam) :=
  rfl

@[simp, grind =]
theorem ajcSchwartzOp_apply_zero (δ lam : ℂ) (u : SpinorSchwartz) :
    ajcSchwartzOp δ lam u 0 =
      numberSchwartzCLM (u 0) + δ • u 0 - lam • creatSchwartzCLM (u 1) := by
  rw [ajcSchwartzOp_def, ajcSchwartzMat_def, matOpCLM_apply, Fin.sum_univ_two]
  simp [sub_eq_add_neg]

@[simp, grind =]
theorem ajcSchwartzOp_apply_one (δ lam : ℂ) (u : SpinorSchwartz) :
    ajcSchwartzOp δ lam u 1 =
      -(lam • annihSchwartzCLM (u 0)) + (antiNumberSchwartzCLM (u 1) - δ • u 1) := by
  rw [ajcSchwartzOp_def, ajcSchwartzMat_def, matOpCLM_apply, Fin.sum_univ_two]
  simp

/-- Operator matrix of `H_aJC(δ, λ)` on `SmoothMap Ω ℂ`. -/
def ajcSmoothMat (Ω : Opens ℝ) (δ lam : ℂ) :
    Matrix (Fin 2) (Fin 2) (SmoothMap Ω ℂ →L[ℂ] SmoothMap Ω ℂ) :=
  mat2
    (numberSmoothCLM Ω + δ • ContinuousLinearMap.id ℂ (SmoothMap Ω ℂ))
    (-lam • creatSmoothCLM Ω)
    (-lam • annihSmoothCLM Ω)
    (antiNumberSmoothCLM Ω - δ • ContinuousLinearMap.id ℂ (SmoothMap Ω ℂ))

theorem ajcSmoothMat_def (Ω : Opens ℝ) (δ lam : ℂ) :
    ajcSmoothMat Ω δ lam =
      mat2
        (numberSmoothCLM Ω + δ • ContinuousLinearMap.id ℂ (SmoothMap Ω ℂ))
        (-lam • creatSmoothCLM Ω)
        (-lam • annihSmoothCLM Ω)
        (antiNumberSmoothCLM Ω - δ • ContinuousLinearMap.id ℂ (SmoothMap Ω ℂ)) :=
  rfl

/-- Anti-Jaynes-Cummings Hamiltonian `H_aJC(δ, λ)` on `SpinorSmooth Ω`. -/
def ajcSmoothOp (Ω : Opens ℝ) (δ lam : ℂ) : SpinorSmooth Ω →L[ℂ] SpinorSmooth Ω :=
  matOpCLM (ajcSmoothMat Ω δ lam)

theorem ajcSmoothOp_def (Ω : Opens ℝ) (δ lam : ℂ) :
    ajcSmoothOp Ω δ lam = matOpCLM (ajcSmoothMat Ω δ lam) :=
  rfl

@[simp, grind =]
theorem ajcSmoothOp_apply_zero (Ω : Opens ℝ) (δ lam : ℂ) (u : SpinorSmooth Ω) :
    ajcSmoothOp Ω δ lam u 0 =
      numberSmoothCLM Ω (u 0) + δ • u 0 - lam • creatSmoothCLM Ω (u 1) := by
  rw [ajcSmoothOp_def, ajcSmoothMat_def, matOpCLM_apply, Fin.sum_univ_two]
  simp [sub_eq_add_neg]

@[simp, grind =]
theorem ajcSmoothOp_apply_one (Ω : Opens ℝ) (δ lam : ℂ) (u : SpinorSmooth Ω) :
    ajcSmoothOp Ω δ lam u 1 =
      -(lam • annihSmoothCLM Ω (u 0)) + (antiNumberSmoothCLM Ω (u 1) - δ • u 1) := by
  rw [ajcSmoothOp_def, ajcSmoothMat_def, matOpCLM_apply, Fin.sum_univ_two]
  simp

@[simp]
theorem toSpinorSmoothTopCLM_ajcSchwartzOp (δ lam : ℂ) (u : SpinorSchwartz) :
    toSpinorSmoothTopCLM (ajcSchwartzOp δ lam u) =
      ajcSmoothOp ⊤ δ lam (toSpinorSmoothTopCLM u) := by
  refine funext fun i ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    simp [map_add, map_sub, map_neg, map_smul]

/-- Intertwining operator `L = diag(-a⁺, a⁻)` on `SpinorSchwartz`. -/
def ajcIntertwinerSchwartz : SpinorSchwartz →L[ℂ] SpinorSchwartz :=
  matOpCLM (mat2 (-creatSchwartzCLM) 0 0 annihSchwartzCLM)

theorem ajcIntertwinerSchwartz_def :
    ajcIntertwinerSchwartz = matOpCLM (mat2 (-creatSchwartzCLM) 0 0 annihSchwartzCLM) :=
  rfl

@[simp, grind =]
theorem ajcIntertwinerSchwartz_apply_zero (u : SpinorSchwartz) :
    ajcIntertwinerSchwartz u 0 = -creatSchwartzCLM (u 0) := by
  rw [ajcIntertwinerSchwartz_def, matOpCLM_apply, Fin.sum_univ_two]
  simp

@[simp, grind =]
theorem ajcIntertwinerSchwartz_apply_one (u : SpinorSchwartz) :
    ajcIntertwinerSchwartz u 1 = annihSchwartzCLM (u 1) := by
  rw [ajcIntertwinerSchwartz_def, matOpCLM_apply, Fin.sum_univ_two]
  simp

/-- Intertwining operator `L = diag(-a⁺, a⁻)` on `SpinorSmooth Ω`. -/
def ajcIntertwinerSmooth (Ω : Opens ℝ) : SpinorSmooth Ω →L[ℂ] SpinorSmooth Ω :=
  matOpCLM (mat2 (-creatSmoothCLM Ω) 0 0 (annihSmoothCLM Ω))

theorem ajcIntertwinerSmooth_def (Ω : Opens ℝ) :
    ajcIntertwinerSmooth Ω = matOpCLM (mat2 (-creatSmoothCLM Ω) 0 0 (annihSmoothCLM Ω)) :=
  rfl

@[simp, grind =]
theorem ajcIntertwinerSmooth_apply_zero (Ω : Opens ℝ) (u : SpinorSmooth Ω) :
    ajcIntertwinerSmooth Ω u 0 = -creatSmoothCLM Ω (u 0) := by
  rw [ajcIntertwinerSmooth_def, matOpCLM_apply, Fin.sum_univ_two]
  simp

@[simp, grind =]
theorem ajcIntertwinerSmooth_apply_one (Ω : Opens ℝ) (u : SpinorSmooth Ω) :
    ajcIntertwinerSmooth Ω u 1 = annihSmoothCLM Ω (u 1) := by
  rw [ajcIntertwinerSmooth_def, matOpCLM_apply, Fin.sum_univ_two]
  simp

@[simp]
theorem toSpinorSmoothTopCLM_ajcIntertwinerSchwartz (u : SpinorSchwartz) :
    toSpinorSmoothTopCLM (ajcIntertwinerSchwartz u) =
      ajcIntertwinerSmooth ⊤ (toSpinorSmoothTopCLM u) := by
  refine funext fun i ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp

/-- Formal adjoint intertwining operator `L⁺ = diag(-a⁻, a⁺)` on `SpinorSchwartz`. -/
def ajcAdjointIntertwinerSchwartz : SpinorSchwartz →L[ℂ] SpinorSchwartz :=
  matOpCLM (mat2 (-annihSchwartzCLM) 0 0 creatSchwartzCLM)

theorem ajcAdjointIntertwinerSchwartz_def :
    ajcAdjointIntertwinerSchwartz = matOpCLM (mat2 (-annihSchwartzCLM) 0 0 creatSchwartzCLM) :=
  rfl

@[simp, grind =]
theorem ajcAdjointIntertwinerSchwartz_apply_zero (u : SpinorSchwartz) :
    ajcAdjointIntertwinerSchwartz u 0 = -annihSchwartzCLM (u 0) := by
  rw [ajcAdjointIntertwinerSchwartz_def, matOpCLM_apply, Fin.sum_univ_two]
  simp

@[simp, grind =]
theorem ajcAdjointIntertwinerSchwartz_apply_one (u : SpinorSchwartz) :
    ajcAdjointIntertwinerSchwartz u 1 = creatSchwartzCLM (u 1) := by
  rw [ajcAdjointIntertwinerSchwartz_def, matOpCLM_apply, Fin.sum_univ_two]
  simp

/-- Formal adjoint intertwining operator `L⁺ = diag(-a⁻, a⁺)` on `SpinorSmooth Ω`. -/
def ajcAdjointIntertwinerSmooth (Ω : Opens ℝ) : SpinorSmooth Ω →L[ℂ] SpinorSmooth Ω :=
  matOpCLM (mat2 (-annihSmoothCLM Ω) 0 0 (creatSmoothCLM Ω))

theorem ajcAdjointIntertwinerSmooth_def (Ω : Opens ℝ) :
    ajcAdjointIntertwinerSmooth Ω = matOpCLM (mat2 (-annihSmoothCLM Ω) 0 0 (creatSmoothCLM Ω)) :=
  rfl

@[simp, grind =]
theorem ajcAdjointIntertwinerSmooth_apply_zero (Ω : Opens ℝ) (u : SpinorSmooth Ω) :
    ajcAdjointIntertwinerSmooth Ω u 0 = -annihSmoothCLM Ω (u 0) := by
  rw [ajcAdjointIntertwinerSmooth_def, matOpCLM_apply, Fin.sum_univ_two]
  simp

@[simp, grind =]
theorem ajcAdjointIntertwinerSmooth_apply_one (Ω : Opens ℝ) (u : SpinorSmooth Ω) :
    ajcAdjointIntertwinerSmooth Ω u 1 = creatSmoothCLM Ω (u 1) := by
  rw [ajcAdjointIntertwinerSmooth_def, matOpCLM_apply, Fin.sum_univ_two]
  simp

@[simp]
theorem toSpinorSmoothTopCLM_ajcAdjointIntertwinerSchwartz (u : SpinorSchwartz) :
    toSpinorSmoothTopCLM (ajcAdjointIntertwinerSchwartz u) =
      ajcAdjointIntertwinerSmooth ⊤ (toSpinorSmoothTopCLM u) := by
  refine funext fun i ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp

end Operators

/-! ### 2. Seed Matrix `(Ψ₀⁻, Φ₀⁺)`, Superpotential `W₀`, and Darboux Derivation -/

section DarbouxDerivation

/-- Seed matrix `M₀ = (Ψ₀⁻, Φ₀⁺) = (0, ϕ_{-1}; ψ₀, 0)` on `(⊤ : Opens ℝ)`. -/
def ajcSeedMat : SmoothMat2 (⊤ : Opens ℝ) :=
  mat2 0 (nonphysHermiteSmooth 0) (hermiteSmooth 0) 0

theorem ajcSeedMat_def :
    ajcSeedMat = mat2 0 (nonphysHermiteSmooth 0) (hermiteSmooth 0) 0 :=
  rfl

/-- Pointwise product `ϕ_{-1}(x) ψ₀(x) = π^{-1/2}` of the nonphysical and physical Gaussians. -/
lemma nonphysHermiteSmooth_zero_mul_hermiteSmooth_zero (x : (⊤ : Opens ℝ)) :
    nonphysHermiteSmooth 0 x * hermiteSmooth 0 x = ((Real.sqrt Real.pi : ℝ)⁻¹ : ℂ) := by
  rw [nonphysHermiteSmooth_zero_apply, hermiteSmooth_apply, TauCeti.hermiteFunction_zero]
  norm_cast
  have hsq : Real.sqrt (Real.sqrt Real.pi) * Real.sqrt (Real.sqrt Real.pi) = Real.sqrt Real.pi :=
    Real.mul_self_sqrt (Real.sqrt_nonneg Real.pi)
  calc
    Real.exp (x.1 ^ 2 / 2) / Real.sqrt (Real.sqrt Real.pi) *
        (Real.exp (-(x.1 ^ 2 / 2)) / Real.sqrt (Real.sqrt Real.pi))
        = (Real.exp (x.1 ^ 2 / 2) * Real.exp (-(x.1 ^ 2 / 2))) /
            (Real.sqrt (Real.sqrt Real.pi) * Real.sqrt (Real.sqrt Real.pi)) := by ring
    _ = (Real.sqrt Real.pi)⁻¹ := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, hsq, one_div]

/-- The seed matrix `M₀` has nowhere-vanishing determinant `-π^{-1/2}` on `ℝ`. -/
theorem ajcSeedMat_det_ne_zero (x : (⊤ : Opens ℝ)) : (ajcSeedMat.det) x ≠ 0 := by
  rw [ajcSeedMat_def, det_mat2]
  simp only [_root_.neg_apply, _root_.mul_apply, zero_mul, zero_sub, neg_ne_zero]
  rw [nonphysHermiteSmooth_zero_mul_hermiteSmooth_zero]
  exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne')

/-- Smooth derivative identity `∂ₓ ψ₀ = -x ψ₀` for the ground-state Gaussian. -/
lemma derivSmoothCLM_hermiteSmooth_zero :
    derivSmoothCLM ⊤ (hermiteSmooth 0) = -(coordSmooth ⊤ * hermiteSmooth 0) := by
  have ha := annihSmoothCLM_hermiteSmooth 0
  rw [Nat.zero_sub, Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero, zero_smul] at ha
  ext x
  have hx := congrArg (fun u : SmoothMap (⊤ : Opens ℝ) ℂ ↦ u x) ha
  rw [annihSmoothCLM_apply, zero_apply] at hx
  have hs2 : ((Real.sqrt 2 : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne')
  have h1 := (mul_eq_zero.mp hx).resolve_left hs2
  rw [derivSmoothCLM_apply_eq_deriv, neg_apply, _root_.mul_apply, coordSmooth_apply]
  linear_combination h1

/-- Smooth derivative identity `∂ₓ ϕ_{-1} = x ϕ_{-1}` for the nonphysical Gaussian seed. -/
lemma derivSmoothCLM_nonphysHermiteSmooth_zero :
    derivSmoothCLM ⊤ (nonphysHermiteSmooth 0) = coordSmooth ⊤ * nonphysHermiteSmooth 0 := by
  have hc := creatSmoothCLM_nonphysHermiteSmooth_zero
  ext x
  have hx := congrArg (fun u : SmoothMap (⊤ : Opens ℝ) ℂ ↦ u x) hc
  rw [creatSmoothCLM_apply, zero_apply] at hx
  have hs2 : ((Real.sqrt 2 : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne')
  have h1 := (mul_eq_zero.mp hx).resolve_left hs2
  rw [derivSmoothCLM_apply_eq_deriv, _root_.mul_apply, coordSmooth_apply]
  linear_combination -h1

/-- On `SmoothMap ⊤ ℂ`, `physGroundSmooth` is a `(-δ)`-eigenstate of `H_JC(δ, λ)` for every
`δ, λ : ℂ`. -/
theorem jcSmoothOp_physGroundSmooth_complex (δ lam : ℂ) :
    jcSmoothOp ⊤ δ lam physGroundSmooth = (-δ) • physGroundSmooth := by
  refine funext fun i ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp [physGroundSmooth_zero, physGroundSmooth_one]
  · simp [physGroundSmooth_zero, physGroundSmooth_one]

/-- The seed matrix `M₀` satisfies `H_JC M₀ = M₀ diag(-δ, δ)`. -/
theorem opActMat_jcSmoothOp_ajcSeedMat (δ lam : ℂ) :
    opActMat (jcSmoothOp ⊤ δ lam) ajcSeedMat =
      ajcSeedMat * constSmoothMat ⊤ (mat2 (-δ) 0 0 δ) := by
  ext i k x
  have h0 : jcSmoothOp ⊤ δ lam (fun j ↦ ajcSeedMat j 0) = (-δ) • (fun j ↦ ajcSeedMat j 0) := by
    have hcol : (fun j ↦ ajcSeedMat j 0) = physGroundSmooth := by
      refine funext fun j ↦ ?_
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
        simp [ajcSeedMat_def, physGroundSmooth_zero, physGroundSmooth_one]
    rw [hcol, jcSmoothOp_physGroundSmooth_complex]
  have h1 : jcSmoothOp ⊤ δ lam (fun j ↦ ajcSeedMat j 1) = δ • (fun j ↦ ajcSeedMat j 1) := by
    have hcol : (fun j ↦ ajcSeedMat j 1) = nonphysGroundSmooth := by
      refine funext fun j ↦ ?_
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
        simp [ajcSeedMat_def, nonphysGroundSmooth_zero, nonphysGroundSmooth_one]
    rw [hcol, jcSmoothOp_nonphysGroundSmooth, nonphysGroundEnergy_def]
  rw [opActMat_apply, Matrix.mul_apply, Fin.sum_univ_two]
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · rw [h0]
    simp [smul_eq_mul, mul_comm]
  · rw [h1]
    simp [smul_eq_mul, mul_comm]

/-- Explicit superpotential `W₀ = M₀' M₀⁻¹ = diag(x, -x)` associated with `(Ψ₀⁻, Φ₀⁺)`. -/
def ajcSuperpotential : SmoothMat2 (⊤ : Opens ℝ) :=
  mat2 (coordSmooth ⊤) 0 0 (-coordSmooth ⊤)

theorem ajcSuperpotential_def :
    ajcSuperpotential = mat2 (coordSmooth ⊤) 0 0 (-coordSmooth ⊤) :=
  rfl

/-- `darbouxSuperpotential` evaluated on `ajcSeedMat` yields `diag(x, -x)`. -/
theorem darbouxSuperpotential_ajcSeedMat :
    darbouxSuperpotential ⊤ ajcSeedMat ajcSeedMat_det_ne_zero = ajcSuperpotential := by
  have hm : matDeriv ⊤ ajcSeedMat = ajcSuperpotential * ajcSeedMat := by
    rw [ajcSeedMat_def, ajcSuperpotential_def, mat2_mul]
    apply mat2_ext
    · rw [matDeriv_apply, mat2_00, map_zero]
      simp
    · simp [derivSmoothCLM_nonphysHermiteSmooth_zero]
    · simp [derivSmoothCLM_hermiteSmooth_zero]
    · rw [matDeriv_apply, mat2_11, map_zero]
      simp
  rw [darbouxSuperpotential_def, hm, Matrix.mul_assoc,
    mul_smoothMatInv ajcSeedMat ajcSeedMat_det_ne_zero, Matrix.mul_one]

/-- The Darboux intertwiner for `W₀ = diag(x, -x)` equals `L = diag(-a⁺, a⁻)`. -/
theorem darbouxIntertwiner_ajcSuperpotential :
    darbouxIntertwiner ⊤ ajcSuperpotential = ajcIntertwinerSmooth ⊤ := by
  ext1 u
  refine funext fun i ↦ ?_
  ext x
  rw [darbouxIntertwiner_def, ajcIntertwinerSmooth_def]
  have hs2 : ((Real.sqrt 2 : ℂ)⁻¹) = 1 / (Real.sqrt 2 : ℂ) := inv_eq_one_div _
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp only [smul_apply, sub_apply, Pi.smul_apply, Pi.sub_apply, diagDerivOp_apply,
      mulSmoothMatOp_apply, ajcSuperpotential_def, Fin.sum_univ_two, mat2_00, mat2_01,
      _root_.add_apply, zero_apply, add_zero, matOpCLM_apply, neg_apply, creatSmoothCLM_apply,
      derivSmoothCLM_apply_eq_deriv, SmoothMap.mulLeftCLM_apply, coordSmooth_apply, smul_eq_mul,
      hs2]
    ring
  · simp only [smul_apply, sub_apply, Pi.smul_apply, Pi.sub_apply, diagDerivOp_apply,
      mulSmoothMatOp_apply, ajcSuperpotential_def, Fin.sum_univ_two, mat2_10, mat2_11,
      _root_.add_apply, zero_apply, zero_add, matOpCLM_apply, annihSmoothCLM_apply,
      derivSmoothCLM_apply_eq_deriv, SmoothMap.mulLeftCLM_apply, neg_apply, coordSmooth_apply,
      smul_eq_mul, hs2]
    ring

/-- Shifted matrix potential `Ṽ` whose differential Hamiltonian equals `ajcSmoothOp`. -/
def ajcPotential (Ω : Opens ℝ) (δ lam : ℂ) : SmoothMat2 Ω :=
  let c : SmoothMap Ω ℂ := coordSmooth Ω
  let halfX2 : SmoothMap Ω ℂ := (1 / 2 : ℂ) • (c * c)
  let off : SmoothMap Ω ℂ := -(lam / (Real.sqrt 2 : ℂ)) • c
  mat2
    (halfX2 + SmoothMap.const (-(1 / 2 : ℂ) + δ))
    off
    off
    (halfX2 + SmoothMap.const ((1 / 2 : ℂ) - δ))

theorem ajcPotential_def (Ω : Opens ℝ) (δ lam : ℂ) :
    ajcPotential Ω δ lam =
      let c := coordSmooth Ω
      let halfX2 := (1 / 2 : ℂ) • (c * c)
      let off := -(lam / (Real.sqrt 2 : ℂ)) • c
      mat2
        (halfX2 + SmoothMap.const (-(1 / 2 : ℂ) + δ))
        off
        off
        (halfX2 + SmoothMap.const ((1 / 2 : ℂ) - δ)) :=
  rfl

@[simp, grind =]
theorem ajcPotential_00 (Ω : Opens ℝ) (δ lam : ℂ) (x : Ω) :
    ajcPotential Ω δ lam 0 0 x = (1 / 2 : ℂ) * ((x.1 : ℂ) ^ 2 - 1) + δ := by
  simp only [ajcPotential_def, mat2_00, _root_.add_apply, _root_.smul_apply, _root_.mul_apply,
    coordSmooth_apply, SmoothMap.const_apply, smul_eq_mul]
  ring

@[simp, grind =]
theorem ajcPotential_01 (Ω : Opens ℝ) (δ lam : ℂ) (x : Ω) :
    ajcPotential Ω δ lam 0 1 x = -(lam / (Real.sqrt 2 : ℂ)) * (x.1 : ℂ) := by
  simp only [ajcPotential_def, mat2_01, _root_.smul_apply, coordSmooth_apply, smul_eq_mul]

@[simp, grind =]
theorem ajcPotential_10 (Ω : Opens ℝ) (δ lam : ℂ) (x : Ω) :
    ajcPotential Ω δ lam 1 0 x = -(lam / (Real.sqrt 2 : ℂ)) * (x.1 : ℂ) := by
  simp only [ajcPotential_def, mat2_10, _root_.smul_apply, coordSmooth_apply, smul_eq_mul]

@[simp, grind =]
theorem ajcPotential_11 (Ω : Opens ℝ) (δ lam : ℂ) (x : Ω) :
    ajcPotential Ω δ lam 1 1 x = (1 / 2 : ℂ) * ((x.1 : ℂ) ^ 2 + 1) - δ := by
  simp only [ajcPotential_def, mat2_11, _root_.add_apply, _root_.smul_apply, _root_.mul_apply,
    coordSmooth_apply, SmoothMap.const_apply, smul_eq_mul]
  ring

/-- Adding the Darboux shift of `W₀ = diag(x, -x)` to `jcPotential` gives `ajcPotential`. -/
theorem jcPotential_add_darbouxPotentialShift_ajc (δ lam : ℂ) :
    jcPotential ⊤ δ lam + darbouxPotentialShift ⊤ (lam / (Real.sqrt 2 : ℂ)) ajcSuperpotential =
      ajcPotential ⊤ δ lam := by
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  ext i j x
  rw [darbouxPotentialShift_def]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.mul_apply, Fin.sum_univ_two, matDeriv_apply, ajcSuperpotential_def,
      constSmoothMat_apply, gammaMat_def, mat2_00, mat2_01, mat2_10,
      _root_.add_apply, _root_.sub_apply, _root_.neg_apply, _root_.smul_apply, _root_.mul_apply,
      _root_.zero_apply, _root_.one_apply, derivSmoothCLM_coordSmooth, smul_eq_mul, jcPotential_00,
      ajcPotential_00]
    ring
  · simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.mul_apply, Fin.sum_univ_two, matDeriv_apply, ajcSuperpotential_def,
      constSmoothMat_apply, gammaMat_def, mat2_00, mat2_01, mat2_11,
      _root_.add_apply, _root_.sub_apply, _root_.neg_apply, _root_.smul_apply, _root_.mul_apply,
      map_zero, zero_apply, coordSmooth_apply, smul_eq_mul, jcPotential_01, ajcPotential_01]
    field_simp [h2]
    ring
  · simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.mul_apply, Fin.sum_univ_two, matDeriv_apply, ajcSuperpotential_def,
      constSmoothMat_apply, gammaMat_def, mat2_00, mat2_10, mat2_11,
      _root_.add_apply, _root_.sub_apply, _root_.neg_apply, _root_.smul_apply, _root_.mul_apply,
      map_zero, zero_apply, coordSmooth_apply, smul_eq_mul, jcPotential_10, ajcPotential_10]
    field_simp [h2]
    ring
  · simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.mul_apply, Fin.sum_univ_two, matDeriv_apply, ajcSuperpotential_def,
      constSmoothMat_apply, gammaMat_def, mat2_01, mat2_10, mat2_11,
      _root_.add_apply, _root_.sub_apply, _root_.neg_apply, _root_.smul_apply, _root_.mul_apply,
      _root_.zero_apply, _root_.one_apply, map_neg, derivSmoothCLM_coordSmooth, smul_eq_mul,
      jcPotential_11, ajcPotential_11]
    ring

/-- Differential-operator equivalence `H_aJC = -(1/2) ∂ₓ² + (λ/√2) γ ∂ₓ + Ṽ`. -/
theorem ajcSmoothOp_eq_darbouxBaseHamiltonian (Ω : Opens ℝ) (δ lam : ℂ) :
    ajcSmoothOp Ω δ lam =
      darbouxBaseHamiltonian Ω (lam / (Real.sqrt 2 : ℂ)) (ajcPotential Ω δ lam) := by
  ext1 u
  refine funext fun i ↦ ?_
  ext x
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · rw [darbouxBaseHamiltonian_def, pow_two]
    simp only [ajcSmoothOp_apply_zero, sub_apply, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_def, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, numberSmoothCLM_apply, creatSmoothCLM_apply, derivSmoothCLM_apply_eq_deriv,
      mulSmoothMatOp_apply, Fin.sum_univ_two, constSmoothMat_apply, SmoothMap.mulLeftCLM_apply,
      gammaMat_def, mat2_00, mat2_01, diagDerivOp_apply, zero_mul, one_mul, zero_add,
      ajcPotential_00, ajcPotential_01]
    change (-(deriv (derivSmoothCLM Ω (u 0)).extend x.1) +
        ((x.1 : ℂ) ^ 2 - 1) * u 0 x) / 2 + δ * u 0 x -
        lam * ((Real.sqrt 2 : ℂ)⁻¹ * (-deriv (u 1).extend x.1 + (x.1 : ℂ) * u 1 x)) =
      -(1 / 2) * deriv (derivSmoothCLM Ω (u 0)).extend x.1 +
        lam / (Real.sqrt 2 : ℂ) * deriv (u 1).extend x.1 +
        (((1 / 2 : ℂ) * ((x.1 : ℂ) ^ 2 - 1) + δ) * u 0 x +
          -(lam / (Real.sqrt 2 : ℂ)) * (x.1 : ℂ) * u 1 x)
    rw [inv_eq_one_div]
    ring
  · rw [darbouxBaseHamiltonian_def, pow_two]
    simp only [ajcSmoothOp_apply_one, add_apply, neg_apply, sub_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_def, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, annihSmoothCLM_apply, antiNumberSmoothCLM_apply, derivSmoothCLM_apply_eq_deriv,
      mulSmoothMatOp_apply, Fin.sum_univ_two, constSmoothMat_apply, SmoothMap.mulLeftCLM_apply,
      gammaMat_def, mat2_10, mat2_11, diagDerivOp_apply, zero_mul, add_zero,
      ajcPotential_10, ajcPotential_11]
    change -(lam * ((Real.sqrt 2 : ℂ)⁻¹ * (deriv (u 0).extend x.1 + (x.1 : ℂ) * u 0 x))) +
        ((-(deriv (derivSmoothCLM Ω (u 1)).extend x.1) +
          ((x.1 : ℂ) ^ 2 + 1) * u 1 x) / 2 - δ * u 1 x) =
      -(1 / 2) * deriv (derivSmoothCLM Ω (u 1)).extend x.1 +
        lam / (Real.sqrt 2 : ℂ) * (-1 * deriv (u 0).extend x.1) +
        (-(lam / (Real.sqrt 2 : ℂ)) * (x.1 : ℂ) * u 0 x +
          ((1 / 2 : ℂ) * ((x.1 : ℂ) ^ 2 + 1) - δ) * u 1 x)
    rw [inv_eq_one_div]
    ring

/-- Matrix Darboux intertwining `L H_JC = H_aJC L` derived on the seed pair `(Ψ₀⁻, Φ₀⁺)`. -/
theorem ajc_darboux_intertwine (δ lam : ℂ) :
    opActMat (ajcIntertwinerSmooth ⊤) ajcSeedMat = 0 ∧
      (ajcIntertwinerSmooth ⊤).comp (jcSmoothOp ⊤ δ lam) =
        (ajcSmoothOp ⊤ δ lam).comp (ajcIntertwinerSmooth ⊤) := by
  have hseed := opActMat_jcSmoothOp_ajcSeedMat δ lam
  rw [jcSmoothOp_eq_darbouxBaseHamiltonian] at hseed
  have hdt := darboux_intertwine (lam / (Real.sqrt 2 : ℂ)) (jcPotential ⊤ δ lam) ajcSeedMat
    (mat2 (-δ) 0 0 δ) ajcSeedMat_det_ne_zero hseed
  dsimp only at hdt
  rw [darbouxSuperpotential_ajcSeedMat, darbouxIntertwiner_ajcSuperpotential,
    jcPotential_add_darbouxPotentialShift_ajc, ← jcSmoothOp_eq_darbouxBaseHamiltonian,
    ← ajcSmoothOp_eq_darbouxBaseHamiltonian] at hdt
  exact hdt

/-- `L H_JC = H_aJC L` on `SpinorSmooth Ω` for every open set `Ω ⊆ ℝ`. -/
theorem ajcIntertwinerSmooth_comp_jcSmoothOp (Ω : Opens ℝ) (δ lam : ℂ) :
    (ajcIntertwinerSmooth Ω).comp (jcSmoothOp Ω δ lam) =
      (ajcSmoothOp Ω δ lam).comp (ajcIntertwinerSmooth Ω) := by
  ext1 u
  refine funext fun i ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp only [ContinuousLinearMap.comp_apply, ajcIntertwinerSmooth_apply_zero,
      jcSmoothOp_apply_zero, ajcSmoothOp_apply_zero, ajcIntertwinerSmooth_apply_one,
      map_add, map_smul, neg_add_rev]
    have h1 : (creatSmoothCLM Ω).comp (antiNumberSmoothCLM Ω) =
        (numberSmoothCLM Ω).comp (creatSmoothCLM Ω) := by
      rw [antiNumberSmoothCLM_def, numberSmoothCLM_def, ContinuousLinearMap.comp_assoc]
    have h1u := congrArg (fun T : SmoothMap Ω ℂ →L[ℂ] SmoothMap Ω ℂ ↦ T (u 0)) h1
    simp only [ContinuousLinearMap.comp_apply] at h1u
    rw [h1u]
    ext x
    simp [numberSmoothCLM_def, smul_eq_mul]
    ring
  · simp only [ContinuousLinearMap.comp_apply, ajcIntertwinerSmooth_apply_one,
      jcSmoothOp_apply_one, ajcSmoothOp_apply_one, ajcIntertwinerSmooth_apply_zero,
      map_add, map_sub, map_smul, map_neg]
    have h1 : (annihSmoothCLM Ω).comp (numberSmoothCLM Ω) =
        (antiNumberSmoothCLM Ω).comp (annihSmoothCLM Ω) := by
      rw [numberSmoothCLM_def, antiNumberSmoothCLM_def, ContinuousLinearMap.comp_assoc]
    have h1u := congrArg (fun T : SmoothMap Ω ℂ →L[ℂ] SmoothMap Ω ℂ ↦ T (u 1)) h1
    simp only [ContinuousLinearMap.comp_apply] at h1u
    rw [h1u]
    ext x
    simp [antiNumberSmoothCLM_def, smul_eq_mul]

/-- `L H_JC = H_aJC L` on `SpinorSchwartz`. -/
theorem ajcIntertwinerSchwartz_comp_jcSchwartzOp (δ lam : ℂ) :
    ajcIntertwinerSchwartz.comp (jcSchwartzOp δ lam) =
      (ajcSchwartzOp δ lam).comp ajcIntertwinerSchwartz := by
  ext1 u
  refine toSpinorSmoothTopCLM_injective ?_
  have h := congrArg (fun T : SpinorSmooth ⊤ →L[ℂ] SpinorSmooth ⊤ ↦ T (toSpinorSmoothTopCLM u))
    (ajc_darboux_intertwine δ lam).2
  simpa only [ContinuousLinearMap.comp_apply, toSpinorSmoothTopCLM_ajcIntertwinerSchwartz,
    toSpinorSmoothTopCLM_jcSchwartzOp, toSpinorSmoothTopCLM_ajcSchwartzOp] using h

/-- Conjugate intertwining relation `H_JC L⁺ = L⁺ H_aJC` on `SpinorSmooth Ω`. -/
theorem jcSmoothOp_comp_ajcAdjointIntertwinerSmooth (Ω : Opens ℝ) (δ lam : ℂ) :
    (jcSmoothOp Ω δ lam).comp (ajcAdjointIntertwinerSmooth Ω) =
      (ajcAdjointIntertwinerSmooth Ω).comp (ajcSmoothOp Ω δ lam) := by
  ext1 u
  refine funext fun i ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp only [ContinuousLinearMap.comp_apply, jcSmoothOp_apply_zero,
      ajcAdjointIntertwinerSmooth_apply_zero, ajcAdjointIntertwinerSmooth_apply_one,
      ajcSmoothOp_apply_zero, map_neg, map_add, map_sub, map_smul]
    have h1 : (antiNumberSmoothCLM Ω).comp (annihSmoothCLM Ω) =
        (annihSmoothCLM Ω).comp (numberSmoothCLM Ω) := by
      rw [antiNumberSmoothCLM_def, numberSmoothCLM_def, ContinuousLinearMap.comp_assoc]
    have h1u := congrArg (fun T : SmoothMap Ω ℂ →L[ℂ] SmoothMap Ω ℂ ↦ T (u 0)) h1
    simp only [ContinuousLinearMap.comp_apply] at h1u
    rw [h1u]
    ext x
    simp [smul_eq_mul]
    ring
  · simp only [ContinuousLinearMap.comp_apply, jcSmoothOp_apply_one,
      ajcAdjointIntertwinerSmooth_apply_zero, ajcAdjointIntertwinerSmooth_apply_one,
      ajcSmoothOp_apply_one, map_neg, map_add, map_sub, map_smul]
    have h1 : (numberSmoothCLM Ω).comp (creatSmoothCLM Ω) =
        (creatSmoothCLM Ω).comp (antiNumberSmoothCLM Ω) := by
      rw [numberSmoothCLM_def, antiNumberSmoothCLM_def, ContinuousLinearMap.comp_assoc]
    have h1u := congrArg (fun T : SmoothMap Ω ℂ →L[ℂ] SmoothMap Ω ℂ ↦ T (u 1)) h1
    simp only [ContinuousLinearMap.comp_apply] at h1u
    rw [h1u]
    ext x
    simp [smul_eq_mul]

/-- Conjugate intertwining relation `H_JC L⁺ = L⁺ H_aJC` on `SpinorSchwartz`. -/
theorem jcSchwartzOp_comp_ajcAdjointIntertwinerSchwartz (δ lam : ℂ) :
    (jcSchwartzOp δ lam).comp ajcAdjointIntertwinerSchwartz =
      ajcAdjointIntertwinerSchwartz.comp (ajcSchwartzOp δ lam) := by
  ext1 u
  refine toSpinorSmoothTopCLM_injective ?_
  have h := congrArg (fun T : SpinorSmooth ⊤ →L[ℂ] SpinorSmooth ⊤ ↦ T (toSpinorSmoothTopCLM u))
    (jcSmoothOp_comp_ajcAdjointIntertwinerSmooth ⊤ δ lam)
  simpa only [ContinuousLinearMap.comp_apply, toSpinorSmoothTopCLM_jcSchwartzOp,
    toSpinorSmoothTopCLM_ajcAdjointIntertwinerSchwartz, toSpinorSmoothTopCLM_ajcSchwartzOp] using h

end DarbouxDerivation

/-! ### 3. Unitary Equivalences with `T = σ_z` and `S = σ_y` (Eqs. (4.4)–(4.6)) -/

section UnitaryEquivalences

/-- Equivalent anti-JC operator `\widetilde H_JC^T = (a⁺a⁻ + δ, λ a⁺; λ a⁻, a⁻a⁺ - δ)`. -/
def ajcTildeTSchwartzOp (δ lam : ℂ) : SpinorSchwartz →L[ℂ] SpinorSchwartz :=
  matOpCLM
    (mat2
      (numberSchwartzCLM + δ • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))
      (lam • creatSchwartzCLM)
      (lam • annihSchwartzCLM)
      (antiNumberSchwartzCLM - δ • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)))

theorem ajcTildeTSchwartzOp_def (δ lam : ℂ) :
    ajcTildeTSchwartzOp δ lam =
      matOpCLM
        (mat2
          (numberSchwartzCLM + δ • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))
          (lam • creatSchwartzCLM)
          (lam • annihSchwartzCLM)
          (antiNumberSchwartzCLM - δ • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))) :=
  rfl

/-- Conjugation by `σ_z` maps `H_aJC(δ, λ)` to `ajcTildeTSchwartzOp δ λ` on `SpinorSchwartz`. -/
theorem sigmaZ_conj_ajcSchwartzOp (δ lam : ℂ) :
    let T := matOpCLM (liftConstMatOp (V := 𝓢(ℝ, ℂ)) sigmaZ)
    (T.comp (ajcSchwartzOp δ lam)).comp T = ajcTildeTSchwartzOp δ lam := by
  intro T
  ext1 u
  refine funext fun i ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp only [T, ContinuousLinearMap.comp_apply, matOpCLM_apply, Fin.sum_univ_two,
      liftConstMatOp_apply, sigmaZ_def, mat2_00, mat2_01, mat2_10, mat2_11, smul_apply,
      ContinuousLinearMap.id_apply, one_smul, zero_smul, add_zero, zero_add, neg_smul,
      ajcSchwartzOp_apply_zero, ajcTildeTSchwartzOp_def, add_apply, map_neg]
    ext x
    simp only [sub_apply, add_apply, neg_apply, smul_apply, smul_eq_mul]
    ring
  · simp only [T, ContinuousLinearMap.comp_apply, matOpCLM_apply, Fin.sum_univ_two,
      liftConstMatOp_apply, sigmaZ_def, mat2_00, mat2_01, mat2_10, mat2_11, smul_apply,
      ContinuousLinearMap.id_apply, one_smul, zero_smul, add_zero, zero_add, neg_smul,
      ajcSchwartzOp_apply_one, ajcTildeTSchwartzOp_def, sub_apply, map_neg]
    ext x
    simp only [add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul]
    ring

/-- Unitary conjugation by `σ_y` maps `H_aJC(δ, λ)` to `H_JC(-δ, λ)` on `SpinorSchwartz`. -/
theorem sigmaY_conj_ajcSchwartzOp (δ lam : ℂ) :
    let S := matOpCLM (liftConstMatOp (V := 𝓢(ℝ, ℂ)) sigmaY)
    (S.comp (ajcSchwartzOp δ lam)).comp S = jcSchwartzOp (-δ) lam := by
  intro S
  ext1 u
  refine funext fun i ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp only [S, ContinuousLinearMap.comp_apply, matOpCLM_apply, Fin.sum_univ_two,
      liftConstMatOp_apply, sigmaY_def, mat2_00, mat2_01, mat2_10, mat2_11, smul_apply,
      ContinuousLinearMap.id_apply, zero_smul, zero_add, add_zero, neg_smul,
      ajcSchwartzOp_apply_one, jcSchwartzOp_apply_zero, map_neg, map_smul]
    ext x
    simp only [add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul]
    linear_combination (-(annihSchwartzCLM (u 1) x) * lam) * Complex.I_sq -
      ((antiNumberSchwartzCLM (u 0) x) - δ * u 0 x) * Complex.I_sq
  · simp only [S, ContinuousLinearMap.comp_apply, matOpCLM_apply, Fin.sum_univ_two,
      liftConstMatOp_apply, sigmaY_def, mat2_00, mat2_01, mat2_10, mat2_11, smul_apply,
      ContinuousLinearMap.id_apply, zero_smul, zero_add, add_zero, neg_smul,
      ajcSchwartzOp_apply_zero, jcSchwartzOp_apply_one, map_neg, map_smul]
    ext x
    simp only [add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul]
    linear_combination (-(creatSchwartzCLM (u 0) x) * lam) * Complex.I_sq -
      (numberSchwartzCLM (u 1) x + δ * u 1 x) * Complex.I_sq

/-- Unitary conjugation by `σ_y` maps `H_aJC(δ, λ)` to `H_JC(-δ, λ)` on `SpinorSmooth Ω`. -/
theorem sigmaY_conj_ajcSmoothOp (Ω : Opens ℝ) (δ lam : ℂ) :
    let S := matOpCLM (liftConstMatOp (V := SmoothMap Ω ℂ) sigmaY)
    (S.comp (ajcSmoothOp Ω δ lam)).comp S = jcSmoothOp Ω (-δ) lam := by
  intro S
  ext1 u
  refine funext fun i ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp only [S, ContinuousLinearMap.comp_apply, matOpCLM_apply, Fin.sum_univ_two,
      liftConstMatOp_apply, sigmaY_def, mat2_00, mat2_01, mat2_10, mat2_11, smul_apply,
      ContinuousLinearMap.id_apply, zero_smul, zero_add, add_zero, neg_smul,
      ajcSmoothOp_apply_one, jcSmoothOp_apply_zero, map_neg, map_smul]
    ext x
    simp only [_root_.add_apply, _root_.sub_apply, _root_.neg_apply, _root_.smul_apply, smul_eq_mul]
    linear_combination (-(annihSmoothCLM Ω (u 1) x) * lam) * Complex.I_sq -
      ((antiNumberSmoothCLM Ω (u 0) x) - δ * u 0 x) * Complex.I_sq
  · simp only [S, ContinuousLinearMap.comp_apply, matOpCLM_apply, Fin.sum_univ_two,
      liftConstMatOp_apply, sigmaY_def, mat2_00, mat2_01, mat2_10, mat2_11, smul_apply,
      ContinuousLinearMap.id_apply, zero_smul, zero_add, add_zero, neg_smul,
      ajcSmoothOp_apply_zero, jcSmoothOp_apply_one, map_neg, map_smul]
    ext x
    simp only [_root_.add_apply, _root_.sub_apply, _root_.neg_apply, _root_.smul_apply, smul_eq_mul]
    linear_combination (-(creatSmoothCLM Ω (u 0) x) * lam) * Complex.I_sq -
      (numberSmoothCLM Ω (u 1) x + δ * u 1 x) * Complex.I_sq

/-- `S = σ_y` and `T = σ_z` induce genuine unitary transformations on `L²(ℝ; ℂ)²`. -/
theorem inner_toSpinorLp_sigmaY (u v : SpinorSchwartz) :
    let S := matOpCLM (liftConstMatOp (V := 𝓢(ℝ, ℂ)) sigmaY)
    inner ℂ (toSpinorLpCLM (S u)) (toSpinorLpCLM (S v)) =
      inner ℂ (toSpinorLpCLM u) (toSpinorLpCLM v) := by
  intro S
  rw [toSpinorLpCLM_liftConstMatOp, toSpinorLpCLM_liftConstMatOp]
  exact inner_liftConstMatLpCLM_of_mem_unitaryGroup sigmaY_mem_unitaryGroup _ _

end UnitaryEquivalences

/-! ### 4. Spectrum, Eigenstates, and Printed-Formula Disproof (Eqs. (4.7)–(4.8)) -/

section Spectrum

/-- Anti-Jaynes-Cummings ground-state energy `\widetildeε₀ = δ`. -/
def ajcGroundEnergy (δ : ℝ) : ℝ :=
  δ

theorem ajcGroundEnergy_def (δ : ℝ) : ajcGroundEnergy δ = δ :=
  rfl

/-- Anti-Jaynes-Cummings ground-state spinor `\widetildeΨ₀ = (ψ₀, 0)^T` in `SpinorSchwartz`. -/
def ajcGroundSchwartz : SpinorSchwartz :=
  spinorVec (hermiteSchwartzC 0) 0

theorem ajcGroundSchwartz_def : ajcGroundSchwartz = spinorVec (hermiteSchwartzC 0) 0 :=
  rfl

@[simp, grind =]
theorem ajcGroundSchwartz_zero : ajcGroundSchwartz 0 = hermiteSchwartzC 0 :=
  rfl

@[simp, grind =]
theorem ajcGroundSchwartz_one : ajcGroundSchwartz 1 = 0 :=
  rfl

/-- Anti-JC ground-state spinor `\widetildeΨ₀` in `SpinorSmooth ⊤`. -/
def ajcGroundSmooth : SpinorSmooth ⊤ :=
  toSpinorSmoothTopCLM ajcGroundSchwartz

theorem ajcGroundSmooth_def : ajcGroundSmooth = toSpinorSmoothTopCLM ajcGroundSchwartz :=
  rfl

@[simp, grind =]
theorem ajcGroundSmooth_zero : ajcGroundSmooth 0 = hermiteSmooth 0 :=
  rfl

@[simp, grind =]
theorem ajcGroundSmooth_one : ajcGroundSmooth 1 = 0 := by
  ext x; rfl

/-- The anti-Jaynes-Cummings ground-state spinor `\widetildeΨ₀` is nonzero. -/
theorem ajcGroundSchwartz_ne_zero : ajcGroundSchwartz ≠ 0 := by
  intro h
  exact hermiteSchwartzC_ne_zero 0 (congrFun h 0)

/-- Ground-state eigenvalue equation `H_aJC \widetildeΨ₀ = δ • \widetildeΨ₀` on `SpinorSchwartz`. -/
@[simp, grind =]
theorem ajcSchwartzOp_ajcGroundSchwartz (δ lam : ℝ) :
    ajcSchwartzOp (δ : ℂ) (lam : ℂ) ajcGroundSchwartz =
      (ajcGroundEnergy δ : ℂ) • ajcGroundSchwartz := by
  refine funext fun i ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    simp [ajcGroundEnergy_def]

/-- Ground-state eigenvalue equation `H_aJC \widetildeΨ₀ = δ • \widetildeΨ₀` on `SpinorSmooth ⊤`. -/
@[simp, grind =]
theorem ajcSmoothOp_ajcGroundSmooth (δ lam : ℝ) :
    ajcSmoothOp ⊤ (δ : ℂ) (lam : ℂ) ajcGroundSmooth =
      (ajcGroundEnergy δ : ℂ) • ajcGroundSmooth := by
  rw [ajcGroundSmooth_def, ← toSpinorSmoothTopCLM_ajcSchwartzOp,
    ajcSchwartzOp_ajcGroundSchwartz, map_smul]

/-- Excited eigenstate `\widetildeΨ_{k+1}^± = (-(δ ± √(δ² + (k + 1)λ²)) ψ_{k+1}, √(k + 1) λ ψ_k)^T`
of `H_aJC` in `SpinorSchwartz`. -/
def ajcStateSchwartz (δ lam : ℝ) (k : ℕ) (plus : Bool) : SpinorSchwartz :=
  spinorVec
    ((-(δ + (if plus then 1 else -1) *
        Real.sqrt (δ ^ 2 + ((k + 1 : ℕ) : ℝ) * lam ^ 2)) : ℝ) • hermiteSchwartzC (k + 1))
    ((Real.sqrt ((k + 1 : ℕ) : ℝ) * lam : ℝ) • hermiteSchwartzC k)

theorem ajcStateSchwartz_def (δ lam : ℝ) (k : ℕ) (plus : Bool) :
    ajcStateSchwartz δ lam k plus =
      spinorVec
        ((-(δ + (if plus then 1 else -1) *
            Real.sqrt (δ ^ 2 + ((k + 1 : ℕ) : ℝ) * lam ^ 2)) : ℝ) • hermiteSchwartzC (k + 1))
        ((Real.sqrt ((k + 1 : ℕ) : ℝ) * lam : ℝ) • hermiteSchwartzC k) :=
  rfl

@[simp, grind =]
theorem ajcStateSchwartz_zero (δ lam : ℝ) (k : ℕ) (plus : Bool) :
    ajcStateSchwartz δ lam k plus 0 =
      ((-(δ + (if plus then 1 else -1) *
          Real.sqrt (δ ^ 2 + ((k + 1 : ℕ) : ℝ) * lam ^ 2)) : ℝ) : ℂ) •
        hermiteSchwartzC (k + 1) :=
  rfl

@[simp, grind =]
theorem ajcStateSchwartz_one (δ lam : ℝ) (k : ℕ) (plus : Bool) :
    ajcStateSchwartz δ lam k plus 1 =
      ((Real.sqrt ((k + 1 : ℕ) : ℝ) * lam : ℝ) : ℂ) • hermiteSchwartzC k :=
  rfl

/-- Smooth counterpart of `ajcStateSchwartz` in `SpinorSmooth ⊤`. -/
def ajcStateSmooth (δ lam : ℝ) (k : ℕ) (plus : Bool) : SpinorSmooth ⊤ :=
  toSpinorSmoothTopCLM (ajcStateSchwartz δ lam k plus)

/-- Spinor ansatz with unparenthesized upper coefficient `(-δ ± √(δ² + (k + 1)λ²)) ψ_{k+1}`. -/
def ajcPrintedStateSchwartz (δ lam : ℝ) (k : ℕ) (plus : Bool) : SpinorSchwartz :=
  spinorVec
    (((-δ + (if plus then 1 else -1) *
        Real.sqrt (δ ^ 2 + ((k + 1 : ℕ) : ℝ) * lam ^ 2)) : ℝ) • hermiteSchwartzC (k + 1))
    ((Real.sqrt ((k + 1 : ℕ) : ℝ) * lam : ℝ) • hermiteSchwartzC k)

@[simp, grind =]
theorem ajcPrintedStateSchwartz_zero (δ lam : ℝ) (k : ℕ) (plus : Bool) :
    ajcPrintedStateSchwartz δ lam k plus 0 =
      (((-δ + (if plus then 1 else -1) *
          Real.sqrt (δ ^ 2 + ((k + 1 : ℕ) : ℝ) * lam ^ 2)) : ℝ) : ℂ) •
        hermiteSchwartzC (k + 1) :=
  rfl

@[simp, grind =]
theorem ajcPrintedStateSchwartz_one (δ lam : ℝ) (k : ℕ) (plus : Bool) :
    ajcPrintedStateSchwartz δ lam k plus 1 =
      ((Real.sqrt ((k + 1 : ℕ) : ℝ) * lam : ℝ) : ℂ) • hermiteSchwartzC k :=
  rfl

/-- Every excited anti-Jaynes-Cummings eigenstate `\widetildeΨ_{k+1}^±` is nonzero for `λ ≠ 0`. -/
theorem ajcStateSchwartz_ne_zero (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) (k : ℕ) (plus : Bool) :
    ajcStateSchwartz δ lam k plus ≠ 0 := by
  intro h
  have h1 := congrFun h 1
  simp only [ajcStateSchwartz_one, Pi.zero_apply, smul_eq_zero] at h1
  rcases h1 with hcoeff | hpsi
  · have hrt : Real.sqrt ((k + 1 : ℕ) : ℝ) * lam ≠ 0 :=
      mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' hlam
    exact hrt (Complex.ofReal_eq_zero.mp hcoeff)
  · exact hermiteSchwartzC_ne_zero k hpsi

/-- Excited eigenvalue equation `H_aJC \widetildeΨ_{k+1}^± = ε_{k+1}^± • \widetildeΨ_{k+1}^±`
on `SpinorSchwartz`. -/
@[simp, grind =]
theorem ajcSchwartzOp_ajcStateSchwartz (δ lam : ℝ) (k : ℕ) (plus : Bool) :
    ajcSchwartzOp (δ : ℂ) (lam : ℂ) (ajcStateSchwartz δ lam k plus) =
      (physEnergy δ lam k plus : ℂ) • ajcStateSchwartz δ lam k plus := by
  have hk_real : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have hs : (if plus then (1 : ℝ) else -1) ^ 2 = 1 := by cases plus <;> norm_num
  have hsqk : Real.sqrt ((k : ℝ) + 1) ^ 2 = (k : ℝ) + 1 :=
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ k + 1)
  have hr2 : Real.sqrt (δ ^ 2 + ((k : ℝ) + 1) * lam ^ 2) ^ 2 =
      δ ^ 2 + ((k : ℝ) + 1) * lam ^ 2 :=
    Real.sq_sqrt (by positivity : 0 ≤ δ ^ 2 + ((k : ℝ) + 1) * lam ^ 2)
  have hsC : ((if plus then (1 : ℝ) else -1 : ℝ) : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  have hsqkC : (Real.sqrt ((k : ℝ) + 1) : ℂ) ^ 2 = (k : ℂ) + 1 := by exact_mod_cast hsqk
  have hr2C : (Real.sqrt (δ ^ 2 + ((k : ℝ) + 1) * lam ^ 2) : ℂ) ^ 2 =
      (δ : ℂ) ^ 2 + ((k : ℂ) + 1) * (lam : ℂ) ^ 2 := by exact_mod_cast hr2
  refine funext fun i ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp only [ajcSchwartzOp_apply_zero, Pi.smul_apply, ajcStateSchwartz_zero,
      ajcStateSchwartz_one, physEnergy_def, map_smul, numberSchwartzCLM_hermiteSchwartzC,
      creatSchwartzCLM_hermiteSchwartzC, smul_smul]
    rw [hk_real, ← add_smul, ← sub_smul]
    congr 1
    push_cast
    linear_combination -((lam : ℂ) ^ 2) * hsqkC +
      ((if plus then (1 : ℝ) else -1 : ℝ) : ℂ) ^ 2 * hr2C +
      ((δ : ℂ) ^ 2 + ((k : ℂ) + 1) * (lam : ℂ) ^ 2) * hsC
  · simp only [ajcSchwartzOp_apply_one, Pi.smul_apply, ajcStateSchwartz_zero,
      ajcStateSchwartz_one, physEnergy_def, map_smul, annihSchwartzCLM_hermiteSchwartzC,
      antiNumberSchwartzCLM_hermiteSchwartzC, Nat.add_sub_cancel, smul_smul]
    rw [hk_real, ← neg_smul, ← sub_smul, ← add_smul]
    congr 1
    push_cast
    ring

/-- Excited eigenvalue equation `H_aJC \widetildeΨ_{k+1}^± = ε_{k+1}^± • \widetildeΨ_{k+1}^±`
on `SpinorSmooth ⊤`. -/
@[simp, grind =]
theorem ajcSmoothOp_ajcStateSmooth (δ lam : ℝ) (k : ℕ) (plus : Bool) :
    ajcSmoothOp ⊤ (δ : ℂ) (lam : ℂ) (ajcStateSmooth δ lam k plus) =
      (physEnergy δ lam k plus : ℂ) • ajcStateSmooth δ lam k plus := by
  rw [ajcStateSmooth, ← toSpinorSmoothTopCLM_ajcSchwartzOp,
    ajcSchwartzOp_ajcStateSchwartz, map_smul]

/-- For every detuning `δ : ℝ`, nonzero coupling `λ ≠ 0`, excitation index `n = k + 1 ≥ 1`,
and branch `plus : Bool`, the spinor with upper coefficient `(-δ ± √(δ² + nλ²)) ψₙ` fails
`H_aJC \widetildeΨₙ^± = \widetildeεₙ^± \widetildeΨₙ^±`. -/
theorem erratum_eq47_ajc_eigenstate (δ : ℝ) {lam : ℝ} (hlam : lam ≠ 0) (k : ℕ) (plus : Bool) :
    ajcSchwartzOp (δ : ℂ) (lam : ℂ) (ajcPrintedStateSchwartz δ lam k plus) ≠
      (physEnergy δ lam k plus : ℂ) • ajcPrintedStateSchwartz δ lam k plus := by
  intro h
  have h1 := congrFun h 1
  simp only [ajcSchwartzOp_apply_one, Pi.smul_apply, ajcPrintedStateSchwartz_zero,
    ajcPrintedStateSchwartz_one, physEnergy_def, map_smul, annihSchwartzCLM_hermiteSchwartzC,
    antiNumberSchwartzCLM_hermiteSchwartzC, Nat.add_sub_cancel, smul_smul] at h1
  have h1' := sub_eq_zero.mpr h1
  rw [← neg_smul, ← sub_smul, ← add_smul, ← sub_smul] at h1'
  have hzero := (smul_eq_zero.mp h1').resolve_right (hermiteSchwartzC_ne_zero k)
  let r : ℝ := Real.sqrt (δ ^ 2 + ((k + 1 : ℕ) : ℝ) * lam ^ 2)
  let s : ℝ := if plus then 1 else -1
  have hcast : (((-2 * s * Real.sqrt ((k + 1 : ℕ) : ℝ) * lam * r : ℝ) : ℂ)) = 0 := by
    rw [← hzero]
    push_cast [r, s]
    ring
  have hprod : -2 * s * Real.sqrt ((k + 1 : ℕ) : ℝ) * lam * r = 0 :=
    Complex.ofReal_eq_zero.mp hcast
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by
    have hpos : 0 < ((k + 1 : ℕ) : ℝ) * lam ^ 2 := mul_pos (by positivity) (sq_pos_of_ne_zero hlam)
    linarith [sq_nonneg δ])
  have hs : s ≠ 0 := by cases plus <;> simp [s]
  have hsqk : Real.sqrt ((k + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hs) hsqk) hlam)
    hr_pos.ne' hprod

end Spectrum

/-! ### 5. Spectral Correspondence, Exact Kernels, Symmetries, and Anti-Anti-JC
(Eqs. (4.9)–(4.13)) -/

section SpectralCorrespondence

/-- Forward intertwiner action `L Ψ_{k+1}^± = √(k + 1) • \widetildeΨ_{k+1}^±` on excited states. -/
@[simp, grind =]
theorem ajcIntertwinerSchwartz_physState (δ lam : ℝ) (k : ℕ) (plus : Bool) :
    ajcIntertwinerSchwartz (physStateSchwartz δ lam k plus) =
      (Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ) • ajcStateSchwartz δ lam k plus := by
  refine funext fun i ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp only [ajcIntertwinerSchwartz_apply_zero, Pi.smul_apply, physStateSchwartz_zero,
      ajcStateSchwartz_zero, map_smul, creatSchwartzCLM_hermiteSchwartzC, smul_smul]
    rw [← neg_smul]
    congr 1
    push_cast
    ring
  · simp only [ajcIntertwinerSchwartz_apply_one, Pi.smul_apply, physStateSchwartz_one,
      ajcStateSchwartz_one, map_smul, annihSchwartzCLM_hermiteSchwartzC, Nat.add_sub_cancel,
      smul_smul]
    congr 1
    push_cast
    ring

/-- Adjoint intertwiner action `L⁺ \widetildeΨ_{k+1}^± = √(k + 1) • Ψ_{k+1}^±` on excited states. -/
@[simp, grind =]
theorem ajcAdjointIntertwinerSchwartz_ajcState (δ lam : ℝ) (k : ℕ) (plus : Bool) :
    ajcAdjointIntertwinerSchwartz (ajcStateSchwartz δ lam k plus) =
      (Real.sqrt ((k + 1 : ℕ) : ℝ) : ℂ) • physStateSchwartz δ lam k plus := by
  refine funext fun i ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp only [ajcAdjointIntertwinerSchwartz_apply_zero, Pi.smul_apply, ajcStateSchwartz_zero,
      physStateSchwartz_zero, map_smul, annihSchwartzCLM_hermiteSchwartzC, Nat.add_sub_cancel,
      smul_smul]
    rw [← neg_smul]
    congr 1
    push_cast
    ring
  · simp only [ajcAdjointIntertwinerSchwartz_apply_one, Pi.smul_apply, ajcStateSchwartz_one,
      physStateSchwartz_one, map_smul, creatSchwartzCLM_hermiteSchwartzC, smul_smul]
    congr 1
    push_cast
    ring

/-- The diagonal intertwiner `L` annihilates the ground state `Ψ₀⁻`. -/
@[simp]
theorem ajcIntertwinerSchwartz_physGround :
    ajcIntertwinerSchwartz physGroundSchwartz = 0 := by
  refine funext fun i ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp

/-- The adjoint intertwiner `L⁺` annihilates the anti-JC ground state `\widetildeΨ₀`. -/
@[simp]
theorem ajcAdjointIntertwinerSchwartz_ajcGround :
    ajcAdjointIntertwinerSchwartz ajcGroundSchwartz = 0 := by
  refine funext fun i ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp

/-- Exact kernel characterization `ker(L) = ℂ · Ψ₀⁻` on `SpinorSchwartz`. -/
theorem mem_ker_ajcIntertwinerSchwartz_iff (u : SpinorSchwartz) :
    ajcIntertwinerSchwartz u = 0 ↔ u ∈ Submodule.span ℂ {physGroundSchwartz} := by
  rw [Submodule.mem_span_singleton]
  constructor
  · intro hu
    have h0 := congrFun hu 0
    have h1 := congrFun hu 1
    simp only [ajcIntertwinerSchwartz_apply_zero, ajcIntertwinerSchwartz_apply_one,
      Pi.zero_apply, neg_eq_zero] at h0 h1
    have hu0 : u 0 = 0 := creatSchwartzCLM_injective (by simpa using h0)
    obtain ⟨c, hu1⟩ := eq_smul_hermiteSchwartzC_zero_of_annihSchwartz_eq_zero h1
    refine ⟨c, funext fun i ↦ ?_⟩
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [hu0, hu1]
  · rintro ⟨c, rfl⟩
    rw [map_smul, ajcIntertwinerSchwartz_physGround, smul_zero]

/-- `dim ker(L) = 1` on `SpinorSchwartz`. -/
theorem finrank_ker_ajcIntertwinerSchwartz :
    Module.finrank ℂ (LinearMap.ker ajcIntertwinerSchwartz.toLinearMap) = 1 := by
  have hker : LinearMap.ker ajcIntertwinerSchwartz.toLinearMap =
      Submodule.span ℂ {physGroundSchwartz} := by
    ext u; exact mem_ker_ajcIntertwinerSchwartz_iff u
  rw [hker, finrank_span_singleton physGroundSchwartz_ne_zero]

/-- Exact kernel characterization `ker(L⁺) = ℂ · \widetildeΨ₀` on `SpinorSchwartz`. -/
theorem mem_ker_ajcAdjointIntertwinerSchwartz_iff (u : SpinorSchwartz) :
    ajcAdjointIntertwinerSchwartz u = 0 ↔ u ∈ Submodule.span ℂ {ajcGroundSchwartz} := by
  rw [Submodule.mem_span_singleton]
  constructor
  · intro hu
    have h0 := congrFun hu 0
    have h1 := congrFun hu 1
    simp only [ajcAdjointIntertwinerSchwartz_apply_zero, ajcAdjointIntertwinerSchwartz_apply_one,
      Pi.zero_apply, neg_eq_zero] at h0 h1
    obtain ⟨c, hu0⟩ := eq_smul_hermiteSchwartzC_zero_of_annihSchwartz_eq_zero h0
    have hu1 : u 1 = 0 := creatSchwartzCLM_injective (by simpa using h1)
    refine ⟨c, funext fun i ↦ ?_⟩
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [hu0, hu1]
  · rintro ⟨c, rfl⟩
    rw [map_smul, ajcAdjointIntertwinerSchwartz_ajcGround, smul_zero]

/-- `dim ker(L⁺) = 1` on `SpinorSchwartz`. -/
theorem finrank_ker_ajcAdjointIntertwinerSchwartz :
    Module.finrank ℂ (LinearMap.ker ajcAdjointIntertwinerSchwartz.toLinearMap) = 1 := by
  have hker : LinearMap.ker ajcAdjointIntertwinerSchwartz.toLinearMap =
      Submodule.span ℂ {ajcGroundSchwartz} := by
    ext u; exact mem_ker_ajcAdjointIntertwinerSchwartz_iff u
  rw [hker, finrank_span_singleton ajcGroundSchwartz_ne_zero]

/-- On `SpinorSmooth ⊤`, `ker(L) = span {Φ₀⁺, Ψ₀⁻}` is two-dimensional. -/
theorem mem_ker_ajcIntertwinerSmooth_iff (u : SpinorSmooth ⊤) :
    ajcIntertwinerSmooth ⊤ u = 0 ↔
      u ∈ Submodule.span ℂ {nonphysGroundSmooth, physGroundSmooth} := by
  rw [Submodule.mem_span_pair]
  constructor
  · intro hu
    have h0 := congrFun hu 0
    have h1 := congrFun hu 1
    simp only [ajcIntertwinerSmooth_apply_zero, ajcIntertwinerSmooth_apply_one,
      Pi.zero_apply, neg_eq_zero] at h0 h1
    obtain ⟨c₁, hu0⟩ := eq_smul_nonphysHermiteSmooth_zero_of_creatSmooth_eq_zero h0
    obtain ⟨c₂, hu1⟩ := eq_smul_hermiteSmooth_zero_of_annihSmooth_eq_zero h1
    refine ⟨c₁, c₂, funext fun i ↦ ?_⟩
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      simp [hu0, hu1, nonphysGroundSmooth_zero, nonphysGroundSmooth_one,
        physGroundSmooth_zero, physGroundSmooth_one]
  · rintro ⟨c₁, c₂, rfl⟩
    refine funext fun i ↦ ?_
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      simp [nonphysGroundSmooth_zero, nonphysGroundSmooth_one,
        physGroundSmooth_zero, physGroundSmooth_one]

/-- `dim ker(L) = 2` on `SpinorSmooth ⊤`. -/
theorem finrank_ker_ajcIntertwinerSmooth :
    Module.finrank ℂ (LinearMap.ker (ajcIntertwinerSmooth ⊤).toLinearMap) = 2 := by
  have hker : LinearMap.ker (ajcIntertwinerSmooth ⊤).toLinearMap =
      Submodule.span ℂ {nonphysGroundSmooth, physGroundSmooth} := by
    ext u; exact mem_ker_ajcIntertwinerSmooth_iff u
  have hli : LinearIndependent ℂ ![nonphysGroundSmooth, physGroundSmooth] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc0 := congrFun hc 0
    have hc1 := congrFun hc 1
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.add_apply, Pi.smul_apply, nonphysGroundSmooth_zero, nonphysGroundSmooth_one,
      physGroundSmooth_zero, physGroundSmooth_one, smul_zero, add_zero, zero_add,
      Pi.zero_apply, smul_eq_zero] at hc0 hc1
    intro i
    fin_cases i
    · exact hc0.resolve_right (nonphysHermiteSmooth_ne_zero 0)
    · exact hc1.resolve_right (hermiteSmooth_ne_zero 0)
  have hrange : Set.range ![nonphysGroundSmooth, physGroundSmooth] =
      ({nonphysGroundSmooth, physGroundSmooth} : Set (SpinorSmooth ⊤)) := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [hker, ← hrange, finrank_span_eq_card hli, Fintype.card_fin]

/-- True `L²(ℝ; ℂ)²` formal adjointness between `L` and `L⁺` on `SpinorSchwartz`. -/
theorem inner_toSpinorLp_ajcIntertwiner (u v : SpinorSchwartz) :
    inner ℂ (toSpinorLpCLM u) (toSpinorLpCLM (ajcIntertwinerSchwartz v)) =
      inner ℂ (toSpinorLpCLM (ajcAdjointIntertwinerSchwartz u)) (toSpinorLpCLM v) := by
  refine inner_toSpinorLp_matOpCLM (mat2 (-creatSchwartzCLM) 0 0 annihSchwartzCLM)
    (mat2 (-annihSchwartzCLM) 0 0 creatSchwartzCLM) ?_ u v
  intro i j f g
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · simp only [mat2_00, neg_apply, map_neg, inner_neg_right, inner_neg_left,
      inner_toLp_creatSchwartzCLM]
  · simp
  · simp
  · exact inner_toLp_annihSchwartzCLM f g

/-- Factorization `L⁺ L = N_e` into the excitation-number operator on `SpinorSchwartz`. -/
theorem ajcAdjointIntertwinerSchwartz_comp_ajcIntertwinerSchwartz :
    ajcAdjointIntertwinerSchwartz.comp ajcIntertwinerSchwartz = excitationNumberSchwartzOp := by
  ext1 u
  refine funext fun i ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    simp [antiNumberSchwartzCLM_def, numberSchwartzCLM_def]

/-- Factorization `L⁺ L = N_e` into the excitation-number operator on `SpinorSmooth Ω`. -/
theorem ajcAdjointIntertwinerSmooth_comp_ajcIntertwinerSmooth (Ω : Opens ℝ) :
    (ajcAdjointIntertwinerSmooth Ω).comp (ajcIntertwinerSmooth Ω) = excitationNumberSmoothOp Ω := by
  ext1 u
  refine funext fun i ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    simp [antiNumberSmoothCLM_def, numberSmoothCLM_def]

/-- Excitation number symmetry `L L⁺ = diag(a⁺ a⁻, a⁻ a⁺)` of `H_aJC` on `SpinorSchwartz`. -/
def ajcExcitationNumberSchwartzOp : SpinorSchwartz →L[ℂ] SpinorSchwartz :=
  matOpCLM (mat2 numberSchwartzCLM 0 0 antiNumberSchwartzCLM)

/-- Excitation number symmetry `L L⁺ = diag(a⁺ a⁻, a⁻ a⁺)` on `SpinorSmooth Ω`. -/
def ajcExcitationNumberSmoothOp (Ω : Opens ℝ) : SpinorSmooth Ω →L[ℂ] SpinorSmooth Ω :=
  matOpCLM (mat2 (numberSmoothCLM Ω) 0 0 (antiNumberSmoothCLM Ω))

/-- Reverse factorization `L L⁺ = diag(a⁺ a⁻, a⁻ a⁺)` on `SpinorSchwartz`. -/
theorem ajcIntertwinerSchwartz_comp_ajcAdjointIntertwinerSchwartz :
    ajcIntertwinerSchwartz.comp ajcAdjointIntertwinerSchwartz = ajcExcitationNumberSchwartzOp := by
  ext1 u
  refine funext fun i ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    simp [ajcExcitationNumberSchwartzOp, numberSchwartzCLM_def, antiNumberSchwartzCLM_def,
      Fin.sum_univ_two]

/-- Reverse factorization `L L⁺ = diag(a⁺ a⁻, a⁻ a⁺)` on `SpinorSmooth Ω`. -/
theorem ajcIntertwinerSmooth_comp_ajcAdjointIntertwinerSmooth (Ω : Opens ℝ) :
    (ajcIntertwinerSmooth Ω).comp (ajcAdjointIntertwinerSmooth Ω) =
      ajcExcitationNumberSmoothOp Ω := by
  ext1 u
  refine funext fun i ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    simp [ajcExcitationNumberSmoothOp, numberSmoothCLM_def, antiNumberSmoothCLM_def,
      Fin.sum_univ_two]

/-- `L L⁺` commutes with `H_aJC` on `SpinorSchwartz`: `[H_aJC, L L⁺] = 0`. -/
theorem ajcSchwartzOp_comm_ajcExcitationNumber (δ lam : ℂ) :
    (ajcSchwartzOp δ lam).comp ajcExcitationNumberSchwartzOp =
      ajcExcitationNumberSchwartzOp.comp (ajcSchwartzOp δ lam) := by
  rw [← ajcIntertwinerSchwartz_comp_ajcAdjointIntertwinerSchwartz]
  calc
    (ajcSchwartzOp δ lam).comp (ajcIntertwinerSchwartz.comp ajcAdjointIntertwinerSchwartz)
        = ((ajcSchwartzOp δ lam).comp ajcIntertwinerSchwartz).comp
            ajcAdjointIntertwinerSchwartz := (ContinuousLinearMap.comp_assoc _ _ _).symm
    _ = (ajcIntertwinerSchwartz.comp (jcSchwartzOp δ lam)).comp ajcAdjointIntertwinerSchwartz := by
          rw [ajcIntertwinerSchwartz_comp_jcSchwartzOp]
    _ = ajcIntertwinerSchwartz.comp ((jcSchwartzOp δ lam).comp ajcAdjointIntertwinerSchwartz) :=
          ContinuousLinearMap.comp_assoc _ _ _
    _ = ajcIntertwinerSchwartz.comp (ajcAdjointIntertwinerSchwartz.comp (ajcSchwartzOp δ lam)) := by
          rw [jcSchwartzOp_comp_ajcAdjointIntertwinerSchwartz]
    _ = (ajcIntertwinerSchwartz.comp ajcAdjointIntertwinerSchwartz).comp (ajcSchwartzOp δ lam) :=
          (ContinuousLinearMap.comp_assoc _ _ _).symm

/-- `L L⁺` commutes with `H_aJC` on `SpinorSmooth Ω`: `[H_aJC, L L⁺] = 0`. -/
theorem ajcSmoothOp_comm_ajcExcitationNumber (Ω : Opens ℝ) (δ lam : ℂ) :
    (ajcSmoothOp Ω δ lam).comp (ajcExcitationNumberSmoothOp Ω) =
      (ajcExcitationNumberSmoothOp Ω).comp (ajcSmoothOp Ω δ lam) := by
  rw [← ajcIntertwinerSmooth_comp_ajcAdjointIntertwinerSmooth]
  calc
    (ajcSmoothOp Ω δ lam).comp ((ajcIntertwinerSmooth Ω).comp (ajcAdjointIntertwinerSmooth Ω))
        = ((ajcSmoothOp Ω δ lam).comp (ajcIntertwinerSmooth Ω)).comp
            (ajcAdjointIntertwinerSmooth Ω) := (ContinuousLinearMap.comp_assoc _ _ _).symm
    _ = ((ajcIntertwinerSmooth Ω).comp (jcSmoothOp Ω δ lam)).comp
            (ajcAdjointIntertwinerSmooth Ω) := by rw [ajcIntertwinerSmooth_comp_jcSmoothOp]
    _ = (ajcIntertwinerSmooth Ω).comp
            ((jcSmoothOp Ω δ lam).comp (ajcAdjointIntertwinerSmooth Ω)) :=
          ContinuousLinearMap.comp_assoc _ _ _
    _ = (ajcIntertwinerSmooth Ω).comp
            ((ajcAdjointIntertwinerSmooth Ω).comp (ajcSmoothOp Ω δ lam)) := by
          rw [jcSmoothOp_comp_ajcAdjointIntertwinerSmooth]
    _ = ((ajcIntertwinerSmooth Ω).comp (ajcAdjointIntertwinerSmooth Ω)).comp
            (ajcSmoothOp Ω δ lam) := (ContinuousLinearMap.comp_assoc _ _ _).symm

/-- Reverse seed matrix `M̃₀ = (\widetildeΨ₀, \widetildeΦ₀) = diag(ψ₀, ϕ_{-1})` for `H_aJC`. -/
def ajcSeedMatRev : SmoothMat2 (⊤ : Opens ℝ) :=
  mat2 (hermiteSmooth 0) 0 0 (nonphysHermiteSmooth 0)

theorem ajcSeedMatRev_def :
    ajcSeedMatRev = mat2 (hermiteSmooth 0) 0 0 (nonphysHermiteSmooth 0) :=
  rfl

/-- `M̃₀` has nowhere-vanishing determinant `+π^{-1/2}` on `ℝ`. -/
theorem ajcSeedMatRev_det_ne_zero (x : (⊤ : Opens ℝ)) : (ajcSeedMatRev.det) x ≠ 0 := by
  rw [ajcSeedMatRev_def, det_mat2]
  simp only [_root_.mul_apply, zero_mul, sub_zero]
  rw [mul_comm, nonphysHermiteSmooth_zero_mul_hermiteSmooth_zero]
  exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne')

/-- Matrix eigenvalue identity `H_aJC M̃₀ = M̃₀ diag(δ, -δ)` for the reverse seed matrix `M̃₀`. -/
theorem opActMat_ajcSmoothOp_ajcSeedMatRev (δ lam : ℂ) :
    opActMat (ajcSmoothOp ⊤ δ lam) ajcSeedMatRev =
      ajcSeedMatRev * constSmoothMat ⊤ (mat2 δ 0 0 (-δ)) := by
  ext i k x
  rw [opActMat_apply, Matrix.mul_apply, Fin.sum_univ_two]
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp [ajcSeedMatRev_def, mul_comm]
  · simp [ajcSeedMatRev_def]
  · simp [ajcSeedMatRev_def]
  · simp [ajcSeedMatRev_def, antiNumberSmoothCLM_def, mul_comm]

/-- Reverse Darboux superpotential for `H_aJC` on `M̃₀` equals `-W₀ = diag(-x, x)`. -/
theorem darbouxSuperpotential_ajcSeedMatRev :
    darbouxSuperpotential ⊤ ajcSeedMatRev ajcSeedMatRev_det_ne_zero = -ajcSuperpotential := by
  have hm : matDeriv ⊤ ajcSeedMatRev = (-ajcSuperpotential) * ajcSeedMatRev := by
    rw [ajcSeedMatRev_def, ajcSuperpotential_def, mat2_neg, mat2_mul]
    apply mat2_ext
    · simp [derivSmoothCLM_hermiteSmooth_zero]
    · rw [matDeriv_apply, mat2_01, map_zero]
      simp
    · rw [matDeriv_apply, mat2_10, map_zero]
      simp
    · simp [derivSmoothCLM_nonphysHermiteSmooth_zero]
  rw [darbouxSuperpotential_def, hm, Matrix.mul_assoc,
    mul_smoothMatInv ajcSeedMatRev ajcSeedMatRev_det_ne_zero, Matrix.mul_one]

/-- Applying the matrix Darboux transformation generated by `M̃₀` to `H_aJC(δ, λ)` produces
`-L⁺` and recovers `H_JC(δ, λ)` identically. -/
theorem ajcSmoothOp_reverse_darboux_intertwine (δ lam : ℂ) :
    opActMat (-ajcAdjointIntertwinerSmooth ⊤) ajcSeedMatRev = 0 ∧
      (-ajcAdjointIntertwinerSmooth ⊤).comp (ajcSmoothOp ⊤ δ lam) =
        (jcSmoothOp ⊤ δ lam).comp (-ajcAdjointIntertwinerSmooth ⊤) := by
  have hseed := opActMat_ajcSmoothOp_ajcSeedMatRev δ lam
  rw [ajcSmoothOp_eq_darbouxBaseHamiltonian] at hseed
  have hdt := darboux_intertwine (lam / (Real.sqrt 2 : ℂ)) (ajcPotential ⊤ δ lam) ajcSeedMatRev
    (mat2 δ 0 0 (-δ)) ajcSeedMatRev_det_ne_zero hseed
  dsimp only at hdt
  have hinter : darbouxIntertwiner ⊤ (-ajcSuperpotential) = -ajcAdjointIntertwinerSmooth ⊤ := by
    ext1 u
    refine funext fun i ↦ ?_
    ext x
    rw [darbouxIntertwiner_def, ajcAdjointIntertwinerSmooth_def]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simp only [smul_apply, sub_apply, neg_apply, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply,
        diagDerivOp_apply, mulSmoothMatOp_apply, ajcSuperpotential_def, mat2_neg, Fin.sum_univ_two,
        mat2_00, mat2_01, _root_.add_apply, zero_apply, add_zero, _root_.neg_apply,
        matOpCLM_apply, annihSmoothCLM_apply, derivSmoothCLM_apply_eq_deriv,
        SmoothMap.mulLeftCLM_apply, coordSmooth_apply, smul_eq_mul]
      ring
    · simp only [smul_apply, sub_apply, neg_apply, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply,
        diagDerivOp_apply, mulSmoothMatOp_apply, ajcSuperpotential_def, mat2_neg, Fin.sum_univ_two,
        mat2_10, mat2_11, _root_.add_apply, zero_apply, zero_add, _root_.neg_apply,
        matOpCLM_apply, creatSmoothCLM_apply, derivSmoothCLM_apply_eq_deriv,
        SmoothMap.mulLeftCLM_apply, coordSmooth_apply, smul_eq_mul]
      ring
  have hpot : ajcPotential ⊤ δ lam +
      darbouxPotentialShift ⊤ (lam / (Real.sqrt 2 : ℂ)) (-ajcSuperpotential) =
      jcPotential ⊤ δ lam := by
    have hshift : darbouxPotentialShift ⊤ (lam / (Real.sqrt 2 : ℂ)) (-ajcSuperpotential) =
        -darbouxPotentialShift ⊤ (lam / (Real.sqrt 2 : ℂ)) ajcSuperpotential := by
      rw [darbouxPotentialShift_def, darbouxPotentialShift_def, matDeriv_neg, neg_neg,
        Matrix.neg_mul, Matrix.mul_neg, sub_neg_eq_add]
      ext i j x
      fin_cases i <;> fin_cases j <;> simp <;> ring
    rw [hshift, ← jcPotential_add_darbouxPotentialShift_ajc δ lam]
    simp
  rw [darbouxSuperpotential_ajcSeedMatRev, hinter, hpot,
    ← ajcSmoothOp_eq_darbouxBaseHamiltonian, ← jcSmoothOp_eq_darbouxBaseHamiltonian] at hdt
  exact hdt

end SpectralCorrespondence

end Papers.arxiv_2504_19943
