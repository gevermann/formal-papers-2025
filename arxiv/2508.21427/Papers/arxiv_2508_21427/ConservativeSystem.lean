module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Thein, Hendrik Ranocha,
   "Computing Radially-Symmetric Solutions of the Ultra-Relativistic Euler Equations with
   Entropy-Stable Discontinuous Galerkin Methods", arXiv:2508.21427,
   https://arxiv.org/abs/2508.21427, DOI: https://doi.org/10.1016/j.jcp.2026.114959. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Relativistic Setup and State Spaces for Ultra-Relativistic Euler

Formalization of Section 2 (`lines 218–328`) of Ferdinand Thein and Hendrik Ranocha,
*Computing Radially-Symmetric Solutions of the Ultra-Relativistic Euler Equations with
Entropy-Stable Discontinuous Galerkin Methods* (`arXiv:2508.21427`,
`manuscript_thein_ranocha_rev1.tex`).

## Main declarations

* **Relativistic setup**: `ValidSpaceDim`, `validSpaceDim_iff`, `minkowskiMetric`, `eosEnergy`,
  `lorentzFactor`, `relVelocity`, `uFromRelVelocity`, `relVelocityEquiv`,
  `lorentzFactor_uFromRelVelocity`, `fourVelocity`, `sum_minkowskiMetric_fourVelocity_sq`,
  `energyMomentumTensor`, `energyMomentumTensor_symm`, `energyMomentumDiv`,
  `energyMomentumDiv_eq_zero_iff`.
* **State spaces and primitive–conservative bijection**: `momentumComp`, `energyComp`,
  `momentumVec`, `primAdmissibleSet`, `consAdmissibleSet`, `isOpen_primAdmissibleSet`,
  `convex_primAdmissibleSet`, `isOpen_consAdmissibleSet`, `convex_consAdmissibleSet`,
  `nonempty_consAdmissibleSet`, `primToCons`, `consDiscriminant`, `consPressure`, `consVelocity`,
  `primToCons_consPrim`, `primConsEquiv`.

## Source correspondence

* `manuscript_thein_ranocha_rev1.tex`, Section 2
  (`\label{sec:eqns}`, lines 218–328):
  - `lines 221–252` (`\eqref{div}`): `minkowskiMetric`, `fourVelocity`,
    `sum_minkowskiMetric_fourVelocity_sq`, `energyMomentumTensor`, `energyMomentumDiv`.
  - `lines 253–268` (`\eqref{ultra_rel_gas_eos}`): `relVelocity`, `uFromRelVelocity`,
    `relVelocityEquiv`, `lorentzFactor`, `lorentzFactor_uFromRelVelocity`, `eosEnergy`.
  - `lines 273–293` (`\eqref{energy_general}`, `\eqref{momentum_general}`): `ValidSpaceDim`,
    `energyMomentumTensor_zero_zero`, `energyMomentumTensor_zero_succ`,
    `energyMomentumTensor_succ_zero`, `energyMomentumTensor_succ_succ`,
    `energyMomentumDiv_eq_zero_iff`.
  - `lines 295–310` (`\eqref{eq:cons-var}`): `momentumComp`, `energyComp`, `momentumVec`,
    `primToCons`, `primToCons_mem_consAdmissibleSet`.
  - `lines 312–324` (`\eqref{eq:prim-var}`, `\eqref{eq:velo}`, `\eqref{eq:press}`):
    `consDiscriminant`, `consPressure`, `consVelocity`, `primToCons_consPrim`, `primConsEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_21427

open scoped BigOperators Matrix Topology

/-! ### 1. Relativistic Setup, Minkowski Metric, and Energy-Momentum Tensor -/

section RelativisticSetup

/-- Admissible spatial dimensions `d ∈ {2, 3}` for the multi-dimensional ultra-relativistic
Euler equations. -/
def ValidSpaceDim (d : ℕ) : Prop := d = 2 ∨ d = 3
theorem validSpaceDim_def (d : ℕ) : ValidSpaceDim d = (d = 2 ∨ d = 3) := rfl
@[simp, grind =]
theorem validSpaceDim_iff (d : ℕ) : ValidSpaceDim d ↔ d = 2 ∨ d = 3 := Iff.rfl
instance (d : ℕ) : Decidable (ValidSpaceDim d) :=
  decidable_of_iff (d = 2 ∨ d = 3) (validSpaceDim_iff d).symm

/-- Two spatial dimensions are admissible. -/
theorem validSpaceDim_two : ValidSpaceDim 2 := Or.inl rfl

/-- Three spatial dimensions are admissible. -/
theorem validSpaceDim_three : ValidSpaceDim 3 := Or.inr rfl

/-- Any admissible spatial dimension is strictly positive. -/
theorem ValidSpaceDim.pos {d : ℕ} (hd : ValidSpaceDim d) : 0 < d := by
  rcases hd with rfl | rfl <;> omega

/-- Flat Minkowski metric `g_{αβ} = diag(+1, -1, -1, -1)` on `Fin 4`. -/
def minkowskiMetric (α β : Fin 4) : ℝ :=
  if α = β then if α = 0 then 1 else -1 else 0
theorem minkowskiMetric_def :
    minkowskiMetric = fun α β ↦ if α = β then if α = 0 then (1 : ℝ) else -1 else 0 := rfl
@[simp, grind =]
theorem minkowskiMetric_apply (α β : Fin 4) :
    minkowskiMetric α β = if α = β then if α = 0 then 1 else -1 else 0 := rfl

/-- Symmetry of the flat Minkowski metric: `g_{αβ} = g_{βα}`. -/
theorem minkowskiMetric_symm (α β : Fin 4) : minkowskiMetric α β = minkowskiMetric β α := by
  by_cases h : α = β
  · subst h; rfl
  · simp [h, Ne.symm h]

/-- Temporal diagonal entry `g_{00} = 1`. -/
theorem minkowskiMetric_diag_zero : minkowskiMetric 0 0 = 1 := by simp

/-- Spatial diagonal entry `g_{j+1, j+1} = -1`. -/
theorem minkowskiMetric_diag_succ (j : Fin 3) : minkowskiMetric j.succ j.succ = -1 := by simp

/-- Off-diagonal entries `g_{αβ}` (`α ≠ β`) vanish. -/
theorem minkowskiMetric_ne {α β : Fin 4} (h : α ≠ β) : minkowskiMetric α β = 0 := by simp [h]

/-- Ultra-relativistic ideal gas equation of state `e = 3 p`. -/
def eosEnergy (p : ℝ) : ℝ := 3 * p
theorem eosEnergy_def : eosEnergy = fun p ↦ 3 * p := rfl
@[simp, grind =]
theorem eosEnergy_apply (p : ℝ) : eosEnergy p = 3 * p := rfl

/-- Relativistic Lorentz factor `Γ(u) = √(1 + ‖u‖²)`. -/
noncomputable def lorentzFactor {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (1 + ‖u‖ ^ 2)
theorem lorentzFactor_def {d : ℕ} :
    (lorentzFactor (d := d)) = fun u ↦ Real.sqrt (1 + ‖u‖ ^ 2) := rfl
@[simp, grind =]
theorem lorentzFactor_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    lorentzFactor u = Real.sqrt (1 + ‖u‖ ^ 2) := rfl

/-- The Lorentz factor satisfies `1 ≤ Γ(u)`. -/
theorem one_le_lorentzFactor {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) : 1 ≤ lorentzFactor u :=
  Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖u‖])

/-- The Lorentz factor is strictly positive: `0 < Γ(u)`. -/
theorem lorentzFactor_pos {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) : 0 < lorentzFactor u :=
  lt_of_lt_of_le zero_lt_one (one_le_lorentzFactor u)

/-- Square of the Lorentz factor: `Γ(u)² = 1 + ‖u‖²`. -/
theorem lorentzFactor_sq {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    lorentzFactor u ^ 2 = 1 + ‖u‖ ^ 2 := Real.sq_sqrt (by positivity)

/-- Lorentz factor at zero velocity: `Γ(0) = 1`. -/
theorem lorentzFactor_zero (d : ℕ) : lorentzFactor (0 : EuclideanSpace ℝ (Fin d)) = 1 := by simp

/-- Physical relativistic velocity `v = u / Γ(u)` with `c = 1`. -/
noncomputable def relVelocity {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := (lorentzFactor u)⁻¹ • u
theorem relVelocity_def {d : ℕ} :
    (relVelocity (d := d)) = fun u ↦ (lorentzFactor u)⁻¹ • u := rfl
theorem relVelocity_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    relVelocity u = (lorentzFactor u)⁻¹ • u := rfl

/-- Dimensionless four-velocity spatial part `u = v / √(1 - ‖v‖²)` (`c = 1`). -/
noncomputable def uFromRelVelocity {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := (Real.sqrt (1 - ‖v‖ ^ 2))⁻¹ • v
theorem uFromRelVelocity_def {d : ℕ} :
    (uFromRelVelocity (d := d)) = fun v ↦ (Real.sqrt (1 - ‖v‖ ^ 2))⁻¹ • v := rfl
@[simp, grind =]
theorem uFromRelVelocity_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    uFromRelVelocity v = (Real.sqrt (1 - ‖v‖ ^ 2))⁻¹ • v := rfl

/-- Subluminal bound `‖relVelocity u‖ < 1` for every dimensionless velocity `u`. -/
theorem norm_relVelocity_lt_one {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) : ‖relVelocity u‖ < 1 := by
  have hΓ := lorentzFactor_pos u
  rw [relVelocity_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hΓ.le),
    inv_mul_lt_one₀ hΓ, ← sq_lt_sq₀ (norm_nonneg u) hΓ.le, lorentzFactor_sq]
  linarith

/-- Lorentz factor identity in terms of subluminal velocity `v`: `Γ(u(v)) = 1 / √(1 - ‖v‖²)`. -/
theorem lorentzFactor_uFromRelVelocity {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ < 1) :
    lorentzFactor (uFromRelVelocity v) = (Real.sqrt (1 - ‖v‖ ^ 2))⁻¹ := by
  have hsub : 0 < 1 - ‖v‖ ^ 2 := by nlinarith [(sq_lt_sq₀ (norm_nonneg v) zero_le_one).mpr hv]
  have hs := Real.sqrt_pos.mpr hsub
  rw [lorentzFactor_apply, uFromRelVelocity_apply, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hs.le), mul_pow, inv_pow, Real.sq_sqrt hsub.le]
  have hsum : 1 + (1 - ‖v‖ ^ 2)⁻¹ * ‖v‖ ^ 2 = (1 - ‖v‖ ^ 2)⁻¹ := by field_simp [hsub.ne']; ring
  rw [hsum, Real.sqrt_inv]

/-- Recovering `v` from `uFromRelVelocity v` when `‖v‖ < 1`. -/
theorem relVelocity_uFromRelVelocity {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ < 1) :
    relVelocity (uFromRelVelocity v) = v := by
  have hsub : 0 < 1 - ‖v‖ ^ 2 := by nlinarith [(sq_lt_sq₀ (norm_nonneg v) zero_le_one).mpr hv]
  have hs : Real.sqrt (1 - ‖v‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsub).ne'
  rw [relVelocity_apply, lorentzFactor_uFromRelVelocity hv, inv_inv, uFromRelVelocity_apply,
    smul_smul, mul_inv_cancel₀ hs, one_smul]

/-- Recovering `u` from `relVelocity u`. -/
theorem uFromRelVelocity_relVelocity {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    uFromRelVelocity (relVelocity u) = u := by
  have hΓ := lorentzFactor_pos u
  have hnorm : 1 - ‖relVelocity u‖ ^ 2 = (lorentzFactor u)⁻¹ ^ 2 := by
    rw [relVelocity_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hΓ.le), mul_pow,
      show ‖u‖ ^ 2 = lorentzFactor u ^ 2 - 1 by linarith [lorentzFactor_sq u]]
    field_simp [hΓ.ne']; ring
  rw [uFromRelVelocity_apply, hnorm, Real.sqrt_sq (inv_nonneg.mpr hΓ.le), inv_inv,
    relVelocity_apply, smul_smul, mul_inv_cancel₀ hΓ.ne', one_smul]

/-- Bundled bijection `{v // ‖v‖ < 1} ≃ EuclideanSpace ℝ (Fin d)` between physical and
dimensionless velocities. -/
noncomputable def relVelocityEquiv (d : ℕ) :
    {v : EuclideanSpace ℝ (Fin d) // ‖v‖ < 1} ≃ EuclideanSpace ℝ (Fin d) where
  toFun v := uFromRelVelocity v.1
  invFun u := ⟨relVelocity u, norm_relVelocity_lt_one u⟩
  left_inv v := Subtype.ext (relVelocity_uFromRelVelocity v.2)
  right_inv u := uFromRelVelocity_relVelocity u
theorem relVelocityEquiv_def (d : ℕ) :
    relVelocityEquiv d =
      { toFun := fun v ↦ uFromRelVelocity v.1
        invFun := fun u ↦ ⟨relVelocity u, norm_relVelocity_lt_one u⟩
        left_inv := fun v ↦ Subtype.ext (relVelocity_uFromRelVelocity v.2)
        right_inv := uFromRelVelocity_relVelocity } := rfl
theorem relVelocityEquiv_apply (d : ℕ) (v : {v : EuclideanSpace ℝ (Fin d) // ‖v‖ < 1}) :
    relVelocityEquiv d v = uFromRelVelocity v.1 := rfl
theorem relVelocityEquiv_symm_apply (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    (relVelocityEquiv d).symm u = ⟨relVelocity u, norm_relVelocity_lt_one u⟩ := rfl

/-- Four-velocity `(u₀, u₁, u₂, u₃) = (√(1 + ‖u‖²), u)` in `3 + 1` Minkowski spacetime. -/
noncomputable def fourVelocity (u : EuclideanSpace ℝ (Fin 3)) : Fin 4 → ℝ :=
  Fin.cases (lorentzFactor u) (fun j ↦ u j)
theorem fourVelocity_def :
    fourVelocity = fun u ↦ Fin.cases (lorentzFactor u) (fun j ↦ u j) := rfl
theorem fourVelocity_apply (u : EuclideanSpace ℝ (Fin 3)) (α : Fin 4) :
    fourVelocity u α = Fin.cases (lorentzFactor u) (fun j ↦ u j) α := rfl

/-- Temporal component `u₀ = Γ(u)` of the four-velocity. -/
theorem fourVelocity_zero (u : EuclideanSpace ℝ (Fin 3)) : fourVelocity u 0 = lorentzFactor u := rfl

/-- Spatial components `u_{j+1} = u j` of the four-velocity. -/
theorem fourVelocity_succ (u : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    fourVelocity u j.succ = u j := rfl

/-- Minkowski normalization `∑ α β, g_{αβ} u_α u_β = 1`. -/
theorem sum_minkowskiMetric_fourVelocity_sq (u : EuclideanSpace ℝ (Fin 3)) :
    ∑ α : Fin 4, ∑ β : Fin 4, minkowskiMetric α β * fourVelocity u α * fourVelocity u β = 1 := by
  have hdiag : ∀ α : Fin 4,
      (∑ β : Fin 4, minkowskiMetric α β * fourVelocity u α * fourVelocity u β) =
        minkowskiMetric α α * (fourVelocity u α) ^ 2 := fun α ↦ by
    rw [Finset.sum_eq_single α]
    · ring
    · intro β _ hβα; simp [minkowskiMetric_apply, hβα.symm]
    · simp
  simp_rw [hdiag]; rw [Fin.sum_univ_succ]
  simp only [minkowskiMetric_diag_zero, minkowskiMetric_diag_succ, fourVelocity_zero,
    fourVelocity_succ, one_mul, neg_one_mul, lorentzFactor_sq, Finset.sum_neg_distrib,
    ← EuclideanSpace.real_norm_sq_eq]
  ring

/-- Energy-momentum tensor `T_{αβ} = -p g_{αβ} + 4 p u_α u_β` (`e = 3 p`). -/
noncomputable def energyMomentumTensor (p : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (α β : Fin 4) : ℝ :=
  -p * minkowskiMetric α β + 4 * p * fourVelocity u α * fourVelocity u β
theorem energyMomentumTensor_def :
    energyMomentumTensor =
      fun p u α β ↦ -p * minkowskiMetric α β + 4 * p * fourVelocity u α * fourVelocity u β := rfl
theorem energyMomentumTensor_apply (p : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (α β : Fin 4) :
    energyMomentumTensor p u α β =
      -p * minkowskiMetric α β + 4 * p * fourVelocity u α * fourVelocity u β := rfl

/-- Symmetry `T_{αβ} = T_{βα}` of the energy-momentum tensor. -/
theorem energyMomentumTensor_symm (p : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (α β : Fin 4) :
    energyMomentumTensor p u α β = energyMomentumTensor p u β α := by
  simp only [energyMomentumTensor_apply, minkowskiMetric_symm α β]; ring

/-- Energy density component `T₀₀ = 3 p + 4 p ‖u‖²`. -/
theorem energyMomentumTensor_zero_zero (p : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    energyMomentumTensor p u 0 0 = 3 * p + 4 * p * ‖u‖ ^ 2 := by
  simp only [energyMomentumTensor_apply, minkowskiMetric_diag_zero, fourVelocity_zero]
  have hsq : lorentzFactor u * lorentzFactor u = 1 + ‖u‖ ^ 2 := by rw [← sq, lorentzFactor_sq]
  linear_combination (4 * p) * hsq

/-- Energy flux component `T_{0, k+1} = 4 p u_k Γ(u)`. -/
theorem energyMomentumTensor_zero_succ (p : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    energyMomentumTensor p u 0 k.succ = 4 * p * u k * lorentzFactor u := by
  simp only [energyMomentumTensor_apply, minkowskiMetric_ne (Fin.succ_ne_zero k).symm,
    fourVelocity_zero, fourVelocity_succ]
  ring

/-- Momentum density component `T_{j+1, 0} = 4 p u_j Γ(u)`. -/
theorem energyMomentumTensor_succ_zero (p : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    energyMomentumTensor p u j.succ 0 = 4 * p * u j * lorentzFactor u := by
  rw [energyMomentumTensor_symm, energyMomentumTensor_zero_succ]

/-- Spatial stress tensor component `T_{j+1, k+1} = p δ_{jk} + 4 p u_j u_k`. -/
theorem energyMomentumTensor_succ_succ (p : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (j k : Fin 3) :
    energyMomentumTensor p u j.succ k.succ = (if j = k then p else 0) + 4 * p * u j * u k := by
  by_cases hjk : j = k
  · subst hjk
    simp only [energyMomentumTensor_apply, minkowskiMetric_diag_succ, fourVelocity_succ, ↓reduceIte]
    ring
  · simp only [energyMomentumTensor_apply, minkowskiMetric_ne (Fin.succ_inj.ne.mpr hjk),
      fourVelocity_succ, hjk, ↓reduceIte]
    ring

/-- Spacetime divergence `∑_{β=0}^3 ∂T_{αβ}/∂x_β` in `3 + 1` Minkowski coordinates `(t, x)`. -/
noncomputable def energyMomentumDiv
    (p : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (α : Fin 4) : ℝ :=
  ∑ β : Fin 4, fderiv ℝ (fun z ↦ energyMomentumTensor (p z) (u z) α β) (t, x)
    (Fin.cases ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3)))
      (fun k ↦ ((0 : ℝ), EuclideanSpace.single k (1 : ℝ))) β)
theorem energyMomentumDiv_def :
    energyMomentumDiv = fun p u t x α ↦ ∑ β : Fin 4,
      fderiv ℝ (fun z ↦ energyMomentumTensor (p z) (u z) α β) (t, x)
        (Fin.cases ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3)))
          (fun k ↦ ((0 : ℝ), EuclideanSpace.single k (1 : ℝ))) β) := rfl
theorem energyMomentumDiv_apply
    (p : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (α : Fin 4) :
    energyMomentumDiv p u t x α =
      ∑ β : Fin 4, fderiv ℝ (fun z ↦ energyMomentumTensor (p z) (u z) α β) (t, x)
        (Fin.cases ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3)))
          (fun k ↦ ((0 : ℝ), EuclideanSpace.single k (1 : ℝ))) β) := rfl

private lemma differentiableAt_lorentzFactor_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    {u : E → EuclideanSpace ℝ (Fin d)} {z₀ : E} (hu : DifferentiableAt ℝ u z₀) :
    DifferentiableAt ℝ (fun z ↦ lorentzFactor (u z)) z₀ := by
  have hsq : DifferentiableAt ℝ (fun z ↦ ‖u z‖ ^ 2) z₀ := by
    have hfn : (fun z ↦ ‖u z‖ ^ 2) = fun z ↦ ∑ i : Fin d, (u z i) ^ 2 := by
      funext z; exact EuclideanSpace.real_norm_sq_eq (u z)
    rw [hfn]
    exact DifferentiableAt.fun_sum fun i _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp z₀ hu).pow 2
  exact ((differentiableAt_const (1 : ℝ)).add hsq).sqrt (by positivity : 0 < 1 + ‖u z₀‖ ^ 2).ne'

private lemma differentiableAt_fourVelocity_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → EuclideanSpace ℝ (Fin 3)} {z₀ : E} (hu : DifferentiableAt ℝ u z₀) (α : Fin 4) :
    DifferentiableAt ℝ (fun z ↦ fourVelocity (u z) α) z₀ := by
  refine Fin.cases ?_ (fun j ↦ ?_) α
  · simp only [fourVelocity_zero]; exact differentiableAt_lorentzFactor_comp hu
  · simp only [fourVelocity_succ]
    exact (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp z₀ hu

private lemma fderiv_time_eq_deriv
    {f : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hf : DifferentiableAt ℝ f (t, x)) :
    fderiv ℝ f (t, x) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))) = deriv (fun τ ↦ f (τ, x)) t :=
  (hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).deriv.symm

private lemma fderiv_space_eq_deriv
    {f : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (k : Fin 3)
    (hf : DifferentiableAt ℝ f (t, x)) :
    fderiv ℝ f (t, x) ((0 : ℝ), EuclideanSpace.single k (1 : ℝ)) =
      deriv (fun s : ℝ ↦ f (t, x + s • EuclideanSpace.single k (1 : ℝ))) (0 : ℝ) := by
  have hsmul : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single k (1 : ℝ))
      (EuclideanSpace.single k (1 : ℝ)) (0 : ℝ) :=
    ((hasDerivAt_const (0 : ℝ) x).add
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single k (1 : ℝ)))).congr_deriv
      (by simp)
  have hpath : HasDerivAt (fun s : ℝ ↦ (t, x + s • EuclideanSpace.single k (1 : ℝ)))
      ((0 : ℝ), EuclideanSpace.single k (1 : ℝ)) (0 : ℝ) :=
    (hasDerivAt_const (0 : ℝ) t).prodMk hsmul
  have hf' : HasFDerivAt f (fderiv ℝ f (t, x))
      (t, x + (0 : ℝ) • EuclideanSpace.single k (1 : ℝ)) := by
    rw [zero_smul, add_zero]; exact hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt (0 : ℝ) hpath).deriv.symm

/-- Equivalence between vanishing spacetime divergence `\eqref{div}` (`d = 3`) and the system of
energy conservation `\eqref{energy_general}` and momentum conservation `\eqref{momentum_general}`
(`d = 3`) for differentiable primitive fields `(p, u)`. -/
theorem energyMomentumDiv_eq_zero_iff
    {p : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hp : DifferentiableAt ℝ p (t, x)) (hu : DifferentiableAt ℝ u (t, x)) :
    (∀ α : Fin 4, energyMomentumDiv p u t x α = 0) ↔
      (deriv (fun τ : ℝ ↦ 3 * p (τ, x) + 4 * p (τ, x) * ‖u (τ, x)‖ ^ 2) t +
        ∑ k : Fin 3, deriv (fun s : ℝ ↦
          4 * p (t, x + s • EuclideanSpace.single k (1 : ℝ)) *
            u (t, x + s • EuclideanSpace.single k (1 : ℝ)) k *
            Real.sqrt (1 + ‖u (t, x + s • EuclideanSpace.single k (1 : ℝ))‖ ^ 2)) (0 : ℝ) = 0) ∧
      (∀ j : Fin 3,
        deriv (fun τ : ℝ ↦
          4 * p (τ, x) * u (τ, x) j * Real.sqrt (1 + ‖u (τ, x)‖ ^ 2)) t +
          ∑ k : Fin 3, deriv (fun s : ℝ ↦
            (if j = k then p (t, x + s • EuclideanSpace.single k (1 : ℝ)) else 0) +
              4 * p (t, x + s • EuclideanSpace.single k (1 : ℝ)) *
                u (t, x + s • EuclideanSpace.single k (1 : ℝ)) j *
                u (t, x + s • EuclideanSpace.single k (1 : ℝ)) k) (0 : ℝ) = 0) := by
  have hTdiff : ∀ α β : Fin 4,
      DifferentiableAt ℝ (fun z ↦ energyMomentumTensor (p z) (u z) α β) (t, x) := fun α β ↦
    (hp.neg.mul_const _).add ((((differentiableAt_const (4 : ℝ)).mul hp).mul
      (differentiableAt_fourVelocity_comp hu α)).mul (differentiableAt_fourVelocity_comp hu β))
  have hdiv : ∀ α : Fin 4,
      energyMomentumDiv p u t x α =
        deriv (fun τ : ℝ ↦ energyMomentumTensor (p (τ, x)) (u (τ, x)) α 0) t +
          ∑ k : Fin 3, deriv (fun s : ℝ ↦
            energyMomentumTensor (p (t, x + s • EuclideanSpace.single k (1 : ℝ)))
              (u (t, x + s • EuclideanSpace.single k (1 : ℝ))) α k.succ) (0 : ℝ) := fun α ↦ by
    rw [energyMomentumDiv_apply, Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, fderiv_time_eq_deriv (hTdiff α 0),
      fderiv_space_eq_deriv _ (hTdiff α _)]
  rw [Fin.forall_fin_succ]
  refine and_congr ?_ (forall_congr' fun j ↦ ?_)
  · rw [hdiv 0]
    simp only [energyMomentumTensor_zero_zero, energyMomentumTensor_zero_succ, lorentzFactor_apply]
  · rw [hdiv j.succ]
    simp only [energyMomentumTensor_succ_zero, energyMomentumTensor_succ_succ, lorentzFactor_apply]

end RelativisticSetup

/-! ### 2. Conserved and Primitive State Spaces, Inversion, and Equivalence -/

section StateSpaces

/-- Spatial momentum components `w̄ = (w₁, …, w_d)` of `w : Fin (d + 1) → ℝ`. -/
def momentumComp {d : ℕ} (w : Fin (d + 1) → ℝ) (j : Fin d) : ℝ := w j.castSucc
theorem momentumComp_def {d : ℕ} : (momentumComp (d := d)) = fun w j ↦ w j.castSucc := rfl
@[simp, grind =]
theorem momentumComp_apply {d : ℕ} (w : Fin (d + 1) → ℝ) (j : Fin d) :
    momentumComp w j = w j.castSucc := rfl

/-- Total energy component `w_{d+1}` of `w : Fin (d + 1) → ℝ`. -/
def energyComp {d : ℕ} (w : Fin (d + 1) → ℝ) : ℝ := w (Fin.last d)
theorem energyComp_def {d : ℕ} : (energyComp (d := d)) = fun w ↦ w (Fin.last d) := rfl
@[simp, grind =]
theorem energyComp_apply {d : ℕ} (w : Fin (d + 1) → ℝ) : energyComp w = w (Fin.last d) := rfl

/-- Spatial momentum vector `w̄ ∈ EuclideanSpace ℝ (Fin d)` extracted from `w`. -/
def momentumVec {d : ℕ} (w : Fin (d + 1) → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (momentumComp w)
theorem momentumVec_def {d : ℕ} :
    (momentumVec (d := d)) = fun w ↦ WithLp.toLp 2 (momentumComp w) := rfl
@[simp, grind =]
theorem momentumVec_apply {d : ℕ} (w : Fin (d + 1) → ℝ) (j : Fin d) :
    momentumVec w j = w j.castSucc := rfl

/-- Squared Euclidean norm of `momentumVec w`. -/
theorem norm_sq_momentumVec {d : ℕ} (w : Fin (d + 1) → ℝ) :
    ‖momentumVec w‖ ^ 2 = ∑ j : Fin d, (w j.castSucc) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp only [momentumVec_apply]

/-- Admissible set of primitive states `{(p, u) : 0 < p}`. -/
def primAdmissibleSet (d : ℕ) : Set (ℝ × EuclideanSpace ℝ (Fin d)) := {q | 0 < q.1}
theorem primAdmissibleSet_def (d : ℕ) : primAdmissibleSet d = {q | 0 < q.1} := rfl
@[simp, grind =]
theorem mem_primAdmissibleSet {d : ℕ} {q : ℝ × EuclideanSpace ℝ (Fin d)} :
    q ∈ primAdmissibleSet d ↔ 0 < q.1 := Iff.rfl

/-- Admissible set of conserved states `{w : ‖momentumVec w‖ < energyComp w}`. -/
def consAdmissibleSet (d : ℕ) : Set (Fin (d + 1) → ℝ) := {w | ‖momentumVec w‖ < energyComp w}
theorem consAdmissibleSet_def (d : ℕ) :
    consAdmissibleSet d = {w | ‖momentumVec w‖ < energyComp w} := rfl
theorem mem_consAdmissibleSet {d : ℕ} {w : Fin (d + 1) → ℝ} :
    w ∈ consAdmissibleSet d ↔ ‖momentumVec w‖ < energyComp w := Iff.rfl

/-- Every admissible conserved state has strictly positive energy density `w_{d+1} > 0`. -/
theorem energyComp_pos_of_mem_consAdmissibleSet {d : ℕ} {w : Fin (d + 1) → ℝ}
    (hw : w ∈ consAdmissibleSet d) : 0 < energyComp w := lt_of_le_of_lt (norm_nonneg _) hw

/-- The primitive admissible set is open. -/
theorem isOpen_primAdmissibleSet (d : ℕ) : IsOpen (primAdmissibleSet d) :=
  isOpen_lt continuous_const continuous_fst

/-- The primitive admissible set is convex. -/
theorem convex_primAdmissibleSet (d : ℕ) : Convex ℝ (primAdmissibleSet d) := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hq₂
  · simp only [mem_primAdmissibleSet, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    nlinarith [mem_primAdmissibleSet.mp hq₁, mem_primAdmissibleSet.mp hq₂]

/-- The conserved admissible set is open. -/
theorem isOpen_consAdmissibleSet (d : ℕ) : IsOpen (consAdmissibleSet d) :=
  isOpen_lt ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
    (continuous_pi fun j ↦ continuous_apply j.castSucc)).norm (continuous_apply (Fin.last d))

/-- The conserved admissible set is convex. -/
theorem convex_consAdmissibleSet (d : ℕ) : Convex ℝ (consAdmissibleSet d) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  have hlin : momentumVec (a • w₁ + b • w₂) = a • momentumVec w₁ + b • momentumVec w₂ := by
    ext j; simp
  have htri : ‖momentumVec (a • w₁ + b • w₂)‖ ≤ a * ‖momentumVec w₁‖ + b * ‖momentumVec w₂‖ := by
    rw [hlin]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hE : energyComp (a • w₁ + b • w₂) = a * energyComp w₁ + b * energyComp w₂ := by
    simp [smul_eq_mul]
  rw [mem_consAdmissibleSet, hE]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · nlinarith [mem_consAdmissibleSet.mp hw₂]
  · linarith [mul_lt_mul_of_pos_left (mem_consAdmissibleSet.mp hw₁) ha',
      mul_le_mul_of_nonneg_left (mem_consAdmissibleSet.mp hw₂).le hb]

/-- The conserved admissible set is nonempty in every dimension `d`. -/
theorem nonempty_consAdmissibleSet (d : ℕ) : (consAdmissibleSet d).Nonempty := by
  refine ⟨fun i ↦ if i = Fin.last d then 1 else 0, ?_⟩
  have hnorm : ‖momentumVec (fun i : Fin (d + 1) ↦ if i = Fin.last d then (1 : ℝ) else 0)‖ = 0 := by
    rw [← sq_eq_zero_iff, norm_sq_momentumVec]; simp [Fin.castSucc_ne_last]
  simp [mem_consAdmissibleSet, hnorm]

/-- Map `\eqref{eq:cons-var}` from primitive variables `(p, u)` to conserved variables `w`. -/
noncomputable def primToCons {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d)) : Fin (d + 1) → ℝ :=
  Fin.lastCases (p * (3 + 4 * ‖u‖ ^ 2)) (fun j ↦ 4 * p * u j * lorentzFactor u)
theorem primToCons_def {d : ℕ} :
    (primToCons (d := d)) =
      fun p u ↦ Fin.lastCases (p * (3 + 4 * ‖u‖ ^ 2)) (fun j ↦ 4 * p * u j * lorentzFactor u) :=
  rfl
theorem primToCons_apply {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d)) (i : Fin (d + 1)) :
    primToCons p u i =
      Fin.lastCases (p * (3 + 4 * ‖u‖ ^ 2)) (fun j ↦ 4 * p * u j * lorentzFactor u) i := rfl

/-- Spatial momentum component `j` of `primToCons p u`. -/
theorem primToCons_castSucc {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    primToCons p u j.castSucc = 4 * p * u j * lorentzFactor u := by simp [primToCons_apply]

/-- Energy component of `primToCons p u`. -/
theorem primToCons_last {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    primToCons p u (Fin.last d) = p * (3 + 4 * ‖u‖ ^ 2) := by simp [primToCons_apply]

/-- Spatial momentum vector of `primToCons p u`. -/
theorem momentumVec_primToCons {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    momentumVec (primToCons p u) = (4 * p * lorentzFactor u) • u := by
  ext j; simp only [momentumVec_apply, primToCons_castSucc, PiLp.smul_apply, smul_eq_mul]; ring

/-- Energy component of `primToCons p u`. -/
theorem energyComp_primToCons {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    energyComp (primToCons p u) = p * (3 + 4 * ‖u‖ ^ 2) := by simp [primToCons_last]

/-- Exact identity `w_{d+1}² - ‖w̄‖² = p² (9 + 8 ‖u‖²)` for `w = primToCons p u`. -/
theorem energyComp_sq_sub_momentum_sq_primToCons {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    (energyComp (primToCons p u)) ^ 2 - ‖momentumVec (primToCons p u)‖ ^ 2 =
      p ^ 2 * (9 + 8 * ‖u‖ ^ 2) := by
  simp only [energyComp_primToCons, momentumVec_primToCons, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, lorentzFactor_sq]
  ring

/-- Every primitive state `(p, u)` with `0 < p` maps into `consAdmissibleSet d`. -/
theorem primToCons_mem_consAdmissibleSet {d : ℕ} {p : ℝ} (hp : 0 < p)
    (u : EuclideanSpace ℝ (Fin d)) : primToCons p u ∈ consAdmissibleSet d := by
  rw [mem_consAdmissibleSet]
  have hE : 0 < energyComp (primToCons p u) := by rw [energyComp_primToCons]; positivity
  have hdiff : 0 < (energyComp (primToCons p u)) ^ 2 - ‖momentumVec (primToCons p u)‖ ^ 2 := by
    rw [energyComp_sq_sub_momentum_sq_primToCons]; positivity
  exact (sq_lt_sq₀ (norm_nonneg _) hE.le).mp (by linarith)

/-- `primToCons p u ∈ consAdmissibleSet d` iff `0 < p`. -/
theorem primToCons_mem_consAdmissibleSet_iff {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    primToCons p u ∈ consAdmissibleSet d ↔ 0 < p := by
  refine ⟨fun hw ↦ ?_, fun hp ↦ primToCons_mem_consAdmissibleSet hp u⟩
  have hE := energyComp_pos_of_mem_consAdmissibleSet hw
  rw [energyComp_primToCons] at hE
  exact pos_of_mul_pos_left hE (by positivity : (0 : ℝ) ≤ 3 + 4 * ‖u‖ ^ 2)

/-- Discriminant `4 w_{d+1}² - 3 ‖w̄‖²` in `\eqref{eq:press}`. -/
noncomputable def consDiscriminant {d : ℕ} (w : Fin (d + 1) → ℝ) : ℝ :=
  4 * (energyComp w) ^ 2 - 3 * ‖momentumVec w‖ ^ 2
theorem consDiscriminant_def {d : ℕ} :
    (consDiscriminant (d := d)) = fun w ↦ 4 * (energyComp w) ^ 2 - 3 * ‖momentumVec w‖ ^ 2 := rfl
theorem consDiscriminant_apply {d : ℕ} (w : Fin (d + 1) → ℝ) :
    consDiscriminant w = 4 * (energyComp w) ^ 2 - 3 * ‖momentumVec w‖ ^ 2 := rfl

/-- On `consAdmissibleSet d`, `w_{d+1}² < 4 w_{d+1}² - 3 ‖w̄‖²`. -/
theorem energyComp_sq_lt_consDiscriminant {d : ℕ} {w : Fin (d + 1) → ℝ}
    (hw : w ∈ consAdmissibleSet d) : (energyComp w) ^ 2 < consDiscriminant w := by
  have hE := energyComp_pos_of_mem_consAdmissibleSet hw
  have hsq := (sq_lt_sq₀ (norm_nonneg _) hE.le).mpr (mem_consAdmissibleSet.mp hw)
  rw [consDiscriminant_apply]; linarith

/-- Strict positivity of `consDiscriminant w` on `consAdmissibleSet d`. -/
theorem consDiscriminant_pos_of_mem {d : ℕ} {w : Fin (d + 1) → ℝ}
    (hw : w ∈ consAdmissibleSet d) : 0 < consDiscriminant w :=
  lt_of_le_of_lt (sq_nonneg _) (energyComp_sq_lt_consDiscriminant hw)

/-- Exact square formula `consDiscriminant (primToCons p u) = p² (6 + 4 ‖u‖²)²`. -/
theorem consDiscriminant_primToCons {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    consDiscriminant (primToCons p u) = p ^ 2 * (6 + 4 * ‖u‖ ^ 2) ^ 2 := by
  simp only [consDiscriminant_apply, energyComp_primToCons, momentumVec_primToCons, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs, lorentzFactor_sq]
  ring

/-- Pressure recovered from conserved variables via `\eqref{eq:press}`:
`p(w) = (1/3)(-w_{d+1} + √(4 w_{d+1}² - 3 ‖w̄‖²))`. -/
noncomputable def consPressure {d : ℕ} (w : Fin (d + 1) → ℝ) : ℝ :=
  (1 / 3 : ℝ) * (-energyComp w + Real.sqrt (consDiscriminant w))
theorem consPressure_def {d : ℕ} :
    (consPressure (d := d)) =
      fun w ↦ (1 / 3 : ℝ) * (-energyComp w + Real.sqrt (consDiscriminant w)) := rfl
theorem consPressure_apply {d : ℕ} (w : Fin (d + 1) → ℝ) :
    consPressure w = (1 / 3 : ℝ) * (-energyComp w + Real.sqrt (consDiscriminant w)) := rfl

/-- Dimensionless velocity recovered from conserved variables via `\eqref{eq:velo}`:
`u(w) = w̄ / √(4 p(w) (w_{d+1} + p(w)))`. -/
noncomputable def consVelocity {d : ℕ} (w : Fin (d + 1) → ℝ) : EuclideanSpace ℝ (Fin d) :=
  (Real.sqrt (4 * consPressure w * (energyComp w + consPressure w)))⁻¹ • momentumVec w
theorem consVelocity_def {d : ℕ} :
    (consVelocity (d := d)) =
      fun w ↦ (Real.sqrt (4 * consPressure w * (energyComp w + consPressure w)))⁻¹ •
        momentumVec w := rfl
theorem consVelocity_apply {d : ℕ} (w : Fin (d + 1) → ℝ) :
    consVelocity w =
      (Real.sqrt (4 * consPressure w * (energyComp w + consPressure w)))⁻¹ • momentumVec w := rfl

/-- Strictly positive recovered pressure `0 < consPressure w` on `consAdmissibleSet d`. -/
theorem consPressure_pos_of_mem {d : ℕ} {w : Fin (d + 1) → ℝ} (hw : w ∈ consAdmissibleSet d) :
    0 < consPressure w := by
  have hE := energyComp_pos_of_mem_consAdmissibleSet hw
  have hlt := (Real.lt_sqrt hE.le).mpr (energyComp_sq_lt_consDiscriminant hw)
  rw [consPressure_apply]; linarith

/-- Rest-energy bound `3 p(w) ≤ w_{d+1}` on `consAdmissibleSet d`. -/
theorem three_mul_consPressure_le_energyComp {d : ℕ} {w : Fin (d + 1) → ℝ}
    (hw : w ∈ consAdmissibleSet d) : 3 * consPressure w ≤ energyComp w := by
  have hE := energyComp_pos_of_mem_consAdmissibleSet hw
  have hDle : consDiscriminant w ≤ (2 * energyComp w) ^ 2 := by
    rw [consDiscriminant_apply]; nlinarith [sq_nonneg ‖momentumVec w‖]
  have hsqrt : Real.sqrt (consDiscriminant w) ≤ 2 * energyComp w :=
    Real.sqrt_le_iff.mpr ⟨by linarith, hDle⟩
  rw [consPressure_apply]; linarith

/-- Strict positivity of `w_{d+1} + p(w)` on `consAdmissibleSet d`. -/
theorem energyComp_add_consPressure_pos_of_mem {d : ℕ} {w : Fin (d + 1) → ℝ}
    (hw : w ∈ consAdmissibleSet d) : 0 < energyComp w + consPressure w :=
  add_pos (energyComp_pos_of_mem_consAdmissibleSet hw) (consPressure_pos_of_mem hw)

/-- Identity `w_{d+1} + 3 p(w) = √(consDiscriminant w)`. -/
theorem energyComp_add_three_mul_consPressure_eq_sqrt {d : ℕ} (w : Fin (d + 1) → ℝ) :
    energyComp w + 3 * consPressure w = Real.sqrt (consDiscriminant w) := by
  rw [consPressure_apply]; ring

/-- Quadratic identity `3 p² + 2 w_{d+1} p = w_{d+1}² - ‖w̄‖²` on `consAdmissibleSet d`. -/
theorem three_mul_consPressure_sq_add {d : ℕ} {w : Fin (d + 1) → ℝ}
    (hw : w ∈ consAdmissibleSet d) :
    3 * (consPressure w) ^ 2 + 2 * energyComp w * consPressure w =
      (energyComp w) ^ 2 - ‖momentumVec w‖ ^ 2 := by
  have hsq : (energyComp w + 3 * consPressure w) ^ 2 = consDiscriminant w := by
    rw [energyComp_add_three_mul_consPressure_eq_sqrt,
      Real.sq_sqrt (consDiscriminant_pos_of_mem hw).le]
  rw [consDiscriminant_apply] at hsq; linarith

/-- Left inverse for pressure (nonnegative `p`): `consPressure (primToCons p u) = p`. -/
theorem consPressure_primToCons_of_nonneg {d : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (u : EuclideanSpace ℝ (Fin d)) : consPressure (primToCons p u) = p := by
  rw [consPressure_apply, energyComp_primToCons, consDiscriminant_primToCons, ← mul_pow,
    Real.sqrt_sq (mul_nonneg hp (by positivity))]
  ring

/-- Left inverse for pressure: `consPressure (primToCons p u) = p` for `0 < p`. -/
theorem consPressure_primToCons {d : ℕ} {p : ℝ} (hp : 0 < p) (u : EuclideanSpace ℝ (Fin d)) :
    consPressure (primToCons p u) = p := consPressure_primToCons_of_nonneg hp.le u

/-- Left inverse for velocity: `consVelocity (primToCons p u) = u` for `0 < p`. -/
theorem consVelocity_primToCons {d : ℕ} {p : ℝ} (hp : 0 < p) (u : EuclideanSpace ℝ (Fin d)) :
    consVelocity (primToCons p u) = u := by
  have hrad : 4 * consPressure (primToCons p u) *
      (energyComp (primToCons p u) + consPressure (primToCons p u)) =
      (4 * p * lorentzFactor u) ^ 2 := by
    rw [consPressure_primToCons hp, energyComp_primToCons, mul_pow, mul_pow, lorentzFactor_sq]; ring
  have hpos : 0 < 4 * p * lorentzFactor u := by have := lorentzFactor_pos u; positivity
  rw [consVelocity_apply, hrad, Real.sqrt_sq hpos.le, momentumVec_primToCons, smul_smul,
    inv_mul_cancel₀ hpos.ne', one_smul]

/-- Identity `1 + ‖consVelocity w‖² = (w_{d+1} + p(w)) / (4 p(w))` on `consAdmissibleSet d`. -/
theorem one_add_norm_sq_consVelocity {d : ℕ} {w : Fin (d + 1) → ℝ}
    (hw : w ∈ consAdmissibleSet d) :
    1 + ‖consVelocity w‖ ^ 2 = (energyComp w + consPressure w) / (4 * consPressure w) := by
  have hp := consPressure_pos_of_mem hw
  have hEp := energyComp_add_consPressure_pos_of_mem hw
  have hrad : 0 < 4 * consPressure w * (energyComp w + consPressure w) := by positivity
  have hnormsq : ‖consVelocity w‖ ^ 2 =
      ‖momentumVec w‖ ^ 2 / (4 * consPressure w * (energyComp w + consPressure w)) := by
    rw [consVelocity_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      mul_pow, inv_pow, Real.sq_sqrt hrad.le, inv_mul_eq_div]
  have hquad : ‖momentumVec w‖ ^ 2 =
      (energyComp w) ^ 2 - 3 * (consPressure w) ^ 2 - 2 * energyComp w * consPressure w := by
    linarith [three_mul_consPressure_sq_add hw]
  rw [hnormsq, hquad]; field_simp [hp.ne', hEp.ne']; ring

private lemma sqrt_four_mul_pressure_add {d : ℕ} {w : Fin (d + 1) → ℝ}
    (hw : w ∈ consAdmissibleSet d) :
    Real.sqrt (4 * consPressure w * (energyComp w + consPressure w)) =
      2 * Real.sqrt (consPressure w) * Real.sqrt (energyComp w + consPressure w) := by
  rw [mul_assoc, Real.sqrt_mul (by norm_num), Real.sqrt_mul (consPressure_pos_of_mem hw).le,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), mul_assoc]

/-- Lorentz factor of the recovered velocity on `consAdmissibleSet d`:
`Γ(consVelocity w) = √(w_{d+1} + p(w)) / (2 √(p(w)))`. -/
theorem lorentzFactor_consVelocity {d : ℕ} {w : Fin (d + 1) → ℝ}
    (hw : w ∈ consAdmissibleSet d) :
    lorentzFactor (consVelocity w) =
      Real.sqrt (energyComp w + consPressure w) / (2 * Real.sqrt (consPressure w)) := by
  rw [lorentzFactor_apply, one_add_norm_sq_consVelocity hw,
    Real.sqrt_div (energyComp_add_consPressure_pos_of_mem hw).le,
    Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Right inverse: `primToCons (consPressure w) (consVelocity w) = w` on
`consAdmissibleSet d`. -/
theorem primToCons_consPrim {d : ℕ} {w : Fin (d + 1) → ℝ} (hw : w ∈ consAdmissibleSet d) :
    primToCons (consPressure w) (consVelocity w) = w := by
  have hp := consPressure_pos_of_mem hw
  have hEp := energyComp_add_consPressure_pos_of_mem hw
  have hs_p : Real.sqrt (consPressure w) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hs_Ep : Real.sqrt (energyComp w + consPressure w) ≠ 0 := (Real.sqrt_pos.mpr hEp).ne'
  have hΓ := lorentzFactor_consVelocity hw
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [primToCons_last, show 3 + 4 * ‖consVelocity w‖ ^ 2 = -1 + 4 * (1 + ‖consVelocity w‖ ^ 2)
      by ring, one_add_norm_sq_consVelocity hw, ← energyComp_apply w]
    field_simp [hp.ne']; ring
  · rw [primToCons_castSucc, hΓ, consVelocity_apply, PiLp.smul_apply, smul_eq_mul,
      momentumVec_apply, sqrt_four_mul_pressure_add hw]
    field_simp [hs_p, hs_Ep]; rw [Real.sq_sqrt hp.le]; ring

/-- Bundled bijection between `primAdmissibleSet d` and `consAdmissibleSet d`. -/
noncomputable def primConsEquiv (d : ℕ) : primAdmissibleSet d ≃ consAdmissibleSet d where
  toFun q := ⟨primToCons q.1.1 q.1.2, primToCons_mem_consAdmissibleSet q.2 q.1.2⟩
  invFun w := ⟨(consPressure w.1, consVelocity w.1), consPressure_pos_of_mem w.2⟩
  left_inv q := Subtype.ext (Prod.ext (consPressure_primToCons q.2 q.1.2)
    (consVelocity_primToCons q.2 q.1.2))
  right_inv w := Subtype.ext (primToCons_consPrim w.2)
theorem primConsEquiv_def (d : ℕ) :
    primConsEquiv d =
      { toFun := fun q ↦ ⟨primToCons q.1.1 q.1.2, primToCons_mem_consAdmissibleSet q.2 q.1.2⟩
        invFun := fun w ↦ ⟨(consPressure w.1, consVelocity w.1), consPressure_pos_of_mem w.2⟩
        left_inv := fun q ↦ Subtype.ext (Prod.ext (consPressure_primToCons q.2 q.1.2)
          (consVelocity_primToCons q.2 q.1.2))
        right_inv := fun w ↦ Subtype.ext (primToCons_consPrim w.2) } := rfl
theorem primConsEquiv_apply (d : ℕ) (q : primAdmissibleSet d) :
    primConsEquiv d q = ⟨primToCons q.1.1 q.1.2, primToCons_mem_consAdmissibleSet q.2 q.1.2⟩ :=
  rfl
theorem primConsEquiv_symm_apply (d : ℕ) (w : consAdmissibleSet d) :
    (primConsEquiv d).symm w =
      ⟨(consPressure w.1, consVelocity w.1), consPressure_pos_of_mem w.2⟩ := rfl

end StateSpaces

end Papers.arxiv_2508_21427
