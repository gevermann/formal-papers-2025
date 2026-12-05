module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandra Celletti, Christoph Lhotka,
   Giuseppe Pucacco, "The dynamics around the collinear points of the elliptic three-body
   problem: A normal form approach", arXiv:2510.21937, https://arxiv.org/abs/2510.21937v1, DOI:
   https://doi.org/10.1016/j.physd.2024.134302. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21937.RotatingPulsating
public import Papers.arxiv_2510_21937.QuadraticHamiltonian
public import TauCeti.Geometry.Symplectic.SymplecticTransport

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Center-Manifold Integrable Dynamics, Symplectic Reduction, and Halo Orbit Bifurcation

This module formalizes the effective two-degree-of-freedom center-manifold normal-form Hamiltonians,
their symplectic action-angle reduction, the nonlinear planar and vertical Lyapunov normal-mode
frequencies, and the analytical bifurcation theory of halo and inclined relative equilibria around
collinear libration points of the elliptic restricted three-body problem from Celletti, Lhotka, and
Pucacco (`arXiv:2510.21937v1`), under standard Lean axioms.

## Main declarations

- `CMNormalFormCoeffs`, `cmK2`, `cmK4`, `PhaseSpace2`, `cmHamiltonianN1`, `cmHamiltonianN2`:
  normal-form coefficient bundle and 2-DOF action-angle Hamiltonians `K^{(CM)}` truncated at
  quadratic (`K₂`) and cubic (`K₂ + K₄`) orders in the actions `(J_y, J_z)`.
- `hasFDerivAt_cmHamiltonianN1`, `hamiltonianVectorField_cmHamiltonianN1`,
  `emj_thetaZ_rhs_paper_typo_counterexample`, `totalAction`,
  `totalAction_eq_const_of_cmHamiltonianN1`, `totalAction_eq_const_of_cmHamiltonianN2`, `kappaY`,
  `kappaZ`, `planarLyapunov_normalMode_cmHamiltonianN2`,
  `verticalLyapunov_normalMode_cmHamiltonianN2`: Hamilton's equations under
  `TauCeti.stdSymplecticForm`, conservation of `ℰ = J_y + J_z`, and nonlinear Lyapunov normal-mode
  frequencies `κ_y, κ_z`.
- `erLinearEquiv`, `erLinearEquiv_isSymplectomorphism`, `ktrA`, `ktrB`, `ktrC`, `ktrD`,
  `cmDetuning`, `ktrHamiltonian`, `cmHamiltonianN1_eq_ktrHamiltonian_comp`,
  `hasFDerivAt_ktrHamiltonian`, `hamiltonianVectorField_ktrHamiltonian`,
  `erLinearEquiv_hamiltonianVectorField_cmHamiltonianN1`: canonical symplectic transformation
  `((θ_y, θ_z), (J_y, J_z)) ↦ ((ν, ψ), (ℰ, ℛ))` and transformed Hamiltonian `K^{(tr)}`.
- `haloReq`, `halo_psi_deriv_eq_zero_iff_eq_haloReq`, `haloBifurcationActionPlanar`,
  `haloBifurcationEnergyPlanar`, `haloBifurcationActionVertical`, `inclinedReq`,
  `haloFreqUnnormalized`, `hamiltonianVectorField_ktrHamiltonian_halo_nu`,
  `hasDerivAt_ktrHamiltonian_halo_envelope`, `hasDerivAt_haloOrbit_cmHamiltonianN1`,
  `haloFreqCpsFormula`, `haloFreq_cps_bridge`: halo and inclined relative equilibria, bifurcation
  thresholds `ℰ₁` and `E₁`, envelope-theorem halo frequency `Ω_H`, and exact scaling bridge to the
  Ceccaroni–Pucacco–Scalesse (`CPS`) normalized convention.

## Source correspondence

- `\label{nfcm}`, `\label{nfcm24}` (`E_HALO_v15_C.tex`,
  lines 653–697): effective 2-DOF center-manifold Hamiltonian `K^{(CM)}`, quadratic/cubic terms
  `K₂, K₄`, and conserved action sum `ℰ = J_y + J_z`.
- `\label{sec:halo}`,
  `\label{bif}` (`E_HALO_v15_C.tex`, lines 737–830): Hamilton's equations for `K^{(CM)}`, symplectic
  coordinate transformation `(ℰ, ℛ, ν, ψ)`, reduced Hamiltonian `K^{(tr)}`, inclined and loop/halo
  equilibria, and first-order bifurcation energy `E₁ = Ω_z δ / (σ - 2(α + τ))`.
- `\label{PLO}`, `\label{ffrz}` (`E_HALO_v15_C.tex`,
  lines 864–882, 941–943): nonlinear planar (`J_z = 0`) and vertical (`J_y = 0`) Lyapunov
  normal-mode frequencies `κ_y = Ω_y + 2α J_y + 3α₁ J_y²` and `κ_z = Ω_z + 2β J_z + 3β₁ J_z²`.
- Section 5.4 (`E_HALO_v15_C.tex`, lines 981–996): analytical halo actions `(J_{y,H}, J_{z,H})`,
  halo frequency `Ω_H = (∂K^{(tr)}/∂ℰ)|_{ℛ=ℛ_{eq}}`, and northern/southern (`±π/2`) halo families.

## Formalization Notes

- In `\label{EMJ}` (`E_HALO_v15_C.tex`, line 752), the printed angle argument `\cos(2\theta_y -
  \theta_z)` in `\dot{\theta}_z` omits the factor `2` before `\theta_z`: differentiating `K^{(CM)}`
  with respect to `J_z` yields `\cos(2\theta_y - 2\theta_z)`
  (`hamiltonianVectorField_cmHamiltonianN1` and `emj_thetaZ_rhs_paper_typo_counterexample`).
- In Section 5.4 (`E_HALO_v15_C.tex`, line 983), `J_{y,H} = (\mathcal{E} + \mathcal{R}_{eq})/2` and
  `J_{z,H} = (\mathcal{E} - \mathcal{R}_{eq})/2` reflect the Ceccaroni–Pucacco–Scalesse convention
  `\mathcal{R}_{CPS} = J_y - J_z`; under `\label{ER}` (`\mathcal{E} = J_y + J_z`, `\mathcal{R} =
  J_y`), `(J_{y,H}, J_{z,H}) = (\mathcal{R}_{eq}, \mathcal{E} - \mathcal{R}_{eq})`
  (`erLinearEquiv_symm_halo_actions`, `cpsActionR_bridge`, `halo_action_line983_discrepancy`).
- In Section 5.4 (`E_HALO_v15_C.tex`, lines 987–991), the displayed rational formula for `\Omega_H`
  is written in `\omega_z`-normalized `CPS` coefficients (`\alpha' = \alpha/\omega_z`, `\beta' =
  \beta/\omega_z`, `\sigma' = \sigma/\omega_z`, `\tau' = \tau/\omega_z`, `\delta' =
  (\Omega_y - \omega_z)/\omega_z`); in the unnormalized Section 3–4 convention, `\dot{\nu}` equals
  `haloFreqUnnormalized` (`hamiltonianVectorField_ktrHamiltonian_halo_nu`, `haloFreq_cps_bridge`,
  `haloFreq_line987_unnormalized_discrepancy`).
-/

public section

namespace Papers.arxiv_2510_21937

open scoped InnerProductSpace
open Set

/-! ### 1. Two-DOF center-manifold normal-form Hamiltonians (`\label{nfcm}`–`\label{nfcm24}`) -/

/-- Coefficients `(Ω_y, Ω_z, α, β, σ, τ, α₁, β₁, σ₁, σ₂, τ₁, τ₂)` of the effective 2-DOF
center-manifold normal-form Hamiltonian `K^{(CM)}` up to cubic order in the actions. -/
@[ext]
structure CMNormalFormCoeffs where
  /-- Elliptic planar normal-mode frequency `Ω_y`. -/
  Ωy : ℝ
  /-- Elliptic vertical normal-mode frequency `Ω_z`. -/
  Ωz : ℝ
  /-- Quadratic planar self-anharmonicity coefficient `α`. -/
  α : ℝ
  /-- Quadratic vertical self-anharmonicity coefficient `β`. -/
  β : ℝ
  /-- Quadratic secular coupling coefficient `σ` of `J_y J_z`. -/
  σ : ℝ
  /-- Quadratic synchronous-resonance coupling coefficient `τ` of `2 J_y J_z cos(2(θ_y - θ_z))`. -/
  τ : ℝ
  /-- Cubic planar self-anharmonicity coefficient `α₁` of `J_y³`. -/
  α₁ : ℝ
  /-- Cubic vertical self-anharmonicity coefficient `β₁` of `J_z³`. -/
  β₁ : ℝ
  /-- Cubic secular coupling coefficient `σ₁` of `J_y² J_z`. -/
  σ₁ : ℝ
  /-- Cubic secular coupling coefficient `σ₂` of `J_y J_z²`. -/
  σ₂ : ℝ
  /-- Cubic resonant coupling coefficient `τ₁` of `2 J_y² J_z cos(2(θ_y - θ_z))`. -/
  τ₁ : ℝ
  /-- Cubic resonant coupling coefficient `τ₂` of `2 J_y J_z² cos(2(θ_y - θ_z))`. -/
  τ₂ : ℝ

/-- Quadratic-in-actions center-manifold normal-form term `K₂(J_y, J_z, Δθ)`. -/
noncomputable def cmK2 (c : CMNormalFormCoeffs) (Jy Jz Δθ : ℝ) : ℝ :=
  c.α * Jy ^ 2 + c.β * Jz ^ 2 + Jy * Jz * (c.σ + 2 * c.τ * Real.cos (2 * Δθ))

theorem cmK2_def (c : CMNormalFormCoeffs) :
    cmK2 c = fun Jy Jz Δθ ↦
      c.α * Jy ^ 2 + c.β * Jz ^ 2 + Jy * Jz * (c.σ + 2 * c.τ * Real.cos (2 * Δθ)) := by rfl

@[simp]
theorem cmK2_apply (c : CMNormalFormCoeffs) (Jy Jz Δθ : ℝ) :
    cmK2 c Jy Jz Δθ =
      c.α * Jy ^ 2 + c.β * Jz ^ 2 + Jy * Jz * (c.σ + 2 * c.τ * Real.cos (2 * Δθ)) := by rfl

/-- Cubic-in-actions center-manifold normal-form term `K₄(J_y, J_z, Δθ)`. -/
noncomputable def cmK4 (c : CMNormalFormCoeffs) (Jy Jz Δθ : ℝ) : ℝ :=
  c.α₁ * Jy ^ 3 + c.β₁ * Jz ^ 3 + c.σ₁ * Jy ^ 2 * Jz + c.σ₂ * Jy * Jz ^ 2 +
    2 * (c.τ₁ * Jy ^ 2 * Jz + c.τ₂ * Jy * Jz ^ 2) * Real.cos (2 * Δθ)

theorem cmK4_def (c : CMNormalFormCoeffs) :
    cmK4 c = fun Jy Jz Δθ ↦
      c.α₁ * Jy ^ 3 + c.β₁ * Jz ^ 3 + c.σ₁ * Jy ^ 2 * Jz + c.σ₂ * Jy * Jz ^ 2 +
        2 * (c.τ₁ * Jy ^ 2 * Jz + c.τ₂ * Jy * Jz ^ 2) * Real.cos (2 * Δθ) := by rfl

@[simp]
theorem cmK4_apply (c : CMNormalFormCoeffs) (Jy Jz Δθ : ℝ) :
    cmK4 c Jy Jz Δθ =
      c.α₁ * Jy ^ 3 + c.β₁ * Jz ^ 3 + c.σ₁ * Jy ^ 2 * Jz + c.σ₂ * Jy * Jz ^ 2 +
        2 * (c.τ₁ * Jy ^ 2 * Jz + c.τ₂ * Jy * Jz ^ 2) * Real.cos (2 * Δθ) := by rfl

/-- Four-dimensional 2-DOF action-angle phase space `ℝ² × ℝ²`, ordered as `((θ_y, θ_z), (J_y, J_z))`
so that `TauCeti.stdSymplecticForm` represents `dJ_y ∧ dθ_y + dJ_z ∧ dθ_z` and yields Hamilton's
equations `θ' = ∂K/∂J`, `J' = -∂K/∂θ`. -/
abbrev PhaseSpace2 : Type := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)

private theorem v2_inner (a b : EuclideanSpace ℝ (Fin 2)) :
    ⟪a, b⟫_ℝ = a 0 * b 0 + a 1 * b 1 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
  ring

/-- First-order (`N = 1`) 2-DOF center-manifold Hamiltonian
`K^{(CM)}_{N=1}((θ_y, θ_z), (J_y, J_z)) = Ω_y J_y + Ω_z J_z + K₂(J_y, J_z, θ_y - θ_z)`. -/
noncomputable def cmHamiltonianN1 (c : CMNormalFormCoeffs) (z : PhaseSpace2) : ℝ :=
  c.Ωy * z.2 0 + c.Ωz * z.2 1 + cmK2 c (z.2 0) (z.2 1) (z.1 0 - z.1 1)

theorem cmHamiltonianN1_def (c : CMNormalFormCoeffs) :
    cmHamiltonianN1 c = fun z : PhaseSpace2 ↦
      c.Ωy * z.2 0 + c.Ωz * z.2 1 + cmK2 c (z.2 0) (z.2 1) (z.1 0 - z.1 1) := by rfl

theorem cmHamiltonianN1_eq (c : CMNormalFormCoeffs) (z : PhaseSpace2) :
    cmHamiltonianN1 c z =
      c.Ωy * z.2 0 + c.Ωz * z.2 1 + cmK2 c (z.2 0) (z.2 1) (z.1 0 - z.1 1) := by rfl

@[simp]
theorem cmHamiltonianN1_apply (c : CMNormalFormCoeffs) (z : PhaseSpace2) :
    cmHamiltonianN1 c z =
      c.Ωy * z.2 0 + c.Ωz * z.2 1 +
        (c.α * z.2 0 ^ 2 + c.β * z.2 1 ^ 2 +
          z.2 0 * z.2 1 * (c.σ + 2 * c.τ * Real.cos (2 * (z.1 0 - z.1 1)))) := by rfl

/-- Second-order (`N = 2`) 2-DOF center-manifold Hamiltonian
`K^{(CM)}_{N=2}((θ_y, θ_z), (J_y, J_z)) = K^{(CM)}_{N=1} + K₄(J_y, J_z, θ_y - θ_z)`. -/
noncomputable def cmHamiltonianN2 (c : CMNormalFormCoeffs) (z : PhaseSpace2) : ℝ :=
  cmHamiltonianN1 c z + cmK4 c (z.2 0) (z.2 1) (z.1 0 - z.1 1)

theorem cmHamiltonianN2_def (c : CMNormalFormCoeffs) :
    cmHamiltonianN2 c = fun z : PhaseSpace2 ↦
      cmHamiltonianN1 c z + cmK4 c (z.2 0) (z.2 1) (z.1 0 - z.1 1) := by rfl

theorem cmHamiltonianN2_eq (c : CMNormalFormCoeffs) (z : PhaseSpace2) :
    cmHamiltonianN2 c z = cmHamiltonianN1 c z + cmK4 c (z.2 0) (z.2 1) (z.1 0 - z.1 1) := by rfl

@[simp]
theorem cmHamiltonianN2_apply (c : CMNormalFormCoeffs) (z : PhaseSpace2) :
    cmHamiltonianN2 c z =
      c.Ωy * z.2 0 + c.Ωz * z.2 1 +
        (c.α * z.2 0 ^ 2 + c.β * z.2 1 ^ 2 +
          z.2 0 * z.2 1 * (c.σ + 2 * c.τ * Real.cos (2 * (z.1 0 - z.1 1)))) +
        (c.α₁ * z.2 0 ^ 3 + c.β₁ * z.2 1 ^ 3 + c.σ₁ * z.2 0 ^ 2 * z.2 1 +
          c.σ₂ * z.2 0 * z.2 1 ^ 2 +
          2 * (c.τ₁ * z.2 0 ^ 2 * z.2 1 + c.τ₂ * z.2 0 * z.2 1 ^ 2) *
            Real.cos (2 * (z.1 0 - z.1 1))) := by rfl

/-- Around any collinear libration point with `1 < c₂`, the zero-eccentricity vertical normal-mode
frequency `ω_z = √c₂` (`\label{freqs}`, `Ω_{z,0} = ω_z`) strictly exceeds `1`. -/
theorem one_lt_omegaZ_of_one_lt {c₂ : ℝ} (hc₂ : 1 < c₂) : 1 < omegaZ c₂ := by
  rw [omegaZ_apply, Real.lt_sqrt zero_le_one]
  linarith

/-! ### 2. Hamilton's equations `\label{EMJ}`, action conservation, and normal-mode frequencies -/

private theorem hasFDerivAt_fst_coord (i : Fin 2) (z : PhaseSpace2) :
    HasFDerivAt (fun w : PhaseSpace2 ↦ w.1 i)
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))) z :=
  ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i).comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))).hasFDerivAt

private theorem hasFDerivAt_snd_coord (i : Fin 2) (z : PhaseSpace2) :
    HasFDerivAt (fun w : PhaseSpace2 ↦ w.2 i)
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))) z :=
  ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i).comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))).hasFDerivAt

private theorem hasFDerivAt_cos_two_sub (z : PhaseSpace2) :
    HasFDerivAt (fun w : PhaseSpace2 ↦ Real.cos (2 * (w.1 0 - w.1 1)))
      ((innerSL ℝ
          !₂[-2 * Real.sin (2 * (z.1 0 - z.1 1)), 2 * Real.sin (2 * (z.1 0 - z.1 1))]).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))) z := by
  have harg := ((hasFDerivAt_fst_coord 0 z).sub (hasFDerivAt_fst_coord 1 z)).const_mul (2 : ℝ)
  have hcos := (Real.hasDerivAt_cos (2 * (z.1 0 - z.1 1))).comp_hasFDerivAt z harg
  have hpj (i : Fin 2) (v : EuclideanSpace ℝ (Fin 2)) :
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i) v = v i := rfl
  refine (hcos.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨dθ, dJ⟩
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', sub_apply, smul_apply,
    innerSL_apply_apply, v2_inner, Matrix.cons_val_zero, Matrix.cons_val_one, hpj, smul_eq_mul]
  ring

/-- Phase-space Fréchet derivative of `cmHamiltonianN1 c` at `z = ((θ_y, θ_z), (J_y, J_z))`. -/
theorem hasFDerivAt_cmHamiltonianN1 (c : CMNormalFormCoeffs) (z : PhaseSpace2) :
    HasFDerivAt (cmHamiltonianN1 c)
      ((innerSL ℝ
          !₂[-4 * c.τ * z.2 0 * z.2 1 * Real.sin (2 * z.1 0 - 2 * z.1 1),
             4 * c.τ * z.2 0 * z.2 1 * Real.sin (2 * z.1 0 - 2 * z.1 1)]).coprod
        (innerSL ℝ
          !₂[c.Ωy + (2 * c.α * z.2 0 + c.σ * z.2 1 +
              2 * c.τ * z.2 1 * Real.cos (2 * z.1 0 - 2 * z.1 1)),
             c.Ωz + (2 * c.β * z.2 1 + c.σ * z.2 0 +
              2 * c.τ * z.2 0 * Real.cos (2 * z.1 0 - 2 * z.1 1))])) z := by
  have hJ0 := hasFDerivAt_snd_coord 0 z
  have hJ1 := hasFDerivAt_snd_coord 1 z
  have hcos := hasFDerivAt_cos_two_sub z
  have hlin := (hJ0.const_mul c.Ωy).add (hJ1.const_mul c.Ωz)
  have hquad := ((hJ0.pow 2).const_mul c.α).add ((hJ1.pow 2).const_mul c.β)
  have hcpl := (hJ0.mul hJ1).mul ((hcos.const_mul (2 * c.τ)).const_add c.σ)
  have hpj (i : Fin 2) (v : EuclideanSpace ℝ (Fin 2)) :
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i) v = v i := rfl
  have h2sub : 2 * (z.1 0 - z.1 1) = 2 * z.1 0 - 2 * z.1 1 := by ring
  refine ((hlin.add (hquad.add hcpl)).congr_of_eventuallyEq
      (.of_forall fun w ↦ by
        rw [cmHamiltonianN1_apply]
        simp only [Pi.add_apply, Pi.mul_apply])).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨dθ, dJ⟩
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coprod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Pi.mul_apply, innerSL_apply_apply, v2_inner, Matrix.cons_val_zero, Matrix.cons_val_one, hpj,
    smul_eq_mul, h2sub]
  ring

/-- Hamilton's equations `\label{EMJ}` for `cmHamiltonianN1 c` under `TauCeti.stdSymplecticForm`,
producing `θ_y'`, `θ_z'` (with the factor `2` in `cos(2θ_y - 2θ_z)`), `J_y'`, and `J_z'`. -/
theorem hamiltonianVectorField_cmHamiltonianN1 (c : CMNormalFormCoeffs) (z : PhaseSpace2) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
        (cmHamiltonianN1 c) z =
      (!₂[c.Ωy + (2 * c.α * z.2 0 + c.σ * z.2 1 +
            2 * c.τ * z.2 1 * Real.cos (2 * z.1 0 - 2 * z.1 1)),
          c.Ωz + (2 * c.β * z.2 1 + c.σ * z.2 0 +
            2 * c.τ * z.2 0 * Real.cos (2 * z.1 0 - 2 * z.1 1))],
       !₂[4 * c.τ * z.2 0 * z.2 1 * Real.sin (2 * z.1 0 - 2 * z.1 1),
          -4 * c.τ * z.2 0 * z.2 1 * Real.sin (2 * z.1 0 - 2 * z.1 1)]) := by
  rw [TauCeti.stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_cmHamiltonianN1 c z)]
  ext i <;> fin_cases i <;>
    simp only [PiLp.neg_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> ring

/-- Disproof of the typographical expression `cos(2θ_y - θ_z)` printed on line 752 of
`\label{EMJ}`: at `(θ_y, θ_z) = (0, π / 2)` with `c.τ ≠ 0` and `J_y ≠ 0`, the true Hamiltonian
component `θ_z'` evaluates `cos(-π) = -1`, whereas `cos(2θ_y - θ_z) = cos(-π / 2) = 0`. -/
theorem emj_thetaZ_rhs_paper_typo_counterexample (c : CMNormalFormCoeffs) {Jy : ℝ}
    (hτ : c.τ ≠ 0) (hJy : Jy ≠ 0) (Jz : ℝ) :
    ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
        (cmHamiltonianN1 c) (!₂[(0 : ℝ), Real.pi / 2], !₂[Jy, Jz])).1 1 ≠
      c.Ωz + (2 * c.β * Jz + c.σ * Jy + 2 * c.τ * Jy * Real.cos (2 * (0 : ℝ) - Real.pi / 2)) := by
  rw [hamiltonianVectorField_cmHamiltonianN1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have harg1 : 2 * (0 : ℝ) - 2 * (Real.pi / 2) = -Real.pi := by ring
  have harg2 : 2 * (0 : ℝ) - Real.pi / 2 = -(Real.pi / 2) := by ring
  rw [harg1, harg2, Real.cos_neg, Real.cos_pi, Real.cos_neg, Real.cos_pi_div_two]
  intro heq
  rcases mul_eq_zero.mp (by linarith : 2 * c.τ * Jy = 0) with h2τ | hJy0
  · exact hτ (mul_eq_zero.mp h2τ |>.resolve_left two_ne_zero)
  · exact hJy hJy0

/-- Phase-space Fréchet derivative of `cmHamiltonianN2 c` at `z = ((θ_y, θ_z), (J_y, J_z))`. -/
theorem hasFDerivAt_cmHamiltonianN2 (c : CMNormalFormCoeffs) (z : PhaseSpace2) :
    HasFDerivAt (cmHamiltonianN2 c)
      ((innerSL ℝ
          !₂[-4 * (c.τ * z.2 0 * z.2 1 + c.τ₁ * z.2 0 ^ 2 * z.2 1 + c.τ₂ * z.2 0 * z.2 1 ^ 2) *
              Real.sin (2 * z.1 0 - 2 * z.1 1),
             4 * (c.τ * z.2 0 * z.2 1 + c.τ₁ * z.2 0 ^ 2 * z.2 1 + c.τ₂ * z.2 0 * z.2 1 ^ 2) *
              Real.sin (2 * z.1 0 - 2 * z.1 1)]).coprod
        (innerSL ℝ
          !₂[c.Ωy + 2 * c.α * z.2 0 + c.σ * z.2 1 + 3 * c.α₁ * z.2 0 ^ 2 +
              2 * c.σ₁ * z.2 0 * z.2 1 + c.σ₂ * z.2 1 ^ 2 +
              2 * (c.τ * z.2 1 + 2 * c.τ₁ * z.2 0 * z.2 1 + c.τ₂ * z.2 1 ^ 2) *
                Real.cos (2 * z.1 0 - 2 * z.1 1),
             c.Ωz + 2 * c.β * z.2 1 + c.σ * z.2 0 + 3 * c.β₁ * z.2 1 ^ 2 +
              c.σ₁ * z.2 0 ^ 2 + 2 * c.σ₂ * z.2 0 * z.2 1 +
              2 * (c.τ * z.2 0 + c.τ₁ * z.2 0 ^ 2 + 2 * c.τ₂ * z.2 0 * z.2 1) *
                Real.cos (2 * z.1 0 - 2 * z.1 1)])) z := by
  have hJ0 := hasFDerivAt_snd_coord 0 z
  have hJ1 := hasFDerivAt_snd_coord 1 z
  have hcos := hasFDerivAt_cos_two_sub z
  have hN1 := hasFDerivAt_cmHamiltonianN1 c z
  have hcub := (((hJ0.pow 3).const_mul c.α₁).add ((hJ1.pow 3).const_mul c.β₁)).add
    ((((hJ0.pow 2).mul hJ1).const_mul c.σ₁).add ((hJ0.mul (hJ1.pow 2)).const_mul c.σ₂))
  have hres4 := (((((hJ0.pow 2).mul hJ1).const_mul c.τ₁).add
    ((hJ0.mul (hJ1.pow 2)).const_mul c.τ₂)).const_mul 2).mul hcos
  have hpj (i : Fin 2) (v : EuclideanSpace ℝ (Fin 2)) :
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i) v = v i := rfl
  have h2sub : 2 * (z.1 0 - z.1 1) = 2 * z.1 0 - 2 * z.1 1 := by ring
  refine ((hN1.add (hcub.add hres4)).congr_of_eventuallyEq
      (.of_forall fun w ↦ by
        rw [cmHamiltonianN2_eq, cmK4_apply]
        simp only [Pi.add_apply, Pi.mul_apply]
        ring)).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨dθ, dJ⟩
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coprod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Pi.add_apply, Pi.mul_apply, innerSL_apply_apply, v2_inner, Matrix.cons_val_zero,
    Matrix.cons_val_one, hpj, smul_eq_mul, h2sub]
  ring

/-- Hamilton's equations for `cmHamiltonianN2 c` under `TauCeti.stdSymplecticForm`. -/
theorem hamiltonianVectorField_cmHamiltonianN2 (c : CMNormalFormCoeffs) (z : PhaseSpace2) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
        (cmHamiltonianN2 c) z =
      (!₂[c.Ωy + 2 * c.α * z.2 0 + c.σ * z.2 1 + 3 * c.α₁ * z.2 0 ^ 2 +
            2 * c.σ₁ * z.2 0 * z.2 1 + c.σ₂ * z.2 1 ^ 2 +
            2 * (c.τ * z.2 1 + 2 * c.τ₁ * z.2 0 * z.2 1 + c.τ₂ * z.2 1 ^ 2) *
              Real.cos (2 * z.1 0 - 2 * z.1 1),
          c.Ωz + 2 * c.β * z.2 1 + c.σ * z.2 0 + 3 * c.β₁ * z.2 1 ^ 2 +
            c.σ₁ * z.2 0 ^ 2 + 2 * c.σ₂ * z.2 0 * z.2 1 +
            2 * (c.τ * z.2 0 + c.τ₁ * z.2 0 ^ 2 + 2 * c.τ₂ * z.2 0 * z.2 1) *
              Real.cos (2 * z.1 0 - 2 * z.1 1)],
       !₂[4 * (c.τ * z.2 0 * z.2 1 + c.τ₁ * z.2 0 ^ 2 * z.2 1 + c.τ₂ * z.2 0 * z.2 1 ^ 2) *
            Real.sin (2 * z.1 0 - 2 * z.1 1),
          -4 * (c.τ * z.2 0 * z.2 1 + c.τ₁ * z.2 0 ^ 2 * z.2 1 + c.τ₂ * z.2 0 * z.2 1 ^ 2) *
            Real.sin (2 * z.1 0 - 2 * z.1 1)]) := by
  rw [TauCeti.stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_cmHamiltonianN2 c z)]
  ext i <;> fin_cases i <;>
    simp only [PiLp.neg_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> ring

/-- Additional formal integral of motion `ℰ = J_y + J_z` (`E_HALO_v15_C.tex`, lines 696, 755–756)
arising from the `θ_y - θ_z` combination-angle invariance of `K^{(CM)}`. -/
def totalAction (z : PhaseSpace2) : ℝ := z.2 0 + z.2 1

theorem totalAction_def : totalAction = fun z : PhaseSpace2 ↦ z.2 0 + z.2 1 := by rfl

@[simp]
theorem totalAction_apply (z : PhaseSpace2) : totalAction z = z.2 0 + z.2 1 := by rfl

/-- Fréchet derivative of `totalAction` on `PhaseSpace2`. -/
theorem hasFDerivAt_totalAction (z : PhaseSpace2) :
    HasFDerivAt totalAction ((innerSL ℝ (0 : EuclideanSpace ℝ (Fin 2))).coprod
      (innerSL ℝ !₂[(1 : ℝ), 1])) z := by
  have hsum := (hasFDerivAt_snd_coord 0 z).add (hasFDerivAt_snd_coord 1 z)
  have hpj (i : Fin 2) (v : EuclideanSpace ℝ (Fin 2)) :
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i) v = v i := rfl
  refine (hsum.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨dθ, dJ⟩
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coprod_apply,
    ContinuousLinearMap.coe_snd', innerSL_apply_apply, v2_inner, PiLp.zero_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, hpj]
  ring

/-- Vanishing Poisson brackets `{ℰ, K^{(CM)}_{N=1}} = 0` and `{ℰ, K^{(CM)}_{N=2}} = 0`. -/
theorem poissonBracket_totalAction_cmHamiltonian (c : CMNormalFormCoeffs) (z : PhaseSpace2) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
        totalAction (cmHamiltonianN1 c) z = 0 ∧
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).poissonBracket
        totalAction (cmHamiltonianN2 c) z = 0 := by
  refine ⟨?_, ?_⟩
  · rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv, (hasFDerivAt_totalAction z).fderiv,
      hamiltonianVectorField_cmHamiltonianN1]
    simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, v2_inner, PiLp.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv, (hasFDerivAt_totalAction z).fderiv,
      hamiltonianVectorField_cmHamiltonianN2]
    simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, v2_inner, PiLp.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-- Conservation of `totalAction` (`ℰ = J_y + J_z`) along any integral curve of `cmHamiltonianN1`
on a preconnected set `s`. -/
theorem totalAction_eq_const_of_cmHamiltonianN1 {c : CMNormalFormCoeffs} {γ : ℝ → PhaseSpace2}
    {s : Set ℝ} (hs : IsPreconnected s)
    (hγ : ∀ f ∈ s, HasDerivWithinAt γ
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
        (cmHamiltonianN1 c) (γ f)) s f)
    {f₀ f : ℝ} (hf₀ : f₀ ∈ s) (hf : f ∈ s) :
    totalAction (γ f) = totalAction (γ f₀) := by
  have hd (u : ℝ) (hu : u ∈ s) : HasDerivWithinAt (totalAction ∘ γ) 0 s u := by
    refine ((hasFDerivAt_totalAction (γ u)).comp_hasDerivWithinAt u (hγ u hu)).congr_deriv ?_
    rw [hamiltonianVectorField_cmHamiltonianN1]
    simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, v2_inner, PiLp.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := totalAction ∘ γ)
    (f' := fun _ ↦ 0) (C := 0) (fun u hu ↦ hd u hu) (fun _ _ ↦ norm_zero.le)
    (isPreconnected_iff_ordConnected.1 hs).convex hf₀ hf
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa only [Function.comp_apply, zero_mul] using h))

/-- Conservation of `totalAction` (`ℰ = J_y + J_z`) along any integral curve of `cmHamiltonianN2`
on a preconnected set `s`. -/
theorem totalAction_eq_const_of_cmHamiltonianN2 {c : CMNormalFormCoeffs} {γ : ℝ → PhaseSpace2}
    {s : Set ℝ} (hs : IsPreconnected s)
    (hγ : ∀ f ∈ s, HasDerivWithinAt γ
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
        (cmHamiltonianN2 c) (γ f)) s f)
    {f₀ f : ℝ} (hf₀ : f₀ ∈ s) (hf : f ∈ s) :
    totalAction (γ f) = totalAction (γ f₀) := by
  have hd (u : ℝ) (hu : u ∈ s) : HasDerivWithinAt (totalAction ∘ γ) 0 s u := by
    refine ((hasFDerivAt_totalAction (γ u)).comp_hasDerivWithinAt u (hγ u hu)).congr_deriv ?_
    rw [hamiltonianVectorField_cmHamiltonianN2]
    simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, v2_inner, PiLp.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := totalAction ∘ γ)
    (f' := fun _ ↦ 0) (C := 0) (fun u hu ↦ hd u hu) (fun _ _ ↦ norm_zero.le)
    (isPreconnected_iff_ordConnected.1 hs).convex hf₀ hf
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa only [Function.comp_apply, zero_mul] using h))

/-- Nonlinear planar Lyapunov normal-mode frequency `κ_y = Ω_y + 2 α J_y + 3 α₁ J_y²`
(`\label{ffry}`, line 877). -/
def kappaY (c : CMNormalFormCoeffs) (Jy : ℝ) : ℝ :=
  c.Ωy + 2 * c.α * Jy + 3 * c.α₁ * Jy ^ 2

theorem kappaY_def (c : CMNormalFormCoeffs) :
    kappaY c = fun Jy ↦ c.Ωy + 2 * c.α * Jy + 3 * c.α₁ * Jy ^ 2 := by rfl

@[simp]
theorem kappaY_apply (c : CMNormalFormCoeffs) (Jy : ℝ) :
    kappaY c Jy = c.Ωy + 2 * c.α * Jy + 3 * c.α₁ * Jy ^ 2 := by rfl

/-- Nonlinear vertical Lyapunov normal-mode frequency `κ_z = Ω_z + 2 β J_z + 3 β₁ J_z²`
(`\label{ffrz}`, line 878). -/
def kappaZ (c : CMNormalFormCoeffs) (Jz : ℝ) : ℝ :=
  c.Ωz + 2 * c.β * Jz + 3 * c.β₁ * Jz ^ 2

theorem kappaZ_def (c : CMNormalFormCoeffs) :
    kappaZ c = fun Jz ↦ c.Ωz + 2 * c.β * Jz + 3 * c.β₁ * Jz ^ 2 := by rfl

@[simp]
theorem kappaZ_apply (c : CMNormalFormCoeffs) (Jz : ℝ) :
    kappaZ c Jz = c.Ωz + 2 * c.β * Jz + 3 * c.β₁ * Jz ^ 2 := by rfl

/-- On the planar Lyapunov manifold `J_z = 0`, the `N = 2` center-manifold Hamiltonian vector field
satisfies `J_y' = 0`, `J_z' = 0`, and `θ_y' = kappaY c J_y`. -/
theorem planarLyapunov_normalMode_cmHamiltonianN2 (c : CMNormalFormCoeffs) (θy θz Jy : ℝ) :
    let X := (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
      (cmHamiltonianN2 c) (!₂[θy, θz], !₂[Jy, 0])
    X.2 0 = 0 ∧ X.2 1 = 0 ∧ X.1 0 = kappaY c Jy := by
  dsimp only
  rw [hamiltonianVectorField_cmHamiltonianN2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, kappaY_apply]
  exact ⟨by ring, by ring, by ring⟩

/-- On the vertical Lyapunov manifold `J_y = 0`, the `N = 2` center-manifold Hamiltonian vector
field satisfies `J_y' = 0`, `J_z' = 0`, and `θ_z' = kappaZ c J_z`. -/
theorem verticalLyapunov_normalMode_cmHamiltonianN2 (c : CMNormalFormCoeffs) (θy θz Jz : ℝ) :
    let X := (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
      (cmHamiltonianN2 c) (!₂[θy, θz], !₂[0, Jz])
    X.2 0 = 0 ∧ X.2 1 = 0 ∧ X.1 1 = kappaZ c Jz := by
  dsimp only
  rw [hamiltonianVectorField_cmHamiltonianN2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, kappaZ_apply]
  exact ⟨by ring, by ring, by ring⟩

/-! ### 3. Symplectic coordinate transformation `\label{ER}` & reduced Hamiltonian `\label{KTR}` -/

/-- Canonical linear equivalence `erLinearEquiv : PhaseSpace2 ≃ₗ[ℝ] PhaseSpace2` implementing
`\label{ER}`, mapping `((θ_y, θ_z), (J_y, J_z))` to `((ν, ψ), (ℰ, ℛ)) = ((θ_z, θ_y - θ_z),
(J_y + J_z, J_y))` with inverse `((ν + ψ, ν), (ℛ, ℰ - ℛ))`. -/
noncomputable def erLinearEquiv : PhaseSpace2 ≃ₗ[ℝ] PhaseSpace2 where
  toFun z := (!₂[z.1 1, z.1 0 - z.1 1], !₂[z.2 0 + z.2 1, z.2 0])
  map_add' x y := by
    ext i <;> fin_cases i <;>
      simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  map_smul' r x := by
    ext i <;> fin_cases i <;>
      simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
        Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  invFun w := (!₂[w.1 0 + w.1 1, w.1 0], !₂[w.2 1, w.2 0 - w.2 1])
  left_inv z := by
    ext i <;> fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  right_inv w := by
    ext i <;> fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

@[simp]
theorem erLinearEquiv_apply (z : PhaseSpace2) :
    erLinearEquiv z = (!₂[z.1 1, z.1 0 - z.1 1], !₂[z.2 0 + z.2 1, z.2 0]) := by rfl

@[simp]
theorem erLinearEquiv_symm_apply (w : PhaseSpace2) :
    erLinearEquiv.symm w = (!₂[w.1 0 + w.1 1, w.1 0], !₂[w.2 1, w.2 0 - w.2 1]) := by rfl

/-- The coordinate transformation `\label{ER}` (`erLinearEquiv`) is an exact symplectomorphism of
`TauCeti.stdSymplecticForm` (`dℰ ∧ dν + dℛ ∧ dψ = dJ_y ∧ dθ_y + dJ_z ∧ dθ_z`). -/
theorem erLinearEquiv_isSymplectomorphism :
    TauCeti.SymplecticForm.IsSymplectomorphism
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2)))
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2)))
      erLinearEquiv := by
  rw [TauCeti.SymplecticForm.isSymplectomorphism_iff]
  intro u v
  simp only [TauCeti.stdSymplecticForm_apply, erLinearEquiv_apply, v2_inner, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- Transformed coefficient `a = α + β - σ` of `ℛ²` in `\label{KTR}` (line 779). -/
def ktrA (c : CMNormalFormCoeffs) : ℝ := c.α + c.β - c.σ

theorem ktrA_def : ktrA = fun c : CMNormalFormCoeffs ↦ c.α + c.β - c.σ := by rfl

@[simp]
theorem ktrA_apply (c : CMNormalFormCoeffs) : ktrA c = c.α + c.β - c.σ := by rfl

/-- Transformed coefficient `b = β` of `ℰ²` in `\label{KTR}` (line 780). -/
def ktrB (c : CMNormalFormCoeffs) : ℝ := c.β

theorem ktrB_def : ktrB = fun c : CMNormalFormCoeffs ↦ c.β := by rfl

@[simp]
theorem ktrB_apply (c : CMNormalFormCoeffs) : ktrB c = c.β := by rfl

/-- Transformed coefficient `c = σ - 2β` of `ℰ ℛ` in `\label{KTR}` (line 781). -/
def ktrC (c : CMNormalFormCoeffs) : ℝ := c.σ - 2 * c.β

theorem ktrC_def : ktrC = fun c : CMNormalFormCoeffs ↦ c.σ - 2 * c.β := by rfl

@[simp]
theorem ktrC_apply (c : CMNormalFormCoeffs) : ktrC c = c.σ - 2 * c.β := by rfl

/-- Transformed coefficient `d = -2τ` of `(ℛ² - ℰ ℛ) cos(2ψ)` in `\label{KTR}` (line 782). -/
def ktrD (c : CMNormalFormCoeffs) : ℝ := -(2 * c.τ)

theorem ktrD_def : ktrD = fun c : CMNormalFormCoeffs ↦ -(2 * c.τ) := by rfl

@[simp]
theorem ktrD_apply (c : CMNormalFormCoeffs) : ktrD c = -(2 * c.τ) := by rfl

/-- Synchronous-resonance frequency detuning `δ = Ω_y - Ω_z` on the center manifold. -/
def cmDetuning (c : CMNormalFormCoeffs) : ℝ := c.Ωy - c.Ωz

theorem cmDetuning_def : cmDetuning = fun c : CMNormalFormCoeffs ↦ c.Ωy - c.Ωz := by rfl

@[simp]
theorem cmDetuning_apply (c : CMNormalFormCoeffs) : cmDetuning c = c.Ωy - c.Ωz := by rfl

/-- At zero eccentricity (`Ω_y = ω_y(c₂)`, `Ω_z = ω_z(c₂)` with `1 < c₂`, line 669), `cmDetuning`
coincides with `detuning c₂` and is strictly positive. -/
theorem cmDetuning_pos_of_zero_ecc {c : CMNormalFormCoeffs} {c₂ : ℝ} (hc₂ : 1 < c₂)
    (hΩy : c.Ωy = omegaY c₂) (hΩz : c.Ωz = omegaZ c₂) :
    cmDetuning c = detuning c₂ ∧ 0 < cmDetuning c := by
  have heq : cmDetuning c = detuning c₂ := by simp only [cmDetuning_apply, detuning_apply, hΩy, hΩz]
  exact ⟨heq, heq.symm ▸ detuning_pos_of_one_lt hc₂⟩

/-- Transformed 2-DOF Hamiltonian `K^{(tr)}((ν, ψ), (ℰ, ℛ))` (`\label{KTR}`, lines 774–775), in
which the angle `ν` is cyclic and `ℰ` is a conserved parameter. -/
noncomputable def ktrHamiltonian (c : CMNormalFormCoeffs) (w : PhaseSpace2) : ℝ :=
  c.Ωz * w.2 0 + cmDetuning c * w.2 1 + ktrA c * w.2 1 ^ 2 + ktrB c * w.2 0 ^ 2 +
    ktrC c * w.2 0 * w.2 1 + ktrD c * (w.2 1 ^ 2 - w.2 0 * w.2 1) * Real.cos (2 * w.1 1)

theorem ktrHamiltonian_def (c : CMNormalFormCoeffs) :
    ktrHamiltonian c = fun w : PhaseSpace2 ↦
      c.Ωz * w.2 0 + cmDetuning c * w.2 1 + ktrA c * w.2 1 ^ 2 + ktrB c * w.2 0 ^ 2 +
        ktrC c * w.2 0 * w.2 1 + ktrD c * (w.2 1 ^ 2 - w.2 0 * w.2 1) *
          Real.cos (2 * w.1 1) := by rfl

theorem ktrHamiltonian_eq (c : CMNormalFormCoeffs) (w : PhaseSpace2) :
    ktrHamiltonian c w =
      c.Ωz * w.2 0 + cmDetuning c * w.2 1 + ktrA c * w.2 1 ^ 2 + ktrB c * w.2 0 ^ 2 +
        ktrC c * w.2 0 * w.2 1 + ktrD c * (w.2 1 ^ 2 - w.2 0 * w.2 1) *
          Real.cos (2 * w.1 1) := by rfl

@[simp]
theorem ktrHamiltonian_apply (c : CMNormalFormCoeffs) (w : PhaseSpace2) :
    ktrHamiltonian c w =
      c.Ωz * w.2 0 + (c.Ωy - c.Ωz) * w.2 1 + (c.α + c.β - c.σ) * w.2 1 ^ 2 + c.β * w.2 0 ^ 2 +
        (c.σ - 2 * c.β) * w.2 0 * w.2 1 -
        2 * c.τ * (w.2 1 ^ 2 - w.2 0 * w.2 1) * Real.cos (2 * w.1 1) := by
  simp only [ktrHamiltonian_eq, cmDetuning_apply, ktrA_apply, ktrB_apply, ktrC_apply, ktrD_apply]
  ring

/-- Exact coordinate-transformation identity `K^{(CM)}_{N=1}(z) = K^{(tr)}(erLinearEquiv z)`
connecting `\label{nfcm22}` and `\label{KTR}` via `\label{ER}`. -/
theorem cmHamiltonianN1_eq_ktrHamiltonian_comp (c : CMNormalFormCoeffs) (z : PhaseSpace2) :
    cmHamiltonianN1 c z = ktrHamiltonian c (erLinearEquiv z) := by
  simp only [cmHamiltonianN1_apply, ktrHamiltonian_apply, erLinearEquiv_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Phase-space Fréchet derivative of `ktrHamiltonian c` at `w = ((ν, ψ), (ℰ, ℛ))`. -/
theorem hasFDerivAt_ktrHamiltonian (c : CMNormalFormCoeffs) (w : PhaseSpace2) :
    HasFDerivAt (ktrHamiltonian c)
      ((innerSL ℝ
          !₂[(0 : ℝ), -2 * ktrD c * w.2 1 * (w.2 1 - w.2 0) * Real.sin (2 * w.1 1)]).coprod
        (innerSL ℝ
          !₂[c.Ωz + 2 * ktrB c * w.2 0 + ktrC c * w.2 1 - ktrD c * w.2 1 * Real.cos (2 * w.1 1),
             cmDetuning c + 2 * ktrA c * w.2 1 + ktrC c * w.2 0 +
              ktrD c * (2 * w.2 1 - w.2 0) * Real.cos (2 * w.1 1)])) w := by
  have hψ := hasFDerivAt_fst_coord 1 w
  have hE := hasFDerivAt_snd_coord 0 w
  have hR := hasFDerivAt_snd_coord 1 w
  have hcos := (Real.hasDerivAt_cos (2 * w.1 1)).comp_hasFDerivAt w (hψ.const_mul (2 : ℝ))
  have hsec := ((((hE.const_mul c.Ωz).add (hR.const_mul (cmDetuning c))).add
    ((hR.pow 2).const_mul (ktrA c))).add ((hE.pow 2).const_mul (ktrB c))).add
    ((hE.mul hR).const_mul (ktrC c))
  have hres := (((hR.pow 2).sub (hE.mul hR)).const_mul (ktrD c)).mul hcos
  have hpj (i : Fin 2) (v : EuclideanSpace ℝ (Fin 2)) :
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i) v = v i := rfl
  refine ((hsec.add hres).congr_of_eventuallyEq
      (.of_forall fun u ↦ by
        rw [ktrHamiltonian_eq]
        simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Function.comp_apply]
        ring)).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨dθ, dJ⟩
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coprod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Pi.sub_apply, Pi.mul_apply, Function.comp_apply, innerSL_apply_apply, v2_inner,
    Matrix.cons_val_zero, Matrix.cons_val_one, hpj, smul_eq_mul]
  ring

/-- Hamilton's equations for `ktrHamiltonian c` (`E_HALO_v15_C.tex`, lines 786–790):
`ν' = Ω_z + 2bℰ + cℛ - dℛ cos(2ψ)`, `ψ' = δ + 2aℛ + cℰ + d(2ℛ - ℰ) cos(2ψ)`, `ℰ' = 0`, and
`ℛ' = 2dℛ(ℛ - ℰ) sin(2ψ)`. -/
theorem hamiltonianVectorField_ktrHamiltonian (c : CMNormalFormCoeffs) (w : PhaseSpace2) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
        (ktrHamiltonian c) w =
      (!₂[c.Ωz + 2 * ktrB c * w.2 0 + ktrC c * w.2 1 - ktrD c * w.2 1 * Real.cos (2 * w.1 1),
          cmDetuning c + 2 * ktrA c * w.2 1 + ktrC c * w.2 0 +
            ktrD c * (2 * w.2 1 - w.2 0) * Real.cos (2 * w.1 1)],
       !₂[(0 : ℝ), 2 * ktrD c * w.2 1 * (w.2 1 - w.2 0) * Real.sin (2 * w.1 1)]) := by
  rw [TauCeti.stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_ktrHamiltonian c w)]
  ext i <;> fin_cases i <;>
    simp only [PiLp.neg_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> ring

/-- Symplectic pushforward identity: `erLinearEquiv` intertwines the Hamiltonian vector fields of
`cmHamiltonianN1` and `ktrHamiltonian`. -/
theorem erLinearEquiv_hamiltonianVectorField_cmHamiltonianN1
    (c : CMNormalFormCoeffs) (z : PhaseSpace2) :
    erLinearEquiv
        ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
          (cmHamiltonianN1 c) z) =
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
        (ktrHamiltonian c) (erLinearEquiv z) := by
  rw [hamiltonianVectorField_cmHamiltonianN1, hamiltonianVectorField_ktrHamiltonian]
  have h2sub : 2 * z.1 0 - 2 * z.1 1 = 2 * (z.1 0 - z.1 1) := by ring
  ext i <;> fin_cases i <;>
    simp only [erLinearEquiv_apply, ktrA_apply, ktrB_apply, ktrC_apply, ktrD_apply,
      cmDetuning_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      h2sub] <;> ring

/-! ### 4. Inclined & halo equilibria, bifurcation thresholds `\label{bif}`, and halo frequency -/

/-- At each of the four resonant equilibrium angles `ψ ∈ {0, π, π/2, -π/2}`, `sin(2ψ) = 0` and
hence `ℛ' = 0` (`E_HALO_v15_C.tex`, lines 791–795). -/
theorem ktr_actionR_deriv_eq_zero_of_equilibrium_angle (c : CMNormalFormCoeffs) (ν ψ ℰ ℛ : ℝ)
    (hψ : ψ = 0 ∨ ψ = Real.pi ∨ ψ = Real.pi / 2 ∨ ψ = -Real.pi / 2) :
    Real.sin (2 * ψ) = 0 ∧
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
          (ktrHamiltonian c) (!₂[ν, ψ], !₂[ℰ, ℛ])).2 1 = 0 := by
  have hsin : Real.sin (2 * ψ) = 0 := by
    rcases hψ with rfl | rfl | rfl | rfl
    · rw [mul_zero, Real.sin_zero]
    · exact Real.sin_two_pi
    · have h : 2 * (Real.pi / 2) = Real.pi := by ring
      rw [h, Real.sin_pi]
    · have h : 2 * (-Real.pi / 2) = -Real.pi := by ring
      rw [h, Real.sin_neg, Real.sin_pi, neg_zero]
  refine ⟨hsin, ?_⟩
  rw [hamiltonianVectorField_ktrHamiltonian]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hsin, mul_zero]

/-- For northern (`ψ = π/2`) and southern (`ψ = -π/2`) loop/halo orbits, `cos(2ψ) = -1` and
`sin(2ψ) = 0`. -/
theorem cos_two_mul_eq_neg_one_of_halo_angle {ψ : ℝ}
    (hψ : ψ = Real.pi / 2 ∨ ψ = -Real.pi / 2) :
    Real.cos (2 * ψ) = -1 ∧ Real.sin (2 * ψ) = 0 := by
  rcases hψ with rfl | rfl
  · have h : 2 * (Real.pi / 2) = Real.pi := by ring
    rw [h, Real.cos_pi, Real.sin_pi]
    exact ⟨rfl, rfl⟩
  · have h : 2 * (-Real.pi / 2) = -Real.pi := by ring
    rw [h, Real.cos_neg, Real.cos_pi, Real.sin_neg, Real.sin_pi, neg_zero]
    exact ⟨rfl, rfl⟩

/-- For inclined resonant orbits (`ψ = 0` or `ψ = π`), `cos(2ψ) = 1` and `sin(2ψ) = 0`. -/
theorem cos_two_mul_eq_one_of_inclined_angle {ψ : ℝ} (hψ : ψ = 0 ∨ ψ = Real.pi) :
    Real.cos (2 * ψ) = 1 ∧ Real.sin (2 * ψ) = 0 := by
  rcases hψ with rfl | rfl
  · rw [mul_zero]
    exact ⟨Real.cos_zero, Real.sin_zero⟩
  · exact ⟨Real.cos_two_pi, Real.sin_two_pi⟩

/-- Halo (`loop`) relative equilibrium action `ℛ_{eq}(ℰ)` solving `ψ' = 0` at `cos(2ψ) = -1`. -/
noncomputable def haloReq (c : CMNormalFormCoeffs) (ℰ : ℝ) : ℝ :=
  ((2 * c.β - c.σ + 2 * c.τ) * ℰ - cmDetuning c) / (2 * (c.α + c.β - c.σ + 2 * c.τ))

theorem haloReq_def (c : CMNormalFormCoeffs) :
    haloReq c = fun ℰ ↦
      ((2 * c.β - c.σ + 2 * c.τ) * ℰ - cmDetuning c) /
        (2 * (c.α + c.β - c.σ + 2 * c.τ)) := by rfl

@[simp]
theorem haloReq_apply (c : CMNormalFormCoeffs) (ℰ : ℝ) :
    haloReq c ℰ =
      ((2 * c.β - c.σ + 2 * c.τ) * ℰ - (c.Ωy - c.Ωz)) /
        (2 * (c.α + c.β - c.σ + 2 * c.τ)) := by rfl

/-- At `cos(2ψ) = -1` (halo family), `ψ' = 0` if and only if
`2 (a - d) ℛ + (c + d) ℰ + δ = 0`. -/
theorem halo_psi_deriv_eq_zero_iff (c : CMNormalFormCoeffs) (ν ℰ ℛ : ℝ) {ψ : ℝ}
    (hcos : Real.cos (2 * ψ) = -1) :
    ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
        (ktrHamiltonian c) (!₂[ν, ψ], !₂[ℰ, ℛ])).1 1 = 0 ↔
      2 * (ktrA c - ktrD c) * ℛ + (ktrC c + ktrD c) * ℰ + cmDetuning c = 0 := by
  rw [hamiltonianVectorField_ktrHamiltonian]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hcos]
  constructor <;> intro h <;> linarith

/-- When `α + β - σ + 2τ ≠ 0` and `cos(2ψ) = -1`, `ψ' = 0` holds if and only if
`ℛ = haloReq c ℰ`. -/
theorem halo_psi_deriv_eq_zero_iff_eq_haloReq (c : CMNormalFormCoeffs) (ν ℰ ℛ : ℝ) {ψ : ℝ}
    (hcos : Real.cos (2 * ψ) = -1) (hden : c.α + c.β - c.σ + 2 * c.τ ≠ 0) :
    ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
        (ktrHamiltonian c) (!₂[ν, ψ], !₂[ℰ, ℛ])).1 1 = 0 ↔
      ℛ = haloReq c ℰ := by
  rw [halo_psi_deriv_eq_zero_iff c ν ℰ ℛ hcos]
  simp only [ktrA_apply, ktrC_apply, ktrD_apply, cmDetuning_apply, haloReq_apply]
  rw [eq_div_iff (mul_ne_zero two_ne_zero hden)]
  constructor <;> intro h <;> linarith

/-- Difference `haloReq c ℰ - ℰ` factored in terms of `(σ - 2(α + τ)) ℰ - δ`, governing the upper
physical admissibility constraint `haloReq c ℰ ≤ ℰ` (`line 798`). -/
theorem haloReq_sub_self (c : CMNormalFormCoeffs) (ℰ : ℝ)
    (hden : c.α + c.β - c.σ + 2 * c.τ ≠ 0) :
    haloReq c ℰ - ℰ =
      ((c.σ - 2 * (c.α + c.τ)) * ℰ - cmDetuning c) / (2 * (c.α + c.β - c.σ + 2 * c.τ)) := by
  have h2den : 2 * (c.α + c.β - c.σ + 2 * c.τ) ≠ 0 := mul_ne_zero two_ne_zero hden
  simp only [haloReq_apply, cmDetuning_apply]
  field_simp [h2den]
  ring

/-- Critical total action `ℰ₁ = δ / (σ - 2(α + τ))` at which the halo family bifurcates from the
planar Lyapunov normal mode `ℛ = ℰ` (`J_z = 0`). -/
noncomputable def haloBifurcationActionPlanar (c : CMNormalFormCoeffs) : ℝ :=
  cmDetuning c / (c.σ - 2 * (c.α + c.τ))

theorem haloBifurcationActionPlanar_def :
    haloBifurcationActionPlanar = fun c : CMNormalFormCoeffs ↦
      cmDetuning c / (c.σ - 2 * (c.α + c.τ)) := by rfl

@[simp]
theorem haloBifurcationActionPlanar_apply (c : CMNormalFormCoeffs) :
    haloBifurcationActionPlanar c = (c.Ωy - c.Ωz) / (c.σ - 2 * (c.α + c.τ)) := by rfl

/-- First-order bifurcation energy threshold `E₁ = Ω_z δ / (σ - 2(α + τ))` (`\label{bif}`,
lines 823–828) for halo-orbit bifurcation from the planar Lyapunov mode. -/
noncomputable def haloBifurcationEnergyPlanar (c : CMNormalFormCoeffs) : ℝ :=
  c.Ωz * cmDetuning c / (c.σ - 2 * (c.α + c.τ))

theorem haloBifurcationEnergyPlanar_def :
    haloBifurcationEnergyPlanar = fun c : CMNormalFormCoeffs ↦
      c.Ωz * cmDetuning c / (c.σ - 2 * (c.α + c.τ)) := by rfl

@[simp]
theorem haloBifurcationEnergyPlanar_apply (c : CMNormalFormCoeffs) :
    haloBifurcationEnergyPlanar c = c.Ωz * (c.Ωy - c.Ωz) / (c.σ - 2 * (c.α + c.τ)) := by rfl

/-- On the planar Lyapunov manifold `ℛ = ℰ` (`J_z = 0`) at `cos(2ψ) = -1`, `ψ' = 0` holds if and
only if `(σ - 2(α + τ)) ℰ = δ` (and hence `ℰ = haloBifurcationActionPlanar c` when
`σ - 2(α + τ) ≠ 0`). -/
theorem halo_planar_bifurcation_iff (c : CMNormalFormCoeffs) (ν ℰ : ℝ) {ψ : ℝ}
    (hcos : Real.cos (2 * ψ) = -1) :
    ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
        (ktrHamiltonian c) (!₂[ν, ψ], !₂[ℰ, ℰ])).1 1 = 0 ↔
      (c.σ - 2 * (c.α + c.τ)) * ℰ = cmDetuning c := by
  rw [halo_psi_deriv_eq_zero_iff c ν ℰ ℰ hcos]
  simp only [ktrA_apply, ktrC_apply, ktrD_apply, cmDetuning_apply]
  constructor <;> intro h <;> linarith

/-- Boundary coincidence `haloReq c ℰ = ℰ` holds if and only if
`ℰ = haloBifurcationActionPlanar c`. -/
theorem haloReq_eq_self_iff (c : CMNormalFormCoeffs) (ℰ : ℝ)
    (hden : c.α + c.β - c.σ + 2 * c.τ ≠ 0) (hbif : c.σ - 2 * (c.α + c.τ) ≠ 0) :
    haloReq c ℰ = ℰ ↔ ℰ = haloBifurcationActionPlanar c := by
  rw [← sub_eq_zero, haloReq_sub_self c ℰ hden]
  simp only [div_eq_zero_iff, mul_ne_zero two_ne_zero hden, or_false, sub_eq_zero,
    haloBifurcationActionPlanar_apply, eq_div_iff hbif, cmDetuning_apply]
  constructor <;> intro h <;> linarith

/-- Relation `E₁ = Ω_z ℰ₁` (`line 823`) and exact `O(δ²)` remainder of `cmHamiltonianN1` on the
planar Lyapunov mode at `ℰ = haloBifurcationActionPlanar c` (`\label{bif}`, lines 819–829). -/
theorem haloBifurcationEnergyPlanar_expansion (c : CMNormalFormCoeffs) (θy θz : ℝ) :
    haloBifurcationEnergyPlanar c = c.Ωz * haloBifurcationActionPlanar c ∧
      cmHamiltonianN1 c (!₂[θy, θz], !₂[haloBifurcationActionPlanar c, 0]) =
        haloBifurcationEnergyPlanar c +
          cmDetuning c * haloBifurcationActionPlanar c +
          c.α * haloBifurcationActionPlanar c ^ 2 := by
  refine ⟨by simp only [haloBifurcationEnergyPlanar_apply, haloBifurcationActionPlanar_apply,
    mul_div_assoc], ?_⟩
  simp only [cmHamiltonianN1_apply, haloBifurcationEnergyPlanar_apply,
    haloBifurcationActionPlanar_apply, cmDetuning_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Critical total action `δ / (2(β + τ) - σ)` at which the halo family meets the vertical Lyapunov
normal mode `ℛ = 0` (`J_y = 0`). -/
noncomputable def haloBifurcationActionVertical (c : CMNormalFormCoeffs) : ℝ :=
  cmDetuning c / (2 * (c.β + c.τ) - c.σ)

theorem haloBifurcationActionVertical_def :
    haloBifurcationActionVertical = fun c : CMNormalFormCoeffs ↦
      cmDetuning c / (2 * (c.β + c.τ) - c.σ) := by rfl

@[simp]
theorem haloBifurcationActionVertical_apply (c : CMNormalFormCoeffs) :
    haloBifurcationActionVertical c = (c.Ωy - c.Ωz) / (2 * (c.β + c.τ) - c.σ) := by rfl

/-- First-order vertical halo bifurcation energy `Ω_z δ / (2(β + τ) - σ)`. -/
noncomputable def haloBifurcationEnergyVertical (c : CMNormalFormCoeffs) : ℝ :=
  c.Ωz * cmDetuning c / (2 * (c.β + c.τ) - c.σ)

theorem haloBifurcationEnergyVertical_def :
    haloBifurcationEnergyVertical = fun c : CMNormalFormCoeffs ↦
      c.Ωz * cmDetuning c / (2 * (c.β + c.τ) - c.σ) := by rfl

@[simp]
theorem haloBifurcationEnergyVertical_apply (c : CMNormalFormCoeffs) :
    haloBifurcationEnergyVertical c = c.Ωz * (c.Ωy - c.Ωz) / (2 * (c.β + c.τ) - c.σ) := by rfl

/-- Boundary coincidence `haloReq c ℰ = 0` (`J_y = 0`) holds if and only if
`ℰ = haloBifurcationActionVertical c`. -/
theorem haloReq_eq_zero_iff (c : CMNormalFormCoeffs) (ℰ : ℝ)
    (hden : c.α + c.β - c.σ + 2 * c.τ ≠ 0) (hbif : 2 * (c.β + c.τ) - c.σ ≠ 0) :
    haloReq c ℰ = 0 ↔ ℰ = haloBifurcationActionVertical c := by
  simp only [haloReq_apply, haloBifurcationActionVertical_apply,
    div_eq_zero_iff, mul_ne_zero two_ne_zero hden, or_false, eq_div_iff hbif]
  constructor <;> intro h <;> linarith

/-- Inclined-orbit (`ψ = 0` or `ψ = π`, `cos(2ψ) = 1`) relative equilibrium action `ℛ_{eq,incl}(ℰ)`
solving `ψ' = 0` (`E_HALO_v15_C.tex`, line 793). -/
noncomputable def inclinedReq (c : CMNormalFormCoeffs) (ℰ : ℝ) : ℝ :=
  ((2 * c.β - c.σ - 2 * c.τ) * ℰ - cmDetuning c) / (2 * (c.α + c.β - c.σ - 2 * c.τ))

theorem inclinedReq_def (c : CMNormalFormCoeffs) :
    inclinedReq c = fun ℰ ↦
      ((2 * c.β - c.σ - 2 * c.τ) * ℰ - cmDetuning c) /
        (2 * (c.α + c.β - c.σ - 2 * c.τ)) := by rfl

@[simp]
theorem inclinedReq_apply (c : CMNormalFormCoeffs) (ℰ : ℝ) :
    inclinedReq c ℰ =
      ((2 * c.β - c.σ - 2 * c.τ) * ℰ - (c.Ωy - c.Ωz)) /
        (2 * (c.α + c.β - c.σ - 2 * c.τ)) := by rfl

/-- Critical total action `δ / (σ - 2(α - τ))` for inclined-orbit bifurcation from the planar
Lyapunov mode `ℛ = ℰ` (`cos(2ψ) = 1`). -/
noncomputable def inclinedBifurcationActionPlanar (c : CMNormalFormCoeffs) : ℝ :=
  cmDetuning c / (c.σ - 2 * (c.α - c.τ))

theorem inclinedBifurcationActionPlanar_def :
    inclinedBifurcationActionPlanar = fun c : CMNormalFormCoeffs ↦
      cmDetuning c / (c.σ - 2 * (c.α - c.τ)) := by rfl

@[simp]
theorem inclinedBifurcationActionPlanar_apply (c : CMNormalFormCoeffs) :
    inclinedBifurcationActionPlanar c = (c.Ωy - c.Ωz) / (c.σ - 2 * (c.α - c.τ)) := by rfl

/-- First-order bifurcation energy `Ω_z δ / (σ - 2(α - τ))` for inclined-orbit bifurcation from the
planar Lyapunov mode `ℛ = ℰ` (`cos(2ψ) = 1`). -/
noncomputable def inclinedBifurcationEnergyPlanar (c : CMNormalFormCoeffs) : ℝ :=
  c.Ωz * cmDetuning c / (c.σ - 2 * (c.α - c.τ))

theorem inclinedBifurcationEnergyPlanar_def :
    inclinedBifurcationEnergyPlanar = fun c : CMNormalFormCoeffs ↦
      c.Ωz * cmDetuning c / (c.σ - 2 * (c.α - c.τ)) := by rfl

@[simp]
theorem inclinedBifurcationEnergyPlanar_apply (c : CMNormalFormCoeffs) :
    inclinedBifurcationEnergyPlanar c = c.Ωz * (c.Ωy - c.Ωz) / (c.σ - 2 * (c.α - c.τ)) := by rfl

/-- Critical total action `δ / (2(β - τ) - σ)` for inclined-orbit bifurcation from the vertical
Lyapunov mode `ℛ = 0` (`cos(2ψ) = 1`). -/
noncomputable def inclinedBifurcationActionVertical (c : CMNormalFormCoeffs) : ℝ :=
  cmDetuning c / (2 * (c.β - c.τ) - c.σ)

theorem inclinedBifurcationActionVertical_def :
    inclinedBifurcationActionVertical = fun c : CMNormalFormCoeffs ↦
      cmDetuning c / (2 * (c.β - c.τ) - c.σ) := by rfl

@[simp]
theorem inclinedBifurcationActionVertical_apply (c : CMNormalFormCoeffs) :
    inclinedBifurcationActionVertical c = (c.Ωy - c.Ωz) / (2 * (c.β - c.τ) - c.σ) := by rfl

/-- First-order bifurcation energy `Ω_z δ / (2(β - τ) - σ)` for inclined-orbit bifurcation from the
vertical Lyapunov mode `ℛ = 0` (`cos(2ψ) = 1`). -/
noncomputable def inclinedBifurcationEnergyVertical (c : CMNormalFormCoeffs) : ℝ :=
  c.Ωz * cmDetuning c / (2 * (c.β - c.τ) - c.σ)

theorem inclinedBifurcationEnergyVertical_def :
    inclinedBifurcationEnergyVertical = fun c : CMNormalFormCoeffs ↦
      c.Ωz * cmDetuning c / (2 * (c.β - c.τ) - c.σ) := by rfl

@[simp]
theorem inclinedBifurcationEnergyVertical_apply (c : CMNormalFormCoeffs) :
    inclinedBifurcationEnergyVertical c = c.Ωz * (c.Ωy - c.Ωz) / (2 * (c.β - c.τ) - c.σ) := by rfl

/-- Characterization of the inclined-orbit relative equilibrium `ψ' = 0` at `cos(2ψ) = 1` and its
planar (`ℛ = ℰ`) and vertical (`ℛ = 0`) normal-mode bifurcations. -/
theorem inclined_psi_deriv_and_planar_bifurcation (c : CMNormalFormCoeffs) (ν ℰ ℛ : ℝ) {ψ : ℝ}
    (hcos : Real.cos (2 * ψ) = 1) (hden : c.α + c.β - c.σ - 2 * c.τ ≠ 0) :
    (((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
          (ktrHamiltonian c) (!₂[ν, ψ], !₂[ℰ, ℛ])).1 1 = 0 ↔
        ℛ = inclinedReq c ℰ) ∧
      (c.σ - 2 * (c.α - c.τ) ≠ 0 →
        (inclinedReq c ℰ = ℰ ↔ ℰ = inclinedBifurcationActionPlanar c)) ∧
      (2 * (c.β - c.τ) - c.σ ≠ 0 →
        (inclinedReq c ℰ = 0 ↔ ℰ = inclinedBifurcationActionVertical c)) := by
  have h2den : 2 * (c.α + c.β - c.σ - 2 * c.τ) ≠ 0 := mul_ne_zero two_ne_zero hden
  refine ⟨?_, fun hbif ↦ ?_, fun hv ↦ ?_⟩
  · rw [hamiltonianVectorField_ktrHamiltonian]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hcos, ktrA_apply, ktrC_apply,
      ktrD_apply, cmDetuning_apply, inclinedReq_apply, eq_div_iff h2den]
    constructor <;> intro h <;> linarith
  · simp only [inclinedReq_apply, inclinedBifurcationActionPlanar_apply, div_eq_iff h2den,
      eq_div_iff hbif]
    constructor <;> intro h <;> linarith
  · simp only [inclinedReq_apply, inclinedBifurcationActionVertical_apply, div_eq_zero_iff, h2den,
      or_false, eq_div_iff hv]
    constructor <;> intro h <;> linarith

/-! ### 5. Section 5.4 analytical halo formulas & CPS convention bridges (`lines 981–996`) -/

/-- Under `\label{ER}` (`ℰ = J_y + J_z`, `ℛ = J_y`), the halo actions `(J_{y,H}, J_{z,H})` at
`ℛ = haloReq c ℰ` equal `(haloReq c ℰ, ℰ - haloReq c ℰ)`. -/
theorem erLinearEquiv_symm_halo_actions (c : CMNormalFormCoeffs) (ν ψ ℰ : ℝ) :
    (erLinearEquiv.symm (!₂[ν, ψ], !₂[ℰ, haloReq c ℰ])).2 =
      !₂[haloReq c ℰ, ℰ - haloReq c ℰ] := by
  ext i
  fin_cases i <;>
    simp only [erLinearEquiv_symm_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one]

/-- Ceccaroni–Pucacco–Scalesse (`CPS`) action variable `R_{CPS} = J_y - J_z`. -/
def cpsActionR (Jy Jz : ℝ) : ℝ := Jy - Jz

theorem cpsActionR_def : cpsActionR = fun Jy Jz : ℝ ↦ Jy - Jz := by rfl

@[simp]
theorem cpsActionR_apply (Jy Jz : ℝ) : cpsActionR Jy Jz = Jy - Jz := by rfl

/-- Exact translation `R_{CPS} = 2 ℛ - ℰ` between `CPS` and `\label{ER}`, recovering line 983's
half-sum formulas `((ℰ + R_{CPS}) / 2, (ℰ - R_{CPS}) / 2) = (J_y, J_z)`. -/
theorem cpsActionR_bridge (Jy Jz : ℝ) :
    cpsActionR Jy Jz = 2 * Jy - (Jy + Jz) ∧
      ((Jy + Jz) + cpsActionR Jy Jz) / 2 = Jy ∧
      ((Jy + Jz) - cpsActionR Jy Jz) / 2 = Jz := by
  simp only [cpsActionR_apply]
  exact ⟨by ring, by ring, by ring⟩

/-- Discrepancy when Section 4's `ℛ = haloReq c ℰ` (`= J_{y,H}`) is substituted directly into line
983's `CPS` half-sum formula `(ℰ ± ℛ_{eq}) / 2`: for every non-planar halo orbit (`haloReq c ℰ ≠
ℰ`), `(ℰ + haloReq c ℰ) / 2 ≠ haloReq c ℰ` and `(ℰ - haloReq c ℰ) / 2 ≠ ℰ - haloReq c ℰ`. -/
theorem halo_action_line983_discrepancy (c : CMNormalFormCoeffs) {ℰ : ℝ}
    (hH : haloReq c ℰ ≠ ℰ) :
    (ℰ + haloReq c ℰ) / 2 ≠ haloReq c ℰ ∧
      (ℰ - haloReq c ℰ) / 2 ≠ ℰ - haloReq c ℰ :=
  ⟨fun h1 ↦ hH (by linarith), fun h2 ↦ hH (by linarith)⟩

/-- Exact unnormalized halo orbital frequency `Ω_H` (`ν'` along `ℛ = haloReq c ℰ, cos(2ψ) = -1`) in
terms of the Section 3–4 coefficients `(Ω_y, Ω_z, α, β, σ, τ)`. -/
noncomputable def haloFreqUnnormalized (c : CMNormalFormCoeffs) (ℰ : ℝ) : ℝ :=
  (2 * c.α * (c.Ωz + 2 * c.β * ℰ) + 2 * c.β * c.Ωy -
      (c.σ - 2 * c.τ) * (c.Ωy + c.Ωz + (c.σ - 2 * c.τ) * ℰ)) /
    (2 * (c.α + c.β - c.σ + 2 * c.τ))

theorem haloFreqUnnormalized_def (c : CMNormalFormCoeffs) :
    haloFreqUnnormalized c = fun ℰ ↦
      (2 * c.α * (c.Ωz + 2 * c.β * ℰ) + 2 * c.β * c.Ωy -
          (c.σ - 2 * c.τ) * (c.Ωy + c.Ωz + (c.σ - 2 * c.τ) * ℰ)) /
        (2 * (c.α + c.β - c.σ + 2 * c.τ)) := by rfl

@[simp]
theorem haloFreqUnnormalized_apply (c : CMNormalFormCoeffs) (ℰ : ℝ) :
    haloFreqUnnormalized c ℰ =
      (2 * c.α * (c.Ωz + 2 * c.β * ℰ) + 2 * c.β * c.Ωy -
          (c.σ - 2 * c.τ) * (c.Ωy + c.Ωz + (c.σ - 2 * c.τ) * ℰ)) /
        (2 * (c.α + c.β - c.σ + 2 * c.τ)) := by rfl

/-- Along the halo relative equilibrium `ℛ = haloReq c ℰ` with `ψ = ± π / 2`, the reduced
Hamiltonian vector field of `ktrHamiltonian` is purely `(haloFreqUnnormalized c ℰ, 0, 0, 0)`. -/
theorem hamiltonianVectorField_ktrHamiltonian_halo_nu (c : CMNormalFormCoeffs) (ν ℰ : ℝ) {ψ : ℝ}
    (hψ : ψ = Real.pi / 2 ∨ ψ = -Real.pi / 2) (hden : c.α + c.β - c.σ + 2 * c.τ ≠ 0) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
        (ktrHamiltonian c) (!₂[ν, ψ], !₂[ℰ, haloReq c ℰ]) =
      (!₂[haloFreqUnnormalized c ℰ, 0], !₂[(0 : ℝ), 0]) := by
  obtain ⟨hcos, hsin⟩ := cos_two_mul_eq_neg_one_of_halo_angle hψ
  have h2den : 2 * (c.α + c.β - c.σ + 2 * c.τ) ≠ 0 := mul_ne_zero two_ne_zero hden
  rw [hamiltonianVectorField_ktrHamiltonian]
  ext i <;> fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, hcos, ktrB_apply,
      ktrC_apply, ktrD_apply, haloReq_apply, haloFreqUnnormalized_apply]
    field_simp [h2den]
    ring
  · simp only [Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, hcos, ktrA_apply,
      ktrC_apply, ktrD_apply, cmDetuning_apply, haloReq_apply]
    field_simp [h2den]
    ring
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
  · simp only [Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, hsin, mul_zero]

/-- Envelope theorem along the halo branch: because `(∂K^{(tr)}/∂ℛ)|_{ℛ=haloReq c ℰ} = ψ' = 0` at
`cos(2ψ) = -1`, the total `ℰ`-derivative of `K^{(tr)}((ν, ψ), (ℰ, haloReq c ℰ))` equals the partial
derivative `ν' = haloFreqUnnormalized c ℰ`. -/
theorem hasDerivAt_ktrHamiltonian_halo_envelope (c : CMNormalFormCoeffs) (ν ℰ : ℝ) {ψ : ℝ}
    (hcos : Real.cos (2 * ψ) = -1) (hden : c.α + c.β - c.σ + 2 * c.τ ≠ 0) :
    HasDerivAt (fun u ↦ ktrHamiltonian c (!₂[ν, ψ], !₂[u, haloReq c u]))
      (haloFreqUnnormalized c ℰ) ℰ := by
  let toV2 : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap
  have hR_deriv : HasDerivAt (haloReq c)
      ((2 * c.β - c.σ + 2 * c.τ) / (2 * (c.α + c.β - c.σ + 2 * c.τ))) ℰ := by
    refine ((((hasDerivAt_id ℰ).const_mul (2 * c.β - c.σ + 2 * c.τ)).sub_const
      (c.Ωy - c.Ωz)).div_const (2 * (c.α + c.β - c.σ + 2 * c.τ))).congr_of_eventuallyEq
      (.of_forall fun u ↦ rfl) |>.congr_deriv (by ring)
  have hpi : HasDerivAt (fun u : ℝ ↦ ![u, haloReq c u])
      ![1, (2 * c.β - c.σ + 2 * c.τ) / (2 * (c.α + c.β - c.σ + 2 * c.τ))] ℰ := by
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    · exact hasDerivAt_id ℰ
    · exact hR_deriv
  have hcurve : HasDerivAt (fun u : ℝ ↦ ((!₂[ν, ψ], !₂[u, haloReq c u]) : PhaseSpace2))
      (0, !₂[1, (2 * c.β - c.σ + 2 * c.τ) / (2 * (c.α + c.β - c.σ + 2 * c.τ))]) ℰ :=
    (hasDerivAt_const ℰ (!₂[ν, ψ] : EuclideanSpace ℝ (Fin 2))).prodMk
      (toV2.hasFDerivAt.comp_hasDerivAt ℰ hpi)
  have hcomp := (hasFDerivAt_ktrHamiltonian c (!₂[ν, ψ], !₂[ℰ, haloReq c ℰ])).comp_hasDerivAt
    ℰ hcurve
  have h2den : 2 * (c.α + c.β - c.σ + 2 * c.τ) ≠ 0 := mul_ne_zero two_ne_zero hden
  refine hcomp.congr_deriv ?_
  simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, v2_inner, PiLp.zero_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, hcos, ktrA_apply, ktrB_apply, ktrC_apply,
    ktrD_apply, cmDetuning_apply, haloReq_apply, haloFreqUnnormalized_apply]
  field_simp [h2den]
  ring

/-- Explicit northern (`ψ = π/2`) and southern (`ψ = -π/2`) halo periodic integral curves of
`cmHamiltonianN1` (`E_HALO_v15_C.tex`, lines 994–995), together with physical-time derivative
rescaling via `hasDerivAt_comp_trueAnomaly`. -/
theorem hasDerivAt_haloOrbit_cmHamiltonianN1 (c : CMNormalFormCoeffs) (ν₀ ℰ : ℝ) {ψ : ℝ}
    (hψ : ψ = Real.pi / 2 ∨ ψ = -Real.pi / 2) (hden : c.α + c.β - c.σ + 2 * c.τ ≠ 0) :
    let γ : ℝ → PhaseSpace2 := fun f ↦
      (!₂[ν₀ + haloFreqUnnormalized c ℰ * f + ψ, ν₀ + haloFreqUnnormalized c ℰ * f],
       !₂[haloReq c ℰ, ℰ - haloReq c ℰ])
    (∀ f : ℝ, HasDerivAt γ
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
        (cmHamiltonianN1 c) (γ f)) f) ∧
    (∀ {fFn : ℝ → ℝ} {h e t : ℝ}, h ≠ 0 → 1 + e * Real.cos (fFn t) ≠ 0 →
      HasDerivAt fFn (h / orbitalRadius h e (fFn t) ^ 2) t →
      HasDerivAt (fun s ↦ γ (fFn s))
        (((1 + e * Real.cos (fFn t)) ^ 2 / h ^ 3) •
          (!₂[haloFreqUnnormalized c ℰ, haloFreqUnnormalized c ℰ], (0 : EuclideanSpace ℝ (Fin 2))))
        t) := by
  intro γ
  let toV2 : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap
  have hγ_deriv (f : ℝ) : HasDerivAt γ
      (!₂[haloFreqUnnormalized c ℰ, haloFreqUnnormalized c ℰ], 0) f := by
    have hlin : HasDerivAt (fun u : ℝ ↦ ν₀ + haloFreqUnnormalized c ℰ * u)
        (haloFreqUnnormalized c ℰ) f :=
      (((hasDerivAt_id f).const_mul (haloFreqUnnormalized c ℰ)).const_add ν₀).congr_of_eventuallyEq
        (.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
    have hpi : HasDerivAt
        (fun u : ℝ ↦ ![ν₀ + haloFreqUnnormalized c ℰ * u + ψ, ν₀ + haloFreqUnnormalized c ℰ * u])
        ![haloFreqUnnormalized c ℰ, haloFreqUnnormalized c ℰ] f := by
      rw [hasDerivAt_pi]
      intro i; fin_cases i
      · exact hlin.add_const ψ
      · exact hlin
    exact (toV2.hasFDerivAt.comp_hasDerivAt f hpi).prodMk
      (hasDerivAt_const f (!₂[haloReq c ℰ, ℰ - haloReq c ℰ] : EuclideanSpace ℝ (Fin 2)))
  refine ⟨fun f ↦ (hγ_deriv f).congr_deriv ?_,
    fun hh hc hf ↦ hasDerivAt_comp_trueAnomaly hh hc hf (hγ_deriv _)⟩
  have hsymm : γ f = erLinearEquiv.symm
      (!₂[ν₀ + haloFreqUnnormalized c ℰ * f, ψ], !₂[ℰ, haloReq c ℰ]) := by
    ext i <;> fin_cases i <;>
      simp only [γ, erLinearEquiv_symm_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one]
  have hinter := congrArg erLinearEquiv.symm
    (erLinearEquiv_hamiltonianVectorField_cmHamiltonianN1 c (γ f))
  rw [LinearEquiv.symm_apply_apply] at hinter
  rw [hinter, hsymm, LinearEquiv.apply_symm_apply,
    hamiltonianVectorField_ktrHamiltonian_halo_nu c _ ℰ hψ hden]
  ext i <;> fin_cases i <;>
    simp only [erLinearEquiv_symm_apply, PiLp.zero_apply, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, sub_zero]

/-- Verbatim `CPS`-normalized halo frequency expression printed on lines 987–991 of
`E_HALO_v15_C.tex`. -/
noncomputable def haloFreqCpsFormula (ωz α β σ τ δ ℰ : ℝ) : ℝ :=
  ωz * (2 * α * (1 + 2 * β * ℰ) + 2 * β * (1 + δ) -
      (σ - 2 * τ) * (2 + δ + (σ - 2 * τ) * ℰ)) /
    (2 * (α + β - σ + 2 * τ))

theorem haloFreqCpsFormula_def :
    haloFreqCpsFormula = fun ωz α β σ τ δ ℰ : ℝ ↦
      ωz * (2 * α * (1 + 2 * β * ℰ) + 2 * β * (1 + δ) -
          (σ - 2 * τ) * (2 + δ + (σ - 2 * τ) * ℰ)) /
        (2 * (α + β - σ + 2 * τ)) := by rfl

@[simp]
theorem haloFreqCpsFormula_apply (ωz α β σ τ δ ℰ : ℝ) :
    haloFreqCpsFormula ωz α β σ τ δ ℰ =
      ωz * (2 * α * (1 + 2 * β * ℰ) + 2 * β * (1 + δ) -
          (σ - 2 * τ) * (2 + δ + (σ - 2 * τ) * ℰ)) /
        (2 * (α + β - σ + 2 * τ)) := by rfl

/-- Exact scaling bridge between `haloFreqUnnormalized` and lines 987–991 (`haloFreqCpsFormula`):
under the `CPS` `Ω_z`-normalization `α' = α / Ω_z`, `β' = β / Ω_z`, `σ' = σ / Ω_z`, `τ' = τ / Ω_z`,
`δ' = (Ω_y - Ω_z) / Ω_z` (`Ω_z ≠ 0`), both formulas are identically equal. -/
theorem haloFreq_cps_bridge (c : CMNormalFormCoeffs) (ℰ : ℝ) (hΩz : c.Ωz ≠ 0) :
    haloFreqCpsFormula c.Ωz (c.α / c.Ωz) (c.β / c.Ωz) (c.σ / c.Ωz) (c.τ / c.Ωz)
        ((c.Ωy - c.Ωz) / c.Ωz) ℰ =
      haloFreqUnnormalized c ℰ := by
  simp only [haloFreqCpsFormula_apply, haloFreqUnnormalized_apply]
  by_cases hden : c.α + c.β - c.σ + 2 * c.τ = 0
  · have hden' : c.α / c.Ωz + c.β / c.Ωz - c.σ / c.Ωz + 2 * (c.τ / c.Ωz) = 0 := by
      have : c.α / c.Ωz + c.β / c.Ωz - c.σ / c.Ωz + 2 * (c.τ / c.Ωz) =
          (c.α + c.β - c.σ + 2 * c.τ) / c.Ωz := by ring
      rw [this, hden, zero_div]
    rw [hden, hden', mul_zero, div_zero, div_zero]
  · have hden' : 2 * (c.α / c.Ωz + c.β / c.Ωz - c.σ / c.Ωz + 2 * (c.τ / c.Ωz)) ≠ 0 := by
      have : 2 * (c.α / c.Ωz + c.β / c.Ωz - c.σ / c.Ωz + 2 * (c.τ / c.Ωz)) =
          2 * (c.α + c.β - c.σ + 2 * c.τ) / c.Ωz := by ring
      rw [this]
      exact div_ne_zero (mul_ne_zero two_ne_zero hden) hΩz
    have h2den : 2 * (c.α + c.β - c.σ + 2 * c.τ) ≠ 0 := mul_ne_zero two_ne_zero hden
    field_simp [hΩz, hden', h2den]
    ring

/-- Concrete physically admissible normal-form coefficient witness (`1 < Ω_z < Ω_y`, positive
bifurcation threshold `0 < ℰ₁ < 1`, and strictly interior 3D halo equilibrium `0 < ℛ_{eq}(1) < 1`)
exhibiting the Section 5.4 unnormalized `Ω_z ≠ 1` discrepancy. -/
noncomputable def exampleHaloCoeffs : CMNormalFormCoeffs where
  Ωy := 5 / 2
  Ωz := 2
  α := -1
  β := -1
  σ := 1
  τ := -1
  α₁ := 0
  β₁ := 0
  σ₁ := 0
  σ₂ := 0
  τ₁ := 0
  τ₂ := 0

theorem exampleHaloCoeffs_def :
    exampleHaloCoeffs = ⟨5 / 2, 2, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0⟩ := by rfl

/-- On `exampleHaloCoeffs` at `ℰ = 1` (`0 < ℰ₁ = 1/10 < 1` and `0 < ℛ_{eq} = 11/20 < 1`),
substituting unnormalized coefficients (`Ω_z = 2 ≠ 1`) directly into lines 987–991 yields `7 / 2`,
which differs from the true Hamiltonian frequency `ν' = haloFreqUnnormalized = 11 / 4`. -/
theorem haloFreq_line987_unnormalized_discrepancy :
    let c := exampleHaloCoeffs
    1 < c.Ωz ∧ c.Ωz < c.Ωy ∧
      0 < haloBifurcationActionPlanar c ∧ haloBifurcationActionPlanar c < 1 ∧
      0 < haloReq c 1 ∧ haloReq c 1 < 1 ∧
      haloFreqCpsFormula c.Ωz c.α c.β c.σ c.τ (cmDetuning c) 1 ≠ haloFreqUnnormalized c 1 := by
  dsimp only
  simp only [exampleHaloCoeffs_def, haloBifurcationActionPlanar_apply, haloReq_apply,
    haloFreqCpsFormula_apply, haloFreqUnnormalized_apply, cmDetuning_apply]
  norm_num

end Papers.arxiv_2510_21937
