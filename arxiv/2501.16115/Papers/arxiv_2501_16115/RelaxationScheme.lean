module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Anika Beckers and Niklas Kolbe,
"The Lax--Friedrichs method in one-dimensional hemodynamics", arXiv:2501.16115 (v1),
https://arxiv.org/abs/2501.16115 (DOI: 10.1080/10255842.2025.2532027). Original paper
copyright (c) 2025 Anika Beckers and Niklas Kolbe, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import PaperLib.NumericalAnalysis.FiniteVolume.SlopeLimiter
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Papers.arxiv_2501_16115.Model

import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Jin--Xin Relaxation, Lax--Friedrichs Limit, MUSCL Reconstruction, and Viscoelasticity

Formalization of the Jin--Xin relaxation system for one-dimensional blood flow, its unsplit IMEX
finite-volume discretization, the asymptotic zero-relaxation limit recovering the Lax--Friedrichs
method, characteristic MUSCL slope reconstruction, velocity-form relaxation (`α = 1`), and the
semi-implicit tridiagonal discretization of Voigt--Kelvin wall viscoelasticity.

## Main declarations

- **Balance law, Jacobian, eigenvalues & subcharacteristic speed**: `Hemodynamics.flowFlux`,
  `Hemodynamics.flowSource`, `Hemodynamics.IsBalanceLawSolution`, `Hemodynamics.flowJacobian`,
  `hasFDerivAt_flowFlux`, `fderiv_flowFlux_apply`, `Hemodynamics.waveSpeedDiscriminant`,
  `Hemodynamics.waveSpeedMinus`, `Hemodynamics.waveSpeedPlus`,
  `det_flowJacobian_sub_smul_one_eq_zero_iff`, `waveSpeedDiscriminant_pos`,
  `waveSpeedMinus_lt_waveSpeedPlus`, `Hemodynamics.IsSubcharacteristicSpeed`,
  `isSubcharacteristicSpeed_iff_bounds`.
- **Jin--Xin relaxation, unsplit IMEX step & asymptotic limit `ε → 0⁺`**:
  `Hemodynamics.IsRelaxationSolution`, `Hemodynamics.relaxCharPlus`,
  `Hemodynamics.relaxCharMinus`, `satisfiesCFLCondition_cflTimeStep_of_isSubcharacteristicSpeed`,
  `Hemodynamics.unsplitStepU`, `Hemodynamics.IsUnsplitStepV`, `Hemodynamics.unsplitStepV`,
  `isUnsplitStepV_unsplitStepU_iff`, `Hemodynamics.relaxationNumFlux`,
  `Hemodynamics.limitSchemeStep`, `unsplitStepU_eq_limitSchemeStep`,
  `tendsto_unsplitStepV_nhdsWithin_zero`, `relaxationNumFlux_flux_eq_laxFriedrichsFlux`,
  `limitSchemeStep_flux_eq_conservativeUpdate`, `limitSchemeStep_cflTimeStep_one`,
  `sum_Icc_limitSchemeStep_flowSource_fst`.
- **MUSCL characteristic reconstruction & accuracy**: `Hemodynamics.minmodPair`,
  `Hemodynamics.musclCharSlopePlus`, `Hemodynamics.musclCharSlopeMinus`,
  `Hemodynamics.musclCorrectionUpwind`, `Hemodynamics.musclCorrectionPrinted`,
  `relaxationNumFlux_add_musclCorrectionUpwind`,
  `relaxationNumFlux_add_musclCorrectionUpwind_affine`,
  `musclCorrectionUpwind_quadratic_stationary_zero_flux`,
  `musclCorrectionUpwind_flowFlux_quadratic_fst_eq_zero`,
  `musclCorrectionPrinted_flowFlux_quadratic_fst_eq`,
  `exists_physiological_musclCorrectionPrinted_firstOrder_error`.
- **Velocity-form relaxation & viscoelastic tridiagonal system**: `Hemodynamics.velocityFlux`,
  `Hemodynamics.velocitySource`, `Hemodynamics.velocityJacobian`,
  `det_velocityJacobian_sub_smul_one_eq_zero_iff`, `waveSpeedMinus_one_flow_eq`,
  `waveSpeedPlus_one_flow_eq`, `Hemodynamics.viscoelasticDiffTerm`,
  `Hemodynamics.viscoelasticSystemMatrix`, `isTridiagonal_viscoelasticSystemMatrix`,
  `viscoelasticSystemMatrix_mulVec_eq_sub_viscoelasticDiffTerm`,
  `strictRowDiagDom_viscoelasticSystemMatrix`, `isUnit_det_viscoelasticSystemMatrix`,
  `existsUnique_mulVec_viscoelasticSystemMatrix`.

## Source correspondence

Formalizes Section 3 (`\label{sec: LF}`, lines 195--280) of Anika Beckers and Niklas Kolbe,
*The Lax--Friedrichs method in one-dimensional hemodynamics* (`arXiv:2501.16115v1`):
- Section 3.1 (`\label{eq:systemQvector}`, `\label{eq:vecsystem}`, `\label{eq:relaxation}`,
  `\label{eq:lambdastability}`, lines 198--219): `flowFlux`, `flowSource`, `IsBalanceLawSolution`,
  `flowJacobian`, `waveSpeedDiscriminant`, `waveSpeedMinus`, `waveSpeedPlus`,
  `IsSubcharacteristicSpeed`, `IsRelaxationSolution`, `relaxCharPlus`, `relaxCharMinus`.
- Section 3.2 (`\label{eq:time-discretization}`, `\label{eq:unsplit}`, `\label{eq:limitscheme}`,
  `\label{eq:numflux}`, `\label{eq:muscl}`, lines 220--265):
  `satisfiesCFLCondition_cflTimeStep_of_isSubcharacteristicSpeed`, `timePoint_cflTimeStep`,
  `unsplitStepU`, `IsUnsplitStepV`, `unsplitStepV`, `relaxationNumFlux`, `limitSchemeStep`,
  `minmodPair`, `musclCharSlopePlus`, `musclCharSlopeMinus`, `musclCorrectionUpwind`,
  `musclCorrectionPrinted`.
- Section 3.3 (`\label{eq:systemuvector}`, eq. (21), lines 266--280): `velocityFlux`,
  `velocitySource`, `velocityJacobian`, `viscoelasticDiffTerm`, `viscoelasticSystemMatrix`.

-/

@[expose] public section

namespace Papers.arxiv_2501_16115.Hemodynamics

open Filter Topology NumericalAnalysis.FiniteVolume
open scoped Matrix

/-! ### 1. Vector Balance Law, System Jacobian, Eigenvalues, and Subcharacteristic Stability -/

/-- Conservative flux vector `F(A, Q) = (Q, α Q^2 / A + (A p(A) - P(A)) / ρ)` in `(A, Q)` flow
variables. -/
noncomputable def flowFlux (α ρ P_ext β A₀ : ℝ) (U : ℝ × ℝ) : ℝ × ℝ :=
  (U.2, α * U.2 ^ 2 / U.1 +
    (U.1 * vascularPressure P_ext β A₀ U.1 - pressurePrimitive P_ext β A₀ U.1) / ρ)
theorem flowFlux_def (α ρ P_ext β A₀ : ℝ) (U : ℝ × ℝ) :
    flowFlux α ρ P_ext β A₀ U = (U.2, α * U.2 ^ 2 / U.1 +
      (U.1 * vascularPressure P_ext β A₀ U.1 - pressurePrimitive P_ext β A₀ U.1) / ρ) := rfl
@[simp, grind =] theorem flowFlux_fst (α ρ P_ext β A₀ : ℝ) (U : ℝ × ℝ) :
    (flowFlux α ρ P_ext β A₀ U).1 = U.2 := rfl
@[simp, grind =] theorem flowFlux_snd (α ρ P_ext β A₀ : ℝ) (U : ℝ × ℝ) :
    (flowFlux α ρ P_ext β A₀ U).2 = α * U.2 ^ 2 / U.1 +
      (U.1 * vascularPressure P_ext β A₀ U.1 - pressurePrimitive P_ext β A₀ U.1) / ρ := rfl
@[simp, grind =] theorem flowFlux_reference_zero (α ρ P_ext β A₀ : ℝ) :
    flowFlux α ρ P_ext β A₀ (A₀, 0) = (0, 0) := by ext <;> simp [flowFlux_def]

/-- Closed algebraic formula for `(flowFlux α ρ P_ext β A₀ U).2` when `0 ≤ A₀` and `0 ≤ U.1`. -/
theorem flowFlux_snd_eq (α ρ P_ext β : ℝ) {A₀ : ℝ} {U : ℝ × ℝ} (hA₀ : 0 ≤ A₀) (hU : 0 ≤ U.1) :
    (flowFlux α ρ P_ext β A₀ U).2 =
      α * U.2 ^ 2 / U.1 + β * (U.1 * √U.1 - A₀ * √A₀) / (3 * ρ) := by
  rw [flowFlux_snd, mul_vascularPressure_sub_pressurePrimitive P_ext β hA₀ hU]; ring

/-- Viscous source vector `S(A, Q) = (0, S_v(A, Q))` in `(A, Q)` variables. -/
def flowSource (S_v : ℝ → ℝ → ℝ) (U : ℝ × ℝ) : ℝ × ℝ := (0, S_v U.1 U.2)
theorem flowSource_def (S_v : ℝ → ℝ → ℝ) (U : ℝ × ℝ) : flowSource S_v U = (0, S_v U.1 U.2) := rfl
@[simp, grind =] theorem flowSource_fst (S_v : ℝ → ℝ → ℝ) (U : ℝ × ℝ) :
    (flowSource S_v U).1 = 0 := rfl
@[simp, grind =] theorem flowSource_snd (S_v : ℝ → ℝ → ℝ) (U : ℝ × ℝ) :
    (flowSource S_v U).2 = S_v U.1 U.2 := rfl

/-- Pointwise solution predicate for a `2 × 2` system of balance laws `∂_t U + ∂_x F(U) = S(U)`. -/
def IsBalanceLawSolution (F S : ℝ × ℝ → ℝ × ℝ) (U : ℝ → ℝ → ℝ × ℝ) : Prop :=
  ∀ x t, deriv (fun τ ↦ U x τ) t + deriv (fun ξ ↦ F (U ξ t)) x = S (U x t)
theorem isBalanceLawSolution_def (F S : ℝ × ℝ → ℝ × ℝ) (U : ℝ → ℝ → ℝ × ℝ) :
    IsBalanceLawSolution F S U ↔
      ∀ x t, deriv (fun τ ↦ U x τ) t + deriv (fun ξ ↦ F (U ξ t)) x = S (U x t) := Iff.rfl
@[simp, grind =] theorem isBalanceLawSolution_iff (F S : ℝ × ℝ → ℝ × ℝ)
    (U : ℝ → ℝ → ℝ × ℝ) : IsBalanceLawSolution F S U ↔
      ∀ x t, deriv (fun τ ↦ U x τ) t + deriv (fun ξ ↦ F (U ξ t)) x = S (U x t) := Iff.rfl

/-- Flux Jacobian matrix `DF(A, Q)` of the conservative `(A, Q)` blood-flow system. -/
noncomputable def flowJacobian (α ρ β : ℝ) (U : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![-α * (U.2 / U.1) ^ 2 + β * √U.1 / (2 * ρ), 2 * α * (U.2 / U.1)]]
theorem flowJacobian_def (α ρ β : ℝ) (U : ℝ × ℝ) : flowJacobian α ρ β U = Matrix.of ![![0, 1],
    ![-α * (U.2 / U.1) ^ 2 + β * √U.1 / (2 * ρ), 2 * α * (U.2 / U.1)]] := rfl
@[simp, grind =] theorem flowJacobian_zero_zero (α ρ β : ℝ) (U : ℝ × ℝ) :
    flowJacobian α ρ β U 0 0 = 0 := rfl
@[simp, grind =] theorem flowJacobian_zero_one (α ρ β : ℝ) (U : ℝ × ℝ) :
    flowJacobian α ρ β U 0 1 = 1 := rfl
@[simp, grind =] theorem flowJacobian_one_zero (α ρ β : ℝ) (U : ℝ × ℝ) :
    flowJacobian α ρ β U 1 0 = -α * (U.2 / U.1) ^ 2 + β * √U.1 / (2 * ρ) := rfl
@[simp, grind =] theorem flowJacobian_one_one (α ρ β : ℝ) (U : ℝ × ℝ) :
    flowJacobian α ρ β U 1 1 = 2 * α * (U.2 / U.1) := rfl

/-- Fréchet differentiability of `Hemodynamics.flowFlux` at any state `U` with `0 < U.1`. -/
theorem hasFDerivAt_flowFlux (α ρ P_ext β A₀ : ℝ) {U : ℝ × ℝ} (hU : 0 < U.1) :
    HasFDerivAt (flowFlux α ρ P_ext β A₀)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((-α * (U.2 / U.1) ^ 2 + β * √U.1 / (2 * ρ)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (2 * α * (U.2 / U.1)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) U := by
  have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) U := hasFDerivAt_fst
  have hsnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) U := hasFDerivAt_snd
  have hinv : HasFDerivAt (fun V : ℝ × ℝ ↦ V.1⁻¹)
      (-(U.1 ^ 2)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) U := by
    simpa [Function.comp_def] using (hasDerivAt_inv hU.ne').comp_hasFDerivAt U hfst
  have hconv : HasFDerivAt (fun V : ℝ × ℝ ↦ α * V.2 ^ 2 / V.1)
      ((-α * (U.2 / U.1) ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * α * (U.2 / U.1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) U := by
    rw [show (fun V : ℝ × ℝ ↦ α * V.2 ^ 2 / V.1) = fun V ↦ (α * (V.2 * V.2)) * V.1⁻¹ by
      funext V; ring]
    refine (((hsnd.mul hsnd).const_mul α).mul hinv).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ ?_)
    have hUne : U.1 ≠ 0 := hU.ne'
    simp [Pi.mul_apply]; field_simp; ring
  have hpress : HasFDerivAt (fun V : ℝ × ℝ ↦
        (V.1 * vascularPressure P_ext β A₀ V.1 - pressurePrimitive P_ext β A₀ V.1) / ρ)
      ((β * √U.1 / (2 * ρ)) • ContinuousLinearMap.fst ℝ ℝ ℝ) U := by
    simpa [Function.comp_def] using
      (((hasDerivAt_mul_vascularPressure_sub_pressurePrimitive P_ext β A₀ hU).div_const
        ρ).congr_deriv (by ring)).comp_hasFDerivAt U hfst
  exact hsnd.prodMk ((hconv.add hpress).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp; ring))

/-- For `0 < U.1` and arbitrary `A₀ : ℝ` (in particular `0 ≤ A₀`), the Fréchet derivative of
`Hemodynamics.flowFlux` at `U` acts on `(dA, dQ)` as `Hemodynamics.flowJacobian`. -/
theorem fderiv_flowFlux_apply (α ρ P_ext β A₀ : ℝ) {U : ℝ × ℝ} (hU : 0 < U.1) (dA dQ : ℝ) :
    fderiv ℝ (flowFlux α ρ P_ext β A₀) U (dA, dQ) =
      (((flowJacobian α ρ β U).mulVec ![dA, dQ]) 0,
       ((flowJacobian α ρ β U).mulVec ![dA, dQ]) 1) := by
  rw [(hasFDerivAt_flowFlux α ρ P_ext β A₀ hU).fderiv]; ext <;> simp [Matrix.mulVec, dotProduct]

/-- Wave-speed discriminant `α (α - 1) (Q / A)^2 + β √A / (2 ρ)` of `Hemodynamics.flowJacobian`. -/
noncomputable def waveSpeedDiscriminant (α ρ β : ℝ) (U : ℝ × ℝ) : ℝ :=
  α * (α - 1) * (U.2 / U.1) ^ 2 + β * √U.1 / (2 * ρ)
theorem waveSpeedDiscriminant_def (α ρ β : ℝ) (U : ℝ × ℝ) :
    waveSpeedDiscriminant α ρ β U = α * (α - 1) * (U.2 / U.1) ^ 2 + β * √U.1 / (2 * ρ) := rfl
@[simp, grind =] theorem waveSpeedDiscriminant_one (ρ β : ℝ) (U : ℝ × ℝ) :
    waveSpeedDiscriminant 1 ρ β U = β * √U.1 / (2 * ρ) := by simp [waveSpeedDiscriminant_def]
@[simp, grind =] theorem waveSpeedDiscriminant_zero_flow (α ρ β A : ℝ) :
    waveSpeedDiscriminant α ρ β (A, 0) = β * √A / (2 * ρ) := by simp [waveSpeedDiscriminant_def]

/-- Slower characteristic wave speed `λ_- = α (Q / A) - √(waveSpeedDiscriminant)`. -/
noncomputable def waveSpeedMinus (α ρ β : ℝ) (U : ℝ × ℝ) : ℝ :=
  α * (U.2 / U.1) - √(waveSpeedDiscriminant α ρ β U)
theorem waveSpeedMinus_def (α ρ β : ℝ) (U : ℝ × ℝ) :
    waveSpeedMinus α ρ β U = α * (U.2 / U.1) - √(waveSpeedDiscriminant α ρ β U) := rfl

/-- Faster characteristic wave speed `λ_+ = α (Q / A) + √(waveSpeedDiscriminant)`. -/
noncomputable def waveSpeedPlus (α ρ β : ℝ) (U : ℝ × ℝ) : ℝ :=
  α * (U.2 / U.1) + √(waveSpeedDiscriminant α ρ β U)
theorem waveSpeedPlus_def (α ρ β : ℝ) (U : ℝ × ℝ) :
    waveSpeedPlus α ρ β U = α * (U.2 / U.1) + √(waveSpeedDiscriminant α ρ β U) := rfl

/-- Unconditional ordering `waveSpeedMinus ≤ waveSpeedPlus`. -/
theorem waveSpeedMinus_le_waveSpeedPlus (α ρ β : ℝ) (U : ℝ × ℝ) :
    waveSpeedMinus α ρ β U ≤ waveSpeedPlus α ρ β U := by
  rw [waveSpeedMinus_def, waveSpeedPlus_def]
  linarith [Real.sqrt_nonneg (waveSpeedDiscriminant α ρ β U)]
@[simp, grind =] theorem waveSpeedMinus_add_waveSpeedPlus (α ρ β : ℝ) (U : ℝ × ℝ) :
    waveSpeedMinus α ρ β U + waveSpeedPlus α ρ β U = 2 * α * (U.2 / U.1) := by
  rw [waveSpeedMinus_def, waveSpeedPlus_def]; ring

/-- Characteristic polynomial identity for `Hemodynamics.flowJacobian`. -/
theorem det_flowJacobian_sub_smul_one (α ρ β : ℝ) (U : ℝ × ℝ) (μ : ℝ) :
    (flowJacobian α ρ β U - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det =
      (μ - α * (U.2 / U.1)) ^ 2 - waveSpeedDiscriminant α ρ β U := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne,
    ne_eq, Fin.isValue, zero_ne_one, one_ne_zero, not_false_eq_true, smul_eq_mul, mul_one,
    mul_zero, sub_zero, zero_sub, flowJacobian_zero_zero, flowJacobian_zero_one,
    flowJacobian_one_zero, flowJacobian_one_one, waveSpeedDiscriminant_def]; ring

/-- When `0 ≤ waveSpeedDiscriminant α ρ β U`, the eigenvalues of `Hemodynamics.flowJacobian` are
precisely `waveSpeedMinus` and `waveSpeedPlus`. -/
theorem det_flowJacobian_sub_smul_one_eq_zero_iff {α ρ β : ℝ} {U : ℝ × ℝ}
    (hD : 0 ≤ waveSpeedDiscriminant α ρ β U) (μ : ℝ) :
    (flowJacobian α ρ β U - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 ↔
      μ = waveSpeedMinus α ρ β U ∨ μ = waveSpeedPlus α ρ β U := by
  rw [det_flowJacobian_sub_smul_one, ← Real.sq_sqrt hD, waveSpeedMinus_def, waveSpeedPlus_def]
  have hfac : (μ - α * (U.2 / U.1)) ^ 2 - √(waveSpeedDiscriminant α ρ β U) ^ 2 =
      (μ - (α * (U.2 / U.1) - √(waveSpeedDiscriminant α ρ β U))) *
        (μ - (α * (U.2 / U.1) + √(waveSpeedDiscriminant α ρ β U))) := by ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Strict positivity of `Hemodynamics.waveSpeedDiscriminant` when `1 ≤ α`, `0 < ρ`, `0 < β`, and
`0 < U.1`. -/
theorem waveSpeedDiscriminant_pos {α ρ β : ℝ} {U : ℝ × ℝ}
    (hα : 1 ≤ α) (hρ : 0 < ρ) (hβ : 0 < β) (hU : 0 < U.1) : 0 < waveSpeedDiscriminant α ρ β U := by
  rw [waveSpeedDiscriminant_def]
  have h1 : 0 ≤ α * (α - 1) * (U.2 / U.1) ^ 2 :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  linarith [div_pos (mul_pos hβ (Real.sqrt_pos.mpr hU)) (by positivity : 0 < 2 * ρ)]

/-- Strict hyperbolicity `waveSpeedMinus < waveSpeedPlus` whenever `1 ≤ α`, `0 < ρ`, `0 < β`, and
`0 < U.1`. -/
theorem waveSpeedMinus_lt_waveSpeedPlus {α ρ β : ℝ} {U : ℝ × ℝ}
    (hα : 1 ≤ α) (hρ : 0 < ρ) (hβ : 0 < β) (hU : 0 < U.1) :
    waveSpeedMinus α ρ β U < waveSpeedPlus α ρ β U := by
  rw [waveSpeedMinus_def, waveSpeedPlus_def]
  linarith [Real.sqrt_pos.mpr (waveSpeedDiscriminant_pos hα hρ hβ hU)]

/-- Liu subcharacteristic wave-speed stability condition `|λ_-| ≤ λ ∧ |λ_+| ≤ λ`. -/
def IsSubcharacteristicSpeed (α ρ β : ℝ) (U : ℝ × ℝ) (lam : ℝ) : Prop :=
  |waveSpeedMinus α ρ β U| ≤ lam ∧ |waveSpeedPlus α ρ β U| ≤ lam
theorem isSubcharacteristicSpeed_def (α ρ β : ℝ) (U : ℝ × ℝ) (lam : ℝ) :
    IsSubcharacteristicSpeed α ρ β U lam ↔
      |waveSpeedMinus α ρ β U| ≤ lam ∧ |waveSpeedPlus α ρ β U| ≤ lam := Iff.rfl
@[simp, grind =] theorem isSubcharacteristicSpeed_iff (α ρ β : ℝ) (U : ℝ × ℝ) (lam : ℝ) :
    IsSubcharacteristicSpeed α ρ β U lam ↔
      |waveSpeedMinus α ρ β U| ≤ lam ∧ |waveSpeedPlus α ρ β U| ≤ lam := Iff.rfl

/-- Equivalence between `Hemodynamics.IsSubcharacteristicSpeed` and `λ_+ ≤ λ ∧ -λ ≤ λ_-`. -/
theorem isSubcharacteristicSpeed_iff_bounds (α ρ β : ℝ) (U : ℝ × ℝ) (lam : ℝ) :
    IsSubcharacteristicSpeed α ρ β U lam ↔
      waveSpeedPlus α ρ β U ≤ lam ∧ -lam ≤ waveSpeedMinus α ρ β U := by
  rw [isSubcharacteristicSpeed_iff, abs_le, abs_le]
  have hle := waveSpeedMinus_le_waveSpeedPlus α ρ β U
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2.2, h1.1⟩, fun ⟨hp, hm⟩ ↦ ⟨⟨hm, hle.trans hp⟩, ⟨hm.trans hle, hp⟩⟩⟩

/-- Any subcharacteristic relaxation speed `lam` is nonnegative. -/
theorem IsSubcharacteristicSpeed.lam_nonneg {α ρ β : ℝ} {U : ℝ × ℝ} {lam : ℝ}
    (h : IsSubcharacteristicSpeed α ρ β U lam) : 0 ≤ lam := (abs_nonneg _).trans h.1

/-! ### 2. Jin--Xin Relaxation System, Unsplit IMEX Discretization, and Asymptotic Limit -/

/-- Pointwise solution predicate for the Jin--Xin relaxation system
`∂_t U + ∂_x V = S(U)` and `∂_t V + λ^2 ∂_x U = ε⁻¹ (F(U) - V)`. -/
def IsRelaxationSolution (F S : ℝ × ℝ → ℝ × ℝ) (lam ε : ℝ) (U V : ℝ → ℝ → ℝ × ℝ) : Prop :=
  (∀ x t, deriv (fun τ ↦ U x τ) t + deriv (fun ξ ↦ V ξ t) x = S (U x t)) ∧
    (∀ x t, deriv (fun τ ↦ V x τ) t + lam ^ 2 • deriv (fun ξ ↦ U ξ t) x =
      (1 / ε) • (F (U x t) - V x t))
theorem isRelaxationSolution_def (F S : ℝ × ℝ → ℝ × ℝ) (lam ε : ℝ) (U V : ℝ → ℝ → ℝ × ℝ) :
    IsRelaxationSolution F S lam ε U V ↔
      (∀ x t, deriv (fun τ ↦ U x τ) t + deriv (fun ξ ↦ V ξ t) x = S (U x t)) ∧
        (∀ x t, deriv (fun τ ↦ V x τ) t + lam ^ 2 • deriv (fun ξ ↦ U ξ t) x =
          (1 / ε) • (F (U x t) - V x t)) := Iff.rfl
@[simp, grind =] theorem isRelaxationSolution_iff (F S : ℝ × ℝ → ℝ × ℝ) (lam ε : ℝ)
    (U V : ℝ → ℝ → ℝ × ℝ) : IsRelaxationSolution F S lam ε U V ↔
      (∀ x t, deriv (fun τ ↦ U x τ) t + deriv (fun ξ ↦ V ξ t) x = S (U x t)) ∧
        (∀ x t, deriv (fun τ ↦ V x τ) t + lam ^ 2 • deriv (fun ξ ↦ U ξ t) x =
          (1 / ε) • (F (U x t) - V x t)) := Iff.rfl

/-- Equilibrium reduction: substituting `V = F(U)` into the first relaxation equation yields
`Hemodynamics.IsBalanceLawSolution F S U`. -/
theorem relaxation_first_eq_iff_isBalanceLawSolution (F S : ℝ × ℝ → ℝ × ℝ)
    (U : ℝ → ℝ → ℝ × ℝ) :
    (∀ x t, deriv (fun τ ↦ U x τ) t + deriv (fun ξ ↦ F (U ξ t)) x = S (U x t)) ↔
      IsBalanceLawSolution F S U := Iff.rfl

/-- Any relaxation solution at local equilibrium `V = F(U)` solves `IsBalanceLawSolution F S U`. -/
theorem IsRelaxationSolution.isBalanceLawSolution_of_eq_flux
    {F S : ℝ × ℝ → ℝ × ℝ} {lam ε : ℝ} {U V : ℝ → ℝ → ℝ × ℝ}
    (hrel : IsRelaxationSolution F S lam ε U V) (hV : ∀ x t, V x t = F (U x t)) :
    IsBalanceLawSolution F S U := fun x t ↦ by
  rw [← show (fun ξ ↦ V ξ t) = fun ξ ↦ F (U ξ t) from funext fun ξ ↦ hV ξ t]; exact hrel.1 x t

/-- Right-going Jin--Xin characteristic variable `w^+ = (1 / 2) • (V + λ • U)`. -/
noncomputable def relaxCharPlus (lam : ℝ) (U V : ℝ × ℝ) : ℝ × ℝ := (1 / 2 : ℝ) • (V + lam • U)
theorem relaxCharPlus_def (lam : ℝ) (U V : ℝ × ℝ) :
    relaxCharPlus lam U V = (1 / 2 : ℝ) • (V + lam • U) := rfl
@[simp, grind =] theorem relaxCharPlus_fst (lam : ℝ) (U V : ℝ × ℝ) :
    (relaxCharPlus lam U V).1 = (1 / 2) * (V.1 + lam * U.1) := rfl
@[simp, grind =] theorem relaxCharPlus_snd (lam : ℝ) (U V : ℝ × ℝ) :
    (relaxCharPlus lam U V).2 = (1 / 2) * (V.2 + lam * U.2) := rfl

/-- Left-going Jin--Xin characteristic variable `w^- = (1 / 2) • (V - λ • U)`. -/
noncomputable def relaxCharMinus (lam : ℝ) (U V : ℝ × ℝ) : ℝ × ℝ := (1 / 2 : ℝ) • (V - lam • U)
theorem relaxCharMinus_def (lam : ℝ) (U V : ℝ × ℝ) :
    relaxCharMinus lam U V = (1 / 2 : ℝ) • (V - lam • U) := rfl
@[simp, grind =] theorem relaxCharMinus_fst (lam : ℝ) (U V : ℝ × ℝ) :
    (relaxCharMinus lam U V).1 = (1 / 2) * (V.1 - lam * U.1) := rfl
@[simp, grind =] theorem relaxCharMinus_snd (lam : ℝ) (U V : ℝ × ℝ) :
    (relaxCharMinus lam U V).2 = (1 / 2) * (V.2 - lam * U.2) := rfl
@[simp, grind =] theorem relaxCharPlus_add_relaxCharMinus (lam : ℝ) (U V : ℝ × ℝ) :
    relaxCharPlus lam U V + relaxCharMinus lam U V = V := by
  ext <;> simp [relaxCharPlus_def, relaxCharMinus_def] <;> ring

/-- Difference of the characteristic variables recovers `λ • U`. -/
theorem relaxCharPlus_sub_relaxCharMinus (lam : ℝ) (U V : ℝ × ℝ) :
    relaxCharPlus lam U V - relaxCharMinus lam U V = lam • U := by
  ext <;> simp [relaxCharPlus_def, relaxCharMinus_def] <;> ring

/-- Choosing `Δt = cflTimeStep ν Δx λ` (`0 < ν ≤ 1`, `0 < Δx`, `0 < λ`) under
`IsSubcharacteristicSpeed α ρ β U λ` satisfies `SatisfiesCFLCondition` for `λ` and for both
physical wave speeds `|λ_-|` and `|λ_+|`. -/
theorem satisfiesCFLCondition_cflTimeStep_of_isSubcharacteristicSpeed
    {α ρ β ν dx lam : ℝ} {U : ℝ × ℝ} (hsub : IsSubcharacteristicSpeed α ρ β U lam)
    (hν : 0 < ν) (hν1 : ν ≤ 1) (hdx : 0 < dx) (hlam : 0 < lam) :
    SatisfiesCFLCondition (cflTimeStep ν dx lam) dx lam ν ∧
      SatisfiesCFLCondition (cflTimeStep ν dx lam) dx |waveSpeedMinus α ρ β U| ν ∧
      SatisfiesCFLCondition (cflTimeStep ν dx lam) dx |waveSpeedPlus α ρ β U| ν := by
  have hcfl := satisfiesCFLCondition_cflTimeStep hν hν1 hdx hlam
  exact ⟨hcfl, hcfl.mono_waveSpeed (abs_nonneg _) hsub.1,
    hcfl.mono_waveSpeed (abs_nonneg _) hsub.2⟩

/-- Uniform discrete time level `t^n = n (ν Δx / λ)` under the relaxation CFL time-step relation. -/
theorem timePoint_cflTimeStep (ν dx lam : ℝ) (n : ℕ) :
    timePoint (cflTimeStep ν dx lam) n = (n : ℝ) * (ν * dx / lam) := by
  rw [timePoint_def, cflTimeStep_def]

/-- Explicit state update `U_j^{n+1}` of the unsplit IMEX relaxation discretization. -/
noncomputable def unsplitStepU (dt dx lam : ℝ) (S : ℝ × ℝ → ℝ × ℝ)
    (U V : ℤ → ℝ × ℝ) (j : ℤ) : ℝ × ℝ :=
  U j - (dt / (2 * dx)) • (V (j + 1) - V (j - 1)) +
    (lam * dt / (2 * dx)) • (U (j + 1) - (2 : ℝ) • U j + U (j - 1)) + dt • S (U j)
theorem unsplitStepU_def (dt dx lam : ℝ) (S : ℝ × ℝ → ℝ × ℝ) (U V : ℤ → ℝ × ℝ) (j : ℤ) :
    unsplitStepU dt dx lam S U V j = U j - (dt / (2 * dx)) • (V (j + 1) - V (j - 1)) +
      (lam * dt / (2 * dx)) • (U (j + 1) - (2 : ℝ) • U j + U (j - 1)) + dt • S (U j) := rfl

/-- Representation of `Hemodynamics.unsplitStepU` via `NumericalAnalysis.FiniteVolume.centralDiff`.
-/
theorem unsplitStepU_eq_centralDiff (dt dx lam : ℝ) (S : ℝ × ℝ → ℝ × ℝ)
    (U V : ℤ → ℝ × ℝ) (j : ℤ) : unsplitStepU dt dx lam S U V j = U j - dt • centralDiff dx V j +
      (lam * dt / (2 * dx)) • (U (j + 1) - (2 : ℝ) • U j + U (j - 1)) + dt • S (U j) := by
  rw [unsplitStepU_def, centralDiff_def, smul_smul, div_eq_mul_inv]

/-- Implicit `V_j^{n+1}` equation of the unsplit IMEX relaxation discretization. -/
def IsUnsplitStepV (dt dx lam ε : ℝ) (F : ℝ × ℝ → ℝ × ℝ) (U V : ℤ → ℝ × ℝ)
    (UNextj VNextj : ℝ × ℝ) (j : ℤ) : Prop :=
  VNextj = V j - (lam ^ 2 * dt / (2 * dx)) • (U (j + 1) - U (j - 1)) +
    (lam * dt / (2 * dx)) • (V (j + 1) - (2 : ℝ) • V j + V (j - 1)) +
    (dt / ε) • (F UNextj - VNextj)
theorem isUnsplitStepV_def (dt dx lam ε : ℝ) (F : ℝ × ℝ → ℝ × ℝ) (U V : ℤ → ℝ × ℝ)
    (UNextj VNextj : ℝ × ℝ) (j : ℤ) : IsUnsplitStepV dt dx lam ε F U V UNextj VNextj j ↔
      VNextj = V j - (lam ^ 2 * dt / (2 * dx)) • (U (j + 1) - U (j - 1)) +
        (lam * dt / (2 * dx)) • (V (j + 1) - (2 : ℝ) • V j + V (j - 1)) +
        (dt / ε) • (F UNextj - VNextj) := Iff.rfl
@[simp, grind =] theorem isUnsplitStepV_iff (dt dx lam ε : ℝ) (F : ℝ × ℝ → ℝ × ℝ)
    (U V : ℤ → ℝ × ℝ) (UNextj VNextj : ℝ × ℝ) (j : ℤ) :
    IsUnsplitStepV dt dx lam ε F U V UNextj VNextj j ↔
      VNextj = V j - (lam ^ 2 * dt / (2 * dx)) • (U (j + 1) - U (j - 1)) +
        (lam * dt / (2 * dx)) • (V (j + 1) - (2 : ℝ) • V j + V (j - 1)) +
        (dt / ε) • (F UNextj - VNextj) := Iff.rfl

/-- Explicit decoupled closed-form solver for `V_j^{n+1}` in the unsplit IMEX relaxation step. -/
noncomputable def unsplitStepV (dt dx lam ε : ℝ) (F S : ℝ × ℝ → ℝ × ℝ)
    (U V : ℤ → ℝ × ℝ) (j : ℤ) : ℝ × ℝ :=
  (ε / (ε + dt)) •
    (V j - (lam ^ 2 * dt / (2 * dx)) • (U (j + 1) - U (j - 1)) +
      (lam * dt / (2 * dx)) • (V (j + 1) - (2 : ℝ) • V j + V (j - 1))) +
    (dt / (ε + dt)) • F (unsplitStepU dt dx lam S U V j)
theorem unsplitStepV_def (dt dx lam ε : ℝ) (F S : ℝ × ℝ → ℝ × ℝ) (U V : ℤ → ℝ × ℝ) (j : ℤ) :
    unsplitStepV dt dx lam ε F S U V j = (ε / (ε + dt)) •
      (V j - (lam ^ 2 * dt / (2 * dx)) • (U (j + 1) - U (j - 1)) +
        (lam * dt / (2 * dx)) • (V (j + 1) - (2 : ℝ) • V j + V (j - 1))) +
      (dt / (ε + dt)) • F (unsplitStepU dt dx lam S U V j) := rfl
private lemma linear_implicit_relaxation_iff {ε dt v w fu : ℝ} (hε : 0 < ε) (hdt : 0 < dt) :
    v = w + (dt / ε) * (fu - v) ↔ v = (ε / (ε + dt)) * w + (dt / (ε + dt)) * fu := by
  have hε_ne : ε ≠ 0 := hε.ne'
  have hsum_ne : ε + dt ≠ 0 := (add_pos hε hdt).ne'
  refine ⟨fun hv ↦ ?_, fun hv ↦ by rw [hv]; field_simp; ring⟩
  have h1 := congrArg (ε * ·) hv; field_simp at h1
  calc v = (ε * w + dt * fu) / (ε + dt) := (eq_div_iff hsum_ne).mpr (by linarith)
    _ = (ε / (ε + dt)) * w + (dt / (ε + dt)) * fu := by ring

/-- For `0 < ε` and `0 < dt`, `VNextj` satisfies `IsUnsplitStepV` with
`UNextj = unsplitStepU dt dx lam S U V j` iff `VNextj = unsplitStepV dt dx lam ε F S U V j`. -/
theorem isUnsplitStepV_unsplitStepU_iff {dt dx lam ε : ℝ} (hε : 0 < ε) (hdt : 0 < dt)
    (F S : ℝ × ℝ → ℝ × ℝ) (U V : ℤ → ℝ × ℝ) (VNextj : ℝ × ℝ) (j : ℤ) :
    IsUnsplitStepV dt dx lam ε F U V (unsplitStepU dt dx lam S U V j) VNextj j ↔
      VNextj = unsplitStepV dt dx lam ε F S U V j := by
  rw [isUnsplitStepV_def, unsplitStepV_def, Prod.ext_iff, Prod.ext_iff]
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  exact and_congr (linear_implicit_relaxation_iff hε hdt) (linear_implicit_relaxation_iff hε hdt)

/-- Relaxation numerical flux `(1 / 2) • (VL + VR) - (λ / 2) • (UR - UL)` across an interface. -/
noncomputable def relaxationNumFlux (lam : ℝ) (UL VL UR VR : ℝ × ℝ) : ℝ × ℝ :=
  (1 / 2 : ℝ) • (VL + VR) - (lam / 2) • (UR - UL)
theorem relaxationNumFlux_def (lam : ℝ) (UL VL UR VR : ℝ × ℝ) :
    relaxationNumFlux lam UL VL UR VR = (1 / 2 : ℝ) • (VL + VR) - (lam / 2) • (UR - UL) := rfl
@[simp, grind =] theorem relaxationNumFlux_fst (lam : ℝ) (UL VL UR VR : ℝ × ℝ) :
    (relaxationNumFlux lam UL VL UR VR).1 =
      (1 / 2) * (VL.1 + VR.1) - (lam / 2) * (UR.1 - UL.1) := rfl
@[simp, grind =] theorem relaxationNumFlux_snd (lam : ℝ) (UL VL UR VR : ℝ × ℝ) :
    (relaxationNumFlux lam UL VL UR VR).2 =
      (1 / 2) * (VL.2 + VR.2) - (lam / 2) * (UR.2 - UL.2) := rfl
@[simp, grind =] theorem relaxationNumFlux_self (lam : ℝ) (U V : ℝ × ℝ) :
    relaxationNumFlux lam U V U V = V := by ext <;> simp [relaxationNumFlux_def] <;> ring

/-- Decomposition of `relaxationNumFlux` into incoming characteristic variables. -/
theorem relaxationNumFlux_eq_add_relaxChar (lam : ℝ) (UL VL UR VR : ℝ × ℝ) :
    relaxationNumFlux lam UL VL UR VR = relaxCharPlus lam UL VL + relaxCharMinus lam UR VR := by
  ext <;> simp [relaxationNumFlux_def, relaxCharPlus_def, relaxCharMinus_def] <;> ring

/-- Left boundary trace simplification when `VL - V₁ = lam • (UL - U₁)`. -/
theorem relaxationNumFlux_eq_left_of_sub_eq {lam : ℝ} {UL VL U₁ V₁ : ℝ × ℝ}
    (h : VL - V₁ = lam • (UL - U₁)) : relaxationNumFlux lam UL VL U₁ V₁ = VL := by
  simp only [Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at h
  ext <;> [linarith [h.1, relaxationNumFlux_fst lam UL VL U₁ V₁];
    linarith [h.2, relaxationNumFlux_snd lam UL VL U₁ V₁]]

/-- Right boundary trace simplification when `VR - VN = lam • (UN - UR)`. -/
theorem relaxationNumFlux_eq_right_of_sub_eq {lam : ℝ} {UN VN UR VR : ℝ × ℝ}
    (h : VR - VN = lam • (UN - UR)) : relaxationNumFlux lam UN VN UR VR = VR := by
  simp only [Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at h
  ext <;> [linarith [h.1, relaxationNumFlux_fst lam UN VN UR VR];
    linarith [h.2, relaxationNumFlux_snd lam UN VN UR VR]]

/-- Relaxation-limit finite-volume update
`U_j^{n+1} = U_j^n - (Δt / Δx) (F_{j+1/2}^n - F_{j-1/2}^n) + Δt S(U_j^n)`. -/
noncomputable def limitSchemeStep (dt dx lam : ℝ) (S : ℝ × ℝ → ℝ × ℝ)
    (U V : ℤ → ℝ × ℝ) (j : ℤ) : ℝ × ℝ :=
  U j - (dt / dx) •
    (relaxationNumFlux lam (U j) (V j) (U (j + 1)) (V (j + 1)) -
      relaxationNumFlux lam (U (j - 1)) (V (j - 1)) (U j) (V j)) + dt • S (U j)
theorem limitSchemeStep_def (dt dx lam : ℝ) (S : ℝ × ℝ → ℝ × ℝ) (U V : ℤ → ℝ × ℝ) (j : ℤ) :
    limitSchemeStep dt dx lam S U V j = U j - (dt / dx) •
      (relaxationNumFlux lam (U j) (V j) (U (j + 1)) (V (j + 1)) -
        relaxationNumFlux lam (U (j - 1)) (V (j - 1)) (U j) (V j)) + dt • S (U j) := rfl
@[simp, grind =] theorem limitSchemeStep_fst (dt dx lam : ℝ) (S : ℝ × ℝ → ℝ × ℝ)
    (U V : ℤ → ℝ × ℝ) (j : ℤ) : (limitSchemeStep dt dx lam S U V j).1 = (U j).1 - (dt / dx) *
      ((relaxationNumFlux lam (U j) (V j) (U (j + 1)) (V (j + 1))).1 -
        (relaxationNumFlux lam (U (j - 1)) (V (j - 1)) (U j) (V j)).1) + dt * (S (U j)).1 := rfl
@[simp, grind =] theorem limitSchemeStep_snd (dt dx lam : ℝ) (S : ℝ × ℝ → ℝ × ℝ)
    (U V : ℤ → ℝ × ℝ) (j : ℤ) : (limitSchemeStep dt dx lam S U V j).2 = (U j).2 - (dt / dx) *
      ((relaxationNumFlux lam (U j) (V j) (U (j + 1)) (V (j + 1))).2 -
        (relaxationNumFlux lam (U (j - 1)) (V (j - 1)) (U j) (V j)).2) + dt * (S (U j)).2 := rfl

/-- Exact algebraic equivalence between `unsplitStepU` and `limitSchemeStep`. -/
theorem unsplitStepU_eq_limitSchemeStep (dt dx lam : ℝ) (S : ℝ × ℝ → ℝ × ℝ)
    (U V : ℤ → ℝ × ℝ) (j : ℤ) :
    unsplitStepU dt dx lam S U V j = limitSchemeStep dt dx lam S U V j := by
  ext <;> simp [unsplitStepU_def, limitSchemeStep_def, relaxationNumFlux_def] <;> ring

/-- Asymptotic-preserving relaxation limit `ε → 0⁺`: for `0 < dt`, `unsplitStepV` converges to
`F(unsplitStepU dt dx lam S U V j)` as `ε → 0⁺`. -/
theorem tendsto_unsplitStepV_nhdsWithin_zero {dt : ℝ} (hdt : 0 < dt) (dx lam : ℝ)
    (F S : ℝ × ℝ → ℝ × ℝ) (U V : ℤ → ℝ × ℝ) (j : ℤ) :
    Tendsto (fun ε ↦ unsplitStepV dt dx lam ε F S U V j)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (F (unsplitStepU dt dx lam S U V j))) := by
  have hcont : ContinuousAt (fun ε : ℝ ↦ unsplitStepV dt dx lam ε F S U V j) 0 := by
    rw [funext fun ε ↦ unsplitStepV_def dt dx lam ε F S U V j]
    have hden : (0 : ℝ) + dt ≠ 0 := by linarith
    exact ((continuousAt_id.div (continuousAt_id.add continuousAt_const) hden).smul
      continuousAt_const).add
        ((continuousAt_const.div (continuousAt_id.add continuousAt_const) hden).smul
          continuousAt_const)
  have hval : unsplitStepV dt dx lam 0 F S U V j = F (unsplitStepU dt dx lam S U V j) := by
    rw [unsplitStepV_def, zero_div, zero_smul, zero_add, zero_add, div_self hdt.ne', one_smul]
  exact hval ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Under local equilibrium `V = F(U)`, `relaxationNumFlux` coincides with `laxFriedrichsFlux`. -/
@[simp] theorem relaxationNumFlux_flux_eq_laxFriedrichsFlux (F : ℝ × ℝ → ℝ × ℝ) (lam : ℝ)
    (UL UR : ℝ × ℝ) :
    relaxationNumFlux lam UL (F UL) UR (F UR) = laxFriedrichsFlux F lam UL UR := by
  rw [relaxationNumFlux_def, laxFriedrichsFlux_def]; ext <;> simp <;> ring

/-- Cell-indexed Lax--Friedrichs flux identity at interface `x_{k-1/2}` under `V_k = F(U_k)`. -/
theorem relaxationNumFlux_pred_eq_laxFriedrichsFlux (F : ℝ × ℝ → ℝ × ℝ) (lam : ℝ)
    (U : ℤ → ℝ × ℝ) (k : ℤ) : relaxationNumFlux lam (U (k - 1)) (F (U (k - 1))) (U k) (F (U k)) =
      laxFriedrichsFlux F lam (U (k - 1)) (U k) :=
  relaxationNumFlux_flux_eq_laxFriedrichsFlux F lam (U (k - 1)) (U k)

/-- Under `V_k = F(U_k)`, `limitSchemeStep` reduces to `conservativeUpdate` plus `dt • S(U_j)`. -/
theorem limitSchemeStep_flux_eq_conservativeUpdate (dt dx lam : ℝ) (F S : ℝ × ℝ → ℝ × ℝ)
    (U : ℤ → ℝ × ℝ) (j : ℤ) : limitSchemeStep dt dx lam S U (fun k ↦ F (U k)) j =
      conservativeUpdate dt dx U (fun k ↦ laxFriedrichsFlux F lam (U k) (U (k + 1))) j +
        dt • S (U j) := by
  rw [limitSchemeStep_def, conservativeUpdate_def, sub_add_cancel,
    relaxationNumFlux_flux_eq_laxFriedrichsFlux, relaxationNumFlux_flux_eq_laxFriedrichsFlux]

/-- Classical Lax--Friedrichs recovery at `ν = 1` (`dt = cflTimeStep 1 dx lam`). -/
theorem limitSchemeStep_cflTimeStep_one {dt dx lam : ℝ} (hdx : dx ≠ 0) (hlam : lam ≠ 0)
    (hdt : dt = cflTimeStep 1 dx lam) (F S : ℝ × ℝ → ℝ × ℝ) (U : ℤ → ℝ × ℝ) (j : ℤ) :
    limitSchemeStep dt dx lam S U (fun k ↦ F (U k)) j =
      (1 / 2 : ℝ) • (U (j + 1) + U (j - 1)) -
        (dt / (2 * dx)) • (F (U (j + 1)) - F (U (j - 1))) + dt • S (U j) := by
  rw [← unsplitStepU_eq_limitSchemeStep, unsplitStepU_def,
    show lam * dt / (2 * dx) = 1 / 2 by rw [hdt, cflTimeStep_def]; field_simp]
  ext <;> simp <;> ring

/-- Exact discrete mass conservation of `limitSchemeStep` with `flowSource S_v` over
`Finset.Icc jMin jMax` (`jMin ≤ jMax`). -/
theorem sum_Icc_limitSchemeStep_flowSource_fst (dt dx lam : ℝ) (S_v : ℝ → ℝ → ℝ)
    (U V : ℤ → ℝ × ℝ) {jMin jMax : ℤ} (hj : jMin ≤ jMax) :
    ∑ j ∈ Finset.Icc jMin jMax, (limitSchemeStep dt dx lam (flowSource S_v) U V j).1 =
      (∑ j ∈ Finset.Icc jMin jMax, (U j).1) - (dt / dx) *
        ((relaxationNumFlux lam (U jMax) (V jMax) (U (jMax + 1)) (V (jMax + 1))).1 -
          (relaxationNumFlux lam (U (jMin - 1)) (V (jMin - 1)) (U jMin) (V jMin)).1) := by
  let numF : ℤ → ℝ := fun k ↦ (relaxationNumFlux lam (U k) (V k) (U (k + 1)) (V (k + 1))).1
  have hstep : ∀ j, (limitSchemeStep dt dx lam (flowSource S_v) U V j).1 =
      conservativeUpdate dt dx (fun k ↦ (U k).1) numF j := fun j ↦ by
    rw [limitSchemeStep_fst, conservativeUpdate_def, flowSource_fst, mul_zero, add_zero]
    simp [numF, sub_add_cancel]
  simp_rw [hstep]
  simpa [numF, sub_add_cancel, smul_eq_mul] using
    sum_Icc_conservativeUpdate dt dx (fun k ↦ (U k).1) numF hj

/-! ### 3. MUSCL High-Resolution Extension and Characteristic Slope Analysis -/

/-- Componentwise `minmod` slope limiter on `ℝ × ℝ`. -/
noncomputable def minmodPair (a b : ℝ × ℝ) : ℝ × ℝ := (minmod a.1 b.1, minmod a.2 b.2)
theorem minmodPair_def (a b : ℝ × ℝ) : minmodPair a b = (minmod a.1 b.1, minmod a.2 b.2) := rfl
@[simp, grind =] theorem minmodPair_fst (a b : ℝ × ℝ) : (minmodPair a b).1 = minmod a.1 b.1 := rfl
@[simp, grind =] theorem minmodPair_snd (a b : ℝ × ℝ) : (minmodPair a b).2 = minmod a.2 b.2 := rfl
@[simp, grind =] theorem minmodPair_self (a : ℝ × ℝ) : minmodPair a a = a := by
  ext <;> simp [minmodPair_def]

/-- Reconstructed `minmod` slope `s_j^{n,+}` of the right-going characteristic `w^+`. -/
noncomputable def musclCharSlopePlus (dx lam : ℝ) (U V : ℤ → ℝ × ℝ) (j : ℤ) : ℝ × ℝ :=
  minmodPair ((2 * dx)⁻¹ • (V j - V (j - 1) + lam • (U j - U (j - 1))))
    ((2 * dx)⁻¹ • (V (j + 1) - V j + lam • (U (j + 1) - U j)))
theorem musclCharSlopePlus_def (dx lam : ℝ) (U V : ℤ → ℝ × ℝ) (j : ℤ) :
    musclCharSlopePlus dx lam U V j =
      minmodPair ((2 * dx)⁻¹ • (V j - V (j - 1) + lam • (U j - U (j - 1))))
        ((2 * dx)⁻¹ • (V (j + 1) - V j + lam • (U (j + 1) - U j))) := rfl

/-- Reconstructed `minmod` slope `s_j^{n,-}` of the left-going characteristic `w^-`. -/
noncomputable def musclCharSlopeMinus (dx lam : ℝ) (U V : ℤ → ℝ × ℝ) (j : ℤ) : ℝ × ℝ :=
  minmodPair ((2 * dx)⁻¹ • (V j - V (j - 1) - lam • (U j - U (j - 1))))
    ((2 * dx)⁻¹ • (V (j + 1) - V j - lam • (U (j + 1) - U j)))
theorem musclCharSlopeMinus_def (dx lam : ℝ) (U V : ℤ → ℝ × ℝ) (j : ℤ) :
    musclCharSlopeMinus dx lam U V j =
      minmodPair ((2 * dx)⁻¹ • (V j - V (j - 1) - lam • (U j - U (j - 1))))
        ((2 * dx)⁻¹ • (V (j + 1) - V j - lam • (U (j + 1) - U j))) := rfl

/-- Upwind characteristic MUSCL flux correction `(Δx / 2) • (s_{j-1}^{n,+} - s_j^{n,-})`. -/
noncomputable def musclCorrectionUpwind (dx lam : ℝ) (U V : ℤ → ℝ × ℝ) (j : ℤ) : ℝ × ℝ :=
  (dx / 2) • (musclCharSlopePlus dx lam U V (j - 1) - musclCharSlopeMinus dx lam U V j)
theorem musclCorrectionUpwind_def (dx lam : ℝ) (U V : ℤ → ℝ × ℝ) (j : ℤ) :
    musclCorrectionUpwind dx lam U V j =
      (dx / 2) • (musclCharSlopePlus dx lam U V (j - 1) - musclCharSlopeMinus dx lam U V j) := rfl

/-- Printed MUSCL flux correction `(Δx / 2) • (s_{j-1}^{n,-} - s_j^{n,+})` with swapped signs. -/
noncomputable def musclCorrectionPrinted (dx lam : ℝ) (U V : ℤ → ℝ × ℝ) (j : ℤ) : ℝ × ℝ :=
  (dx / 2) • (musclCharSlopeMinus dx lam U V (j - 1) - musclCharSlopePlus dx lam U V j)
theorem musclCorrectionPrinted_def (dx lam : ℝ) (U V : ℤ → ℝ × ℝ) (j : ℤ) :
    musclCorrectionPrinted dx lam U V j =
      (dx / 2) • (musclCharSlopeMinus dx lam U V (j - 1) - musclCharSlopePlus dx lam U V j) := rfl

/-- Upwind characteristic reconstruction identity at interface `x_{j-1/2}`. -/
theorem relaxationNumFlux_add_musclCorrectionUpwind (dx lam : ℝ) (U V : ℤ → ℝ × ℝ) (j : ℤ) :
    relaxationNumFlux lam (U (j - 1)) (V (j - 1)) (U j) (V j) +
        musclCorrectionUpwind dx lam U V j =
      (relaxCharPlus lam (U (j - 1)) (V (j - 1)) +
        (dx / 2) • musclCharSlopePlus dx lam U V (j - 1)) +
      (relaxCharMinus lam (U j) (V j) -
        (dx / 2) • musclCharSlopeMinus dx lam U V j) := by
  rw [relaxationNumFlux_eq_add_relaxChar, musclCorrectionUpwind_def]; ext <;> simp <;> ring

/-- Exactness of `relaxationNumFlux + musclCorrectionUpwind` on affine profiles (`0 < dx`). -/
theorem relaxationNumFlux_add_musclCorrectionUpwind_affine {dx : ℝ} (hdx : 0 < dx) (lam : ℝ)
    (U₀ u_x V₀ v_x : ℝ × ℝ) (j : ℤ) : let U : ℤ → ℝ × ℝ := fun k ↦ U₀ + cellCenter dx k • u_x
    let V : ℤ → ℝ × ℝ := fun k ↦ V₀ + cellCenter dx k • v_x
    relaxationNumFlux lam (U (j - 1)) (V (j - 1)) (U j) (V j) +
        musclCorrectionUpwind dx lam U V j = V₀ + cellLeftEdge dx j • v_x := by
  intro U V
  have hstepU : ∀ m : ℤ, U (m + 1) - U m = dx • u_x := fun m ↦ by
    ext <;> simp [U, cellCenter_def, Int.cast_add, Int.cast_one] <;> ring
  have hstepU' : ∀ m : ℤ, U m - U (m - 1) = dx • u_x := fun m ↦ by
    simpa [sub_add_cancel] using hstepU (m - 1)
  have hstepV : ∀ m : ℤ, V (m + 1) - V m = dx • v_x := fun m ↦ by
    ext <;> simp [V, cellCenter_def, Int.cast_add, Int.cast_one] <;> ring
  have hstepV' : ∀ m : ℤ, V m - V (m - 1) = dx • v_x := fun m ↦ by
    simpa [sub_add_cancel] using hstepV (m - 1)
  have hdx_ne : dx ≠ 0 := hdx.ne'
  have hsPlus : ∀ m : ℤ, musclCharSlopePlus dx lam U V m = (1 / 2 : ℝ) • (v_x + lam • u_x) :=
    fun m ↦ by
      rw [musclCharSlopePlus_def, hstepV m, hstepV' m, hstepU m, hstepU' m, minmodPair_self]
      ext <;> simp <;> field_simp
  have hsMinus : ∀ m : ℤ, musclCharSlopeMinus dx lam U V m = (1 / 2 : ℝ) • (v_x - lam • u_x) :=
    fun m ↦ by
      rw [musclCharSlopeMinus_def, hstepV m, hstepV' m, hstepU m, hstepU' m, minmodPair_self]
      ext <;> simp <;> field_simp
  rw [musclCorrectionUpwind_def, hsPlus (j - 1), hsMinus j]
  ext <;> simp [U, V, relaxationNumFlux_def, cellCenter_def, cellLeftEdge_def,
    Int.cast_sub, Int.cast_one] <;> ring
private lemma quadratic_area_slopes_fst {dx lam A₀ c : ℝ} {U V : ℤ → ℝ × ℝ}
    (hdx : 0 < dx) (hlam : 0 < lam) (hc : 0 < c)
    (hU : ∀ k, (U k).1 = A₀ + c * cellCenter dx k ^ 2) (hV : ∀ k, (V k).1 = 0)
    {n : ℤ} (hn : 1 ≤ n) :
    (musclCharSlopePlus dx lam U V n).1 = (lam * c * dx / 2) * (2 * (n : ℝ) - 1) ∧
      (musclCharSlopeMinus dx lam U V n).1 = -((lam * c * dx / 2) * (2 * (n : ℝ) - 1)) := by
  have hdx_ne : dx ≠ 0 := hdx.ne'
  have hU_sub : (U n).1 - (U (n - 1)).1 = c * dx ^ 2 * (2 * (n : ℝ) - 1) := by
    rw [hU n, hU (n - 1), cellCenter_def, cellCenter_def, Int.cast_sub, Int.cast_one]; ring
  have hU_succ : (U (n + 1)).1 - (U n).1 = c * dx ^ 2 * (2 * (n : ℝ) + 1) := by
    rw [hU (n + 1), hU n, cellCenter_def, cellCenter_def, Int.cast_add, Int.cast_one]; ring
  have hL : ∀ s : ℝ, ((2 * dx)⁻¹ • (V n - V (n - 1) + s • (U n - U (n - 1)))).1 =
      (s * c * dx / 2) * (2 * (n : ℝ) - 1) := fun s ↦ by
    simp only [Prod.smul_fst, Prod.fst_add, Prod.fst_sub, smul_eq_mul, hV, sub_zero, zero_add,
      hU_sub]; field_simp
  have hR : ∀ s : ℝ, ((2 * dx)⁻¹ • (V (n + 1) - V n + s • (U (n + 1) - U n))).1 =
      (s * c * dx / 2) * (2 * (n : ℝ) + 1) := fun s ↦ by
    simp only [Prod.smul_fst, Prod.fst_add, Prod.fst_sub, smul_eq_mul, hV, sub_zero, zero_add,
      hU_succ]; field_simp
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hfac_pos : 0 < lam * c * dx / 2 := by positivity
  have hL_pos : 0 < (lam * c * dx / 2) * (2 * (n : ℝ) - 1) := mul_pos hfac_pos (by linarith)
  have hLR_le : (lam * c * dx / 2) * (2 * (n : ℝ) - 1) ≤
      (lam * c * dx / 2) * (2 * (n : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hfac_pos.le
  have hminmod : minmod ((lam * c * dx / 2) * (2 * (n : ℝ) - 1))
      ((lam * c * dx / 2) * (2 * (n : ℝ) + 1)) = (lam * c * dx / 2) * (2 * (n : ℝ) - 1) := by
    rw [minmod_def]; simp [hL_pos, hL_pos.trans_le hLR_le, hLR_le]
  have hsub_eq : ∀ a b : ℝ × ℝ, a - lam • b = a + (-lam) • b := fun a b ↦ by
    ext <;> simp [sub_eq_add_neg]
  refine ⟨by rw [musclCharSlopePlus_def, minmodPair_fst, hL lam, hR lam, hminmod], ?_⟩
  rw [musclCharSlopeMinus_def, minmodPair_fst, hsub_eq (V n - V (n - 1)),
    hsub_eq (V (n + 1) - V n), hL (-lam), hR (-lam),
    show -lam * c * dx / 2 * (2 * (n : ℝ) - 1) = -((lam * c * dx / 2) * (2 * (n : ℝ) - 1)) by ring,
    show -lam * c * dx / 2 * (2 * (n : ℝ) + 1) = -((lam * c * dx / 2) * (2 * (n : ℝ) + 1)) by ring,
    minmod_neg, hminmod]
private lemma musclCorrectionUpwind_quadratic_fst_eq_zero_of_fst_zero {dx lam A₀ c : ℝ}
    {U V : ℤ → ℝ × ℝ} (hdx : 0 < dx) (hlam : 0 < lam) (hc : 0 < c)
    (hU : ∀ k, (U k).1 = A₀ + c * cellCenter dx k ^ 2) (hV : ∀ k, (V k).1 = 0)
    {j : ℤ} (hj : 2 ≤ j) : dx⁻¹ * ((relaxationNumFlux lam (U j) (V j) (U (j + 1)) (V (j + 1)) +
        musclCorrectionUpwind dx lam U V (j + 1)).1 -
      (relaxationNumFlux lam (U (j - 1)) (V (j - 1)) (U j) (V j) +
        musclCorrectionUpwind dx lam U V j).1) = 0 := by
  have hs_jm1 := quadratic_area_slopes_fst hdx hlam hc hU hV (n := j - 1) (by omega)
  have hs_j := quadratic_area_slopes_fst hdx hlam hc hU hV (n := j) (by omega)
  have hs_jp1 := quadratic_area_slopes_fst hdx hlam hc hU hV (n := j + 1) (by omega)
  simp only [Prod.fst_add, relaxationNumFlux_fst, musclCorrectionUpwind_def, Prod.smul_fst,
    Prod.fst_sub, add_sub_cancel_right, smul_eq_mul]
  rw [hs_j.1, hs_jp1.2, hs_jm1.1, hs_j.2, hU (j + 1), hU j, hU (j - 1)]
  simp only [hV, cellCenter_def, Int.cast_add, Int.cast_sub, Int.cast_one]; ring

/-- Exact vanishing of the upwind MUSCL spatial flux-difference operator on the positive quadratic
stationary profile `U_k = (A₀ + c x_k^2, 0)` with zero flux `V_k = (0, 0)` at `2 ≤ j`. -/
theorem musclCorrectionUpwind_quadratic_stationary_zero_flux {dx lam c A₀ : ℝ}
    (hdx : 0 < dx) (hlam : 0 < lam) (hc : 0 < c) (hA₀ : 0 < A₀) {j : ℤ} (hj : 2 ≤ j) :
    let U : ℤ → ℝ × ℝ := fun k ↦ (A₀ + c * cellCenter dx k ^ 2, 0)
    let V : ℤ → ℝ × ℝ := fun _ ↦ (0, 0)
    (∀ k, 0 < (U k).1) ∧
      dx⁻¹ • ((relaxationNumFlux lam (U j) (V j) (U (j + 1)) (V (j + 1)) +
          musclCorrectionUpwind dx lam U V (j + 1)) -
        (relaxationNumFlux lam (U (j - 1)) (V (j - 1)) (U j) (V j) +
          musclCorrectionUpwind dx lam U V j)) = (0, 0) := by
  intro U V
  refine ⟨fun k ↦ add_pos_of_pos_of_nonneg hA₀ (mul_nonneg hc.le (sq_nonneg _)), Prod.ext ?_ ?_⟩
  · exact musclCorrectionUpwind_quadratic_fst_eq_zero_of_fst_zero hdx hlam hc
      (fun _ ↦ rfl) (fun _ ↦ rfl) hj
  · simp [U, V, relaxationNumFlux_def, musclCorrectionUpwind_def, musclCharSlopePlus_def,
      musclCharSlopeMinus_def]

/-- Exact cancellation of `O(dx)` mass-flux numerical diffusion for `musclCorrectionUpwind` on
`V_k = flowFlux α ρ P_ext β A₀ (U_k)` along `U_k = (A₀ + c x_k^2, 0)` (`2 ≤ j`). -/
theorem musclCorrectionUpwind_flowFlux_quadratic_fst_eq_zero (α ρ P_ext β A₀ : ℝ)
    {dx lam c : ℝ} (hdx : 0 < dx) (hlam : 0 < lam) (hc : 0 < c) {j : ℤ} (hj : 2 ≤ j) :
    let U : ℤ → ℝ × ℝ := fun k ↦ (A₀ + c * cellCenter dx k ^ 2, 0)
    let V : ℤ → ℝ × ℝ := fun k ↦ flowFlux α ρ P_ext β A₀ (U k)
    dx⁻¹ * ((relaxationNumFlux lam (U j) (V j) (U (j + 1)) (V (j + 1)) +
        musclCorrectionUpwind dx lam U V (j + 1)).1 -
      (relaxationNumFlux lam (U (j - 1)) (V (j - 1)) (U j) (V j) +
        musclCorrectionUpwind dx lam U V j).1) = 0 := by
  intro U V
  exact musclCorrectionUpwind_quadratic_fst_eq_zero_of_fst_zero hdx hlam hc
    (fun _ ↦ rfl) (fun _ ↦ rfl) hj

/-- Non-vanishing `O(dx)` mass-flux error `-2 * lam * c * dx` produced by `musclCorrectionPrinted`
on `V_k = flowFlux α ρ P_ext β A₀ (U_k)` along `U_k = (A₀ + c x_k^2, 0)` (`2 ≤ j`). -/
theorem musclCorrectionPrinted_flowFlux_quadratic_fst_eq (α ρ P_ext β A₀ : ℝ)
    {dx lam c : ℝ} (hdx : 0 < dx) (hlam : 0 < lam) (hc : 0 < c) {j : ℤ} (hj : 2 ≤ j) :
    let U : ℤ → ℝ × ℝ := fun k ↦ (A₀ + c * cellCenter dx k ^ 2, 0)
    let V : ℤ → ℝ × ℝ := fun k ↦ flowFlux α ρ P_ext β A₀ (U k)
    dx⁻¹ * ((relaxationNumFlux lam (U j) (V j) (U (j + 1)) (V (j + 1)) +
        musclCorrectionPrinted dx lam U V (j + 1)).1 -
      (relaxationNumFlux lam (U (j - 1)) (V (j - 1)) (U j) (V j) +
        musclCorrectionPrinted dx lam U V j).1) = -2 * lam * c * dx := by
  intro U V
  have hU : ∀ k, (U k).1 = A₀ + c * cellCenter dx k ^ 2 := fun _ ↦ rfl
  have hV : ∀ k, (V k).1 = 0 := fun _ ↦ rfl
  have hs_jm1 := quadratic_area_slopes_fst hdx hlam hc hU hV (n := j - 1) (by omega)
  have hs_j := quadratic_area_slopes_fst hdx hlam hc hU hV (n := j) (by omega)
  have hs_jp1 := quadratic_area_slopes_fst hdx hlam hc hU hV (n := j + 1) (by omega)
  have hdx_ne : dx ≠ 0 := hdx.ne'
  simp only [Prod.fst_add, relaxationNumFlux_fst, musclCorrectionPrinted_def, Prod.smul_fst,
    Prod.fst_sub, add_sub_cancel_right, smul_eq_mul]
  rw [hs_j.2, hs_jp1.1, hs_jm1.2, hs_j.1]
  simp only [U, V, flowFlux_fst, cellCenter_def, Int.cast_add, Int.cast_sub, Int.cast_one]
  field_simp; ring

/-- Physiological counterexample on `flowFlux` satisfying `0 < A₀`, `0 < β`, `0 < ρ`, `0 < dx`,
`0 < c`, `∀ k, 0 < (U k).1`, and `IsSubcharacteristicSpeed` across the five-cell MUSCL stencil:
`musclCorrectionUpwind` gives `0` mass-flux error whereas `musclCorrectionPrinted` gives
`-2 * lam * c * dx ≠ 0`. -/
theorem exists_physiological_musclCorrectionPrinted_firstOrder_error
    (α P_ext : ℝ) {ρ β A₀ dx c : ℝ}
    (hA₀ : 0 < A₀) (hβ : 0 < β) (hρ : 0 < ρ) (hdx : 0 < dx) (hc : 0 < c) :
    let U : ℤ → ℝ × ℝ := fun k ↦ (A₀ + c * cellCenter dx k ^ 2, 0)
    let V : ℤ → ℝ × ℝ := fun k ↦ flowFlux α ρ P_ext β A₀ (U k)
    ∃ lam : ℝ, 0 < lam ∧ (∀ k, 0 < (U k).1) ∧
      (∀ k ∈ Finset.Icc (0 : ℤ) 4, IsSubcharacteristicSpeed α ρ β (U k) lam) ∧
      dx⁻¹ * ((relaxationNumFlux lam (U 2) (V 2) (U 3) (V 3) +
          musclCorrectionUpwind dx lam U V 3).1 -
        (relaxationNumFlux lam (U 1) (V 1) (U 2) (V 2) +
          musclCorrectionUpwind dx lam U V 2).1) = 0 ∧
      dx⁻¹ * ((relaxationNumFlux lam (U 2) (V 2) (U 3) (V 3) +
          musclCorrectionPrinted dx lam U V 3).1 -
        (relaxationNumFlux lam (U 1) (V 1) (U 2) (V 2) +
          musclCorrectionPrinted dx lam U V 2).1) = -2 * lam * c * dx ∧
      -2 * lam * c * dx ≠ 0 := by
  intro U V
  let Amax : ℝ := A₀ + c * (4 * dx) ^ 2
  have hAmax : 0 < Amax := by positivity
  let lam : ℝ := √(β * √Amax / (2 * ρ))
  have hlam : 0 < lam :=
    Real.sqrt_pos.mpr (div_pos (mul_pos hβ (Real.sqrt_pos.mpr hAmax)) (by positivity))
  refine ⟨lam, hlam,
    fun k ↦ add_pos_of_pos_of_nonneg hA₀ (mul_nonneg hc.le (sq_nonneg _)), ?_, ?_, ?_, ?_⟩
  · intro k hk; rw [Finset.mem_Icc] at hk
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    have hk4 : (k : ℝ) ≤ 4 := by exact_mod_cast hk.2
    have hUk_le : (U k).1 ≤ Amax := by
      dsimp only [U, Amax]; rw [cellCenter_def]
      have hkx_le : (k : ℝ) * dx ≤ 4 * dx := mul_le_mul_of_nonneg_right hk4 hdx.le
      have hkx_nn : 0 ≤ (k : ℝ) * dx := mul_nonneg hk0 hdx.le
      linarith [mul_le_mul_of_nonneg_left (show ((k : ℝ) * dx) ^ 2 ≤ (4 * dx) ^ 2 by nlinarith)
        hc.le]
    have hsqrt_le : √(waveSpeedDiscriminant α ρ β (U k)) ≤ lam := by
      dsimp only [U]; rw [waveSpeedDiscriminant_zero_flow]
      exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hUk_le) hβ.le) (by positivity))
    rw [isSubcharacteristicSpeed_iff_bounds, waveSpeedPlus_def, waveSpeedMinus_def,
      show (U k).2 = 0 from rfl, zero_div, mul_zero, zero_add, zero_sub, neg_le_neg_iff]
    exact ⟨hsqrt_le, hsqrt_le⟩
  · simpa only [show (2 : ℤ) + 1 = 3 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num] using
      musclCorrectionUpwind_flowFlux_quadratic_fst_eq_zero
        α ρ P_ext β A₀ hdx hlam hc (j := 2) le_rfl
  · simpa only [show (2 : ℤ) + 1 = 3 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num] using
      musclCorrectionPrinted_flowFlux_quadratic_fst_eq
        α ρ P_ext β A₀ hdx hlam hc (j := 2) le_rfl
  · linarith [mul_pos (mul_pos hlam hc) hdx]

/-! ### 4. Velocity-Form Relaxation (`α = 1`) and Viscoelastic Semi-Implicit Tridiagonal System -/

/-- Conservative flux vector `F(A, u) = (A u, u^2 / 2 + p(A) / ρ)` in `(A, u)` velocity variables
when `α = 1`. -/
noncomputable def velocityFlux (ρ P_ext β A₀ : ℝ) (U : ℝ × ℝ) : ℝ × ℝ :=
  (U.1 * U.2, U.2 ^ 2 / 2 + vascularPressure P_ext β A₀ U.1 / ρ)
theorem velocityFlux_def (ρ P_ext β A₀ : ℝ) (U : ℝ × ℝ) : velocityFlux ρ P_ext β A₀ U =
      (U.1 * U.2, U.2 ^ 2 / 2 + vascularPressure P_ext β A₀ U.1 / ρ) := rfl
@[simp, grind =] theorem velocityFlux_fst (ρ P_ext β A₀ : ℝ) (U : ℝ × ℝ) :
    (velocityFlux ρ P_ext β A₀ U).1 = U.1 * U.2 := rfl
@[simp, grind =] theorem velocityFlux_snd (ρ P_ext β A₀ : ℝ) (U : ℝ × ℝ) :
    (velocityFlux ρ P_ext β A₀ U).2 = U.2 ^ 2 / 2 + vascularPressure P_ext β A₀ U.1 / ρ := rfl

/-- Source vector `S(A, u) = (0, S_v(A, A u) / A)` in `(A, u)` velocity variables. -/
noncomputable def velocitySource (S_v : ℝ → ℝ → ℝ) (U : ℝ × ℝ) : ℝ × ℝ :=
  (0, S_v U.1 (U.1 * U.2) / U.1)
theorem velocitySource_def (S_v : ℝ → ℝ → ℝ) (U : ℝ × ℝ) :
    velocitySource S_v U = (0, S_v U.1 (U.1 * U.2) / U.1) := rfl
@[simp, grind =] theorem velocitySource_fst (S_v : ℝ → ℝ → ℝ) (U : ℝ × ℝ) :
    (velocitySource S_v U).1 = 0 := rfl
@[simp, grind =] theorem velocitySource_snd (S_v : ℝ → ℝ → ℝ) (U : ℝ × ℝ) :
    (velocitySource S_v U).2 = S_v U.1 (U.1 * U.2) / U.1 := rfl

/-- System Jacobian matrix `DF(A, u)` of `Hemodynamics.velocityFlux` (`α = 1`). -/
noncomputable def velocityJacobian (ρ β : ℝ) (U : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![U.2, U.1], ![β / (2 * ρ * √U.1), U.2]]
theorem velocityJacobian_def (ρ β : ℝ) (U : ℝ × ℝ) :
    velocityJacobian ρ β U = Matrix.of ![![U.2, U.1], ![β / (2 * ρ * √U.1), U.2]] := rfl
@[simp, grind =] theorem velocityJacobian_zero_zero (ρ β : ℝ) (U : ℝ × ℝ) :
    velocityJacobian ρ β U 0 0 = U.2 := rfl
@[simp, grind =] theorem velocityJacobian_zero_one (ρ β : ℝ) (U : ℝ × ℝ) :
    velocityJacobian ρ β U 0 1 = U.1 := rfl
@[simp, grind =] theorem velocityJacobian_one_zero (ρ β : ℝ) (U : ℝ × ℝ) :
    velocityJacobian ρ β U 1 0 = β / (2 * ρ * √U.1) := rfl
@[simp, grind =] theorem velocityJacobian_one_one (ρ β : ℝ) (U : ℝ × ℝ) :
    velocityJacobian ρ β U 1 1 = U.2 := rfl

private lemma rpow_quarter_sq_mul_sqrt_sq {A ρ β : ℝ} (hA : 0 < A) (hρ : 0 < ρ) (hβ : 0 ≤ β) :
    (A ^ (1 / 4 : ℝ) * √(β / (2 * ρ))) ^ 2 = β * √A / (2 * ρ) := by
  have hq : (A ^ (1 / 4 : ℝ)) ^ 2 = √A := by
    rw [sq, ← Real.rpow_add hA, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  rw [mul_pow, hq, Real.sq_sqrt (div_nonneg hβ (by positivity))]; ring

/-- Characteristic roots of `Hemodynamics.velocityJacobian` for `0 < U.1`, `0 < ρ`, and `0 ≤ β`. -/
theorem det_velocityJacobian_sub_smul_one_eq_zero_iff {ρ β : ℝ} {U : ℝ × ℝ}
    (hU : 0 < U.1) (hρ : 0 < ρ) (hβ : 0 ≤ β) (μ : ℝ) :
    (velocityJacobian ρ β U - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 ↔
      μ = U.2 - U.1 ^ (1 / 4 : ℝ) * √(β / (2 * ρ)) ∨
        μ = U.2 + U.1 ^ (1 / 4 : ℝ) * √(β / (2 * ρ)) := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne,
    ne_eq, Fin.isValue, zero_ne_one, one_ne_zero, not_false_eq_true, smul_eq_mul, mul_one,
    mul_zero, sub_zero, velocityJacobian_zero_zero, velocityJacobian_zero_one,
    velocityJacobian_one_zero, velocityJacobian_one_one]
  have hsqrt_ne : √U.1 ≠ 0 := (Real.sqrt_pos.mpr hU).ne'
  have hprod : U.1 * (β / (2 * ρ * √U.1)) = β * √U.1 / (2 * ρ) := by
    have hdiv : U.1 / √U.1 = √U.1 := by
      nth_rw 1 [← Real.mul_self_sqrt hU.le]; exact mul_div_cancel_right₀ _ hsqrt_ne
    calc U.1 * (β / (2 * ρ * √U.1)) = β * (U.1 / √U.1) / (2 * ρ) := by ring
      _ = β * √U.1 / (2 * ρ) := by rw [hdiv]
  let c := U.1 ^ (1 / 4 : ℝ) * √(β / (2 * ρ))
  have hcsq : c ^ 2 = β * √U.1 / (2 * ρ) := rpow_quarter_sq_mul_sqrt_sq hU hρ hβ
  have hdet : (U.2 - μ) * (U.2 - μ) - U.1 * (β / (2 * ρ * √U.1)) =
      (μ - (U.2 - c)) * (μ - (U.2 + c)) := by rw [hprod, ← hcsq]; ring
  rw [hdet, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Slower velocity-form characteristic speed coincides with `waveSpeedMinus 1 ρ β (A, A * u)`. -/
theorem waveSpeedMinus_one_flow_eq {ρ β : ℝ} {U : ℝ × ℝ}
    (hU : 0 < U.1) (hρ : 0 < ρ) (hβ : 0 ≤ β) : waveSpeedMinus 1 ρ β (U.1, U.1 * U.2) =
      U.2 - U.1 ^ (1 / 4 : ℝ) * √(β / (2 * ρ)) := by
  rw [waveSpeedMinus_def, waveSpeedDiscriminant_one, mul_div_cancel_left₀ U.2 hU.ne', one_mul,
    ← rpow_quarter_sq_mul_sqrt_sq hU hρ hβ,
    Real.sqrt_sq (mul_nonneg (Real.rpow_nonneg hU.le _) (Real.sqrt_nonneg _))]

/-- Faster velocity-form characteristic speed coincides with `waveSpeedPlus 1 ρ β (A, A * u)`. -/
theorem waveSpeedPlus_one_flow_eq {ρ β : ℝ} {U : ℝ × ℝ}
    (hU : 0 < U.1) (hρ : 0 < ρ) (hβ : 0 ≤ β) : waveSpeedPlus 1 ρ β (U.1, U.1 * U.2) =
      U.2 + U.1 ^ (1 / 4 : ℝ) * √(β / (2 * ρ)) := by
  rw [waveSpeedPlus_def, waveSpeedDiscriminant_one, mul_div_cancel_left₀ U.2 hU.ne', one_mul,
    ← rpow_quarter_sq_mul_sqrt_sq hU hρ hβ,
    Real.sqrt_sq (mul_nonneg (Real.rpow_nonneg hU.le _) (Real.sqrt_nonneg _))]

/-- Eigenvalues of `velocityJacobian ρ β (A, u)` coincide with the `α = 1` flow-form wave speeds
at `(A, A * u)`. -/
theorem det_velocityJacobian_eq_zero_iff_waveSpeed_one {ρ β : ℝ} {U : ℝ × ℝ}
    (hU : 0 < U.1) (hρ : 0 < ρ) (hβ : 0 ≤ β) (μ : ℝ) :
    (velocityJacobian ρ β U - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 ↔
      μ = waveSpeedMinus 1 ρ β (U.1, U.1 * U.2) ∨
        μ = waveSpeedPlus 1 ρ β (U.1, U.1 * U.2) := by
  rw [det_velocityJacobian_sub_smul_one_eq_zero_iff hU hρ hβ,
    waveSpeedMinus_one_flow_eq hU hρ hβ, waveSpeedPlus_one_flow_eq hU hρ hβ]

/-- Semi-implicit finite-difference approximation of the Voigt--Kelvin viscoelastic diffusion term.
-/
noncomputable def viscoelasticDiffTerm (dx γ ρ A₀ : ℝ) (A_n QNext : ℤ → ℝ) (j : ℤ) : ℝ :=
  (γ * √Real.pi * A_n j / (2 * ρ * √A₀ ^ 3)) *
    ((QNext (j + 1) - 2 * QNext j + QNext (j - 1)) / dx ^ 2)
theorem viscoelasticDiffTerm_def (dx γ ρ A₀ : ℝ) (A_n QNext : ℤ → ℝ) (j : ℤ) :
    viscoelasticDiffTerm dx γ ρ A₀ A_n QNext j = (γ * √Real.pi * A_n j / (2 * ρ * √A₀ ^ 3)) *
      ((QNext (j + 1) - 2 * QNext j + QNext (j - 1)) / dx ^ 2) := rfl
@[simp, grind =] theorem viscoelasticDiffTerm_zero_gamma (dx ρ A₀ : ℝ) (A_n QNext : ℤ → ℝ)
    (j : ℤ) : viscoelasticDiffTerm dx 0 ρ A₀ A_n QNext j = 0 := by simp [viscoelasticDiffTerm_def]

/-- `N × N` linear system matrix representing `(I - Δt D_visc)` on `N` interior cells. -/
noncomputable def viscoelasticSystemMatrix {N : ℕ} (dt dx γ ρ A₀ : ℝ)
    (A_n : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    let σ := dt * γ * √Real.pi * A_n i / (2 * ρ * √A₀ ^ 3 * dx ^ 2)
    if i = j then 1 + 2 * σ else if ((i : ℤ) - (j : ℤ)).natAbs = 1 then -σ else 0
theorem viscoelasticSystemMatrix_def {N : ℕ} (dt dx γ ρ A₀ : ℝ) (A_n : Fin N → ℝ) :
    viscoelasticSystemMatrix dt dx γ ρ A₀ A_n = Matrix.of fun i j ↦
      let σ := dt * γ * √Real.pi * A_n i / (2 * ρ * √A₀ ^ 3 * dx ^ 2)
      if i = j then 1 + 2 * σ else if ((i : ℤ) - (j : ℤ)).natAbs = 1 then -σ else 0 := rfl
@[simp, grind =] theorem viscoelasticSystemMatrix_diag {N : ℕ} (dt dx γ ρ A₀ : ℝ)
    (A_n : Fin N → ℝ) (i : Fin N) : viscoelasticSystemMatrix dt dx γ ρ A₀ A_n i i =
      1 + 2 * (dt * γ * √Real.pi * A_n i / (2 * ρ * √A₀ ^ 3 * dx ^ 2)) := by
  simp [viscoelasticSystemMatrix_def]

/-- Every viscoelastic semi-implicit system matrix is tridiagonal (`Matrix.IsTridiagonal`). -/
theorem isTridiagonal_viscoelasticSystemMatrix {N : ℕ} (dt dx γ ρ A₀ : ℝ) (A_n : Fin N → ℝ) :
    (viscoelasticSystemMatrix dt dx γ ρ A₀ A_n).IsTridiagonal := by
  rw [Matrix.isTridiagonal_iff_natAbs]; intro i j hij
  have hne : i ≠ j := fun h ↦ by subst h; simp at hij
  simp [viscoelasticSystemMatrix_def, hne, show ((i : ℤ) - (j : ℤ)).natAbs ≠ 1 by omega]

/-- Row-wise operator identity on interior cells (`0 < i.val`, `i.val + 1 < N`) connecting
`viscoelasticSystemMatrix.mulVec` to `QNext_i - Δt * viscoelasticDiffTerm`. -/
theorem viscoelasticSystemMatrix_mulVec_eq_sub_viscoelasticDiffTerm {N : ℕ}
    (dt dx γ ρ A₀ : ℝ) (A_ext Q_ext : ℤ → ℝ) {i : Fin N}
    (hi0 : 0 < i.val) (hiN : i.val + 1 < N) :
    ((viscoelasticSystemMatrix dt dx γ ρ A₀ (fun k ↦ A_ext k.val)).mulVec
        (fun k ↦ Q_ext k.val)) i =
      Q_ext i.val - dt * viscoelasticDiffTerm dx γ ρ A₀ A_ext Q_ext i.val := by
  let iPrev : Fin N := ⟨i.val - 1, by omega⟩
  let iNext : Fin N := ⟨i.val + 1, hiN⟩
  have hne_pi : iPrev ≠ i := Fin.ne_of_val_ne (by dsimp [iPrev]; omega)
  have hne_pn : iPrev ≠ iNext := Fin.ne_of_val_ne (by dsimp [iPrev, iNext]; omega)
  have hne_in : i ≠ iNext := Fin.ne_of_val_ne (by dsimp [iNext]; omega)
  change (∑ j : Fin N,
      viscoelasticSystemMatrix dt dx γ ρ A₀ (fun k ↦ A_ext k.val) i j * Q_ext j.val) = _
  rw [← Finset.sum_subset (Finset.subset_univ ({iPrev, i, iNext} : Finset (Fin N)))]
  · rw [Finset.sum_insert (by simp [hne_pi, hne_pn]),
      Finset.sum_insert (by simp [hne_in]), Finset.sum_singleton]
    have hna1 : ((i : ℤ) - (iPrev : ℤ)).natAbs = 1 := by dsimp [iPrev]; omega
    have hna2 : ((i : ℤ) - (iNext : ℤ)).natAbs = 1 := by dsimp [iNext]; omega
    have hz1 : (iPrev.val : ℤ) = (i.val : ℤ) - 1 := by dsimp [iPrev]; omega
    have hz2 : (iNext.val : ℤ) = (i.val : ℤ) + 1 := by simp [iNext]
    simp only [viscoelasticSystemMatrix_def, Matrix.of_apply, hne_pi.symm, hne_in, hna1, hna2,
      ↓reduceIte]
    rw [hz1, hz2, viscoelasticDiffTerm_def]; ring
  · intro j _ hjS
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjS
    have hna : ((i : ℤ) - (j : ℤ)).natAbs ≠ 1 := by
      have := Fin.ext_iff.not.mp hjS.1; have := Fin.ext_iff.not.mp hjS.2.2
      dsimp [iPrev, iNext] at *; omega
    simp [viscoelasticSystemMatrix_def, Ne.symm hjS.2.1, hna]

/-- Strict row diagonal dominance of `Hemodynamics.viscoelasticSystemMatrix` whenever `0 ≤ dt`,
`0 < dx`, `0 ≤ γ`, `0 < ρ`, `0 < A₀`, and `∀ k, 0 ≤ A_n k`. -/
theorem strictRowDiagDom_viscoelasticSystemMatrix {N : ℕ} {dt dx γ ρ A₀ : ℝ}
    {A_n : Fin N → ℝ} (hdt : 0 ≤ dt) (hdx : 0 < dx) (hγ : 0 ≤ γ) (hρ : 0 < ρ) (hA₀ : 0 < A₀)
    (hAn : ∀ k, 0 ≤ A_n k) (i : Fin N) :
    ∑ j ∈ Finset.univ.erase i, |viscoelasticSystemMatrix dt dx γ ρ A₀ A_n i j| <
      |viscoelasticSystemMatrix dt dx γ ρ A₀ A_n i i| := by
  classical
  let σ : ℝ := dt * γ * √Real.pi * A_n i / (2 * ρ * √A₀ ^ 3 * dx ^ 2)
  have hden : 0 < 2 * ρ * √A₀ ^ 3 * dx ^ 2 :=
    mul_pos (mul_pos (mul_pos two_pos hρ) (pow_pos (Real.sqrt_pos.mpr hA₀) 3)) (sq_pos_of_pos hdx)
  have hσ : 0 ≤ σ := div_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg hdt hγ) (Real.sqrt_nonneg _)) (hAn i)) hden.le
  have hdiag : |viscoelasticSystemMatrix dt dx γ ρ A₀ A_n i i| = 1 + 2 * σ := by
    rw [viscoelasticSystemMatrix_diag, abs_of_pos (by linarith)]
  let adj : Finset (Fin N) :=
    (Finset.univ.erase i).filter fun j ↦ ((i : ℤ) - (j : ℤ)).natAbs = 1
  have hsum_eq : ∑ j ∈ Finset.univ.erase i, |viscoelasticSystemMatrix dt dx γ ρ A₀ A_n i j| =
      ∑ _j ∈ adj, σ := by
    rw [← Finset.sum_subset (Finset.filter_subset
      (fun j : Fin N ↦ ((i : ℤ) - (j : ℤ)).natAbs = 1) (Finset.univ.erase i))]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [adj, Finset.mem_filter, Finset.mem_erase] at hj
      simp [viscoelasticSystemMatrix_def, Ne.symm hj.1.1, hj.2, σ, abs_of_nonneg hσ]
    · intro j hjErase hjAdj
      simp only [Finset.mem_filter, hjErase, true_and] at hjAdj
      simp [viscoelasticSystemMatrix_def, Ne.symm (Finset.mem_erase.mp hjErase).1, hjAdj]
  have hcard : adj.card ≤ 2 := by
    let f : Fin N → ℤ := fun j ↦ (j : ℤ)
    have hsub : adj.image f ⊆ {(i : ℤ) - 1, (i : ℤ) + 1} := by
      intro z hz; rcases Finset.mem_image.mp hz with ⟨j, hj, rfl⟩
      simp only [adj, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, f] at hj ⊢; omega
    exact (Finset.card_image_of_injective adj fun a b h ↦ Fin.ext (Int.ofNat.inj h)).symm.trans_le
      ((Finset.card_le_card hsub).trans (Finset.card_insert_le _ _))
  rw [hsum_eq, Finset.sum_const, nsmul_eq_mul, hdiag]
  linarith [mul_le_mul_of_nonneg_right (show (adj.card : ℝ) ≤ 2 by exact_mod_cast hcard) hσ]

private lemma isUnit_det_of_strictRowDiagDom {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hdom : ∀ i : Fin N, ∑ j ∈ Finset.univ.erase i, |M i j| < |M i i|) : IsUnit M.det := by
  cases N with
  | zero => simp
  | succ n =>
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    change Function.Injective M.mulVecLin
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
    obtain ⟨i, _, hi_max⟩ :=
      Finset.exists_max_image Finset.univ (fun k : Fin (n + 1) ↦ |x k|) Finset.univ_nonempty
    have hxi_le : |x i| ≤ 0 := by
      by_contra hpos; push Not at hpos
      have hrow : M i i * x i + ∑ j ∈ Finset.univ.erase i, M i j * x j = 0 := by
        simpa [Matrix.mulVec, dotProduct, Finset.add_sum_erase] using congrFun hx i
      have h1 : |M i i| * |x i| = |∑ j ∈ Finset.univ.erase i, M i j * x j| := by
        rw [← abs_mul, eq_neg_of_add_eq_zero_left hrow, abs_neg]
      have h2 : |∑ j ∈ Finset.univ.erase i, M i j * x j| ≤
          (∑ j ∈ Finset.univ.erase i, |M i j|) * |x i| :=
        calc |∑ j ∈ Finset.univ.erase i, M i j * x j|
            ≤ ∑ j ∈ Finset.univ.erase i, |M i j * x j| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j ∈ Finset.univ.erase i, |M i j| * |x j| :=
              Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
          _ ≤ ∑ j ∈ Finset.univ.erase i, |M i j| * |x i| := Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (hi_max j (Finset.mem_univ j)) (abs_nonneg _)
          _ = (∑ j ∈ Finset.univ.erase i, |M i j|) * |x i| := (Finset.sum_mul _ _ _).symm
      linarith [mul_lt_mul_of_pos_right (hdom i) hpos]
    ext k; exact abs_nonpos_iff.mp ((hi_max k (Finset.mem_univ k)).trans hxi_le)

/-- Nonsingularity (`IsUnit det`) of `Hemodynamics.viscoelasticSystemMatrix`. -/
theorem isUnit_det_viscoelasticSystemMatrix {N : ℕ} {dt dx γ ρ A₀ : ℝ}
    {A_n : Fin N → ℝ} (hdt : 0 ≤ dt) (hdx : 0 < dx) (hγ : 0 ≤ γ) (hρ : 0 < ρ) (hA₀ : 0 < A₀)
    (hAn : ∀ k, 0 ≤ A_n k) : IsUnit (viscoelasticSystemMatrix dt dx γ ρ A₀ A_n).det :=
  isUnit_det_of_strictRowDiagDom
    (strictRowDiagDom_viscoelasticSystemMatrix hdt hdx hγ hρ hA₀ hAn)

/-- Unique linear solvability of `(viscoelasticSystemMatrix dt dx γ ρ A₀ A_n).mulVec QNext = rhs`
for every `rhs` whenever `0 ≤ dt`, `0 < dx`, `0 ≤ γ`, `0 < ρ`, `0 < A₀`, and `∀ k, 0 ≤ A_n k`. -/
theorem existsUnique_mulVec_viscoelasticSystemMatrix {N : ℕ} {dt dx γ ρ A₀ : ℝ}
    {A_n : Fin N → ℝ} (hdt : 0 ≤ dt) (hdx : 0 < dx) (hγ : 0 ≤ γ) (hρ : 0 < ρ) (hA₀ : 0 < A₀)
    (hAn : ∀ k, 0 ≤ A_n k) (rhs : Fin N → ℝ) : ∃! QNext : Fin N → ℝ,
      (viscoelasticSystemMatrix dt dx γ ρ A₀ A_n).mulVec QNext = rhs := by
  let M := viscoelasticSystemMatrix dt dx γ ρ A₀ A_n
  have hdet : IsUnit M.det := isUnit_det_viscoelasticSystemMatrix hdt hdx hγ hρ hA₀ hAn
  refine ⟨M⁻¹.mulVec rhs, ?_, fun y hy ↦ ?_⟩
  · dsimp only; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
  · calc y = (1 : Matrix (Fin N) (Fin N) ℝ).mulVec y := (Matrix.one_mulVec y).symm
      _ = (M⁻¹ * M).mulVec y := by rw [Matrix.nonsing_inv_mul M hdet]
      _ = M⁻¹.mulVec (M.mulVec y) := (Matrix.mulVec_mulVec y M⁻¹ M).symm
      _ = M⁻¹.mulVec rhs := by rw [hy]

end Papers.arxiv_2501_16115.Hemodynamics

end
