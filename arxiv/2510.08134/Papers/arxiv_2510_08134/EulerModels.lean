module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudipta Sahu, Emanuele Macca, Rathan
   Samala, "Semi-Implicit Central scheme for Hyperbolic Systems of Balance Laws with Relaxed
   Source Term", arXiv:2510.08134, https://arxiv.org/abs/2510.08134, DOI:
   https://doi.org/10.1016/j.jcp.2026.115100. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_08134.BalanceLaws
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Euler Equations with Heat Transfer and Stiff Friction (`arXiv:2510.08134`, Sec. 2.4–2.5)

Formalization of Sections 2.4–2.5 of S. Sahu, E. Macca, and R. Samala, *Semi-Implicit Central
scheme for Hyperbolic Systems of Balance Laws with Relaxed Source Term* (`arXiv:2510.08134`,
`manuscript.tex`), under standard Lean axioms.

## Main declarations
- **1D ideal-gas primitive & flux**: `idealGasPressure`, `idealGasEulerFlux`,
  `idealGasEulerFlux_one_eq_mom_add_pressure`, `idealGasEulerFlux_two_eq_enthalpy_vel`.
- **Euler with heat transfer (Sec. 2.4)**: `eulerHeatTemperature`, `eulerHeatRelaxSource`,
  `eulerHeatSource`, `eulerHeatSource_two_eq_fourier`, `IsEulerHeatSolution`,
  `eulerHeatSource_eq_zero_iff`, `eulerHeatEqFlux`, `IsEulerHeatEqSolution`,
  `isEulerHeatEqSolution_iff_eulerHeat_rows`, `isEulerHeatEqSolution_of_isEulerHeatSolution_eq`,
  `eulerHeatIsoWave`, `isEulerHeatSolution_eulerHeatIsoWave`,
  `isEulerHeatEqSolution_eulerHeatIsoWave`, `paperWrongEulerHeatEqFlux`,
  `not_paperWrongEulerHeatEqFlux_eulerHeatIsoWave`.
- **Full & isentropic Euler with stiff friction (Sec. 2.5)**: `eulerFrictionSource`,
  `IsEulerFrictionSolution`, `darcy_mass_diffusion_eq`, `darcy_mass_diffusion_sin_witness`,
  `IsEulerFrictionSolution.darcy_momentum_eq`, `eulerFrictionDampedState`,
  `isEulerFrictionSolution_eulerFrictionDampedState`, `isentropicEulerFlux`,
  `isentropicEulerFrictionSource`, `IsIsentropicEulerFrictionSolution`, `isentropicEulerJacobian`,
  `hasFDerivAt_isentropicEulerFlux`, `linearIndependent_isentropicEulerEigenvectors`,
  `IsIsentropicEulerFrictionSolution.darcy_momentum_eq`, `isentropicFrictionDampedState`,
  `isIsentropicEulerFrictionSolution_isentropicFrictionDampedState`.

## Source correspondence
- `manuscript.tex`, Sec. 2.4 (`\eqref{Euler_heat}`, `\eqref{EulerHeat_relax}`) and Sec. 2.5
  (`\eqref{eulerGas:stiff_Friction}`, `\eqref{eulerGas_isentropic:stiff_friction}`).
-/

public section
namespace Papers.arxiv_2510_08134
noncomputable section
open Set Matrix

private abbrev proj2 (i : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
private lemma hasFDerivAt_eq_of_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' g' : E →L[ℝ] F} {x : E}
    (hf : HasFDerivAt f f' x) (h : ∀ v, f' v = g' v) : HasFDerivAt f g' x :=
  (ContinuousLinearMap.ext h) ▸ hf
private lemma hasDerivAt_eq {f : ℝ → ℝ} {a b s : ℝ} (hf : HasDerivAt f a s) (h : a = b) :
    HasDerivAt f b s := h ▸ hf
private lemma hasDerivAt_vec2 {f : ℝ → Fin 2 → ℝ} {a0 a1 s : ℝ}
    (h0 : HasDerivAt (fun r ↦ f r 0) a0 s) (h1 : HasDerivAt (fun r ↦ f r 1) a1 s) :
    HasDerivAt f ![a0, a1] s := by rw [hasDerivAt_pi]; intro i; fin_cases i <;> assumption
private lemma hasDerivAt_vec3 {f : ℝ → Fin 3 → ℝ} {a0 a1 a2 s : ℝ}
    (h0 : HasDerivAt (fun r ↦ f r 0) a0 s) (h1 : HasDerivAt (fun r ↦ f r 1) a1 s)
    (h2 : HasDerivAt (fun r ↦ f r 2) a2 s) : HasDerivAt f ![a0, a1, a2] s := by
  rw [hasDerivAt_pi]; intro i; fin_cases i <;> assumption
private lemma hasDerivAt_const_of_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {x : ℝ} (h : ∀ y, f y = f x) : HasDerivAt f 0 x :=
  (funext h) ▸ hasDerivAt_const x (f x)
private lemma hasDerivAt_damped_exp (u₀ α t : ℝ) :
    HasDerivAt (fun τ ↦ u₀ * Real.exp (-α * τ)) (-α * (u₀ * Real.exp (-α * t))) t :=
  hasDerivAt_eq (((by simpa using (hasDerivAt_id t).const_mul (-α) :
    HasDerivAt (fun τ ↦ -α * τ) (-α) t).exp).const_mul u₀) (by ring)
private lemma damped_ne_at_one {ρ₀ u₀ α : ℝ} (hρ : 0 < ρ₀) (hα : 0 < α) (hu₀ : u₀ ≠ 0) :
    ρ₀ * (u₀ * Real.exp (-α * 1)) ≠ ρ₀ * (u₀ * Real.exp (-α * 0)) := by
  simp only [mul_one, mul_zero, Real.exp_zero]; intro h
  exact (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)).ne
    (mul_left_cancel₀ (mul_ne_zero hρ.ne' hu₀) (by linarith))
private abbrev balRow {d : ℕ} (F S : (Fin d → ℝ) → (Fin d → ℝ)) (I Ω : Set ℝ)
    (U : ℝ × ℝ → Fin d → ℝ) (i : Fin d) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun τ ↦ U (τ, x) i) t ∧
    DifferentiableAt ℝ (fun y ↦ F (U (t, y)) i) x ∧
    deriv (fun τ ↦ U (τ, x) i) t + deriv (fun y ↦ F (U (t, y)) i) x = S (U (t, x)) i
private lemma bal_fin2_iff {F S : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {I Ω : Set ℝ}
    {W : ℝ × ℝ → Fin 2 → ℝ} :
    IsClassicalBalanceSolution F S I Ω W ↔ balRow F S I Ω W 0 ∧ balRow F S I Ω W 1 := by
  rw [isClassicalBalanceSolution_iff_component]
  exact ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption⟩
private lemma bal_fin3_iff {F S : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {I Ω : Set ℝ}
    {U : ℝ × ℝ → Fin 3 → ℝ} : IsClassicalBalanceSolution F S I Ω U ↔
      balRow F S I Ω U 0 ∧ balRow F S I Ω U 1 ∧ balRow F S I Ω U 2 := by
  rw [isClassicalBalanceSolution_iff_component]
  exact ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩
/-! ### 1. 1D Ideal-Gas Primitive and Flux Layer -/
section IdealGas
/-- Ideal-gas pressure `p = (γ - 1) (ρ E - (ρ u)^2 / (2 ρ))` for `U = ![ρ, ρ u, ρ E]`. -/
def idealGasPressure (γ : ℝ) (U : Fin 3 → ℝ) : ℝ := (γ - 1) * (U 2 - U 1 ^ 2 / (2 * U 0))
/-- 1D ideal-gas Euler flux vector `F(U)` on conservative variables `U = ![ρ, ρ u, ρ E]`. -/
def idealGasEulerFlux (γ : ℝ) (U : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![U 1, (1 - (γ - 1) / 2) * (U 1 ^ 2 / U 0) + (γ - 1) * U 2,
    (U 1 / U 0) * (γ * U 2 - ((γ - 1) / 2) * (U 1 ^ 2 / U 0))]
section
variable (γ : ℝ) (U : Fin 3 → ℝ)
theorem idealGasPressure_def : idealGasPressure γ = fun U ↦ (γ - 1) * (U 2 - U 1 ^ 2 / (2 * U 0)) :=
  (rfl)
@[simp, grind =] theorem idealGasPressure_apply :
    idealGasPressure γ U = (γ - 1) * (U 2 - U 1 ^ 2 / (2 * U 0)) := (rfl)
theorem idealGasEulerFlux_def : idealGasEulerFlux γ U =
    ![U 1, (1 - (γ - 1) / 2) * (U 1 ^ 2 / U 0) + (γ - 1) * U 2,
      (U 1 / U 0) * (γ * U 2 - ((γ - 1) / 2) * (U 1 ^ 2 / U 0))] := (rfl)
@[simp, grind =] theorem idealGasEulerFlux_zero : idealGasEulerFlux γ U 0 = U 1 := (rfl)
@[simp, grind =] theorem idealGasEulerFlux_one :
    idealGasEulerFlux γ U 1 = (1 - (γ - 1) / 2) * (U 1 ^ 2 / U 0) + (γ - 1) * U 2 := (rfl)
@[simp, grind =] theorem idealGasEulerFlux_two : idealGasEulerFlux γ U 2 =
    (U 1 / U 0) * (γ * U 2 - ((γ - 1) / 2) * (U 1 ^ 2 / U 0)) := (rfl)
end
/-- Equivalence of momentum flux component `idealGasEulerFlux γ U 1` with `ρ u^2 + p`. -/
theorem idealGasEulerFlux_one_eq_mom_add_pressure {γ : ℝ} {U : Fin 3 → ℝ} (hU : U 0 ≠ 0) :
    idealGasEulerFlux γ U 1 = U 0 * (U 1 / U 0) ^ 2 + idealGasPressure γ U := by
  simp only [idealGasEulerFlux_one, idealGasPressure_apply]; field_simp [hU]; ring
/-- Equivalence of energy flux component `idealGasEulerFlux γ U 2` with `(ρ E + p) u`. -/
theorem idealGasEulerFlux_two_eq_enthalpy_vel {γ : ℝ} {U : Fin 3 → ℝ} (hU : U 0 ≠ 0) :
    idealGasEulerFlux γ U 2 = (U 2 + idealGasPressure γ U) * (U 1 / U 0) := by
  simp only [idealGasEulerFlux_two, idealGasPressure_apply]; field_simp [hU]; ring
end IdealGas

/-! ### 2. Euler Equations with Heat Transfer Model (Section 2.4) -/

section EulerHeatModel
/-- Gas temperature `T = (ρ E - (ρ u)^2 / (2 ρ)) / (cᵥ ρ)` in conservative variables. -/
def eulerHeatTemperature (cᵥ : ℝ) (U : Fin 3 → ℝ) : ℝ := (U 2 - U 1 ^ 2 / (2 * U 0)) / (cᵥ * U 0)
/-- Unscaled thermal relaxation source `[0, 0, ρ T₀ - (ρ E - (ρ u)^2 / (2 ρ)) / cᵥ]^T`. -/
def eulerHeatRelaxSource (cᵥ T₀ : ℝ) (U : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![0, 0, U 0 * T₀ - (U 2 - U 1 ^ 2 / (2 * U 0)) / cᵥ]
/-- Stiff heat-transfer relaxation source `S(U, ε) = ε⁻¹ • eulerHeatRelaxSource cᵥ T₀ U`. -/
def eulerHeatSource (cᵥ T₀ ε : ℝ) (U : Fin 3 → ℝ) : Fin 3 → ℝ := ε⁻¹ • eulerHeatRelaxSource cᵥ T₀ U
section
variable (cᵥ T₀ ε : ℝ) (U : Fin 3 → ℝ)
theorem eulerHeatTemperature_def :
    eulerHeatTemperature cᵥ = fun U ↦ (U 2 - U 1 ^ 2 / (2 * U 0)) / (cᵥ * U 0) := (rfl)
@[simp, grind =] theorem eulerHeatTemperature_apply :
    eulerHeatTemperature cᵥ U = (U 2 - U 1 ^ 2 / (2 * U 0)) / (cᵥ * U 0) := (rfl)
theorem eulerHeatRelaxSource_def : eulerHeatRelaxSource cᵥ T₀ U =
    ![0, 0, U 0 * T₀ - (U 2 - U 1 ^ 2 / (2 * U 0)) / cᵥ] := (rfl)
theorem eulerHeatSource_def :
    eulerHeatSource cᵥ T₀ ε U = ε⁻¹ • eulerHeatRelaxSource cᵥ T₀ U := (rfl)
@[simp, grind =] theorem eulerHeatRelaxSource_zero : eulerHeatRelaxSource cᵥ T₀ U 0 = 0 := (rfl)
@[simp, grind =] theorem eulerHeatRelaxSource_one : eulerHeatRelaxSource cᵥ T₀ U 1 = 0 := (rfl)
@[simp, grind =] theorem eulerHeatRelaxSource_two :
    eulerHeatRelaxSource cᵥ T₀ U 2 = U 0 * T₀ - (U 2 - U 1 ^ 2 / (2 * U 0)) / cᵥ := (rfl)
@[simp, grind =] theorem eulerHeatSource_zero : eulerHeatSource cᵥ T₀ ε U 0 = 0 := by
  simp [eulerHeatSource_def]
@[simp, grind =] theorem eulerHeatSource_one : eulerHeatSource cᵥ T₀ ε U 1 = 0 := by
  simp [eulerHeatSource_def]
@[simp, grind =] theorem eulerHeatSource_two :
    eulerHeatSource cᵥ T₀ ε U 2 = ε⁻¹ * (U 0 * T₀ - (U 2 - U 1 ^ 2 / (2 * U 0)) / cᵥ) := (rfl)
end
/-- Equivalence of the energy source component with Fourier heat exchange `-ε⁻¹ ρ (T - T₀)`. -/
theorem eulerHeatSource_two_eq_fourier {cᵥ T₀ ε : ℝ} {U : Fin 3 → ℝ} (hc : cᵥ ≠ 0) (hU : U 0 ≠ 0) :
    -ε⁻¹ * U 0 * (eulerHeatTemperature cᵥ U - T₀) = eulerHeatSource cᵥ T₀ ε U 2 := by
  simp only [eulerHeatTemperature_apply, eulerHeatSource_two]; field_simp [hc, hU]; ring
/-- Classical solution of the 1D Euler equations with heat transfer (`1 < γ`, `0 < cᵥ`,
`0 < ρ`, `0 < p` on `I × Ω`). -/
def IsEulerHeatSolution (γ cᵥ T₀ ε : ℝ) (I Ω : Set ℝ) (U : ℝ × ℝ → Fin 3 → ℝ) : Prop :=
  1 < γ ∧ 0 < cᵥ ∧ (∀ t ∈ I, ∀ x ∈ Ω, 0 < U (t, x) 0 ∧ 0 < idealGasPressure γ (U (t, x))) ∧
    IsClassicalBalanceSolution (idealGasEulerFlux γ) (eulerHeatSource cᵥ T₀ ε) I Ω U
theorem isEulerHeatSolution_def (γ cᵥ T₀ ε : ℝ) (I Ω : Set ℝ) (U : ℝ × ℝ → Fin 3 → ℝ) :
    IsEulerHeatSolution γ cᵥ T₀ ε I Ω U = (1 < γ ∧ 0 < cᵥ ∧
      (∀ t ∈ I, ∀ x ∈ Ω, 0 < U (t, x) 0 ∧ 0 < idealGasPressure γ (U (t, x))) ∧
      IsClassicalBalanceSolution (idealGasEulerFlux γ) (eulerHeatSource cᵥ T₀ ε) I Ω U) := (rfl)
@[simp, grind =] theorem isEulerHeatSolution_iff {γ cᵥ T₀ ε : ℝ} {I Ω : Set ℝ}
    {U : ℝ × ℝ → Fin 3 → ℝ} : IsEulerHeatSolution γ cᵥ T₀ ε I Ω U ↔ 1 < γ ∧ 0 < cᵥ ∧
      (∀ t ∈ I, ∀ x ∈ Ω, 0 < U (t, x) 0 ∧ 0 < idealGasPressure γ (U (t, x))) ∧
      IsClassicalBalanceSolution (idealGasEulerFlux γ) (eulerHeatSource cᵥ T₀ ε) I Ω U := (Iff.rfl)
/-- Domain monotonicity for `IsEulerHeatSolution`. -/
theorem IsEulerHeatSolution.mono {γ cᵥ T₀ ε : ℝ} {I₁ I₂ Ω₁ Ω₂ : Set ℝ} {U : ℝ × ℝ → Fin 3 → ℝ}
    (h : IsEulerHeatSolution γ cᵥ T₀ ε I₂ Ω₂ U) (hI : I₁ ⊆ I₂) (hΩ : Ω₁ ⊆ Ω₂) :
    IsEulerHeatSolution γ cᵥ T₀ ε I₁ Ω₁ U :=
  ⟨h.1, h.2.1, fun t ht x hx ↦ h.2.2.1 t (hI ht) x (hΩ hx), h.2.2.2.mono hI hΩ⟩
/-- Strict density positivity projection for `IsEulerHeatSolution`. -/
theorem IsEulerHeatSolution.density_pos {γ cᵥ T₀ ε : ℝ} {I Ω : Set ℝ} {U : ℝ × ℝ → Fin 3 → ℝ}
    (h : IsEulerHeatSolution γ cᵥ T₀ ε I Ω U) {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω) :
    0 < U (t, x) 0 := (h.2.2.1 t ht x hx).1
/-- Explicit three-equation PDE characterization of `IsEulerHeatSolution`. -/
theorem isEulerHeatSolution_iff_pde {γ cᵥ T₀ ε : ℝ} {I Ω : Set ℝ} {U : ℝ × ℝ → Fin 3 → ℝ} :
    IsEulerHeatSolution γ cᵥ T₀ ε I Ω U ↔ 1 < γ ∧ 0 < cᵥ ∧
      (∀ t ∈ I, ∀ x ∈ Ω, 0 < U (t, x) 0 ∧ 0 < idealGasPressure γ (U (t, x))) ∧
      (∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun τ ↦ U (τ, x) 0) t ∧
        DifferentiableAt ℝ (fun y ↦ U (t, y) 1) x ∧
        deriv (fun τ ↦ U (τ, x) 0) t + deriv (fun y ↦ U (t, y) 1) x = 0) ∧
      (∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun τ ↦ U (τ, x) 1) t ∧
        DifferentiableAt ℝ (fun y ↦ idealGasEulerFlux γ (U (t, y)) 1) x ∧
        deriv (fun τ ↦ U (τ, x) 1) t + deriv (fun y ↦ idealGasEulerFlux γ (U (t, y)) 1) x = 0) ∧
      (∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun τ ↦ U (τ, x) 2) t ∧
        DifferentiableAt ℝ (fun y ↦ idealGasEulerFlux γ (U (t, y)) 2) x ∧
        deriv (fun τ ↦ U (τ, x) 2) t + deriv (fun y ↦ idealGasEulerFlux γ (U (t, y)) 2) x =
          (U (t, x) 0 * T₀ - (U (t, x) 2 - U (t, x) 1 ^ 2 / (2 * U (t, x) 0)) / cᵥ) / ε) := by
  simp only [isEulerHeatSolution_iff, bal_fin3_iff, balRow, idealGasEulerFlux_zero,
    eulerHeatSource_zero, eulerHeatSource_one, eulerHeatSource_two, div_eq_mul_inv, mul_comm]
/-- Equilibrium manifold of the heat-transfer source (`0 < cᵥ`, `0 < ε`). -/
theorem eulerHeatSource_eq_zero_iff {cᵥ T₀ ε : ℝ} (hc : 0 < cᵥ) (hε : 0 < ε) {U : Fin 3 → ℝ} :
    eulerHeatSource cᵥ T₀ ε U = 0 ↔ U 2 = cᵥ * U 0 * T₀ + U 1 ^ 2 / (2 * U 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h2 := congr_fun h 2
    simp only [eulerHeatSource_two, Pi.zero_apply, mul_eq_zero, inv_eq_zero] at h2
    linarith [(div_eq_iff hc.ne').mp (sub_eq_zero.mp (h2.resolve_left hε.ne')).symm]
  · ext i; fin_cases i <;> [simp; simp;
      (simp only [Fin.reduceFinMk, Fin.isValue, eulerHeatSource_two, Pi.zero_apply];
        rw [h]; field_simp [hc.ne']; ring)]
/-- Corrected equilibrium isothermal Euler flux `![ρ u, (ρ u)^2 / ρ + (γ - 1) cᵥ ρ T₀]`. -/
def eulerHeatEqFlux (γ cᵥ T₀ : ℝ) (W : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![W 1, W 1 ^ 2 / W 0 + (γ - 1) * cᵥ * W 0 * T₀]
section
variable (γ cᵥ T₀ : ℝ) (W : Fin 2 → ℝ)
theorem eulerHeatEqFlux_def :
    eulerHeatEqFlux γ cᵥ T₀ W = ![W 1, W 1 ^ 2 / W 0 + (γ - 1) * cᵥ * W 0 * T₀] := (rfl)
@[simp, grind =] theorem eulerHeatEqFlux_zero : eulerHeatEqFlux γ cᵥ T₀ W 0 = W 1 := (rfl)
@[simp, grind =] theorem eulerHeatEqFlux_one :
    eulerHeatEqFlux γ cᵥ T₀ W 1 = W 1 ^ 2 / W 0 + (γ - 1) * cᵥ * W 0 * T₀ := (rfl)
end
/-- Classical solution of the reduced isothermal Euler conservation system with positive density. -/
def IsEulerHeatEqSolution (γ cᵥ T₀ : ℝ) (I Ω : Set ℝ) (W : ℝ × ℝ → Fin 2 → ℝ) : Prop :=
  (∀ t ∈ I, ∀ x ∈ Ω, 0 < W (t, x) 0) ∧
    IsClassicalConservationSystem (eulerHeatEqFlux γ cᵥ T₀) I Ω W
theorem isEulerHeatEqSolution_def (γ cᵥ T₀ : ℝ) (I Ω : Set ℝ) (W : ℝ × ℝ → Fin 2 → ℝ) :
    IsEulerHeatEqSolution γ cᵥ T₀ I Ω W = ((∀ t ∈ I, ∀ x ∈ Ω, 0 < W (t, x) 0) ∧
      IsClassicalConservationSystem (eulerHeatEqFlux γ cᵥ T₀) I Ω W) := (rfl)
@[simp, grind =] theorem isEulerHeatEqSolution_iff {γ cᵥ T₀ : ℝ} {I Ω : Set ℝ}
    {W : ℝ × ℝ → Fin 2 → ℝ} : IsEulerHeatEqSolution γ cᵥ T₀ I Ω W ↔
      (∀ t ∈ I, ∀ x ∈ Ω, 0 < W (t, x) 0) ∧
        IsClassicalConservationSystem (eulerHeatEqFlux γ cᵥ T₀) I Ω W := (Iff.rfl)
/-- Domain monotonicity for `IsEulerHeatEqSolution`. -/
theorem IsEulerHeatEqSolution.mono {γ cᵥ T₀ : ℝ} {I₁ I₂ Ω₁ Ω₂ : Set ℝ} {W : ℝ × ℝ → Fin 2 → ℝ}
    (h : IsEulerHeatEqSolution γ cᵥ T₀ I₂ Ω₂ W) (hI : I₁ ⊆ I₂) (hΩ : Ω₁ ⊆ Ω₂) :
    IsEulerHeatEqSolution γ cᵥ T₀ I₁ Ω₁ W :=
  ⟨fun t ht x hx ↦ h.1 t (hI ht) x (hΩ hx), h.2.mono hI hΩ⟩
/-- Equivalence between rows 0–1 of full Euler on equilibrium and `IsEulerHeatEqSolution`. -/
theorem isEulerHeatEqSolution_iff_eulerHeat_rows {γ cᵥ T₀ ε : ℝ} {I Ω : Set ℝ}
    {W : ℝ × ℝ → Fin 2 → ℝ} {U : ℝ × ℝ → Fin 3 → ℝ}
    (hU : ∀ q, U q = ![W q 0, W q 1, cᵥ * W q 0 * T₀ + W q 1 ^ 2 / (2 * W q 0)]) :
    ((∀ t ∈ I, ∀ x ∈ Ω, 0 < U (t, x) 0) ∧
      (∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun τ ↦ U (τ, x) 0) t ∧
        DifferentiableAt ℝ (fun y ↦ idealGasEulerFlux γ (U (t, y)) 0) x ∧
        deriv (fun τ ↦ U (τ, x) 0) t + deriv (fun y ↦ idealGasEulerFlux γ (U (t, y)) 0) x =
          eulerHeatSource cᵥ T₀ ε (U (t, x)) 0) ∧
      (∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun τ ↦ U (τ, x) 1) t ∧
        DifferentiableAt ℝ (fun y ↦ idealGasEulerFlux γ (U (t, y)) 1) x ∧
        deriv (fun τ ↦ U (τ, x) 1) t + deriv (fun y ↦ idealGasEulerFlux γ (U (t, y)) 1) x =
          eulerHeatSource cᵥ T₀ ε (U (t, x)) 1)) ↔
      IsEulerHeatEqSolution γ cᵥ T₀ I Ω W := by
  rw [isEulerHeatEqSolution_iff, ← isClassicalBalanceSolution_zero_iff, bal_fin2_iff]
  have ht0 (x : ℝ) : (fun τ ↦ U (τ, x) 0) = fun τ ↦ W (τ, x) 0 := funext fun τ ↦ by rw [hU]; rfl
  have ht1 (x : ℝ) : (fun τ ↦ U (τ, x) 1) = fun τ ↦ W (τ, x) 1 := funext fun τ ↦ by rw [hU]; rfl
  have hx0 (t : ℝ) : (fun y ↦ idealGasEulerFlux γ (U (t, y)) 0) =
      fun y ↦ eulerHeatEqFlux γ cᵥ T₀ (W (t, y)) 0 := funext fun y ↦ by rw [hU]; rfl
  have hx1 (t : ℝ) : (fun y ↦ idealGasEulerFlux γ (U (t, y)) 1) =
      fun y ↦ eulerHeatEqFlux γ cᵥ T₀ (W (t, y)) 1 := funext fun y ↦ by
    rw [hU]; simp only [idealGasEulerFlux_one, eulerHeatEqFlux_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    rw [show W (t, y) 1 ^ 2 / (2 * W (t, y) 0) = (W (t, y) 1 ^ 2 / W (t, y) 0) / 2 from by
      rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring]; ring
  have hpos : (∀ t ∈ I, ∀ x ∈ Ω, 0 < U (t, x) 0) ↔ (∀ t ∈ I, ∀ x ∈ Ω, 0 < W (t, x) 0) :=
    forall₂_congr fun t _ ↦ forall₂_congr fun x _ ↦ by rw [hU]; rfl
  simp only [balRow, ht0, ht1, hx0, hx1, eulerHeatSource_zero, eulerHeatSource_one, Pi.zero_apply,
    hpos]
/-- Forward relaxation reduction from full Euler heat-transfer solutions on equilibrium. -/
theorem isEulerHeatEqSolution_of_isEulerHeatSolution_eq {γ cᵥ T₀ ε : ℝ} (hε : 0 < ε)
    {I Ω : Set ℝ} {U : ℝ × ℝ → Fin 3 → ℝ} (hsol : IsEulerHeatSolution γ cᵥ T₀ ε I Ω U)
    (heq : ∀ q, eulerHeatSource cᵥ T₀ ε (U q) = 0) :
    IsEulerHeatEqSolution γ cᵥ T₀ I Ω (fun q ↦ ![U q 0, U q 1]) := by
  have hU : ∀ q, U q = ![U q 0, U q 1, cᵥ * U q 0 * T₀ + U q 1 ^ 2 / (2 * U q 0)] := fun q ↦ by
    ext i; fin_cases i <;> [rfl; rfl; exact (eulerHeatSource_eq_zero_iff hsol.2.1 hε).mp (heq q)]
  have hbal := bal_fin3_iff.mp hsol.2.2.2
  exact (isEulerHeatEqSolution_iff_eulerHeat_rows (ε := ε) hU).mp
    ⟨fun t ht x hx ↦ hsol.density_pos ht hx, hbal.1, hbal.2.1⟩
/-- Global `C^∞` accelerating isothermal equilibrium wave with `c² = (γ - 1) cᵥ T₀`,
`θ(t, x) = x - t + c² t² / 2`, `ρ = exp θ`, `u(t) = 1 - c² t`, `ρ E = (cᵥ T₀ + u² / 2) ρ`. -/
def eulerHeatIsoWave (γ cᵥ T₀ : ℝ) (q : ℝ × ℝ) : Fin 3 → ℝ :=
  let cSq := (γ - 1) * cᵥ * T₀; let u := 1 - cSq * q.1
  let ρ := Real.exp (q.2 - q.1 + (1 / 2 : ℝ) * cSq * q.1 ^ 2)
  ![ρ, ρ * u, (cᵥ * T₀ + (1 / 2 : ℝ) * u ^ 2) * ρ]
section
variable (γ cᵥ T₀ : ℝ) (q : ℝ × ℝ)
theorem eulerHeatIsoWave_def : eulerHeatIsoWave γ cᵥ T₀ = fun q ↦
    let cSq := (γ - 1) * cᵥ * T₀; let u := 1 - cSq * q.1
    let ρ := Real.exp (q.2 - q.1 + (1 / 2 : ℝ) * cSq * q.1 ^ 2)
    ![ρ, ρ * u, (cᵥ * T₀ + (1 / 2 : ℝ) * u ^ 2) * ρ] := (rfl)
@[simp, grind =] theorem eulerHeatIsoWave_zero : eulerHeatIsoWave γ cᵥ T₀ q 0 =
    Real.exp (q.2 - q.1 + (1 / 2 : ℝ) * ((γ - 1) * cᵥ * T₀) * q.1 ^ 2) := (rfl)
@[simp, grind =] theorem eulerHeatIsoWave_one : eulerHeatIsoWave γ cᵥ T₀ q 1 =
    Real.exp (q.2 - q.1 + (1 / 2 : ℝ) * ((γ - 1) * cᵥ * T₀) * q.1 ^ 2) *
      (1 - ((γ - 1) * cᵥ * T₀) * q.1) := (rfl)
@[simp, grind =] theorem eulerHeatIsoWave_two : eulerHeatIsoWave γ cᵥ T₀ q 2 =
    (cᵥ * T₀ + (1 / 2 : ℝ) * (1 - ((γ - 1) * cᵥ * T₀) * q.1) ^ 2) *
      Real.exp (q.2 - q.1 + (1 / 2 : ℝ) * ((γ - 1) * cᵥ * T₀) * q.1 ^ 2) := (rfl)
end
/-- Global `C^∞` regularity of `eulerHeatIsoWave` on `ℝ × ℝ`. -/
theorem contDiff_eulerHeatIsoWave (γ cᵥ T₀ : ℝ) : ContDiff ℝ ⊤ (eulerHeatIsoWave γ cᵥ T₀) := by
  rw [eulerHeatIsoWave_def, contDiff_pi]; intro i; set cSq := (γ - 1) * cᵥ * T₀
  have hu : ContDiff ℝ ⊤ (fun q : ℝ × ℝ ↦ 1 - cSq * q.1) :=
    contDiff_const.sub (contDiff_const.mul contDiff_fst)
  have hρ : ContDiff ℝ ⊤ (fun q : ℝ × ℝ ↦ Real.exp (q.2 - q.1 + (1 / 2 : ℝ) * cSq * q.1 ^ 2)) :=
    ((contDiff_snd.sub contDiff_fst).add (contDiff_const.mul (contDiff_fst.pow 2))).exp
  fin_cases i <;> [exact hρ; exact hρ.mul hu;
    exact (contDiff_const.add (contDiff_const.mul (hu.pow 2))).mul hρ]
/-- `eulerHeatIsoWave` lies identically on the thermal equilibrium manifold (`cᵥ ≠ 0`). -/
theorem eulerHeatSource_eulerHeatIsoWave_eq_zero {γ cᵥ T₀ ε : ℝ} (hc : cᵥ ≠ 0) (q : ℝ × ℝ) :
    eulerHeatSource cᵥ T₀ ε (eulerHeatIsoWave γ cᵥ T₀ q) = 0 := by
  ext i; fin_cases i
  · simp
  · simp
  · simp only [Fin.reduceFinMk, Fin.isValue, eulerHeatSource_two, Pi.zero_apply,
      eulerHeatIsoWave_zero, eulerHeatIsoWave_one, eulerHeatIsoWave_two]
    have hρ := Real.exp_ne_zero (q.2 - q.1 + (1 / 2 : ℝ) * ((γ - 1) * cᵥ * T₀) * q.1 ^ 2)
    field_simp [hρ, hc]; ring
private lemma hasDerivAt_eulerHeatIsoWave_t (γ cᵥ T₀ t x : ℝ) :
    let cSq := (γ - 1) * cᵥ * T₀; let u := 1 - cSq * t; let ρ := eulerHeatIsoWave γ cᵥ T₀ (t, x) 0
    HasDerivAt (fun τ ↦ eulerHeatIsoWave γ cᵥ T₀ (τ, x))
      ![-u * ρ, -(u ^ 2 + cSq) * ρ, -(cᵥ * T₀ + cSq + (1 / 2 : ℝ) * u ^ 2) * u * ρ] t := by
  set cSq := (γ - 1) * cᵥ * T₀; set u := 1 - cSq * t; set ρ := eulerHeatIsoWave γ cᵥ T₀ (t, x) 0
  have ht_arg : HasDerivAt (fun τ ↦ x - τ + (1 / 2 : ℝ) * cSq * τ ^ 2) (-u) t :=
    hasDerivAt_eq (((hasDerivAt_const t x).fun_sub (hasDerivAt_id t)).fun_add
      (((hasDerivAt_id t).fun_pow 2).const_mul ((1 / 2 : ℝ) * cSq))) (by dsimp [u]; ring)
  have ht_ρ : HasDerivAt (fun τ ↦ eulerHeatIsoWave γ cᵥ T₀ (τ, x) 0) (-u * ρ) t :=
    hasDerivAt_eq ht_arg.exp (by dsimp [ρ]; rw [eulerHeatIsoWave_zero]; ring)
  have ht_u : HasDerivAt (fun τ ↦ 1 - cSq * τ) (-cSq) t :=
    hasDerivAt_eq ((hasDerivAt_const t 1).fun_sub ((hasDerivAt_id t).const_mul cSq)) (by ring)
  have ht_1 : HasDerivAt (fun τ ↦ eulerHeatIsoWave γ cᵥ T₀ (τ, x) 1) (-(u ^ 2 + cSq) * ρ) t :=
    hasDerivAt_eq (ht_ρ.fun_mul ht_u) (by dsimp [u, ρ, cSq]; rw [eulerHeatIsoWave_zero]; ring)
  have hkin : HasDerivAt (fun τ ↦ cᵥ * T₀ + (1 / 2 : ℝ) * (1 - cSq * τ) ^ 2) (u * (-cSq)) t :=
    hasDerivAt_eq (((ht_u.fun_pow 2).const_mul (1 / 2 : ℝ)).const_add (cᵥ * T₀))
      (by dsimp [u]; ring)
  exact hasDerivAt_vec3 ht_ρ ht_1 (hasDerivAt_eq (hkin.fun_mul ht_ρ)
    (by dsimp [u, ρ, cSq]; rw [eulerHeatIsoWave_zero]; ring))
/-- Exact global `C^∞` solution witness for the full Euler equations with heat transfer. -/
theorem isEulerHeatSolution_eulerHeatIsoWave {γ cᵥ T₀ ε : ℝ}
    (hγ : 1 < γ) (hc : 0 < cᵥ) (hT : 0 < T₀) :
    IsEulerHeatSolution γ cᵥ T₀ ε univ univ (eulerHeatIsoWave γ cᵥ T₀) := by
  refine ⟨hγ, hc, fun t _ x _ ↦ ⟨Real.exp_pos _, ?_⟩, ?_⟩
  · have hρ := Real.exp_pos (x - t + (1 / 2 : ℝ) * ((γ - 1) * cᵥ * T₀) * t ^ 2)
    rw [show idealGasPressure γ (eulerHeatIsoWave γ cᵥ T₀ (t, x)) = ((γ - 1) * cᵥ * T₀) *
        Real.exp (x - t + (1 / 2 : ℝ) * ((γ - 1) * cᵥ * T₀) * t ^ 2) from by
      simp only [idealGasPressure_apply, eulerHeatIsoWave_zero, eulerHeatIsoWave_one,
        eulerHeatIsoWave_two]; field_simp [hρ.ne']; ring]
    exact mul_pos (mul_pos (mul_pos (sub_pos.mpr hγ) hc) hT) hρ
  · apply isClassicalBalanceSolution_of_hasDerivAt; intro t _ x _
    set cSq := (γ - 1) * cᵥ * T₀; set u := 1 - cSq * t; set ρ := eulerHeatIsoWave γ cᵥ T₀ (t, x) 0
    have hx_arg : HasDerivAt (fun y ↦ y - t + (1 / 2 : ℝ) * cSq * t ^ 2) 1 x :=
      hasDerivAt_eq (((hasDerivAt_id x).sub_const t).add_const ((1 / 2 : ℝ) * cSq * t ^ 2))
        (by ring)
    have hx_ρ : HasDerivAt (fun y ↦ eulerHeatIsoWave γ cᵥ T₀ (t, y) 0) ρ x :=
      hasDerivAt_eq hx_arg.exp (by dsimp [ρ, cSq]; rw [eulerHeatIsoWave_zero]; ring)
    have hfl : ∀ y, idealGasEulerFlux γ (eulerHeatIsoWave γ cᵥ T₀ (t, y)) =
        ![eulerHeatIsoWave γ cᵥ T₀ (t, y) 0 * u, (u ^ 2 + cSq) * eulerHeatIsoWave γ cᵥ T₀ (t, y) 0,
          (cᵥ * T₀ + cSq + (1 / 2 : ℝ) * u ^ 2) * u *
            eulerHeatIsoWave γ cᵥ T₀ (t, y) 0] := fun y ↦ by
      have hρy := Real.exp_ne_zero (y - t + (1 / 2 : ℝ) * cSq * t ^ 2)
      ext i; fin_cases i <;> simp [u, cSq] <;> field_simp [hρy] <;> ring
    have hx_flux : HasDerivAt (fun y ↦ idealGasEulerFlux γ (eulerHeatIsoWave γ cᵥ T₀ (t, y)))
        ![ρ * u, (u ^ 2 + cSq) * ρ, (cᵥ * T₀ + cSq + (1 / 2 : ℝ) * u ^ 2) * u * ρ] x := by
      simp_rw [hfl]; exact hasDerivAt_vec3 (hasDerivAt_eq (hx_ρ.mul_const u) (by ring))
        (hasDerivAt_eq (hx_ρ.const_mul (u ^ 2 + cSq)) (by ring))
        (hasDerivAt_eq (hx_ρ.const_mul ((cᵥ * T₀ + cSq + (1 / 2 : ℝ) * u ^ 2) * u)) (by ring))
    refine ⟨![-u * ρ, -(u ^ 2 + cSq) * ρ, -(cᵥ * T₀ + cSq + (1 / 2 : ℝ) * u ^ 2) * u * ρ],
      ![ρ * u, (u ^ 2 + cSq) * ρ, (cᵥ * T₀ + cSq + (1 / 2 : ℝ) * u ^ 2) * u * ρ],
      hasDerivAt_eulerHeatIsoWave_t γ cᵥ T₀ t x, hx_flux, ?_⟩
    rw [eulerHeatSource_eulerHeatIsoWave_eq_zero hc.ne']
    ext i; fin_cases i <;> simp <;> ring
/-- Exact global solution witness for the corrected equilibrium isothermal Euler system. -/
theorem isEulerHeatEqSolution_eulerHeatIsoWave {γ cᵥ T₀ : ℝ}
    (hγ : 1 < γ) (hc : 0 < cᵥ) (hT : 0 < T₀) :
    IsEulerHeatEqSolution γ cᵥ T₀ univ univ
      (fun q ↦ ![eulerHeatIsoWave γ cᵥ T₀ q 0, eulerHeatIsoWave γ cᵥ T₀ q 1]) :=
  isEulerHeatEqSolution_of_isEulerHeatSolution_eq (ε := 1) one_pos
    (isEulerHeatSolution_eulerHeatIsoWave hγ hc hT)
    (eulerHeatSource_eulerHeatIsoWave_eq_zero hc.ne')
/-- Unrepaired isothermal equilibrium momentum flux `![ρ u, (ρ u)^2 / (2 ρ) + (γ - 1) cᵥ ρ T₀]`. -/
def paperWrongEulerHeatEqFlux (γ cᵥ T₀ : ℝ) (W : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![W 1, W 1 ^ 2 / (2 * W 0) + (γ - 1) * cᵥ * W 0 * T₀]
section
variable (γ cᵥ T₀ : ℝ) (W : Fin 2 → ℝ)
theorem paperWrongEulerHeatEqFlux_def : paperWrongEulerHeatEqFlux γ cᵥ T₀ W =
    ![W 1, W 1 ^ 2 / (2 * W 0) + (γ - 1) * cᵥ * W 0 * T₀] := (rfl)
@[simp, grind =] theorem paperWrongEulerHeatEqFlux_zero :
    paperWrongEulerHeatEqFlux γ cᵥ T₀ W 0 = W 1 := (rfl)
@[simp, grind =] theorem paperWrongEulerHeatEqFlux_one :
    paperWrongEulerHeatEqFlux γ cᵥ T₀ W 1 = W 1 ^ 2 / (2 * W 0) + (γ - 1) * cᵥ * W 0 * T₀ := (rfl)
end
/-- Explicit refutation of `(ρ u)^2 / (2 ρ)` on `eulerHeatIsoWave` (residual `-1/2` at `(0, 0)`). -/
theorem not_paperWrongEulerHeatEqFlux_eulerHeatIsoWave (γ cᵥ T₀ : ℝ) :
    ¬ IsClassicalConservationSystem (paperWrongEulerHeatEqFlux γ cᵥ T₀) univ univ
      (fun q ↦ ![eulerHeatIsoWave γ cᵥ T₀ q 0, eulerHeatIsoWave γ cᵥ T₀ q 1]) := by
  intro hsys; set cSq := (γ - 1) * cᵥ * T₀
  have hrow1 := (isClassicalConservationSystem_iff_component.mp hsys) 1 0 ⟨⟩ 0 ⟨⟩
  have ht_m : HasDerivAt (fun τ ↦ eulerHeatIsoWave γ cᵥ T₀ (τ, 0) 1) (-(1 + cSq)) 0 :=
    hasDerivAt_eq ((hasDerivAt_pi.mp (hasDerivAt_eulerHeatIsoWave_t γ cᵥ T₀ 0 0)) 1)
      (by norm_num [eulerHeatIsoWave_zero, cSq])
  have hx_eq : (fun y : ℝ ↦ paperWrongEulerHeatEqFlux γ cᵥ T₀
      ![eulerHeatIsoWave γ cᵥ T₀ (0, y) 0, eulerHeatIsoWave γ cᵥ T₀ (0, y) 1] 1) =
      fun y ↦ ((1 / 2 : ℝ) + cSq) * Real.exp y := funext fun y ↦ by
    simp only [paperWrongEulerHeatEqFlux_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      eulerHeatIsoWave_zero, eulerHeatIsoWave_one]
    rw [show y - 0 + (1 / 2 : ℝ) * cSq * 0 ^ 2 = y from by ring, show 1 - cSq * 0 = 1 from by ring]
    field_simp [Real.exp_ne_zero y]; ring
  have hx_flux : HasDerivAt (fun y ↦ paperWrongEulerHeatEqFlux γ cᵥ T₀
      ![eulerHeatIsoWave γ cᵥ T₀ (0, y) 0, eulerHeatIsoWave γ cᵥ T₀ (0, y) 1] 1)
      ((1 / 2 : ℝ) + cSq) 0 := by
    rw [hx_eq]; simpa using (Real.hasDerivAt_exp (0 : ℝ)).const_mul ((1 / 2 : ℝ) + cSq)
  have hres := hrow1.2.2; dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hres
  rw [ht_m.deriv, hx_flux.deriv] at hres; linarith
end EulerHeatModel
/-! ### 3. Full Euler System with Stiff Friction (Section 2.5) -/
section EulerFrictionModel
/-- Stiff friction source `[0, -α (ρ u), -α ((ρ u)^2 / ρ)]^T` for the full Euler system. -/
def eulerFrictionSource (α : ℝ) (U : Fin 3 → ℝ) : Fin 3 → ℝ := ![0, -α * U 1, -α * (U 1 ^ 2 / U 0)]
section
variable (α : ℝ) (U : Fin 3 → ℝ)
theorem eulerFrictionSource_def : eulerFrictionSource α U = ![0, -α * U 1, -α * (U 1 ^ 2 / U 0)] :=
  (rfl)
@[simp, grind =] theorem eulerFrictionSource_zero : eulerFrictionSource α U 0 = 0 := (rfl)
@[simp, grind =] theorem eulerFrictionSource_one : eulerFrictionSource α U 1 = -α * U 1 := (rfl)
@[simp, grind =] theorem eulerFrictionSource_two :
    eulerFrictionSource α U 2 = -α * (U 1 ^ 2 / U 0) := (rfl)
end
/-- Classical solution of the 1D full Euler system with stiff linear friction (`1 < γ`, `0 < α`,
`0 < ρ`, `0 < p` on `I × Ω`). -/
def IsEulerFrictionSolution (γ α : ℝ) (I Ω : Set ℝ) (U : ℝ × ℝ → Fin 3 → ℝ) : Prop :=
  1 < γ ∧ 0 < α ∧ (∀ t ∈ I, ∀ x ∈ Ω, 0 < U (t, x) 0 ∧ 0 < idealGasPressure γ (U (t, x))) ∧
    IsClassicalBalanceSolution (idealGasEulerFlux γ) (eulerFrictionSource α) I Ω U
theorem isEulerFrictionSolution_def (γ α : ℝ) (I Ω : Set ℝ) (U : ℝ × ℝ → Fin 3 → ℝ) :
    IsEulerFrictionSolution γ α I Ω U = (1 < γ ∧ 0 < α ∧
      (∀ t ∈ I, ∀ x ∈ Ω, 0 < U (t, x) 0 ∧ 0 < idealGasPressure γ (U (t, x))) ∧
      IsClassicalBalanceSolution (idealGasEulerFlux γ) (eulerFrictionSource α) I Ω U) := (rfl)
@[simp, grind =] theorem isEulerFrictionSolution_iff {γ α : ℝ} {I Ω : Set ℝ}
    {U : ℝ × ℝ → Fin 3 → ℝ} : IsEulerFrictionSolution γ α I Ω U ↔ 1 < γ ∧ 0 < α ∧
      (∀ t ∈ I, ∀ x ∈ Ω, 0 < U (t, x) 0 ∧ 0 < idealGasPressure γ (U (t, x))) ∧
      IsClassicalBalanceSolution (idealGasEulerFlux γ) (eulerFrictionSource α) I Ω U := (Iff.rfl)
/-- Domain monotonicity for `IsEulerFrictionSolution`. -/
theorem IsEulerFrictionSolution.mono {γ α : ℝ} {I₁ I₂ Ω₁ Ω₂ : Set ℝ} {U : ℝ × ℝ → Fin 3 → ℝ}
    (h : IsEulerFrictionSolution γ α I₂ Ω₂ U) (hI : I₁ ⊆ I₂) (hΩ : Ω₁ ⊆ Ω₂) :
    IsEulerFrictionSolution γ α I₁ Ω₁ U :=
  ⟨h.1, h.2.1, fun t ht x hx ↦ h.2.2.1 t (hI ht) x (hΩ hx), h.2.2.2.mono hI hΩ⟩
/-- Strict density positivity projection for `IsEulerFrictionSolution`. -/
theorem IsEulerFrictionSolution.density_pos {γ α : ℝ} {I Ω : Set ℝ} {U : ℝ × ℝ → Fin 3 → ℝ}
    (h : IsEulerFrictionSolution γ α I Ω U) {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω) :
    0 < U (t, x) 0 := (h.2.2.1 t ht x hx).1
/-- Explicit three-equation PDE characterization of `IsEulerFrictionSolution`. -/
theorem isEulerFrictionSolution_iff_pde {γ α : ℝ} {I Ω : Set ℝ} {U : ℝ × ℝ → Fin 3 → ℝ} :
    IsEulerFrictionSolution γ α I Ω U ↔ 1 < γ ∧ 0 < α ∧
      (∀ t ∈ I, ∀ x ∈ Ω, 0 < U (t, x) 0 ∧ 0 < idealGasPressure γ (U (t, x))) ∧
      (∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun τ ↦ U (τ, x) 0) t ∧
        DifferentiableAt ℝ (fun y ↦ U (t, y) 1) x ∧
        deriv (fun τ ↦ U (τ, x) 0) t + deriv (fun y ↦ U (t, y) 1) x = 0) ∧
      (∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun τ ↦ U (τ, x) 1) t ∧
        DifferentiableAt ℝ (fun y ↦ idealGasEulerFlux γ (U (t, y)) 1) x ∧
        deriv (fun τ ↦ U (τ, x) 1) t + deriv (fun y ↦ idealGasEulerFlux γ (U (t, y)) 1) x =
          -α * U (t, x) 1) ∧
      (∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun τ ↦ U (τ, x) 2) t ∧
        DifferentiableAt ℝ (fun y ↦ idealGasEulerFlux γ (U (t, y)) 2) x ∧
        deriv (fun τ ↦ U (τ, x) 2) t + deriv (fun y ↦ idealGasEulerFlux γ (U (t, y)) 2) x =
          -α * (U (t, x) 1 ^ 2 / U (t, x) 0)) := by
  simp only [isEulerFrictionSolution_iff, bal_fin3_iff, balRow, idealGasEulerFlux_zero,
    eulerFrictionSource_zero, eulerFrictionSource_one, eulerFrictionSource_two]
/-- Equilibrium manifold of the Euler friction source (`0 < α`): zero momentum `U 1 = 0`. -/
theorem eulerFrictionSource_eq_zero_iff {α : ℝ} (hα : 0 < α) {U : Fin 3 → ℝ} :
    eulerFrictionSource α U = 0 ↔ U 1 = 0 := by
  constructor
  · intro h; have h1 := congr_fun h 1
    simp only [eulerFrictionSource_one, Pi.zero_apply, mul_eq_zero, neg_eq_zero] at h1
    exact h1.resolve_left hα.ne'
  · intro h; ext i; fin_cases i <;> simp [h]
/-- Darcy-type asymptotic diffusion bridge: mass conservation `∂ₜ ρ + ∂ₓ m = 0` and local Darcy
closure `m = -α⁻¹ ∂ₓ p` yield `∂ₜ ρ - ∂ₓ (α⁻¹ ∂ₓ p) = 0`. -/
theorem darcy_mass_diffusion_eq {α : ℝ} {ρ m p : ℝ × ℝ → ℝ} {t x : ℝ}
    (hmass : deriv (fun τ ↦ ρ (τ, x)) t + deriv (fun y ↦ m (t, y)) x = 0)
    (hdarcy : (fun y ↦ m (t, y)) =ᶠ[nhds x] fun y ↦ -α⁻¹ * deriv (fun z ↦ p (t, z)) y) :
    deriv (fun τ ↦ ρ (τ, x)) t - deriv (fun y ↦ α⁻¹ * deriv (fun z ↦ p (t, z)) y) x = 0 := by
  have hderiv : deriv (fun y ↦ m (t, y)) x = -deriv (fun y ↦ α⁻¹ * deriv (fun z ↦ p (t, z)) y) x :=
    hdarcy.deriv_eq ▸ by
      rw [show (fun y ↦ -α⁻¹ * deriv (fun z ↦ p (t, z)) y) =
        fun y ↦ -(α⁻¹ * deriv (fun z ↦ p (t, z)) y) from funext fun y ↦ neg_mul _ _, deriv.fun_neg]
  linarith
/-- Positive, non-constant sinusoidal Darcy flow realizing `darcy_mass_diffusion_eq` on `[0, ∞) × ℝ`
with nonzero diffusive decay at `(0, π / 2)`. -/
theorem darcy_mass_diffusion_sin_witness {α : ℝ} (hα : 0 < α) :
    let ρ : ℝ × ℝ → ℝ := fun q ↦ 2 + Real.exp (-α⁻¹ * q.1) * Real.sin q.2
    let m : ℝ × ℝ → ℝ := fun q ↦ -α⁻¹ * Real.exp (-α⁻¹ * q.1) * Real.cos q.2
    (∀ t ∈ Ici (0 : ℝ), ∀ x : ℝ, 0 < ρ (t, x)) ∧
      (∀ t x : ℝ, deriv (fun τ ↦ ρ (τ, x)) t + deriv (fun y ↦ m (t, y)) x = 0 ∧
        m (t, x) = -α⁻¹ * deriv (fun z ↦ ρ (t, z)) x ∧
        deriv (fun τ ↦ ρ (τ, x)) t - deriv (fun y ↦ α⁻¹ * deriv (fun z ↦ ρ (t, z)) y) x = 0) ∧
      deriv (fun τ ↦ ρ (τ, Real.pi / 2)) 0 = -α⁻¹ := by
  intro ρ m
  have hρt (t x : ℝ) : HasDerivAt (fun τ ↦ ρ (τ, x)) (-α⁻¹ * Real.exp (-α⁻¹ * t) * Real.sin x) t :=
    hasDerivAt_eq (((((hasDerivAt_id' t).const_mul (-α⁻¹)).exp).mul_const (Real.sin x)).const_add 2)
      (by ring)
  have hρx (t x : ℝ) : HasDerivAt (fun z ↦ ρ (t, z)) (Real.exp (-α⁻¹ * t) * Real.cos x) x :=
    hasDerivAt_eq (((Real.hasDerivAt_sin x).const_mul (Real.exp (-α⁻¹ * t))).const_add 2) (by ring)
  have hmx (t x : ℝ) : HasDerivAt (fun y ↦ m (t, y)) (α⁻¹ * Real.exp (-α⁻¹ * t) * Real.sin x) x :=
    hasDerivAt_eq ((Real.hasDerivAt_cos x).const_mul (-α⁻¹ * Real.exp (-α⁻¹ * t))) (by ring)
  refine ⟨fun t (ht : 0 ≤ t) x ↦ ?_, fun t x ↦ ?_, by
    rw [(hρt 0 (Real.pi / 2)).deriv, mul_zero, Real.exp_zero, Real.sin_pi_div_two]; ring⟩
  · have hle := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_nonneg.mpr hα.le)) ht)
    dsimp [ρ]; nlinarith [Real.exp_pos (-α⁻¹ * t), Real.neg_one_le_sin x]
  · have hm0 : deriv (fun τ ↦ ρ (τ, x)) t + deriv (fun y ↦ m (t, y)) x = 0 := by
      rw [(hρt t x).deriv, (hmx t x).deriv]; ring
    have hd : ∀ y, m (t, y) = -α⁻¹ * deriv (fun z ↦ ρ (t, z)) y := fun y ↦ by
      rw [(hρx t y).deriv]; dsimp [m]; ring
    exact ⟨hm0, hd x, darcy_mass_diffusion_eq (p := ρ) hm0 (Filter.Eventually.of_forall hd)⟩
/-- Exact Darcy-with-inertia momentum relation for full Euler stiff-friction solutions:
`ρ u = -α⁻¹ ∂ₓ p - α⁻¹ (∂ₜ (ρ u) + ∂ₓ (ρ u^2))`. -/
theorem IsEulerFrictionSolution.darcy_momentum_eq {γ α : ℝ} {I Ω : Set ℝ}
    {U : ℝ × ℝ → Fin 3 → ℝ} (hsol : IsEulerFrictionSolution γ α I Ω U) (hΩ : IsOpen Ω)
    {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω) (hdiff : DifferentiableAt ℝ (fun y ↦ U (t, y)) x) :
    U (t, x) 1 = -α⁻¹ * deriv (fun y ↦ idealGasPressure γ (U (t, y))) x -
      α⁻¹ * (deriv (fun τ ↦ U (τ, x) 1) t + deriv (fun y ↦ U (t, y) 1 ^ 2 / U (t, y) 0) x) := by
  have hρx := (hsol.density_pos ht hx).ne'; have hα := hsol.2.1.ne'
  have hmom := ((isEulerFrictionSolution_iff_pde.mp hsol).2.2.2.2.1 t ht x hx).2.2
  have hd (i : Fin 3) := ((differentiableAt_pi.mp hdiff) i).hasDerivAt
  have hkin : DifferentiableAt ℝ (fun y ↦ U (t, y) 1 ^ 2 / U (t, y) 0) x := by
    simpa only [Pi.inv_apply, ← div_eq_mul_inv] using
      (((hd 1).fun_pow 2).fun_mul ((hd 0).inv hρx)).differentiableAt
  have hp : DifferentiableAt ℝ (fun y ↦ idealGasPressure γ (U (t, y))) x := by
    simpa only [idealGasPressure_apply, Pi.inv_apply, ← div_eq_mul_inv] using (((hd 2).fun_sub
      (((hd 1).fun_pow 2).fun_mul (((hd 0).const_mul 2).inv (mul_ne_zero two_ne_zero hρx)))
      ).const_mul (γ - 1)).differentiableAt
  have hev : (fun y ↦ idealGasEulerFlux γ (U (t, y)) 1) =ᶠ[nhds x]
      fun y ↦ U (t, y) 1 ^ 2 / U (t, y) 0 + idealGasPressure γ (U (t, y)) :=
    (hΩ.eventually_mem hx).mono fun y hy ↦ by
      dsimp only; have hρy := (hsol.density_pos ht hy).ne'
      rw [idealGasEulerFlux_one_eq_mom_add_pressure hρy]; congr 1; field_simp [hρy]
  rw [hev.deriv_eq, (hkin.hasDerivAt.fun_add hp.hasDerivAt).deriv] at hmom
  field_simp [hα]; linarith
/-- Spatially uniform, exponentially damped non-equilibrium state for full Euler with stiff
friction: `ρ = ρ₀`, `u(t) = u₀ exp (-α t)`, `p = p₀`. -/
def eulerFrictionDampedState (γ ρ₀ u₀ p₀ α : ℝ) (q : ℝ × ℝ) : Fin 3 → ℝ :=
  let u := u₀ * Real.exp (-α * q.1); ![ρ₀, ρ₀ * u, p₀ / (γ - 1) + (1 / 2 : ℝ) * ρ₀ * u ^ 2]
section
variable (γ ρ₀ u₀ p₀ α : ℝ) (q : ℝ × ℝ)
theorem eulerFrictionDampedState_def : eulerFrictionDampedState γ ρ₀ u₀ p₀ α = fun q ↦
    let u := u₀ * Real.exp (-α * q.1)
    ![ρ₀, ρ₀ * u, p₀ / (γ - 1) + (1 / 2 : ℝ) * ρ₀ * u ^ 2] := (rfl)
@[simp, grind =] theorem eulerFrictionDampedState_zero :
    eulerFrictionDampedState γ ρ₀ u₀ p₀ α q 0 = ρ₀ := (rfl)
@[simp, grind =] theorem eulerFrictionDampedState_one :
    eulerFrictionDampedState γ ρ₀ u₀ p₀ α q 1 = ρ₀ * (u₀ * Real.exp (-α * q.1)) := (rfl)
@[simp, grind =] theorem eulerFrictionDampedState_two : eulerFrictionDampedState γ ρ₀ u₀ p₀ α q 2 =
    p₀ / (γ - 1) + (1 / 2 : ℝ) * ρ₀ * (u₀ * Real.exp (-α * q.1)) ^ 2 := (rfl)
end
/-- Non-vacuity and non-equilibrium witness for `IsEulerFrictionSolution`. -/
theorem isEulerFrictionSolution_eulerFrictionDampedState {γ ρ₀ u₀ p₀ α : ℝ}
    (hγ : 1 < γ) (hρ : 0 < ρ₀) (hp : 0 < p₀) (hα : 0 < α) :
    IsEulerFrictionSolution γ α univ univ (eulerFrictionDampedState γ ρ₀ u₀ p₀ α) ∧
      (u₀ ≠ 0 → eulerFrictionSource α (eulerFrictionDampedState γ ρ₀ u₀ p₀ α (0, 0)) ≠ 0 ∧
        eulerFrictionDampedState γ ρ₀ u₀ p₀ α (1, 0) ≠
          eulerFrictionDampedState γ ρ₀ u₀ p₀ α (0, 0)) := by
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  refine ⟨⟨hγ, hα, fun t _ x _ ↦ ⟨hρ, ?_⟩, ?_⟩, fun hu₀ ↦ ⟨?_, ?_⟩⟩
  · simp only [idealGasPressure_apply, eulerFrictionDampedState_zero, eulerFrictionDampedState_one,
      eulerFrictionDampedState_two]
    rw [show (γ - 1) * (p₀ / (γ - 1) + (1 / 2 : ℝ) * ρ₀ * (u₀ * Real.exp (-α * t)) ^ 2 -
        (ρ₀ * (u₀ * Real.exp (-α * t))) ^ 2 / (2 * ρ₀)) = p₀ from by
      field_simp [hγ1, hρ.ne']; ring]; exact hp
  · apply isClassicalBalanceSolution_of_hasDerivAt; intro t _ x _
    set u := u₀ * Real.exp (-α * t); have hu_deriv := hasDerivAt_damped_exp u₀ α t
    refine ⟨![0, -α * (ρ₀ * u), -α * (ρ₀ * u ^ 2)], 0,
      hasDerivAt_vec3 (hasDerivAt_const t ρ₀)
        (hasDerivAt_eq (hu_deriv.const_mul ρ₀) (by dsimp [u]; ring))
        (hasDerivAt_eq (((hu_deriv.fun_pow 2).const_mul ((1 / 2 : ℝ) * ρ₀)).const_add
          (p₀ / (γ - 1))) (by dsimp [u]; ring)),
      hasDerivAt_const_of_eq (fun _ ↦ rfl), ?_⟩
    ext i; fin_cases i <;> [simp; simp [u];
      (simp only [Fin.reduceFinMk, Fin.isValue, Pi.add_apply, cons_val, Pi.zero_apply, add_zero,
        eulerFrictionSource_two, eulerFrictionDampedState_one, eulerFrictionDampedState_zero];
        dsimp [u]; field_simp [hρ.ne'])]
  · intro hEq; have h1 := (eulerFrictionSource_eq_zero_iff hα).mp hEq
    simp only [eulerFrictionDampedState_one, mul_zero, Real.exp_zero, mul_one] at h1
    exact mul_ne_zero hρ.ne' hu₀ h1
  · intro hEq; exact damped_ne_at_one hρ hα hu₀ (congr_fun hEq 1)
/-- Non-tautology check: zero state fails `IsEulerFrictionSolution`. -/
theorem not_isEulerFrictionSolution_zero (γ α : ℝ) : ¬ IsEulerFrictionSolution γ α univ univ 0 :=
  fun h ↦ lt_irrefl 0 (h.density_pos (mem_univ 0) (mem_univ 0))
end EulerFrictionModel

/-! ### 4. Isentropic Euler System with Stiff Friction (Section 2.5) -/

section IsentropicEulerFrictionModel
/-- Flux vector `F(W) = [ρ u, (ρ u)^2 / ρ + k ρ^γ]^T` for the 1D isentropic Euler system. -/
def isentropicEulerFlux (k γ : ℝ) (W : Fin 2 → ℝ) : Fin 2 → ℝ := ![W 1, W 1 ^ 2 / W 0 + k * W 0 ^ γ]
/-- Friction source `S(W) = [0, -α (ρ u)]^T` for the 1D isentropic Euler system. -/
def isentropicEulerFrictionSource (α : ℝ) (W : Fin 2 → ℝ) : Fin 2 → ℝ := ![0, -α * W 1]
section
variable (k γ α : ℝ) (W : Fin 2 → ℝ)
theorem isentropicEulerFlux_def :
    isentropicEulerFlux k γ W = ![W 1, W 1 ^ 2 / W 0 + k * W 0 ^ γ] := (rfl)
theorem isentropicEulerFrictionSource_def :
    isentropicEulerFrictionSource α W = ![0, -α * W 1] := (rfl)
@[simp, grind =] theorem isentropicEulerFlux_zero : isentropicEulerFlux k γ W 0 = W 1 := (rfl)
@[simp, grind =] theorem isentropicEulerFlux_one :
    isentropicEulerFlux k γ W 1 = W 1 ^ 2 / W 0 + k * W 0 ^ γ := (rfl)
@[simp, grind =] theorem isentropicEulerFrictionSource_zero :
    isentropicEulerFrictionSource α W 0 = 0 := (rfl)
@[simp, grind =] theorem isentropicEulerFrictionSource_one :
    isentropicEulerFrictionSource α W 1 = -α * W 1 := (rfl)
end
/-- Classical solution of the 1D isentropic Euler system with stiff friction (`0 < k`, `1 < γ`,
`0 < α`, `0 < ρ` on `I × Ω`). -/
def IsIsentropicEulerFrictionSolution (k γ α : ℝ) (I Ω : Set ℝ) (W : ℝ × ℝ → Fin 2 → ℝ) : Prop :=
  0 < k ∧ 1 < γ ∧ 0 < α ∧ (∀ t ∈ I, ∀ x ∈ Ω, 0 < W (t, x) 0) ∧
    IsClassicalBalanceSolution (isentropicEulerFlux k γ) (isentropicEulerFrictionSource α) I Ω W
theorem isIsentropicEulerFrictionSolution_def (k γ α : ℝ) (I Ω : Set ℝ) (W : ℝ × ℝ → Fin 2 → ℝ) :
    IsIsentropicEulerFrictionSolution k γ α I Ω W = (0 < k ∧ 1 < γ ∧ 0 < α ∧
      (∀ t ∈ I, ∀ x ∈ Ω, 0 < W (t, x) 0) ∧ IsClassicalBalanceSolution (isentropicEulerFlux k γ)
        (isentropicEulerFrictionSource α) I Ω W) := (rfl)
@[simp, grind =] theorem isIsentropicEulerFrictionSolution_iff {k γ α : ℝ} {I Ω : Set ℝ}
    {W : ℝ × ℝ → Fin 2 → ℝ} : IsIsentropicEulerFrictionSolution k γ α I Ω W ↔
      0 < k ∧ 1 < γ ∧ 0 < α ∧ (∀ t ∈ I, ∀ x ∈ Ω, 0 < W (t, x) 0) ∧
        IsClassicalBalanceSolution (isentropicEulerFlux k γ)
          (isentropicEulerFrictionSource α) I Ω W := (Iff.rfl)
/-- Domain monotonicity for `IsIsentropicEulerFrictionSolution`. -/
theorem IsIsentropicEulerFrictionSolution.mono {k γ α : ℝ} {I₁ I₂ Ω₁ Ω₂ : Set ℝ}
    {W : ℝ × ℝ → Fin 2 → ℝ} (h : IsIsentropicEulerFrictionSolution k γ α I₂ Ω₂ W)
    (hI : I₁ ⊆ I₂) (hΩ : Ω₁ ⊆ Ω₂) : IsIsentropicEulerFrictionSolution k γ α I₁ Ω₁ W :=
  ⟨h.1, h.2.1, h.2.2.1, fun t ht x hx ↦ h.2.2.2.1 t (hI ht) x (hΩ hx), h.2.2.2.2.mono hI hΩ⟩
/-- Strict density positivity projection for `IsIsentropicEulerFrictionSolution`. -/
theorem IsIsentropicEulerFrictionSolution.density_pos {k γ α : ℝ} {I Ω : Set ℝ}
    {W : ℝ × ℝ → Fin 2 → ℝ} (h : IsIsentropicEulerFrictionSolution k γ α I Ω W) {t x : ℝ}
    (ht : t ∈ I) (hx : x ∈ Ω) : 0 < W (t, x) 0 := h.2.2.2.1 t ht x hx
/-- Explicit two-equation PDE characterization of `IsIsentropicEulerFrictionSolution`. -/
theorem isIsentropicEulerFrictionSolution_iff_pde {k γ α : ℝ} {I Ω : Set ℝ}
    {W : ℝ × ℝ → Fin 2 → ℝ} : IsIsentropicEulerFrictionSolution k γ α I Ω W ↔
      0 < k ∧ 1 < γ ∧ 0 < α ∧ (∀ t ∈ I, ∀ x ∈ Ω, 0 < W (t, x) 0) ∧
      (∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun τ ↦ W (τ, x) 0) t ∧
        DifferentiableAt ℝ (fun y ↦ W (t, y) 1) x ∧
        deriv (fun τ ↦ W (τ, x) 0) t + deriv (fun y ↦ W (t, y) 1) x = 0) ∧
      (∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun τ ↦ W (τ, x) 1) t ∧
        DifferentiableAt ℝ (fun y ↦ W (t, y) 1 ^ 2 / W (t, y) 0 + k * W (t, y) 0 ^ γ) x ∧
        deriv (fun τ ↦ W (τ, x) 1) t +
          deriv (fun y ↦ W (t, y) 1 ^ 2 / W (t, y) 0 + k * W (t, y) 0 ^ γ) x =
            -α * W (t, x) 1) := by
  simp only [isIsentropicEulerFrictionSolution_iff, bal_fin2_iff, balRow, isentropicEulerFlux_zero,
    isentropicEulerFlux_one, isentropicEulerFrictionSource_zero, isentropicEulerFrictionSource_one]
/-- Flux Jacobian matrix of `isentropicEulerFlux k γ`. -/
def isentropicEulerJacobian (k γ : ℝ) (W : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![k * γ * W 0 ^ (γ - 1) - W 1 ^ 2 / W 0 ^ 2, 2 * W 1 / W 0]]
theorem isentropicEulerJacobian_def (k γ : ℝ) (W : Fin 2 → ℝ) : isentropicEulerJacobian k γ W =
    Matrix.of ![![0, 1], ![k * γ * W 0 ^ (γ - 1) - W 1 ^ 2 / W 0 ^ 2, 2 * W 1 / W 0]] := (rfl)
@[simp, grind =] theorem isentropicEulerJacobian_apply (k γ : ℝ) (W : Fin 2 → ℝ) (i j : Fin 2) :
    isentropicEulerJacobian k γ W i j =
      ![![0, 1], ![k * γ * W 0 ^ (γ - 1) - W 1 ^ 2 / W 0 ^ 2, 2 * W 1 / W 0]] i j := (rfl)
/-- Exact Fréchet derivative of `isentropicEulerFlux k γ` whenever `0 < W 0`. -/
theorem hasFDerivAt_isentropicEulerFlux {k γ : ℝ} {W : Fin 2 → ℝ} (hW : 0 < W 0) :
    HasFDerivAt (isentropicEulerFlux k γ)
      (Matrix.toLin' (isentropicEulerJacobian k γ W)).toContinuousLinearMap W := by
  have h0 := (proj2 0).hasFDerivAt (x := W); have h1 := (proj2 1).hasFDerivAt (x := W)
  have hinv := hasFDerivAt_eq_of_apply ((hasFDerivAt_inv hW.ne').comp W h0)
    (fun v ↦ by simp [proj2, mul_comm]) (g' := (-(W 0 ^ 2)⁻¹) • proj2 0)
  have hnum := hasFDerivAt_eq_of_apply (h1.pow 2) (fun v ↦ by simp [proj2])
    (g' := (2 * W 1) • proj2 1)
  have hquot : HasFDerivAt (fun q : Fin 2 → ℝ ↦ q 1 ^ 2 / q 0)
      ((W 1 ^ 2) • ((-(W 0 ^ 2)⁻¹) • proj2 0) + (W 0)⁻¹ • ((2 * W 1) • proj2 1)) W := by
    rw [show (fun q : Fin 2 → ℝ ↦ q 1 ^ 2 / q 0) = fun q ↦ q 1 ^ 2 * (q 0)⁻¹ from
      funext fun _ ↦ div_eq_mul_inv _ _]; exact hnum.mul hinv
  have hpi : HasFDerivAt (isentropicEulerFlux k γ) (ContinuousLinearMap.pi fun i : Fin 2 ↦
      match i with | 0 => proj2 1 | 1 => ((W 1 ^ 2) • ((-(W 0 ^ 2)⁻¹) • proj2 0) +
        (W 0)⁻¹ • ((2 * W 1) • proj2 1)) + k • ((γ * W 0 ^ (γ - 1)) • proj2 0)) W := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i <;>
      [exact h1; exact hquot.add ((h0.rpow_const (Or.inl hW.ne')).const_mul k)]
  refine hasFDerivAt_eq_of_apply hpi fun v ↦ ?_
  rw [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]; ext i; fin_cases i <;>
    [simp [isentropicEulerJacobian_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, proj2];
    (simp only [Fin.reduceFinMk, Fin.isValue, ContinuousLinearMap.pi_apply, add_apply, smul_apply,
      smul_eq_mul, ContinuousLinearMap.proj_apply, isentropicEulerJacobian_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, cons_val_one, cons_val_zero]; field_simp [hW.ne']; ring)]
private lemma isentropicEulerJacobian_mulVec_eigen_aux {k γ : ℝ} {W : Fin 2 → ℝ} (h0 : 0 < W 0)
    (s : ℝ) (hs : s ^ 2 = k * γ * W 0 ^ (γ - 1)) :
    isentropicEulerJacobian k γ W *ᵥ ![1, W 1 / W 0 + s] =
      (W 1 / W 0 + s) • ![1, W 1 / W 0 + s] := by
  ext i; fin_cases i <;>
    [simp [isentropicEulerJacobian_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two];
    (simp only [Fin.reduceFinMk, Fin.isValue, isentropicEulerJacobian_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, cons_val_one, cons_val_zero, mul_one, Pi.smul_apply,
      smul_eq_mul]; rw [← hs]; field_simp [h0.ne']; ring)]
/-- Right eigenvector `![1, W 1 / W 0 + √(k γ W 0 ^ (γ - 1))]` of `isentropicEulerJacobian`. -/
theorem isentropicEulerJacobian_mulVec_pos {k γ : ℝ} {W : Fin 2 → ℝ} (hk : 0 < k) (hγ : 0 < γ)
    (h0 : 0 < W 0) :
    isentropicEulerJacobian k γ W *ᵥ ![1, W 1 / W 0 + Real.sqrt (k * γ * W 0 ^ (γ - 1))] =
      (W 1 / W 0 + Real.sqrt (k * γ * W 0 ^ (γ - 1))) •
        ![1, W 1 / W 0 + Real.sqrt (k * γ * W 0 ^ (γ - 1))] :=
  isentropicEulerJacobian_mulVec_eigen_aux h0 _
    (Real.sq_sqrt (mul_pos (mul_pos hk hγ) (Real.rpow_pos_of_pos h0 _)).le)
/-- Right eigenvector `![1, W 1 / W 0 - √(k γ W 0 ^ (γ - 1))]` of `isentropicEulerJacobian`. -/
theorem isentropicEulerJacobian_mulVec_neg {k γ : ℝ} {W : Fin 2 → ℝ} (hk : 0 < k) (hγ : 0 < γ)
    (h0 : 0 < W 0) :
    isentropicEulerJacobian k γ W *ᵥ ![1, W 1 / W 0 - Real.sqrt (k * γ * W 0 ^ (γ - 1))] =
      (W 1 / W 0 - Real.sqrt (k * γ * W 0 ^ (γ - 1))) •
        ![1, W 1 / W 0 - Real.sqrt (k * γ * W 0 ^ (γ - 1))] := by
  simpa [sub_eq_add_neg] using isentropicEulerJacobian_mulVec_eigen_aux h0
    (-Real.sqrt (k * γ * W 0 ^ (γ - 1)))
    (by simp [Real.sq_sqrt (mul_pos (mul_pos hk hγ) (Real.rpow_pos_of_pos h0 _)).le])
/-- Linear independence of `![1, W 1 / W 0 ± √(k γ W 0 ^ (γ - 1))]` for `0 < k, γ, W 0`. -/
theorem linearIndependent_isentropicEulerEigenvectors {k γ : ℝ} {W : Fin 2 → ℝ}
    (hk : 0 < k) (hγ : 0 < γ) (h0 : 0 < W 0) : LinearIndependent ℝ
      ![ (![1, W 1 / W 0 + Real.sqrt (k * γ * W 0 ^ (γ - 1))] : Fin 2 → ℝ),
         ![1, W 1 / W 0 - Real.sqrt (k * γ * W 0 ^ (γ - 1))] ] := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  set cSound := Real.sqrt (k * γ * W 0 ^ (γ - 1))
  have hcSound : 0 < cSound :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos hk hγ) (Real.rpow_pos_of_pos h0 _))
  have hsum0 : c 0 + c 1 = 0 := by simpa [Fin.sum_univ_two] using congr_fun hc 0
  have hsum1 : c 0 * (W 1 / W 0 + cSound) + c 1 * (W 1 / W 0 - cSound) = 0 := by
    simpa [Fin.sum_univ_two] using congr_fun hc 1
  have hc1_eq : c 1 = -c 0 := by linarith
  rw [hc1_eq] at hsum1
  have hc0 : c 0 = 0 := (mul_eq_zero.mp (by linarith : 2 * cSound * c 0 = 0)).resolve_left
    (mul_ne_zero two_ne_zero hcSound.ne')
  have hc1 : c 1 = 0 := by linarith
  intro i; fin_cases i <;> simp [hc0, hc1]
/-- Equilibrium manifold of the isentropic Euler friction source (`0 < α`). -/
theorem isentropicEulerFrictionSource_eq_zero_iff {α : ℝ} (hα : 0 < α) {W : Fin 2 → ℝ} :
    isentropicEulerFrictionSource α W = 0 ↔ W 1 = 0 :=
  ⟨fun h ↦ ((mul_eq_zero.mp (neg_eq_zero.mp (by simpa using congr_fun h 1))).resolve_left hα.ne'),
    fun h ↦ by ext i; fin_cases i <;> simp [h]⟩
/-- Exact Darcy-with-inertia momentum relation for isentropic Euler stiff-friction solutions:
`ρ u = -α⁻¹ ∂ₓ (k ρ^γ) - α⁻¹ (∂ₜ (ρ u) + ∂ₓ (ρ u^2))`. -/
theorem IsIsentropicEulerFrictionSolution.darcy_momentum_eq {k γ α : ℝ} {I Ω : Set ℝ}
    {W : ℝ × ℝ → Fin 2 → ℝ} (hsol : IsIsentropicEulerFrictionSolution k γ α I Ω W)
    {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω) (hdiff : DifferentiableAt ℝ (fun y ↦ W (t, y)) x) :
    W (t, x) 1 = -α⁻¹ * deriv (fun y ↦ k * W (t, y) 0 ^ γ) x -
      α⁻¹ * (deriv (fun τ ↦ W (τ, x) 1) t + deriv (fun y ↦ W (t, y) 1 ^ 2 / W (t, y) 0) x) := by
  have hρx := (hsol.density_pos ht hx).ne'; have hα := hsol.2.2.1.ne'
  have hmom := ((isIsentropicEulerFrictionSolution_iff_pde.mp hsol).2.2.2.2.2 t ht x hx).2.2
  have hd (i : Fin 2) := ((differentiableAt_pi.mp hdiff) i).hasDerivAt
  have hkin : DifferentiableAt ℝ (fun y ↦ W (t, y) 1 ^ 2 / W (t, y) 0) x := by
    simpa only [Pi.inv_apply, ← div_eq_mul_inv] using
      (((hd 1).fun_pow 2).fun_mul ((hd 0).inv hρx)).differentiableAt
  have hp : DifferentiableAt ℝ (fun y ↦ k * W (t, y) 0 ^ γ) x :=
    (((hd 0).rpow_const (Or.inl hρx)).const_mul k).differentiableAt
  rw [(hkin.hasDerivAt.fun_add hp.hasDerivAt).deriv] at hmom
  field_simp [hα]; linarith
/-- Spatially uniform, exponentially damped non-equilibrium state for isentropic Euler with
stiff friction: `ρ = ρ₀`, `u(t) = u₀ exp (-α t)`. -/
def isentropicFrictionDampedState (ρ₀ u₀ α : ℝ) (q : ℝ × ℝ) : Fin 2 → ℝ :=
  ![ρ₀, ρ₀ * (u₀ * Real.exp (-α * q.1))]
section
variable (ρ₀ u₀ α : ℝ) (q : ℝ × ℝ)
theorem isentropicFrictionDampedState_def : isentropicFrictionDampedState ρ₀ u₀ α =
    fun q ↦ ![ρ₀, ρ₀ * (u₀ * Real.exp (-α * q.1))] := (rfl)
@[simp, grind =] theorem isentropicFrictionDampedState_zero :
    isentropicFrictionDampedState ρ₀ u₀ α q 0 = ρ₀ := (rfl)
@[simp, grind =] theorem isentropicFrictionDampedState_one :
    isentropicFrictionDampedState ρ₀ u₀ α q 1 = ρ₀ * (u₀ * Real.exp (-α * q.1)) := (rfl)
end
/-- Non-vacuity and non-equilibrium witness for `IsIsentropicEulerFrictionSolution`. -/
theorem isIsentropicEulerFrictionSolution_isentropicFrictionDampedState
    {k γ ρ₀ u₀ α : ℝ} (hk : 0 < k) (hγ : 1 < γ) (hρ : 0 < ρ₀) (hα : 0 < α) :
    IsIsentropicEulerFrictionSolution k γ α univ univ (isentropicFrictionDampedState ρ₀ u₀ α) ∧
      (u₀ ≠ 0 → isentropicEulerFrictionSource α (isentropicFrictionDampedState ρ₀ u₀ α (0, 0)) ≠ 0 ∧
        isentropicFrictionDampedState ρ₀ u₀ α (1, 0) ≠
          isentropicFrictionDampedState ρ₀ u₀ α (0, 0)) := by
  refine ⟨⟨hk, hγ, hα, fun _ _ _ _ ↦ hρ, ?_⟩, fun hu₀ ↦ ⟨?_, ?_⟩⟩
  · apply isClassicalBalanceSolution_of_hasDerivAt; intro t _ x _
    have hm : HasDerivAt (fun τ ↦ isentropicFrictionDampedState ρ₀ u₀ α (τ, x) 1)
        (-α * (ρ₀ * (u₀ * Real.exp (-α * t)))) t :=
      hasDerivAt_eq ((hasDerivAt_damped_exp u₀ α t).const_mul ρ₀) (by ring)
    refine ⟨![0, -α * (ρ₀ * (u₀ * Real.exp (-α * t)))], 0,
      hasDerivAt_vec2 (hasDerivAt_const t ρ₀) hm, hasDerivAt_const_of_eq (fun _ ↦ rfl), ?_⟩
    ext i; fin_cases i <;> simp [isentropicFrictionDampedState_one]
  · intro hEq; exact mul_ne_zero hρ.ne' hu₀
      (by simpa using (isentropicEulerFrictionSource_eq_zero_iff hα).mp hEq)
  · intro hEq; exact damped_ne_at_one hρ hα hu₀ (congr_fun hEq 1)
/-- Non-tautology check: zero state fails `IsIsentropicEulerFrictionSolution`. -/
theorem not_isIsentropicEulerFrictionSolution_zero (k γ α : ℝ) :
    ¬ IsIsentropicEulerFrictionSolution k γ α univ univ 0 :=
  fun h ↦ lt_irrefl 0 (h.density_pos (mem_univ 0) (mem_univ 0))
end IsentropicEulerFrictionModel
end
end Papers.arxiv_2510_08134
