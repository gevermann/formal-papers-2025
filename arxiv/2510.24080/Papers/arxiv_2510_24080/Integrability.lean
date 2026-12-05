module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Hagel, "Integrable nonlinear
   oscillators with polynomial invariants: construction, Poincare geometry, and an analytic
   stability boundary", arXiv:2510.24080, https://arxiv.org/abs/2510.24080v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Ermakov
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Integrable Nonlinear Oscillators with Quadratic Polynomial Invariants

Formalization under standard Lean axioms of the normal-form reduction, quadratic invariant
ansatz, partial differential equation characterization, coefficient-comparison ODE systems, and
constant-frequency trigonometric classification for time-dependent nonlinear oscillators.

## Main declarations

* `Papers.arxiv_2510_24080.IsNonlinearOscillatorSol`,
  `Papers.arxiv_2510_24080.IsNonlinearOscillatorSolOn`: global and local second-order nonlinear
  oscillator solution predicates for `z''(t) + f(t) z(t) + g(t) z(t)^m = 0`.
* `Papers.arxiv_2510_24080.courantSnyder_linear_iff`,
  `Papers.arxiv_2510_24080.courantSnyder_nonlinear_iff`,
  `Papers.arxiv_2510_24080.courantSnyder_freq_eq`: Courant–Snyder amplitude-phase normal-form
  reductions for the linear Hill part and the full nonlinear oscillator.
* `Papers.arxiv_2510_24080.oscillatorHamiltonian`,
  `Papers.arxiv_2510_24080.hamilton_eqs_iff_nonlinearOscillatorSol`,
  `Papers.arxiv_2510_24080.hasDerivAt_oscillatorHamiltonian_along_sol`,
  `Papers.arxiv_2510_24080.exists_oscillatorHamiltonian_not_conserved`: time-dependent
  Hamiltonian formulation, orbital time-derivative identity, and explicit non-conservation witness.
* `Papers.arxiv_2510_24080.quadInvariantAnsatz`,
  `Papers.arxiv_2510_24080.SatisfiesInvariantPDESystem`,
  `Papers.arxiv_2510_24080.hasDerivAt_quadInvariantAnsatz_along_sol`,
  `Papers.arxiv_2510_24080.orbitalDeriv_eq_zero_iff_pdeSystem`: quadratic-in-momentum invariant
  ansatz, total orbital derivative expansion, and equivalence with the four-equation PDE system.
* `Papers.arxiv_2510_24080.ansatzCoeff2`, `Papers.arxiv_2510_24080.ansatzCoeff1`,
  `Papers.arxiv_2510_24080.ansatzCoeff0`,
  `Papers.arxiv_2510_24080.pdeSubSystem_ansatzCoeffs`,
  `Papers.arxiv_2510_24080.eq_ansatzCoeffs_of_pdeSubSystem`: polynomial-in-`z` general solution
  of the upper three PDEs and uniqueness via initial values at `z = 0`.
* `Papers.arxiv_2510_24080.SatisfiesQuadCaseODEs`,
  `Papers.arxiv_2510_24080.SatisfiesHigherCaseODEs`,
  `Papers.arxiv_2510_24080.pde0_ansatzCoeffs_quad_iff`,
  `Papers.arxiv_2510_24080.pde0_ansatzCoeffs_higher_iff`: residual of the remaining PDE and
  exact coefficient-comparison ODE characterizations for `m = 2` and `m > 2`.
* `Papers.arxiv_2510_24080.harmonic_alpha1_iff`,
  `Papers.arxiv_2510_24080.thirdOrder_alpha2_iff`,
  `Papers.arxiv_2510_24080.power_relation_iff_exists_scale`,
  `Papers.arxiv_2510_24080.fiveParam_quad_ode_iff`: constant-frequency (`f(t) = ω^2`) linear and
  power-law ODE classifications and the five-parameter nonlinear reduction for `m = 2`.
* `Papers.arxiv_2510_24080.trigEnvelope`, `Papers.arxiv_2510_24080.trigCoupling`,
  `Papers.arxiv_2510_24080.trigEnvelope_pos`,
  `Papers.arxiv_2510_24080.higherCase_constFreq_iff_trigFamily`,
  `Papers.arxiv_2510_24080.generalQuadInvariant`,
  `Papers.arxiv_2510_24080.hasDerivAt_generalQuadInvariant_trig_eq_zero`,
  `Papers.arxiv_2510_24080.generalQuadInvariant_trig_const_on`: three-parameter trigonometric
  integrable family, complete `m > 2` classification, and trajectory conservation for all `m ≥ 2`.

## Source correspondence

Formalizes Section 1 and Sections 2.1–2.2 (equations (2.1)–(2.34)) of Johannes Hagel,
*Integrable nonlinear oscillators with polynomial invariants: construction, Poincaré geometry, and
an analytic stability boundary*, `arXiv:2510.24080v1`:
* Section 1 and equations (2.1)–(2.2): `IsNonlinearOscillatorSol`, `courantSnyder_linear_iff`,
  `courantSnyder_nonlinear_iff`, `oscillatorHamiltonian`.
* Section 2.1, equations (2.3)–(2.17): `quadInvariantAnsatz`, `SatisfiesInvariantPDESystem`,
  `orbitalDeriv_eq_zero_iff_pdeSystem`, `ansatzCoeff2`, `ansatzCoeff1`, `ansatzCoeff0`,
  `pdeSubSystem_ansatzCoeffs`, `eq_ansatzCoeffs_of_pdeSubSystem`, `SatisfiesQuadCaseODEs`,
  `SatisfiesHigherCaseODEs`, `pde0_ansatzCoeffs_quad_iff`, `pde0_ansatzCoeffs_higher_iff`.
* Section 2.2, equations (2.18)–(2.34): `satisfiesQuadCaseODEs_constFreq_iff`,
  `satisfiesHigherCaseODEs_constFreq_iff`, `harmonic_alpha1_iff`, `thirdOrder_alpha2_iff`,
  `power_relation_iff_exists_scale`, `fiveParam_quad_ode_iff`, `trigEnvelope`, `trigCoupling`,
  `higherCase_constFreq_iff_trigFamily`, `generalQuadInvariant`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set PaperLib
open scoped ContDiff Topology

namespace Papers.arxiv_2510_24080

/-! ### 1. Nonlinear Oscillator, Courant–Snyder Reduction, and Hamiltonian -/

/-- Global solution predicate for `z''(t) + f(t) * z(t) + g(t) * z(t) ^ m = 0` on `ℝ`. -/
def IsNonlinearOscillatorSol (f g : ℝ → ℝ) (m : ℕ) (z : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, DifferentiableAt ℝ z t ∧ DifferentiableAt ℝ (deriv z) t ∧
    deriv (deriv z) t + f t * z t + g t * z t ^ m = 0

/-- Definitional unfolding of `IsNonlinearOscillatorSol`. -/
theorem isNonlinearOscillatorSol_def (f g : ℝ → ℝ) (m : ℕ) (z : ℝ → ℝ) :
    IsNonlinearOscillatorSol f g m z = (∀ t : ℝ, DifferentiableAt ℝ z t ∧
      DifferentiableAt ℝ (deriv z) t ∧ deriv (deriv z) t + f t * z t + g t * z t ^ m = 0) := rfl

/-- Pointwise characterization of `IsNonlinearOscillatorSol`. -/
@[simp, grind =]
theorem isNonlinearOscillatorSol_iff {f g : ℝ → ℝ} {m : ℕ} {z : ℝ → ℝ} :
    IsNonlinearOscillatorSol f g m z ↔ ∀ t : ℝ, DifferentiableAt ℝ z t ∧
      DifferentiableAt ℝ (deriv z) t ∧ deriv (deriv z) t + f t * z t + g t * z t ^ m = 0 := Iff.rfl

/-- Local solution predicate for `z''(t) + f(t) * z(t) + g(t) * z(t) ^ m = 0` on `S ⊆ ℝ`. -/
def IsNonlinearOscillatorSolOn (f g : ℝ → ℝ) (m : ℕ) (z : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, DifferentiableAt ℝ z t ∧ DifferentiableAt ℝ (deriv z) t ∧
    deriv (deriv z) t + f t * z t + g t * z t ^ m = 0

/-- Definitional unfolding of `IsNonlinearOscillatorSolOn`. -/
theorem isNonlinearOscillatorSolOn_def (f g : ℝ → ℝ) (m : ℕ) (z : ℝ → ℝ) (S : Set ℝ) :
    IsNonlinearOscillatorSolOn f g m z S = (∀ t ∈ S, DifferentiableAt ℝ z t ∧
      DifferentiableAt ℝ (deriv z) t ∧ deriv (deriv z) t + f t * z t + g t * z t ^ m = 0) := rfl

/-- Pointwise characterization of `IsNonlinearOscillatorSolOn`. -/
@[simp, grind =]
theorem isNonlinearOscillatorSolOn_iff {f g : ℝ → ℝ} {m : ℕ} {z : ℝ → ℝ} {S : Set ℝ} :
    IsNonlinearOscillatorSolOn f g m z S ↔ ∀ t ∈ S, DifferentiableAt ℝ z t ∧
      DifferentiableAt ℝ (deriv z) t ∧ deriv (deriv z) t + f t * z t + g t * z t ^ m = 0 := Iff.rfl

/-- Solving the nonlinear oscillator on `Set.univ` is equivalent to solving it globally on `ℝ`. -/
theorem isNonlinearOscillatorSolOn_univ {f g : ℝ → ℝ} {m : ℕ} {z : ℝ → ℝ} :
    IsNonlinearOscillatorSolOn f g m z Set.univ ↔ IsNonlinearOscillatorSol f g m z := by
  simp [isNonlinearOscillatorSolOn_iff, isNonlinearOscillatorSol_iff]

/-- Restriction of a global nonlinear oscillator solution to any subset `S ⊆ ℝ`. -/
theorem IsNonlinearOscillatorSol.isNonlinearOscillatorSolOn {f g : ℝ → ℝ} {m : ℕ} {z : ℝ → ℝ}
    (h : IsNonlinearOscillatorSol f g m z) (S : Set ℝ) :
    IsNonlinearOscillatorSolOn f g m z S := fun t _ ↦ h t

/-- Subset monotonicity of `IsNonlinearOscillatorSolOn`. -/
theorem IsNonlinearOscillatorSolOn.mono {f g : ℝ → ℝ} {m : ℕ} {z : ℝ → ℝ} {S T : Set ℝ}
    (h : IsNonlinearOscillatorSolOn f g m z T) (hST : S ⊆ T) :
    IsNonlinearOscillatorSolOn f g m z S := fun t ht ↦ h t (hST ht)

/-- When `g = 0`, `IsNonlinearOscillatorSol` coincides with `ODE.IsHillLinearSol`. -/
theorem isNonlinearOscillatorSol_zero_coupling_iff (f : ℝ → ℝ) (m : ℕ) (z : ℝ → ℝ) :
    IsNonlinearOscillatorSol f (fun _ ↦ 0) m z ↔ ODE.IsHillLinearSol f z := by
  simp [isNonlinearOscillatorSol_iff, ODE.isHillLinearSol_def]

private lemma deriv_courantSnyderPhase_eq_zpow {β Φ : ℝ → ℝ}
    (hβ : ∀ t : ℝ, 0 < β t) (hΦ : ∀ t : ℝ, deriv Φ t = (β t)⁻¹) (t : ℝ) :
    deriv Φ t = (Real.sqrt (β t)) ^ (-2 : ℤ) := by
  rw [hΦ t, zpow_neg, zpow_ofNat, Real.sq_sqrt (hβ t).le]

private lemma courantSnyder_second_deriv_operator {f β Φ Φ_inv z : ℝ → ℝ} {freq : ℝ}
    (hβ : ∀ t : ℝ, 0 < β t) (hErm : ODE.IsErmakovSol f (freq ^ 2) (fun t ↦ Real.sqrt (β t)))
    (hΦ_diff : Differentiable ℝ Φ) (hΦ : ∀ t : ℝ, deriv Φ t = (β t)⁻¹)
    (hleft : ∀ t : ℝ, Φ_inv (Φ t) = t) (hright : ∀ s : ℝ, Φ (Φ_inv s) = s)
    (hz : Differentiable ℝ z) (hz' : Differentiable ℝ (deriv z)) (s : ℝ) :
    let y : ℝ → ℝ := fun r ↦ z (Φ_inv r) / Real.sqrt (β (Φ_inv r))
    DifferentiableAt ℝ y s ∧ DifferentiableAt ℝ (deriv y) s ∧
      deriv (deriv y) s + freq ^ 2 * y s =
        (Real.sqrt (β (Φ_inv s))) ^ (3 : ℤ) *
          (deriv (deriv z) (Φ_inv s) + f (Φ_inv s) * z (Φ_inv s)) := by
  let ρ : ℝ → ℝ := fun t ↦ Real.sqrt (β t)
  have hErm_ρ : ODE.IsErmakovSol f (freq ^ 2) ρ := hErm
  have hy_eq : (fun r ↦ z (Φ_inv r) / Real.sqrt (β (Φ_inv r))) =
      fun r ↦ ODE.ermakovGaugeScale ρ z (Φ_inv r) := by
    ext r; simp [ρ, ODE.ermakovGaugeScale_apply, div_eq_inv_mul]
  dsimp only; rw [hy_eq]
  have hρ_ne : ∀ t : ℝ, ρ t ≠ 0 := fun t ↦ (hErm_ρ t).1
  have hd_inv : ∀ r : ℝ, HasDerivAt Φ_inv ((ρ (Φ_inv r)) ^ (2 : ℤ)) r := fun r ↦ by
    refine (ODE.hasDerivAt_inv_reparam_of_ermakovDualModulation hρ_ne hΦ_diff
      (deriv_courantSnyderPhase_eq_zpow hβ hΦ) hleft hright r).congr_deriv ?_
    rw [ODE.ermakovDualModulation_apply, inv_zpow, ← zpow_neg, neg_neg]
  let v : ℝ → ℝ := fun r ↦ ODE.ermakovGaugeScale ρ z (Φ_inv r)
  have hv1 : ∀ r : ℝ, HasDerivAt v
      (-deriv ρ (Φ_inv r) * z (Φ_inv r) + ρ (Φ_inv r) * deriv z (Φ_inv r)) r := fun r ↦ by
    have hne : ρ (Φ_inv r) ≠ 0 := hρ_ne (Φ_inv r)
    refine ((((hErm_ρ (Φ_inv r)).2.1.hasDerivAt.comp r (hd_inv r)).inv hne).mul
      ((hz (Φ_inv r)).hasDerivAt.comp r (hd_inv r))).congr_deriv ?_
    dsimp only [Function.comp_apply, Pi.inv_apply]; rw [zpow_ofNat]; field_simp [hne]
  have hv_deriv : deriv v =
      fun r ↦ -deriv ρ (Φ_inv r) * z (Φ_inv r) + ρ (Φ_inv r) * deriv z (Φ_inv r) :=
    funext fun r ↦ (hv1 r).deriv
  have hne : ρ (Φ_inv s) ≠ 0 := hρ_ne (Φ_inv s)
  have hd1 := (((hErm_ρ (Φ_inv s)).2.2.1.hasDerivAt.comp s (hd_inv s)).neg).mul
    ((hz (Φ_inv s)).hasDerivAt.comp s (hd_inv s))
  have hd2 := ((hErm_ρ (Φ_inv s)).2.1.hasDerivAt.comp s (hd_inv s)).mul
    ((hz' (Φ_inv s)).hasDerivAt.comp s (hd_inv s))
  have hv2 : HasDerivAt (deriv v) (-(freq ^ 2) * v s +
      (ρ (Φ_inv s)) ^ (3 : ℤ) * (deriv (deriv z) (Φ_inv s) + f (Φ_inv s) * z (Φ_inv s))) s := by
    rw [hv_deriv]; refine (hd1.add hd2).congr_deriv ?_
    have hodeρ := (hErm_ρ (Φ_inv s)).2.2.2
    rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv] at hodeρ
    have hρ'' : deriv (deriv ρ) (Φ_inv s) =
        -f (Φ_inv s) * ρ (Φ_inv s) + freq ^ 2 / (ρ (Φ_inv s)) ^ 3 := by linarith
    dsimp only [Function.comp_apply, Pi.neg_apply, v, ODE.ermakovGaugeScale_apply]
    rw [hρ'', zpow_ofNat, zpow_ofNat]; field_simp [hne]; ring
  refine ⟨(hv1 s).differentiableAt, hv2.differentiableAt, ?_⟩
  have hv2_eq : deriv (deriv fun r ↦ ODE.ermakovGaugeScale ρ z (Φ_inv r)) s =
      -(freq ^ 2) * v s +
        (ρ (Φ_inv s)) ^ (3 : ℤ) * (deriv (deriv z) (Φ_inv s) + f (Φ_inv s) * z (Φ_inv s)) :=
    hv2.deriv
  rw [hv2_eq]; dsimp only [v, ρ, ODE.ermakovGaugeScale_apply]; rw [div_eq_inv_mul]; ring

/-- **Courant–Snyder linear normal-form reduction**: if `0 < β t`, `√β` solves
`(√β)'' + f(t) √β = freq^2 (√β)^(-3)`, and `Φ, Φ_inv` are mutually inverse with `Φ' = 1 / β`,
then `y(Φ) = z(Φ_inv Φ) / √(β(Φ_inv Φ))` solves `y'' + freq^2 y = 0` iff `z` solves
`z'' + f(t) z = 0`. -/
theorem courantSnyder_linear_iff {f β Φ Φ_inv z : ℝ → ℝ} {freq : ℝ}
    (hβ : ∀ t : ℝ, 0 < β t) (hErm : ODE.IsErmakovSol f (freq ^ 2) (fun t ↦ Real.sqrt (β t)))
    (hΦ_diff : Differentiable ℝ Φ) (hΦ : ∀ t : ℝ, deriv Φ t = (β t)⁻¹)
    (hleft : ∀ t : ℝ, Φ_inv (Φ t) = t) (hright : ∀ s : ℝ, Φ (Φ_inv s) = s) :
    ODE.IsHillLinearSol (fun _ ↦ freq ^ 2) (fun s ↦ z (Φ_inv s) / Real.sqrt (β (Φ_inv s))) ↔
      ODE.IsHillLinearSol f z := by
  have hy_eq : (fun s ↦ z (Φ_inv s) / Real.sqrt (β (Φ_inv s))) =
      fun s ↦ ODE.ermakovGaugeScale (fun t ↦ Real.sqrt (β t)) z (Φ_inv s) := by
    ext s; simp [ODE.ermakovGaugeScale_apply, div_eq_inv_mul]
  rw [hy_eq]
  exact ODE.isHillLinearSol_ermakovGaugeScale_comp_iff hErm hΦ_diff
    (deriv_courantSnyderPhase_eq_zpow hβ hΦ) hleft hright

/-- **Courant–Snyder nonlinear normal-form reduction**: under `y(Φ) = z(Φ_inv Φ) / √(β(Φ_inv Φ))`
with `0 < β t`, `(√β)'' + f(t) √β = freq^2 (√β)^(-3)`, and `Φ'(t) = 1 / β(t)`,
`z''(t) + f(t) z(t) + g(t) z(t)^m = 0` transforms equivalently into
`y''(Φ) + freq^2 y(Φ) + g(Φ_inv Φ) (√(β(Φ_inv Φ)))^(m + 3) y(Φ)^m = 0`. -/
theorem courantSnyder_nonlinear_iff {f g β Φ Φ_inv z : ℝ → ℝ} {freq : ℝ} {m : ℕ}
    (hβ : ∀ t : ℝ, 0 < β t) (hErm : ODE.IsErmakovSol f (freq ^ 2) (fun t ↦ Real.sqrt (β t)))
    (hΦ_diff : Differentiable ℝ Φ) (hΦ : ∀ t : ℝ, deriv Φ t = (β t)⁻¹)
    (hleft : ∀ t : ℝ, Φ_inv (Φ t) = t) (hright : ∀ s : ℝ, Φ (Φ_inv s) = s) :
    IsNonlinearOscillatorSol (fun _ ↦ freq ^ 2)
        (fun s ↦ g (Φ_inv s) * (Real.sqrt (β (Φ_inv s))) ^ ((m : ℤ) + 3)) m
        (fun s ↦ z (Φ_inv s) / Real.sqrt (β (Φ_inv s))) ↔
      IsNonlinearOscillatorSol f g m z := by
  let ρ : ℝ → ℝ := fun t ↦ Real.sqrt (β t)
  let y : ℝ → ℝ := fun s ↦ z (Φ_inv s) / ρ (Φ_inv s)
  have hρ_ne : ∀ t : ℝ, ρ t ≠ 0 := fun t ↦ (Real.sqrt_pos.mpr (hβ t)).ne'
  constructor
  · intro hy
    have hz_eq : z = fun t ↦ ρ t * y (Φ t) := by
      ext t; simp [y, hleft t, mul_div_cancel₀ _ (hρ_ne t)]
    rw [hz_eq]; intro t
    obtain ⟨hd1, hd2, hid⟩ := ODE.deriv_deriv_mul_comp_reparam_of_isErmakovSol hErm hΦ_diff
      (deriv_courantSnyderPhase_eq_zpow hβ hΦ) (fun s ↦ (hy s).1) (fun s ↦ (hy s).2.1) t
    refine ⟨hd1, hd2, ?_⟩
    have hlin : deriv (deriv y) (Φ t) + freq ^ 2 * y (Φ t) =
        -g (Φ_inv (Φ t)) * (ρ (Φ_inv (Φ t))) ^ ((m : ℤ) + 3) * (y (Φ t)) ^ m := by
      linarith [(hy (Φ t)).2.2]
    have hid' : deriv (deriv fun w ↦ ρ w * y (Φ w)) t + f t * (ρ t * y (Φ t)) +
        g t * (ρ t * y (Φ t)) ^ m =
        (ρ t) ^ (-3 : ℤ) * (deriv (deriv y) (Φ t) + freq ^ 2 * y (Φ t)) +
          g t * (ρ t * y (Φ t)) ^ m := by linear_combination hid
    rw [hid', hlin, hleft t,
      show (ρ t) ^ (-3 : ℤ) * (-g t * (ρ t) ^ ((m : ℤ) + 3) * y (Φ t) ^ m) =
        -g t * ((ρ t) ^ (-3 : ℤ) * (ρ t) ^ ((m : ℤ) + 3)) * y (Φ t) ^ m by ring,
      ← zpow_add₀ (hρ_ne t), show (-3 : ℤ) + ((m : ℤ) + 3) = (m : ℤ) by ring,
      zpow_natCast, mul_pow]
    ring
  · intro hz s
    obtain ⟨hd1, hd2, hid⟩ := courantSnyder_second_deriv_operator hβ hErm hΦ_diff hΦ hleft hright
      (fun t ↦ (hz t).1) (fun t ↦ (hz t).2.1) s
    refine ⟨hd1, hd2, ?_⟩
    have hlin : deriv (deriv z) (Φ_inv s) + f (Φ_inv s) * z (Φ_inv s) =
        -g (Φ_inv s) * z (Φ_inv s) ^ m := by linarith [(hz (Φ_inv s)).2.2]
    have hid' : deriv (deriv y) s + freq ^ 2 * y s +
        g (Φ_inv s) * (ρ (Φ_inv s)) ^ ((m : ℤ) + 3) * (y s) ^ m =
        (ρ (Φ_inv s)) ^ (3 : ℤ) * (deriv (deriv z) (Φ_inv s) + f (Φ_inv s) * z (Φ_inv s)) +
          g (Φ_inv s) * (ρ (Φ_inv s)) ^ ((m : ℤ) + 3) * (y s) ^ m := by linear_combination hid
    have hy_pow : (y s) ^ m = z (Φ_inv s) ^ m * (ρ (Φ_inv s)) ^ (-(m : ℤ)) := by
      dsimp only [y]; rw [div_pow, zpow_neg, zpow_natCast, div_eq_mul_inv]
    rw [hid', hlin, hy_pow,
      show g (Φ_inv s) * (ρ (Φ_inv s)) ^ ((m : ℤ) + 3) *
        (z (Φ_inv s) ^ m * (ρ (Φ_inv s)) ^ (-(m : ℤ))) =
        g (Φ_inv s) * ((ρ (Φ_inv s)) ^ ((m : ℤ) + 3) * (ρ (Φ_inv s)) ^ (-(m : ℤ))) *
          z (Φ_inv s) ^ m by ring,
      ← zpow_add₀ (hρ_ne (Φ_inv s)), show ((m : ℤ) + 3) + -(m : ℤ) = (3 : ℤ) by ring]
    ring

/-- Phase-advance frequency relation `freq = Φ(T) / (2π)`. -/
theorem courantSnyder_freq_eq {Φ : ℝ → ℝ} {T freq : ℝ}
    (hΦ0 : Φ 0 = 0) (hadv : Φ T - Φ 0 = 2 * Real.pi * freq) :
    freq = Φ T / (2 * Real.pi) := by
  rw [hΦ0, sub_zero] at hadv
  exact eq_div_of_mul_eq (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by linarith)

/-- Time-dependent Hamiltonian
`H(z, p, t) = p^2 / 2 + (f(t) / 2) z^2 + (g(t) / (m + 1)) z^(m + 1)`. -/
noncomputable def oscillatorHamiltonian (f g : ℝ → ℝ) (m : ℕ) (z p t : ℝ) : ℝ :=
  p ^ 2 / 2 + f t / 2 * z ^ 2 + g t / ((m : ℝ) + 1) * z ^ (m + 1)

/-- Function-level unfolding of `oscillatorHamiltonian`. -/
theorem oscillatorHamiltonian_def (f g : ℝ → ℝ) (m : ℕ) :
    oscillatorHamiltonian f g m =
      fun z p t ↦ p ^ 2 / 2 + f t / 2 * z ^ 2 + g t / ((m : ℝ) + 1) * z ^ (m + 1) := rfl

/-- Pointwise evaluation of `oscillatorHamiltonian`. -/
@[simp, grind =]
theorem oscillatorHamiltonian_apply (f g : ℝ → ℝ) (m : ℕ) (z p t : ℝ) :
    oscillatorHamiltonian f g m z p t =
      p ^ 2 / 2 + f t / 2 * z ^ 2 + g t / ((m : ℝ) + 1) * z ^ (m + 1) := rfl

/-- Partial derivative of `oscillatorHamiltonian` with respect to momentum `p` equals `p`. -/
theorem deriv_oscillatorHamiltonian_p (f g : ℝ → ℝ) (m : ℕ) (z p t : ℝ) :
    deriv (fun q ↦ oscillatorHamiltonian f g m z q t) p = p := by
  refine ((((hasDerivAt_id' p).pow 2).div_const 2).add_const
    (f t / 2 * z ^ 2 + g t / ((m : ℝ) + 1) * z ^ (m + 1))).congr_of_eventuallyEq
    (Eventually.of_forall fun q ↦ ?_) |>.congr_deriv ?_ |>.deriv
  · simp only [oscillatorHamiltonian_apply, Pi.pow_apply]; ring
  · simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]; ring

/-- Partial derivative of `oscillatorHamiltonian` with respect to position `z` equals
`f(t) z + g(t) z^m`. -/
theorem deriv_oscillatorHamiltonian_z (f g : ℝ → ℝ) (m : ℕ) (z p t : ℝ) :
    deriv (fun x ↦ oscillatorHamiltonian f g m x p t) z = f t * z + g t * z ^ m := by
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hd1 : HasDerivAt (fun x : ℝ ↦ f t / 2 * x ^ 2) (f t * z) z :=
    (((hasDerivAt_id' z).pow 2).const_mul (f t / 2)).congr_deriv
      (by simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]; ring)
  have hd2 : HasDerivAt (fun x : ℝ ↦ g t / ((m : ℝ) + 1) * x ^ (m + 1)) (g t * z ^ m) z :=
    (((hasDerivAt_id' z).pow (m + 1)).const_mul (g t / ((m : ℝ) + 1))).congr_deriv
      (by simp only [Nat.add_one_sub_one, Nat.cast_add, Nat.cast_one]; field_simp [hm1])
  exact (((hd1.add hd2).const_add (p ^ 2 / 2)).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ by simp only [oscillatorHamiltonian_apply, Pi.add_apply]; ring)
    ).deriv

/-- Partial derivative of `oscillatorHamiltonian` with respect to time `t`. -/
theorem hasDerivAt_oscillatorHamiltonian_t {f g : ℝ → ℝ} (m : ℕ) (z p : ℝ) {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    HasDerivAt (fun s ↦ oscillatorHamiltonian f g m z p s)
      (deriv f t / 2 * z ^ 2 + deriv g t / ((m : ℝ) + 1) * z ^ (m + 1)) t :=
  ((((hf.hasDerivAt.div_const 2).mul_const (z ^ 2)).add
    ((hg.hasDerivAt.div_const ((m : ℝ) + 1)).mul_const (z ^ (m + 1)))).const_add
    (p ^ 2 / 2)).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by simp only [oscillatorHamiltonian_apply, Pi.add_apply]; ring)

/-- Equivalence between Hamilton's canonical equations and `IsNonlinearOscillatorSol`. -/
theorem hamilton_eqs_iff_nonlinearOscillatorSol (f g : ℝ → ℝ) (m : ℕ) (z : ℝ → ℝ) :
    (∃ p : ℝ → ℝ,
      (∀ t : ℝ, HasDerivAt z (deriv (fun q ↦ oscillatorHamiltonian f g m (z t) q t) (p t)) t ∧
        HasDerivAt p (-deriv (fun x ↦ oscillatorHamiltonian f g m x (p t) t) (z t)) t)) ↔
      IsNonlinearOscillatorSol f g m z := by
  simp only [deriv_oscillatorHamiltonian_p, deriv_oscillatorHamiltonian_z]
  constructor
  · rintro ⟨p, hp⟩ t
    have hp_eq : p = deriv z := funext fun s ↦ (hp s).1.deriv.symm
    subst hp_eq
    exact ⟨(hp t).1.differentiableAt, (hp t).2.differentiableAt, by rw [(hp t).2.deriv]; ring⟩
  · intro hz; exact ⟨deriv z, fun t ↦ ⟨(hz t).1.hasDerivAt,
      (hz t).2.1.hasDerivAt.congr_deriv (by linarith [(hz t).2.2])⟩⟩

/-- Orbital time-derivative identity `d/dt H(z(t), z'(t), t) = ∂H/∂t` along solutions. -/
theorem hasDerivAt_oscillatorHamiltonian_along_sol {f g z : ℝ → ℝ} {m : ℕ} {S : Set ℝ} {t : ℝ}
    (hz : IsNonlinearOscillatorSolOn f g m z S) (ht : t ∈ S)
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    HasDerivAt (fun s ↦ oscillatorHamiltonian f g m (z s) (deriv z s) s)
      (deriv f t / 2 * (z t) ^ 2 + deriv g t / ((m : ℝ) + 1) * (z t) ^ (m + 1)) t := by
  obtain ⟨hdz, hdz', hode⟩ := hz t ht
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hp_term : HasDerivAt (fun s ↦ (deriv z s) ^ 2 / 2) (deriv z t * deriv (deriv z) t) t :=
    ((hdz'.hasDerivAt.pow 2).div_const 2).congr_deriv
      (by simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]; ring)
  have hf_term : HasDerivAt (fun s ↦ f s / 2 * (z s) ^ 2)
      (deriv f t / 2 * (z t) ^ 2 + f t * z t * deriv z t) t :=
    ((hf.hasDerivAt.div_const 2).mul (hdz.hasDerivAt.pow 2)).congr_deriv
      (by simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat, Pi.pow_apply]; ring)
  have hg_term : HasDerivAt (fun s ↦ g s / ((m : ℝ) + 1) * (z s) ^ (m + 1))
      (deriv g t / ((m : ℝ) + 1) * (z t) ^ (m + 1) + g t * (z t) ^ m * deriv z t) t :=
    ((hg.hasDerivAt.div_const ((m : ℝ) + 1)).mul (hdz.hasDerivAt.pow (m + 1))).congr_deriv
      (by simp only [Nat.add_one_sub_one, Nat.cast_add, Nat.cast_one, Pi.pow_apply]; field_simp)
  refine (((hp_term.add hf_term).add hg_term).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp only [oscillatorHamiltonian_apply, Pi.add_apply]
  · rw [show deriv (deriv z) t = -f t * z t - g t * z t ^ m by linarith]; ring

/-- Concrete non-conservation witness for the explicitly time-dependent Hamiltonian: for `m = 2`,
`f(t) = 1`, `g(t) = -2 * exp(-t)`, and `z(t) = exp(t)`, both `∂H/∂t` and `dH/dt` are nonzero at
`t = 0` and `H(z(1), z'(1), 1) ≠ H(z(0), z'(0), 0)`. -/
theorem exists_oscillatorHamiltonian_not_conserved :
    let f : ℝ → ℝ := fun _ ↦ 1
    let g : ℝ → ℝ := fun t ↦ -2 * Real.exp (-t)
    let z : ℝ → ℝ := Real.exp
    IsNonlinearOscillatorSol f g 2 z ∧
      deriv (fun s ↦ oscillatorHamiltonian f g 2 (z 0) (deriv z 0) s) 0 ≠ 0 ∧
      deriv (fun s ↦ oscillatorHamiltonian f g 2 (z s) (deriv z s) s) 0 ≠ 0 ∧
      oscillatorHamiltonian f g 2 (z 1) (deriv z 1) 1 ≠
        oscillatorHamiltonian f g 2 (z 0) (deriv z 0) 0 := by
  let f : ℝ → ℝ := fun _ ↦ 1
  let g : ℝ → ℝ := fun t ↦ -2 * Real.exp (-t)
  let z : ℝ → ℝ := Real.exp
  have hz_sol : IsNonlinearOscillatorSol f g 2 z := fun t ↦ by
    refine ⟨Real.differentiable_exp t, Real.deriv_exp ▸ Real.differentiable_exp t, ?_⟩
    rw [Real.deriv_exp, Real.deriv_exp]; dsimp only [f, g, z]
    have hexp : Real.exp (-t) * Real.exp t ^ 2 = Real.exp t := by
      rw [sq, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    linear_combination -2 * hexp
  have hdg : ∀ t : ℝ, HasDerivAt g (2 * Real.exp (-t)) t := fun t ↦
    (((hasDerivAt_id' t).neg.exp).const_mul (-2)).congr_deriv (by simp only [Pi.neg_apply]; ring)
  have hdf : DifferentiableAt ℝ f 0 := differentiableAt_const 1
  have hpart := hasDerivAt_oscillatorHamiltonian_t (f := f) (g := g) 2 (z 0) (deriv z 0)
    hdf (hdg 0).differentiableAt
  have horb := hasDerivAt_oscillatorHamiltonian_along_sol
    (hz_sol.isNonlinearOscillatorSolOn Set.univ) (mem_univ 0) hdf (hdg 0).differentiableAt
  have hval : deriv f 0 / 2 * (z 0) ^ 2 +
      deriv g 0 / (((2 : ℕ) : ℝ) + 1) * (z 0) ^ (2 + 1) = 2 / 3 := by
    rw [deriv_const 0 1, (hdg 0).deriv]; dsimp only [z]; norm_num
  refine ⟨hz_sol, by rw [hpart.deriv, hval]; norm_num, by rw [horb.deriv, hval]; norm_num, ?_⟩
  rw [Real.deriv_exp]
  change oscillatorHamiltonian f g 2 (Real.exp 1) (Real.exp 1) 1 ≠
    oscillatorHamiltonian f g 2 (Real.exp 0) (Real.exp 0) 0
  simp only [oscillatorHamiltonian_apply, Real.exp_zero, one_pow]; dsimp only [f, g]
  rw [neg_zero, Real.exp_zero, mul_one, mul_one]; intro heq
  have hexp_mul : Real.exp (-1) * Real.exp 1 ^ (2 + 1) = Real.exp 1 ^ 2 := by
    rw [pow_succ', ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hexp_gt : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hsq_gt : 1 < Real.exp 1 ^ 2 := by nlinarith
  have h1 : -2 * Real.exp (-1) / ((2 : ℕ) + 1 : ℝ) * Real.exp 1 ^ (2 + 1) =
      -(2 / 3 : ℝ) * Real.exp 1 ^ 2 := by
    calc -2 * Real.exp (-1) / ((2 : ℕ) + 1 : ℝ) * Real.exp 1 ^ (2 + 1)
        = (-2 / ((2 : ℕ) + 1 : ℝ)) * (Real.exp (-1) * Real.exp 1 ^ (2 + 1)) := by ring
      _ = -(2 / 3 : ℝ) * Real.exp 1 ^ 2 := by rw [hexp_mul]; norm_num
  rw [h1] at heq; linarith

/-! ### 2. Quadratic Invariant Ansatz and Partial Differential Equation System -/

/-- Quadratic-in-momentum invariant ansatz `I(z, p, t) = a₀(z, t) + a₁(z, t) p + a₂(z, t) p^2`. -/
def quadInvariantAnsatz (a₀ a₁ a₂ : ℝ → ℝ → ℝ) (z p t : ℝ) : ℝ :=
  a₀ z t + a₁ z t * p + a₂ z t * p ^ 2

/-- Function-level unfolding of `quadInvariantAnsatz`. -/
theorem quadInvariantAnsatz_def (a₀ a₁ a₂ : ℝ → ℝ → ℝ) :
    quadInvariantAnsatz a₀ a₁ a₂ = fun z p t ↦ a₀ z t + a₁ z t * p + a₂ z t * p ^ 2 := rfl

/-- Pointwise evaluation of `quadInvariantAnsatz`. -/
@[simp, grind =]
theorem quadInvariantAnsatz_apply (a₀ a₁ a₂ : ℝ → ℝ → ℝ) (z p t : ℝ) :
    quadInvariantAnsatz a₀ a₁ a₂ z p t = a₀ z t + a₁ z t * p + a₂ z t * p ^ 2 := rfl

/-- Formal orbital time-derivative polynomial of `quadInvariantAnsatz` along
`z' = p`, `p' = -(f(t) z + g(t) z^m)`. -/
noncomputable def quadInvariantOrbitalDeriv (f g : ℝ → ℝ) (m : ℕ) (a₀ a₁ a₂ : ℝ → ℝ → ℝ)
    (z p t : ℝ) : ℝ :=
  (-a₁ z t * (z * f t + z ^ m * g t) + deriv (fun s ↦ a₀ z s) t) +
    (-2 * a₂ z t * (z * f t + z ^ m * g t) +
      deriv (fun x ↦ a₀ x t) z + deriv (fun s ↦ a₁ z s) t) * p +
    (deriv (fun x ↦ a₁ x t) z + deriv (fun s ↦ a₂ z s) t) * p ^ 2 +
    deriv (fun x ↦ a₂ x t) z * p ^ 3

/-- Function-level unfolding of `quadInvariantOrbitalDeriv`. -/
theorem quadInvariantOrbitalDeriv_def (f g : ℝ → ℝ) (m : ℕ) (a₀ a₁ a₂ : ℝ → ℝ → ℝ) :
    quadInvariantOrbitalDeriv f g m a₀ a₁ a₂ = fun z p t ↦
      (-a₁ z t * (z * f t + z ^ m * g t) + deriv (fun s ↦ a₀ z s) t) +
        (-2 * a₂ z t * (z * f t + z ^ m * g t) +
          deriv (fun x ↦ a₀ x t) z + deriv (fun s ↦ a₁ z s) t) * p +
        (deriv (fun x ↦ a₁ x t) z + deriv (fun s ↦ a₂ z s) t) * p ^ 2 +
        deriv (fun x ↦ a₂ x t) z * p ^ 3 := rfl

/-- Pointwise evaluation of `quadInvariantOrbitalDeriv`. -/
@[simp, grind =]
theorem quadInvariantOrbitalDeriv_apply (f g : ℝ → ℝ) (m : ℕ) (a₀ a₁ a₂ : ℝ → ℝ → ℝ)
    (z p t : ℝ) :
    quadInvariantOrbitalDeriv f g m a₀ a₁ a₂ z p t =
      (-a₁ z t * (z * f t + z ^ m * g t) + deriv (fun s ↦ a₀ z s) t) +
        (-2 * a₂ z t * (z * f t + z ^ m * g t) +
          deriv (fun x ↦ a₀ x t) z + deriv (fun s ↦ a₁ z s) t) * p +
        (deriv (fun x ↦ a₁ x t) z + deriv (fun s ↦ a₂ z s) t) * p ^ 2 +
        deriv (fun x ↦ a₂ x t) z * p ^ 3 := rfl

private lemma hasDerivAt_bivar_comp {a : ℝ → ℝ → ℝ} {z : ℝ → ℝ} {t : ℝ}
    (ha : ContDiff ℝ 1 (Function.uncurry a)) (hz : DifferentiableAt ℝ z t) :
    HasDerivAt (fun s ↦ a (z s) s)
      (deriv (fun x ↦ a x t) (z t) * deriv z t + deriv (fun s ↦ a (z t) s) t) t := by
  let F : ℝ × ℝ → ℝ := Function.uncurry a
  have hF : DifferentiableAt ℝ F (z t, t) := (ha.differentiable one_ne_zero).differentiableAt
  have hcomp : HasDerivAt (fun s ↦ F (z s, s)) (fderiv ℝ F (z t, t) (deriv z t, 1)) t :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (z s, s)) t hF.hasFDerivAt
      (hz.hasDerivAt.prodMk (hasDerivAt_id' t))
  have hc_zt : HasDerivAt (fun _ : ℝ ↦ t) 0 (z t) := hasDerivAt_const (z t) t
  have hc_tz : HasDerivAt (fun _ : ℝ ↦ z t) 0 t := hasDerivAt_const t (z t)
  have hx : HasDerivAt (fun x ↦ a x t) (fderiv ℝ F (z t, t) (1, 0)) (z t) :=
    HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ ↦ (x, t)) (z t) hF.hasFDerivAt
      ((hasDerivAt_id' (z t)).prodMk hc_zt)
  have hs : HasDerivAt (fun s ↦ a (z t) s) (fderiv ℝ F (z t, t) (0, 1)) t :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (z t, s)) t hF.hasFDerivAt
      (hc_tz.prodMk (hasDerivAt_id' t))
  refine hcomp.congr_deriv ?_
  have hdecomp : (deriv z t, (1 : ℝ)) = deriv z t • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hdecomp, map_add, map_smul, smul_eq_mul, ← hx.deriv, ← hs.deriv, mul_comm]

/-- **Total orbital time derivative of the quadratic ansatz** along solutions of the oscillator. -/
theorem hasDerivAt_quadInvariantAnsatz_along_sol {f g z : ℝ → ℝ} {m : ℕ}
    {a₀ a₁ a₂ : ℝ → ℝ → ℝ} {S : Set ℝ} {t : ℝ}
    (ha₀ : ContDiff ℝ 1 (Function.uncurry a₀)) (ha₁ : ContDiff ℝ 1 (Function.uncurry a₁))
    (ha₂ : ContDiff ℝ 1 (Function.uncurry a₂))
    (hz : IsNonlinearOscillatorSolOn f g m z S) (ht : t ∈ S) :
    HasDerivAt (fun s ↦ quadInvariantAnsatz a₀ a₁ a₂ (z s) (deriv z s) s)
      (quadInvariantOrbitalDeriv f g m a₀ a₁ a₂ (z t) (deriv z t) t) t := by
  obtain ⟨hdz, hdz', hode⟩ := hz t ht
  have hd0 := hasDerivAt_bivar_comp ha₀ hdz
  have hd1 := (hasDerivAt_bivar_comp ha₁ hdz).mul hdz'.hasDerivAt
  have hd2 := (hasDerivAt_bivar_comp ha₂ hdz).mul (hdz'.hasDerivAt.pow 2)
  refine (((hd0.add hd1).add hd2).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp only [quadInvariantAnsatz_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
  · simp only [quadInvariantOrbitalDeriv_apply, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat,
      Pi.pow_apply]
    rw [show deriv (deriv z) t = -(z t * f t + z t ^ m * g t) by linarith]; ring

/-- Partial differential equation system characterizing quadratic-in-momentum invariants of
`z'' + f(t) z + g(t) z^m = 0`, bundling `C¹` joint regularity of `(a₀, a₁, a₂)` on `ℝ × ℝ`. -/
def SatisfiesInvariantPDESystem (f g : ℝ → ℝ) (m : ℕ) (a₀ a₁ a₂ : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 (Function.uncurry a₀) ∧ ContDiff ℝ 1 (Function.uncurry a₁) ∧
  ContDiff ℝ 1 (Function.uncurry a₂) ∧ ∀ z t : ℝ,
    -a₁ z t * (z * f t + z ^ m * g t) + deriv (fun s ↦ a₀ z s) t = 0 ∧
    -2 * a₂ z t * (z * f t + z ^ m * g t) +
      deriv (fun x ↦ a₀ x t) z + deriv (fun s ↦ a₁ z s) t = 0 ∧
    deriv (fun x ↦ a₁ x t) z + deriv (fun s ↦ a₂ z s) t = 0 ∧
    deriv (fun x ↦ a₂ x t) z = 0

/-- Definitional unfolding of `SatisfiesInvariantPDESystem`. -/
theorem satisfiesInvariantPDESystem_def (f g : ℝ → ℝ) (m : ℕ) (a₀ a₁ a₂ : ℝ → ℝ → ℝ) :
    SatisfiesInvariantPDESystem f g m a₀ a₁ a₂ =
      (ContDiff ℝ 1 (Function.uncurry a₀) ∧ ContDiff ℝ 1 (Function.uncurry a₁) ∧
       ContDiff ℝ 1 (Function.uncurry a₂) ∧ ∀ z t : ℝ,
         -a₁ z t * (z * f t + z ^ m * g t) + deriv (fun s ↦ a₀ z s) t = 0 ∧
         -2 * a₂ z t * (z * f t + z ^ m * g t) +
           deriv (fun x ↦ a₀ x t) z + deriv (fun s ↦ a₁ z s) t = 0 ∧
         deriv (fun x ↦ a₁ x t) z + deriv (fun s ↦ a₂ z s) t = 0 ∧
         deriv (fun x ↦ a₂ x t) z = 0) := rfl

/-- Pointwise characterization of `SatisfiesInvariantPDESystem`. -/
@[simp, grind =]
theorem satisfiesInvariantPDESystem_iff {f g : ℝ → ℝ} {m : ℕ} {a₀ a₁ a₂ : ℝ → ℝ → ℝ} :
    SatisfiesInvariantPDESystem f g m a₀ a₁ a₂ ↔
      ContDiff ℝ 1 (Function.uncurry a₀) ∧ ContDiff ℝ 1 (Function.uncurry a₁) ∧
      ContDiff ℝ 1 (Function.uncurry a₂) ∧ ∀ z t : ℝ,
        -a₁ z t * (z * f t + z ^ m * g t) + deriv (fun s ↦ a₀ z s) t = 0 ∧
        -2 * a₂ z t * (z * f t + z ^ m * g t) +
          deriv (fun x ↦ a₀ x t) z + deriv (fun s ↦ a₁ z s) t = 0 ∧
        deriv (fun x ↦ a₁ x t) z + deriv (fun s ↦ a₂ z s) t = 0 ∧
        deriv (fun x ↦ a₂ x t) z = 0 := Iff.rfl

private lemma cubic_poly_eq_zero_iff {c₀ c₁ c₂ c₃ : ℝ} :
    (∀ p : ℝ, c₀ + c₁ * p + c₂ * p ^ 2 + c₃ * p ^ 3 = 0) ↔
      c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have hm1 := h (-1); have h2 := h 2
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩ p; ring

/-- **Equivalence between vanishing orbital derivative and the four-equation PDE system**. -/
theorem orbitalDeriv_eq_zero_iff_pdeSystem {f g : ℝ → ℝ} {m : ℕ} {a₀ a₁ a₂ : ℝ → ℝ → ℝ}
    (ha₀ : ContDiff ℝ 1 (Function.uncurry a₀)) (ha₁ : ContDiff ℝ 1 (Function.uncurry a₁))
    (ha₂ : ContDiff ℝ 1 (Function.uncurry a₂)) :
    (∀ z p t : ℝ, quadInvariantOrbitalDeriv f g m a₀ a₁ a₂ z p t = 0) ↔
      SatisfiesInvariantPDESystem f g m a₀ a₁ a₂ := by
  rw [satisfiesInvariantPDESystem_iff]
  exact ⟨fun h ↦ ⟨ha₀, ha₁, ha₂, fun z t ↦ cubic_poly_eq_zero_iff.mp fun p ↦ h z p t⟩,
    fun ⟨_, _, _, hpde⟩ z p t ↦ cubic_poly_eq_zero_iff.mpr (hpde z t) p⟩

/-- Explicit quadratic-in-`p` coefficient `a₂(z, t) = α₂(t)`. -/
def ansatzCoeff2 (α₂ : ℝ → ℝ) (_z t : ℝ) : ℝ := α₂ t

/-- Function-level unfolding of `ansatzCoeff2`. -/
theorem ansatzCoeff2_def (α₂ : ℝ → ℝ) : ansatzCoeff2 α₂ = fun _z t ↦ α₂ t := rfl

/-- Pointwise evaluation of `ansatzCoeff2`. -/
@[simp, grind =]
theorem ansatzCoeff2_apply (α₂ : ℝ → ℝ) (z t : ℝ) : ansatzCoeff2 α₂ z t = α₂ t := rfl

/-- Explicit linear-in-`p` coefficient `a₁(z, t) = -α₂'(t) * z + α₁(t)`. -/
noncomputable def ansatzCoeff1 (α₁ α₂ : ℝ → ℝ) (z t : ℝ) : ℝ := -deriv α₂ t * z + α₁ t

/-- Function-level unfolding of `ansatzCoeff1`. -/
theorem ansatzCoeff1_def (α₁ α₂ : ℝ → ℝ) :
    ansatzCoeff1 α₁ α₂ = fun z t ↦ -deriv α₂ t * z + α₁ t := rfl

/-- Pointwise evaluation of `ansatzCoeff1`. -/
@[simp, grind =]
theorem ansatzCoeff1_apply (α₁ α₂ : ℝ → ℝ) (z t : ℝ) :
    ansatzCoeff1 α₁ α₂ z t = -deriv α₂ t * z + α₁ t := rfl

/-- Explicit momentum-independent coefficient
`a₀(z, t) = z^2 α₂(t) f(t) + (2 / (m + 1)) z^(m + 1) α₂(t) g(t) - z α₁'(t) +`
`(1 / 2) z^2 α₂''(t) + α₀(t)`. -/
noncomputable def ansatzCoeff0 (f g : ℝ → ℝ) (m : ℕ) (α₀ α₁ α₂ : ℝ → ℝ) (z t : ℝ) : ℝ :=
  z ^ 2 * α₂ t * f t + 2 / ((m : ℝ) + 1) * z ^ (m + 1) * α₂ t * g t -
    z * deriv α₁ t + (1 / 2 : ℝ) * z ^ 2 * deriv (deriv α₂) t + α₀ t

/-- Function-level unfolding of `ansatzCoeff0`. -/
theorem ansatzCoeff0_def (f g : ℝ → ℝ) (m : ℕ) (α₀ α₁ α₂ : ℝ → ℝ) :
    ansatzCoeff0 f g m α₀ α₁ α₂ = fun z t ↦
      z ^ 2 * α₂ t * f t + 2 / ((m : ℝ) + 1) * z ^ (m + 1) * α₂ t * g t -
        z * deriv α₁ t + (1 / 2 : ℝ) * z ^ 2 * deriv (deriv α₂) t + α₀ t := rfl

/-- Pointwise evaluation of `ansatzCoeff0`. -/
@[simp, grind =]
theorem ansatzCoeff0_apply (f g : ℝ → ℝ) (m : ℕ) (α₀ α₁ α₂ : ℝ → ℝ) (z t : ℝ) :
    ansatzCoeff0 f g m α₀ α₁ α₂ z t =
      z ^ 2 * α₂ t * f t + 2 / ((m : ℝ) + 1) * z ^ (m + 1) * α₂ t * g t -
        z * deriv α₁ t + (1 / 2 : ℝ) * z ^ 2 * deriv (deriv α₂) t + α₀ t := rfl

private lemma deriv_ansatzCoeff0_z (f g : ℝ → ℝ) (m : ℕ) (α₀ α₁ α₂ : ℝ → ℝ) (z t : ℝ) :
    HasDerivAt (fun x ↦ ansatzCoeff0 f g m α₀ α₁ α₂ x t)
      (2 * α₂ t * (z * f t + z ^ m * g t) - deriv α₁ t + z * deriv (deriv α₂) t) z := by
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 * α₂ t * f t) (2 * z * α₂ t * f t) z :=
    ((((hasDerivAt_id' z).pow 2).mul_const (α₂ t)).mul_const (f t)).congr_deriv
      (by simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]; ring)
  have hd2 : HasDerivAt (fun x : ℝ ↦ 2 / ((m : ℝ) + 1) * x ^ (m + 1) * α₂ t * g t)
      (2 * z ^ m * α₂ t * g t) z :=
    (((((hasDerivAt_id' z).pow (m + 1)).const_mul (2 / ((m : ℝ) + 1))).mul_const
      (α₂ t)).mul_const (g t)).congr_deriv
      (by simp only [Nat.add_one_sub_one, Nat.cast_add, Nat.cast_one]; field_simp [hm1])
  have hd3 : HasDerivAt (fun x : ℝ ↦ x * deriv α₁ t) (deriv α₁ t) z := by
    simpa only [one_mul] using (hasDerivAt_id' z).mul_const (deriv α₁ t)
  have hd4 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2 * deriv (deriv α₂) t)
      (z * deriv (deriv α₂) t) z :=
    ((((hasDerivAt_id' z).pow 2).const_mul (1 / 2 : ℝ)).mul_const
      (deriv (deriv α₂) t)).congr_deriv
      (by simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]; ring)
  refine (((((hd1.add hd2).sub hd3).add hd4).add_const (α₀ t)).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ ?_)).congr_deriv (by ring)
  simp only [ansatzCoeff0_apply, Pi.add_apply, Pi.sub_apply]

/-- **Forward direction of the PDE subsystem integration**: `ansatzCoeff0`, `ansatzCoeff1`,
`ansatzCoeff2` satisfy the upper three PDEs identically on `ℝ × ℝ`. -/
theorem pdeSubSystem_ansatzCoeffs (f g α₀ : ℝ → ℝ) (m : ℕ) {α₁ α₂ : ℝ → ℝ}
    (hα₁ : Differentiable ℝ α₁) (hα₂ : Differentiable ℝ α₂)
    (hα₂' : Differentiable ℝ (deriv α₂)) (z t : ℝ) :
    let a₀ := ansatzCoeff0 f g m α₀ α₁ α₂
    let a₁ := ansatzCoeff1 α₁ α₂
    let a₂ := ansatzCoeff2 α₂
    (-2 * a₂ z t * (z * f t + z ^ m * g t) +
        deriv (fun x ↦ a₀ x t) z + deriv (fun s ↦ a₁ z s) t = 0) ∧
      deriv (fun x ↦ a₁ x t) z + deriv (fun s ↦ a₂ z s) t = 0 ∧
      deriv (fun x ↦ a₂ x t) z = 0 := by
  dsimp only
  have ha1_z : deriv (fun x ↦ ansatzCoeff1 α₁ α₂ x t) z = -deriv α₂ t := by
    have hd : HasDerivAt (fun x ↦ -deriv α₂ t * x + α₁ t) (-deriv α₂ t) z := by
      simpa only [mul_one] using ((hasDerivAt_id' z).const_mul (-deriv α₂ t)).add_const (α₁ t)
    exact hd.deriv
  have ha1_t : deriv (fun s ↦ ansatzCoeff1 α₁ α₂ z s) t =
      -deriv (deriv α₂) t * z + deriv α₁ t :=
    (((hα₂' t).hasDerivAt.neg.mul_const z).add (hα₁ t).hasDerivAt).deriv
  have ha2_t : deriv (fun s ↦ ansatzCoeff2 α₂ z s) t = deriv α₂ t := (hα₂ t).hasDerivAt.deriv
  refine ⟨?_, ?_, deriv_const z (α₂ t)⟩
  · rw [ansatzCoeff2_apply, (deriv_ansatzCoeff0_z f g m α₀ α₁ α₂ z t).deriv, ha1_t]; ring
  · rw [ha1_z, ha2_t]; ring

private lemma eq_of_deriv_eq_and_zero_eq {u v : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (hderiv : ∀ z : ℝ, deriv u z = deriv v z) (h0 : u 0 = v 0) (z : ℝ) : u z = v z := by
  have hc := is_const_of_deriv_eq_zero (hu.sub hv)
    (fun x ↦ by rw [deriv_sub (hu x) (hv x), hderiv x, sub_self]) z 0
  simp only [Pi.sub_apply, h0, sub_self] at hc
  exact sub_eq_zero.mp hc

/-- **Converse uniqueness of the PDE subsystem integration** via initial values at `z = 0`. -/
theorem eq_ansatzCoeffs_of_pdeSubSystem {f g : ℝ → ℝ} {m : ℕ} {a₀ a₁ a₂ : ℝ → ℝ → ℝ}
    (ha₀_z : ∀ t : ℝ, Differentiable ℝ (fun x ↦ a₀ x t))
    (ha₁_z : ∀ t : ℝ, Differentiable ℝ (fun x ↦ a₁ x t))
    (ha₂_z : ∀ t : ℝ, Differentiable ℝ (fun x ↦ a₂ x t))
    (ha₁_t : Differentiable ℝ (fun s ↦ a₁ 0 s))
    (hα₂'' : Differentiable ℝ (deriv (fun s ↦ a₂ 0 s)))
    (hpde : ∀ z t : ℝ, -2 * a₂ z t * (z * f t + z ^ m * g t) +
        deriv (fun x ↦ a₀ x t) z + deriv (fun s ↦ a₁ z s) t = 0 ∧
      deriv (fun x ↦ a₁ x t) z + deriv (fun s ↦ a₂ z s) t = 0 ∧
      deriv (fun x ↦ a₂ x t) z = 0) :
    let α₀ : ℝ → ℝ := fun t ↦ a₀ 0 t
    let α₁ : ℝ → ℝ := fun t ↦ a₁ 0 t
    let α₂ : ℝ → ℝ := fun t ↦ a₂ 0 t
    (∀ z t : ℝ, a₂ z t = ansatzCoeff2 α₂ z t) ∧
      (∀ z t : ℝ, a₁ z t = ansatzCoeff1 α₁ α₂ z t) ∧
      (∀ z t : ℝ, a₀ z t = ansatzCoeff0 f g m α₀ α₁ α₂ z t) := by
  let α₀ : ℝ → ℝ := fun t ↦ a₀ 0 t; let α₁ : ℝ → ℝ := fun t ↦ a₁ 0 t
  let α₂ : ℝ → ℝ := fun t ↦ a₂ 0 t
  have h2 : ∀ z t : ℝ, a₂ z t = ansatzCoeff2 α₂ z t := fun z t ↦
    eq_of_deriv_eq_and_zero_eq (ha₂_z t) (differentiable_const (α₂ t))
      (fun x ↦ by rw [(hpde x t).2.2, deriv_const]) rfl z
  have h1 : ∀ z t : ℝ, a₁ z t = ansatzCoeff1 α₁ α₂ z t := fun z t ↦ by
    have hd_rhs : ∀ x : ℝ, HasDerivAt (fun y ↦ ansatzCoeff1 α₁ α₂ y t) (-deriv α₂ t) x := fun x ↦ by
      change HasDerivAt (fun y ↦ -deriv α₂ t * y + α₁ t) (-deriv α₂ t) x
      simpa only [mul_one] using ((hasDerivAt_id' x).const_mul (-deriv α₂ t)).add_const (α₁ t)
    refine eq_of_deriv_eq_and_zero_eq (ha₁_z t) (fun x ↦ (hd_rhs x).differentiableAt)
      (fun x ↦ ?_) (by simp [ansatzCoeff1_apply, α₁]) z
    have h1x := (hpde x t).2.1
    rw [show (fun s ↦ a₂ x s) = α₂ from funext fun s ↦ h2 x s] at h1x
    rw [(hd_rhs x).deriv]; linarith
  have h0 : ∀ z t : ℝ, a₀ z t = ansatzCoeff0 f g m α₀ α₁ α₂ z t := fun z t ↦ by
    have hd_rhs := fun x ↦ deriv_ansatzCoeff0_z f g m α₀ α₁ α₂ x t
    refine eq_of_deriv_eq_and_zero_eq (ha₀_z t) (fun x ↦ (hd_rhs x).differentiableAt)
      (fun x ↦ ?_) (by simp [ansatzCoeff0_apply, α₀]) z
    have ha1_t_val : deriv (fun s ↦ a₁ x s) t = -deriv (deriv α₂) t * x + deriv α₁ t := by
      rw [show (fun s ↦ a₁ x s) = fun s ↦ -deriv α₂ s * x + α₁ s from funext fun s ↦ h1 x s]
      exact (((hα₂'' t).hasDerivAt.neg.mul_const x).add (ha₁_t t).hasDerivAt).deriv
    have h0x := (hpde x t).1
    rw [h2 x t, ansatzCoeff2_apply, ha1_t_val] at h0x; rw [(hd_rhs x).deriv]; linarith
  exact ⟨h2, h1, h0⟩

/-! ### 3. Coefficient Comparison and ODE Systems for `m = 2` and `m > 2` -/

/-- Explicit polynomial-in-`z` expansion of `-a₁(z, t) (z f(t) + z^m g(t)) + ∂a₀/∂t`. -/
theorem pde0_ansatzCoeffs_residual {f g α₀ α₁ α₂ : ℝ → ℝ} (m : ℕ) (z : ℝ) {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t)
    (hα₀ : DifferentiableAt ℝ α₀ t) (hα₁' : DifferentiableAt ℝ (deriv α₁) t)
    (hα₂ : DifferentiableAt ℝ α₂ t) (hα₂'' : DifferentiableAt ℝ (deriv (deriv α₂)) t) :
    -ansatzCoeff1 α₁ α₂ z t * (z * f t + z ^ m * g t) +
        deriv (fun s ↦ ansatzCoeff0 f g m α₀ α₁ α₂ z s) t =
      deriv α₀ t + (-deriv (deriv α₁) t - f t * α₁ t) * z +
        ((1 / 2 : ℝ) * deriv (deriv (deriv α₂)) t +
          2 * f t * deriv α₂ t + α₂ t * deriv f t) * z ^ 2 - α₁ t * g t * z ^ m +
        (((m : ℝ) + 3) / ((m : ℝ) + 1) * g t * deriv α₂ t +
          2 / ((m : ℝ) + 1) * α₂ t * deriv g t) * z ^ (m + 1) := by
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have ht1 : HasDerivAt (fun s ↦ z ^ 2 * α₂ s * f s)
      (z ^ 2 * (deriv α₂ t * f t + α₂ t * deriv f t)) t :=
    ((hα₂.hasDerivAt.mul hf.hasDerivAt).const_mul (z ^ 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp only [Pi.mul_apply]; ring)
  have ht2 : HasDerivAt (fun s ↦ 2 / ((m : ℝ) + 1) * z ^ (m + 1) * α₂ s * g s)
      (2 / ((m : ℝ) + 1) * z ^ (m + 1) * (deriv α₂ t * g t + α₂ t * deriv g t)) t :=
    ((hα₂.hasDerivAt.mul hg.hasDerivAt).const_mul
      (2 / ((m : ℝ) + 1) * z ^ (m + 1))).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp only [Pi.mul_apply]; ring)
  have ht_all : HasDerivAt (fun s ↦ ansatzCoeff0 f g m α₀ α₁ α₂ z s)
      (z ^ 2 * (deriv α₂ t * f t + α₂ t * deriv f t) +
        2 / ((m : ℝ) + 1) * z ^ (m + 1) * (deriv α₂ t * g t + α₂ t * deriv g t) -
        z * deriv (deriv α₁) t + (1 / 2 : ℝ) * z ^ 2 * deriv (deriv (deriv α₂)) t +
        deriv α₀ t) t :=
    ((((ht1.add ht2).sub (hα₁'.hasDerivAt.const_mul z)).add
      (hα₂''.hasDerivAt.const_mul ((1 / 2 : ℝ) * z ^ 2))).add hα₀.hasDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp only [ansatzCoeff0_apply, Pi.add_apply, Pi.sub_apply])
  rw [ht_all.deriv, ansatzCoeff1_apply, pow_succ']; field_simp [hm1]; ring

/-- Coupled ordinary differential equation system for `m = 2`. -/
def SatisfiesQuadCaseODEs (f g α₁ α₂ : ℝ → ℝ) : Prop :=
  Differentiable ℝ f ∧ Differentiable ℝ g ∧ Differentiable ℝ α₁ ∧ Differentiable ℝ (deriv α₁) ∧
  Differentiable ℝ α₂ ∧ Differentiable ℝ (deriv α₂) ∧ Differentiable ℝ (deriv (deriv α₂)) ∧
  ∀ t : ℝ, deriv (deriv α₁) t + f t * α₁ t = 0 ∧
    deriv (deriv (deriv α₂)) t + 4 * f t * deriv α₂ t + 2 * α₂ t * deriv f t -
      2 * α₁ t * g t = 0 ∧
    5 * g t * deriv α₂ t + 2 * α₂ t * deriv g t = 0

/-- Definitional unfolding of `SatisfiesQuadCaseODEs`. -/
theorem satisfiesQuadCaseODEs_def (f g α₁ α₂ : ℝ → ℝ) :
    SatisfiesQuadCaseODEs f g α₁ α₂ =
      (Differentiable ℝ f ∧ Differentiable ℝ g ∧ Differentiable ℝ α₁ ∧ Differentiable ℝ (deriv α₁) ∧
       Differentiable ℝ α₂ ∧ Differentiable ℝ (deriv α₂) ∧ Differentiable ℝ (deriv (deriv α₂)) ∧
       ∀ t : ℝ, deriv (deriv α₁) t + f t * α₁ t = 0 ∧
         deriv (deriv (deriv α₂)) t + 4 * f t * deriv α₂ t + 2 * α₂ t * deriv f t -
           2 * α₁ t * g t = 0 ∧
         5 * g t * deriv α₂ t + 2 * α₂ t * deriv g t = 0) := rfl

/-- Pointwise characterization of `SatisfiesQuadCaseODEs`. -/
@[simp, grind =]
theorem satisfiesQuadCaseODEs_iff {f g α₁ α₂ : ℝ → ℝ} :
    SatisfiesQuadCaseODEs f g α₁ α₂ ↔
      Differentiable ℝ f ∧ Differentiable ℝ g ∧ Differentiable ℝ α₁ ∧ Differentiable ℝ (deriv α₁) ∧
      Differentiable ℝ α₂ ∧ Differentiable ℝ (deriv α₂) ∧ Differentiable ℝ (deriv (deriv α₂)) ∧
      ∀ t : ℝ, deriv (deriv α₁) t + f t * α₁ t = 0 ∧
        deriv (deriv (deriv α₂)) t + 4 * f t * deriv α₂ t + 2 * α₂ t * deriv f t -
          2 * α₁ t * g t = 0 ∧
        5 * g t * deriv α₂ t + 2 * α₂ t * deriv g t = 0 := Iff.rfl

/-- Coupled ordinary differential equation system for `m > 2`. -/
def SatisfiesHigherCaseODEs (f g : ℝ → ℝ) (m : ℕ) (α₁ α₂ : ℝ → ℝ) : Prop :=
  Differentiable ℝ f ∧ Differentiable ℝ g ∧ Differentiable ℝ α₁ ∧ Differentiable ℝ (deriv α₁) ∧
  Differentiable ℝ α₂ ∧ Differentiable ℝ (deriv α₂) ∧ Differentiable ℝ (deriv (deriv α₂)) ∧
  ∀ t : ℝ, deriv (deriv α₁) t + f t * α₁ t = 0 ∧
    deriv (deriv (deriv α₂)) t + 4 * f t * deriv α₂ t + 2 * α₂ t * deriv f t -
      2 * α₁ t * g t = 0 ∧
    -α₁ t * g t = 0 ∧ ((m : ℝ) + 3) * g t * deriv α₂ t + 2 * α₂ t * deriv g t = 0

/-- Definitional unfolding of `SatisfiesHigherCaseODEs`. -/
theorem satisfiesHigherCaseODEs_def (f g : ℝ → ℝ) (m : ℕ) (α₁ α₂ : ℝ → ℝ) :
    SatisfiesHigherCaseODEs f g m α₁ α₂ =
      (Differentiable ℝ f ∧ Differentiable ℝ g ∧ Differentiable ℝ α₁ ∧ Differentiable ℝ (deriv α₁) ∧
       Differentiable ℝ α₂ ∧ Differentiable ℝ (deriv α₂) ∧ Differentiable ℝ (deriv (deriv α₂)) ∧
       ∀ t : ℝ, deriv (deriv α₁) t + f t * α₁ t = 0 ∧
         deriv (deriv (deriv α₂)) t + 4 * f t * deriv α₂ t + 2 * α₂ t * deriv f t -
           2 * α₁ t * g t = 0 ∧
         -α₁ t * g t = 0 ∧ ((m : ℝ) + 3) * g t * deriv α₂ t + 2 * α₂ t * deriv g t = 0) := rfl

/-- Pointwise characterization of `SatisfiesHigherCaseODEs`. -/
@[simp, grind =]
theorem satisfiesHigherCaseODEs_iff {f g : ℝ → ℝ} {m : ℕ} {α₁ α₂ : ℝ → ℝ} :
    SatisfiesHigherCaseODEs f g m α₁ α₂ ↔
      Differentiable ℝ f ∧ Differentiable ℝ g ∧ Differentiable ℝ α₁ ∧ Differentiable ℝ (deriv α₁) ∧
      Differentiable ℝ α₂ ∧ Differentiable ℝ (deriv α₂) ∧ Differentiable ℝ (deriv (deriv α₂)) ∧
      ∀ t : ℝ, deriv (deriv α₁) t + f t * α₁ t = 0 ∧
        deriv (deriv (deriv α₂)) t + 4 * f t * deriv α₂ t + 2 * α₂ t * deriv f t -
          2 * α₁ t * g t = 0 ∧
        -α₁ t * g t = 0 ∧ ((m : ℝ) + 3) * g t * deriv α₂ t + 2 * α₂ t * deriv g t = 0 := Iff.rfl

/-- Exact equivalence for `m = 2`: the remaining PDE holds for all `(z, t)` iff `α₀' = 0` and
`SatisfiesQuadCaseODEs f g α₁ α₂` holds. -/
theorem pde0_ansatzCoeffs_quad_iff {f g α₀ α₁ α₂ : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (hα₀ : Differentiable ℝ α₀)
    (hα₁ : Differentiable ℝ α₁) (hα₁' : Differentiable ℝ (deriv α₁))
    (hα₂ : Differentiable ℝ α₂) (hα₂' : Differentiable ℝ (deriv α₂))
    (hα₂'' : Differentiable ℝ (deriv (deriv α₂))) :
    (∀ z t : ℝ, -ansatzCoeff1 α₁ α₂ z t * (z * f t + z ^ 2 * g t) +
        deriv (fun s ↦ ansatzCoeff0 f g 2 α₀ α₁ α₂ z s) t = 0) ↔
      (∀ t : ℝ, deriv α₀ t = 0) ∧ SatisfiesQuadCaseODEs f g α₁ α₂ := by
  have hres : ∀ z t : ℝ, -ansatzCoeff1 α₁ α₂ z t * (z * f t + z ^ 2 * g t) +
        deriv (fun s ↦ ansatzCoeff0 f g 2 α₀ α₁ α₂ z s) t =
      deriv α₀ t + (-(deriv (deriv α₁) t + f t * α₁ t)) * z +
        ((1 / 2 : ℝ) * (deriv (deriv (deriv α₂)) t + 4 * f t * deriv α₂ t +
          2 * α₂ t * deriv f t - 2 * α₁ t * g t)) * z ^ 2 +
        ((1 / 3 : ℝ) * (5 * g t * deriv α₂ t + 2 * α₂ t * deriv g t)) * z ^ 3 := fun z t ↦ by
    rw [pde0_ansatzCoeffs_residual 2 z (hf t) (hg t) (hα₀ t) (hα₁' t) (hα₂ t) (hα₂'' t)]
    norm_num; ring
  simp only [hres, satisfiesQuadCaseODEs_iff]
  constructor
  · intro h
    refine ⟨fun t ↦ (cubic_poly_eq_zero_iff.mp fun z ↦ h z t).1,
      hf, hg, hα₁, hα₁', hα₂, hα₂', hα₂'', fun t ↦ ?_⟩
    obtain ⟨_, hc1, hc2, hc3⟩ := cubic_poly_eq_zero_iff.mp fun z ↦ h z t
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, _, _, _, _, _, _, _, hode⟩ z t
    obtain ⟨he1, he2, he3⟩ := hode t; rw [h0 t, he1, he2, he3]; ring

private lemma five_monomial_eq_zero_iff {m : ℕ} (hm : 2 < m) {c₀ c₁ c₂ c₃ c₄ : ℝ} :
    (∀ z : ℝ, c₀ + c₁ * z + c₂ * z ^ 2 + c₃ * z ^ m + c₄ * z ^ (m + 1) = 0) ↔
      c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0 := by
  constructor
  · intro h
    have hm0 : m ≠ 0 := by omega
    have hm1_ne : m - 1 ≠ 0 := by omega
    have hc₀ : c₀ = 0 := by
      have h0 := h 0
      simpa only [mul_zero, zero_pow two_ne_zero, zero_pow hm0, zero_pow (Nat.succ_ne_zero m),
        add_zero] using h0
    have h_no0 : ∀ z : ℝ, c₁ * z + c₂ * z ^ 2 + c₃ * z ^ m + c₄ * z ^ (m + 1) = 0 := fun z ↦ by
      have hz := h z; rwa [hc₀, zero_add] at hz
    have hd1 : HasDerivAt (fun z : ℝ ↦ c₁ * z + c₂ * z ^ 2 + c₃ * z ^ m + c₄ * z ^ (m + 1))
        c₁ 0 := by
      have p1 : HasDerivAt (fun z : ℝ ↦ c₁ * z) c₁ 0 := by
        simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul c₁
      have p2 : HasDerivAt (fun z : ℝ ↦ c₂ * z ^ 2) 0 0 :=
        (((hasDerivAt_id' (0 : ℝ)).pow 2).const_mul c₂).congr_deriv (by simp)
      have p3 : HasDerivAt (fun z : ℝ ↦ c₃ * z ^ m) 0 0 :=
        (((hasDerivAt_id' (0 : ℝ)).pow m).const_mul c₃).congr_deriv (by simp [zero_pow hm1_ne])
      have p4 : HasDerivAt (fun z : ℝ ↦ c₄ * z ^ (m + 1)) 0 0 :=
        (((hasDerivAt_id' (0 : ℝ)).pow (m + 1)).const_mul c₄).congr_deriv (by simp [zero_pow hm0])
      refine ((((p1.add p2).add p3).add p4).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ ?_)).congr_deriv (by ring)
      simp only [Pi.add_apply]
    have hc₁ : c₁ = 0 := hd1.unique (by rw [funext h_no0]; exact hasDerivAt_const 0 0)
    let k : ℕ := m - 2
    have hk_ne : k ≠ 0 := by omega
    have hmk : m = k + 2 := by omega
    let q : ℝ → ℝ := fun z ↦ c₂ * z + c₃ * z ^ (k + 1) + c₄ * z ^ (k + 2)
    have hq_zero : ∀ z : ℝ, q z = 0 := fun z ↦ by
      rcases eq_or_ne z 0 with rfl | hzne
      · simp [q, zero_pow (Nat.succ_ne_zero k), zero_pow (Nat.succ_ne_zero (k + 1))]
      · have hz := h_no0 z; rw [hc₁, zero_mul, zero_add, hmk] at hz
        exact (mul_eq_zero.mp (show z * q z = 0 by dsimp only [q]; linear_combination hz)
          ).resolve_left hzne
    have hdq : HasDerivAt q c₂ 0 := by
      have q1 : HasDerivAt (fun z : ℝ ↦ c₂ * z) c₂ 0 := by
        simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul c₂
      have q2 : HasDerivAt (fun z : ℝ ↦ c₃ * z ^ (k + 1)) 0 0 :=
        (((hasDerivAt_id' (0 : ℝ)).pow (k + 1)).const_mul c₃).congr_deriv (by simp [zero_pow hk_ne])
      have q3 : HasDerivAt (fun z : ℝ ↦ c₄ * z ^ (k + 2)) 0 0 :=
        (((hasDerivAt_id' (0 : ℝ)).pow (k + 2)).const_mul c₄).congr_deriv
          (by simp [zero_pow (Nat.succ_ne_zero k)])
      refine (((q1.add q2).add q3).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ ?_)).congr_deriv (by ring)
      simp only [q, Pi.add_apply]
    have hc₂ : c₂ = 0 := hdq.unique
      (by change HasDerivAt (fun z ↦ q z) 0 0; rw [funext hq_zero]; exact hasDerivAt_const 0 0)
    have h1 := h_no0 1; have h2 := h_no0 2; rw [hc₁, hc₂] at h1 h2
    have h1_lin : c₃ + c₄ = 0 := by linear_combination h1
    have h2_lin : c₃ + 2 * c₄ = 0 := (mul_eq_zero.mp
      (show (2 : ℝ) ^ m * (c₃ + 2 * c₄) = 0 by rw [pow_succ'] at h2; linear_combination h2)
      ).resolve_left (by positivity)
    exact ⟨hc₀, hc₁, hc₂, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩ z; ring

/-- Exact equivalence for `m > 2`: the remaining PDE holds for all `(z, t)` iff `α₀' = 0` and
`SatisfiesHigherCaseODEs f g m α₁ α₂` holds. -/
theorem pde0_ansatzCoeffs_higher_iff {f g α₀ α₁ α₂ : ℝ → ℝ} {m : ℕ} (hm : 2 < m)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (hα₀ : Differentiable ℝ α₀)
    (hα₁ : Differentiable ℝ α₁) (hα₁' : Differentiable ℝ (deriv α₁))
    (hα₂ : Differentiable ℝ α₂) (hα₂' : Differentiable ℝ (deriv α₂))
    (hα₂'' : Differentiable ℝ (deriv (deriv α₂))) :
    (∀ z t : ℝ, -ansatzCoeff1 α₁ α₂ z t * (z * f t + z ^ m * g t) +
        deriv (fun s ↦ ansatzCoeff0 f g m α₀ α₁ α₂ z s) t = 0) ↔
      (∀ t : ℝ, deriv α₀ t = 0) ∧ SatisfiesHigherCaseODEs f g m α₁ α₂ := by
  have hm1_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hres : ∀ z t : ℝ, -ansatzCoeff1 α₁ α₂ z t * (z * f t + z ^ m * g t) +
        deriv (fun s ↦ ansatzCoeff0 f g m α₀ α₁ α₂ z s) t =
      deriv α₀ t + (-deriv (deriv α₁) t - f t * α₁ t) * z +
        ((1 / 2 : ℝ) * deriv (deriv (deriv α₂)) t +
          2 * f t * deriv α₂ t + α₂ t * deriv f t) * z ^ 2 + (-α₁ t * g t) * z ^ m +
        ((((m : ℝ) + 3) * g t * deriv α₂ t + 2 * α₂ t * deriv g t) / ((m : ℝ) + 1)) *
          z ^ (m + 1) := fun z t ↦ by
    rw [pde0_ansatzCoeffs_residual m z (hf t) (hg t) (hα₀ t) (hα₁' t) (hα₂ t) (hα₂'' t)]
    field_simp [hm1_ne]; ring
  simp only [hres, satisfiesHigherCaseODEs_iff]
  constructor
  · intro h
    refine ⟨fun t ↦ (five_monomial_eq_zero_iff hm |>.mp fun z ↦ h z t).1,
      hf, hg, hα₁, hα₁', hα₂, hα₂', hα₂'', fun t ↦ ?_⟩
    obtain ⟨_, hc1, hc2, hc3, hc4⟩ := (five_monomial_eq_zero_iff hm).mp fun z ↦ h z t
    exact ⟨by linarith, by linarith, hc3, (div_eq_zero_iff.mp hc4).resolve_right hm1_ne⟩
  · rintro ⟨h0, _, _, _, _, _, _, _, hode⟩ z t
    obtain ⟨he1, he2, he3, he4⟩ := hode t
    rw [h0 t, show -deriv (deriv α₁) t - f t * α₁ t = 0 by linarith,
      show (1 / 2 : ℝ) * deriv (deriv (deriv α₂)) t + 2 * f t * deriv α₂ t +
        α₂ t * deriv f t = 0 by linarith, he3, he4]
    ring

/-! ### 4. Constant-Frequency Specialization `f(t) = freq^2` and Classification -/

/-- Specialization of `SatisfiesQuadCaseODEs` to `f = fun _ ↦ freq ^ 2`. -/
theorem satisfiesQuadCaseODEs_constFreq_iff {g α₁ α₂ : ℝ → ℝ} (freq : ℝ) :
    SatisfiesQuadCaseODEs (fun _ ↦ freq ^ 2) g α₁ α₂ ↔
      Differentiable ℝ g ∧ Differentiable ℝ α₁ ∧ Differentiable ℝ (deriv α₁) ∧
      Differentiable ℝ α₂ ∧ Differentiable ℝ (deriv α₂) ∧ Differentiable ℝ (deriv (deriv α₂)) ∧
      ∀ t : ℝ, deriv (deriv α₁) t + freq ^ 2 * α₁ t = 0 ∧
        deriv (deriv (deriv α₂)) t + 4 * freq ^ 2 * deriv α₂ t - 2 * α₁ t * g t = 0 ∧
        5 * g t * deriv α₂ t + 2 * α₂ t * deriv g t = 0 := by
  rw [satisfiesQuadCaseODEs_iff]; simp [deriv_const, differentiable_const]

/-- Specialization of `SatisfiesHigherCaseODEs` to `f = fun _ ↦ freq ^ 2`. -/
theorem satisfiesHigherCaseODEs_constFreq_iff {g α₁ α₂ : ℝ → ℝ} (freq : ℝ) (m : ℕ) :
    SatisfiesHigherCaseODEs (fun _ ↦ freq ^ 2) g m α₁ α₂ ↔
      Differentiable ℝ g ∧ Differentiable ℝ α₁ ∧ Differentiable ℝ (deriv α₁) ∧
      Differentiable ℝ α₂ ∧ Differentiable ℝ (deriv α₂) ∧ Differentiable ℝ (deriv (deriv α₂)) ∧
      ∀ t : ℝ, deriv (deriv α₁) t + freq ^ 2 * α₁ t = 0 ∧
        deriv (deriv (deriv α₂)) t + 4 * freq ^ 2 * deriv α₂ t - 2 * α₁ t * g t = 0 ∧
        -α₁ t * g t = 0 ∧ ((m : ℝ) + 3) * g t * deriv α₂ t + 2 * α₂ t * deriv g t = 0 := by
  rw [satisfiesHigherCaseODEs_iff]; simp [deriv_const, differentiable_const]

private lemma hasDerivAt_cos_freq (freq t : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (freq * s)) (-freq * Real.sin (freq * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ freq * s) freq t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul freq
  exact hlin.cos.congr_deriv (by ring)

private lemma hasDerivAt_sin_freq (freq t : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (freq * s)) (freq * Real.cos (freq * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ freq * s) freq t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul freq
  exact hlin.sin.congr_deriv (by ring)

private lemma isHillLinearSol_cos_sin_comb (freq a b : ℝ) :
    ContDiff ℝ ∞ (fun t ↦ a * Real.cos (freq * t) + b * Real.sin (freq * t)) ∧
      ODE.IsHillLinearSol (fun _ ↦ freq ^ 2)
        (fun t ↦ a * Real.cos (freq * t) + b * Real.sin (freq * t)) := by
  let u : ℝ → ℝ := fun t ↦ a * Real.cos (freq * t) + b * Real.sin (freq * t)
  have hcd : ContDiff ℝ ∞ u := by dsimp only [u]; fun_prop
  have hd1 : ∀ t : ℝ, HasDerivAt u
      (-a * freq * Real.sin (freq * t) + b * freq * Real.cos (freq * t)) t := fun t ↦
    (((hasDerivAt_cos_freq freq t).const_mul a).add
      ((hasDerivAt_sin_freq freq t).const_mul b)).congr_deriv (by ring)
  have hdu : deriv u = fun t ↦ -a * freq * Real.sin (freq * t) + b * freq * Real.cos (freq * t) :=
    funext fun t ↦ (hd1 t).deriv
  refine ⟨hcd, fun t ↦ ?_⟩
  have hd2 : HasDerivAt (deriv u) (-(freq ^ 2) * u t) t := by
    rw [hdu]
    exact (((hasDerivAt_sin_freq freq t).const_mul (-a * freq)).add
      ((hasDerivAt_cos_freq freq t).const_mul (b * freq))).congr_deriv (by dsimp only [u]; ring)
  exact ⟨(hd1 t).differentiableAt, hd2.differentiableAt, by rw [hd2.deriv]; ring⟩

private lemma contDiff_three_derivs {u : ℝ → ℝ} (hu : ContDiff ℝ 3 u) :
    Differentiable ℝ u ∧ Differentiable ℝ (deriv u) ∧ Differentiable ℝ (deriv (deriv u)) := by
  have hs3 : ContDiff ℝ ((2 : ℕ∞ω) + 1) u := hu
  obtain ⟨hd, _, hcd2⟩ := contDiff_succ_iff_deriv.mp hs3
  have hs2 : ContDiff ℝ ((1 : ℕ∞ω) + 1) (deriv u) := hcd2
  obtain ⟨hd', _, hcd1⟩ := contDiff_succ_iff_deriv.mp hs2
  exact ⟨hd, hd', hcd1.differentiable one_ne_zero⟩

private lemma eq_zero_of_isHillLinearSol_constFreq_ivp {freq : ℝ} {u : ℝ → ℝ}
    (hu : ODE.IsHillLinearSol (fun _ ↦ freq ^ 2) u) (hu0 : u 0 = 0) (hdu0 : deriv u 0 = 0) :
    ∀ t : ℝ, u t = 0 := by
  intro t
  let E : ℝ → ℝ := fun s ↦ (deriv u s) ^ 2 + freq ^ 2 * (u s) ^ 2
  have hdE : ∀ s : ℝ, HasDerivAt E 0 s := fun s ↦ by
    obtain ⟨hdu_s, hddu_s, hode⟩ := hu s
    refine (((hddu_s.hasDerivAt.pow 2).add
      ((hdu_s.hasDerivAt.pow 2).const_mul (freq ^ 2))).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
    · simp only [E, Pi.add_apply, Pi.pow_apply]
    · simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
      linear_combination 2 * deriv u s * hode
  have hE0 : E 0 = 0 := by simp [E, hu0, hdu0]
  have hE_all : ∀ s : ℝ, E s = 0 := fun s ↦ by
    rw [is_const_of_deriv_eq_zero (fun r ↦ (hdE r).differentiableAt)
      (fun r ↦ (hdE r).deriv) s 0, hE0]
  rcases eq_or_ne freq 0 with rfl | hfreq
  · have hdu_zero : ∀ s : ℝ, deriv u s = 0 := fun s ↦ by
      have hs := hE_all s; dsimp only [E] at hs; nlinarith
    have hc := is_const_of_deriv_eq_zero (fun s ↦ (hu s).1) hdu_zero t 0
    rwa [hu0] at hc
  · have ht := hE_all t; dsimp only [E] at ht
    have hsq_pos : 0 < freq ^ 2 := sq_pos_of_ne_zero hfreq
    exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (deriv u t), sq_nonneg (u t)])

/-- **Harmonic classification**: for `freq > 0`, `α₁` is `C²` and solves `α₁'' + freq^2 α₁ = 0`
iff `α₁(t) = (1 / 2) C₁ cos(freq * t) + (1 / 2) C₂ sin(freq * t)`. -/
theorem harmonic_alpha1_iff {freq : ℝ} (hfreq : 0 < freq) (α₁ : ℝ → ℝ) :
    (ContDiff ℝ 2 α₁ ∧ ∀ t : ℝ, deriv (deriv α₁) t + freq ^ 2 * α₁ t = 0) ↔
      ∃ C₁ C₂ : ℝ, ∀ t : ℝ, α₁ t = (1 / 2 : ℝ) * C₁ * Real.cos (freq * t) +
        (1 / 2 : ℝ) * C₂ * Real.sin (freq * t) := by
  have hfreq_ne : freq ≠ 0 := hfreq.ne'
  constructor
  · rintro ⟨hcd, hode⟩
    let C₁ : ℝ := 2 * α₁ 0
    let C₂ : ℝ := 2 * deriv α₁ 0 / freq
    let v : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * C₁ * Real.cos (freq * t) +
      (1 / 2 : ℝ) * C₂ * Real.sin (freq * t)
    have hv_sol : ODE.IsHillLinearSol (fun _ ↦ freq ^ 2) v :=
      (isHillLinearSol_cos_sin_comb freq ((1 / 2 : ℝ) * C₁) ((1 / 2 : ℝ) * C₂)).2
    have hs2 : ContDiff ℝ ((1 : ℕ∞ω) + 1) α₁ := hcd
    obtain ⟨hα₁_diff, _, hα₁'_cd⟩ := contDiff_succ_iff_deriv.mp hs2
    have hα₁_sol : ODE.IsHillLinearSol (fun _ ↦ freq ^ 2) α₁ :=
      fun t ↦ ⟨hα₁_diff t, (hα₁'_cd.differentiable one_ne_zero) t, hode t⟩
    have hv0 : v 0 = α₁ 0 := by dsimp only [v, C₁]; simp
    have hdv0 : deriv v 0 = deriv α₁ 0 := by
      have hd : HasDerivAt v ((1 / 2 : ℝ) * C₂ * freq) 0 :=
        (((hasDerivAt_cos_freq freq 0).const_mul ((1 / 2 : ℝ) * C₁)).add
          ((hasDerivAt_sin_freq freq 0).const_mul ((1 / 2 : ℝ) * C₂))).congr_deriv (by simp)
      rw [hd.deriv]; dsimp only [C₂]; field_simp [hfreq_ne]
    have hsub0 : deriv (fun t ↦ α₁ t - v t) 0 = 0 := by
      have hd_sub : HasDerivAt (fun t ↦ α₁ t - v t) (deriv α₁ 0 - deriv v 0) 0 :=
        (hα₁_diff 0).hasDerivAt.sub (hv_sol 0).1.hasDerivAt
      rw [hd_sub.deriv, hdv0, sub_self]
    have hzero := eq_zero_of_isHillLinearSol_constFreq_ivp (hα₁_sol.sub hv_sol)
      (by rw [hv0, sub_self]) hsub0
    exact ⟨C₁, C₂, fun t ↦ sub_eq_zero.mp (hzero t)⟩
  · rintro ⟨C₁, C₂, hC⟩
    rw [funext hC]
    obtain ⟨hcd, hsol⟩ := isHillLinearSol_cos_sin_comb freq ((1 / 2 : ℝ) * C₁) ((1 / 2 : ℝ) * C₂)
    exact ⟨hcd.of_le (by simp), fun t ↦ (hsol t).2.2⟩

/-- **Third-order linear classification**: for `freq > 0`, `α₂` is `C³` and solves
`α₂''' + 4 * freq^2 * α₂' = 0` iff `α₂(t) = A + B cos(2 * freq * t) + C sin(2 * freq * t)`. -/
theorem thirdOrder_alpha2_iff {freq : ℝ} (hfreq : 0 < freq) (α₂ : ℝ → ℝ) :
    (ContDiff ℝ 3 α₂ ∧ ∀ t : ℝ, deriv (deriv (deriv α₂)) t + 4 * freq ^ 2 * deriv α₂ t = 0) ↔
      ∃ A B C : ℝ, ∀ t : ℝ,
        α₂ t = A + B * Real.cos (2 * freq * t) + C * Real.sin (2 * freq * t) := by
  have h2freq : 0 < 2 * freq := by positivity
  constructor
  · rintro ⟨hcd, hode⟩
    have hcd3 : ContDiff ℝ ((2 : ℕ∞ω) + 1) α₂ := hcd
    obtain ⟨hα₂_diff, _, hd_cd⟩ := contDiff_succ_iff_deriv.mp hcd3
    obtain ⟨C₁, C₂, hC⟩ := (harmonic_alpha1_iff h2freq (deriv α₂)).mp
      ⟨hd_cd, fun t ↦ by linear_combination hode t⟩
    let B : ℝ := -(C₂ / (4 * freq)); let C : ℝ := C₁ / (4 * freq); let A : ℝ := α₂ 0 - B
    let w : ℝ → ℝ := fun t ↦ A + B * Real.cos (2 * freq * t) + C * Real.sin (2 * freq * t)
    have hdw : ∀ t : ℝ, HasDerivAt w (deriv α₂ t) t := fun t ↦ by
      refine (((hasDerivAt_const t A).add ((hasDerivAt_cos_freq (2 * freq) t).const_mul B)).add
        ((hasDerivAt_sin_freq (2 * freq) t).const_mul C)).congr_deriv ?_
      rw [hC t]; dsimp only [B, C]; field_simp [hfreq.ne']; ring
    exact ⟨A, B, C, fun t ↦ eq_of_deriv_eq_and_zero_eq hα₂_diff
      (fun s ↦ (hdw s).differentiableAt) (fun s ↦ ((hdw s).deriv).symm) (by simp [w, A]) t⟩
  · rintro ⟨A, B, C, hABC⟩
    rw [funext hABC]
    have hcd : ContDiff ℝ ∞
        (fun t ↦ A + B * Real.cos (2 * freq * t) + C * Real.sin (2 * freq * t)) := by fun_prop
    have hd1 : ∀ t : ℝ, HasDerivAt
        (fun s ↦ A + B * Real.cos (2 * freq * s) + C * Real.sin (2 * freq * s))
        ((2 * freq * C) * Real.cos (2 * freq * t) +
          (-2 * freq * B) * Real.sin (2 * freq * t)) t := fun t ↦
      (((hasDerivAt_const t A).add ((hasDerivAt_cos_freq (2 * freq) t).const_mul B)).add
        ((hasDerivAt_sin_freq (2 * freq) t).const_mul C)).congr_deriv (by ring)
    obtain ⟨_, hsol⟩ := isHillLinearSol_cos_sin_comb (2 * freq) (2 * freq * C) (-2 * freq * B)
    refine ⟨hcd.of_le (by simp), fun t ↦ ?_⟩
    rw [funext fun s ↦ (hd1 s).deriv]; linear_combination (hsol t).2.2

/-- **First-order power-law coupling relation**: for positive differentiable `α₂, g`,
`(m + 3) g α₂' + 2 α₂ g' = 0` holds iff `g(t) = k * α₂(t) ^ (-(m + 3) / 2)` for some `k > 0`. -/
theorem power_relation_iff_exists_scale {m : ℕ} {α₂ g : ℝ → ℝ}
    (hα₂_diff : Differentiable ℝ α₂) (hg_diff : Differentiable ℝ g)
    (hα₂_pos : ∀ t : ℝ, 0 < α₂ t) (hg_pos : ∀ t : ℝ, 0 < g t) :
    (∀ t : ℝ, ((m : ℝ) + 3) * g t * deriv α₂ t + 2 * α₂ t * deriv g t = 0) ↔
      ∃ k : ℝ, 0 < k ∧ ∀ t : ℝ, g t = k * (α₂ t) ^ (-(((m : ℝ) + 3) / 2)) := by
  let p : ℝ := ((m : ℝ) + 3) / 2
  let K : ℝ → ℝ := fun t ↦ g t * (α₂ t) ^ p
  have hdK : ∀ t : ℝ, HasDerivAt K ((α₂ t) ^ (p - 1) / 2 *
      (((m : ℝ) + 3) * g t * deriv α₂ t + 2 * α₂ t * deriv g t)) t := fun t ↦ by
    have hαt := hα₂_pos t
    refine ((hg_diff t).hasDerivAt.mul
      ((hα₂_diff t).hasDerivAt.rpow_const (p := p) (Or.inl hαt.ne'))).congr_deriv ?_
    have hrpow_split : (α₂ t) ^ p = (α₂ t) ^ (p - 1) * α₂ t := by
      conv_lhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add hαt, Real.rpow_one]
    rw [hrpow_split]; dsimp only [p]; ring
  constructor
  · intro hode
    have hdK0 : ∀ t : ℝ, HasDerivAt K 0 t := fun t ↦
      (hdK t).congr_deriv (by rw [hode t, mul_zero])
    have hK_const : ∀ t : ℝ, K t = K 0 := fun t ↦
      is_const_of_deriv_eq_zero (fun s ↦ (hdK0 s).differentiableAt)
        (fun s ↦ (hdK0 s).deriv) t 0
    refine ⟨K 0, mul_pos (hg_pos 0) (Real.rpow_pos_of_pos (hα₂_pos 0) p), fun t ↦ ?_⟩
    calc g t = g t * ((α₂ t) ^ p * (α₂ t) ^ (-p)) := by
          rw [← Real.rpow_add (hα₂_pos t), add_neg_cancel, Real.rpow_zero, mul_one]
      _ = K t * (α₂ t) ^ (-p) := by dsimp only [K]; ring
      _ = K 0 * (α₂ t) ^ (-(((m : ℝ) + 3) / 2)) := by rw [hK_const t]
  · rintro ⟨k, _, hk⟩ t
    have hK_eq : K = fun _ ↦ k := by
      ext s; dsimp only [K]; rw [hk s, mul_assoc, ← Real.rpow_add (hα₂_pos s),
        show -(((m : ℝ) + 3) / 2) + p = 0 by dsimp only [p]; ring, Real.rpow_zero, mul_one]
    have hd0 : HasDerivAt K 0 t := by rw [hK_eq]; exact hasDerivAt_const t k
    exact (mul_eq_zero.mp ((hdK t).unique hd0)).resolve_left
      (div_ne_zero (Real.rpow_pos_of_pos (hα₂_pos t) (p - 1)).ne' two_ne_zero)

/-- Dual reciprocal-power form `α₂(t) = c * g(t) ^ (-2 / (m + 3))` (`c > 0`). -/
theorem power_relation_iff_exists_inv_scale {m : ℕ} {α₂ g : ℝ → ℝ}
    (hα₂_diff : Differentiable ℝ α₂) (hg_diff : Differentiable ℝ g)
    (hα₂_pos : ∀ t : ℝ, 0 < α₂ t) (hg_pos : ∀ t : ℝ, 0 < g t) :
    (∀ t : ℝ, ((m : ℝ) + 3) * g t * deriv α₂ t + 2 * α₂ t * deriv g t = 0) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, α₂ t = c * (g t) ^ (-(2 / ((m : ℝ) + 3))) := by
  rw [power_relation_iff_exists_scale hα₂_diff hg_diff hα₂_pos hg_pos]
  have hm3_ne : ((m : ℝ) + 3) ≠ 0 := by positivity
  let q : ℝ := -(2 / ((m : ℝ) + 3)); let p : ℝ := -(((m : ℝ) + 3) / 2)
  have hpq : p * q = 1 := by dsimp only [p, q]; field_simp [hm3_ne]
  have hqp : q * p = 1 := by rw [mul_comm, hpq]
  constructor
  · rintro ⟨k, hk_pos, hk⟩
    refine ⟨k ^ (-q), Real.rpow_pos_of_pos hk_pos (-q), fun t ↦ ?_⟩
    change α₂ t = k ^ (-q) * (g t) ^ q; rw [hk t]; change α₂ t = k ^ (-q) * (k * (α₂ t) ^ p) ^ q
    rw [Real.mul_rpow hk_pos.le (Real.rpow_nonneg (hα₂_pos t).le p),
      ← Real.rpow_mul (hα₂_pos t).le, hpq, Real.rpow_one, ← mul_assoc,
      ← Real.rpow_add hk_pos, neg_add_cancel, Real.rpow_zero, one_mul]
  · rintro ⟨c, hc_pos, hc⟩
    refine ⟨c ^ (-p), Real.rpow_pos_of_pos hc_pos (-p), fun t ↦ ?_⟩
    change g t = c ^ (-p) * (α₂ t) ^ p; rw [hc t]; change g t = c ^ (-p) * (c * (g t) ^ q) ^ p
    rw [Real.mul_rpow hc_pos.le (Real.rpow_nonneg (hg_pos t).le q),
      ← Real.rpow_mul (hg_pos t).le, hqp, Real.rpow_one, ← mul_assoc,
      ← Real.rpow_add hc_pos, neg_add_cancel, Real.rpow_zero, one_mul]

/-- Normalized `k = 1` specialization under `g 0 = α₂ 0 ^ (-(m + 3) / 2)`. -/
theorem power_relation_normalized_iff {m : ℕ} {α₂ g : ℝ → ℝ}
    (hα₂_diff : Differentiable ℝ α₂) (hg_diff : Differentiable ℝ g)
    (hα₂_pos : ∀ t : ℝ, 0 < α₂ t) (hg_pos : ∀ t : ℝ, 0 < g t)
    (hnorm : g 0 = (α₂ 0) ^ (-(((m : ℝ) + 3) / 2))) :
    (∀ t : ℝ, ((m : ℝ) + 3) * g t * deriv α₂ t + 2 * α₂ t * deriv g t = 0) ↔
      ∀ t : ℝ, g t = (α₂ t) ^ (-(((m : ℝ) + 3) / 2)) := by
  rw [power_relation_iff_exists_scale hα₂_diff hg_diff hα₂_pos hg_pos]
  constructor
  · rintro ⟨k, _, hk⟩ t
    have h0 := hk 0; rw [hnorm] at h0
    have hr_pos : 0 < (α₂ 0) ^ (-(((m : ℝ) + 3) / 2)) := Real.rpow_pos_of_pos (hα₂_pos 0) _
    have hsub : (k - 1) * (α₂ 0) ^ (-(((m : ℝ) + 3) / 2)) = 0 := by linarith
    rw [hk t, sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hr_pos.ne'), one_mul]
  · intro h; exact ⟨1, one_pos, fun t ↦ by rw [one_mul]; exact h t⟩

/-- Concrete witness `α₂ = 1`, `g = 2` for the positive integration constant in the power ODE. -/
theorem power_relation_nonunit_scale_witness (m : ℕ) :
    let α₂ : ℝ → ℝ := fun _ ↦ 1
    let g : ℝ → ℝ := fun _ ↦ 2
    (∀ t : ℝ, 0 < α₂ t) ∧ (∀ t : ℝ, 0 < g t) ∧
      (∀ t : ℝ, ((m : ℝ) + 3) * g t * deriv α₂ t + 2 * α₂ t * deriv g t = 0) ∧
      g 0 ≠ (α₂ 0) ^ (-(((m : ℝ) + 3) / 2)) :=
  ⟨fun _ ↦ one_pos, fun _ ↦ two_pos, fun _ ↦ by simp [deriv_const], by simp⟩

/-- **Five-parameter nonlinear ODE reduction for `m = 2`**. -/
theorem fiveParam_quad_ode_iff {freq C₁ C₂ : ℝ} {α₂ : ℝ → ℝ}
    (hα₂_cd : ContDiff ℝ 3 α₂) (hα₂_pos : ∀ t : ℝ, 0 < α₂ t) :
    let α₁ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * C₁ * Real.cos (freq * t) +
      (1 / 2 : ℝ) * C₂ * Real.sin (freq * t)
    let g : ℝ → ℝ := fun t ↦ (α₂ t) ^ (-5 / 2 : ℝ)
    SatisfiesQuadCaseODEs (fun _ ↦ freq ^ 2) g α₁ α₂ ↔
      ∀ t : ℝ, deriv (deriv (deriv α₂)) t + 4 * freq ^ 2 * deriv α₂ t -
        (C₁ * Real.cos (freq * t) + C₂ * Real.sin (freq * t)) * (α₂ t) ^ (-5 / 2 : ℝ) = 0 := by
  let α₁ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * C₁ * Real.cos (freq * t) +
    (1 / 2 : ℝ) * C₂ * Real.sin (freq * t)
  let g : ℝ → ℝ := fun t ↦ (α₂ t) ^ (-5 / 2 : ℝ)
  obtain ⟨hα₂_diff, hα₂'_diff, hα₂''_diff⟩ := contDiff_three_derivs hα₂_cd
  have hg_diff : Differentiable ℝ g := fun t ↦ (hα₂_diff t).rpow_const (Or.inl (hα₂_pos t).ne')
  have hg_pos : ∀ t : ℝ, 0 < g t := fun t ↦ Real.rpow_pos_of_pos (hα₂_pos t) _
  have hα₁_sol := (isHillLinearSol_cos_sin_comb freq ((1 / 2 : ℝ) * C₁) ((1 / 2 : ℝ) * C₂)).2
  have hg_eq2 : ∀ t : ℝ, g t = (α₂ t) ^ (-((((2 : ℕ) : ℝ) + 3) / 2)) := fun t ↦ by
    dsimp only [g]; congr 1; norm_num
  have hg_ode : ∀ t : ℝ, 5 * g t * deriv α₂ t + 2 * α₂ t * deriv g t = 0 := fun t ↦ by
    have ht := (power_relation_normalized_iff (m := 2) hα₂_diff hg_diff hα₂_pos hg_pos
      (hg_eq2 0)).mpr hg_eq2 t
    norm_num at ht; exact ht
  dsimp only; rw [satisfiesQuadCaseODEs_constFreq_iff]
  exact ⟨fun h t ↦ by linarith [(h.2.2.2.2.2.2 t).2.1],
    fun h ↦ ⟨hg_diff, fun t ↦ (hα₁_sol t).1, fun t ↦ (hα₁_sol t).2.1,
      hα₂_diff, hα₂'_diff, hα₂''_diff, fun t ↦ ⟨(hα₁_sol t).2.2, by linarith [h t], hg_ode t⟩⟩⟩

/-- Three-parameter trigonometric envelope `A + B cos(2 * freq * t) + C sin(2 * freq * t)`. -/
noncomputable def trigEnvelope (freq A B C t : ℝ) : ℝ :=
  A + B * Real.cos (2 * freq * t) + C * Real.sin (2 * freq * t)

/-- Function-level unfolding of `trigEnvelope`. -/
theorem trigEnvelope_def (freq A B C : ℝ) :
    trigEnvelope freq A B C =
      fun t ↦ A + B * Real.cos (2 * freq * t) + C * Real.sin (2 * freq * t) := rfl

/-- Pointwise evaluation of `trigEnvelope`. -/
@[simp, grind =]
theorem trigEnvelope_apply (freq A B C t : ℝ) :
    trigEnvelope freq A B C t =
      A + B * Real.cos (2 * freq * t) + C * Real.sin (2 * freq * t) := rfl

/-- Three-parameter integrable coupling `(trigEnvelope freq A B C t) ^ (-(m + 3) / 2)`. -/
noncomputable def trigCoupling (m : ℕ) (freq A B C t : ℝ) : ℝ :=
  (trigEnvelope freq A B C t) ^ (-(((m : ℝ) + 3) / 2))

/-- Function-level unfolding of `trigCoupling`. -/
theorem trigCoupling_def (m : ℕ) (freq A B C : ℝ) :
    trigCoupling m freq A B C =
      fun t ↦ (trigEnvelope freq A B C t) ^ (-(((m : ℝ) + 3) / 2)) := rfl

/-- Pointwise evaluation of `trigCoupling`. -/
@[simp, grind =]
theorem trigCoupling_apply (m : ℕ) (freq A B C t : ℝ) :
    trigCoupling m freq A B C t = (trigEnvelope freq A B C t) ^ (-(((m : ℝ) + 3) / 2)) := rfl

/-- Strict positivity of `trigEnvelope` for all `t : ℝ` whenever `√(B^2 + C^2) < A`. -/
theorem trigEnvelope_pos {freq A B C : ℝ} (hA : Real.sqrt (B ^ 2 + C ^ 2) < A) (t : ℝ) :
    0 < trigEnvelope freq A B C t := by
  rw [trigEnvelope_apply]
  have hcs : (B * Real.cos (2 * freq * t) + C * Real.sin (2 * freq * t)) ^ 2 ≤ B ^ 2 + C ^ 2 := by
    have hlag : (B ^ 2 + C ^ 2) * (Real.cos (2 * freq * t) ^ 2 + Real.sin (2 * freq * t) ^ 2) -
        (B * Real.cos (2 * freq * t) + C * Real.sin (2 * freq * t)) ^ 2 =
        (B * Real.sin (2 * freq * t) - C * Real.cos (2 * freq * t)) ^ 2 := by ring
    rw [Real.cos_sq_add_sin_sq, mul_one] at hlag
    linarith [sq_nonneg (B * Real.sin (2 * freq * t) - C * Real.cos (2 * freq * t))]
  have habs : |B * Real.cos (2 * freq * t) + C * Real.sin (2 * freq * t)| ≤
      Real.sqrt (B ^ 2 + C ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs
  linarith [neg_le_of_abs_le habs]

/-- Strict positivity of `trigCoupling` whenever `√(B^2 + C^2) < A`. -/
theorem trigCoupling_pos {m : ℕ} {freq A B C : ℝ} (hA : Real.sqrt (B ^ 2 + C ^ 2) < A) (t : ℝ) :
    0 < trigCoupling m freq A B C t :=
  Real.rpow_pos_of_pos (trigEnvelope_pos hA t) _

/-- First derivative of `trigEnvelope`. -/
theorem hasDerivAt_trigEnvelope (freq A B C t : ℝ) :
    HasDerivAt (trigEnvelope freq A B C)
      (-2 * freq * B * Real.sin (2 * freq * t) + 2 * freq * C * Real.cos (2 * freq * t)) t := by
  rw [trigEnvelope_def]
  exact (((hasDerivAt_const t A).add ((hasDerivAt_cos_freq (2 * freq) t).const_mul B)).add
    ((hasDerivAt_sin_freq (2 * freq) t).const_mul C)).congr_deriv (by ring)

/-- Explicit `deriv` formula for `trigEnvelope`. -/
theorem deriv_trigEnvelope (freq A B C t : ℝ) :
    deriv (trigEnvelope freq A B C) t =
      -2 * freq * B * Real.sin (2 * freq * t) + 2 * freq * C * Real.cos (2 * freq * t) :=
  (hasDerivAt_trigEnvelope freq A B C t).deriv

/-- Explicit second derivative formula for `trigEnvelope`. -/
theorem deriv_deriv_trigEnvelope (freq A B C t : ℝ) :
    deriv (deriv (trigEnvelope freq A B C)) t =
      -4 * freq ^ 2 * (B * Real.cos (2 * freq * t) + C * Real.sin (2 * freq * t)) := by
  rw [show deriv (trigEnvelope freq A B C) = fun s ↦ -2 * freq * B * Real.sin (2 * freq * s) +
    2 * freq * C * Real.cos (2 * freq * s) from funext fun s ↦ deriv_trigEnvelope freq A B C s]
  exact ((((hasDerivAt_sin_freq (2 * freq) t).const_mul (-2 * freq * B)).add
    ((hasDerivAt_cos_freq (2 * freq) t).const_mul (2 * freq * C))).congr_deriv (by ring)).deriv

/-- **Complete constant-frequency classification for `m > 2` (up to positive rescaling)**. -/
theorem higherCase_constFreq_iff_exists_scale_trigFamily {freq : ℝ} (hfreq : 0 < freq) {m : ℕ}
    {g α₁ α₂ : ℝ → ℝ} (hα₂_cd : ContDiff ℝ 3 α₂)
    (hα₂_pos : ∀ t : ℝ, 0 < α₂ t) (hg_pos : ∀ t : ℝ, 0 < g t) :
    SatisfiesHigherCaseODEs (fun _ ↦ freq ^ 2) g m α₁ α₂ ↔
      (∀ t : ℝ, α₁ t = 0) ∧ ∃ (k : ℝ) (A B C : ℝ), 0 < k ∧
        (∀ t : ℝ, α₂ t = trigEnvelope freq A B C t) ∧
        (∀ t : ℝ, g t = k * trigCoupling m freq A B C t) := by
  obtain ⟨hα₂_diff, hα₂'_diff, hα₂''_diff⟩ := contDiff_three_derivs hα₂_cd
  constructor
  · intro h; rw [satisfiesHigherCaseODEs_constFreq_iff] at h
    obtain ⟨hg_diff, _, _, _, _, _, hode⟩ := h
    have hα₁_zero : ∀ t : ℝ, α₁ t = 0 := fun t ↦ by
      linarith [(mul_eq_zero.mp (hode t).2.2.1).resolve_right (hg_pos t).ne']
    have hα₂_ode : ∀ t : ℝ, deriv (deriv (deriv α₂)) t + 4 * freq ^ 2 * deriv α₂ t = 0 :=
      fun t ↦ by have h2 := (hode t).2.1; rw [hα₁_zero t] at h2; linarith
    obtain ⟨A, B, C, hABC⟩ := (thirdOrder_alpha2_iff hfreq α₂).mp ⟨hα₂_cd, hα₂_ode⟩
    obtain ⟨k, hk_pos, hk⟩ := (power_relation_iff_exists_scale hα₂_diff hg_diff hα₂_pos hg_pos).mp
      (fun t ↦ (hode t).2.2.2)
    exact ⟨hα₁_zero, k, A, B, C, hk_pos, hABC, fun t ↦ by
      rw [hk t, hABC t, ← trigEnvelope_apply, trigCoupling_apply]⟩
  · rintro ⟨hα₁_zero, k, A, B, C, hk_pos, hα₂_eq, hg_eq⟩
    have hα₁_fn : α₁ = fun _ ↦ 0 := funext hα₁_zero
    have hg_fn : g = fun t ↦ k * (α₂ t) ^ (-(((m : ℝ) + 3) / 2)) := funext fun t ↦ by
      rw [hg_eq t, trigCoupling_apply, hα₂_eq t, trigEnvelope_apply]
    obtain ⟨_, h3_ode⟩ := (thirdOrder_alpha2_iff hfreq α₂).mpr ⟨A, B, C, hα₂_eq⟩
    have hg_diff : Differentiable ℝ g := by
      rw [hg_fn]; exact fun t ↦ ((hα₂_diff t).rpow_const (Or.inl (hα₂_pos t).ne')).const_mul k
    have hg_ode := (power_relation_iff_exists_scale hα₂_diff hg_diff hα₂_pos hg_pos).mpr
      ⟨k, hk_pos, fun t ↦ congr_fun hg_fn t⟩
    rw [satisfiesHigherCaseODEs_constFreq_iff]
    have hd0 : deriv α₁ = fun _ ↦ 0 := by rw [hα₁_fn]; exact funext fun s ↦ deriv_const s 0
    refine ⟨hg_diff, hα₁_fn ▸ differentiable_const 0, hd0 ▸ differentiable_const 0,
      hα₂_diff, hα₂'_diff, hα₂''_diff, fun t ↦ ⟨?_, ?_, ?_, hg_ode t⟩⟩
    · rw [hd0, deriv_const, hα₁_zero t]; ring
    · rw [hα₁_zero t]; linear_combination h3_ode t
    · rw [hα₁_zero t]; ring

/-- **Normalized constant-frequency classification for `m > 2`**. -/
theorem higherCase_constFreq_iff_trigFamily {freq : ℝ} (hfreq : 0 < freq) {m : ℕ}
    {g α₁ α₂ : ℝ → ℝ} (hα₂_cd : ContDiff ℝ 3 α₂)
    (hα₂_pos : ∀ t : ℝ, 0 < α₂ t) (hg_pos : ∀ t : ℝ, 0 < g t)
    (hnorm : g 0 = (α₂ 0) ^ (-(((m : ℝ) + 3) / 2))) :
    SatisfiesHigherCaseODEs (fun _ ↦ freq ^ 2) g m α₁ α₂ ↔
      (∀ t : ℝ, α₁ t = 0) ∧ ∃ A B C : ℝ,
        (∀ t : ℝ, α₂ t = trigEnvelope freq A B C t) ∧
        (∀ t : ℝ, g t = trigCoupling m freq A B C t) := by
  rw [higherCase_constFreq_iff_exists_scale_trigFamily hfreq hα₂_cd hα₂_pos hg_pos]
  constructor
  · rintro ⟨hα₁, k, A, B, C, _, hα₂_eq, hg_eq⟩
    have h0 := hg_eq 0; rw [hnorm, trigCoupling_apply, ← hα₂_eq 0] at h0
    have hr_pos : 0 < (α₂ 0) ^ (-(((m : ℝ) + 3) / 2)) := Real.rpow_pos_of_pos (hα₂_pos 0) _
    have hsub : (k - 1) * (α₂ 0) ^ (-(((m : ℝ) + 3) / 2)) = 0 := by linarith
    have hk1 : k = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hr_pos.ne')
    exact ⟨hα₁, A, B, C, hα₂_eq, fun t ↦ by rw [hg_eq t, hk1, one_mul]⟩
  · rintro ⟨hα₁, A, B, C, hα₂_eq, hg_eq⟩
    exact ⟨hα₁, 1, A, B, C, one_pos, hα₂_eq, fun t ↦ by rw [one_mul]; exact hg_eq t⟩

/-- **Three-parameter trigonometric reduction for `m = 2` at `C₁ = C₂ = 0`**. -/
theorem quadCase_constFreq_zeroHarmonic_iff_trigFamily {freq : ℝ} (hfreq : 0 < freq)
    {α₂ : ℝ → ℝ} (hα₂_cd : ContDiff ℝ 3 α₂) (hα₂_pos : ∀ t : ℝ, 0 < α₂ t) :
    SatisfiesQuadCaseODEs (fun _ ↦ freq ^ 2) (fun t ↦ (α₂ t) ^ (-5 / 2 : ℝ)) (fun _ ↦ 0) α₂ ↔
      ∃ A B C : ℝ, (∀ t : ℝ, α₂ t = trigEnvelope freq A B C t) ∧
        (∀ t : ℝ, (α₂ t) ^ (-5 / 2 : ℝ) = trigCoupling 2 freq A B C t) := by
  have h5 := fiveParam_quad_ode_iff (freq := freq) (C₁ := 0) (C₂ := 0) hα₂_cd hα₂_pos
  dsimp only at h5
  have h0 : (fun t : ℝ ↦ (1 / 2 : ℝ) * 0 * Real.cos (freq * t) +
      (1 / 2 : ℝ) * 0 * Real.sin (freq * t)) = fun _ ↦ 0 := by ext t; ring
  have hrhs : (∀ t : ℝ, deriv (deriv (deriv α₂)) t + 4 * freq ^ 2 * deriv α₂ t -
      (0 * Real.cos (freq * t) + 0 * Real.sin (freq * t)) * (α₂ t) ^ (-5 / 2 : ℝ) = 0) ↔
      (∀ t : ℝ, deriv (deriv (deriv α₂)) t + 4 * freq ^ 2 * deriv α₂ t = 0) :=
    forall_congr' fun t ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [← h0, h5, hrhs]
  exact ⟨fun hode ↦ let ⟨A, B, C, hABC⟩ := (thirdOrder_alpha2_iff hfreq α₂).mp ⟨hα₂_cd, hode⟩
      ⟨A, B, C, hABC, fun t ↦ by rw [hABC t, ← trigEnvelope_apply, trigCoupling_apply]; norm_num⟩,
    fun ⟨A, B, C, hABC, _⟩ ↦ ((thirdOrder_alpha2_iff hfreq α₂).mpr ⟨A, B, C, hABC⟩).2⟩

/-- General quadratic-in-momentum polynomial invariant for `z'' + freq^2 z + g(t) z^m = 0`. -/
noncomputable def generalQuadInvariant (m : ℕ) (freq : ℝ) (α₂ g : ℝ → ℝ) (z p t : ℝ) : ℝ :=
  α₂ t * p ^ 2 - deriv α₂ t * z * p +
    (freq ^ 2 * α₂ t + (1 / 2 : ℝ) * deriv (deriv α₂) t) * z ^ 2 +
    2 / ((m : ℝ) + 1) * α₂ t * g t * z ^ (m + 1)

/-- Function-level unfolding of `generalQuadInvariant`. -/
theorem generalQuadInvariant_def (m : ℕ) (freq : ℝ) (α₂ g : ℝ → ℝ) :
    generalQuadInvariant m freq α₂ g = fun z p t ↦
      α₂ t * p ^ 2 - deriv α₂ t * z * p +
        (freq ^ 2 * α₂ t + (1 / 2 : ℝ) * deriv (deriv α₂) t) * z ^ 2 +
        2 / ((m : ℝ) + 1) * α₂ t * g t * z ^ (m + 1) := rfl

/-- Pointwise evaluation of `generalQuadInvariant`. -/
@[simp, grind =]
theorem generalQuadInvariant_apply (m : ℕ) (freq : ℝ) (α₂ g : ℝ → ℝ) (z p t : ℝ) :
    generalQuadInvariant m freq α₂ g z p t =
      α₂ t * p ^ 2 - deriv α₂ t * z * p +
        (freq ^ 2 * α₂ t + (1 / 2 : ℝ) * deriv (deriv α₂) t) * z ^ 2 +
        2 / ((m : ℝ) + 1) * α₂ t * g t * z ^ (m + 1) := rfl

/-- Compatibility of `generalQuadInvariant` with `quadInvariantAnsatz` at `α₁ = 0`, `α₀ = 0`. -/
theorem generalQuadInvariant_eq_quadInvariantAnsatz (m : ℕ) (freq : ℝ) (α₂ g : ℝ → ℝ)
    (z p t : ℝ) :
    generalQuadInvariant m freq α₂ g z p t =
      quadInvariantAnsatz (ansatzCoeff0 (fun _ ↦ freq ^ 2) g m (fun _ ↦ 0) (fun _ ↦ 0) α₂)
        (ansatzCoeff1 (fun _ ↦ 0) α₂) (ansatzCoeff2 α₂) z p t := by
  simp only [generalQuadInvariant_apply, quadInvariantAnsatz_apply, ansatzCoeff0_apply,
    ansatzCoeff1_apply, ansatzCoeff2_apply, deriv_const t (0 : ℝ)]
  ring

/-- **Pointwise trajectory conservation of `generalQuadInvariant` for all `m`**. -/
theorem hasDerivAt_generalQuadInvariant_eq_zero {m : ℕ} {freq : ℝ} {α₂ g z : ℝ → ℝ}
    {S : Set ℝ} {t : ℝ}
    (hα₂_cd : ContDiff ℝ 3 α₂) (hg_diff : Differentiable ℝ g)
    (hα₂_ode : deriv (deriv (deriv α₂)) t + 4 * freq ^ 2 * deriv α₂ t = 0)
    (hg_ode : ((m : ℝ) + 3) * g t * deriv α₂ t + 2 * α₂ t * deriv g t = 0)
    (hz : IsNonlinearOscillatorSolOn (fun _ ↦ freq ^ 2) g m z S) (ht : t ∈ S) :
    HasDerivAt (fun s ↦ generalQuadInvariant m freq α₂ g (z s) (deriv z s) s) 0 t := by
  obtain ⟨hdz, hdz', hode_z⟩ := hz t ht
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  obtain ⟨hdα₂, hdα₂', hdα₂''⟩ := contDiff_three_derivs hα₂_cd
  have ht1 : HasDerivAt (fun s ↦ α₂ s * (deriv z s) ^ 2)
      (deriv α₂ t * (deriv z t) ^ 2 + 2 * α₂ t * deriv z t * deriv (deriv z) t) t :=
    ((hdα₂ t).hasDerivAt.mul (hdz'.hasDerivAt.pow 2)).congr_deriv
      (by simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat, Pi.pow_apply]; ring)
  have ht2 : HasDerivAt (fun s ↦ deriv α₂ s * z s * deriv z s)
      ((deriv (deriv α₂) t * z t + deriv α₂ t * deriv z t) * deriv z t +
        deriv α₂ t * z t * deriv (deriv z) t) t :=
    ((hdα₂' t).hasDerivAt.mul hdz.hasDerivAt).mul hdz'.hasDerivAt
  have ht3 : HasDerivAt
      (fun s ↦ (freq ^ 2 * α₂ s + (1 / 2 : ℝ) * deriv (deriv α₂) s) * (z s) ^ 2)
      ((freq ^ 2 * deriv α₂ t + (1 / 2 : ℝ) * deriv (deriv (deriv α₂)) t) * (z t) ^ 2 +
        (freq ^ 2 * α₂ t + (1 / 2 : ℝ) * deriv (deriv α₂) t) * (2 * z t * deriv z t)) t := by
    refine (((((hdα₂ t).hasDerivAt.const_mul (freq ^ 2)).add
      ((hdα₂'' t).hasDerivAt.const_mul (1 / 2 : ℝ))).mul (hdz.hasDerivAt.pow 2)
      ).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply]
    · simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat, Pi.add_apply, Pi.pow_apply]
  have ht4 : HasDerivAt (fun s ↦ 2 / ((m : ℝ) + 1) * α₂ s * g s * (z s) ^ (m + 1))
      (2 / ((m : ℝ) + 1) * (deriv α₂ t * g t + α₂ t * deriv g t) * (z t) ^ (m + 1) +
        2 * α₂ t * g t * (z t) ^ m * deriv z t) t := by
    refine (((((hdα₂ t).hasDerivAt.const_mul (2 / ((m : ℝ) + 1))).mul (hg_diff t).hasDerivAt).mul
      (hdz.hasDerivAt.pow (m + 1))).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · simp only [Pi.mul_apply, Pi.pow_apply]
    · simp only [Nat.add_one_sub_one, Nat.cast_add, Nat.cast_one, Pi.mul_apply, Pi.pow_apply]
      field_simp [hm1]
  refine ((((ht1.sub ht2).add ht3).add ht4).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp only [generalQuadInvariant_apply, Pi.add_apply, Pi.sub_apply]
  · rw [show deriv (deriv z) t = -(freq ^ 2 * z t + g t * z t ^ m) by linarith,
      show deriv (deriv (deriv α₂)) t = -4 * freq ^ 2 * deriv α₂ t by linarith, pow_succ']
    field_simp [hm1]; linear_combination 2 * z t * (z t) ^ m * hg_ode

/-- **Pointwise conservation of `generalQuadInvariant` for the trigonometric family**. -/
theorem hasDerivAt_generalQuadInvariant_trig_eq_zero {m : ℕ} {freq A B C : ℝ} {z : ℝ → ℝ}
    {S : Set ℝ} {t : ℝ} (hA : Real.sqrt (B ^ 2 + C ^ 2) < A)
    (hz : IsNonlinearOscillatorSolOn (fun _ ↦ freq ^ 2) (trigCoupling m freq A B C) m z S)
    (ht : t ∈ S) :
    HasDerivAt (fun s ↦ generalQuadInvariant m freq (trigEnvelope freq A B C)
      (trigCoupling m freq A B C) (z s) (deriv z s) s) 0 t := by
  let α₂ := trigEnvelope freq A B C; let g := trigCoupling m freq A B C
  have hα₂_cd : ContDiff ℝ 3 α₂ := by dsimp only [α₂]; rw [trigEnvelope_def]; fun_prop
  have hα₂_diff : Differentiable ℝ α₂ :=
    fun s ↦ (hasDerivAt_trigEnvelope freq A B C s).differentiableAt
  have hα₂_pos := trigEnvelope_pos (freq := freq) hA
  have hg_pos := trigCoupling_pos (m := m) (freq := freq) hA
  have hg_diff : Differentiable ℝ g := fun s ↦ (hα₂_diff s).rpow_const (Or.inl (hα₂_pos s).ne')
  have hα₂_ode : deriv (deriv (deriv α₂)) t + 4 * freq ^ 2 * deriv α₂ t = 0 := by
    have hd3 : HasDerivAt (deriv (deriv α₂))
        (-4 * freq ^ 2 * (-2 * freq * B * Real.sin (2 * freq * t) +
          2 * freq * C * Real.cos (2 * freq * t))) t := by
      rw [show deriv (deriv α₂) = fun s ↦ -4 * freq ^ 2 *
        (B * Real.cos (2 * freq * s) + C * Real.sin (2 * freq * s))
        from funext fun s ↦ deriv_deriv_trigEnvelope freq A B C s]
      exact ((((hasDerivAt_cos_freq (2 * freq) t).const_mul B).add
        ((hasDerivAt_sin_freq (2 * freq) t).const_mul C)).const_mul (-4 * freq ^ 2)).congr_deriv
        (by ring)
    rw [hd3.deriv, deriv_trigEnvelope]; ring
  exact hasDerivAt_generalQuadInvariant_eq_zero hα₂_cd hg_diff hα₂_ode
    ((power_relation_normalized_iff hα₂_diff hg_diff hα₂_pos hg_pos rfl).mpr (fun _ ↦ rfl) t) hz ht

private lemma eq_of_hasDerivAt_zero_ordConnected {J : Set ℝ} (hJ : J.OrdConnected)
    {F : ℝ → ℝ} (hF : ∀ w ∈ J, HasDerivAt F 0 w) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) :
    F t₁ = F t₂ := by
  have hIcc : ∀ {a b : ℝ}, a < b → (∀ w ∈ Icc a b, HasDerivAt F 0 w) → F a = F b := by
    intro a b hab h
    obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope F (fun _ ↦ 0) hab
      (fun w hw ↦ (h w hw).continuousAt.continuousWithinAt)
      (fun w hw ↦ h w (Ioo_subset_Icc_self hw))
    linarith [(div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hab.ne')]
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exact hIcc hlt fun w hw ↦ hF w (hJ.out ht₁ ht₂ hw)
  · rfl
  · exact (hIcc hgt fun w hw ↦ hF w (hJ.out ht₂ ht₁ hw)).symm

/-- **Constancy of `generalQuadInvariant` on any interval `J ⊆ ℝ`** along solutions of
`z'' + freq^2 z + trigCoupling(t) z^m = 0` when `√(B^2 + C^2) < A`. -/
theorem generalQuadInvariant_trig_const_on {J : Set ℝ} (hJ : J.OrdConnected)
    {m : ℕ} {freq A B C : ℝ} {z : ℝ → ℝ} (hA : Real.sqrt (B ^ 2 + C ^ 2) < A)
    (hz : IsNonlinearOscillatorSolOn (fun _ ↦ freq ^ 2) (trigCoupling m freq A B C) m z J)
    {t t₀ : ℝ} (ht : t ∈ J) (ht₀ : t₀ ∈ J) :
    generalQuadInvariant m freq (trigEnvelope freq A B C) (trigCoupling m freq A B C)
        (z t) (deriv z t) t =
      generalQuadInvariant m freq (trigEnvelope freq A B C) (trigCoupling m freq A B C)
        (z t₀) (deriv z t₀) t₀ :=
  eq_of_hasDerivAt_zero_ordConnected hJ
    (fun _ hw ↦ hasDerivAt_generalQuadInvariant_trig_eq_zero hA hz hw) ht ht₀

/-- **Global constancy of `generalQuadInvariant` on `ℝ`** along any global solution `z` of
`z'' + freq^2 z + trigCoupling(t) z^m = 0` when `√(B^2 + C^2) < A`. -/
theorem generalQuadInvariant_trig_const {m : ℕ} {freq A B C : ℝ} {z : ℝ → ℝ}
    (hA : Real.sqrt (B ^ 2 + C ^ 2) < A)
    (hz : IsNonlinearOscillatorSol (fun _ ↦ freq ^ 2) (trigCoupling m freq A B C) m z)
    (t t₀ : ℝ) :
    generalQuadInvariant m freq (trigEnvelope freq A B C) (trigCoupling m freq A B C)
        (z t) (deriv z t) t =
      generalQuadInvariant m freq (trigEnvelope freq A B C) (trigCoupling m freq A B C)
        (z t₀) (deriv z t₀) t₀ :=
  generalQuadInvariant_trig_const_on ordConnected_univ hA
    (hz.isNonlinearOscillatorSolOn Set.univ) (mem_univ t) (mem_univ t₀)

end Papers.arxiv_2510_24080
