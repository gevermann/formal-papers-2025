module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Bondesan, Marco Menale, Giuseppe
   Toscani, Mattia Zanella, "Lotka–Volterra-type kinetic equations for interacting species",
   arXiv:2502.04160 (v2), https://arxiv.org/abs/2502.04160v2, DOI:
   https://doi.org/10.1088/1361-6544/addfa1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import PaperLib.Analysis.ODE.LotkaVolterra.Classical
public import PaperLib.Analysis.ODE.LotkaVolterra.DampedLinear
public import Papers.arxiv_2502_04160.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.InverseGamma.Moments

/-!
# Coupled Malthusian Fokker–Planck Equations, Moment Closure, and Local Equilibria

Formalization of Sections 3.3 and 3.4 (including Remark 2) of Andrea Bondesan, Marco Menale,
Giuseppe Toscani, and Mattia Zanella (`arXiv:2502.04160v2`), verified under standard Lean axioms.
Section 3.5, Remark 3, and benchmark non-vacuity are in
`Papers.arxiv_2502_04160.MalthusianMoments`.

## Main declarations
- `weakFPMalthusianPreyGen`, `weakFPMalthusianPredatorGen`, `IsWeakFPMalthusianSol`: weak spatial
  Fokker–Planck generators and global weak solution predicate on `[0, ∞)`.
- `posMass_eq_one_of_isWeakFPMalthusianSol`, `isLotkaVolterraSol_of_isWeakFPMalthusianSol`,
  `hasDerivAt_variance_p_one_of_isWeakFPMalthusianSol`,
  `isScalarLinearForcedSol_variance_p_half_of_isWeakFPMalthusianSol`: mass conservation, classical
  Lotka–Volterra mean system, and closed variance ODEs at `p = 1` and `p = 1 / 2`.
- `malthusianInvGammaPreyEquil`, `malthusianInvGammaPredatorEquil`, `malthusianGammaPreyEquil`,
  `malthusianGammaPredatorEquil`, `eq_malthusianInvGammaPreyEquil_of_fpFlux_eq_zero`,
  `eq_malthusianInvGammaPredatorEquil_of_fpFlux_eq_zero`,
  `eq_malthusianGammaPreyEquil_of_fpFlux_eq_zero`,
  `eq_malthusianGammaPredatorEquil_of_fpFlux_eq_zero`: `p = 1` inverse-Gamma and `p = 1 / 2` Gamma
  local quasi-equilibria and zero-flux uniqueness on `(0, ∞)`.
- `malthusianVariance_duhamel_eq`, `malthusianVariance_bounds_of_damping`,
  `malthusianVariance_remark2_eq`, `malthusianVariance_remark2_bounds`: Duhamel and
  integrating-factor variance representations and uniform bounds on `[0, ∞)`.

## Source correspondence
- Section 3.3 (`arXiv:2502.04160v2`): `\eqref{eq:Fokker-Planck}`, `\eqref{eq:variance FP p=1}`,
  and `\eqref{eq:variance FP p=1/2}`.
- Section 3.4 & Remark 2: `\eqref{eq:equilibrium relations}`, `\eqref{eq:equilibrium states}`,
  `\eqref{eq:admissible parameters}`, `\eqref{eq:variances explicit}`, and
  `\eqref{eq:bounds on variances}`.

## Formalization Notes
- `\eqref{eq:variance FP p=1}` (`arXiv:2502.04160v2`, Section 3.3) writes `1 - σ₂ / (2 * γ)` in
  place of `1 + σ₂ / (2 * γ)` in the predator rate (`fp_p_one_predator_variance_discrepancy`).
- `Remark 2` (`arXiv:2502.04160v2`, Section 3.4) writes `-2 * ν * (θ + 1) * s` instead of
  `+2 * ν * (θ + 1) * s` in the predator integral (`remark2_v2_integral_discrepancy`) and omits
  `c₁_hi ^ 2` and `c₂_hi ^ 2` on the forced terms (`remark2_variance_bound_discrepancy`).
-/

public section
namespace Papers.arxiv_2502_04160
open Filter MeasureTheory Set
open scoped Topology

/-! ### Section 3.3: Weak Fokker–Planck Generators and Observable Evolution -/

/-- Weak spatial Fokker–Planck generator for the prey density `f₁` on `[0, ∞)`. -/
noncomputable def weakFPMalthusianPreyGen (p α χ β σ₁ m₁ m₂ : ℝ) (φ f₁ : ℝ → ℝ) : ℝ :=
  ∫ x in Ici (0 : ℝ), ((σ₁ * m₂ / 2) * x ^ (2 * p) * deriv (deriv φ) x -
    ((β * m₂ + α * χ) * x - α * (χ + 1) * m₁) * deriv φ x) * f₁ x
theorem weakFPMalthusianPreyGen_def : weakFPMalthusianPreyGen = fun p α χ β σ₁ m₁ m₂ φ f₁ ↦
    ∫ x in Ici (0 : ℝ), ((σ₁ * m₂ / 2) * x ^ (2 * p) * deriv (deriv φ) x -
      ((β * m₂ + α * χ) * x - α * (χ + 1) * m₁) * deriv φ x) * f₁ x := by rfl
@[simp, grind =] theorem weakFPMalthusianPreyGen_apply (p α χ β σ₁ m₁ m₂ : ℝ) (φ f₁ : ℝ → ℝ) :
    weakFPMalthusianPreyGen p α χ β σ₁ m₁ m₂ φ f₁ = ∫ x in Ici (0 : ℝ),
      ((σ₁ * m₂ / 2) * x ^ (2 * p) * deriv (deriv φ) x -
        ((β * m₂ + α * χ) * x - α * (χ + 1) * m₁) * deriv φ x) * f₁ x := by rfl
/-- Weak spatial Fokker–Planck generator for the predator density `f₂` on `[0, ∞)`. -/
noncomputable def weakFPMalthusianPredatorGen (p ν θ γ μ σ₂ m₁ m₂ : ℝ) (ψ f₂ : ℝ → ℝ) : ℝ :=
  ∫ y in Ici (0 : ℝ), ((σ₂ * m₁ / 2) * y ^ (2 * p) * deriv (deriv ψ) y -
    ((γ * (μ - m₁) + ν * θ) * y - ν * (θ + 1) * m₂) * deriv ψ y) * f₂ y
theorem weakFPMalthusianPredatorGen_def : weakFPMalthusianPredatorGen =
    fun p ν θ γ μ σ₂ m₁ m₂ ψ f₂ ↦ ∫ y in Ici (0 : ℝ),
      ((σ₂ * m₁ / 2) * y ^ (2 * p) * deriv (deriv ψ) y -
        ((γ * (μ - m₁) + ν * θ) * y - ν * (θ + 1) * m₂) * deriv ψ y) * f₂ y := by rfl
@[simp, grind =] theorem weakFPMalthusianPredatorGen_apply (p ν θ γ μ σ₂ m₁ m₂ : ℝ)
    (ψ f₂ : ℝ → ℝ) : weakFPMalthusianPredatorGen p ν θ γ μ σ₂ m₁ m₂ ψ f₂ = ∫ y in Ici (0 : ℝ),
      ((σ₂ * m₁ / 2) * y ^ (2 * p) * deriv (deriv ψ) y -
        ((γ * (μ - m₁) + ν * θ) * y - ν * (θ + 1) * m₂) * deriv ψ y) * f₂ y := by rfl

private lemma deriv_sq_eq : deriv (fun x : ℝ ↦ x ^ 2) = fun x ↦ 2 * x := by ext x; simp
private lemma deriv_deriv_sq_eq : deriv (deriv (fun x : ℝ ↦ x ^ 2)) = fun _ ↦ 2 := by
  rw [deriv_sq_eq]; ext x; simp
private lemma rpow_two_mul_one (x : ℝ) : x ^ (2 * (1 : ℝ)) = x ^ 2 := by
  rw [show (2 * (1 : ℝ)) = (2 : ℕ) by norm_num, Real.rpow_natCast]
private lemma rpow_two_mul_half (x : ℝ) : x ^ (2 * (1 / 2 : ℝ)) = x := by
  rw [show (2 * (1 / 2 : ℝ)) = 1 by ring, Real.rpow_one]
private lemma setIntegral_weakGen_id {σCoeff p driftLin driftConst m : ℝ} {f : ℝ → ℝ}
    (hf0 : IntegrableOn f (Ici 0)) (hf1 : IntegrableOn (fun x ↦ x * f x) (Ici 0))
    (hmass : posMass f = 1) (hmean : posMean f = m) :
    ∫ x in Ici (0 : ℝ), ((σCoeff / 2) * x ^ (2 * p) * deriv (deriv (id : ℝ → ℝ)) x -
      (driftLin * x - driftConst) * deriv (id : ℝ → ℝ) x) * f x = -driftLin * m + driftConst := by
  have hd1 : deriv (id : ℝ → ℝ) = fun _ ↦ 1 := by ext x; exact deriv_id x
  have hd2 : deriv (deriv (id : ℝ → ℝ)) = fun _ ↦ 0 := by rw [hd1]; ext x; exact deriv_const x 1
  rw [setIntegral_congr_fun measurableSet_Ici (g := fun x ↦ -driftLin * (x * f x) +
      driftConst * f x) (fun x _ ↦ by dsimp only; rw [hd2, hd1]; ring),
    integral_add (hf1.const_mul _) (hf0.const_mul _), integral_const_mul, integral_const_mul,
    ← posMean_apply, ← posMass_apply, hmean, hmass]; ring

/-- Vanishing of the prey Fokker–Planck generator on `φ = 1`. -/
theorem weakFPMalthusianPreyGen_const_one (p α χ β σ₁ m₁ m₂ : ℝ) (f₁ : ℝ → ℝ) :
    weakFPMalthusianPreyGen p α χ β σ₁ m₁ m₂ (fun _ ↦ 1) f₁ = 0 := by
  simp [weakFPMalthusianPreyGen_apply]
/-- Vanishing of the predator Fokker–Planck generator on `ψ = 1`. -/
theorem weakFPMalthusianPredatorGen_const_one (p ν θ γ μ σ₂ m₁ m₂ : ℝ) (f₂ : ℝ → ℝ) :
    weakFPMalthusianPredatorGen p ν θ γ μ σ₂ m₁ m₂ (fun _ ↦ 1) f₂ = 0 := by
  simp [weakFPMalthusianPredatorGen_apply]
/-- Evaluation of `weakFPMalthusianPreyGen` on `φ = id`. -/
theorem weakFPMalthusianPreyGen_id {p α χ β σ₁ m₁ m₂ : ℝ} {f₁ : ℝ → ℝ}
    (hf0 : IntegrableOn f₁ (Ici 0)) (hf1 : IntegrableOn (fun x ↦ x * f₁ x) (Ici 0))
    (hmass : posMass f₁ = 1) (hmean : posMean f₁ = m₁) :
    weakFPMalthusianPreyGen p α χ β σ₁ m₁ m₂ id f₁ = α * m₁ - β * m₁ * m₂ := by
  rw [weakFPMalthusianPreyGen_apply, setIntegral_weakGen_id hf0 hf1 hmass hmean]; ring
/-- Evaluation of `weakFPMalthusianPredatorGen` on `ψ = id`. -/
theorem weakFPMalthusianPredatorGen_id {p ν θ γ μ σ₂ m₁ m₂ : ℝ} {f₂ : ℝ → ℝ}
    (hf0 : IntegrableOn f₂ (Ici 0)) (hf1 : IntegrableOn (fun y ↦ y * f₂ y) (Ici 0))
    (hmass : posMass f₂ = 1) (hmean : posMean f₂ = m₂) :
    weakFPMalthusianPredatorGen p ν θ γ μ σ₂ m₁ m₂ id f₂ = -(γ * μ - ν) * m₂ + γ * m₁ * m₂ := by
  rw [weakFPMalthusianPredatorGen_apply, setIntegral_weakGen_id hf0 hf1 hmass hmean]; ring

private lemma setIntegral_weakGen_sq {σCoeff p driftLin driftConst d₂ d₁ m : ℝ} {f : ℝ → ℝ}
    (hp : ∀ x ≥ (0 : ℝ), (σCoeff / 2) * x ^ (2 * p) * 2 = d₂ * x ^ 2 + d₁ * x)
    (hf1 : IntegrableOn (fun x ↦ x * f x) (Ici 0))
    (hf2 : IntegrableOn (fun x ↦ x ^ 2 * f x) (Ici 0)) (hmean : posMean f = m) :
    ∫ x in Ici (0 : ℝ), ((σCoeff / 2) * x ^ (2 * p) * deriv (deriv (fun u ↦ u ^ 2)) x -
      (driftLin * x - driftConst) * deriv (fun u ↦ u ^ 2) x) * f x =
      (d₂ - 2 * driftLin) * posSecondMoment f + (d₁ + 2 * driftConst) * m := by
  rw [setIntegral_congr_fun measurableSet_Ici
      (g := fun x ↦ (d₂ - 2 * driftLin) * (x ^ 2 * f x) + (d₁ + 2 * driftConst) * (x * f x))
      (fun x hx ↦ by dsimp only; rw [deriv_deriv_sq_eq, deriv_sq_eq, hp x hx]; ring),
    integral_add (hf2.const_mul _) (hf1.const_mul _), integral_const_mul, integral_const_mul,
    ← posSecondMoment_apply, ← posMean_apply, hmean]

/-- Evaluation of `weakFPMalthusianPreyGen` on `φ(x) = x ^ 2` for `p = 1`. -/
theorem weakFPMalthusianPreyGen_sq_p_one {α χ β σ₁ m₁ m₂ : ℝ} {f₁ : ℝ → ℝ}
    (hf1 : IntegrableOn (fun x ↦ x * f₁ x) (Ici 0))
    (hf2 : IntegrableOn (fun x ↦ x ^ 2 * f₁ x) (Ici 0)) (hmean : posMean f₁ = m₁) :
    weakFPMalthusianPreyGen 1 α χ β σ₁ m₁ m₂ (fun x ↦ x ^ 2) f₁ =
      -((2 * β - σ₁) * m₂ + 2 * α * χ) * posSecondMoment f₁ + 2 * α * (χ + 1) * m₁ ^ 2 := by
  rw [weakFPMalthusianPreyGen_apply, setIntegral_weakGen_sq (d₂ := σ₁ * m₂) (d₁ := 0)
    (fun x _ ↦ by rw [rpow_two_mul_one]; ring) hf1 hf2 hmean]; ring
/-- Evaluation of `weakFPMalthusianPredatorGen` on `ψ(y) = y ^ 2` for `p = 1`. -/
theorem weakFPMalthusianPredatorGen_sq_p_one {ν θ γ μ σ₂ m₁ m₂ : ℝ} {f₂ : ℝ → ℝ}
    (hf1 : IntegrableOn (fun y ↦ y * f₂ y) (Ici 0))
    (hf2 : IntegrableOn (fun y ↦ y ^ 2 * f₂ y) (Ici 0)) (hmean : posMean f₂ = m₂) :
    weakFPMalthusianPredatorGen 1 ν θ γ μ σ₂ m₁ m₂ (fun y ↦ y ^ 2) f₂ =
      -(2 * γ * (μ - m₁) - σ₂ * m₁ + 2 * ν * θ) * posSecondMoment f₂ +
        2 * ν * (θ + 1) * m₂ ^ 2 := by
  rw [weakFPMalthusianPredatorGen_apply, setIntegral_weakGen_sq (d₂ := σ₂ * m₁) (d₁ := 0)
    (fun y _ ↦ by rw [rpow_two_mul_one]; ring) hf1 hf2 hmean]; ring
/-- Evaluation of `weakFPMalthusianPreyGen` on `φ(x) = x ^ 2` for `p = 1 / 2`. -/
theorem weakFPMalthusianPreyGen_sq_p_half {α χ β σ₁ m₁ m₂ : ℝ} {f₁ : ℝ → ℝ}
    (hf1 : IntegrableOn (fun x ↦ x * f₁ x) (Ici 0))
    (hf2 : IntegrableOn (fun x ↦ x ^ 2 * f₁ x) (Ici 0)) (hmean : posMean f₁ = m₁) :
    weakFPMalthusianPreyGen (1 / 2) α χ β σ₁ m₁ m₂ (fun x ↦ x ^ 2) f₁ =
      -2 * (β * m₂ + α * χ) * posSecondMoment f₁ + σ₁ * m₁ * m₂ + 2 * α * (χ + 1) * m₁ ^ 2 := by
  rw [weakFPMalthusianPreyGen_apply, setIntegral_weakGen_sq (d₂ := 0) (d₁ := σ₁ * m₂)
    (fun x _ ↦ by rw [rpow_two_mul_half]; ring) hf1 hf2 hmean]; ring
/-- Evaluation of `weakFPMalthusianPredatorGen` on `ψ(y) = y ^ 2` for `p = 1 / 2`. -/
theorem weakFPMalthusianPredatorGen_sq_p_half {ν θ γ μ σ₂ m₁ m₂ : ℝ} {f₂ : ℝ → ℝ}
    (hf1 : IntegrableOn (fun y ↦ y * f₂ y) (Ici 0))
    (hf2 : IntegrableOn (fun y ↦ y ^ 2 * f₂ y) (Ici 0)) (hmean : posMean f₂ = m₂) :
    weakFPMalthusianPredatorGen (1 / 2) ν θ γ μ σ₂ m₁ m₂ (fun y ↦ y ^ 2) f₂ =
      -2 * (γ * (μ - m₁) + ν * θ) * posSecondMoment f₂ + σ₂ * m₁ * m₂ +
        2 * ν * (θ + 1) * m₂ ^ 2 := by
  rw [weakFPMalthusianPredatorGen_apply, setIntegral_weakGen_sq (d₂ := 0) (d₁ := σ₂ * m₁)
    (fun y _ ↦ by rw [rpow_two_mul_half]; ring) hf1 hf2 hmean]; ring

/-- Weak solution predicate on `[0, ∞)` for the coupled Malthusian Fokker–Planck system. -/
def IsWeakFPMalthusianSol (p α χ ν θ β γ μ σ₁ σ₂ : ℝ) (f₁ f₂ : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ Ici (0 : ℝ), (∀ x ∈ Ici (0 : ℝ), 0 ≤ f₁ x t ∧ 0 ≤ f₂ x t) ∧
    (∀ᶠ s in 𝓝 t, IntegrableOn (f₁ · s) (Ici 0) ∧ IntegrableOn (fun x ↦ x * f₁ x s) (Ici 0) ∧
      IntegrableOn (fun x ↦ x ^ 2 * f₁ x s) (Ici 0) ∧ IntegrableOn (f₂ · s) (Ici 0) ∧
      IntegrableOn (fun y ↦ y * f₂ y s) (Ici 0) ∧ IntegrableOn (fun y ↦ y ^ 2 * f₂ y s) (Ici 0)) ∧
    (∀ φ, ContDiff ℝ 2 φ → (∃ C, ∀ x, |deriv (deriv φ) x| ≤ C) →
      HasDerivAt (fun s ↦ ∫ x in Ici 0, φ x * f₁ x s)
        (weakFPMalthusianPreyGen p α χ β σ₁ (posMean (f₁ · t)) (posMean (f₂ · t)) φ (f₁ · t)) t) ∧
    (∀ ψ, ContDiff ℝ 2 ψ → (∃ C, ∀ y, |deriv (deriv ψ) y| ≤ C) →
      HasDerivAt (fun s ↦ ∫ y in Ici 0, ψ y * f₂ y s) (weakFPMalthusianPredatorGen
        p ν θ γ μ σ₂ (posMean (f₁ · t)) (posMean (f₂ · t)) ψ (f₂ · t)) t)
theorem isWeakFPMalthusianSol_def (p α χ ν θ β γ μ σ₁ σ₂ : ℝ) (f₁ f₂ : ℝ → ℝ → ℝ) :
    IsWeakFPMalthusianSol p α χ ν θ β γ μ σ₁ σ₂ f₁ f₂ =
      (∀ t ∈ Ici (0 : ℝ), (∀ x ∈ Ici (0 : ℝ), 0 ≤ f₁ x t ∧ 0 ≤ f₂ x t) ∧
        (∀ᶠ s in 𝓝 t, IntegrableOn (f₁ · s) (Ici 0) ∧ IntegrableOn (fun x ↦ x * f₁ x s) (Ici 0) ∧
          IntegrableOn (fun x ↦ x ^ 2 * f₁ x s) (Ici 0) ∧ IntegrableOn (f₂ · s) (Ici 0) ∧
          IntegrableOn (fun y ↦ y * f₂ y s) (Ici 0) ∧
          IntegrableOn (fun y ↦ y ^ 2 * f₂ y s) (Ici 0)) ∧
        (∀ φ, ContDiff ℝ 2 φ → (∃ C, ∀ x, |deriv (deriv φ) x| ≤ C) →
          HasDerivAt (fun s ↦ ∫ x in Ici 0, φ x * f₁ x s) (weakFPMalthusianPreyGen
            p α χ β σ₁ (posMean (f₁ · t)) (posMean (f₂ · t)) φ (f₁ · t)) t) ∧
        (∀ ψ, ContDiff ℝ 2 ψ → (∃ C, ∀ y, |deriv (deriv ψ) y| ≤ C) →
          HasDerivAt (fun s ↦ ∫ y in Ici 0, ψ y * f₂ y s) (weakFPMalthusianPredatorGen
            p ν θ γ μ σ₂ (posMean (f₁ · t)) (posMean (f₂ · t)) ψ (f₂ · t)) t)) := by rfl
@[simp, grind =] theorem isWeakFPMalthusianSol_iff (p α χ ν θ β γ μ σ₁ σ₂ : ℝ)
    (f₁ f₂ : ℝ → ℝ → ℝ) : IsWeakFPMalthusianSol p α χ ν θ β γ μ σ₁ σ₂ f₁ f₂ ↔
      ∀ t ∈ Ici (0 : ℝ), (∀ x ∈ Ici (0 : ℝ), 0 ≤ f₁ x t ∧ 0 ≤ f₂ x t) ∧
        (∀ᶠ s in 𝓝 t, IntegrableOn (f₁ · s) (Ici 0) ∧ IntegrableOn (fun x ↦ x * f₁ x s) (Ici 0) ∧
          IntegrableOn (fun x ↦ x ^ 2 * f₁ x s) (Ici 0) ∧ IntegrableOn (f₂ · s) (Ici 0) ∧
          IntegrableOn (fun y ↦ y * f₂ y s) (Ici 0) ∧
          IntegrableOn (fun y ↦ y ^ 2 * f₂ y s) (Ici 0)) ∧
        (∀ φ, ContDiff ℝ 2 φ → (∃ C, ∀ x, |deriv (deriv φ) x| ≤ C) →
          HasDerivAt (fun s ↦ ∫ x in Ici 0, φ x * f₁ x s) (weakFPMalthusianPreyGen
            p α χ β σ₁ (posMean (f₁ · t)) (posMean (f₂ · t)) φ (f₁ · t)) t) ∧
        (∀ ψ, ContDiff ℝ 2 ψ → (∃ C, ∀ y, |deriv (deriv ψ) y| ≤ C) →
          HasDerivAt (fun s ↦ ∫ y in Ici 0, ψ y * f₂ y s) (weakFPMalthusianPredatorGen
            p ν θ γ μ σ₂ (posMean (f₁ · t)) (posMean (f₂ · t)) ψ (f₂ · t)) t) := by rfl

private lemma hasDerivAt_posMass_of_isWeakFPMalthusianSol {p α χ ν θ β γ μ σ₁ σ₂ : ℝ}
    {f₁ f₂ : ℝ → ℝ → ℝ} (hsol : IsWeakFPMalthusianSol p α χ ν θ β γ μ σ₁ σ₂ f₁ f₂)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ posMass (f₁ · s)) 0 t ∧ HasDerivAt (fun s ↦ posMass (f₂ · s)) 0 t := by
  have hb : ∃ C : ℝ, ∀ x : ℝ, |deriv (deriv (fun _ : ℝ ↦ (1 : ℝ))) x| ≤ C := ⟨0, fun x ↦ by simp⟩
  have h1 := (hsol t ht).2.2.1 (fun _ ↦ 1) contDiff_const hb
  have h2 := (hsol t ht).2.2.2 (fun _ ↦ 1) contDiff_const hb
  rw [weakFPMalthusianPreyGen_const_one] at h1; rw [weakFPMalthusianPredatorGen_const_one] at h2
  simpa [posMass_apply] using And.intro h1 h2

/-- Conservation of unit mass along a weak Malthusian Fokker–Planck solution on `[0, ∞)`. -/
theorem posMass_eq_one_of_isWeakFPMalthusianSol {p α χ ν θ β γ μ σ₁ σ₂ : ℝ} {f₁ f₂ : ℝ → ℝ → ℝ}
    (hsol : IsWeakFPMalthusianSol p α χ ν θ β γ μ σ₁ σ₂ f₁ f₂)
    (hm₁0 : posMass (f₁ · 0) = 1) (hm₂0 : posMass (f₂ · 0) = 1) :
    ∀ t ≥ 0, posMass (f₁ · t) = 1 ∧ posMass (f₂ · t) = 1 := fun t ht ↦ by
  have hd := fun s (hs : s ∈ Ici (0 : ℝ)) ↦ hasDerivAt_posMass_of_isWeakFPMalthusianSol hsol hs
  have hc1 := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (hd s hs).1.hasDerivWithinAt) (fun _ _ ↦ norm_zero.le) self_mem_Ici ht
  have hc2 := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (hd s hs).2.hasDerivWithinAt) (fun _ _ ↦ norm_zero.le) self_mem_Ici ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hc1 hc2; exact ⟨hc1.trans hm₁0, hc2.trans hm₂0⟩

/-- Means of any unit-mass weak solution satisfy the classical Lotka–Volterra system. -/
theorem isLotkaVolterraSol_of_isWeakFPMalthusianSol {p α χ ν θ β γ μ σ₁ σ₂ : ℝ}
    {f₁ f₂ : ℝ → ℝ → ℝ} (hsol : IsWeakFPMalthusianSol p α χ ν θ β γ μ σ₁ σ₂ f₁ f₂)
    (hm₁0 : posMass (f₁ · 0) = 1) (hm₂0 : posMass (f₂ · 0) = 1) :
    ODE.IsLotkaVolterraSol α β (γ * μ - ν) γ
      (fun t ↦ posMean (f₁ · t)) (fun t ↦ posMean (f₂ · t)) := by
  rw [ODE.isLotkaVolterraSol_iff]; intro t ht
  have hmass := posMass_eq_one_of_isWeakFPMalthusianSol hsol hm₁0 hm₂0 t ht
  obtain ⟨hi10, hi11, _, hi20, hi21, _⟩ := (hsol t ht).2.1.self_of_nhds
  have hb : ∃ C : ℝ, ∀ x : ℝ, |deriv (deriv (id : ℝ → ℝ)) x| ≤ C :=
    ⟨0, fun x ↦ by rw [show deriv (id : ℝ → ℝ) = fun _ ↦ 1 by ext u; exact deriv_id u]; simp⟩
  have h1 := (hsol t ht).2.2.1 id contDiff_id hb; have h2 := (hsol t ht).2.2.2 id contDiff_id hb
  rw [weakFPMalthusianPreyGen_id hi10 hi11 hmass.1 rfl] at h1
  rw [weakFPMalthusianPredatorGen_id hi20 hi21 hmass.2 rfl] at h2
  simpa [posMean_apply] using And.intro h1 h2

private lemma hasDerivAt_posVariance_of_moments {f : ℝ → ℝ → ℝ} {t m' E' : ℝ}
    (hint : ∀ᶠ s in 𝓝 t, IntegrableOn (f · s) (Ici 0) ∧
      IntegrableOn (fun x ↦ x * f x s) (Ici 0) ∧ IntegrableOn (fun x ↦ x ^ 2 * f x s) (Ici 0))
    (hmass_t : posMass (f · t) = 1) (hd_mass : HasDerivAt (fun s ↦ posMass (f · s)) 0 t)
    (hd_mean : HasDerivAt (fun s ↦ posMean (f · s)) m' t)
    (hd_sec : HasDerivAt (fun s ↦ posSecondMoment (f · s)) E' t) :
    HasDerivAt (fun s ↦ posVariance (f · s)) (E' - 2 * posMean (f · t) * m') t := by
  have heq : (fun s ↦ posVariance (f · s)) =ᶠ[𝓝 t] fun s ↦ posSecondMoment (f · s) -
      2 * (posMean (f · s)) ^ 2 + (posMean (f · s)) ^ 2 * posMass (f · s) := by
    filter_upwards [hint] with s ⟨h0, h1, h2⟩; set m := posMean (f · s)
    have hsub : IntegrableOn (fun x ↦ x ^ 2 * f x s - 2 * m * (x * f x s)) (Ici 0) :=
      h2.sub (h1.const_mul (2 * m))
    rw [posVariance_apply, show (fun x ↦ (x - m) ^ 2 * f x s) = fun x ↦
        (x ^ 2 * f x s - 2 * m * (x * f x s)) + m ^ 2 * f x s by ext x; ring,
      integral_add hsub (h0.const_mul (m ^ 2)), integral_sub h2 (h1.const_mul (2 * m)),
      integral_const_mul, integral_const_mul, ← posSecondMoment_apply, ← posMean_apply,
      ← posMass_apply]; ring
  have hd_sq : HasDerivAt (fun s ↦ (posMean (f · s)) ^ 2) (2 * posMean (f · t) * m') t := by
    simpa only [sq] using (show HasDerivAt (fun s ↦ posMean (f · s) * posMean (f · s))
      (2 * posMean (f · t) * m') t from (hd_mean.mul hd_mean).congr_deriv (by ring))
  exact (heq.hasDerivAt_iff.mpr ((hd_sec.sub (hd_sq.const_mul 2)).add
    (hd_sq.mul hd_mass))).congr_deriv (by rw [hmass_t]; ring)

private lemma hasDerivAt_secondMoments_of_isWeakFPMalthusianSol {p α χ ν θ β γ μ σ₁ σ₂ : ℝ}
    {f₁ f₂ : ℝ → ℝ → ℝ} (hsol : IsWeakFPMalthusianSol p α χ ν θ β γ μ σ₁ σ₂ f₁ f₂)
    (hm₁0 : posMass (f₁ · 0) = 1) (hm₂0 : posMass (f₂ · 0) = 1) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ posVariance (f₁ · s)) (weakFPMalthusianPreyGen p α χ β σ₁
      (posMean (f₁ · t)) (posMean (f₂ · t)) (fun x ↦ x ^ 2) (f₁ · t) - 2 * posMean (f₁ · t) *
        (α * posMean (f₁ · t) - β * posMean (f₁ · t) * posMean (f₂ · t))) t ∧
    HasDerivAt (fun s ↦ posVariance (f₂ · s)) (weakFPMalthusianPredatorGen p ν θ γ μ σ₂
      (posMean (f₁ · t)) (posMean (f₂ · t)) (fun y ↦ y ^ 2) (f₂ · t) - 2 * posMean (f₂ · t) *
        (-(γ * μ - ν) * posMean (f₂ · t) + γ * posMean (f₁ · t) * posMean (f₂ · t))) t := by
  have hmass := posMass_eq_one_of_isWeakFPMalthusianSol hsol hm₁0 hm₂0 t ht
  have hd_mass := hasDerivAt_posMass_of_isWeakFPMalthusianSol hsol ht
  have hLV := (ODE.isLotkaVolterraSol_iff _ _ _ _ _ _).mp
    (isLotkaVolterraSol_of_isWeakFPMalthusianSol hsol hm₁0 hm₂0) t ht
  have hbsq : ∃ C : ℝ, ∀ x : ℝ, |deriv (deriv (fun u : ℝ ↦ u ^ 2)) x| ≤ C :=
    ⟨2, fun x ↦ by rw [deriv_deriv_sq_eq]; norm_num⟩
  have hE1 := (hsol t ht).2.2.1 (fun x ↦ x ^ 2) (contDiff_id.pow 2) hbsq
  have hE2 := (hsol t ht).2.2.2 (fun y ↦ y ^ 2) (contDiff_id.pow 2) hbsq
  simp_rw [← posSecondMoment_apply] at hE1 hE2
  exact ⟨hasDerivAt_posVariance_of_moments ((hsol t ht).2.1.mono fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩)
      hmass.1 hd_mass.1 hLV.1 hE1, hasDerivAt_posVariance_of_moments
      ((hsol t ht).2.1.mono fun _ h ↦ ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩)
      hmass.2 hd_mass.2 hLV.2 hE2⟩

/-- Closed `p = 1` variance ODEs along any unit-mass weak Malthusian Fokker–Planck solution. -/
theorem hasDerivAt_variance_p_one_of_isWeakFPMalthusianSol {α χ ν θ β γ μ σ₁ σ₂ : ℝ}
    {f₁ f₂ : ℝ → ℝ → ℝ} (hsol : IsWeakFPMalthusianSol 1 α χ ν θ β γ μ σ₁ σ₂ f₁ f₂)
    (hm₁0 : posMass (f₁ · 0) = 1) (hm₂0 : posMass (f₂ · 0) = 1) {t : ℝ} (ht : 0 ≤ t) :
    let m₁ := fun s ↦ posMean (f₁ · s); let m₂ := fun s ↦ posMean (f₂ · s)
    let v₁ := fun s ↦ posVariance (f₁ · s); let v₂ := fun s ↦ posVariance (f₂ · s)
    HasDerivAt v₁ (-2 * ((β - σ₁ / 2) * m₂ t + α * χ) * v₁ t + σ₁ * m₁ t ^ 2 * m₂ t) t ∧
    HasDerivAt v₂
      (-(2 * γ * (μ - m₁ t) - σ₂ * m₁ t + 2 * ν * θ) * v₂ t + σ₂ * m₁ t * m₂ t ^ 2) t ∧
    (γ ≠ 0 → HasDerivAt v₂
      (-2 * (γ * (μ - (1 + σ₂ / (2 * γ)) * m₁ t) + ν * θ) * v₂ t + σ₂ * m₁ t * m₂ t ^ 2) t) := by
  intro m₁ m₂ v₁ v₂; have hmass := posMass_eq_one_of_isWeakFPMalthusianSol hsol hm₁0 hm₂0 t ht
  obtain ⟨hi10, hi11, hi12, hi20, hi21, hi22⟩ := (hsol t ht).2.1.self_of_nhds
  obtain ⟨hd1, hd2⟩ := hasDerivAt_secondMoments_of_isWeakFPMalthusianSol hsol hm₁0 hm₂0 ht
  have hv1 : HasDerivAt v₁ (-2 * ((β - σ₁ / 2) * m₂ t + α * χ) * v₁ t + σ₁ * m₁ t ^ 2 * m₂ t) t :=
    hd1.congr_deriv (by
      rw [weakFPMalthusianPreyGen_sq_p_one hi11 hi12 rfl]
      have h := posVariance_eq_secondMoment_sub_sq hmass.1 hi10 hi11 hi12
      dsimp [m₁, m₂, v₁]; linear_combination -((2 * β - σ₁) * m₂ t + 2 * α * χ) * h.symm)
  have hv2 : HasDerivAt v₂
      (-(2 * γ * (μ - m₁ t) - σ₂ * m₁ t + 2 * ν * θ) * v₂ t + σ₂ * m₁ t * m₂ t ^ 2) t :=
    hd2.congr_deriv (by
      rw [weakFPMalthusianPredatorGen_sq_p_one hi21 hi22 rfl]
      have h := posVariance_eq_secondMoment_sub_sq hmass.2 hi20 hi21 hi22; dsimp [m₁, m₂, v₂]
      linear_combination -(2 * γ * (μ - m₁ t) - σ₂ * m₁ t + 2 * ν * θ) * h.symm)
  exact ⟨hv1, hv2, fun hγ ↦ hv2.congr_deriv (by field_simp [hγ]; ring)⟩

/-- Integrability on `[0, ∞)` of `x ^ n * gammaPDFReal a r x` for `0 < a` and `0 < r`. -/
theorem integrableOn_pow_mul_gammaPDFReal {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (n : ℕ) :
    IntegrableOn (fun x ↦ x ^ n * ProbabilityTheory.gammaPDFReal a r x) (Ici (0 : ℝ)) := by
  simpa [mul_comm] using ((TauCeti.Probability.integrable_gammaMeasure_iff ha hr
    (g := fun x : ℝ ↦ x ^ n)).mp
      (TauCeti.Probability.integrable_pow_gammaMeasure ha hr n)).integrableOn

/-- Benchmark Gamma counterexample at `p = 1` witnessing the `2 * σ₂ * m₁ * v₂` discrepancy. -/
theorem fp_p_one_predator_variance_discrepancy :
    let f₁ := ProbabilityTheory.gammaPDFReal 2 1; let f₂ := ProbabilityTheory.gammaPDFReal 2 1
    let m₁ := posMean f₁; let m₂ := posMean f₂; let v₂ := posVariance f₂
    let trueRate := weakFPMalthusianPredatorGen 1 table1Nu table1Theta table1Gamma table1Mu
      table1Sigma2 m₁ m₂ (fun y ↦ (y - m₂) ^ 2) f₂
    let printedRate := -2 * (table1Gamma * (table1Mu - (1 - table1Sigma2 / (2 * table1Gamma)) *
      m₁) + table1Nu * table1Theta) * v₂ + table1Sigma2 * m₁ * m₂ ^ 2
    posMass f₁ = 1 ∧ posMass f₂ = 1 ∧ m₁ = 2 ∧ m₂ = 2 ∧ v₂ = 2 ∧
      trueRate = -(2 * table1Gamma * (table1Mu - m₁) - table1Sigma2 * m₁ +
        2 * table1Nu * table1Theta) * v₂ + table1Sigma2 * m₁ * m₂ ^ 2 ∧
      trueRate - printedRate = 2 * table1Sigma2 * m₁ * v₂ ∧
      0 < trueRate - printedRate ∧ trueRate ≠ printedRate := by
  intro f₁ f₂ m₁ m₂ v₂ trueRate printedRate
  have h2 : (0 : ℝ) < 2 := by norm_num
  have h1 : (0 : ℝ) < 1 := by norm_num
  have hmass2 := posMass_gammaPDFReal h2 h1
  have hm1 : m₁ = 2 := by dsimp [m₁, f₁]; rw [posMean_gammaPDFReal h2 h1]; norm_num
  have hm2 : m₂ = 2 := by dsimp [m₂, f₂]; rw [posMean_gammaPDFReal h2 h1]; norm_num
  have hv2 : v₂ = 2 := by dsimp [v₂, f₂]; rw [posVariance_gammaPDFReal h2 h1]; norm_num
  have hint0 : IntegrableOn f₂ (Ici 0) := by
    simpa [f₂] using integrableOn_pow_mul_gammaPDFReal h2 h1 0
  have hint1 : IntegrableOn (fun y ↦ y * f₂ y) (Ici 0) := by
    simpa [f₂] using integrableOn_pow_mul_gammaPDFReal h2 h1 1
  have hint2 : IntegrableOn (fun y ↦ y ^ 2 * f₂ y) (Ici 0) := by
    simpa [f₂] using integrableOn_pow_mul_gammaPDFReal h2 h1 2
  have hd1 : deriv (fun y : ℝ ↦ (y - 2) ^ 2) = fun y ↦ 2 * (y - 2) := by
    ext y; exact (((hasDerivAt_id y).sub_const 2).pow 2).deriv.trans (by dsimp only [id]; ring)
  have hd2 : deriv (deriv (fun y : ℝ ↦ (y - 2) ^ 2)) = fun _ ↦ 2 := by rw [hd1]; ext y; simp
  have hsec : posSecondMoment f₂ = 6 := by
    have h := posVariance_eq_secondMoment_sub_sq hmass2 hint0 hint1 hint2
    change v₂ = posSecondMoment f₂ - m₂ ^ 2 at h
    rw [hv2, hm2, show (2 : ℝ) ^ 2 = 4 by norm_num] at h; linarith
  have hi21 : IntegrableOn (fun y ↦ (-1199 / 500 : ℝ) * (y ^ 2 * f₂ y) +
      (44 / 5 : ℝ) * (y * f₂ y)) (Ici 0) := (hint2.const_mul _).add (hint1.const_mul _)
  have htrue : trueRate = -(2 * table1Gamma * (table1Mu - m₁) - table1Sigma2 * m₁ +
      2 * table1Nu * table1Theta) * v₂ + table1Sigma2 * m₁ * m₂ ^ 2 := by
    dsimp [trueRate]; rw [weakFPMalthusianPredatorGen_apply, hm1, hm2, hv2,
      table1Nu_eq, table1Theta_eq, table1Gamma_eq, table1Mu_eq, table1Sigma2_eq,
      setIntegral_congr_fun measurableSet_Ici (g := fun y ↦ ((-1199 / 500 : ℝ) * (y ^ 2 * f₂ y) +
        (44 / 5 : ℝ) * (y * f₂ y)) + (-8 : ℝ) * f₂ y) (fun y _ ↦ by
        dsimp only; rw [hd2, hd1, rpow_two_mul_one]; ring),
      integral_add hi21 (hint0.const_mul _), integral_add (hint2.const_mul _) (hint1.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, ← posSecondMoment_apply,
      ← posMean_apply, ← posMass_apply, hsec, show posMean f₂ = 2 from hm2, hmass2]; norm_num
  have hdiff : trueRate - printedRate = 2 * table1Sigma2 * m₁ * v₂ := by
    rw [htrue]; dsimp [printedRate]
    rw [table1Gamma_eq, table1Mu_eq, table1Nu_eq, table1Theta_eq, table1Sigma2_eq]; ring
  have hpos : 0 < trueRate - printedRate := by rw [hdiff, table1Sigma2_eq, hm1, hv2]; norm_num
  exact ⟨posMass_gammaPDFReal h2 h1, hmass2, hm1, hm2, hv2, htrue, hdiff, hpos,
    ne_of_gt (sub_pos.mp hpos)⟩

/-- Closed `p = 1 / 2` variance derivatives along any unit-mass weak solution on `[0, ∞)`. -/
theorem hasDerivAt_variance_p_half_of_isWeakFPMalthusianSol {α χ ν θ β γ μ σ₁ σ₂ : ℝ}
    {f₁ f₂ : ℝ → ℝ → ℝ} (hsol : IsWeakFPMalthusianSol (1 / 2) α χ ν θ β γ μ σ₁ σ₂ f₁ f₂)
    (hm₁0 : posMass (f₁ · 0) = 1) (hm₂0 : posMass (f₂ · 0) = 1) {t : ℝ} (ht : 0 ≤ t) :
    let m₁ := fun s ↦ posMean (f₁ · s); let m₂ := fun s ↦ posMean (f₂ · s)
    let v₁ := fun s ↦ posVariance (f₁ · s); let v₂ := fun s ↦ posVariance (f₂ · s)
    HasDerivAt v₁ (-2 * (β * m₂ t + α * χ) * v₁ t + σ₁ * m₁ t * m₂ t) t ∧
    HasDerivAt v₂ (-2 * (γ * (μ - m₁ t) + ν * θ) * v₂ t + σ₂ * m₁ t * m₂ t) t := by
  intro m₁ m₂ v₁ v₂; have hmass := posMass_eq_one_of_isWeakFPMalthusianSol hsol hm₁0 hm₂0 t ht
  obtain ⟨hi10, hi11, hi12, hi20, hi21, hi22⟩ := (hsol t ht).2.1.self_of_nhds
  obtain ⟨hd1, hd2⟩ := hasDerivAt_secondMoments_of_isWeakFPMalthusianSol hsol hm₁0 hm₂0 ht
  refine ⟨hd1.congr_deriv ?_, hd2.congr_deriv ?_⟩
  · rw [weakFPMalthusianPreyGen_sq_p_half hi11 hi12 rfl]
    have h := posVariance_eq_secondMoment_sub_sq hmass.1 hi10 hi11 hi12
    dsimp [m₁, m₂, v₁]; linear_combination -2 * (β * m₂ t + α * χ) * h.symm
  · rw [weakFPMalthusianPredatorGen_sq_p_half hi21 hi22 rfl]
    have h := posVariance_eq_secondMoment_sub_sq hmass.2 hi20 hi21 hi22
    dsimp [m₁, m₂, v₂]; linear_combination -2 * (γ * (μ - m₁ t) + ν * θ) * h.symm

/-- Variances of any unit-mass `p = 1 / 2` weak solution satisfy `ODE.IsScalarLinearForcedSol`. -/
theorem isScalarLinearForcedSol_variance_p_half_of_isWeakFPMalthusianSol
    {α χ ν θ β γ μ σ₁ σ₂ : ℝ} {f₁ f₂ : ℝ → ℝ → ℝ}
    (hsol : IsWeakFPMalthusianSol (1 / 2) α χ ν θ β γ μ σ₁ σ₂ f₁ f₂)
    (hm₁0 : posMass (f₁ · 0) = 1) (hm₂0 : posMass (f₂ · 0) = 1) :
    let m₁ := fun s ↦ posMean (f₁ · s); let m₂ := fun s ↦ posMean (f₂ · s)
    ODE.IsScalarLinearForcedSol (fun t ↦ 2 * (β * m₂ t + α * χ))
      (fun t ↦ σ₁ * m₁ t * m₂ t) (fun t ↦ posVariance (f₁ · t)) ∧
    ODE.IsScalarLinearForcedSol (fun t ↦ 2 * (γ * (μ - m₁ t) + ν * θ))
      (fun t ↦ σ₂ * m₁ t * m₂ t) (fun t ↦ posVariance (f₂ · t)) :=
  ⟨ODE.isScalarLinearForcedSol_of_hasDerivAt fun _ ht ↦
      (hasDerivAt_variance_p_half_of_isWeakFPMalthusianSol hsol hm₁0 hm₂0 ht).1.congr_deriv
        (by ring),
    ODE.isScalarLinearForcedSol_of_hasDerivAt fun _ ht ↦
      (hasDerivAt_variance_p_half_of_isWeakFPMalthusianSol hsol hm₁0 hm₂0 ht).2.congr_deriv
        (by ring)⟩

/-! ### Section 3.4: Local Equilibria (`p = 1` Inverse-Gamma and `p = 1 / 2` Gamma) -/

/-- Prey inverse-Gamma shape parameter at `p = 1`. -/
noncomputable def malthusianInvGammaPreyShape (α χ β σ₁ m₂ : ℝ) : ℝ :=
  2 * ((β + σ₁ / 2) * m₂ + α * χ) / (σ₁ * m₂)
theorem malthusianInvGammaPreyShape_def : malthusianInvGammaPreyShape = fun α χ β σ₁ m₂ ↦
    2 * ((β + σ₁ / 2) * m₂ + α * χ) / (σ₁ * m₂) := by rfl
@[simp, grind =] theorem malthusianInvGammaPreyShape_apply (α χ β σ₁ m₂ : ℝ) :
    malthusianInvGammaPreyShape α χ β σ₁ m₂ =
      2 * ((β + σ₁ / 2) * m₂ + α * χ) / (σ₁ * m₂) := by rfl
/-- Prey inverse-Gamma scale parameter at `p = 1`. -/
noncomputable def malthusianInvGammaPreyScale (α χ σ₁ m₁ m₂ : ℝ) : ℝ :=
  2 * α * (χ + 1) * m₁ / (σ₁ * m₂)
theorem malthusianInvGammaPreyScale_def : malthusianInvGammaPreyScale = fun α χ σ₁ m₁ m₂ ↦
    2 * α * (χ + 1) * m₁ / (σ₁ * m₂) := by rfl
@[simp, grind =] theorem malthusianInvGammaPreyScale_apply (α χ σ₁ m₁ m₂ : ℝ) :
    malthusianInvGammaPreyScale α χ σ₁ m₁ m₂ = 2 * α * (χ + 1) * m₁ / (σ₁ * m₂) := by rfl
/-- Predator inverse-Gamma shape parameter at `p = 1`. -/
noncomputable def malthusianInvGammaPredatorShape (ν θ γ μ σ₂ m₁ : ℝ) : ℝ :=
  2 * (γ * (μ - (1 - σ₂ / (2 * γ)) * m₁) + ν * θ) / (σ₂ * m₁)
theorem malthusianInvGammaPredatorShape_def : malthusianInvGammaPredatorShape =
    fun ν θ γ μ σ₂ m₁ ↦ 2 * (γ * (μ - (1 - σ₂ / (2 * γ)) * m₁) + ν * θ) / (σ₂ * m₁) := by rfl
@[simp, grind =] theorem malthusianInvGammaPredatorShape_apply (ν θ γ μ σ₂ m₁ : ℝ) :
    malthusianInvGammaPredatorShape ν θ γ μ σ₂ m₁ =
      2 * (γ * (μ - (1 - σ₂ / (2 * γ)) * m₁) + ν * θ) / (σ₂ * m₁) := by rfl
/-- Predator inverse-Gamma scale parameter at `p = 1`. -/
noncomputable def malthusianInvGammaPredatorScale (ν θ σ₂ m₁ m₂ : ℝ) : ℝ :=
  2 * ν * (θ + 1) * m₂ / (σ₂ * m₁)
theorem malthusianInvGammaPredatorScale_def : malthusianInvGammaPredatorScale =
    fun ν θ σ₂ m₁ m₂ ↦ 2 * ν * (θ + 1) * m₂ / (σ₂ * m₁) := by rfl
@[simp, grind =] theorem malthusianInvGammaPredatorScale_apply (ν θ σ₂ m₁ m₂ : ℝ) :
    malthusianInvGammaPredatorScale ν θ σ₂ m₁ m₂ = 2 * ν * (θ + 1) * m₂ / (σ₂ * m₁) := by rfl
/-- Local inverse-Gamma prey equilibrium density at `p = 1`. -/
noncomputable def malthusianInvGammaPreyEquil (α χ β σ₁ m₁ m₂ : ℝ) : ℝ → ℝ :=
  TauCeti.Probability.inverseGammaPDFReal (malthusianInvGammaPreyShape α χ β σ₁ m₂)
    (malthusianInvGammaPreyScale α χ σ₁ m₁ m₂)
theorem malthusianInvGammaPreyEquil_def : malthusianInvGammaPreyEquil = fun α χ β σ₁ m₁ m₂ ↦
    TauCeti.Probability.inverseGammaPDFReal (malthusianInvGammaPreyShape α χ β σ₁ m₂)
      (malthusianInvGammaPreyScale α χ σ₁ m₁ m₂) := by rfl
@[simp, grind =] theorem malthusianInvGammaPreyEquil_apply (α χ β σ₁ m₁ m₂ x : ℝ) :
    malthusianInvGammaPreyEquil α χ β σ₁ m₁ m₂ x = TauCeti.Probability.inverseGammaPDFReal
      (malthusianInvGammaPreyShape α χ β σ₁ m₂) (malthusianInvGammaPreyScale α χ σ₁ m₁ m₂) x := by
  rfl
/-- Local inverse-Gamma predator equilibrium density at `p = 1`. -/
noncomputable def malthusianInvGammaPredatorEquil (ν θ γ μ σ₂ m₁ m₂ : ℝ) : ℝ → ℝ :=
  TauCeti.Probability.inverseGammaPDFReal (malthusianInvGammaPredatorShape ν θ γ μ σ₂ m₁)
    (malthusianInvGammaPredatorScale ν θ σ₂ m₁ m₂)
theorem malthusianInvGammaPredatorEquil_def : malthusianInvGammaPredatorEquil =
    fun ν θ γ μ σ₂ m₁ m₂ ↦ TauCeti.Probability.inverseGammaPDFReal
      (malthusianInvGammaPredatorShape ν θ γ μ σ₂ m₁)
      (malthusianInvGammaPredatorScale ν θ σ₂ m₁ m₂) := by rfl
@[simp, grind =] theorem malthusianInvGammaPredatorEquil_apply (ν θ γ μ σ₂ m₁ m₂ y : ℝ) :
    malthusianInvGammaPredatorEquil ν θ γ μ σ₂ m₁ m₂ y = TauCeti.Probability.inverseGammaPDFReal
      (malthusianInvGammaPredatorShape ν θ γ μ σ₂ m₁)
      (malthusianInvGammaPredatorScale ν θ σ₂ m₁ m₂) y := by rfl

private lemma fpFlux_p_one_inverseGammaPDFReal {σCoeff driftLin driftConst a r x : ℝ}
    (hσ : σCoeff ≠ 0) (ha : 0 < a) (hr : 0 < r)
    (ha_eq : a = 2 * driftLin / σCoeff + 1) (hr_eq : r = 2 * driftConst / σCoeff) (hx : 0 < x) :
    fpFlux σCoeff 1 driftLin driftConst (TauCeti.Probability.inverseGammaPDFReal a r) x = 0 := by
  let C : ℝ := r ^ a / Real.Gamma a
  have heq : (fun u : ℝ ↦ u ^ (2 * (1 : ℝ)) *
      TauCeti.Probability.inverseGammaPDFReal a r u) =ᶠ[𝓝 x]
      fun u ↦ C * (u ^ (1 - a) * Real.exp (-r / u)) := by
    filter_upwards [Ioi_mem_nhds hx] with u (hu : 0 < u)
    rw [TauCeti.Probability.inverseGammaPDFReal_of_pos ha hr hu]
    have hp : u ^ (2 * (1 : ℝ)) * u ^ (-a - 1) = u ^ (1 - a) := by
      rw [← Real.rpow_add hu]; congr 1; ring
    dsimp [C]; linear_combination C * Real.exp (-r / u) * hp
  have hd_pow : HasDerivAt (fun u : ℝ ↦ u ^ (1 - a)) ((1 - a) * x ^ (-a)) x := by
    simpa [show (1 - a - 1 : ℝ) = -a by ring] using
      Real.hasDerivAt_rpow_const (p := 1 - a) (Or.inl hx.ne')
  have hd_exp : HasDerivAt (fun u : ℝ ↦ Real.exp (-r / u)) (Real.exp (-r / x) * (r / x ^ 2)) x :=
    (by simpa [div_eq_mul_inv, neg_mul] using ((hasDerivAt_inv hx.ne').const_mul (-r)) :
      HasDerivAt (fun u : ℝ ↦ -r / u) (r / x ^ 2) x).exp
  have hd := heq.hasDerivAt_iff.mpr ((hd_pow.mul hd_exp).const_mul C)
  have hxa : x ^ (-a) = x * x ^ (-a - 1) := by
    calc x ^ (-a) = x ^ (1 + (-a - 1)) := by congr 1; ring
      _ = x * x ^ (-a - 1) := by rw [Real.rpow_add hx 1 (-a - 1), Real.rpow_one]
  have hxb : x ^ (1 - a) / x ^ 2 = x ^ (-a - 1) := by
    rw [show (x ^ 2 : ℝ) = x ^ (2 : ℝ) by norm_num, ← Real.rpow_sub hx]; congr 1; ring
  rw [fpFlux_apply, hd.deriv, TauCeti.Probability.inverseGammaPDFReal_of_pos ha hr hx]
  have hs : C * (((1 - a) * x ^ (-a)) * Real.exp (-r / x) +
      x ^ (1 - a) * (Real.exp (-r / x) * (r / x ^ 2))) =
      ((1 - a) * x + r) * (C * x ^ (-a - 1) * Real.exp (-r / x)) := by
    rw [hxa, show x ^ (1 - a) * (Real.exp (-r / x) * (r / x ^ 2)) =
      r * (x ^ (1 - a) / x ^ 2) * Real.exp (-r / x) by ring, hxb]; ring
  dsimp [C] at hs ⊢; rw [hs, ha_eq, hr_eq]; field_simp [hσ]; ring

/-- Parameter positivity, unit mass, zero flux, and moment divergence for `p = 1` prey. -/
theorem fpFlux_malthusianInvGammaPreyEquil {α χ β σ₁ m₁ m₂ : ℝ}
    (hα : 0 < α) (hχ : -1 < χ) (hσ₁ : 0 < σ₁) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hdrift : 0 < (β + σ₁ / 2) * m₂ + α * χ) :
    let a₁ := malthusianInvGammaPreyShape α χ β σ₁ m₂
    let r₁ := malthusianInvGammaPreyScale α χ σ₁ m₁ m₂
    0 < a₁ ∧ 0 < r₁ ∧ posMass (malthusianInvGammaPreyEquil α χ β σ₁ m₁ m₂) = 1 ∧
      (∀ x > 0, fpFlux (σ₁ * m₂) 1 (β * m₂ + α * χ) (α * (χ + 1) * m₁)
        (malthusianInvGammaPreyEquil α χ β σ₁ m₁ m₂) x = 0) ∧
      ¬ ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n)
        (TauCeti.Probability.inverseGammaMeasure a₁ r₁) := by
  intro a₁ r₁; have hσm := mul_pos hσ₁ hm₂
  have ha₁ : 0 < a₁ := by dsimp [a₁]; rw [malthusianInvGammaPreyShape_apply]; positivity
  have hr₁ : 0 < r₁ := div_pos (mul_pos (mul_pos (by linarith) (by linarith)) hm₁) hσm
  refine ⟨ha₁, hr₁, malthusianInvGammaPreyEquil_def ▸ posMass_inverseGammaPDFReal ha₁ hr₁,
    fun x hx ↦ ?_, not_forall_integrable_pow_inverseGammaMeasure ha₁ hr₁⟩
  rw [malthusianInvGammaPreyEquil_def]; exact fpFlux_p_one_inverseGammaPDFReal hσm.ne' ha₁ hr₁
    (by rw [malthusianInvGammaPreyShape_apply]; field_simp [hσm.ne']; ring)
    (by rw [malthusianInvGammaPreyScale_apply]; ring) hx
/-- Parameter positivity, unit mass, zero flux, and moment divergence for `p = 1` predator. -/
theorem fpFlux_malthusianInvGammaPredatorEquil {ν θ γ μ σ₂ m₁ m₂ : ℝ}
    (hν : 0 < ν) (hθ : -1 < θ) (hγ : 0 < γ) (hσ₂ : 0 < σ₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hdrift : 0 < γ * (μ - (1 - σ₂ / (2 * γ)) * m₁) + ν * θ) :
    let a₂ := malthusianInvGammaPredatorShape ν θ γ μ σ₂ m₁
    let r₂ := malthusianInvGammaPredatorScale ν θ σ₂ m₁ m₂
    0 < a₂ ∧ 0 < r₂ ∧ posMass (malthusianInvGammaPredatorEquil ν θ γ μ σ₂ m₁ m₂) = 1 ∧
      (∀ y > 0, fpFlux (σ₂ * m₁) 1 (γ * (μ - m₁) + ν * θ) (ν * (θ + 1) * m₂)
        (malthusianInvGammaPredatorEquil ν θ γ μ σ₂ m₁ m₂) y = 0) ∧
      ¬ ∀ n : ℕ, Integrable (fun y : ℝ ↦ y ^ n)
        (TauCeti.Probability.inverseGammaMeasure a₂ r₂) := by
  intro a₂ r₂; have hσm := mul_pos hσ₂ hm₁
  have ha₂ : 0 < a₂ := by dsimp [a₂]; rw [malthusianInvGammaPredatorShape_apply]; positivity
  have hr₂ : 0 < r₂ := div_pos (mul_pos (mul_pos (by linarith) (by linarith)) hm₂) hσm
  refine ⟨ha₂, hr₂, malthusianInvGammaPredatorEquil_def ▸ posMass_inverseGammaPDFReal ha₂ hr₂,
    fun y hy ↦ ?_, not_forall_integrable_pow_inverseGammaMeasure ha₂ hr₂⟩
  rw [malthusianInvGammaPredatorEquil_def]; exact fpFlux_p_one_inverseGammaPDFReal hσm.ne' ha₂ hr₂
    (by rw [malthusianInvGammaPredatorShape_apply]; field_simp [hσm.ne', hγ.ne']; ring)
    (by rw [malthusianInvGammaPredatorScale_apply]; ring) hy

/-- Prey Gamma shape parameter at `p = 1 / 2`. -/
noncomputable def malthusianGammaPreyShape (α χ σ₁ m₁ m₂ : ℝ) : ℝ :=
  2 * α * (χ + 1) / σ₁ * (m₁ / m₂)
theorem malthusianGammaPreyShape_def :
    malthusianGammaPreyShape = fun α χ σ₁ m₁ m₂ ↦ 2 * α * (χ + 1) / σ₁ * (m₁ / m₂) := by rfl
@[simp, grind =] theorem malthusianGammaPreyShape_apply (α χ σ₁ m₁ m₂ : ℝ) :
    malthusianGammaPreyShape α χ σ₁ m₁ m₂ = 2 * α * (χ + 1) / σ₁ * (m₁ / m₂) := by rfl
/-- Prey Gamma rate parameter at `p = 1 / 2`. -/
noncomputable def malthusianGammaPreyRate (α χ β σ₁ m₂ : ℝ) : ℝ :=
  2 / (σ₁ * m₂) * (β * m₂ + α * χ)
theorem malthusianGammaPreyRate_def :
    malthusianGammaPreyRate = fun α χ β σ₁ m₂ ↦ 2 / (σ₁ * m₂) * (β * m₂ + α * χ) := by rfl
@[simp, grind =] theorem malthusianGammaPreyRate_apply (α χ β σ₁ m₂ : ℝ) :
    malthusianGammaPreyRate α χ β σ₁ m₂ = 2 / (σ₁ * m₂) * (β * m₂ + α * χ) := by rfl
/-- Predator Gamma shape parameter at `p = 1 / 2`. -/
noncomputable def malthusianGammaPredatorShape (ν θ σ₂ m₁ m₂ : ℝ) : ℝ :=
  2 * ν * (θ + 1) / σ₂ * (m₂ / m₁)
theorem malthusianGammaPredatorShape_def :
    malthusianGammaPredatorShape = fun ν θ σ₂ m₁ m₂ ↦ 2 * ν * (θ + 1) / σ₂ * (m₂ / m₁) := by rfl
@[simp, grind =] theorem malthusianGammaPredatorShape_apply (ν θ σ₂ m₁ m₂ : ℝ) :
    malthusianGammaPredatorShape ν θ σ₂ m₁ m₂ = 2 * ν * (θ + 1) / σ₂ * (m₂ / m₁) := by rfl
/-- Predator Gamma rate parameter at `p = 1 / 2`. -/
noncomputable def malthusianGammaPredatorRate (ν θ γ μ σ₂ m₁ : ℝ) : ℝ :=
  2 / (σ₂ * m₁) * (γ * (μ - m₁) + ν * θ)
theorem malthusianGammaPredatorRate_def : malthusianGammaPredatorRate =
    fun ν θ γ μ σ₂ m₁ ↦ 2 / (σ₂ * m₁) * (γ * (μ - m₁) + ν * θ) := by rfl
@[simp, grind =] theorem malthusianGammaPredatorRate_apply (ν θ γ μ σ₂ m₁ : ℝ) :
    malthusianGammaPredatorRate ν θ γ μ σ₂ m₁ = 2 / (σ₂ * m₁) * (γ * (μ - m₁) + ν * θ) := by rfl
/-- Local Gamma prey equilibrium density at `p = 1 / 2`. -/
noncomputable def malthusianGammaPreyEquil (α χ β σ₁ m₁ m₂ : ℝ) : ℝ → ℝ :=
  ProbabilityTheory.gammaPDFReal (malthusianGammaPreyShape α χ σ₁ m₁ m₂)
    (malthusianGammaPreyRate α χ β σ₁ m₂)
theorem malthusianGammaPreyEquil_def : malthusianGammaPreyEquil = fun α χ β σ₁ m₁ m₂ ↦
    ProbabilityTheory.gammaPDFReal (malthusianGammaPreyShape α χ σ₁ m₁ m₂)
      (malthusianGammaPreyRate α χ β σ₁ m₂) := by rfl
@[simp, grind =] theorem malthusianGammaPreyEquil_apply (α χ β σ₁ m₁ m₂ x : ℝ) :
    malthusianGammaPreyEquil α χ β σ₁ m₁ m₂ x = ProbabilityTheory.gammaPDFReal
      (malthusianGammaPreyShape α χ σ₁ m₁ m₂) (malthusianGammaPreyRate α χ β σ₁ m₂) x := by rfl
/-- Local Gamma predator equilibrium density at `p = 1 / 2`. -/
noncomputable def malthusianGammaPredatorEquil (ν θ γ μ σ₂ m₁ m₂ : ℝ) : ℝ → ℝ :=
  ProbabilityTheory.gammaPDFReal (malthusianGammaPredatorShape ν θ σ₂ m₁ m₂)
    (malthusianGammaPredatorRate ν θ γ μ σ₂ m₁)
theorem malthusianGammaPredatorEquil_def : malthusianGammaPredatorEquil =
    fun ν θ γ μ σ₂ m₁ m₂ ↦ ProbabilityTheory.gammaPDFReal
      (malthusianGammaPredatorShape ν θ σ₂ m₁ m₂)
      (malthusianGammaPredatorRate ν θ γ μ σ₂ m₁) := by rfl
@[simp, grind =] theorem malthusianGammaPredatorEquil_apply (ν θ γ μ σ₂ m₁ m₂ y : ℝ) :
    malthusianGammaPredatorEquil ν θ γ μ σ₂ m₁ m₂ y = ProbabilityTheory.gammaPDFReal
      (malthusianGammaPredatorShape ν θ σ₂ m₁ m₂)
      (malthusianGammaPredatorRate ν θ γ μ σ₂ m₁) y := by rfl

/-- Derivative identity `∂_x (x * gammaPDFReal a b x) = (a - b * x) * gammaPDFReal a b x` on
`(0, ∞)`. -/
theorem hasDerivAt_mul_gammaPDFReal {a b x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun u ↦ u * ProbabilityTheory.gammaPDFReal a b u)
      ((a - b * x) * ProbabilityTheory.gammaPDFReal a b x) x := by
  let C : ℝ := b ^ a / Real.Gamma a
  have heq : (fun u : ℝ ↦ u * ProbabilityTheory.gammaPDFReal a b u) =ᶠ[𝓝 x]
      fun u ↦ C * (u ^ a * Real.exp (-(b * u))) := by
    filter_upwards [Ioi_mem_nhds hx] with u (hu : 0 < u)
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg hu.le]
    have hp : u * u ^ (a - 1) = u ^ a := by
      calc u * u ^ (a - 1) = u ^ (1 : ℝ) * u ^ (a - 1) := by rw [Real.rpow_one]
        _ = u ^ a := by rw [← Real.rpow_add hu 1 (a - 1)]; congr 1; ring
    dsimp [C]; linear_combination C * Real.exp (-(b * u)) * hp
  have hd_exp : HasDerivAt (fun u : ℝ ↦ Real.exp (-(b * u))) (Real.exp (-(b * x)) * (-b)) x := by
    simpa [mul_one] using (((hasDerivAt_id x).const_mul b).neg).exp
  refine (heq.hasDerivAt_iff.mpr
    (((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).mul hd_exp).const_mul C)).congr_deriv ?_
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx.le]
  have hpow : x ^ a = x * x ^ (a - 1) := by
    calc x ^ a = x ^ (1 + (a - 1)) := by congr 1; ring
      _ = x * x ^ (a - 1) := by rw [Real.rpow_add hx 1 (a - 1), Real.rpow_one]
  dsimp [C]; rw [hpow]; ring

/-- Positivity of `p = 1 / 2` Gamma shape and rate parameters under admissible `χ` and `θ`. -/
theorem malthusianGamma_params_pos {α χ ν θ β γ μ σ₁ σ₂ c₁_lo c₁_hi c₂_lo m₁ m₂ : ℝ}
    (hα : 0 < α) (hν : 0 < ν) (hγ : 0 ≤ γ) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hc₁ : 0 < c₁_lo) (hm₁_lo : c₁_lo ≤ m₁) (hm₁_hi : m₁ ≤ c₁_hi)
    (hc₂ : 0 < c₂_lo) (hm₂_lo : c₂_lo ≤ m₂) (hβ : 0 ≤ β)
    (hχ : max (-1) (-(β / α) * c₂_lo) < χ) (hθ : max (-1) (-(γ / ν) * (μ - c₁_hi)) < θ) :
    0 < malthusianGammaPreyShape α χ σ₁ m₁ m₂ ∧ 0 < malthusianGammaPreyRate α χ β σ₁ m₂ ∧
    0 < malthusianGammaPredatorShape ν θ σ₂ m₁ m₂ ∧
    0 < malthusianGammaPredatorRate ν θ γ μ σ₂ m₁ := by
  have hm₁ := hc₁.trans_le hm₁_lo; have hm₂ := hc₂.trans_le hm₂_lo
  have hχ1 : 0 < χ + 1 := by linarith [lt_of_le_of_lt (le_max_left _ _) hχ]
  have hθ1 : 0 < θ + 1 := by linarith [lt_of_le_of_lt (le_max_left _ _) hθ]
  have hχ_drift : 0 < β * m₂ + α * χ := by
    have h := mul_lt_mul_of_pos_left (lt_of_le_of_lt (le_max_right _ _) hχ) hα
    rw [show α * (-(β / α) * c₂_lo) = -β * c₂_lo by field_simp [hα.ne']] at h; nlinarith
  have hθ_drift : 0 < γ * (μ - m₁) + ν * θ := by
    have h := mul_lt_mul_of_pos_left (lt_of_le_of_lt (le_max_right _ _) hθ) hν
    rw [show ν * (-(γ / ν) * (μ - c₁_hi)) = -γ * (μ - c₁_hi) by field_simp [hν.ne']] at h
    nlinarith
  rw [malthusianGammaPreyShape_apply, malthusianGammaPreyRate_apply,
    malthusianGammaPredatorShape_apply, malthusianGammaPredatorRate_apply]
  exact ⟨by positivity, by positivity, by positivity, by positivity⟩

private lemma fpFlux_p_half_gammaPDFReal {σCoeff driftLin driftConst a b x : ℝ}
    (ha_eq : σCoeff / 2 * a = driftConst) (hb_eq : σCoeff / 2 * b = driftLin) (hx : 0 < x) :
    fpFlux σCoeff (1 / 2) driftLin driftConst (ProbabilityTheory.gammaPDFReal a b) x = 0 := by
  have heq : (fun u : ℝ ↦ u ^ (2 * (1 / 2 : ℝ)) * ProbabilityTheory.gammaPDFReal a b u) =ᶠ[𝓝 x]
      fun u ↦ u * ProbabilityTheory.gammaPDFReal a b u := by
    filter_upwards [Ioi_mem_nhds hx] with u _; rw [rpow_two_mul_half]
  rw [fpFlux_apply, (heq.hasDerivAt_iff.mpr (hasDerivAt_mul_gammaPDFReal hx)).deriv,
    ← ha_eq, ← hb_eq]; ring

/-- Normalization, unit mass, and zero flux on `(0, ∞)` for `malthusianGammaPreyEquil`. -/
theorem fpFlux_malthusianGammaPreyEquil {α χ β σ₁ m₁ m₂ : ℝ}
    (hα : 0 < α) (hχ : -1 < χ) (hσ₁ : 0 < σ₁) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hdrift : 0 < β * m₂ + α * χ) :
    let a₁ := malthusianGammaPreyShape α χ σ₁ m₁ m₂; let b₁ := malthusianGammaPreyRate α χ β σ₁ m₂
    posMass (malthusianGammaPreyEquil α χ β σ₁ m₁ m₂) = 1 ∧
    (∀ x > 0, malthusianGammaPreyEquil α χ β σ₁ m₁ m₂ x =
      (b₁ ^ a₁ / Real.Gamma a₁) * x ^ (a₁ - 1) * Real.exp (-(b₁ * x))) ∧
    (∀ x > 0, fpFlux (σ₁ * m₂) (1 / 2) (β * m₂ + α * χ) (α * (χ + 1) * m₁)
      (malthusianGammaPreyEquil α χ β σ₁ m₁ m₂) x = 0) := by
  intro a₁ b₁; have hχ1 : 0 < χ + 1 := by linarith
  have ha₁ : 0 < a₁ := by dsimp [a₁]; rw [malthusianGammaPreyShape_apply]; positivity
  have hb₁ : 0 < b₁ := by dsimp [b₁]; rw [malthusianGammaPreyRate_apply]; positivity
  refine ⟨malthusianGammaPreyEquil_def ▸ posMass_gammaPDFReal ha₁ hb₁,
    fun x hx ↦ TauCeti.Probability.gammaPDFReal_of_nonneg hx.le, fun x hx ↦ ?_⟩
  rw [malthusianGammaPreyEquil_def]; exact fpFlux_p_half_gammaPDFReal
    (by rw [malthusianGammaPreyShape_apply]; field_simp [hσ₁.ne', hm₂.ne'])
    (by rw [malthusianGammaPreyRate_apply]; field_simp [hσ₁.ne', hm₂.ne']) hx
/-- Normalization, unit mass, and zero flux on `(0, ∞)` for `malthusianGammaPredatorEquil`. -/
theorem fpFlux_malthusianGammaPredatorEquil {ν θ γ μ σ₂ m₁ m₂ : ℝ}
    (hν : 0 < ν) (hθ : -1 < θ) (hσ₂ : 0 < σ₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hdrift : 0 < γ * (μ - m₁) + ν * θ) :
    let a₂ := malthusianGammaPredatorShape ν θ σ₂ m₁ m₂
    let b₂ := malthusianGammaPredatorRate ν θ γ μ σ₂ m₁
    posMass (malthusianGammaPredatorEquil ν θ γ μ σ₂ m₁ m₂) = 1 ∧
    (∀ y > 0, malthusianGammaPredatorEquil ν θ γ μ σ₂ m₁ m₂ y =
      (b₂ ^ a₂ / Real.Gamma a₂) * y ^ (a₂ - 1) * Real.exp (-(b₂ * y))) ∧
    (∀ y > 0, fpFlux (σ₂ * m₁) (1 / 2) (γ * (μ - m₁) + ν * θ) (ν * (θ + 1) * m₂)
      (malthusianGammaPredatorEquil ν θ γ μ σ₂ m₁ m₂) y = 0) := by
  intro a₂ b₂; have hθ1 : 0 < θ + 1 := by linarith
  have ha₂ : 0 < a₂ := by dsimp [a₂]; rw [malthusianGammaPredatorShape_apply]; positivity
  have hb₂ : 0 < b₂ := by dsimp [b₂]; rw [malthusianGammaPredatorRate_apply]; positivity
  refine ⟨malthusianGammaPredatorEquil_def ▸ posMass_gammaPDFReal ha₂ hb₂,
    fun y hy ↦ TauCeti.Probability.gammaPDFReal_of_nonneg hy.le, fun y hy ↦ ?_⟩
  rw [malthusianGammaPredatorEquil_def]; exact fpFlux_p_half_gammaPDFReal
    (by rw [malthusianGammaPredatorShape_apply]; field_simp [hσ₂.ne', hm₁.ne'])
    (by rw [malthusianGammaPredatorRate_apply]; field_simp [hσ₂.ne', hm₁.ne']) hy

private lemma eq_of_fpFlux_eq_zero_general {p σCoeff driftLin driftConst : ℝ} {g f : ℝ → ℝ}
    (hσ : 0 < σCoeff)
    (hg_pos : ∀ x > 0, 0 < g x)
    (hg_diff : DifferentiableOn ℝ (fun u ↦ u ^ (2 * p) * g u) (Ioi 0))
    (hmg : posMass g = 1)
    (hg_flux : ∀ x > 0, fpFlux σCoeff p driftLin driftConst g x = 0)
    (hf_diff : DifferentiableOn ℝ (fun u ↦ u ^ (2 * p) * f u) (Ioi 0))
    (hmf : posMass f = 1)
    (hf_flux : ∀ x > 0, fpFlux σCoeff p driftLin driftConst f x = 0) :
    ∀ x > 0, f x = g x := by
  let F : ℝ → ℝ := fun u ↦ u ^ (2 * p) * f u
  let G : ℝ → ℝ := fun u ↦ u ^ (2 * p) * g u
  have hsol_deriv : ∀ {h : ℝ → ℝ}, DifferentiableOn ℝ (fun u ↦ u ^ (2 * p) * h u) (Ioi 0) →
      (∀ x > 0, fpFlux σCoeff p driftLin driftConst h x = 0) →
      ∀ x ∈ Ioi (0 : ℝ),
        HasDerivAt (fun u ↦ u ^ (2 * p) * h u)
          (-(2 * (driftLin * x - driftConst) / (σCoeff * x ^ (2 * p))) *
            (x ^ (2 * p) * h x)) x := by
    intro h hdiff hfl x hx
    have hx' : 0 < x := hx
    have hxpow : 0 < x ^ (2 * p) := Real.rpow_pos_of_pos hx' _
    have hdx : DifferentiableAt ℝ (fun u ↦ u ^ (2 * p) * h u) x :=
      hdiff.differentiableAt (Ioi_mem_nhds hx')
    have hflx := hfl x hx'
    rw [fpFlux_apply] at hflx
    have hd_eq : deriv (fun u ↦ u ^ (2 * p) * h u) x =
        -(2 * (driftLin * x - driftConst) / (σCoeff * x ^ (2 * p))) * (x ^ (2 * p) * h x) := by
      field_simp [hσ.ne', hxpow.ne']
      linear_combination 2 * hflx
    exact hd_eq ▸ hdx.hasDerivAt
  have hF_deriv := hsol_deriv hf_diff hf_flux
  have hG_deriv := hsol_deriv hg_diff hg_flux
  have hGx : ∀ x ∈ Ioi (0 : ℝ), 0 < G x := fun x hx ↦
    mul_pos (Real.rpow_pos_of_pos hx _) (hg_pos x hx)
  have hQ_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun u ↦ F u / G u) 0 x := fun x hx ↦
    ((hF_deriv x hx).div (hG_deriv x hx) (hGx x hx).ne').congr_deriv (by ring)
  have hQ_diff : DifferentiableOn ℝ (fun u ↦ F u / G u) (Ioi 0) :=
    fun x hx ↦ (hQ_deriv x hx).differentiableAt.differentiableWithinAt
  have hQ_eq0 : EqOn (deriv (fun u ↦ F u / G u)) 0 (Ioi 0) :=
    fun x hx ↦ (hQ_deriv x hx).deriv
  obtain ⟨c, hc⟩ := IsOpen.exists_is_const_of_deriv_eq_zero isOpen_Ioi isPreconnected_Ioi
    hQ_diff hQ_eq0
  have hf_eq : ∀ x ∈ Ioi (0 : ℝ), f x = c * g x := fun x hx ↦ by
    have hFG : F x / G x = c := hc x hx
    have hF_eq : F x = c * G x := (div_eq_iff (hGx x hx).ne').mp hFG
    dsimp only [F, G] at hF_eq
    exact mul_left_cancel₀ (Real.rpow_pos_of_pos hx _).ne' (by linarith)
  have hc_eq : c = 1 := by
    have hmf' : 1 = ∫ x in Ioi (0 : ℝ), f x := by
      rw [← integral_Ici_eq_integral_Ioi, ← posMass_apply, hmf]
    have hmg' : ∫ x in Ioi (0 : ℝ), g x = 1 := by
      rw [← integral_Ici_eq_integral_Ioi, ← posMass_apply, hmg]
    have hint : ∫ x in Ioi (0 : ℝ), f x = c * ∫ x in Ioi (0 : ℝ), g x := by
      rw [setIntegral_congr_fun measurableSet_Ioi (g := fun x ↦ c * g x) hf_eq,
        integral_const_mul]
    rw [← hmf', hmg', mul_one] at hint; exact hint.symm
  intro x hx
  rw [hf_eq x hx, hc_eq, one_mul]

private lemma differentiableOn_p_one_inverseGammaPDFReal {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    DifferentiableOn ℝ (fun u ↦ u ^ (2 * (1 : ℝ)) *
      TauCeti.Probability.inverseGammaPDFReal a r u) (Ioi 0) := by
  intro x (hx : 0 < x)
  let C : ℝ := r ^ a / Real.Gamma a
  have heq : (fun u : ℝ ↦ u ^ (2 * (1 : ℝ)) *
      TauCeti.Probability.inverseGammaPDFReal a r u) =ᶠ[𝓝 x]
      fun u ↦ C * (u ^ (1 - a) * Real.exp (-r / u)) := by
    filter_upwards [Ioi_mem_nhds hx] with u (hu : 0 < u)
    rw [TauCeti.Probability.inverseGammaPDFReal_of_pos ha hr hu]
    have hp : u ^ (2 * (1 : ℝ)) * u ^ (-a - 1) = u ^ (1 - a) := by
      rw [← Real.rpow_add hu]; congr 1; ring
    dsimp [C]; linear_combination C * Real.exp (-r / u) * hp
  have hd_pow : HasDerivAt (fun u : ℝ ↦ u ^ (1 - a)) ((1 - a) * x ^ (-a)) x := by
    simpa [show (1 - a - 1 : ℝ) = -a by ring] using
      Real.hasDerivAt_rpow_const (p := 1 - a) (Or.inl hx.ne')
  have hd_exp : HasDerivAt (fun u : ℝ ↦ Real.exp (-r / u)) (Real.exp (-r / x) * (r / x ^ 2)) x :=
    (by simpa [div_eq_mul_inv, neg_mul] using ((hasDerivAt_inv hx.ne').const_mul (-r)) :
      HasDerivAt (fun u ↦ -r / u) (r / x ^ 2) x).exp
  exact (heq.hasDerivAt_iff.mpr ((hd_pow.mul hd_exp).const_mul C)).differentiableAt
    |>.differentiableWithinAt

private lemma inverseGammaPDFReal_pos_of_pos {a r x : ℝ} (ha : 0 < a) (hr : 0 < r) (hx : 0 < x) :
    0 < TauCeti.Probability.inverseGammaPDFReal a r x := by
  rw [TauCeti.Probability.inverseGammaPDFReal_of_pos ha hr hx]
  exact mul_pos (mul_pos (div_pos (Real.rpow_pos_of_pos hr a) (Real.Gamma_pos_of_pos ha))
    (Real.rpow_pos_of_pos hx _)) (Real.exp_pos _)

private lemma differentiableOn_p_half_gammaPDFReal {a b : ℝ} :
    DifferentiableOn ℝ (fun u ↦ u ^ (2 * (1 / 2 : ℝ)) *
      ProbabilityTheory.gammaPDFReal a b u) (Ioi 0) := by
  intro x (hx : 0 < x)
  have heq : (fun u : ℝ ↦ u ^ (2 * (1 / 2 : ℝ)) * ProbabilityTheory.gammaPDFReal a b u) =ᶠ[𝓝 x]
      fun u ↦ u * ProbabilityTheory.gammaPDFReal a b u := by
    filter_upwards [Ioi_mem_nhds hx] with u _; rw [rpow_two_mul_half]
  exact (heq.hasDerivAt_iff.mpr (hasDerivAt_mul_gammaPDFReal hx)).differentiableAt
    |>.differentiableWithinAt

/-- Uniqueness of the `p = 1` Malthusian inverse-Gamma prey quasi-equilibrium on `(0, ∞)` among
unit-mass densities satisfying `fpFlux = 0` on `(0, ∞)`. -/
theorem eq_malthusianInvGammaPreyEquil_of_fpFlux_eq_zero {α χ β σ₁ m₁ m₂ : ℝ} {f₁ : ℝ → ℝ}
    (hα : 0 < α) (hχ : -1 < χ) (hσ₁ : 0 < σ₁) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hdrift : 0 < (β + σ₁ / 2) * m₂ + α * χ)
    (hf₁_diff : DifferentiableOn ℝ (fun u ↦ u ^ (2 * (1 : ℝ)) * f₁ u) (Ioi 0))
    (hmass : posMass f₁ = 1)
    (hflux : ∀ x > 0, fpFlux (σ₁ * m₂) 1 (β * m₂ + α * χ) (α * (χ + 1) * m₁) f₁ x = 0) :
    ∀ x > 0, f₁ x = malthusianInvGammaPreyEquil α χ β σ₁ m₁ m₂ x := by
  have hfp := fpFlux_malthusianInvGammaPreyEquil hα hχ hσ₁ hm₁ hm₂ hdrift
  refine eq_of_fpFlux_eq_zero_general (mul_pos hσ₁ hm₂)
    (fun x hx ↦ inverseGammaPDFReal_pos_of_pos hfp.1 hfp.2.1 hx)
    (differentiableOn_p_one_inverseGammaPDFReal hfp.1 hfp.2.1) hfp.2.2.1 hfp.2.2.2.1
    hf₁_diff hmass hflux

/-- Uniqueness of the `p = 1` Malthusian inverse-Gamma predator quasi-equilibrium on `(0, ∞)`
among unit-mass densities satisfying `fpFlux = 0` on `(0, ∞)`. -/
theorem eq_malthusianInvGammaPredatorEquil_of_fpFlux_eq_zero {ν θ γ μ σ₂ m₁ m₂ : ℝ}
    {f₂ : ℝ → ℝ} (hν : 0 < ν) (hθ : -1 < θ) (hγ : 0 < γ) (hσ₂ : 0 < σ₂)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hdrift : 0 < γ * (μ - (1 - σ₂ / (2 * γ)) * m₁) + ν * θ)
    (hf₂_diff : DifferentiableOn ℝ (fun u ↦ u ^ (2 * (1 : ℝ)) * f₂ u) (Ioi 0))
    (hmass : posMass f₂ = 1)
    (hflux : ∀ y > 0, fpFlux (σ₂ * m₁) 1 (γ * (μ - m₁) + ν * θ) (ν * (θ + 1) * m₂) f₂ y = 0) :
    ∀ y > 0, f₂ y = malthusianInvGammaPredatorEquil ν θ γ μ σ₂ m₁ m₂ y := by
  have hfp := fpFlux_malthusianInvGammaPredatorEquil hν hθ hγ hσ₂ hm₁ hm₂ hdrift
  refine eq_of_fpFlux_eq_zero_general (mul_pos hσ₂ hm₁)
    (fun y hy ↦ inverseGammaPDFReal_pos_of_pos hfp.1 hfp.2.1 hy)
    (differentiableOn_p_one_inverseGammaPDFReal hfp.1 hfp.2.1) hfp.2.2.1 hfp.2.2.2.1
    hf₂_diff hmass hflux

/-- Uniqueness of the `p = 1 / 2` Malthusian Gamma prey quasi-equilibrium on `(0, ∞)` among
unit-mass densities satisfying `fpFlux = 0` on `(0, ∞)`. -/
theorem eq_malthusianGammaPreyEquil_of_fpFlux_eq_zero {α χ β σ₁ m₁ m₂ : ℝ} {f₁ : ℝ → ℝ}
    (hα : 0 < α) (hχ : -1 < χ) (hσ₁ : 0 < σ₁) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hdrift : 0 < β * m₂ + α * χ)
    (hf₁_diff : DifferentiableOn ℝ (fun u ↦ u ^ (2 * (1 / 2 : ℝ)) * f₁ u) (Ioi 0))
    (hmass : posMass f₁ = 1)
    (hflux : ∀ x > 0, fpFlux (σ₁ * m₂) (1 / 2) (β * m₂ + α * χ) (α * (χ + 1) * m₁) f₁ x = 0) :
    ∀ x > 0, f₁ x = malthusianGammaPreyEquil α χ β σ₁ m₁ m₂ x := by
  have hχ1 : 0 < χ + 1 := by linarith
  have ha₁ : 0 < malthusianGammaPreyShape α χ σ₁ m₁ m₂ := by
    rw [malthusianGammaPreyShape_apply]; positivity
  have hb₁ : 0 < malthusianGammaPreyRate α χ β σ₁ m₂ := by
    rw [malthusianGammaPreyRate_apply]; positivity
  have hfp := fpFlux_malthusianGammaPreyEquil hα hχ hσ₁ hm₁ hm₂ hdrift
  refine eq_of_fpFlux_eq_zero_general (mul_pos hσ₁ hm₂)
    (fun _ hx ↦ ProbabilityTheory.gammaPDFReal_pos ha₁ hb₁ hx)
    differentiableOn_p_half_gammaPDFReal hfp.1 hfp.2.2 hf₁_diff hmass hflux

/-- Uniqueness of the `p = 1 / 2` Malthusian Gamma predator quasi-equilibrium on `(0, ∞)` among
unit-mass densities satisfying `fpFlux = 0` on `(0, ∞)`. -/
theorem eq_malthusianGammaPredatorEquil_of_fpFlux_eq_zero {ν θ γ μ σ₂ m₁ m₂ : ℝ} {f₂ : ℝ → ℝ}
    (hν : 0 < ν) (hθ : -1 < θ) (hσ₂ : 0 < σ₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hdrift : 0 < γ * (μ - m₁) + ν * θ)
    (hf₂_diff : DifferentiableOn ℝ (fun u ↦ u ^ (2 * (1 / 2 : ℝ)) * f₂ u) (Ioi 0))
    (hmass : posMass f₂ = 1)
    (hflux : ∀ y > 0, fpFlux (σ₂ * m₁) (1 / 2) (γ * (μ - m₁) + ν * θ)
      (ν * (θ + 1) * m₂) f₂ y = 0) :
    ∀ y > 0, f₂ y = malthusianGammaPredatorEquil ν θ γ μ σ₂ m₁ m₂ y := by
  have hθ1 : 0 < θ + 1 := by linarith
  have ha₂ : 0 < malthusianGammaPredatorShape ν θ σ₂ m₁ m₂ := by
    rw [malthusianGammaPredatorShape_apply]; positivity
  have hb₂ : 0 < malthusianGammaPredatorRate ν θ γ μ σ₂ m₁ := by
    rw [malthusianGammaPredatorRate_apply]; positivity
  have hfp := fpFlux_malthusianGammaPredatorEquil hν hθ hσ₂ hm₁ hm₂ hdrift
  refine eq_of_fpFlux_eq_zero_general (mul_pos hσ₂ hm₁)
    (fun _ hy ↦ ProbabilityTheory.gammaPDFReal_pos ha₂ hb₂ hy)
    differentiableOn_p_half_gammaPDFReal hfp.1 hfp.2.2 hf₂_diff hmass hflux

/-! ### Section 3.4: Duhamel Variance Representation, Integrating-Factor Bounds, and Errata -/

/-- Continuity of the `p = 1 / 2` variance damping and forcing coefficients on `[0, ∞)`. -/
theorem malthusianCoeff_contOn {α χ ν θ β γ μ σ₁ σ₂ : ℝ} {m₁ m₂ : ℝ → ℝ}
    (hm₁ : ContinuousOn m₁ (Ici 0)) (hm₂ : ContinuousOn m₂ (Ici 0)) :
    ContinuousOn (fun s ↦ 2 * (β * m₂ s + α * χ)) (Ici 0) ∧
    ContinuousOn (fun s ↦ σ₁ * m₁ s * m₂ s) (Ici 0) ∧
    ContinuousOn (fun s ↦ 2 * (γ * (μ - m₁ s) + ν * θ)) (Ici 0) ∧
    ContinuousOn (fun s ↦ σ₂ * m₁ s * m₂ s) (Ici 0) :=
  ⟨continuousOn_const.mul ((continuousOn_const.mul hm₂).add continuousOn_const),
    (continuousOn_const.mul hm₁).mul hm₂, continuousOn_const.mul
      ((continuousOn_const.mul (continuousOn_const.sub hm₁)).add continuousOn_const),
    (continuousOn_const.mul hm₁).mul hm₂⟩

/-- Duhamel variation-of-constants representation on `[0, ∞)` for `(v₁, v₂)` at `p = 1 / 2`. -/
theorem malthusianVariance_duhamel_eq {α χ ν θ β γ μ σ₁ σ₂ : ℝ} {m₁ m₂ v₁ v₂ : ℝ → ℝ}
    (hm₁ : ContinuousOn m₁ (Ici 0)) (hm₂ : ContinuousOn m₂ (Ici 0))
    (hv₁ : ODE.IsScalarLinearForcedSol (fun t ↦ 2 * (β * m₂ t + α * χ))
      (fun t ↦ σ₁ * m₁ t * m₂ t) v₁)
    (hv₂ : ODE.IsScalarLinearForcedSol (fun t ↦ 2 * (γ * (μ - m₁ t) + ν * θ))
      (fun t ↦ σ₂ * m₁ t * m₂ t) v₂) {t : ℝ} (ht : 0 ≤ t) :
    v₁ t = v₁ 0 * Real.exp (-∫ s in (0 : ℝ)..t, 2 * (β * m₂ s + α * χ)) +
      ∫ s in (0 : ℝ)..t, (σ₁ * m₁ s * m₂ s) * Real.exp (-∫ u in s..t, 2 * (β * m₂ u + α * χ)) ∧
    v₂ t = v₂ 0 * Real.exp (-∫ s in (0 : ℝ)..t, 2 * (γ * (μ - m₁ s) + ν * θ)) +
      ∫ s in (0 : ℝ)..t, (σ₂ * m₁ s * m₂ s) *
        Real.exp (-∫ u in s..t, 2 * (γ * (μ - m₁ u) + ν * θ)) := by
  obtain ⟨ha1, hb1, ha2, hb2⟩ := malthusianCoeff_contOn hm₁ hm₂
  rw [ODE.eq_scalarLinearForcedSol ha1 hb1 hv₁ t ht,
    ODE.eq_scalarLinearForcedSol ha2 hb2 hv₂ t ht,
    ODE.scalarLinearForcedSol_apply, ODE.scalarLinearForcedSol_apply]; exact ⟨rfl, rfl⟩

/-- Pointwise exponential-interpolation and uniform `L^∞` bounds on `(v₁, v₂)` under damping. -/
theorem malthusianVariance_bounds_of_damping
    {α χ ν θ β γ μ σ₁ σ₂ c₁_lo c₁_hi c₂_lo c₂_hi ζ₁ ζ₂ : ℝ} {m₁ m₂ v₁ v₂ : ℝ → ℝ}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂)
    (hm₁_cont : ContinuousOn m₁ (Ici 0)) (hm₂_cont : ContinuousOn m₂ (Ici 0))
    (hc₁ : 0 ≤ c₁_lo) (hc₂ : 0 ≤ c₂_lo)
    (hm_bd : ∀ t ≥ 0, c₁_lo ≤ m₁ t ∧ m₁ t ≤ c₁_hi ∧ c₂_lo ≤ m₂ t ∧ m₂ t ≤ c₂_hi)
    (hζ₁ : 0 < ζ₁) (hdamp₁ : ζ₁ ≤ β * c₂_lo + α * χ)
    (hζ₂ : 0 < ζ₂) (hdamp₂ : ζ₂ ≤ γ * (μ - c₁_hi) + ν * θ) (hv₁0 : 0 ≤ v₁ 0) (hv₂0 : 0 ≤ v₂ 0)
    (hv₁ : ODE.IsScalarLinearForcedSol (fun t ↦ 2 * (β * m₂ t + α * χ))
      (fun t ↦ σ₁ * m₁ t * m₂ t) v₁)
    (hv₂ : ODE.IsScalarLinearForcedSol (fun t ↦ 2 * (γ * (μ - m₁ t) + ν * θ))
      (fun t ↦ σ₂ * m₁ t * m₂ t) v₂) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ v₁ t ∧ v₁ t ≤ v₁ 0 * Real.exp (-2 * ζ₁ * t) +
      (σ₁ / (2 * ζ₁)) * c₁_hi * c₂_hi * (1 - Real.exp (-2 * ζ₁ * t)) ∧
    v₁ t ≤ max (v₁ 0) ((σ₁ / (2 * ζ₁)) * c₁_hi * c₂_hi) ∧ 0 ≤ v₂ t ∧
    v₂ t ≤ v₂ 0 * Real.exp (-2 * ζ₂ * t) +
      (σ₂ / (2 * ζ₂)) * c₁_hi * c₂_hi * (1 - Real.exp (-2 * ζ₂ * t)) ∧
    v₂ t ≤ max (v₂ 0) ((σ₂ / (2 * ζ₂)) * c₁_hi * c₂_hi) := by
  obtain ⟨ha1, hb1, ha2, hb2⟩ := malthusianCoeff_contOn hm₁_cont hm₂_cont
  have ha1_lo : ∀ s, 0 ≤ s → 2 * ζ₁ ≤ 2 * (β * m₂ s + α * χ) := fun s hs ↦ by
    nlinarith [(hm_bd s hs).2.2.1]
  have ha2_lo : ∀ s, 0 ≤ s → 2 * ζ₂ ≤ 2 * (γ * (μ - m₁ s) + ν * θ) := fun s hs ↦ by
    nlinarith [(hm_bd s hs).2.1]
  have hprod : ∀ {σ : ℝ}, 0 ≤ σ → ∀ s, 0 ≤ s →
      0 ≤ σ * m₁ s * m₂ s ∧ σ * m₁ s * m₂ s ≤ σ * c₁_hi * c₂_hi := fun hσ s hs ↦ by
    have ⟨h1l, h1u, h2l, h2u⟩ := hm_bd s hs
    have hm10 := hc₁.trans h1l; have hm20 := hc₂.trans h2l
    exact ⟨mul_nonneg (mul_nonneg hσ hm10) hm20,
      mul_le_mul (mul_le_mul_of_nonneg_left h1u hσ) h2u hm20 (mul_nonneg hσ (hm10.trans h1u))⟩
  have h2ζ₁ : 0 < 2 * ζ₁ := by linarith
  have h2ζ₂ : 0 < 2 * ζ₂ := by linarith
  exact ⟨ODE.nonneg_of_isScalarLinearForcedSol ha1 hb1 hv₁ hv₁0 (fun s hs ↦ (hprod hσ₁ s hs).1)
      t ht,
    (ODE.le_of_damping_lower_bound ha1 hb1 hv₁ h2ζ₁ ha1_lo hv₁0 (hprod hσ₁) t ht).trans_eq
      (by rw [show -(2 * ζ₁) * t = -2 * ζ₁ * t by ring]; ring),
    (ODE.le_max_of_damping_lower_bound ha1 hb1 hv₁ h2ζ₁ ha1_lo hv₁0 (hprod hσ₁) t ht).trans_eq
      (by congr 1; ring),
    ODE.nonneg_of_isScalarLinearForcedSol ha2 hb2 hv₂ hv₂0 (fun s hs ↦ (hprod hσ₂ s hs).1) t ht,
    (ODE.le_of_damping_lower_bound ha2 hb2 hv₂ h2ζ₂ ha2_lo hv₂0 (hprod hσ₂) t ht).trans_eq
      (by rw [show -(2 * ζ₂) * t = -2 * ζ₂ * t by ring]; ring),
    (ODE.le_max_of_damping_lower_bound ha2 hb2 hv₂ h2ζ₂ ha2_lo hv₂0 (hprod hσ₂) t ht).trans_eq
      (by congr 1; ring)⟩

private lemma malthusianLVFactor_aux {α β γ μ ν : ℝ} {m₁ m₂ : ℝ → ℝ}
    (hsol : ODE.IsLotkaVolterraSol α β (γ * μ - ν) γ m₁ m₂) :
    ContinuousOn (fun s ↦ β * m₂ s - α) (Ici 0) ∧
    ContinuousOn (fun s ↦ γ * (μ - m₁ s) - ν) (Ici 0) ∧
    (∀ s : ℝ, 0 ≤ s → HasDerivWithinAt m₁ (-(β * m₂ s - α) * m₁ s) (Ici 0) s) ∧
    (∀ s : ℝ, 0 ≤ s → HasDerivWithinAt m₂ (-(γ * (μ - m₁ s) - ν) * m₂ s) (Ici 0) s) :=
  ⟨(continuousOn_const.mul hsol.continuousOn_snd).sub continuousOn_const,
    (continuousOn_const.mul (continuousOn_const.sub hsol.continuousOn_fst)).sub
      continuousOn_const,
    fun s hs ↦ (hsol.hasDerivAt_fst hs).hasDerivWithinAt.congr_deriv (by ring),
    fun s hs ↦ (hsol.hasDerivAt_snd hs).hasDerivWithinAt.congr_deriv (by ring)⟩

/-- Multiplicative integrating-factor representations for `v₁(t)` and `v₂(t)` along `(m₁, m₂)`. -/
theorem malthusianVariance_remark2_eq {α χ ν θ β γ μ σ₁ σ₂ : ℝ} {m₁ m₂ v₁ v₂ : ℝ → ℝ}
    (hsol : ODE.IsLotkaVolterraSol α β (γ * μ - ν) γ m₁ m₂)
    (hm₁0 : 0 < m₁ 0) (hm₂0 : 0 < m₂ 0)
    (hv₁ : ODE.IsScalarLinearForcedSol (fun t ↦ 2 * (β * m₂ t + α * χ))
      (fun t ↦ σ₁ * m₁ t * m₂ t) v₁)
    (hv₂ : ODE.IsScalarLinearForcedSol (fun t ↦ 2 * (γ * (μ - m₁ t) + ν * θ))
      (fun t ↦ σ₂ * m₁ t * m₂ t) v₂) {t : ℝ} (ht : 0 ≤ t) :
    v₁ t = (v₁ 0 / m₁ 0 ^ 2) * m₁ t ^ 2 * Real.exp (-2 * α * (χ + 1) * t) +
      σ₁ * m₁ t ^ 2 * Real.exp (-2 * α * (χ + 1) * t) *
        ∫ s in (0 : ℝ)..t, (m₂ s / m₁ s) * Real.exp (2 * α * (χ + 1) * s) ∧
    v₂ t = (v₂ 0 / m₂ 0 ^ 2) * m₂ t ^ 2 * Real.exp (-2 * ν * (θ + 1) * t) +
      σ₂ * m₂ t ^ 2 * Real.exp (-2 * ν * (θ + 1) * t) *
        ∫ s in (0 : ℝ)..t, (m₁ s / m₂ s) * Real.exp (2 * ν * (θ + 1) * s) := by
  have hpos := ODE.pos_of_isLotkaVolterraSol hsol hm₁0 hm₂0
  obtain ⟨ha1, hb1, ha2, hb2⟩ := malthusianCoeff_contOn hsol.continuousOn_fst hsol.continuousOn_snd
  obtain ⟨hg1, hg2, hp1, hp2⟩ := malthusianLVFactor_aux hsol
  refine ⟨?_, ?_⟩
  · rw [ODE.eq_scalarLinearForcedSol ha1 hb1 hv₁ t ht,
      ODE.scalarLinearForcedSol_eq_factor (c := 2 * α * (χ + 1)) hg1 hp1 hm₁0 (fun _ _ ↦ by ring)
        t ht]
    have hc : (∫ s in (0 : ℝ)..t,
          ((σ₁ * m₁ s * m₂ s) / m₁ s ^ 2) * Real.exp (2 * α * (χ + 1) * s)) =
        σ₁ * ∫ s in (0 : ℝ)..t, (m₂ s / m₁ s) * Real.exp (2 * α * (χ + 1) * s) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht] at hs; field_simp [((hpos s hs.1).1).ne']
    rw [hc, show -(2 * α * (χ + 1)) * t = -2 * α * (χ + 1) * t by ring]; ring
  · rw [ODE.eq_scalarLinearForcedSol ha2 hb2 hv₂ t ht,
      ODE.scalarLinearForcedSol_eq_factor (c := 2 * ν * (θ + 1)) hg2 hp2 hm₂0 (fun _ _ ↦ by ring)
        t ht]
    have hc : (∫ s in (0 : ℝ)..t,
          ((σ₂ * m₁ s * m₂ s) / m₂ s ^ 2) * Real.exp (2 * ν * (θ + 1) * s)) =
        σ₂ * ∫ s in (0 : ℝ)..t, (m₁ s / m₂ s) * Real.exp (2 * ν * (θ + 1) * s) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht] at hs; field_simp [((hpos s hs.1).2).ne']
    rw [hc, show -(2 * ν * (θ + 1)) * t = -2 * ν * (θ + 1) * t by ring]; ring

/-- Global-in-time integrating-factor variance bounds valid for all `χ > -1` and `θ > -1`. -/
theorem malthusianVariance_remark2_bounds {α χ ν θ β γ μ σ₁ σ₂ c₁_lo c₁_hi c₂_lo c₂_hi : ℝ}
    {m₁ m₂ v₁ v₂ : ℝ → ℝ} (hα : 0 < α) (hν : 0 < ν) (hχ : -1 < χ) (hθ : -1 < θ)
    (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂) (hsol : ODE.IsLotkaVolterraSol α β (γ * μ - ν) γ m₁ m₂)
    (hc₁ : 0 < c₁_lo) (hc₂ : 0 < c₂_lo)
    (hm_bd : ∀ t ≥ 0, c₁_lo ≤ m₁ t ∧ m₁ t ≤ c₁_hi ∧ c₂_lo ≤ m₂ t ∧ m₂ t ≤ c₂_hi)
    (hv₁0 : 0 ≤ v₁ 0) (hv₂0 : 0 ≤ v₂ 0)
    (hv₁ : ODE.IsScalarLinearForcedSol (fun t ↦ 2 * (β * m₂ t + α * χ))
      (fun t ↦ σ₁ * m₁ t * m₂ t) v₁)
    (hv₂ : ODE.IsScalarLinearForcedSol (fun t ↦ 2 * (γ * (μ - m₁ t) + ν * θ))
      (fun t ↦ σ₂ * m₁ t * m₂ t) v₂) {t : ℝ} (ht : 0 ≤ t) :
    v₁ t ≤ (v₁ 0 / m₁ 0 ^ 2) * c₁_hi ^ 2 * Real.exp (-2 * α * (χ + 1) * t) +
      (σ₁ / (2 * α * (χ + 1))) * (c₂_hi / c₁_lo) * c₁_hi ^ 2 *
        (1 - Real.exp (-2 * α * (χ + 1) * t)) ∧
    v₂ t ≤ (v₂ 0 / m₂ 0 ^ 2) * c₂_hi ^ 2 * Real.exp (-2 * ν * (θ + 1) * t) +
      (σ₂ / (2 * ν * (θ + 1))) * (c₁_hi / c₂_lo) * c₂_hi ^ 2 *
        (1 - Real.exp (-2 * ν * (θ + 1) * t)) := by
  obtain ⟨ha1, hb1, ha2, hb2⟩ := malthusianCoeff_contOn hsol.continuousOn_fst hsol.continuousOn_snd
  obtain ⟨hg1, hg2, hp1, hp2⟩ := malthusianLVFactor_aux hsol
  have hbM1 : ∀ s, 0 ≤ s →
      0 ≤ σ₁ * m₁ s * m₂ s ∧ (σ₁ * m₁ s * m₂ s) / m₁ s ^ 2 ≤ σ₁ * (c₂_hi / c₁_lo) := fun s hs ↦ by
    have ⟨h1l, _, h2l, h2u⟩ := hm_bd s hs; have hm1s := hc₁.trans_le h1l
    have hm2s := hc₂.le.trans h2l
    exact ⟨mul_nonneg (mul_nonneg hσ₁ hm1s.le) hm2s,
      (show (σ₁ * m₁ s * m₂ s) / m₁ s ^ 2 = σ₁ * (m₂ s / m₁ s) by field_simp [hm1s.ne']) ▸
        mul_le_mul_of_nonneg_left (div_le_div₀ (hm2s.trans h2u) h2u hc₁ h1l) hσ₁⟩
  have hbM2 : ∀ s, 0 ≤ s →
      0 ≤ σ₂ * m₁ s * m₂ s ∧ (σ₂ * m₁ s * m₂ s) / m₂ s ^ 2 ≤ σ₂ * (c₁_hi / c₂_lo) := fun s hs ↦ by
    have ⟨h1l, h1u, h2l, _⟩ := hm_bd s hs; have hm1s := hc₁.le.trans h1l
    have hm2s := hc₂.trans_le h2l
    exact ⟨mul_nonneg (mul_nonneg hσ₂ hm1s) hm2s.le,
      (show (σ₂ * m₁ s * m₂ s) / m₂ s ^ 2 = σ₂ * (m₁ s / m₂ s) by field_simp [hm2s.ne']) ▸
        mul_le_mul_of_nonneg_left (div_le_div₀ (hm1s.trans h1u) h1u hc₂ h2l) hσ₂⟩
  rw [ODE.eq_scalarLinearForcedSol ha1 hb1 hv₁ t ht,
    ODE.eq_scalarLinearForcedSol ha2 hb2 hv₂ t ht]
  exact ⟨(ODE.le_of_factor_damping (a := fun s ↦ 2 * (β * m₂ s + α * χ)) (c := 2 * α * (χ + 1))
      hg1 hp1 (fun _ _ ↦ by ring) (mul_pos (by linarith) (by linarith)) hc₁
      (fun s hs ↦ ⟨(hm_bd s hs).1, (hm_bd s hs).2.1⟩) hv₁0 hbM1 t ht).trans_eq
      (by rw [show -(2 * α * (χ + 1)) * t = -2 * α * (χ + 1) * t by ring]; ring),
    (ODE.le_of_factor_damping (a := fun s ↦ 2 * (γ * (μ - m₁ s) + ν * θ)) (c := 2 * ν * (θ + 1))
      hg2 hp2 (fun _ _ ↦ by ring) (mul_pos (by linarith) (by linarith)) hc₂
      (fun s hs ↦ ⟨(hm_bd s hs).2.2.1, (hm_bd s hs).2.2.2⟩) hv₂0 hbM2 t ht).trans_eq
      (by rw [show -(2 * ν * (θ + 1)) * t = -2 * ν * (θ + 1) * t by ring]; ring)⟩

private lemma hasDerivAt_table1_var {t : ℝ} :
    HasDerivAt (fun s : ℝ ↦ (1 / 300 : ℝ) * (1 - Real.exp (-2 * s)))
      ((1 / 300 : ℝ) * -(Real.exp (-2 * t) * (-2))) t :=
  ((((hasDerivAt_id t).const_mul (-2)).exp.congr_deriv
    (by dsimp only [id]; ring)).const_sub 1).const_mul (1 / 300)

/-- Benchmark counterexample on `(m₁, m₂) = (10 / 3, 2)` with `v₂ 0 = 0` at `t = 1` witnessing the
strict violation when `exp (-2 * ν * (θ + 1) * s)` replaces `exp (2 * ν * (θ + 1) * s)`. -/
theorem remark2_v2_integral_discrepancy :
    let m₁ : ℝ → ℝ := fun _ ↦ 10 / 3; let m₂ : ℝ → ℝ := fun _ ↦ 2
    let v₂ : ℝ → ℝ := fun t ↦ (1 / 300 : ℝ) * (1 - Real.exp (-2 * t))
    ODE.IsLotkaVolterraSol table1Alpha table1Beta (table1Gamma * table1Mu - table1Nu)
      table1Gamma m₁ m₂ ∧ v₂ 0 = 0 ∧ -1 < table1Theta ∧
    ODE.IsScalarLinearForcedSol
      (fun t ↦ 2 * (table1Gamma * (table1Mu - m₁ t) + table1Nu * table1Theta))
      (fun t ↦ table1Sigma2 * m₁ t * m₂ t) v₂ ∧
    (v₂ 0 / m₂ 0 ^ 2) * m₂ 1 ^ 2 * Real.exp (-2 * table1Nu * (table1Theta + 1) * 1) +
      table1Sigma2 * m₂ 1 ^ 2 * Real.exp (-2 * table1Nu * (table1Theta + 1) * 1) *
        (∫ s in (0 : ℝ)..1, (m₁ s / m₂ s) * Real.exp (-2 * table1Nu * (table1Theta + 1) * s)) <
      v₂ 1 := by
  intro m₁ m₂ v₂
  have hLV : ODE.IsLotkaVolterraSol table1Alpha table1Beta (table1Gamma * table1Mu - table1Nu)
      table1Gamma m₁ m₂ := by
    rw [ODE.isLotkaVolterraSol_iff]; intro t _
    refine ⟨(hasDerivAt_const t (10 / 3 : ℝ)).congr_deriv ?_,
      (hasDerivAt_const t (2 : ℝ)).congr_deriv ?_⟩ <;>
      · dsimp [m₁, m₂]
        simp only [table1Alpha_eq, table1Beta_eq, table1Gamma_eq, table1Mu_eq, table1Nu_eq]
        norm_num
  have hv₂_sol : ODE.IsScalarLinearForcedSol
      (fun t ↦ 2 * (table1Gamma * (table1Mu - m₁ t) + table1Nu * table1Theta))
      (fun t ↦ table1Sigma2 * m₁ t * m₂ t) v₂ :=
    ODE.isScalarLinearForcedSol_of_hasDerivAt fun t _ ↦ hasDerivAt_table1_var.congr_deriv (by
      dsimp [v₂, m₁, m₂]
      rw [table1Gamma_eq, table1Mu_eq, table1Nu_eq, table1Theta_eq, table1Sigma2_eq]; ring)
  have hint : (∫ s in (0 : ℝ)..1,
      (m₁ s / m₂ s) * Real.exp (-2 * table1Nu * (table1Theta + 1) * s)) =
      (5 / 6 : ℝ) * (1 - Real.exp (-2)) := by
    have hF : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ -(5 / 6 : ℝ) * Real.exp (-2 * x))
        ((m₁ s / m₂ s) * Real.exp (-2 * table1Nu * (table1Theta + 1) * s)) s := fun s _ ↦
      ((((hasDerivAt_id s).const_mul (-2)).exp).const_mul (-(5 / 6 : ℝ))).congr_deriv
        (by dsimp [m₁, m₂]; rw [table1Nu_eq, table1Theta_eq]; norm_num; ring)
    have hi : IntervalIntegrable
        (fun s ↦ (m₁ s / m₂ s) * Real.exp (-2 * table1Nu * (table1Theta + 1) * s)) volume 0 1 := by
      dsimp [m₁, m₂]; rw [table1Nu_eq, table1Theta_eq]
      exact (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hi]; norm_num; ring
  refine ⟨hLV, by simp [v₂], by norm_num [table1Theta_eq], hv₂_sol, ?_⟩
  rw [hint]; dsimp [v₂, m₁, m₂]; rw [table1Nu_eq, table1Theta_eq, table1Sigma2_eq]
  norm_num [Real.exp_zero]
  nlinarith [Real.exp_lt_one_iff.mpr (by norm_num : (-2 : ℝ) < 0), Real.exp_pos (-2)]

/-- Benchmark counterexample on `(m₁, m₂) = (10 / 3, 2)` with `v₁ 0 = v₂ 0 = 0` at `t = 1`
witnessing strict violation when `c₁_hi ^ 2` and `c₂_hi ^ 2` are omitted on the forced terms. -/
theorem remark2_variance_bound_discrepancy :
    let m₁ : ℝ → ℝ := fun _ ↦ 10 / 3; let m₂ : ℝ → ℝ := fun _ ↦ 2
    let c₁_lo : ℝ := 10 / 3; let c₁_hi : ℝ := 10 / 3; let c₂_lo : ℝ := 2; let c₂_hi : ℝ := 2
    let v₁ : ℝ → ℝ := fun t ↦ (1 / 300 : ℝ) * (1 - Real.exp (-2 * t))
    let v₂ : ℝ → ℝ := fun t ↦ (1 / 300 : ℝ) * (1 - Real.exp (-2 * t))
    ODE.IsLotkaVolterraSol table1Alpha table1Beta (table1Gamma * table1Mu - table1Nu)
      table1Gamma m₁ m₂ ∧
    (∀ t ≥ 0, c₁_lo ≤ m₁ t ∧ m₁ t ≤ c₁_hi ∧ c₂_lo ≤ m₂ t ∧ m₂ t ≤ c₂_hi) ∧
    v₁ 0 = 0 ∧ v₂ 0 = 0 ∧ -1 < table1Chi ∧ -1 < table1Theta ∧
    ODE.IsScalarLinearForcedSol (fun t ↦ 2 * (table1Beta * m₂ t + table1Alpha * table1Chi))
      (fun t ↦ table1Sigma1 * m₁ t * m₂ t) v₁ ∧
    ODE.IsScalarLinearForcedSol
      (fun t ↦ 2 * (table1Gamma * (table1Mu - m₁ t) + table1Nu * table1Theta))
      (fun t ↦ table1Sigma2 * m₁ t * m₂ t) v₂ ∧
    (v₁ 0 / m₁ 0 ^ 2) * c₁_hi ^ 2 * Real.exp (-2 * table1Alpha * (table1Chi + 1) * 1) +
      (table1Sigma1 / (2 * table1Alpha * (table1Chi + 1))) * (c₂_hi / c₁_lo) *
        (1 - Real.exp (-2 * table1Alpha * (table1Chi + 1) * 1)) < v₁ 1 ∧
    (v₂ 0 / m₂ 0 ^ 2) * c₂_hi ^ 2 * Real.exp (-2 * table1Nu * (table1Theta + 1) * 1) +
      (table1Sigma2 / (2 * table1Nu * (table1Theta + 1))) * (c₁_hi / c₂_lo) *
        (1 - Real.exp (-2 * table1Nu * (table1Theta + 1) * 1)) < v₂ 1 := by
  intro m₁ m₂ c₁_lo c₁_hi c₂_lo c₂_hi v₁ v₂; have hdisc := remark2_v2_integral_discrepancy
  have hv₁_sol : ODE.IsScalarLinearForcedSol
      (fun t ↦ 2 * (table1Beta * m₂ t + table1Alpha * table1Chi))
      (fun t ↦ table1Sigma1 * m₁ t * m₂ t) v₁ :=
    ODE.isScalarLinearForcedSol_of_hasDerivAt fun t _ ↦ hasDerivAt_table1_var.congr_deriv (by
      dsimp [v₁, m₁, m₂]; rw [table1Alpha_eq, table1Beta_eq, table1Chi_eq, table1Sigma1_eq]; ring)
  refine ⟨hdisc.1, fun _ _ ↦ ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, by simp [v₁], by simp [v₂],
    by norm_num [table1Chi_eq], hdisc.2.2.1, hv₁_sol, hdisc.2.2.2.1, ?_, ?_⟩
  · dsimp [v₁, m₁, c₁_lo, c₁_hi, c₂_hi]; rw [table1Alpha_eq, table1Chi_eq, table1Sigma1_eq]
    norm_num [Real.exp_zero]
  · dsimp [v₂, m₂, c₁_hi, c₂_lo, c₂_hi]; rw [table1Nu_eq, table1Theta_eq, table1Sigma2_eq]
    norm_num [Real.exp_zero]

end Papers.arxiv_2502_04160
