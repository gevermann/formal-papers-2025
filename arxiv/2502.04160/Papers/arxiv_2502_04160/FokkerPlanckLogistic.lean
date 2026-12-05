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

public import PaperLib.Analysis.ODE.LotkaVolterra.DampedLinear
public import PaperLib.Analysis.ODE.LotkaVolterra.Logistic
public import Papers.arxiv_2502_04160.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Competitive (Logistic) Fokker–Planck System and Local Gamma Equilibria

Formalization of the weak competitive (logistic) Fokker–Planck equations, closed moment and
variance ODE systems, global Duhamel bounds, and local Gamma quasi-equilibria from Section 4
(`\ref{sec:logistic}`) of Andrea Bondesan, Marco Menale, Giuseppe Toscani, and Mattia Zanella
(`arXiv:2502.04160v2`), verified under standard Lean axioms.

## Main declarations

- `IsSubquadraticC2`, `weakFPLogisticPreyGen`, `weakFPLogisticPredatorGen`, `IsWeakFPLogisticSol`:
  test-function class, weak spatial Fokker–Planck generators on `[0, ∞)`, weak solution predicate,
  mass conservation, recovery of `ODE.IsLogisticLotkaVolterraSol`, closed forced linear variance
  ODEs, and global Duhamel bounds.
- `logisticGammaPreyShape`, `logisticGammaPreyRate`, `logisticGammaPredatorShape`,
  `logisticGammaPredatorRate`, `logisticGammaPreyEquil`, `logisticGammaPredatorEquil`: local
  Gamma quasi-equilibria, widened admissibility range for `χ`, positivity and zero-flux ODEs,
  weak generator stationarity, unit-mass zero-flux uniqueness (`eq_gammaPDFReal_of_fpFlux_eq_zero`,
  `eq_logisticGammaPreyEquil_of_fpFlux_eq_zero`, `eq_logisticGammaPredatorEquil_of_fpFlux_eq_zero`),
  and explicit mean and variance formulas (`logisticEquilMeanPrey`,
  `logisticEquilMeanPredator`, `logisticEquilVarPrey`, `logisticEquilVarPredator`).

## Source correspondence

- Weak competitive Fokker–Planck equations and closed moment/variance systems:
  `arXiv:2502.04160v2`, `\eqref{eq:Fokker-Planck logistic}`, `\eqref{eq:Lotka-Volterra logistic}`,
  and `\eqref{eq:variance FP logistic}`.
- Local Gamma quasi-equilibria, widened admissibility of `χ`, and equilibrium moments:
  `\eqref{eq:equilibrium states logistic}`, `\eqref{eq:admissible parameters logistic}`,
  `\eqref{eq:Gamma means logistic}`, and `\eqref{eq:Gamma variances logistic}`.

## Formalization Notes

None in the statements of this module (see `LogisticMoments.lean` for Section 4 asymptotic
convergence estimates and the instantaneous Gronwall discrepancy).
-/

public section

namespace Papers.arxiv_2502_04160

open Filter MeasureTheory Topology

/-! ### 1. Weak Logistic Fokker–Planck Generators and Closed Moment/Variance ODEs -/

/-- Test-function class of `C²` functions on `ℝ` with quadratic value growth, linear first
derivative growth, and bounded second derivative on `[0, ∞)`. -/
def IsSubquadraticC2 (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 φ ∧
    ∃ C : ℝ, ∀ x ≥ 0, |φ x| ≤ C * (1 + x ^ 2) ∧ |deriv φ x| ≤ C * (1 + x) ∧
      |deriv (deriv φ) x| ≤ C

theorem isSubquadraticC2_def : IsSubquadraticC2 = fun φ ↦ ContDiff ℝ 2 φ ∧
    ∃ C : ℝ, ∀ x ≥ 0, |φ x| ≤ C * (1 + x ^ 2) ∧ |deriv φ x| ≤ C * (1 + x) ∧
      |deriv (deriv φ) x| ≤ C := by rfl

@[simp, grind =] theorem isSubquadraticC2_iff {φ : ℝ → ℝ} :
    IsSubquadraticC2 φ ↔ ContDiff ℝ 2 φ ∧ ∃ C : ℝ, ∀ x ≥ 0,
      |φ x| ≤ C * (1 + x ^ 2) ∧ |deriv φ x| ≤ C * (1 + x) ∧ |deriv (deriv φ) x| ≤ C := by rfl

/-- Weak spatial Fokker–Planck generator for the competitive prey density `f₁` over `[0, ∞)`. -/
noncomputable def weakFPLogisticPreyGen (α K χ β σ₁ m₁ m₂ : ℝ) (φ f₁ : ℝ → ℝ) : ℝ :=
  ∫ x in Set.Ici (0 : ℝ), ((σ₁ * (m₁ + m₂) / 2) * x * deriv (deriv φ) x -
    ((β * m₂ + (α / K) * m₁ + α * χ) * x - α * (χ + 1) * m₁) * deriv φ x) * f₁ x

theorem weakFPLogisticPreyGen_def : weakFPLogisticPreyGen = fun α K χ β σ₁ m₁ m₂ φ f₁ ↦
    ∫ x in Set.Ici (0 : ℝ), ((σ₁ * (m₁ + m₂) / 2) * x * deriv (deriv φ) x -
      ((β * m₂ + (α / K) * m₁ + α * χ) * x - α * (χ + 1) * m₁) * deriv φ x) * f₁ x := by rfl

@[simp, grind =] theorem weakFPLogisticPreyGen_apply (α K χ β σ₁ m₁ m₂ : ℝ) (φ f₁ : ℝ → ℝ) :
    weakFPLogisticPreyGen α K χ β σ₁ m₁ m₂ φ f₁ =
      ∫ x in Set.Ici (0 : ℝ), ((σ₁ * (m₁ + m₂) / 2) * x * deriv (deriv φ) x -
        ((β * m₂ + (α / K) * m₁ + α * χ) * x - α * (χ + 1) * m₁) * deriv φ x) * f₁ x := by rfl

/-- Weak spatial Fokker–Planck generator for the competitive predator density `f₂` over
`[0, ∞)`. -/
noncomputable def weakFPLogisticPredatorGen (ν θ γ μ σ₂ m₁ m₂ : ℝ) (ψ f₂ : ℝ → ℝ) : ℝ :=
  ∫ y in Set.Ici (0 : ℝ), ((σ₂ * m₁ / 2) * y * deriv (deriv ψ) y -
    ((γ * (μ - m₁) + ν * θ) * y - ν * (θ + 1) * m₂) * deriv ψ y) * f₂ y

theorem weakFPLogisticPredatorGen_def : weakFPLogisticPredatorGen = fun ν θ γ μ σ₂ m₁ m₂ ψ f₂ ↦
    ∫ y in Set.Ici (0 : ℝ), ((σ₂ * m₁ / 2) * y * deriv (deriv ψ) y -
      ((γ * (μ - m₁) + ν * θ) * y - ν * (θ + 1) * m₂) * deriv ψ y) * f₂ y := by rfl

@[simp, grind =] theorem weakFPLogisticPredatorGen_apply (ν θ γ μ σ₂ m₁ m₂ : ℝ) (ψ f₂ : ℝ → ℝ) :
    weakFPLogisticPredatorGen ν θ γ μ σ₂ m₁ m₂ ψ f₂ =
      ∫ y in Set.Ici (0 : ℝ), ((σ₂ * m₁ / 2) * y * deriv (deriv ψ) y -
        ((γ * (μ - m₁) + ν * θ) * y - ν * (θ + 1) * m₂) * deriv ψ y) * f₂ y := by rfl

private lemma deriv_id_fun : deriv (id : ℝ → ℝ) = fun _ : ℝ ↦ (1 : ℝ) := by ext x; simp
private lemma deriv_two_id_fun : deriv (deriv (id : ℝ → ℝ)) = fun _ : ℝ ↦ (0 : ℝ) := by
  rw [deriv_id_fun]; ext x; simp
private lemma deriv_sq_fun : deriv (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ 2 * x := by ext x; simp
private lemma deriv_two_sq_fun : deriv (deriv (fun x : ℝ ↦ x ^ 2)) = fun _ : ℝ ↦ (2 : ℝ) := by
  rw [deriv_sq_fun]; ext x; simp

/-- Evaluating `weakFPLogisticPreyGen` on the constant test function `1` gives `0`. -/
theorem weakFPLogisticPreyGen_const_one (α K χ β σ₁ m₁ m₂ : ℝ) (f₁ : ℝ → ℝ) :
    weakFPLogisticPreyGen α K χ β σ₁ m₁ m₂ (fun _ ↦ 1) f₁ = 0 := by
  simp [weakFPLogisticPreyGen_apply]

/-- Evaluating `weakFPLogisticPredatorGen` on the constant test function `1` gives `0`. -/
theorem weakFPLogisticPredatorGen_const_one (ν θ γ μ σ₂ m₁ m₂ : ℝ) (f₂ : ℝ → ℝ) :
    weakFPLogisticPredatorGen ν θ γ μ σ₂ m₁ m₂ (fun _ ↦ 1) f₂ = 0 := by
  simp [weakFPLogisticPredatorGen_apply]

/-- Evaluating `weakFPLogisticPreyGen` on `id` yields `α * (1 - m₁ / K) * m₁ - β * m₁ * m₂`
for unit-mass densities with mean `m₁`. -/
theorem weakFPLogisticPreyGen_id {α K χ β σ₁ m₁ m₂ : ℝ} {f₁ : ℝ → ℝ}
    (hf0 : IntegrableOn f₁ (Set.Ici (0 : ℝ)))
    (hf1 : IntegrableOn (fun x ↦ x * f₁ x) (Set.Ici (0 : ℝ)))
    (hmass : posMass f₁ = 1) (hmean : posMean f₁ = m₁) :
    weakFPLogisticPreyGen α K χ β σ₁ m₁ m₂ id f₁ = α * (1 - m₁ / K) * m₁ - β * m₁ * m₂ := by
  rw [weakFPLogisticPreyGen_apply, deriv_two_id_fun, deriv_id_fun]
  have heq : (fun x : ℝ ↦ ((σ₁ * (m₁ + m₂) / 2) * x * 0 -
      ((β * m₂ + (α / K) * m₁ + α * χ) * x - α * (χ + 1) * m₁) * 1) * f₁ x) =
      fun x ↦ -(β * m₂ + (α / K) * m₁ + α * χ) * (x * f₁ x) +
        (α * (χ + 1) * m₁) * f₁ x := by ext x; ring
  rw [heq, integral_add (hf1.const_mul _) (hf0.const_mul _),
    integral_const_mul, integral_const_mul, ← posMean_apply, ← posMass_apply, hmean, hmass]; ring

/-- Evaluating `weakFPLogisticPredatorGen` on `id` yields `-(γ * μ - ν) * m₂ + γ * m₁ * m₂`
for unit-mass densities with mean `m₂`. -/
theorem weakFPLogisticPredatorGen_id {ν θ γ μ σ₂ m₁ m₂ : ℝ} {f₂ : ℝ → ℝ}
    (hf0 : IntegrableOn f₂ (Set.Ici (0 : ℝ)))
    (hf1 : IntegrableOn (fun y ↦ y * f₂ y) (Set.Ici (0 : ℝ)))
    (hmass : posMass f₂ = 1) (hmean : posMean f₂ = m₂) :
    weakFPLogisticPredatorGen ν θ γ μ σ₂ m₁ m₂ id f₂ = -(γ * μ - ν) * m₂ + γ * m₁ * m₂ := by
  rw [weakFPLogisticPredatorGen_apply, deriv_two_id_fun, deriv_id_fun]
  have heq : (fun y : ℝ ↦ ((σ₂ * m₁ / 2) * y * 0 -
      ((γ * (μ - m₁) + ν * θ) * y - ν * (θ + 1) * m₂) * 1) * f₂ y) =
      fun y ↦ -(γ * (μ - m₁) + ν * θ) * (y * f₂ y) + (ν * (θ + 1) * m₂) * f₂ y := by ext y; ring
  rw [heq, integral_add (hf1.const_mul _) (hf0.const_mul _),
    integral_const_mul, integral_const_mul, ← posMean_apply, ← posMass_apply, hmean, hmass]; ring

/-- Evaluating `weakFPLogisticPreyGen` on `fun x ↦ x ^ 2` gives the raw second-moment drift. -/
theorem weakFPLogisticPreyGen_sq {α K χ β σ₁ m₁ m₂ : ℝ} {f₁ : ℝ → ℝ}
    (hf1 : IntegrableOn (fun x ↦ x * f₁ x) (Set.Ici (0 : ℝ)))
    (hf2 : IntegrableOn (fun x ↦ x ^ 2 * f₁ x) (Set.Ici (0 : ℝ))) (hmean : posMean f₁ = m₁) :
    weakFPLogisticPreyGen α K χ β σ₁ m₁ m₂ (fun x ↦ x ^ 2) f₁ =
      -2 * (β * m₂ + (α / K) * m₁ + α * χ) * posSecondMoment f₁ +
        (σ₁ * (m₁ + m₂) + 2 * α * (χ + 1) * m₁) * m₁ := by
  rw [weakFPLogisticPreyGen_apply, deriv_two_sq_fun, deriv_sq_fun]
  have heq : (fun x : ℝ ↦ ((σ₁ * (m₁ + m₂) / 2) * x * 2 -
      ((β * m₂ + (α / K) * m₁ + α * χ) * x - α * (χ + 1) * m₁) * (2 * x)) * f₁ x) =
      fun x ↦ (-2 * (β * m₂ + (α / K) * m₁ + α * χ)) * (x ^ 2 * f₁ x) +
        (σ₁ * (m₁ + m₂) + 2 * α * (χ + 1) * m₁) * (x * f₁ x) := by ext x; ring
  rw [heq, integral_add (hf2.const_mul _) (hf1.const_mul _),
    integral_const_mul, integral_const_mul, ← posSecondMoment_apply, ← posMean_apply, hmean]

/-- Evaluating `weakFPLogisticPredatorGen` on `fun y ↦ y ^ 2` gives the raw second-moment
drift. -/
theorem weakFPLogisticPredatorGen_sq {ν θ γ μ σ₂ m₁ m₂ : ℝ} {f₂ : ℝ → ℝ}
    (hf1 : IntegrableOn (fun y ↦ y * f₂ y) (Set.Ici (0 : ℝ)))
    (hf2 : IntegrableOn (fun y ↦ y ^ 2 * f₂ y) (Set.Ici (0 : ℝ))) (hmean : posMean f₂ = m₂) :
    weakFPLogisticPredatorGen ν θ γ μ σ₂ m₁ m₂ (fun y ↦ y ^ 2) f₂ =
      -2 * (γ * (μ - m₁) + ν * θ) * posSecondMoment f₂ +
        (σ₂ * m₁ + 2 * ν * (θ + 1) * m₂) * m₂ := by
  rw [weakFPLogisticPredatorGen_apply, deriv_two_sq_fun, deriv_sq_fun]
  have heq : (fun y : ℝ ↦ ((σ₂ * m₁ / 2) * y * 2 -
      ((γ * (μ - m₁) + ν * θ) * y - ν * (θ + 1) * m₂) * (2 * y)) * f₂ y) =
      fun y ↦ (-2 * (γ * (μ - m₁) + ν * θ)) * (y ^ 2 * f₂ y) +
        (σ₂ * m₁ + 2 * ν * (θ + 1) * m₂) * (y * f₂ y) := by ext y; ring
  rw [heq, integral_add (hf2.const_mul _) (hf1.const_mul _),
    integral_const_mul, integral_const_mul, ← posSecondMoment_apply, ← posMean_apply, hmean]

/-- Predicate asserting that `(f₁, f₂)` is a weak solution on `[0, ∞)` of the competitive
(logistic) Fokker–Planck system against all `IsSubquadraticC2` test functions. -/
def IsWeakFPLogisticSol (α K χ ν θ β γ μ σ₁ σ₂ : ℝ) (f₁ f₂ : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Ici (0 : ℝ),
    (∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ f₁ x t) ∧ (∀ y ∈ Set.Ici (0 : ℝ), 0 ≤ f₂ y t) ∧
    IntegrableOn (fun x ↦ f₁ x t) (Set.Ici 0) ∧ IntegrableOn (fun x ↦ x * f₁ x t) (Set.Ici 0) ∧
    IntegrableOn (fun x ↦ x ^ 2 * f₁ x t) (Set.Ici 0) ∧
    IntegrableOn (fun y ↦ f₂ y t) (Set.Ici 0) ∧ IntegrableOn (fun y ↦ y * f₂ y t) (Set.Ici 0) ∧
    IntegrableOn (fun y ↦ y ^ 2 * f₂ y t) (Set.Ici 0)) ∧
  (∀ φ : ℝ → ℝ, IsSubquadraticC2 φ → ∀ t ∈ Set.Ici (0 : ℝ),
    HasDerivAt (fun s ↦ ∫ x in Set.Ici (0 : ℝ), φ x * f₁ x s)
      (weakFPLogisticPreyGen α K χ β σ₁ (posMean (fun x ↦ f₁ x t))
        (posMean (fun y ↦ f₂ y t)) φ (fun x ↦ f₁ x t)) t) ∧
  (∀ ψ : ℝ → ℝ, IsSubquadraticC2 ψ → ∀ t ∈ Set.Ici (0 : ℝ),
    HasDerivAt (fun s ↦ ∫ y in Set.Ici (0 : ℝ), ψ y * f₂ y s)
      (weakFPLogisticPredatorGen ν θ γ μ σ₂ (posMean (fun x ↦ f₁ x t))
        (posMean (fun y ↦ f₂ y t)) ψ (fun y ↦ f₂ y t)) t)

theorem isWeakFPLogisticSol_def : IsWeakFPLogisticSol = fun α K χ ν θ β γ μ σ₁ σ₂ f₁ f₂ ↦
    (∀ t ∈ Set.Ici (0 : ℝ),
      (∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ f₁ x t) ∧ (∀ y ∈ Set.Ici (0 : ℝ), 0 ≤ f₂ y t) ∧
      IntegrableOn (fun x ↦ f₁ x t) (Set.Ici 0) ∧ IntegrableOn (fun x ↦ x * f₁ x t) (Set.Ici 0) ∧
      IntegrableOn (fun x ↦ x ^ 2 * f₁ x t) (Set.Ici 0) ∧
      IntegrableOn (fun y ↦ f₂ y t) (Set.Ici 0) ∧ IntegrableOn (fun y ↦ y * f₂ y t) (Set.Ici 0) ∧
      IntegrableOn (fun y ↦ y ^ 2 * f₂ y t) (Set.Ici 0)) ∧
    (∀ φ : ℝ → ℝ, IsSubquadraticC2 φ → ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun s ↦ ∫ x in Set.Ici (0 : ℝ), φ x * f₁ x s)
        (weakFPLogisticPreyGen α K χ β σ₁ (posMean (fun x ↦ f₁ x t))
          (posMean (fun y ↦ f₂ y t)) φ (fun x ↦ f₁ x t)) t) ∧
    (∀ ψ : ℝ → ℝ, IsSubquadraticC2 ψ → ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun s ↦ ∫ y in Set.Ici (0 : ℝ), ψ y * f₂ y s)
        (weakFPLogisticPredatorGen ν θ γ μ σ₂ (posMean (fun x ↦ f₁ x t))
          (posMean (fun y ↦ f₂ y t)) ψ (fun y ↦ f₂ y t)) t) := by rfl

@[simp, grind =] theorem isWeakFPLogisticSol_iff {α K χ ν θ β γ μ σ₁ σ₂ : ℝ}
    {f₁ f₂ : ℝ → ℝ → ℝ} : IsWeakFPLogisticSol α K χ ν θ β γ μ σ₁ σ₂ f₁ f₂ ↔
    (∀ t ∈ Set.Ici (0 : ℝ),
      (∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ f₁ x t) ∧ (∀ y ∈ Set.Ici (0 : ℝ), 0 ≤ f₂ y t) ∧
      IntegrableOn (fun x ↦ f₁ x t) (Set.Ici 0) ∧ IntegrableOn (fun x ↦ x * f₁ x t) (Set.Ici 0) ∧
      IntegrableOn (fun x ↦ x ^ 2 * f₁ x t) (Set.Ici 0) ∧
      IntegrableOn (fun y ↦ f₂ y t) (Set.Ici 0) ∧ IntegrableOn (fun y ↦ y * f₂ y t) (Set.Ici 0) ∧
      IntegrableOn (fun y ↦ y ^ 2 * f₂ y t) (Set.Ici 0)) ∧
    (∀ φ : ℝ → ℝ, IsSubquadraticC2 φ → ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun s ↦ ∫ x in Set.Ici (0 : ℝ), φ x * f₁ x s)
        (weakFPLogisticPreyGen α K χ β σ₁ (posMean (fun x ↦ f₁ x t))
          (posMean (fun y ↦ f₂ y t)) φ (fun x ↦ f₁ x t)) t) ∧
    (∀ ψ : ℝ → ℝ, IsSubquadraticC2 ψ → ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun s ↦ ∫ y in Set.Ici (0 : ℝ), ψ y * f₂ y s)
        (weakFPLogisticPredatorGen ν θ γ μ σ₂ (posMean (fun x ↦ f₁ x t))
          (posMean (fun y ↦ f₂ y t)) ψ (fun y ↦ f₂ y t)) t) := by rfl

private lemma isSubquadraticC2_const_one : IsSubquadraticC2 (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine isSubquadraticC2_iff.mpr ⟨contDiff_const, 1, fun x _ ↦ ?_⟩
  simp only [abs_one, one_mul, deriv_const, abs_zero]
  exact ⟨by nlinarith [sq_nonneg x], by linarith, by norm_num⟩

private lemma isSubquadraticC2_id : IsSubquadraticC2 (id : ℝ → ℝ) := by
  refine isSubquadraticC2_iff.mpr ⟨contDiff_id, 1, fun x hx ↦ ?_⟩
  rw [deriv_two_id_fun, deriv_id_fun]
  simp only [id_eq, abs_of_nonneg hx, one_mul, abs_one, abs_zero]
  exact ⟨by nlinarith [sq_nonneg (x - 1)], by linarith, by norm_num⟩

private lemma isSubquadraticC2_sq : IsSubquadraticC2 (fun x : ℝ ↦ x ^ 2) := by
  refine isSubquadraticC2_iff.mpr ⟨contDiff_id.pow 2, 2, fun x hx ↦ ?_⟩
  rw [deriv_two_sq_fun, deriv_sq_fun, abs_of_nonneg (sq_nonneg x),
    abs_of_nonneg (by linarith : 0 ≤ 2 * x), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact ⟨by nlinarith, by linarith, le_rfl⟩

private lemma eq_zero_val_of_hasDerivAt_zero {g : ℝ → ℝ}
    (hg : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g 0 t) {t : ℝ} (ht : 0 ≤ t) : g t = g 0 :=
  (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hg s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      have hf : HasFDerivWithinAt g (0 : ℝ →L[ℝ] ℝ) (Set.Ici 0) s := by
        simpa using (hg s hs).hasFDerivAt.hasFDerivWithinAt
      exact hf.fderivWithin (uniqueDiffOn_Ici 0 s hs)) ht le_rfl

/-- Mass conservation: any weak competitive Fokker–Planck solution starting with unit masses
preserves `posMass = 1` for both species for all `t ≥ 0`. -/
theorem posMass_eq_one_of_isWeakFPLogisticSol {α K χ ν θ β γ μ σ₁ σ₂ : ℝ}
    {f₁ f₂ : ℝ → ℝ → ℝ} (hsol : IsWeakFPLogisticSol α K χ ν θ β γ μ σ₁ σ₂ f₁ f₂)
    (hm₁ : posMass (fun x ↦ f₁ x 0) = 1) (hm₂ : posMass (fun y ↦ f₂ y 0) = 1) :
    ∀ t ≥ 0, posMass (fun x ↦ f₁ x t) = 1 ∧ posMass (fun y ↦ f₂ y t) = 1 := by
  obtain ⟨_, hweak₁, hweak₂⟩ := isWeakFPLogisticSol_iff.mp hsol
  have hd₁ : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt (fun s ↦ posMass (fun x ↦ f₁ x s)) 0 t :=
    fun t ht ↦ by
      have h := hweak₁ _ isSubquadraticC2_const_one t ht
      rw [weakFPLogisticPreyGen_const_one] at h; simpa [posMass_apply] using h
  have hd₂ : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt (fun s ↦ posMass (fun y ↦ f₂ y s)) 0 t :=
    fun t ht ↦ by
      have h := hweak₂ _ isSubquadraticC2_const_one t ht
      rw [weakFPLogisticPredatorGen_const_one] at h; simpa [posMass_apply] using h
  exact fun t ht ↦ ⟨(eq_zero_val_of_hasDerivAt_zero hd₁ ht).trans hm₁,
    (eq_zero_val_of_hasDerivAt_zero hd₂ ht).trans hm₂⟩

/-- Closed mean ODE system: the means `(m₁, m₂)` of a unit-mass weak competitive Fokker–Planck
solution satisfy `ODE.IsLogisticLotkaVolterraSol α K β (γ * μ - ν) γ m₁ m₂`. -/
theorem isLogisticLotkaVolterraSol_of_isWeakFPLogisticSol {α K χ ν θ β γ μ σ₁ σ₂ : ℝ}
    {f₁ f₂ : ℝ → ℝ → ℝ} (hsol : IsWeakFPLogisticSol α K χ ν θ β γ μ σ₁ σ₂ f₁ f₂)
    (hm₁ : posMass (fun x ↦ f₁ x 0) = 1) (hm₂ : posMass (fun y ↦ f₂ y 0) = 1) :
    ODE.IsLogisticLotkaVolterraSol α K β (γ * μ - ν) γ
      (fun t ↦ posMean (fun x ↦ f₁ x t)) (fun t ↦ posMean (fun y ↦ f₂ y t)) := by
  have hmass := posMass_eq_one_of_isWeakFPLogisticSol hsol hm₁ hm₂
  obtain ⟨hreg, hweak₁, hweak₂⟩ := isWeakFPLogisticSol_iff.mp hsol
  refine ODE.isLogisticLotkaVolterraSol_iff.mpr fun t ht ↦ ?_
  obtain ⟨_, _, hf₁₀, hf₁₁, _, hf₂₀, hf₂₁, _⟩ := hreg t ht
  have h1 := hweak₁ id isSubquadraticC2_id t ht
  rw [weakFPLogisticPreyGen_id hf₁₀ hf₁₁ (hmass t ht).1 rfl] at h1
  have h2 := hweak₂ id isSubquadraticC2_id t ht
  rw [weakFPLogisticPredatorGen_id hf₂₀ hf₂₁ (hmass t ht).2 rfl] at h2
  exact ⟨by simpa [posMean_apply] using h1, by simpa [posMean_apply] using h2⟩

/-- Closed variance ODE system: the variances `(v₁, v₂)` of a unit-mass weak competitive
Fokker–Planck solution satisfy the coupled forced scalar linear ODEs. -/
theorem isScalarLinearForcedSol_variance_of_isWeakFPLogisticSol {α K χ ν θ β γ μ σ₁ σ₂ : ℝ}
    {f₁ f₂ : ℝ → ℝ → ℝ} (hsol : IsWeakFPLogisticSol α K χ ν θ β γ μ σ₁ σ₂ f₁ f₂)
    (hm₁ : posMass (fun x ↦ f₁ x 0) = 1) (hm₂ : posMass (fun y ↦ f₂ y 0) = 1) :
    let m₁ := fun t ↦ posMean (fun x ↦ f₁ x t)
    let m₂ := fun t ↦ posMean (fun y ↦ f₂ y t)
    let v₁ := fun t ↦ posVariance (fun x ↦ f₁ x t)
    let v₂ := fun t ↦ posVariance (fun y ↦ f₂ y t)
    ODE.IsScalarLinearForcedSol (fun t ↦ 2 * (β * m₂ t + (α / K) * m₁ t + α * χ))
      (fun t ↦ σ₁ * m₁ t * (m₁ t + m₂ t)) v₁ ∧
    ODE.IsScalarLinearForcedSol (fun t ↦ 2 * (γ * (μ - m₁ t) + ν * θ))
      (fun t ↦ σ₂ * m₁ t * m₂ t) v₂ := by
  intro m₁ m₂ v₁ v₂
  have hmass := posMass_eq_one_of_isWeakFPLogisticSol hsol hm₁ hm₂
  have hlv := isLogisticLotkaVolterraSol_of_isWeakFPLogisticSol hsol hm₁ hm₂
  obtain ⟨hreg, hweak₁, hweak₂⟩ := isWeakFPLogisticSol_iff.mp hsol
  have hv₁_eq : ∀ t ∈ Set.Ici (0 : ℝ), v₁ t = posSecondMoment (fun x ↦ f₁ x t) - (m₁ t) ^ 2 :=
    fun t ht ↦ posVariance_eq_secondMoment_sub_sq (hmass t ht).1
      (hreg t ht).2.2.1 (hreg t ht).2.2.2.1 (hreg t ht).2.2.2.2.1
  have hv₂_eq : ∀ t ∈ Set.Ici (0 : ℝ), v₂ t = posSecondMoment (fun y ↦ f₂ y t) - (m₂ t) ^ 2 :=
    fun t ht ↦ posVariance_eq_secondMoment_sub_sq (hmass t ht).2
      (hreg t ht).2.2.2.2.2.1 (hreg t ht).2.2.2.2.2.2.1 (hreg t ht).2.2.2.2.2.2.2
  refine ⟨(ODE.isScalarLinearForcedSol_iff _ _ _).mpr fun t ht ↦ ?_,
    (ODE.isScalarLinearForcedSol_iff _ _ _).mpr fun t ht ↦ ?_⟩
  · obtain ⟨_, _, _, hf₁₁, hf₁₂, _, _, _⟩ := hreg t ht
    have hE₁ := hweak₁ (fun x ↦ x ^ 2) isSubquadraticC2_sq t ht
    rw [weakFPLogisticPreyGen_sq hf₁₁ hf₁₂ rfl] at hE₁
    have hE₁' : HasDerivAt (fun s ↦ posSecondMoment (fun x ↦ f₁ x s))
        (-2 * (β * m₂ t + (α / K) * m₁ t + α * χ) * posSecondMoment (fun x ↦ f₁ x t) +
          (σ₁ * (m₁ t + m₂ t) + 2 * α * (χ + 1) * m₁ t) * m₁ t) t := by
      simpa only [posSecondMoment_apply] using hE₁
    have hm₁_sq : HasDerivAt (fun s ↦ (m₁ s) ^ 2)
        (2 * m₁ t * (α * (1 - m₁ t / K) * m₁ t - β * m₁ t * m₂ t)) t := by
      convert (((ODE.isLogisticLotkaVolterraSol_iff.mp hlv) t ht).1).pow 2 using 1; ring
    refine ((hE₁'.sub hm₁_sq).hasDerivWithinAt.congr (fun s hs ↦ hv₁_eq s hs)
      (hv₁_eq t ht)).congr_deriv (by rw [hv₁_eq t ht]; ring)
  · obtain ⟨_, _, _, _, _, _, hf₂₁, hf₂₂⟩ := hreg t ht
    have hE₂ := hweak₂ (fun y ↦ y ^ 2) isSubquadraticC2_sq t ht
    rw [weakFPLogisticPredatorGen_sq hf₂₁ hf₂₂ rfl] at hE₂
    have hE₂' : HasDerivAt (fun s ↦ posSecondMoment (fun y ↦ f₂ y s))
        (-2 * (γ * (μ - m₁ t) + ν * θ) * posSecondMoment (fun y ↦ f₂ y t) +
          (σ₂ * m₁ t + 2 * ν * (θ + 1) * m₂ t) * m₂ t) t := by
      simpa only [posSecondMoment_apply] using hE₂
    have hm₂_sq : HasDerivAt (fun s ↦ (m₂ s) ^ 2)
        (2 * m₂ t * (-(γ * μ - ν) * m₂ t + γ * m₁ t * m₂ t)) t := by
      convert (((ODE.isLogisticLotkaVolterraSol_iff.mp hlv) t ht).2).pow 2 using 1; ring
    refine ((hE₂'.sub hm₂_sq).hasDerivWithinAt.congr (fun s hs ↦ hv₂_eq s hs)
      (hv₂_eq t ht)).congr_deriv (by rw [hv₂_eq t ht]; ring)

/-- Global a priori Duhamel bounds on the competitive variance solutions `v₁, v₂` under uniform
positive bounds `0 < c₁Lo ≤ m₁ ≤ c₁Hi`, `0 < c₂Lo ≤ m₂ ≤ c₂Hi` and positive damping lower bounds
`ζ₁, ζ₂`. -/
theorem logistic_variance_apriori_bounds {α K χ ν θ β γ μ σ₁ σ₂
    c₁Lo c₁Hi c₂Lo c₂Hi ζ₁ ζ₂ : ℝ} {m₁ m₂ v₁ v₂ : ℝ → ℝ}
    (hα : 0 < α) (hK : 0 < K) (hβ : 0 < β) (hγ : 0 < γ) (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂)
    (hm₁_cont : ContinuousOn m₁ (Set.Ici 0)) (hm₂_cont : ContinuousOn m₂ (Set.Ici 0))
    (hc₁Lo : 0 < c₁Lo) (hc₂Lo : 0 < c₂Lo)
    (hbd : ∀ t ≥ 0, c₁Lo ≤ m₁ t ∧ m₁ t ≤ c₁Hi ∧ c₂Lo ≤ m₂ t ∧ m₂ t ≤ c₂Hi)
    (hζ₁ : 0 < ζ₁) (hζ₂ : 0 < ζ₂) (hζ₁_le : ζ₁ ≤ β * c₂Lo + (α / K) * c₁Lo + α * χ)
    (hζ₂_le : ζ₂ ≤ γ * (μ - c₁Hi) + ν * θ)
    (hv₁ : ODE.IsScalarLinearForcedSol (fun t ↦ 2 * (β * m₂ t + (α / K) * m₁ t + α * χ))
      (fun t ↦ σ₁ * m₁ t * (m₁ t + m₂ t)) v₁)
    (hv₂ : ODE.IsScalarLinearForcedSol (fun t ↦ 2 * (γ * (μ - m₁ t) + ν * θ))
      (fun t ↦ σ₂ * m₁ t * m₂ t) v₂) (hv₁₀ : 0 ≤ v₁ 0) (hv₂₀ : 0 ≤ v₂ 0) :
    ∀ t ≥ 0, 0 ≤ v₁ t ∧
      v₁ t ≤ v₁ 0 * Real.exp (-2 * ζ₁ * t) +
        (σ₁ * c₁Hi * (c₁Hi + c₂Hi) / (2 * ζ₁)) * (1 - Real.exp (-2 * ζ₁ * t)) ∧
      v₁ t ≤ max (v₁ 0) (σ₁ * c₁Hi * (c₁Hi + c₂Hi) / (2 * ζ₁)) ∧ 0 ≤ v₂ t ∧
      v₂ t ≤ v₂ 0 * Real.exp (-2 * ζ₂ * t) +
        (σ₂ * c₁Hi * c₂Hi / (2 * ζ₂)) * (1 - Real.exp (-2 * ζ₂ * t)) ∧
      v₂ t ≤ max (v₂ 0) (σ₂ * c₁Hi * c₂Hi / (2 * ζ₂)) := by
  have ha₁ : ContinuousOn (fun t ↦ 2 * (β * m₂ t + (α / K) * m₁ t + α * χ)) (Set.Ici 0) :=
    (((continuousOn_const.mul hm₂_cont).add (continuousOn_const.mul hm₁_cont)).add
      continuousOn_const).const_mul 2
  have hb₁ : ContinuousOn (fun t ↦ σ₁ * m₁ t * (m₁ t + m₂ t)) (Set.Ici 0) :=
    (continuousOn_const.mul hm₁_cont).mul (hm₁_cont.add hm₂_cont)
  have ha₂ : ContinuousOn (fun t ↦ 2 * (γ * (μ - m₁ t) + ν * θ)) (Set.Ici 0) :=
    ((continuousOn_const.mul (continuousOn_const.sub hm₁_cont)).add
      continuousOn_const).const_mul 2
  have hb₂ : ContinuousOn (fun t ↦ σ₂ * m₁ t * m₂ t) (Set.Ici 0) :=
    (continuousOn_const.mul hm₁_cont).mul hm₂_cont
  have ha₁ζ : ∀ t ≥ 0, 2 * ζ₁ ≤ 2 * (β * m₂ t + (α / K) * m₁ t + α * χ) := fun t ht ↦ by
    have h := hbd t ht; nlinarith [div_pos hα hK]
  have ha₂ζ : ∀ t ≥ 0, 2 * ζ₂ ≤ 2 * (γ * (μ - m₁ t) + ν * θ) := fun t ht ↦ by
    nlinarith [(hbd t ht).2.1]
  have hb₁B : ∀ t ≥ 0, 0 ≤ σ₁ * m₁ t * (m₁ t + m₂ t) ∧
      σ₁ * m₁ t * (m₁ t + m₂ t) ≤ σ₁ * c₁Hi * (c₁Hi + c₂Hi) := fun t ht ↦ by
    have h := hbd t ht; have hm1p := hc₁Lo.le.trans h.1; have hm2p := hc₂Lo.le.trans h.2.2.1
    exact ⟨by positivity, mul_le_mul (mul_le_mul_of_nonneg_left h.2.1 hσ₁)
      (add_le_add h.2.1 h.2.2.2) (add_nonneg hm1p hm2p) (mul_nonneg hσ₁ (hm1p.trans h.2.1))⟩
  have hb₂B : ∀ t ≥ 0, 0 ≤ σ₂ * m₁ t * m₂ t ∧ σ₂ * m₁ t * m₂ t ≤ σ₂ * c₁Hi * c₂Hi := fun t ht ↦ by
    have h := hbd t ht; have hm1p := hc₁Lo.le.trans h.1; have hm2p := hc₂Lo.le.trans h.2.2.1
    exact ⟨by positivity, mul_le_mul (mul_le_mul_of_nonneg_left h.2.1 hσ₂) h.2.2.2 hm2p
      (mul_nonneg hσ₂ (hm1p.trans h.2.1))⟩
  have h1_nn := ODE.nonneg_of_isScalarLinearForcedSol ha₁ hb₁ hv₁ hv₁₀ (fun t ht ↦ (hb₁B t ht).1)
  have h1_le := ODE.le_of_damping_lower_bound ha₁ hb₁ hv₁ (by positivity) ha₁ζ hv₁₀ hb₁B
  have h1_mx := ODE.le_max_of_damping_lower_bound ha₁ hb₁ hv₁ (by positivity) ha₁ζ hv₁₀ hb₁B
  have h2_nn := ODE.nonneg_of_isScalarLinearForcedSol ha₂ hb₂ hv₂ hv₂₀ (fun t ht ↦ (hb₂B t ht).1)
  have h2_le := ODE.le_of_damping_lower_bound ha₂ hb₂ hv₂ (by positivity) ha₂ζ hv₂₀ hb₂B
  have h2_mx := ODE.le_max_of_damping_lower_bound ha₂ hb₂ hv₂ (by positivity) ha₂ζ hv₂₀ hb₂B
  exact fun t ht ↦ ⟨h1_nn t ht, by simpa [neg_mul, mul_assoc] using h1_le t ht, h1_mx t ht,
    h2_nn t ht, by simpa [neg_mul, mul_assoc] using h2_le t ht, h2_mx t ht⟩

/-! ### 2. Local Gamma Equilibria, Widened Admissibility, and Explicit Moments -/

/-- Shape parameter `a₁` of the competitive prey local Gamma quasi-equilibrium. -/
noncomputable def logisticGammaPreyShape (α χ σ₁ m₁ m₂ : ℝ) : ℝ :=
  2 * α * (χ + 1) * m₁ / (σ₁ * (m₁ + m₂))
theorem logisticGammaPreyShape_def : logisticGammaPreyShape = fun α χ σ₁ m₁ m₂ ↦
    2 * α * (χ + 1) * m₁ / (σ₁ * (m₁ + m₂)) := by rfl
@[simp, grind =] theorem logisticGammaPreyShape_apply (α χ σ₁ m₁ m₂ : ℝ) :
    logisticGammaPreyShape α χ σ₁ m₁ m₂ = 2 * α * (χ + 1) * m₁ / (σ₁ * (m₁ + m₂)) := by rfl

/-- Rate parameter `b₁` of the competitive prey local Gamma quasi-equilibrium. -/
noncomputable def logisticGammaPreyRate (α K χ β σ₁ m₁ m₂ : ℝ) : ℝ :=
  2 * (β * m₂ + (α / K) * m₁ + α * χ) / (σ₁ * (m₁ + m₂))
theorem logisticGammaPreyRate_def : logisticGammaPreyRate = fun α K χ β σ₁ m₁ m₂ ↦
    2 * (β * m₂ + (α / K) * m₁ + α * χ) / (σ₁ * (m₁ + m₂)) := by rfl
@[simp, grind =] theorem logisticGammaPreyRate_apply (α K χ β σ₁ m₁ m₂ : ℝ) :
    logisticGammaPreyRate α K χ β σ₁ m₁ m₂ =
      2 * (β * m₂ + (α / K) * m₁ + α * χ) / (σ₁ * (m₁ + m₂)) := by rfl

/-- Shape parameter `a₂` of the competitive predator local Gamma quasi-equilibrium. -/
noncomputable def logisticGammaPredatorShape (ν θ σ₂ m₁ m₂ : ℝ) : ℝ :=
  2 * ν * (θ + 1) * m₂ / (σ₂ * m₁)
theorem logisticGammaPredatorShape_def :
    logisticGammaPredatorShape = fun ν θ σ₂ m₁ m₂ ↦ 2 * ν * (θ + 1) * m₂ / (σ₂ * m₁) := by rfl
@[simp, grind =] theorem logisticGammaPredatorShape_apply (ν θ σ₂ m₁ m₂ : ℝ) :
    logisticGammaPredatorShape ν θ σ₂ m₁ m₂ = 2 * ν * (θ + 1) * m₂ / (σ₂ * m₁) := by rfl

/-- Rate parameter `b₂` of the competitive predator local Gamma quasi-equilibrium. -/
noncomputable def logisticGammaPredatorRate (ν θ γ μ σ₂ m₁ : ℝ) : ℝ :=
  2 * (γ * (μ - m₁) + ν * θ) / (σ₂ * m₁)
theorem logisticGammaPredatorRate_def : logisticGammaPredatorRate = fun ν θ γ μ σ₂ m₁ ↦
    2 * (γ * (μ - m₁) + ν * θ) / (σ₂ * m₁) := by rfl
@[simp, grind =] theorem logisticGammaPredatorRate_apply (ν θ γ μ σ₂ m₁ : ℝ) :
    logisticGammaPredatorRate ν θ γ μ σ₂ m₁ = 2 * (γ * (μ - m₁) + ν * θ) / (σ₂ * m₁) := by rfl

/-- Local Gamma quasi-equilibrium density `f₁^eq` for the competitive prey population. -/
noncomputable def logisticGammaPreyEquil (α K χ β σ₁ m₁ m₂ : ℝ) : ℝ → ℝ :=
  ProbabilityTheory.gammaPDFReal (logisticGammaPreyShape α χ σ₁ m₁ m₂)
    (logisticGammaPreyRate α K χ β σ₁ m₁ m₂)
theorem logisticGammaPreyEquil_def : logisticGammaPreyEquil = fun α K χ β σ₁ m₁ m₂ ↦
    ProbabilityTheory.gammaPDFReal (logisticGammaPreyShape α χ σ₁ m₁ m₂)
      (logisticGammaPreyRate α K χ β σ₁ m₁ m₂) := by rfl
@[simp, grind =] theorem logisticGammaPreyEquil_apply (α K χ β σ₁ m₁ m₂ x : ℝ) :
    logisticGammaPreyEquil α K χ β σ₁ m₁ m₂ x =
      ProbabilityTheory.gammaPDFReal (logisticGammaPreyShape α χ σ₁ m₁ m₂)
        (logisticGammaPreyRate α K χ β σ₁ m₁ m₂) x := by rfl

/-- Local Gamma quasi-equilibrium density `f₂^eq` for the competitive predator population. -/
noncomputable def logisticGammaPredatorEquil (ν θ γ μ σ₂ m₁ m₂ : ℝ) : ℝ → ℝ :=
  ProbabilityTheory.gammaPDFReal (logisticGammaPredatorShape ν θ σ₂ m₁ m₂)
    (logisticGammaPredatorRate ν θ γ μ σ₂ m₁)
theorem logisticGammaPredatorEquil_def : logisticGammaPredatorEquil = fun ν θ γ μ σ₂ m₁ m₂ ↦
    ProbabilityTheory.gammaPDFReal (logisticGammaPredatorShape ν θ σ₂ m₁ m₂)
      (logisticGammaPredatorRate ν θ γ μ σ₂ m₁) := by rfl
@[simp, grind =] theorem logisticGammaPredatorEquil_apply (ν θ γ μ σ₂ m₁ m₂ y : ℝ) :
    logisticGammaPredatorEquil ν θ γ μ σ₂ m₁ m₂ y =
      ProbabilityTheory.gammaPDFReal (logisticGammaPredatorShape ν θ σ₂ m₁ m₂)
        (logisticGammaPredatorRate ν θ γ μ σ₂ m₁) y := by rfl

/-- Explicit prey equilibrium mean
`m₁^eq = α * (χ + 1) * m₁ / (β * m₂ + (α / K) * m₁ + α * χ)`. -/
noncomputable def logisticEquilMeanPrey (α K χ β m₁ m₂ : ℝ) : ℝ :=
  α * (χ + 1) * m₁ / (β * m₂ + (α / K) * m₁ + α * χ)
theorem logisticEquilMeanPrey_def : logisticEquilMeanPrey = fun α K χ β m₁ m₂ ↦
    α * (χ + 1) * m₁ / (β * m₂ + (α / K) * m₁ + α * χ) := by rfl
@[simp, grind =] theorem logisticEquilMeanPrey_apply (α K χ β m₁ m₂ : ℝ) :
    logisticEquilMeanPrey α K χ β m₁ m₂ =
      α * (χ + 1) * m₁ / (β * m₂ + (α / K) * m₁ + α * χ) := by rfl

/-- Explicit predator equilibrium mean `m₂^eq = ν * (θ + 1) * m₂ / (γ * (μ - m₁) + ν * θ)`. -/
noncomputable def logisticEquilMeanPredator (ν θ γ μ m₁ m₂ : ℝ) : ℝ :=
  ν * (θ + 1) * m₂ / (γ * (μ - m₁) + ν * θ)
theorem logisticEquilMeanPredator_def : logisticEquilMeanPredator = fun ν θ γ μ m₁ m₂ ↦
    ν * (θ + 1) * m₂ / (γ * (μ - m₁) + ν * θ) := by rfl
@[simp, grind =] theorem logisticEquilMeanPredator_apply (ν θ γ μ m₁ m₂ : ℝ) :
    logisticEquilMeanPredator ν θ γ μ m₁ m₂ =
      ν * (θ + 1) * m₂ / (γ * (μ - m₁) + ν * θ) := by rfl

/-- Explicit prey equilibrium variance `v₁^eq`. -/
noncomputable def logisticEquilVarPrey (α K χ β σ₁ m₁ m₂ : ℝ) : ℝ :=
  σ₁ * α * (χ + 1) * m₁ * (m₁ + m₂) / (2 * (β * m₂ + (α / K) * m₁ + α * χ) ^ 2)
theorem logisticEquilVarPrey_def : logisticEquilVarPrey = fun α K χ β σ₁ m₁ m₂ ↦
    σ₁ * α * (χ + 1) * m₁ * (m₁ + m₂) / (2 * (β * m₂ + (α / K) * m₁ + α * χ) ^ 2) := by rfl
@[simp, grind =] theorem logisticEquilVarPrey_apply (α K χ β σ₁ m₁ m₂ : ℝ) :
    logisticEquilVarPrey α K χ β σ₁ m₁ m₂ =
      σ₁ * α * (χ + 1) * m₁ * (m₁ + m₂) / (2 * (β * m₂ + (α / K) * m₁ + α * χ) ^ 2) := by rfl

/-- Explicit predator equilibrium variance `v₂^eq`. -/
noncomputable def logisticEquilVarPredator (ν θ γ μ σ₂ m₁ m₂ : ℝ) : ℝ :=
  σ₂ * ν * (θ + 1) * m₁ * m₂ / (2 * (γ * (μ - m₁) + ν * θ) ^ 2)
theorem logisticEquilVarPredator_def : logisticEquilVarPredator = fun ν θ γ μ σ₂ m₁ m₂ ↦
    σ₂ * ν * (θ + 1) * m₁ * m₂ / (2 * (γ * (μ - m₁) + ν * θ) ^ 2) := by rfl
@[simp, grind =] theorem logisticEquilVarPredator_apply (ν θ γ μ σ₂ m₁ m₂ : ℝ) :
    logisticEquilVarPredator ν θ γ μ σ₂ m₁ m₂ =
      σ₂ * ν * (θ + 1) * m₁ * m₂ / (2 * (γ * (μ - m₁) + ν * θ) ^ 2) := by rfl

/-- Positivity of all four competitive local Gamma shape and rate parameters under the logistic
admissibility conditions. -/
theorem logisticGamma_params_pos {α K χ ν θ β γ μ σ₁ σ₂ c₁Lo c₁Hi c₂Lo m₁ m₂ : ℝ}
    (hα : 0 < α) (hK : 0 < K) (hβ : 0 < β) (hγ : 0 < γ) (hν : 0 < ν)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₁_lo : c₁Lo ≤ m₁) (hm₁_hi : m₁ ≤ c₁Hi) (hm₂_lo : c₂Lo ≤ m₂)
    (hχ : max (-1) (-(β / α) * c₂Lo - (1 / K) * c₁Lo) < χ)
    (hθ : max (-1) (-(γ / ν) * (μ - c₁Hi)) < θ) :
    0 < logisticGammaPreyShape α χ σ₁ m₁ m₂ ∧ 0 < logisticGammaPreyRate α K χ β σ₁ m₁ m₂ ∧
    0 < logisticGammaPredatorShape ν θ σ₂ m₁ m₂ ∧
    0 < logisticGammaPredatorRate ν θ γ μ σ₂ m₁ := by
  have hχ1 : 0 < χ + 1 := by linarith [lt_of_le_of_lt (le_max_left _ _) hχ]
  have hχ2 : -(β / α) * c₂Lo - (1 / K) * c₁Lo < χ := lt_of_le_of_lt (le_max_right _ _) hχ
  have hθ1 : 0 < θ + 1 := by linarith [lt_of_le_of_lt (le_max_left _ _) hθ]
  have hθ2 : -(γ / ν) * (μ - c₁Hi) < θ := lt_of_le_of_lt (le_max_right _ _) hθ
  have hb₁_num : 0 < β * m₂ + (α / K) * m₁ + α * χ := by
    have hmul : α * (-(β / α) * c₂Lo - (1 / K) * c₁Lo) < α * χ := mul_lt_mul_of_pos_left hχ2 hα
    have hsimpl : α * (-(β / α) * c₂Lo - (1 / K) * c₁Lo) = -(β * c₂Lo + (α / K) * c₁Lo) := by
      field_simp [hα.ne', hK.ne']; ring
    nlinarith [div_pos hα hK]
  have hb₂_num : 0 < γ * (μ - m₁) + ν * θ := by
    have hmul : ν * (-(γ / ν) * (μ - c₁Hi)) < ν * θ := mul_lt_mul_of_pos_left hθ2 hν
    have hsimpl : ν * (-(γ / ν) * (μ - c₁Hi)) = -(γ * (μ - c₁Hi)) := by field_simp [hν.ne']
    nlinarith
  exact ⟨by rw [logisticGammaPreyShape_apply]; positivity,
    by rw [logisticGammaPreyRate_apply]; positivity,
    by rw [logisticGammaPredatorShape_apply]; positivity,
    by rw [logisticGammaPredatorRate_apply]; positivity⟩

/-- Intraspecific competition strictly widens the lower threshold on `χ`:
`-(β / α) * c₂Lo - (1 / K) * c₁Lo < -(β / α) * c₂Lo`, and whenever `(β / α) * c₂Lo < 1` there
exists an admissible `χ` for the competitive system that violates the Malthusian threshold. -/
theorem logistic_admissible_chi_strictly_wider {α K β c₁Lo c₂Lo : ℝ}
    (hK : 0 < K) (hc₁ : 0 < c₁Lo) :
    -(β / α) * c₂Lo - (1 / K) * c₁Lo < -(β / α) * c₂Lo ∧
    ((β / α) * c₂Lo < 1 →
      ∃ χ : ℝ, max (-1) (-(β / α) * c₂Lo - (1 / K) * c₁Lo) < χ ∧
        χ ≤ max (-1) (-(β / α) * c₂Lo)) := by
  have hstep : 0 < (1 / K) * c₁Lo := by positivity
  refine ⟨by linarith, fun hlt ↦ ?_⟩
  have hmax_malth : max (-1) (-(β / α) * c₂Lo) = -(β / α) * c₂Lo := max_eq_right (by linarith)
  exact ⟨-(β / α) * c₂Lo, max_lt (by linarith) (by linarith), by rw [hmax_malth]⟩

private lemma mul_rpow_sub_one {x a : ℝ} (hx : 0 < x) : x * x ^ (a - 1) = x ^ a := by
  conv_lhs => lhs; rw [← Real.rpow_one x]
  rw [← Real.rpow_add hx]; congr 1; ring

private lemma rpow_mul_self {x a : ℝ} (hx : 0 < x) : x ^ a * x = x ^ (a + 1) := by
  conv_lhs => rhs; rw [← Real.rpow_one x]
  exact (Real.rpow_add hx a 1).symm

private lemma hasDerivAt_exp_neg_mul (b x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (-(b * u))) (-b * Real.exp (-(b * x))) x := by
  have h1 : HasDerivAt (fun u : ℝ ↦ (-b) * u) (-b) x := by
    simpa using (hasDerivAt_id x).const_mul (-b)
  have heq : (fun u : ℝ ↦ Real.exp (-(b * u))) = fun u ↦ Real.exp ((-b) * u) := by
    ext u; rw [neg_mul]
  rw [heq, neg_mul]; simpa [mul_comm] using h1.exp

private lemma fpFlux_gammaPDFReal_eq_zero {σCoeff driftLin driftConst a b x : ℝ}
    (hσ : 0 < σCoeff) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x)
    (ha_eq : a = 2 * driftConst / σCoeff) (hb_eq : b = 2 * driftLin / σCoeff) :
    0 < ProbabilityTheory.gammaPDFReal a b x ∧
    fpFlux σCoeff (1 / 2) driftLin driftConst (ProbabilityTheory.gammaPDFReal a b) x = 0 := by
  refine ⟨ProbabilityTheory.gammaPDFReal_pos ha hb hx, ?_⟩
  have hev : (fun u ↦ u ^ (2 * (1 / 2 : ℝ)) * ProbabilityTheory.gammaPDFReal a b u) =ᶠ[𝓝 x]
      fun u ↦ (b ^ a / Real.Gamma a) * (u ^ a * Real.exp (-(b * u))) := by
    filter_upwards [Ioi_mem_nhds hx] with u hu
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one,
      TauCeti.Probability.gammaPDFReal_of_nonneg hu.le]
    linear_combination (b ^ a / Real.Gamma a) * Real.exp (-(b * u)) * mul_rpow_sub_one (a := a) hu
  have hd_prod : HasDerivAt (fun u : ℝ ↦ (b ^ a / Real.Gamma a) * (u ^ a * Real.exp (-(b * u))))
      ((b ^ a / Real.Gamma a) *
        (a * x ^ (a - 1) * Real.exp (-(b * x)) + x ^ a * (-b * Real.exp (-(b * x))))) x :=
    ((Real.hasDerivAt_rpow_const (p := a) (Or.inl hx.ne')).mul
      (hasDerivAt_exp_neg_mul b x)).const_mul _
  rw [fpFlux_apply, hev.deriv_eq, hd_prod.deriv, TauCeti.Probability.gammaPDFReal_of_nonneg hx.le,
    ← mul_rpow_sub_one (a := a) hx]
  have h1 : σCoeff * a = 2 * driftConst := by rw [ha_eq]; field_simp [hσ.ne']
  have h2 : σCoeff * b = 2 * driftLin := by rw [hb_eq]; field_simp [hσ.ne']
  linear_combination (b ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(b * x)) / 2) * h1 -
    (b ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(b * x)) * x / 2) * h2

/-- Strict positivity and zero-flux stationarity of the local Gamma prey quasi-equilibrium
`f₁^eq` on `(0, ∞)`. -/
theorem fpFlux_logisticGammaPreyEquil_eq_zero {α K χ β σ₁ m₁ m₂ x : ℝ}
    (hα : 0 < α) (hσ₁ : 0 < σ₁) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hx : 0 < x)
    (hχ1 : -1 < χ) (hd : 0 < β * m₂ + (α / K) * m₁ + α * χ) :
    0 < logisticGammaPreyEquil α K χ β σ₁ m₁ m₂ x ∧
    fpFlux (σ₁ * (m₁ + m₂)) (1 / 2) (β * m₂ + (α / K) * m₁ + α * χ) (α * (χ + 1) * m₁)
      (logisticGammaPreyEquil α K χ β σ₁ m₁ m₂) x = 0 := by
  have hχp : 0 < χ + 1 := by linarith
  rw [logisticGammaPreyEquil_def]
  exact fpFlux_gammaPDFReal_eq_zero (by positivity)
    (by rw [logisticGammaPreyShape_apply]; positivity)
    (by rw [logisticGammaPreyRate_apply]; positivity) hx
    (by rw [logisticGammaPreyShape_apply]; ring) (by rw [logisticGammaPreyRate_apply])

/-- Strict positivity and zero-flux stationarity of the local Gamma predator quasi-equilibrium
`f₂^eq` on `(0, ∞)`. -/
theorem fpFlux_logisticGammaPredatorEquil_eq_zero {ν θ γ μ σ₂ m₁ m₂ y : ℝ}
    (hν : 0 < ν) (hσ₂ : 0 < σ₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hy : 0 < y)
    (hθ1 : -1 < θ) (hd : 0 < γ * (μ - m₁) + ν * θ) :
    0 < logisticGammaPredatorEquil ν θ γ μ σ₂ m₁ m₂ y ∧
    fpFlux (σ₂ * m₁) (1 / 2) (γ * (μ - m₁) + ν * θ) (ν * (θ + 1) * m₂)
      (logisticGammaPredatorEquil ν θ γ μ σ₂ m₁ m₂) y = 0 := by
  have hθp : 0 < θ + 1 := by linarith
  rw [logisticGammaPredatorEquil_def]
  exact fpFlux_gammaPDFReal_eq_zero (by positivity)
    (by rw [logisticGammaPredatorShape_apply]; positivity)
    (by rw [logisticGammaPredatorRate_apply]; positivity) hy
    (by rw [logisticGammaPredatorShape_apply]; ring) (by rw [logisticGammaPredatorRate_apply])

/-- Unit mass, explicit mean, and both equivalent explicit variance formulas for the competitive
prey local Gamma quasi-equilibrium `f₁^eq`. -/
theorem logisticGammaPreyEquil_moments {α K χ β σ₁ m₁ m₂ : ℝ}
    (hα : 0 < α) (hσ₁ : 0 < σ₁) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hχ1 : -1 < χ) (hd : 0 < β * m₂ + (α / K) * m₁ + α * χ) :
    posMass (logisticGammaPreyEquil α K χ β σ₁ m₁ m₂) = 1 ∧
    posMean (logisticGammaPreyEquil α K χ β σ₁ m₁ m₂) = logisticEquilMeanPrey α K χ β m₁ m₂ ∧
    posVariance (logisticGammaPreyEquil α K χ β σ₁ m₁ m₂) =
      logisticEquilVarPrey α K χ β σ₁ m₁ m₂ ∧
    logisticEquilVarPrey α K χ β σ₁ m₁ m₂ =
      σ₁ * logisticEquilMeanPrey α K χ β m₁ m₂ * (m₁ + m₂) /
        (2 * (β * m₂ + (α / K) * m₁ + α * χ)) := by
  have hχp : 0 < χ + 1 := by linarith
  have ha : 0 < logisticGammaPreyShape α χ σ₁ m₁ m₂ := by
    rw [logisticGammaPreyShape_apply]; positivity
  have hb : 0 < logisticGammaPreyRate α K χ β σ₁ m₁ m₂ := by
    rw [logisticGammaPreyRate_apply]; positivity
  have hsum : m₁ + m₂ ≠ 0 := by linarith
  rw [logisticGammaPreyEquil_def]
  refine ⟨posMass_gammaPDFReal ha hb, ?_, ?_, ?_⟩
  · rw [posMean_gammaPDFReal ha hb, logisticGammaPreyShape_apply, logisticGammaPreyRate_apply,
      logisticEquilMeanPrey_apply]; field_simp [hσ₁.ne', hsum, hd.ne']
  · rw [posVariance_gammaPDFReal ha hb, logisticGammaPreyShape_apply, logisticGammaPreyRate_apply,
      logisticEquilVarPrey_apply]; field_simp [hσ₁.ne', hsum, hd.ne']
  · rw [logisticEquilVarPrey_apply, logisticEquilMeanPrey_apply]; field_simp [hd.ne']

/-- Unit mass, explicit mean, and both equivalent explicit variance formulas for the competitive
predator local Gamma quasi-equilibrium `f₂^eq`. -/
theorem logisticGammaPredatorEquil_moments {ν θ γ μ σ₂ m₁ m₂ : ℝ}
    (hν : 0 < ν) (hσ₂ : 0 < σ₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hθ1 : -1 < θ) (hd : 0 < γ * (μ - m₁) + ν * θ) :
    posMass (logisticGammaPredatorEquil ν θ γ μ σ₂ m₁ m₂) = 1 ∧
    posMean (logisticGammaPredatorEquil ν θ γ μ σ₂ m₁ m₂) =
      logisticEquilMeanPredator ν θ γ μ m₁ m₂ ∧
    posVariance (logisticGammaPredatorEquil ν θ γ μ σ₂ m₁ m₂) =
      logisticEquilVarPredator ν θ γ μ σ₂ m₁ m₂ ∧
    logisticEquilVarPredator ν θ γ μ σ₂ m₁ m₂ =
      σ₂ * m₁ * logisticEquilMeanPredator ν θ γ μ m₁ m₂ / (2 * (γ * (μ - m₁) + ν * θ)) := by
  have hθp : 0 < θ + 1 := by linarith
  have ha : 0 < logisticGammaPredatorShape ν θ σ₂ m₁ m₂ := by
    rw [logisticGammaPredatorShape_apply]; positivity
  have hb : 0 < logisticGammaPredatorRate ν θ γ μ σ₂ m₁ := by
    rw [logisticGammaPredatorRate_apply]; positivity
  rw [logisticGammaPredatorEquil_def]
  refine ⟨posMass_gammaPDFReal ha hb, ?_, ?_, ?_⟩
  · rw [posMean_gammaPDFReal ha hb, logisticGammaPredatorShape_apply,
      logisticGammaPredatorRate_apply, logisticEquilMeanPredator_apply]
    field_simp [hσ₂.ne', hm₁.ne', hd.ne']
  · rw [posVariance_gammaPDFReal ha hb, logisticGammaPredatorShape_apply,
      logisticGammaPredatorRate_apply, logisticEquilVarPredator_apply]
    field_simp [hσ₂.ne', hm₁.ne', hd.ne']
  · rw [logisticEquilVarPredator_apply, logisticEquilMeanPredator_apply]; field_simp [hd.ne']

/-- Polynomial moment integrability `x ^ n * gammaPDFReal a b x` on `[0, ∞)` for `a, b > 0`. -/
private lemma integrableOn_pow_mul_gammaPDFReal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * ProbabilityTheory.gammaPDFReal a b x)
      (Set.Ici (0 : ℝ)) := by
  have hint := (TauCeti.Probability.integrable_gammaMeasure_iff ha hb).mp
    (TauCeti.Probability.integrable_pow_gammaMeasure ha hb n)
  exact (hint.congr (Filter.Eventually.of_forall fun x ↦ by
    simp [smul_eq_mul, mul_comm])).integrableOn

/-- Integration-by-parts stationarity of any Gamma density matching a linear-drift Fokker–Planck
generator against `IsSubquadraticC2` test functions. -/
theorem weakGen_gammaPDFReal_eq_zero {σCoeff driftLin driftConst a b : ℝ}
    (hσ : 0 < σCoeff) (ha : 0 < a) (hb : 0 < b)
    (ha_eq : a = 2 * driftConst / σCoeff) (hb_eq : b = 2 * driftLin / σCoeff)
    {φ : ℝ → ℝ} (hφ_sub : IsSubquadraticC2 φ) :
    ∫ x in Set.Ici (0 : ℝ),
      ((σCoeff / 2) * x * deriv (deriv φ) x - (driftLin * x - driftConst) * deriv φ x) *
        ProbabilityTheory.gammaPDFReal a b x = 0 := by
  obtain ⟨hφ, C, hC⟩ := isSubquadraticC2_iff.mp hφ_sub
  set K0 : ℝ := b ^ a / Real.Gamma a
  have hK0 : 0 < K0 := div_pos (Real.rpow_pos_of_pos hb a) (Real.Gamma_pos_of_pos ha)
  let G : ℝ → ℝ := fun x ↦ (σCoeff / 2) * (K0 * x ^ a * Real.exp (-(b * x))) * deriv φ x
  let g : ℝ → ℝ := fun x ↦ ((σCoeff / 2) * x * deriv (deriv φ) x -
    (driftLin * x - driftConst) * deriv φ x) * ProbabilityTheory.gammaPDFReal a b x
  have hG_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt G (g x) x := fun x hx ↦ by
    have hx' : 0 < x := hx
    have hd_w : HasDerivAt (fun u : ℝ ↦ (σCoeff / 2) * (K0 * u ^ a * Real.exp (-(b * u))))
        ((σCoeff / 2) * (K0 * (a * x ^ (a - 1) * Real.exp (-(b * x)) +
          x ^ a * (-b * Real.exp (-(b * x)))))) x := by
      refine ((((Real.hasDerivAt_rpow_const (p := a) (Or.inl hx'.ne')).const_mul K0).mul
        (hasDerivAt_exp_neg_mul b x)).const_mul (σCoeff / 2)).congr_deriv (by ring)
    refine (hd_w.mul (hφ.differentiable_deriv_two x).hasDerivAt).congr_deriv ?_
    dsimp only [g]
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx'.le, ← mul_rpow_sub_one (a := a) hx']
    have h1 : σCoeff * a = 2 * driftConst := by rw [ha_eq]; field_simp [hσ.ne']
    have h2 : σCoeff * b = 2 * driftLin := by rw [hb_eq]; field_simp [hσ.ne']
    linear_combination (K0 * x ^ (a - 1) * Real.exp (-(b * x)) * deriv φ x / 2) * h1 -
      (K0 * x ^ (a - 1) * Real.exp (-(b * x)) * x * deriv φ x / 2) * h2
  have hG_cont0 : ContinuousWithinAt G (Set.Ici (0 : ℝ)) 0 := by
    have hexp0 : ContinuousWithinAt (fun x : ℝ ↦ Real.exp (-(b * x))) (Set.Ici 0) 0 :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousWithinAt
    exact (((continuousWithinAt_const.mul
      (Real.continuous_rpow_const ha.le).continuousWithinAt).mul hexp0).const_mul
        (σCoeff / 2)).mul (hφ.continuous_deriv (by norm_num)).continuousWithinAt
  have hG_top : Tendsto G atTop (𝓝 0) := by
    have hbase : Tendsto (fun x : ℝ ↦ (|σCoeff / 2| * K0 * max C 0) *
        (x ^ a * Real.exp (-b * x) + x ^ (a + 1) * Real.exp (-b * x))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a b hb).add
        (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a + 1) b hb)).const_mul
        (|σCoeff / 2| * K0 * max C 0)
    refine squeeze_zero_norm' ?_ hbase
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hd_bd : |deriv φ x| ≤ max C 0 * (1 + x) := by
      nlinarith [(hC x hx0.le).2.1, le_max_left C 0]
    rw [Real.norm_eq_abs]; dsimp only [G]
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hK0,
      abs_of_pos (Real.rpow_pos_of_pos hx0 a), abs_of_pos (Real.exp_pos _), ← neg_mul]
    exact (mul_le_mul_of_nonneg_left hd_bd (by positivity)).trans_eq
      (by rw [← rpow_mul_self hx0]; ring)
  have hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) := by
    set M : ℝ := (|σCoeff / 2| + |driftLin| + |driftConst|) * max C 0
    have h0 : IntegrableOn (fun x : ℝ ↦ 1 * ProbabilityTheory.gammaPDFReal a b x) (Set.Ioi 0) :=
      ((integrableOn_pow_mul_gammaPDFReal ha hb 0).mono_set Set.Ioi_subset_Ici_self).congr_fun
        (fun x _ ↦ by simp) measurableSet_Ioi
    have h1 : IntegrableOn (fun x : ℝ ↦ x * ProbabilityTheory.gammaPDFReal a b x) (Set.Ioi 0) :=
      ((integrableOn_pow_mul_gammaPDFReal ha hb 1).mono_set Set.Ioi_subset_Ici_self).congr_fun
        (fun x _ ↦ by simp) measurableSet_Ioi
    have h2 : IntegrableOn (fun x : ℝ ↦ x ^ 2 * ProbabilityTheory.gammaPDFReal a b x)
        (Set.Ioi 0) :=
      (integrableOn_pow_mul_gammaPDFReal ha hb 2).mono_set Set.Ioi_subset_Ici_self
    have hcd1 : Continuous (deriv φ) := hφ.continuous_deriv (by norm_num)
    have hcd2 : Continuous (deriv (deriv φ)) :=
      ((contDiff_succ_iff_deriv (n := 1)).mp hφ).2.2.continuous_deriv (by norm_num)
    refine (((h0.add (h1.const_mul 2)).add h2).const_mul M).mono'
      ((((continuous_const.mul continuous_id).mul hcd2).sub
        (((continuous_const.mul continuous_id).sub continuous_const).mul hcd1)).measurable.mul
          (ProbabilityTheory.measurable_gammaPDFReal a b)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 ≤ x := le_of_lt hx
    have hpdf_nn := ProbabilityTheory.gammaPDFReal_nonneg ha hb x
    have hd1 : |deriv φ x| ≤ max C 0 * (1 + x) := by nlinarith [(hC x hx0).2.1, le_max_left C 0]
    have hd2 : |deriv (deriv φ) x| ≤ max C 0 := (hC x hx0).2.2.trans (le_max_left C 0)
    rw [Real.norm_eq_abs]; dsimp only [g]; rw [abs_mul, abs_of_nonneg hpdf_nn]
    have htri : |driftLin * x - driftConst| ≤ |driftLin| * x + |driftConst| :=
      (abs_sub _ _).trans_eq (by rw [abs_mul, abs_of_nonneg hx0])
    have hsub := abs_sub ((σCoeff / 2) * x * deriv (deriv φ) x)
      ((driftLin * x - driftConst) * deriv φ x)
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hx0] at hsub
    have hcoef :
        |(σCoeff / 2) * x * deriv (deriv φ) x - (driftLin * x - driftConst) * deriv φ x| ≤
          M * (1 + 2 * x + x ^ 2) := by
      refine hsub.trans ((add_le_add (mul_le_mul_of_nonneg_left hd2 (by positivity))
        (mul_le_mul htri hd1 (abs_nonneg _) (by positivity))).trans ?_)
      have hlin : |σCoeff / 2| * x + |driftLin| * (x + x ^ 2) + |driftConst| * (1 + x) ≤
          (|σCoeff / 2| + |driftLin| + |driftConst|) * (1 + 2 * x + x ^ 2) := by
        nlinarith [abs_nonneg (σCoeff / 2), abs_nonneg driftLin, abs_nonneg driftConst,
          sq_nonneg x]
      calc |σCoeff / 2| * x * max C 0 + (|driftLin| * x + |driftConst|) * (max C 0 * (1 + x))
          = max C 0 * (|σCoeff / 2| * x + |driftLin| * (x + x ^ 2) + |driftConst| * (1 + x)) := by
            ring
        _ ≤ max C 0 * ((|σCoeff / 2| + |driftLin| + |driftConst|) * (1 + 2 * x + x ^ 2)) :=
            mul_le_mul_of_nonneg_left hlin (le_max_right C 0)
        _ = M * (1 + 2 * x + x ^ 2) := by dsimp only [M]; ring
    exact (mul_le_mul_of_nonneg_right hcoef hpdf_nn).trans_eq (by simp only [Pi.add_apply]; ring)
  rw [integral_Ici_eq_integral_Ioi]
  have heval := integral_Ioi_of_hasDerivAt_of_tendsto hG_cont0 hG_deriv hg_int hG_top
  have hG0 : G 0 = 0 := by simp [G, Real.zero_rpow ha.ne']
  rw [hG0, sub_zero] at heval; exact heval

/-- Unit-mass zero-flux uniqueness on `(0, ∞)` at `p = 1 / 2`: any unit-mass density `f` whose
product `u ↦ u * f u` is differentiable on `(0, ∞)` and annihilates `fpFlux` on `(0, ∞)` agrees
pointwise on `(0, ∞)` with `ProbabilityTheory.gammaPDFReal a b`. -/
theorem eq_gammaPDFReal_of_fpFlux_eq_zero {σCoeff driftLin driftConst a b : ℝ} {f : ℝ → ℝ}
    (hσ : 0 < σCoeff) (hdl : 0 < driftLin) (hdc : 0 < driftConst)
    (ha_eq : a = 2 * driftConst / σCoeff) (hb_eq : b = 2 * driftLin / σCoeff)
    (hf_diff : DifferentiableOn ℝ (fun u ↦ u ^ (2 * (1 / 2 : ℝ)) * f u) (Set.Ioi 0))
    (hmass : posMass f = 1)
    (hflux : ∀ x > 0, fpFlux σCoeff (1 / 2) driftLin driftConst f x = 0) :
    ∀ x > 0, f x = ProbabilityTheory.gammaPDFReal a b x := by
  have ha : 0 < a := by rw [ha_eq]; positivity
  have hb : 0 < b := by rw [hb_eq]; positivity
  let g : ℝ → ℝ := ProbabilityTheory.gammaPDFReal a b
  let F : ℝ → ℝ := fun u ↦ u * f u
  let G : ℝ → ℝ := fun u ↦ u * g u
  have hpow1 : ∀ u : ℝ, u ^ (2 * (1 / 2 : ℝ)) = u := fun u ↦ by
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
  have hF_diff : DifferentiableOn ℝ F (Set.Ioi 0) :=
    hf_diff.congr fun u _ ↦ by dsimp only [F]; rw [hpow1 u]
  have hG_pos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < G x := fun x hx ↦
    mul_pos hx (ProbabilityTheory.gammaPDFReal_pos ha hb hx)
  have hF_deriv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt F (-(2 * (driftLin * x - driftConst) / (σCoeff * x)) * F x) x := fun x hx ↦ by
    have hx' : 0 < x := hx
    have hdx : DifferentiableAt ℝ F x := hF_diff.differentiableAt (Ioi_mem_nhds hx')
    have heq_F : (fun u ↦ u ^ (2 * (1 / 2 : ℝ)) * f u) = F := funext fun u ↦ by
      dsimp only [F]; rw [hpow1 u]
    have hfl := hflux x hx'
    rw [fpFlux_apply, heq_F] at hfl
    have hd_eq : deriv F x = -(2 * (driftLin * x - driftConst) / (σCoeff * x)) * F x := by
      dsimp only [F]
      have hmul : σCoeff / 2 * deriv F x + (driftLin * x - driftConst) * f x = 0 := hfl
      have hσ_ne : σCoeff ≠ 0 := hσ.ne'
      have hx_ne : x ≠ 0 := hx'.ne'
      field_simp [hσ_ne, hx_ne]
      linarith
    exact hd_eq ▸ hdx.hasDerivAt
  have hG_deriv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt G (-(2 * (driftLin * x - driftConst) / (σCoeff * x)) * G x) x := fun x hx ↦ by
    have hx' : 0 < x := hx
    have hfg := fpFlux_gammaPDFReal_eq_zero hσ ha hb hx' ha_eq hb_eq
    have hev : G =ᶠ[𝓝 x] fun u ↦ (b ^ a / Real.Gamma a) * (u ^ a * Real.exp (-(b * u))) := by
      filter_upwards [Ioi_mem_nhds hx'] with u hu
      dsimp only [G, g]
      rw [TauCeti.Probability.gammaPDFReal_of_nonneg hu.le]
      linear_combination (b ^ a / Real.Gamma a) * Real.exp (-(b * u)) * mul_rpow_sub_one (a := a) hu
    have hd_prod : HasDerivAt (fun u ↦ (b ^ a / Real.Gamma a) * (u ^ a * Real.exp (-(b * u))))
        ((b ^ a / Real.Gamma a) *
          (a * x ^ (a - 1) * Real.exp (-(b * x)) + x ^ a * (-b * Real.exp (-(b * x))))) x :=
      ((Real.hasDerivAt_rpow_const (p := a) (Or.inl hx'.ne')).mul
        (hasDerivAt_exp_neg_mul b x)).const_mul _
    have hd_G := hev.hasDerivAt_iff.mpr hd_prod
    have hfl := hfg.2
    have heq_G : (fun u ↦ u ^ (2 * (1 / 2 : ℝ)) * g u) = G := funext fun u ↦ by
      dsimp only [G, g]; rw [hpow1 u]
    rw [fpFlux_apply, heq_G] at hfl
    have hd_eq : deriv G x = -(2 * (driftLin * x - driftConst) / (σCoeff * x)) * G x := by
      dsimp only [G, g] at hfl ⊢
      have hσ_ne : σCoeff ≠ 0 := hσ.ne'
      have hx_ne : x ≠ 0 := hx'.ne'
      field_simp [hσ_ne, hx_ne]
      linarith
    exact hd_eq ▸ hd_G.differentiableAt.hasDerivAt
  have hQ_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun u ↦ F u / G u) 0 x := fun x hx ↦ by
    have hd := (hF_deriv x hx).div (hG_deriv x hx) (hG_pos x hx).ne'
    refine hd.congr_deriv ?_
    ring
  have hQ_diff : DifferentiableOn ℝ (fun u ↦ F u / G u) (Set.Ioi 0) :=
    fun x hx ↦ (hQ_deriv x hx).differentiableAt.differentiableWithinAt
  have hQ_eq0 : Set.EqOn (deriv (fun u ↦ F u / G u)) 0 (Set.Ioi 0) :=
    fun x hx ↦ (hQ_deriv x hx).deriv
  obtain ⟨c, hc⟩ := IsOpen.exists_is_const_of_deriv_eq_zero isOpen_Ioi isPreconnected_Ioi
    hQ_diff hQ_eq0
  have hf_eq : ∀ x ∈ Set.Ioi (0 : ℝ), f x = c * g x := fun x hx ↦ by
    have hFG : F x / G x = c := hc x hx
    have hGx_ne : G x ≠ 0 := (hG_pos x hx).ne'
    have hF_eq : F x = c * G x := (div_eq_iff hGx_ne).mp hFG
    dsimp only [F, G] at hF_eq
    exact mul_left_cancel₀ (ne_of_gt hx) (by linarith)
  have hc_eq : c = 1 := by
    have hmf : 1 = ∫ x in Set.Ioi (0 : ℝ), f x := by
      rw [← integral_Ici_eq_integral_Ioi, ← posMass_apply, hmass]
    have hmg : ∫ x in Set.Ioi (0 : ℝ), g x = 1 := by
      rw [← integral_Ici_eq_integral_Ioi, ← posMass_apply]; exact posMass_gammaPDFReal ha hb
    have hint : ∫ x in Set.Ioi (0 : ℝ), f x = c * ∫ x in Set.Ioi (0 : ℝ), g x := by
      rw [setIntegral_congr_fun measurableSet_Ioi (g := fun x ↦ c * g x) hf_eq,
        integral_const_mul]
    rw [← hmf, hmg, mul_one] at hint; exact hint.symm
  intro x hx
  rw [hf_eq x hx, hc_eq, one_mul]

/-- Uniqueness of the competitive prey local Gamma quasi-equilibrium `f₁^eq` on `(0, ∞)` among
unit-mass densities satisfying `fpFlux = 0` on `(0, ∞)`. -/
theorem eq_logisticGammaPreyEquil_of_fpFlux_eq_zero {α K χ β σ₁ m₁ m₂ : ℝ} {f₁ : ℝ → ℝ}
    (hα : 0 < α) (hσ₁ : 0 < σ₁) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hχ1 : -1 < χ)
    (hd : 0 < β * m₂ + (α / K) * m₁ + α * χ)
    (hf₁_diff : DifferentiableOn ℝ (fun u ↦ u ^ (2 * (1 / 2 : ℝ)) * f₁ u) (Set.Ioi 0))
    (hmass : posMass f₁ = 1)
    (hflux : ∀ x > 0, fpFlux (σ₁ * (m₁ + m₂)) (1 / 2) (β * m₂ + (α / K) * m₁ + α * χ)
      (α * (χ + 1) * m₁) f₁ x = 0) :
    ∀ x > 0, f₁ x = logisticGammaPreyEquil α K χ β σ₁ m₁ m₂ x := by
  have hχp : 0 < χ + 1 := by linarith
  intro x hx
  rw [logisticGammaPreyEquil_apply]
  exact eq_gammaPDFReal_of_fpFlux_eq_zero (by positivity) hd (by positivity)
    (by rw [logisticGammaPreyShape_apply]; ring) (by rw [logisticGammaPreyRate_apply])
    hf₁_diff hmass hflux x hx

/-- Uniqueness of the competitive predator local Gamma quasi-equilibrium `f₂^eq` on `(0, ∞)` among
unit-mass densities satisfying `fpFlux = 0` on `(0, ∞)`. -/
theorem eq_logisticGammaPredatorEquil_of_fpFlux_eq_zero {ν θ γ μ σ₂ m₁ m₂ : ℝ} {f₂ : ℝ → ℝ}
    (hν : 0 < ν) (hσ₂ : 0 < σ₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hθ1 : -1 < θ)
    (hd : 0 < γ * (μ - m₁) + ν * θ)
    (hf₂_diff : DifferentiableOn ℝ (fun u ↦ u ^ (2 * (1 / 2 : ℝ)) * f₂ u) (Set.Ioi 0))
    (hmass : posMass f₂ = 1)
    (hflux : ∀ y > 0, fpFlux (σ₂ * m₁) (1 / 2) (γ * (μ - m₁) + ν * θ)
      (ν * (θ + 1) * m₂) f₂ y = 0) :
    ∀ y > 0, f₂ y = logisticGammaPredatorEquil ν θ γ μ σ₂ m₁ m₂ y := by
  have hθp : 0 < θ + 1 := by linarith
  intro y hy
  rw [logisticGammaPredatorEquil_apply]
  exact eq_gammaPDFReal_of_fpFlux_eq_zero (by positivity) hd (by positivity)
    (by rw [logisticGammaPredatorShape_apply]; ring) (by rw [logisticGammaPredatorRate_apply])
    hf₂_diff hmass hflux y hy

end Papers.arxiv_2502_04160

end
