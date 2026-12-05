module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manh Hong Duong, Fabian Spill, Blaine van
   Rensburg, "Eco-evolutionary dynamics of a trait-structured predator-prey model",
   arXiv:2501.07379, https://arxiv.org/abs/2501.07379. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.Topology.CompactOpen
public import Papers.arxiv_2501_07379.Defs
public import Papers.arxiv_2501_07379.MeasureConvergence
public import Papers.arxiv_2501_07379.PredatorPreyBootstrap
public import Papers.arxiv_2501_07379.PredatorPreyGlobal
public import Papers.arxiv_2501_07379.PredatorPreySteps

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2501_07379.GaussianWasserstein
import Papers.arxiv_2501_07379.KPPLemma
import Papers.arxiv_2501_07379.SecondMomentBounds
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

/-!
# Reduced Predator-Prey Main Asymptotic Theorems

This module formalizes the main asymptotic convergence results for the reduced trait-structured
predator-prey evolution problem in `arXiv:2501.07379` (*Eco-evolutionary dynamics of
trait-structured, sexually reproducing interacting populations with time-dependent birth and
mortality rates*, by Manh Hong Duong, Fabian Spill, and Blaine van Rensburg), under standard Lean
axioms.

## Main definitions and results

* `predatorPreyLimitOptTrait`, `predatorPreyLimitMort`,
  `deriv_predatorPreyLimitMort_eq_effGrad`: shifted-coordinate limiting optimum trajectory `X₀` and
  limiting mortality `m₀`, proving `-∂ₓ m₀(Z̃₀(t) - X₀(t), t) = -predatorPreyEffGrad (Z₀ t)`.
* `IsLimitingPredatorPreyTrait`, `limitingPredatorPreyTrait_unique`,
  `exists_isLimitingPredatorPreyTrait`: well-posedness and global `[0, ∞)` uniqueness of the
  limiting autonomous trait ODE `Z₀'(t) = -Φ(Z₀(t))`.
* `theorem_predatorPrey_wasserstein`: global-in-time uniform `W₁` Gaussian approximation
  `sup_{t ≥ 0} W₁(q_{1,ε}(t), N(Z₀(t), ε²)) ≤ K (W₁(q_{1,ε}(0), N(x₀, ε²)) + ε ^ (1 - θ))`.
* `theorem_predatorPrey_population_rate`: quantitative boundary-layer population convergence rate
  `|ρ_{1,ε}(t) - I_fn (Z₀ t)| ≤ K_ρ ε ^ (1 - θ)` on `[ε ^ β, ∞)` for any `β < 2` (hence in
  particular `β ∈ (1, 2)`).
* `theorem_predatorPrey_measure_convergence`, `theorem_predatorPrey_main`: compact-open weak
  convergence of continuous finite-measure curves in `C((0, ∞), FiniteMeasure ℝ)` to
  `t ↦ I_fn(Z₀(t)) δ_{Z₀(t)}` and unified statement of Theorem 2.
-/

public section

namespace Papers.arxiv_2501_07379

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

/-! ### 1. Limiting Mortality, Moving Optimum, and Uniqueness of the Limiting Trait ODE -/

/-- Limiting moving optimum trait `X₀(t) = x_m (I_fn (Z₀ t)) (f (Z₀ t)) - x_m (I_fn x₀) (f x₀)`
in shifted coordinates. -/
noncomputable def predatorPreyLimitOptTrait (f I_fn : ℝ → ℝ) (x_m : ℝ → ℝ → ℝ)
    (Z₀ : ℝ → ℝ) (x₀ t : ℝ) : ℝ :=
  x_m (I_fn (Z₀ t)) (f (Z₀ t)) - x_m (I_fn x₀) (f x₀)

/-- Unapplied definitional equality for `predatorPreyLimitOptTrait`. -/
theorem predatorPreyLimitOptTrait_def :
    predatorPreyLimitOptTrait = fun f I_fn x_m Z₀ x₀ t ↦
      x_m (I_fn (Z₀ t)) (f (Z₀ t)) - x_m (I_fn x₀) (f x₀) := by
  rfl

/-- Pointwise evaluation of `predatorPreyLimitOptTrait`. -/
@[simp]
theorem predatorPreyLimitOptTrait_apply (f I_fn : ℝ → ℝ) (x_m : ℝ → ℝ → ℝ)
    (Z₀ : ℝ → ℝ) (x₀ t : ℝ) :
    predatorPreyLimitOptTrait f I_fn x_m Z₀ x₀ t =
      x_m (I_fn (Z₀ t)) (f (Z₀ t)) - x_m (I_fn x₀) (f x₀) := by
  rfl

/-- Vanishing of `predatorPreyLimitOptTrait` at `t = 0` when `Z₀ 0 = x₀`. -/
theorem predatorPreyLimitOptTrait_zero {f I_fn : ℝ → ℝ} {x_m : ℝ → ℝ → ℝ} {Z₀ : ℝ → ℝ} {x₀ : ℝ}
    (h0 : Z₀ 0 = x₀) :
    predatorPreyLimitOptTrait f I_fn x_m Z₀ x₀ 0 = 0 := by
  simp [predatorPreyLimitOptTrait_apply, h0]

/-- Limiting mortality function `m₀(x, t)` in shifted coordinates, evaluating both
`predationFactor` and `δ` at `x + x_m (I_fn (Z₀ t)) (f (Z₀ t))`. -/
noncomputable def predatorPreyLimitMort (f δ I_fn : ℝ → ℝ) (x_m : ℝ → ℝ → ℝ)
    (h : ℝ) (Z₀ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (predationFactor f h (x + x_m (I_fn (Z₀ t)) (f (Z₀ t))) (I_fn (Z₀ t)) (f (Z₀ t)) -
    δ (x + x_m (I_fn (Z₀ t)) (f (Z₀ t)))) * I_fn (Z₀ t)

/-- Unapplied definitional equality for `predatorPreyLimitMort`. -/
theorem predatorPreyLimitMort_def :
    predatorPreyLimitMort = fun f δ I_fn x_m h Z₀ x t ↦
      (predationFactor f h (x + x_m (I_fn (Z₀ t)) (f (Z₀ t))) (I_fn (Z₀ t)) (f (Z₀ t)) -
        δ (x + x_m (I_fn (Z₀ t)) (f (Z₀ t)))) * I_fn (Z₀ t) := by
  rfl

/-- Pointwise evaluation of `predatorPreyLimitMort`. -/
@[simp]
theorem predatorPreyLimitMort_apply (f δ I_fn : ℝ → ℝ) (x_m : ℝ → ℝ → ℝ)
    (h : ℝ) (Z₀ : ℝ → ℝ) (x t : ℝ) :
    predatorPreyLimitMort f δ I_fn x_m h Z₀ x t =
      (predationFactor f h (x + x_m (I_fn (Z₀ t)) (f (Z₀ t))) (I_fn (Z₀ t)) (f (Z₀ t)) -
        δ (x + x_m (I_fn (Z₀ t)) (f (Z₀ t)))) * I_fn (Z₀ t) := by
  rfl

/-- Equivalence of the shifted limiting mortality gradient `-∂ₓ m₀(Z̃₀(t) - X₀(t), t)` (with
`Z̃₀(t) = Z₀(t) - x_m (I_fn x₀) (f x₀)`) and `-predatorPreyEffGrad f δ I_fn h (Z₀ t)`. -/
theorem deriv_predatorPreyLimitMort_eq_effGrad
    {f δ I_fn : ℝ → ℝ} {x_m : ℝ → ℝ → ℝ} {h : ℝ} {Z₀ : ℝ → ℝ} {x₀ t : ℝ}
    (hf1 : DifferentiableAt ℝ f (Z₀ t)) (hδ1 : DifferentiableAt ℝ δ (Z₀ t)) :
    deriv (fun x ↦ predatorPreyLimitMort f δ I_fn x_m h Z₀ x t)
        ((Z₀ t - x_m (I_fn x₀) (f x₀)) - predatorPreyLimitOptTrait f I_fn x_m Z₀ x₀ t) =
      predatorPreyEffGrad f δ I_fn h (Z₀ t) := by
  let c : ℝ := x_m (I_fn (Z₀ t)) (f (Z₀ t))
  let y₀ : ℝ :=
    (Z₀ t - x_m (I_fn x₀) (f x₀)) - predatorPreyLimitOptTrait f I_fn x_m Z₀ x₀ t
  have hy₀ : y₀ + c = Z₀ t := by dsimp [y₀, c]; simp only [predatorPreyLimitOptTrait_apply]; ring
  let g : ℝ → ℝ := fun z ↦ predationFactor f h z (I_fn (Z₀ t)) (f (Z₀ t)) - δ z
  have hg_d : HasDerivAt g (deriv g (Z₀ t)) (Z₀ t) := by
    have hp : DifferentiableAt ℝ
        (fun z ↦ predationFactor f h z (I_fn (Z₀ t)) (f (Z₀ t))) (Z₀ t) := by
      have heq : (fun z ↦ predationFactor f h z (I_fn (Z₀ t)) (f (Z₀ t))) =
          fun z ↦ f z * f (Z₀ t) / (1 + h * f (Z₀ t) * I_fn (Z₀ t)) ^ 2 := by
        ext z; rw [predationFactor_apply]
      rw [heq]; exact ((hf1.mul_const _).div_const _)
    exact (hp.sub hδ1).hasDerivAt
  have hshift : HasDerivAt (fun x ↦ g (x + c) * I_fn (Z₀ t))
      (deriv g (Z₀ t) * I_fn (Z₀ t)) y₀ := by
    have hg' : HasDerivAt g (deriv g (Z₀ t)) (y₀ + c) := by rw [hy₀]; exact hg_d
    have hadd : HasDerivAt (fun x : ℝ ↦ x + c) 1 y₀ := by
      simpa only [id_eq] using (hasDerivAt_id y₀).add_const c
    refine (((hg'.comp y₀ hadd).mul_const (I_fn (Z₀ t))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    ring
  rw [show (fun x ↦ predatorPreyLimitMort f δ I_fn x_m h Z₀ x t) = fun x ↦ g (x + c) * I_fn (Z₀ t)
    from rfl]
  exact hshift.deriv.trans (predatorPreyEffGrad_apply f δ I_fn h (Z₀ t)).symm

/-- Limiting autonomous trait ODE predicate keeping `Z₀ t` inside `(x_star - L₁, x_star + L₁)`
for all `t ≥ 0`. -/
def IsLimitingPredatorPreyTrait (h x_star L₁ x₀ : ℝ) (f δ I_fn Z₀ : ℝ → ℝ) : Prop :=
  Z₀ 0 = x₀ ∧ ContinuousOn Z₀ (Set.Ici 0) ∧
  (∀ t ≥ 0, Z₀ t ∈ Set.Ioo (x_star - L₁) (x_star + L₁)) ∧
  (∀ t ≥ 0, HasDerivWithinAt Z₀ (-predatorPreyEffGrad f δ I_fn h (Z₀ t)) (Set.Ici 0) t)

/-- Unapplied definitional equality for `IsLimitingPredatorPreyTrait`. -/
theorem isLimitingPredatorPreyTrait_def :
    IsLimitingPredatorPreyTrait = fun h x_star L₁ x₀ f δ I_fn Z₀ ↦
      Z₀ 0 = x₀ ∧ ContinuousOn Z₀ (Set.Ici 0) ∧
      (∀ t ≥ 0, Z₀ t ∈ Set.Ioo (x_star - L₁) (x_star + L₁)) ∧
      (∀ t ≥ 0, HasDerivWithinAt Z₀ (-predatorPreyEffGrad f δ I_fn h (Z₀ t)) (Set.Ici 0) t) := by
  rfl

/-- Logical characterization of `IsLimitingPredatorPreyTrait`. -/
@[simp]
theorem isLimitingPredatorPreyTrait_iff {h x_star L₁ x₀ : ℝ} {f δ I_fn Z₀ : ℝ → ℝ} :
    IsLimitingPredatorPreyTrait h x_star L₁ x₀ f δ I_fn Z₀ ↔
      Z₀ 0 = x₀ ∧ ContinuousOn Z₀ (Set.Ici 0) ∧
      (∀ t ≥ 0, Z₀ t ∈ Set.Ioo (x_star - L₁) (x_star + L₁)) ∧
      (∀ t ≥ 0, HasDerivWithinAt Z₀ (-predatorPreyEffGrad f δ I_fn h (Z₀ t)) (Set.Ici 0) t) :=
  Iff.rfl

/-- In shifted coordinates `Z̃₀(t) = Z₀(t) - x_m (I_fn x₀) (f x₀)`, any solution `Z₀` of
`IsLimitingPredatorPreyTrait` satisfies the shifted limiting ODE
`Z̃₀'(t) = -∂ₓ m₀(Z̃₀(t) - X₀(t), t)` on `[0, ∞)`. -/
theorem hasDerivWithinAt_shifted_limitingPredatorPreyTrait
    {r₁ κ₁ h κ_star x_star L₁ x₀ : ℝ} {f δ I_fn Z₀ : ℝ → ℝ} {x_m : ℝ → ℝ → ℝ}
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ)
    (hZ₀ : IsLimitingPredatorPreyTrait h x_star L₁ x₀ f δ I_fn Z₀) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ Z₀ s - x_m (I_fn x₀) (f x₀))
      (-deriv (fun x ↦ predatorPreyLimitMort f δ I_fn x_m h Z₀ x t)
        ((Z₀ t - x_m (I_fn x₀) (f x₀)) - predatorPreyLimitOptTrait f I_fn x_m Z₀ x₀ t))
      (Set.Ici 0) t := by
  rcases hasPredatorPreyRateRegularity_iff.mp hreg with ⟨_, _, _, _, hf3, hδ3, _, _⟩
  rw [deriv_predatorPreyLimitMort_eq_effGrad ((hf3.differentiable (by simp)) (Z₀ t))
    ((hδ3.differentiable (by simp)) (Z₀ t))]
  exact (hZ₀.2.2.2 t ht).sub_const _

/-- Global uniqueness of `IsLimitingPredatorPreyTrait` on `[0, ∞)` under
`HasPredatorPreyConvexity`. -/
theorem limitingPredatorPreyTrait_unique
    {h x_star L₁ L₂ L₃ A₀ A_Φ x₀ : ℝ} {f δ I_fn : ℝ → ℝ} {x_m : ℝ → ℝ → ℝ}
    {Z₁ Z₂ : ℝ → ℝ}
    (hconv : HasPredatorPreyConvexity h x_star L₁ L₂ L₃ A₀ A_Φ f δ I_fn x_m)
    (hZ₁ : IsLimitingPredatorPreyTrait h x_star L₁ x₀ f δ I_fn Z₁)
    (hZ₂ : IsLimitingPredatorPreyTrait h x_star L₁ x₀ f δ I_fn Z₂) :
    ∀ t ≥ 0, Z₁ t = Z₂ t := by
  rcases isLimitingPredatorPreyTrait_iff.mp hZ₁ with ⟨h1_0, h1_c, h1_mem, h1_d⟩
  rcases isLimitingPredatorPreyTrait_iff.mp hZ₂ with ⟨h2_0, h2_c, h2_mem, h2_d⟩
  intro t ht
  have hsub := predatorPreyMean_sub_le_of_rem (T := t) (E_rem := 0)
    (rem₁ := fun _ ↦ 0) (rem₂ := fun _ ↦ 0) ht hconv le_rfl
    (h1_c.mono Icc_subset_Ici_self) (h2_c.mono Icc_subset_Ici_self)
    (fun s hs ↦ h1_mem s hs.1) (fun s hs ↦ h2_mem s hs.1)
    (fun s hs ↦ by simpa only [add_zero] using h1_d s hs.1)
    (fun s hs ↦ by simpa only [add_zero] using h2_d s hs.1)
    (fun _ _ ↦ by simp) ⟨ht, le_rfl⟩
  rw [h1_0, h2_0, sub_self, abs_zero, zero_mul, zero_div, zero_mul, add_zero] at hsub
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hsub)

/-- Exponential convergence `|Z₀ t - x_star| ≤ |x₀ - x_star| * Real.exp (-A_Φ * t)` for any
solution of `IsLimitingPredatorPreyTrait` under `HasPredatorPreyEquilibrium` and
`HasPredatorPreyConvexity`. -/
theorem IsLimitingPredatorPreyTrait.abs_sub_x_star_le
    {r₁ κ₁ h x_star L₁ G_star I_L I_U L₂ L₃ A₀ A_Φ x₀ : ℝ}
    {f δ I_fn Z₀ : ℝ → ℝ} {x_m : ℝ → ℝ → ℝ}
    (heq : HasPredatorPreyEquilibrium r₁ κ₁ h x_star L₁ G_star I_L I_U f δ I_fn)
    (hconv : HasPredatorPreyConvexity h x_star L₁ L₂ L₃ A₀ A_Φ f δ I_fn x_m)
    (hZ₀ : IsLimitingPredatorPreyTrait h x_star L₁ x₀ f δ I_fn Z₀) {t : ℝ} (ht : 0 ≤ t) :
    |Z₀ t - x_star| ≤ |x₀ - x_star| * Real.exp (-A_Φ * t) := by
  rcases isLimitingPredatorPreyTrait_iff.mp hZ₀ with ⟨h0, hc, hmem, hd⟩
  have hsub := predatorPreyMean_sub_x_star_le (T := t) (E_rem := 0) (rem := fun _ ↦ 0)
    ht heq hconv le_rfl (hc.mono Icc_subset_Ici_self) (fun s hs ↦ hmem s hs.1)
    (fun s hs ↦ by simpa only [add_zero] using hd s hs.1) (fun _ _ ↦ by simp) ⟨ht, le_rfl⟩
  simpa only [h0, zero_div, zero_mul, add_zero] using hsub

/-- Existence, uniqueness, and exponential stability for `IsLimitingPredatorPreyTrait` under
`HasPredatorPreyRateRegularity`, `HasPredatorPreyEquilibrium`, and
`HasPredatorPreyConvexity`. -/
theorem exists_isLimitingPredatorPreyTrait
    {r₁ κ₁ h κ_star x_star L₁ G_star I_L I_U L₂ L₃ A₀ A_Φ x₀ : ℝ}
    {f δ I_fn : ℝ → ℝ} {x_m : ℝ → ℝ → ℝ}
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ)
    (heq : HasPredatorPreyEquilibrium r₁ κ₁ h x_star L₁ G_star I_L I_U f δ I_fn)
    (hconv : HasPredatorPreyConvexity h x_star L₁ L₂ L₃ A₀ A_Φ f δ I_fn x_m)
    (hx₀ : x₀ ∈ Set.Ioo (x_star - L₁) (x_star + L₁)) :
    ∃ Z₀ : ℝ → ℝ,
      IsLimitingPredatorPreyTrait h x_star L₁ x₀ f δ I_fn Z₀ ∧
      (∀ Z, IsLimitingPredatorPreyTrait h x_star L₁ x₀ f δ I_fn Z → ∀ t ≥ 0, Z t = Z₀ t) ∧
      (∀ t ≥ 0, |Z₀ t - x_star| ≤ |x₀ - x_star| * Real.exp (-A_Φ * t)) := by
  obtain ⟨Z₀, h0, hc, hmem, hd, hexp⟩ :=
    exists_predatorPreyLimitingTrait hreg heq hconv hx₀
  have hZ₀ : IsLimitingPredatorPreyTrait h x_star L₁ x₀ f δ I_fn Z₀ := ⟨h0, hc, hmem, hd⟩
  exact ⟨Z₀, hZ₀, fun _ hZ t ht ↦ limitingPredatorPreyTrait_unique hconv hZ hZ₀ t ht, hexp⟩

/-! ### 2. Global-in-Time `W₁` Gaussian Approximation for Predator-Prey -/

private lemma integrable_sq_sub_mean_mul_traitDist_pp
    {ε r₁ κ₁ h : ℝ} {f δ n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x ↦ (x - meanTrait (traitDist n) t) ^ 2 * traitDist n x t) := by
  have hss := isPredatorPreySolution_iff_isSingleSpeciesSolution.mp hsol
  let M₁ := meanTrait (traitDist n) t
  have hq_nn := traitDist_nonneg hss ht
  have hq0 := integrable_traitDist hss ht
  have hdom := ((integrable_pow_abs_mul_traitDist hss 2 ht).const_mul 2).add
    (hq0.const_mul (2 * M₁ ^ 2))
  refine hdom.mono'
    (((continuous_id.sub continuous_const).pow 2).aestronglyMeasurable.mul hq0.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hq_nn x))]
  have hsq : (x - M₁) ^ 2 ≤ 2 * |x| ^ 2 + 2 * M₁ ^ 2 := by
    rw [sq_abs]; nlinarith [sq_nonneg (x + M₁)]
  dsimp only [Pi.add_apply]
  linarith [mul_le_mul_of_nonneg_right hsq (hq_nn x)]

private lemma hasFiniteMoment_two_traitMeasure_pp
    {ε r₁ κ₁ h : ℝ} {f δ n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n) {t : ℝ} (ht : 0 ≤ t) :
    TauCeti.HasFiniteMoment 2 (traitMeasure n t) := by
  have hss := isPredatorPreySolution_iff_isSingleSpeciesSolution.mp hsol
  have : IsProbabilityMeasure (traitMeasure n t) := hss.isProbabilityMeasure_traitMeasure ht
  have hq_nn := traitDist_nonneg hss ht
  have hq_aem : AEMeasurable (fun x ↦ ENNReal.ofReal (traitDist n x t)) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable (integrable_traitDist hss ht).aemeasurable
  rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top (by norm_num) (by norm_num) (0 : ℝ),
    ENNReal.toReal_ofNat, traitMeasure_apply, densityMeasure_apply,
    lintegral_withDensity_eq_lintegral_mul₀ hq_aem
      (measurable_edist_right.pow_const 2).aemeasurable]
  have hlint : ∫⁻ x, ((fun x ↦ ENNReal.ofReal (traitDist n x t)) *
      fun x ↦ edist (0 : ℝ) x ^ (2 : ℝ)) x =
      ENNReal.ofReal (∫ x, |x| ^ 2 * traitDist n x t) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_pow_abs_mul_traitDist hss 2 ht)
      (Eventually.of_forall fun x ↦ mul_nonneg (sq_nonneg _) (hq_nn x))]
    refine lintegral_congr fun x ↦ ?_
    rw [Pi.mul_apply, edist_dist, Real.dist_eq, zero_sub, abs_neg, ENNReal.rpow_two,
      ← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_mul (hq_nn x), mul_comm]
  rw [hlint]; exact ENNReal.ofReal_ne_top

private lemma sqrt_centralMoment_two_pp_le {q : ℝ → ℝ → ℝ} {ε r₁ K₁ θ t : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hr₁ : 0 < r₁) (hK₁ : 0 < K₁) (hθ1 : θ < 1) (ht : 0 ≤ t)
    (hM2 : |centralMoment q 2 t - ε ^ 2| <
      K₁ * ε ^ 2 * (Real.exp (-(r₁ / (2 * ε ^ 2)) * t) + ε ^ (1 - θ))) :
    Real.sqrt (centralMoment q 2 t) ≤ Real.sqrt (1 + 2 * K₁) * ε := by
  have hexp : Real.exp (-(r₁ / (2 * ε ^ 2)) * t) ≤ 1 := Real.exp_le_one_iff.mpr
    (by nlinarith only [div_nonneg hr₁.le (by positivity : 0 ≤ 2 * ε ^ 2), ht])
  have hrpow : ε ^ (1 - θ) ≤ 1 := Real.rpow_le_one hε.le hε1 (by linarith only [hθ1])
  have hM2_le : centralMoment q 2 t ≤ (1 + 2 * K₁) * ε ^ 2 := by
    have h1 := (abs_lt.mp hM2).2
    have h2 : K₁ * ε ^ 2 * (Real.exp (-(r₁ / (2 * ε ^ 2)) * t) + ε ^ (1 - θ)) ≤
        K₁ * ε ^ 2 * 2 :=
      mul_le_mul_of_nonneg_left (by linarith only [hexp, hrpow]) (by positivity)
    linarith only [h1, h2]
  calc Real.sqrt (centralMoment q 2 t)
      ≤ Real.sqrt ((1 + 2 * K₁) * ε ^ 2) := Real.sqrt_le_sqrt hM2_le
    _ = Real.sqrt (1 + 2 * K₁) * Real.sqrt (ε ^ 2) := Real.sqrt_mul (by positivity) _
    _ = Real.sqrt (1 + 2 * K₁) * ε := by rw [Real.sqrt_sq hε.le]

/-- Global-in-time uniform `W₁` Gaussian approximation for the reduced predator-prey model under
`HasPredatorPreyRateRegularity`, `HasPredatorPreyEquilibrium`, `HasPredatorPreyConvexity`,
`HasPredatorPreyPolyGrowth`, `HasPredatorPreyInitialData`, and
`HasPredatorPreyInitialConcentration`: there exist `ε₀ > 0` and `K > 0` (independent of
`ε, C₂, β₀, n₀, n`) such that for every `0 < ε < ε₀`, the supremum over `t ∈ [0, ∞)` of
`(W₁(traitMeasure n t, approxGaussianMeasure ε (Z₀ t))).toReal` is finite and bounded by
`K * ((W₁(traitMeasure n 0, approxGaussianMeasure ε (Z₀ 0))).toReal + ε ^ (1 - θ))`. -/
theorem theorem_predatorPrey_wasserstein
    {r₁ κ₁ h κ_star A_m x_star L₁ G_star I_L I_U L₂ L₃ A₀ A_Φ x₀ r_M η C₁ K_init K₃ θ : ℝ}
    {p k₀ : ℕ} {f δ I_fn Z₀ : ℝ → ℝ} {x_m : ℝ → ℝ → ℝ}
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ)
    (heq : HasPredatorPreyEquilibrium r₁ κ₁ h x_star L₁ G_star I_L I_U f δ I_fn)
    (hconv : HasPredatorPreyConvexity h x_star L₁ L₂ L₃ A₀ A_Φ f δ I_fn x_m)
    (hpoly : HasPredatorPreyPolyGrowth p A_m f δ)
    (hk₀ : 1 < k₀) (hpk₀ : 2 * p + 4 ≤ 2 * k₀)
    (hrM : 0 < r_M) (hrM_lt : r_M < L₁) (hx₀ : |x₀ - x_star| < r_M)
    (hη : 0 < η) (hC₁ : 0 ≤ C₁) (hK_init : 0 ≤ K_init) (hK₃ : 0 ≤ K₃)
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hZ₀ : IsLimitingPredatorPreyTrait h x_star L₁ x₀ f δ I_fn Z₀) :
    ∃ ε₀ > 0, ∃ K > 0,
      ∀ {ε C₂ β₀ : ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ},
        0 < ε → ε < ε₀ →
        IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n →
        HasPredatorPreyInitialData x_star L₁ x₀ K_init K₃ ε I_fn n →
        HasPredatorPreyInitialConcentration r₁ κ₁ h κ_star x_star L₁ L₂ L₃ r_M η C₁ C₂ β₀ p k₀ ε
          f δ I_fn n →
        BddAbove (Set.range fun t : Set.Ici (0 : ℝ) ↦
          (TauCeti.wassersteinEDist 1 (traitMeasure n t.1)
            (approxGaussianMeasure ε (Z₀ t.1))).toReal) ∧
        (∀ t ≥ 0,
          (TauCeti.wassersteinEDist 1 (traitMeasure n t)
            (approxGaussianMeasure ε (Z₀ t))).toReal ≤
            K * ((TauCeti.wassersteinEDist 1 (traitMeasure n 0)
              (approxGaussianMeasure ε (Z₀ 0))).toReal + ε ^ (1 - θ))) ∧
        (⨆ t : Set.Ici (0 : ℝ),
          (TauCeti.wassersteinEDist 1 (traitMeasure n t.1)
            (approxGaussianMeasure ε (Z₀ t.1))).toReal) ≤
          K * ((TauCeti.wassersteinEDist 1 (traitMeasure n 0)
            (approxGaussianMeasure ε (Z₀ 0))).toReal + ε ^ (1 - θ)) := by
  obtain ⟨Z_b, hb0, hbc, hbmem, hbd, _, ε₀_b, hε₀_b, K₀, hK₀, K₁, hK₁_ge, _, _, hboot⟩ :=
    predatorPrey_global_bootstrap hreg heq hconv hpoly hk₀ hpk₀ hrM hrM_lt hx₀
      hη hC₁ hK_init hK₃ hθ0 hθ1
  have hZ_eq : ∀ t ≥ 0, Z₀ t = Z_b t :=
    limitingPredatorPreyTrait_unique hconv hZ₀ ⟨hb0, hbc, hbmem, hbd⟩
  have hr₁ : 0 < r₁ := (hasPredatorPreyRateRegularity_iff.mp hreg).1
  have hK₁ : 0 < K₁ := by linarith only [hK₁_ge]
  let K : ℝ := Real.sqrt (1 + 2 * K₁) + K₀ + 1
  refine ⟨min ε₀_b 1, lt_min hε₀_b one_pos, K, by positivity, ?_⟩
  intro ε C₂ β₀ n₀ n hε hε_lt hsol hA3 hA5
  have hε_b : ε < ε₀_b := lt_of_lt_of_le hε_lt (min_le_left _ _)
  have hε_le1 : ε ≤ 1 := (lt_of_lt_of_le hε_lt (min_le_right _ _)).le
  have hε_rpow : ε ≤ ε ^ (1 - θ) :=
    (Real.rpow_one ε).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_ge hε hε_le1 (by linarith only [hθ0]))
  have hss := isPredatorPreySolution_iff_isSingleSpeciesSolution.mp hsol
  have hpt : ∀ t ≥ 0,
      (TauCeti.wassersteinEDist 1 (traitMeasure n t)
        (approxGaussianMeasure ε (Z₀ t))).toReal ≤
        K * ((TauCeti.wassersteinEDist 1 (traitMeasure n 0)
          (approxGaussianMeasure ε (Z₀ 0))).toReal + ε ^ (1 - θ)) := by
    intro t ht
    obtain ⟨_, _, _, _, hM2_lt, hM1_lt⟩ := hboot hε hε_b hsol hA3 hA5 t ht
    have hsqrt_le := sqrt_centralMoment_two_pp_le hε hε_le1 hr₁ hK₁ hθ1 ht hM2_lt
    have hW1_tri := toReal_wassersteinEDist_one_densityMeasure_approxGaussian_le
      (traitDist_nonneg hss ht) (integrable_traitDist hss ht)
      (hss.integral_traitDist_eq_one ht) (integrable_sq_sub_mean_mul_traitDist_pp hsol ht)
      ε (Z₀ t)
    rw [← traitMeasure_apply, ← centralMoment_apply, abs_of_pos hε, hZ_eq t ht] at hW1_tri
    have hmain : (TauCeti.wassersteinEDist 1 (traitMeasure n t)
        (approxGaussianMeasure ε (Z₀ t))).toReal ≤ K * ε ^ (1 - θ) := by
      rw [hZ_eq t ht]
      have h1 := mul_le_mul_of_nonneg_left hε_rpow (Real.sqrt_nonneg (1 + 2 * K₁))
      dsimp only [K]; linarith only [hW1_tri, hsqrt_le, hM1_lt, h1, hε_rpow]
    have hW0_nn : 0 ≤ (TauCeti.wassersteinEDist 1 (traitMeasure n 0)
        (approxGaussianMeasure ε (Z₀ 0))).toReal := ENNReal.toReal_nonneg
    nlinarith only [hmain, hW0_nn, show 0 < K by positivity]
  exact ⟨⟨_, by rintro _ ⟨t, rfl⟩; exact hpt t.1 t.2⟩, hpt, ciSup_le fun t ↦ hpt t.1 t.2⟩

/-! ### 3. Population-Size Convergence Rate and Compact-Open Weak Measure Convergence -/

/-- Quantitative boundary-layer population-size convergence rate on `[ε ^ β, ∞)` (`β < 2`, hence
in particular `1 < β < 2`, `0 < θ < 1`) for the reduced predator-prey model under
`HasPredatorPreyRateRegularity`, `HasPredatorPreyEquilibrium`, `HasPredatorPreyConvexity`,
`HasPredatorPreyPolyGrowth`, `HasPredatorPreyInitialData`, and
`HasPredatorPreyInitialConcentration`: there exist `ε₀ > 0` and `K_ρ > 0` (independent of
`ε, C₂, β₀, n₀, n`) such that for all `0 < ε < ε₀` and `t ≥ ε ^ β`,
`|popSize n t - I_fn (Z₀ t)| ≤ K_ρ * ε ^ (1 - θ)`. -/
theorem theorem_predatorPrey_population_rate
    {r₁ κ₁ h κ_star A_m x_star L₁ G_star I_L I_U L₂ L₃ A₀ A_Φ x₀ r_M η C₁ K_init K₃ θ β : ℝ}
    {p k₀ : ℕ} {f δ I_fn Z₀ : ℝ → ℝ} {x_m : ℝ → ℝ → ℝ}
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ)
    (heq : HasPredatorPreyEquilibrium r₁ κ₁ h x_star L₁ G_star I_L I_U f δ I_fn)
    (hconv : HasPredatorPreyConvexity h x_star L₁ L₂ L₃ A₀ A_Φ f δ I_fn x_m)
    (hpoly : HasPredatorPreyPolyGrowth p A_m f δ)
    (hk₀ : 1 < k₀) (hpk₀ : 2 * p + 4 ≤ 2 * k₀)
    (hrM : 0 < r_M) (hrM_lt : r_M < L₁) (hx₀ : |x₀ - x_star| < r_M)
    (hη : 0 < η) (hC₁ : 0 ≤ C₁) (hK_init : 0 ≤ K_init) (hK₃ : 0 ≤ K₃)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hβ2 : β < 2)
    (hZ₀ : IsLimitingPredatorPreyTrait h x_star L₁ x₀ f δ I_fn Z₀) :
    ∃ ε₀ > 0, ∃ K_ρ > 0,
      ∀ {ε C₂ β₀ : ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ},
        0 < ε → ε < ε₀ →
        IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n →
        HasPredatorPreyInitialData x_star L₁ x₀ K_init K₃ ε I_fn n →
        HasPredatorPreyInitialConcentration r₁ κ₁ h κ_star x_star L₁ L₂ L₃ r_M η C₁ C₂ β₀ p k₀ ε
          f δ I_fn n →
        ∀ t ≥ ε ^ β,
          |popSize n t - I_fn (Z₀ t)| ≤ K_ρ * ε ^ (1 - θ) := by
  obtain ⟨Z_b, hb0, hbc, hbmem, hbd, _, ε₀_b, hε₀_b, K₀, hK₀, K₁, hK₁_ge, K₂, hK₁₂, hboot⟩ :=
    predatorPrey_global_bootstrap hreg heq hconv hpoly hk₀ hpk₀ hrM hrM_lt hx₀
      hη hC₁ hK_init hK₃ hθ0 hθ1
  have hZ_eq : ∀ t ≥ 0, Z₀ t = Z_b t :=
    limitingPredatorPreyTrait_unique hconv hZ₀ ⟨hb0, hbc, hbmem, hbd⟩
  rcases hasPredatorPreyEquilibrium_iff.mp heq with ⟨hL₁, hG, hIL, _, _, _, _⟩
  rcases hasPredatorPreyConvexity_iff.mp hconv with ⟨_, hL₂, hL₃, _, _, _, _, _⟩
  have hr₁ : 0 < r₁ := (hasPredatorPreyRateRegularity_iff.mp hreg).1
  let ρ_max : ℝ := |I_fn x_star| + L₂
  let C_max : ℝ := |f x_star| + L₃
  obtain ⟨C_small, hCsm_pos, C_track, hCtr_nn, hpop_step⟩ :=
    popSize_sub_preyEquil_meanTrait_le (ρ_max := ρ_max) (C_max := C_max)
      hreg heq hpoly (by positivity) (by positivity) hk₀ hpk₀
  obtain ⟨K_I, hI_lip⟩ := lipschitzOnWith_preyEquil hreg heq
  let C_init : ℝ := K₃ + (K_I : ℝ) * K_init
  have hCinit_nn : 0 ≤ C_init := by dsimp [C_init]; positivity
  let c_dec : ℝ := G_star * I_L / 4
  have hc_pos : 0 < c_dec := by dsimp [c_dec]; positivity
  have h2mβ : 0 < 2 - β := by linarith only [hβ2]
  let k_exp : ℕ := Nat.ceil (1 / (2 - β))
  have hk_ge : (1 : ℝ) ≤ (2 - β) * (k_exp : ℝ) :=
    ((div_le_iff₀ h2mβ).mp (Nat.le_ceil _)).trans_eq (mul_comm _ _)
  let K_exp : ℝ := (k_exp.factorial : ℝ) / c_dec ^ k_exp
  have hKexp_nn : 0 ≤ K_exp := by dsimp [K_exp]; positivity
  have hK₂_pos : 0 < K₂ := by linarith only [hK₁_ge, hK₁₂]
  let ε_sm1 : ℝ := (I_L / 4) / (C_small * (K₂ * 3) + 1)
  let ε_sm2 : ℝ := (I_L / 4) / (C_init + 1)
  let ε₀ : ℝ := min (min ε₀_b 1) (min ε_sm1 ε_sm2)
  let K_ρ : ℝ := C_init * K_exp + C_track * (K₂ * 3) + (K_I : ℝ) * K₀ + 1
  refine ⟨ε₀, lt_min (lt_min hε₀_b one_pos)
    (lt_min (by dsimp [ε_sm1]; positivity) (by dsimp [ε_sm2]; positivity)), K_ρ, by positivity, ?_⟩
  intro ε C₂ β₀ n₀ n hε hε_lt hsol hA3 hA5 t htβ
  have hε_b : ε < ε₀_b := lt_of_lt_of_le hε_lt ((min_le_left _ _).trans (min_le_left _ _))
  have hε_le1 : ε ≤ 1 := (lt_of_lt_of_le hε_lt ((min_le_left _ _).trans (min_le_right _ _))).le
  have hε_sm1 : ε < ε_sm1 := lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_left _ _))
  have hε_sm2 : ε < ε_sm2 := lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_right _ _))
  have hε2_le : ε ^ 2 ≤ ε := by nlinarith only [hε, hε_le1]
  have hε_rpow : ε ≤ ε ^ (1 - θ) :=
    (Real.rpow_one ε).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_ge hε hε_le1 (by linarith only [hθ0]))
  have hε2_rpow : ε ^ 2 ≤ ε ^ (1 - θ) := hε2_le.trans hε_rpow
  have hE_sm : C_small * (K₂ * ε ^ 2 * 3) ≤ I_L / 4 := by
    have hmul : C_small * (K₂ * 3) * ε < I_L / 4 :=
      ((mul_le_mul_of_nonneg_right (by linarith : C_small * (K₂ * 3) ≤ C_small * (K₂ * 3) + 1)
        hε.le).trans_lt (mul_lt_mul_of_pos_left hε_sm1 (by positivity))).trans_eq
        (mul_div_cancel₀ (I_L / 4) (by positivity))
    have h1 : C_small * (K₂ * ε ^ 2 * 3) ≤ C_small * (K₂ * 3) * ε := by
      rw [show C_small * (K₂ * ε ^ 2 * 3) = C_small * (K₂ * 3) * ε ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left hε2_le (by positivity)
    linarith only [h1, hmul]
  have hinit_sm : C_init * ε ≤ I_L / 4 :=
    ((mul_le_mul_of_nonneg_right (by linarith : C_init ≤ C_init + 1) hε.le).trans_lt
      (mul_lt_mul_of_pos_left hε_sm2 (by positivity))).le.trans_eq
      (mul_div_cancel₀ (I_L / 4) (by positivity))
  have ht0 : 0 ≤ t := (Real.rpow_pos_of_pos hε β).le.trans htβ
  have hbt := hboot hε hε_b hsol hA3 hA5
  rcases hasPredatorPreyInitialData_iff.mp hA3 with ⟨_, _, hx₀_Ioo, hM1_0, hρ0_x0⟩
  rcases hasPredatorPreyInitialConcentration_iff.mp hA5 with
    ⟨_, _, _, _, _, _, _, _, hM1_0_rM, _, _, _, _⟩
  have hρ0 : |popSize n 0 - I_fn (meanTrait (traitDist n) 0)| ≤ C_init * ε := by
    have hM1_0_Ioo : meanTrait (traitDist n) 0 ∈ Ioo (x_star - L₁) (x_star + L₁) := by
      have h1 := hM1_0_rM.trans hrM_lt
      rcases abs_lt.mp h1 with ⟨ha, hb⟩; exact ⟨by linarith, by linarith⟩
    have hlip := hI_lip.dist_le_mul (meanTrait (traitDist n) 0) hM1_0_Ioo x₀ hx₀_Ioo
    rw [Real.dist_eq, Real.dist_eq] at hlip
    have htri := abs_sub_le (popSize n 0) (I_fn x₀) (I_fn (meanTrait (traitDist n) 0))
    rw [abs_sub_comm (I_fn x₀)] at htri; dsimp only [C_init]
    have hlip' := hlip.trans (mul_le_mul_of_nonneg_left hM1_0 (NNReal.coe_nonneg K_I))
    linarith only [htri, hρ0_x0, hlip']
  have hpop_M1 := hpop_step ht0 hsol hε_le1 hK₁_ge hK₁₂ (by norm_num : (1 : ℝ) ≤ 3)
    hE_sm hinit_sm
    (fun s hs ↦ by
      have h1 := (abs_lt.mp (hbt s hs.1).2.1).2
      dsimp only [ρ_max]; linarith only [h1, le_abs_self (I_fn x_star), hL₂])
    (fun s hs ↦ by
      have h1 := (abs_lt.mp (hbt s hs.1).2.2.1).2
      dsimp only [C_max]; linarith only [h1, le_abs_self (f x_star), hL₃])
    (fun s hs ↦ (hbt s hs.1).1.trans hrM_lt)
    (fun s hs ↦ by
      have hexp : Real.exp (-(r₁ / (2 * ε ^ 2)) * s) ≤ 1 := Real.exp_le_one_iff.mpr
        (by nlinarith only [div_nonneg hr₁.le (by positivity : 0 ≤ 2 * ε ^ 2), hs.1])
      have hrpow : ε ^ (1 - θ) ≤ 1 := Real.rpow_le_one hε.le hε_le1 (by linarith only [hθ1])
      have h1 := (abs_lt.mp (hbt s hs.1).2.2.2.2.1).2
      have h2 : K₁ * ε ^ 2 * (Real.exp (-(r₁ / (2 * ε ^ 2)) * s) + ε ^ (1 - θ)) ≤
          K₁ * ε ^ 2 * 2 :=
        mul_le_mul_of_nonneg_left (by linarith only [hexp, hrpow]) (by positivity)
      linarith only [h1, h2, mul_le_mul_of_nonneg_right hK₁_ge (sq_nonneg ε)])
    (fun s hs ↦ by
      have h1 := (hbt s hs.1).2.2.2.1
      have hnn : 0 ≤ K₂ * ε ^ (2 * k₀) := by positivity
      linarith only [h1, hnn])
    hρ0 t ⟨ht0, le_rfl⟩
  have hexp_arg : -(G_star * I_L / (4 * ε ^ 2)) * t ≤ -(c_dec * ε ^ (β - 2)) := by
    have hmul : c_dec * ε ^ (β - 2) = (G_star * I_L / (4 * ε ^ 2)) * ε ^ β := by
      rw [← show ε ^ β / ε ^ 2 = ε ^ (β - 2) by rw [Real.rpow_sub hε, Real.rpow_two]]
      dsimp only [c_dec]; ring
    rw [hmul, neg_mul]
    exact neg_le_neg
      (mul_le_mul_of_nonneg_left htβ (by positivity : 0 ≤ G_star * I_L / (4 * ε ^ 2)))
  have hexp_bd : Real.exp (-(G_star * I_L / (4 * ε ^ 2)) * t) ≤ K_exp * ε ^ (1 - θ) := by
    calc Real.exp (-(G_star * I_L / (4 * ε ^ 2)) * t)
        ≤ Real.exp (-(c_dec * ε ^ (β - 2))) := Real.exp_le_exp.mpr hexp_arg
      _ ≤ K_exp * ε ^ ((2 - β) * (k_exp : ℝ)) := exp_neg_mul_rpow_le hc_pos hε k_exp
      _ ≤ K_exp * ε ^ (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hε hε_le1 hk_ge) hKexp_nn
      _ = K_exp * ε := by rw [Real.rpow_one]
      _ ≤ K_exp * ε ^ (1 - θ) := mul_le_mul_of_nonneg_left hε_rpow hKexp_nn
  have hterm1 :
      |popSize n 0 - I_fn (meanTrait (traitDist n) 0)| *
          Real.exp (-(G_star * I_L / (4 * ε ^ 2)) * t) ≤
        C_init * K_exp * ε ^ (1 - θ) := by
    have hC_bd : |popSize n 0 - I_fn (meanTrait (traitDist n) 0)| ≤ C_init :=
      hρ0.trans (mul_le_of_le_one_right hCinit_nn hε_le1)
    exact (mul_le_mul hC_bd hexp_bd (Real.exp_pos _).le hCinit_nn).trans_eq (by ring)
  have hterm2 : C_track * (K₂ * 3) * ε ^ 2 ≤ C_track * (K₂ * 3) * ε ^ (1 - θ) :=
    mul_le_mul_of_nonneg_left hε2_rpow (by positivity)
  have hM1_Ioo : meanTrait (traitDist n) t ∈ Ioo (x_star - L₁) (x_star + L₁) := by
    rcases abs_lt.mp ((hbt t ht0).1.trans hrM_lt) with ⟨ha, hb⟩
    exact ⟨by linarith, by linarith⟩
  have hI_err :
      |I_fn (meanTrait (traitDist n) t) - I_fn (Z₀ t)| ≤ (K_I : ℝ) * K₀ * ε ^ (1 - θ) := by
    have hZ₀_Ioo : Z₀ t ∈ Ioo (x_star - L₁) (x_star + L₁) := by
      rw [hZ_eq t ht0]; exact hbmem t ht0
    have hlip := hI_lip.dist_le_mul (meanTrait (traitDist n) t) hM1_Ioo (Z₀ t) hZ₀_Ioo
    rw [Real.dist_eq, Real.dist_eq] at hlip
    have hM1_bd : |meanTrait (traitDist n) t - Z₀ t| ≤ K₀ * ε ^ (1 - θ) := by
      rw [hZ_eq t ht0]; exact (hbt t ht0).2.2.2.2.2.le
    exact hlip.trans
      ((mul_le_mul_of_nonneg_left hM1_bd (NNReal.coe_nonneg K_I)).trans_eq (by ring))
  have htri := abs_sub_le (popSize n t) (I_fn (meanTrait (traitDist n) t)) (I_fn (Z₀ t))
  have hpos_rpow : 0 < ε ^ (1 - θ) := Real.rpow_pos_of_pos hε _
  dsimp only [K_ρ]
  linarith only [htri, hpop_M1, hterm1, hterm2, hI_err, hpos_rpow]

/-- Compact-open weak measure convergence for the reduced predator-prey model: for a family
`(n₀ ε, n ε)` satisfying `HasPredatorPreyRateRegularity`, `HasPredatorPreyEquilibrium`,
`HasPredatorPreyConvexity`, `HasPredatorPreyPolyGrowth`, `HasPredatorPreyInitialData`, and
`HasPredatorPreyInitialConcentration` uniformly on `(0, ε_init)`, the continuous finite-measure
solution curves `popMeasureCurve` converge in `C((0, ∞), FiniteMeasure ℝ)` as `ε → 0⁺` to the
monomorphic Dirac curve `t ↦ I_fn (Z₀ t) • δ_{Z₀(t)}`. -/
theorem theorem_predatorPrey_measure_convergence
    {r₁ κ₁ h κ_star A_m x_star L₁ G_star I_L I_U L₂ L₃ A₀ A_Φ x₀ r_M η C₁ K_init K₃ ε_init : ℝ}
    {p k₀ : ℕ} {f δ I_fn Z₀ : ℝ → ℝ} {x_m : ℝ → ℝ → ℝ}
    {n₀ : ℝ → ℝ → ℝ} {n : ℝ → ℝ → ℝ → ℝ} {C₂ β₀ : ℝ → ℝ}
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ)
    (heq : HasPredatorPreyEquilibrium r₁ κ₁ h x_star L₁ G_star I_L I_U f δ I_fn)
    (hconv : HasPredatorPreyConvexity h x_star L₁ L₂ L₃ A₀ A_Φ f δ I_fn x_m)
    (hpoly : HasPredatorPreyPolyGrowth p A_m f δ)
    (hk₀ : 1 < k₀) (hpk₀ : 2 * p + 4 ≤ 2 * k₀)
    (hrM : 0 < r_M) (hrM_lt : r_M < L₁) (hx₀ : |x₀ - x_star| < r_M)
    (hη : 0 < η) (hC₁ : 0 ≤ C₁) (hK_init : 0 ≤ K_init) (hK₃ : 0 ≤ K₃) (hε_init : 0 < ε_init)
    (hZ₀ : IsLimitingPredatorPreyTrait h x_star L₁ x₀ f δ I_fn Z₀)
    (hsol : ∀ {ε : ℝ}, 0 < ε → ε < ε_init →
      IsPredatorPreySolution ε r₁ κ₁ h f δ (n₀ ε) (n ε))
    (hA3 : ∀ {ε : ℝ}, 0 < ε → ε < ε_init →
      HasPredatorPreyInitialData x_star L₁ x₀ K_init K₃ ε I_fn (n ε))
    (hA5 : ∀ {ε : ℝ}, 0 < ε → ε < ε_init →
      HasPredatorPreyInitialConcentration r₁ κ₁ h κ_star x_star L₁ L₂ L₃ r_M η C₁ (C₂ ε) (β₀ ε)
        p k₀ ε f δ I_fn (n ε))
    {popCurve : ℝ → C(Set.Ioi (0 : ℝ), MeasureTheory.FiniteMeasure ℝ)}
    (hcurve : ∀ {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < ε_init),
      popCurve ε = popMeasureCurve (isPredatorPreySolution_iff_isSingleSpeciesSolution.mp
        (hsol hε hε_lt)))
    (hρ_nn : ∀ t > 0, 0 ≤ I_fn (Z₀ t))
    (hρ_cont : ContinuousOn (fun t ↦ I_fn (Z₀ t)) (Set.Ioi 0))
    (hZ₀_cont : ContinuousOn Z₀ (Set.Ioi 0)) :
    Tendsto popCurve (𝓝[>] (0 : ℝ))
      (𝓝 (limitingPopMeasureCurve hρ_nn hρ_cont hZ₀_cont)) := by
  let ε_ref : ℝ := ε_init / 2
  have hε_ref_pos : 0 < ε_ref := half_pos hε_init
  have hε_ref_lt : ε_ref < ε_init := half_lt_self hε_init
  let n_ext : ℝ → ℝ → ℝ → ℝ := fun ε ↦
    if h : 0 < ε ∧ ε < ε_init then n ε else n ε_ref
  let popCurve_ext : ℝ → C(Set.Ioi (0 : ℝ), MeasureTheory.FiniteMeasure ℝ) := fun ε ↦
    if h : 0 < ε ∧ ε < ε_init then popMeasureCurve
      (isPredatorPreySolution_iff_isSingleSpeciesSolution.mp (hsol h.1 h.2))
    else popMeasureCurve
      (isPredatorPreySolution_iff_isSingleSpeciesSolution.mp (hsol hε_ref_pos hε_ref_lt))
  have hsol_ext : ∀ ε > 0, ∃ r' mTilde' n₀',
      IsSingleSpeciesSolution (if 0 < ε ∧ ε < ε_init then ε else ε_ref)
        κ₁ r' mTilde' n₀' (n_ext ε) := fun ε _ ↦ by
    dsimp only [n_ext]; split_ifs with h
    · exact ⟨_, _, n₀ ε, isPredatorPreySolution_iff_isSingleSpeciesSolution.mp (hsol h.1 h.2)⟩
    · exact ⟨_, _, n₀ ε_ref,
        isPredatorPreySolution_iff_isSingleSpeciesSolution.mp (hsol hε_ref_pos hε_ref_lt)⟩
  have hcongr_curve : popCurve_ext =ᶠ[𝓝[>] (0 : ℝ)] popCurve := by
    filter_upwards [Ioo_mem_nhdsGT hε_init] with ε hε
    dsimp only [popCurve_ext]; split_ifs with h
    · exact (hcurve h.1 h.2).symm
    · exact absurd ⟨hε.1, hε.2⟩ h
  refine Tendsto.congr' hcongr_curve ?_
  refine tendsto_popMeasureCurve_compactOpen_of_wasserstein
    (n := n_ext) (popCurve := popCurve_ext)
    (fun ε _ t ↦ by
      dsimp only [popCurve_ext, n_ext]; split_ifs <;> exact popMeasureCurve_toMeasure _ t)
    (fun ε hε x t ht ↦ by
      rcases hsol_ext ε hε with ⟨_, _, _, hs⟩
      exact (isSingleSpeciesSolution_iff.mp hs).2.1 x t ht.le)
    (fun ε hε t ht ↦ by
      rcases hsol_ext ε hε with ⟨_, _, _, hs⟩; exact hs.integrable ht.le)
    (fun ε hε t ht ↦ by
      rcases hsol_ext ε hε with ⟨_, _, _, hs⟩
      exact (isSingleSpeciesSolution_iff.mp hs).2.2.1 t ht.le)
    (fun ε hε t ht ↦ by
      rcases hsol_ext ε hε with ⟨_, _, _, hs⟩
      simpa only [pow_one] using hs.integrable_pow_abs_mul 1 ht.le)
    hρ_nn hρ_cont hZ₀_cont ?_ ?_
  · intro K hK hKsub
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp [Metric.tendstoUniformlyOn_iff]
    obtain ⟨t_min, ht_min_mem, ht_min_le⟩ := hK.exists_isMinOn hKne continuousOn_id
    obtain ⟨ε₀_ρ, hε₀_ρ, K_ρ, hKρ_pos, hrate⟩ :=
      theorem_predatorPrey_population_rate (θ := 1 / 2) (β := 3 / 2)
        hreg heq hconv hpoly hk₀ hpk₀ hrM hrM_lt hx₀ hη hC₁ hK_init hK₃
        (by norm_num) (by norm_num) (by norm_num) hZ₀
    rw [Metric.tendstoUniformlyOn_iff]
    intro η_tol hη_tol
    let ε_cut : ℝ :=
      min (min ε_init ε₀_ρ) (min (min t_min 1) ((η_tol / (2 * K_ρ)) ^ 2))
    have hε_cut_pos : 0 < ε_cut :=
      lt_min (lt_min hε_init hε₀_ρ) (lt_min (lt_min (hKsub ht_min_mem) one_pos) (by positivity))
    filter_upwards [Ioo_mem_nhdsGT hε_cut_pos] with ε hε t ht
    have hε_init_lt : ε < ε_init := lt_of_lt_of_le hε.2 ((min_le_left _ _).trans (min_le_left _ _))
    have hε_ρ_lt : ε < ε₀_ρ := lt_of_lt_of_le hε.2 ((min_le_left _ _).trans (min_le_right _ _))
    have hε_tmin : ε < t_min :=
      lt_of_lt_of_le hε.2 (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
    have hε_lt1 : ε < 1 :=
      lt_of_lt_of_le hε.2 (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
    have hε_tol : ε < (η_tol / (2 * K_ρ)) ^ 2 :=
      lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_right _ _))
    have ht_ge : ε ^ (3 / 2 : ℝ) ≤ t :=
      ((Real.rpow_le_rpow_of_exponent_ge hε.1 hε_lt1.le (by norm_num)).trans_eq
        (Real.rpow_one ε)).trans (hε_tmin.le.trans (ht_min_le ht))
    have hbd := hrate hε.1 hε_ρ_lt (hsol hε.1 hε_init_lt)
      (hA3 hε.1 hε_init_lt) (hA5 hε.1 hε_init_lt) t ht_ge
    have hn_eq : n_ext ε = n ε := by
      dsimp only [n_ext]; split_ifs with h
      · rfl
      · exact absurd ⟨hε.1, hε_init_lt⟩ h
    rw [hn_eq, Real.dist_eq, abs_sub_comm]
    have hsqrt_lt : ε ^ (1 - (1 / 2 : ℝ)) < η_tol / (2 * K_ρ) := by
      rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      exact (Real.sqrt_lt_sqrt hε.1.le hε_tol).trans_eq (Real.sqrt_sq (by positivity))
    have hmul := mul_lt_mul_of_pos_left hsqrt_lt hKρ_pos
    rw [show K_ρ * (η_tol / (2 * K_ρ)) = η_tol / 2 by field_simp [hKρ_pos.ne']] at hmul
    linarith only [hbd, hmul, hη_tol]
  · intro K _ hKsub
    obtain ⟨ε₀_W, hε₀_W, K_W, hKW_pos, hW⟩ :=
      theorem_predatorPrey_wasserstein (θ := 1 / 2)
        hreg heq hconv hpoly hk₀ hpk₀ hrM hrM_lt hx₀ hη hC₁ hK_init hK₃
        (by norm_num) (by norm_num) hZ₀
    let C_W : ℝ := K_W * (Real.sqrt (C₁ + 1) + K_init + 2) + 1
    have hCW_pos : 0 < C_W := by positivity
    rw [Metric.tendstoUniformlyOn_iff]
    intro η_tol hη_tol
    let ε_cut : ℝ :=
      min (min ε_init ε₀_W) (min 1 ((η_tol / (2 * C_W)) ^ 2))
    have hε_cut_pos : 0 < ε_cut :=
      lt_min (lt_min hε_init hε₀_W) (lt_min one_pos (by positivity))
    filter_upwards [Ioo_mem_nhdsGT hε_cut_pos] with ε hε t ht
    have hε_init_lt : ε < ε_init := lt_of_lt_of_le hε.2 ((min_le_left _ _).trans (min_le_left _ _))
    have hε_W_lt : ε < ε₀_W := lt_of_lt_of_le hε.2 ((min_le_left _ _).trans (min_le_right _ _))
    have hε_le1 : ε ≤ 1 := (lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_left _ _))).le
    have hε_tol : ε < (η_tol / (2 * C_W)) ^ 2 :=
      lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_right _ _))
    have ht0 : 0 ≤ t := (hKsub ht).le
    have hn_eq : n_ext ε = n ε := by
      dsimp only [n_ext]; split_ifs with h
      · rfl
      · exact absurd ⟨hε.1, hε_init_lt⟩ h
    rw [hn_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg ENNReal.toReal_nonneg]
    have hsol_ε := hsol hε.1 hε_init_lt
    have hss_ε := isPredatorPreySolution_iff_isSingleSpeciesSolution.mp hsol_ε
    have hW_bd := (hW hε.1 hε_W_lt hsol_ε
      (hA3 hε.1 hε_init_lt) (hA5 hε.1 hε_init_lt)).2.1 t ht0
    have hε_rpow : ε ≤ ε ^ (1 - (1 / 2 : ℝ)) :=
      (Real.rpow_one ε).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge hε.1 hε_le1 (by norm_num))
    have hM2_0 : centralMoment (traitDist (n ε)) 2 0 ≤ (C₁ + 1) * ε ^ 2 :=
      centralMoment_two_le_of_even_moment hε.1 (by omega)
        (integrable_traitDist hss_ε le_rfl) (traitDist_nonneg hss_ε le_rfl)
        (hss_ε.integral_traitDist_eq_one le_rfl)
        (integrable_pow_abs_mul_traitDist hss_ε (2 * k₀) le_rfl)
        (hasPredatorPreyInitialConcentration_iff.mp (hA5 hε.1 hε_init_lt)).2.2.2.2.2.2.2.2.2.2.1
    have hsqrt_0 : Real.sqrt (centralMoment (traitDist (n ε)) 2 0) ≤ Real.sqrt (C₁ + 1) * ε := by
      calc Real.sqrt (centralMoment (traitDist (n ε)) 2 0)
          ≤ Real.sqrt ((C₁ + 1) * ε ^ 2) := Real.sqrt_le_sqrt hM2_0
        _ = Real.sqrt (C₁ + 1) * Real.sqrt (ε ^ 2) := Real.sqrt_mul (by linarith only [hC₁]) _
        _ = Real.sqrt (C₁ + 1) * ε := by rw [Real.sqrt_sq hε.1.le]
    have hW0_bd :
        (TauCeti.wassersteinEDist 1 (traitMeasure (n ε) 0)
          (approxGaussianMeasure ε (Z₀ 0))).toReal ≤
          (Real.sqrt (C₁ + 1) + K_init + 1) * ε := by
      have h0_tri := toReal_wassersteinEDist_one_densityMeasure_approxGaussian_le
        (traitDist_nonneg hss_ε le_rfl) (integrable_traitDist hss_ε le_rfl)
        (hss_ε.integral_traitDist_eq_one le_rfl)
        (integrable_sq_sub_mean_mul_traitDist_pp hsol_ε le_rfl) ε (Z₀ 0)
      rw [← traitMeasure_apply, ← centralMoment_apply, abs_of_pos hε.1, hZ₀.1] at h0_tri
      rw [hZ₀.1]
      have hM1_0 := (hasPredatorPreyInitialData_iff.mp (hA3 hε.1 hε_init_lt)).2.2.2.1
      linarith only [h0_tri, hsqrt_0, hM1_0]
    have : IsProbabilityMeasure (traitMeasure (n ε) t) :=
      hss_ε.isProbabilityMeasure_traitMeasure ht0
    have hW1_fin : TauCeti.wassersteinEDist 1 (traitMeasure (n ε) t)
        (approxGaussianMeasure ε (Z₀ t)) ≠ ∞ :=
      wassersteinEDist_ne_top_of_hasFiniteMoment
        (by
          have h2 := hasFiniteMoment_two_traitMeasure_pp hsol_ε ht0
          rw [TauCeti.hasFiniteMoment_iff_memLp_edist (x := (0 : ℝ))
            measurable_edist_right.aestronglyMeasurable] at h2 ⊢
          exact h2.mono_exponent one_le_two)
        (hasFiniteMoment_approxGaussianMeasure ENNReal.one_ne_top ε (Z₀ t))
    have hW_tri :
        (TauCeti.wassersteinEDist 1 (traitMeasure (n ε) t) (Measure.dirac (Z₀ t))).toReal ≤
          (TauCeti.wassersteinEDist 1 (traitMeasure (n ε) t)
            (approxGaussianMeasure ε (Z₀ t))).toReal + ε := by
      have ht1 := TauCeti.wassersteinEDist_triangle measurable_edist (p := 1) le_rfl
        (traitMeasure (n ε) t) (approxGaussianMeasure ε (Z₀ t)) (Measure.dirac (Z₀ t))
      have hgd := wassersteinEDist_one_approxGaussian_dirac_le ε (Z₀ t)
      rw [abs_of_pos hε.1] at hgd
      have hcomb := ht1.trans (add_le_add le_rfl hgd)
      have htr :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hW1_fin, ENNReal.ofReal_ne_top⟩) hcomb
      rw [ENNReal.toReal_add hW1_fin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.1.le] at htr
      exact htr
    have htotal :
        (TauCeti.wassersteinEDist 1 (traitMeasure (n ε) t) (Measure.dirac (Z₀ t))).toReal ≤
          C_W * ε ^ (1 - (1 / 2 : ℝ)) := by
      have hW0_rpow :=
        mul_le_mul_of_nonneg_left hε_rpow (by positivity : 0 ≤ Real.sqrt (C₁ + 1) + K_init + 1)
      have h1 : K_W * ((TauCeti.wassersteinEDist 1 (traitMeasure (n ε) 0)
            (approxGaussianMeasure ε (Z₀ 0))).toReal + ε ^ (1 - (1 / 2 : ℝ))) ≤
          K_W * (Real.sqrt (C₁ + 1) + K_init + 2) * ε ^ (1 - (1 / 2 : ℝ)) := by
        nlinarith only [hKW_pos, hW0_bd, hW0_rpow]
      dsimp only [C_W]; linarith only [hW_tri, hW_bd, h1, hε_rpow]
    have hsqrt_lt : ε ^ (1 - (1 / 2 : ℝ)) < η_tol / (2 * C_W) := by
      rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      exact (Real.sqrt_lt_sqrt hε.1.le hε_tol).trans_eq (Real.sqrt_sq (by positivity))
    have hmul := mul_lt_mul_of_pos_left hsqrt_lt hCW_pos
    rw [show C_W * (η_tol / (2 * C_W)) = η_tol / 2 by field_simp [hCW_pos.ne']] at hmul
    linarith only [htotal, hmul, hη_tol]

/-- Unified asymptotic theorem for the reduced predator-prey model under
`HasPredatorPreyRateRegularity`, `HasPredatorPreyEquilibrium`, `HasPredatorPreyConvexity`,
`HasPredatorPreyPolyGrowth`, `HasPredatorPreyInitialData`, and
`HasPredatorPreyInitialConcentration`: produces the unique global limiting mean-trait trajectory
`Z₀` in `(x_star - L₁, x_star + L₁)` (converging exponentially to `x_star`) together with global
`W₁` Gaussian approximation, `O(ε ^ (1 - θ))` population convergence on `[ε ^ β, ∞)`, and
compact-open weak convergence in `C((0, ∞), FiniteMeasure ℝ)` to `t ↦ I_fn (Z₀ t) • δ_{Z₀(t)}`.
-/
theorem theorem_predatorPrey_main
    {r₁ κ₁ h κ_star A_m x_star L₁ G_star I_L I_U L₂ L₃ A₀ A_Φ x₀ r_M η C₁ K_init K₃ : ℝ}
    {θ β ε_init : ℝ} {p k₀ : ℕ} {f δ I_fn : ℝ → ℝ} {x_m : ℝ → ℝ → ℝ}
    {n₀ : ℝ → ℝ → ℝ} {n : ℝ → ℝ → ℝ → ℝ} {C₂ β₀ : ℝ → ℝ}
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ)
    (heq : HasPredatorPreyEquilibrium r₁ κ₁ h x_star L₁ G_star I_L I_U f δ I_fn)
    (hconv : HasPredatorPreyConvexity h x_star L₁ L₂ L₃ A₀ A_Φ f δ I_fn x_m)
    (hpoly : HasPredatorPreyPolyGrowth p A_m f δ)
    (hk₀ : 1 < k₀) (hpk₀ : 2 * p + 4 ≤ 2 * k₀)
    (hrM : 0 < r_M) (hrM_lt : r_M < L₁) (hx₀ : |x₀ - x_star| < r_M)
    (hη : 0 < η) (hC₁ : 0 ≤ C₁) (hK_init : 0 ≤ K_init) (hK₃ : 0 ≤ K₃)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hβ2 : β < 2) (hε_init : 0 < ε_init)
    (hsol : ∀ {ε : ℝ}, 0 < ε → ε < ε_init →
      IsPredatorPreySolution ε r₁ κ₁ h f δ (n₀ ε) (n ε))
    (hA3 : ∀ {ε : ℝ}, 0 < ε → ε < ε_init →
      HasPredatorPreyInitialData x_star L₁ x₀ K_init K₃ ε I_fn (n ε))
    (hA5 : ∀ {ε : ℝ}, 0 < ε → ε < ε_init →
      HasPredatorPreyInitialConcentration r₁ κ₁ h κ_star x_star L₁ L₂ L₃ r_M η C₁ (C₂ ε) (β₀ ε)
        p k₀ ε f δ I_fn (n ε))
    {popCurve : ℝ → C(Set.Ioi (0 : ℝ), MeasureTheory.FiniteMeasure ℝ)}
    (hcurve : ∀ {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < ε_init),
      popCurve ε = popMeasureCurve (isPredatorPreySolution_iff_isSingleSpeciesSolution.mp
        (hsol hε hε_lt))) :
    ∃ Z₀ : ℝ → ℝ,
      IsLimitingPredatorPreyTrait h x_star L₁ x₀ f δ I_fn Z₀ ∧
      (∀ Z, IsLimitingPredatorPreyTrait h x_star L₁ x₀ f δ I_fn Z → ∀ t ≥ 0, Z t = Z₀ t) ∧
      (∀ t ≥ 0, |Z₀ t - x_star| ≤ |x₀ - x_star| * Real.exp (-A_Φ * t)) ∧
      ∃ (hρ_nn : ∀ t > 0, 0 ≤ I_fn (Z₀ t))
        (hρ_cont : ContinuousOn (fun t ↦ I_fn (Z₀ t)) (Set.Ioi 0))
        (hZ₀_cont : ContinuousOn Z₀ (Set.Ioi 0))
        (ε₀_W K_W ε₀_ρ K_ρ : ℝ),
        0 < ε₀_W ∧ 0 < K_W ∧ 0 < ε₀_ρ ∧ 0 < K_ρ ∧
        (∀ {ε : ℝ}, 0 < ε → ε < min ε_init ε₀_W →
          ∀ t ≥ 0,
            (TauCeti.wassersteinEDist 1 (traitMeasure (n ε) t)
              (approxGaussianMeasure ε (Z₀ t))).toReal ≤
              K_W * ((TauCeti.wassersteinEDist 1 (traitMeasure (n ε) 0)
                (approxGaussianMeasure ε (Z₀ 0))).toReal + ε ^ (1 - θ))) ∧
        (∀ {ε : ℝ}, 0 < ε → ε < min ε_init ε₀_ρ →
          ∀ t ≥ ε ^ β,
            |popSize (n ε) t - I_fn (Z₀ t)| ≤ K_ρ * ε ^ (1 - θ)) ∧
        Tendsto popCurve (𝓝[>] (0 : ℝ))
          (𝓝 (limitingPopMeasureCurve hρ_nn hρ_cont hZ₀_cont)) := by
  have hx₀_Ioo : x₀ ∈ Set.Ioo (x_star - L₁) (x_star + L₁) := by
    rcases abs_lt.mp (hx₀.trans hrM_lt) with ⟨ha, hb⟩; exact ⟨by linarith, by linarith⟩
  obtain ⟨Z₀, hZ₀, huniq, hexp⟩ := exists_isLimitingPredatorPreyTrait hreg heq hconv hx₀_Ioo
  rcases hasPredatorPreyEquilibrium_iff.mp heq with ⟨_, _, hIL, _, hI_cont, hbranch, _⟩
  have hρ_nn : ∀ t > 0, 0 ≤ I_fn (Z₀ t) := fun t ht ↦
    (lt_trans hIL (hbranch (Z₀ t) (hZ₀.2.2.1 t ht.le)).1).le
  have hρ_cont : ContinuousOn (fun t ↦ I_fn (Z₀ t)) (Set.Ioi 0) :=
    hI_cont.comp (hZ₀.2.1.mono Ioi_subset_Ici_self) fun t ht ↦ hZ₀.2.2.1 t ht.le
  have hZ₀_cont : ContinuousOn Z₀ (Set.Ioi 0) := hZ₀.2.1.mono Ioi_subset_Ici_self
  obtain ⟨ε₀_W, hε₀_W, K_W, hKW_pos, hW⟩ :=
    theorem_predatorPrey_wasserstein hreg heq hconv hpoly hk₀ hpk₀ hrM hrM_lt hx₀
      hη hC₁ hK_init hK₃ hθ0 hθ1 hZ₀
  obtain ⟨ε₀_ρ, hε₀_ρ, K_ρ, hKρ_pos, hρ⟩ :=
    theorem_predatorPrey_population_rate hreg heq hconv hpoly hk₀ hpk₀ hrM hrM_lt hx₀
      hη hC₁ hK_init hK₃ hθ0 hθ1 hβ2 hZ₀
  have hconv_meas := theorem_predatorPrey_measure_convergence hreg heq hconv hpoly hk₀ hpk₀
    hrM hrM_lt hx₀ hη hC₁ hK_init hK₃ hε_init hZ₀ hsol hA3 hA5 hcurve hρ_nn hρ_cont hZ₀_cont
  refine ⟨Z₀, hZ₀, huniq, hexp, hρ_nn, hρ_cont, hZ₀_cont,
    ε₀_W, K_W, ε₀_ρ, K_ρ, hε₀_W, hKW_pos, hε₀_ρ, hKρ_pos, ?_, ?_, hconv_meas⟩
  · intro ε hε hε_lt t ht
    have hε_init_lt : ε < ε_init := lt_of_lt_of_le hε_lt (min_le_left _ _)
    have hε_W_lt : ε < ε₀_W := lt_of_lt_of_le hε_lt (min_le_right _ _)
    exact (hW hε hε_W_lt (hsol hε hε_init_lt) (hA3 hε hε_init_lt)
      (hA5 hε hε_init_lt)).2.1 t ht
  · intro ε hε hε_lt t ht
    have hε_init_lt : ε < ε_init := lt_of_lt_of_le hε_lt (min_le_left _ _)
    have hε_ρ_lt : ε < ε₀_ρ := lt_of_lt_of_le hε_lt (min_le_right _ _)
    exact hρ hε hε_ρ_lt (hsol hε hε_init_lt) (hA3 hε hε_init_lt)
      (hA5 hε hε_init_lt) t ht

end Papers.arxiv_2501_07379
