module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anqi Dong, Karl Henrik Johansson, Johan
   Karlsson, "Optimization of continuous-flow over traffic networks with fundamental diagram
   constraints", arXiv:2511.00500, https://arxiv.org/abs/2511.00500. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries: Dynamical Optimal Transport, Fundamental Diagrams, and LWR Models

Formalization of Section 2 (`\label{sec:prelim}`) of Anqi Dong, Karl Henrik Johansson, and
Johan Karlsson, *"Optimization of continuous-flow over traffic networks with fundamental diagram
constraints"* (`arXiv:2511.00500`):

1. **Dynamical optimal mass transport**: Benamou–Brenier kinetic energy `continuousKineticEnergy`
   and action `continuousKineticAction`, weak solutions `IsContinuitySolution` of
   $\partial_t \rho + \nabla_x \cdot m = 0$ on $(0, 1) \times \mathbb{R}^n$, dynamical squared
   2-Wasserstein distance `benamouBrenierW2Sq`, and displacement interpolation
   `displacementInterpolation`.
2. **Fundamental diagram and LWR model**: Greenshields velocity `greenshieldsVelocity` and flux
   `greenshieldsFlux`, nonnegativity, peak flux $v_0 \hat{\rho} / 4$ at $\hat{\rho} / 2$,
   concavity, strict concavity, differentiability, weak and classical LWR solutions
   (`IsLWRWeakSolution`, `IsLWRClassicalSolution`), `IsLWRClassicalSolution.isLWRWeakSolution`, and
   uniform density solutions.
3. **Fundamental-diagram-constrained optimal transport**: `IsContinuousFDConstrained`,
   `continuousFDConstrainedOT`, `benamouBrenierW2Sq_le_continuousFDConstrainedOT`,
   `convex_continuousFDConstrained_set`, and a stationary uniform-box witness.

## Main declarations

- `Papers.«arxiv-2511.00500».continuousKineticEnergy`, `continuousKineticAction`,
  `IsContinuitySolution`, `benamouBrenierW2Sq`, `displacementInterpolation`.
- `Papers.«arxiv-2511.00500».greenshieldsVelocity`, `greenshieldsFlux`,
  `greenshieldsFlux_nonneg_iff`, `greenshieldsFlux_le_max`, `concaveOn_greenshieldsFlux`,
  `strictConcaveOn_greenshieldsFlux`, `IsLWRWeakSolution`, `IsLWRClassicalSolution`,
  `IsLWRClassicalSolution.isLWRWeakSolution`.
- `Papers.«arxiv-2511.00500».IsContinuousFDConstrained`, `continuousFDConstrainedOT`,
  `benamouBrenierW2Sq_le_continuousFDConstrainedOT`, `convex_continuousFDConstrained_set`,
  `stationaryBoxDensity`.

## Source correspondence

- `main.tex`, Section 2 (`\label{sec:prelim}`, lines 103–177):
  Section 2.1 (lines 106–128), Section 2.2 (lines 131–158), Section 2.3 (lines 160–177).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2511_00500

/-! ### Section 2.1: Dynamical Optimal Mass Transport -/

/-- Instantaneous Benamou–Brenier kinetic energy
$\mathcal{L}(\rho, m) = \int_{\mathbb{R}^n} \frac{\|m(x)\|^2}{2\,\rho(x)}\,dx$,
defined via the extended-real perspective integrand to avoid division-by-zero artifacts when
$\rho(x) \le 0$. -/
def continuousKineticEnergy (n : ℕ) (ρ : (Fin n → ℝ) → ℝ)
    (m : (Fin n → ℝ) → (Fin n → ℝ)) : ℝ≥0∞ :=
  ∫⁻ x : Fin n → ℝ,
    if m x = 0 then 0
    else if ρ x ≤ 0 then ⊤
    else ENNReal.ofReal (‖WithLp.toLp 2 (m x)‖ ^ 2 / (2 * ρ x))

/-- Definitional unfolding lemma for `continuousKineticEnergy`. -/
theorem continuousKineticEnergy_def (n : ℕ) (ρ : (Fin n → ℝ) → ℝ)
    (m : (Fin n → ℝ) → (Fin n → ℝ)) :
    continuousKineticEnergy n ρ m = ∫⁻ x : Fin n → ℝ,
      if m x = 0 then 0 else if ρ x ≤ 0 then ⊤
      else ENNReal.ofReal (‖WithLp.toLp 2 (m x)‖ ^ 2 / (2 * ρ x)) := rfl

/-- Zero momentum yields zero instantaneous kinetic energy regardless of the density profile. -/
@[simp]
theorem continuousKineticEnergy_eq_zero_of_zero (n : ℕ) (ρ : (Fin n → ℝ) → ℝ) :
    continuousKineticEnergy n ρ 0 = 0 := by simp [continuousKineticEnergy]

/-- Total Benamou–Brenier kinetic action $\int_0^1 \mathcal{L}(\rho(t), m(t))\,dt$ over the unit
time horizon. -/
def continuousKineticAction (n : ℕ) (ρ : ℝ → (Fin n → ℝ) → ℝ)
    (m : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) : ℝ≥0∞ :=
  ∫⁻ t in Ioc (0 : ℝ) 1, continuousKineticEnergy n (ρ t) (m t)

/-- Definitional unfolding lemma for `continuousKineticAction`. -/
theorem continuousKineticAction_def (n : ℕ) (ρ : ℝ → (Fin n → ℝ) → ℝ)
    (m : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) :
    continuousKineticAction n ρ m =
      ∫⁻ t in Ioc (0 : ℝ) 1, continuousKineticEnergy n (ρ t) (m t) := rfl

/-- Zero momentum yields zero kinetic action over `[0, 1]`. -/
@[simp]
theorem continuousKineticAction_eq_zero_of_zero (n : ℕ) (ρ : ℝ → (Fin n → ℝ) → ℝ) :
    continuousKineticAction n ρ 0 = 0 := by simp [continuousKineticAction]

/-- Weak solution of the continuity equation $\partial_t \rho(t, x) + \nabla_x \cdot m(t, x) = 0$
on $(0, 1) \times \mathbb{R}^n$ with probability density marginals $\rho(0) = \rho_0$ and
$\rho(1) = \rho_1$. -/
structure IsContinuitySolution (n : ℕ) (ρ₀ ρ₁ : (Fin n → ℝ) → ℝ)
    (ρ : ℝ → (Fin n → ℝ) → ℝ) (m : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) : Prop where
  /-- Initial density marginal at $t = 0$. -/
  marginal_zero : ρ 0 = ρ₀
  /-- Terminal density marginal at $t = 1$. -/
  marginal_one : ρ 1 = ρ₁
  /-- Pointwise nonnegativity of the density for all $t \in [0, 1]$. -/
  nonneg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 0 ≤ ρ t x
  /-- Unit total mass $\int_{\mathbb{R}^n} \rho(t, x)\,dx = 1$ for all $t \in [0, 1]$. -/
  integral_eq_one : ∀ t ∈ Icc (0 : ℝ) 1, ∫ x, ρ t x = 1
  /-- Local integrability of the spacetime density on $(0, 1) \times \mathbb{R}^n$. -/
  locallyIntegrable_density :
    LocallyIntegrableOn (fun p : ℝ × (Fin n → ℝ) ↦ ρ p.1 p.2) (Ioo 0 1 ×ˢ univ)
  /-- Local integrability of the spacetime momentum on $(0, 1) \times \mathbb{R}^n$. -/
  locallyIntegrable_momentum :
    LocallyIntegrableOn (fun p : ℝ × (Fin n → ℝ) ↦ m p.1 p.2) (Ioo 0 1 ×ˢ univ)
  /-- Weak continuity equation against $C_c^1$ test functions supported in
  $(0, 1) \times \mathbb{R}^n$. -/
  weak_eq : ∀ ⦃φ : ℝ × (Fin n → ℝ) → ℝ⦄,
    ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 1 ×ˢ univ →
    ∫ t in Ioo (0 : ℝ) 1, ∫ x, fderiv ℝ φ (t, x) (ρ t x, m t x) = 0

/-- For any `t ∈ [0, 1]`, the spatial density slice `ρ t` of a continuity-equation solution is
integrable on $\mathbb{R}^n$. -/
theorem IsContinuitySolution.integrable {n : ℕ} {ρ₀ ρ₁ : (Fin n → ℝ) → ℝ}
    {ρ : ℝ → (Fin n → ℝ) → ℝ} {m : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (h : IsContinuitySolution n ρ₀ ρ₁ ρ m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Integrable (ρ t) := by
  by_contra hnot; linarith [integral_undef hnot, h.integral_eq_one t ht]

private lemma integrableOn_fderiv_continuity {n : ℕ}
    {ρ : ℝ → (Fin n → ℝ) → ℝ} {m : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hρ : LocallyIntegrableOn (fun p : ℝ × (Fin n → ℝ) ↦ ρ p.1 p.2) (Ioo 0 1 ×ˢ univ))
    (hm : LocallyIntegrableOn (fun p : ℝ × (Fin n → ℝ) ↦ m p.1 p.2) (Ioo 0 1 ×ˢ univ))
    {φ : ℝ × (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ioo 0 1 ×ˢ univ) :
    IntegrableOn (fun p : ℝ × (Fin n → ℝ) ↦ fderiv ℝ φ p (ρ p.1 p.2, m p.1 p.2))
      (Ioo 0 1 ×ˢ univ) := by
  set K : Set (ℝ × (Fin n → ℝ)) := tsupport φ
  have hK_closed : IsClosed K := isClosed_tsupport φ
  have hρK := hρ.integrableOn_compact_subset hφs hφc
  have hmK := hm.integrableOn_compact_subset hφs hφc
  have hL_cont : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := hφc.exists_bound_of_continuousOn hL_cont.continuousOn
  have hΦK : IntegrableOn (fun p : ℝ × (Fin n → ℝ) ↦ fderiv ℝ φ p (ρ p.1 p.2, m p.1 p.2)) K := by
    have hcoord : (fun p : ℝ × (Fin n → ℝ) ↦ fderiv ℝ φ p (ρ p.1 p.2, m p.1 p.2)) =
        fun p ↦ ρ p.1 p.2 * fderiv ℝ φ p (1, 0) +
          ∑ i : Fin n, m p.1 p.2 i * fderiv ℝ φ p (0, Pi.single i 1) := by
      ext p
      have hvec : (ρ p.1 p.2, m p.1 p.2) =
          ρ p.1 p.2 • (1, (0 : Fin n → ℝ)) +
            ∑ i : Fin n, m p.1 p.2 i • ((0 : ℝ), Pi.single i (1 : ℝ)) := by
        ext <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      rw [hvec, map_add, map_sum, map_smul, smul_eq_mul]
      exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul])
    refine ((hρK.norm.add hmK.norm).const_mul C).mono' ?_ ?_
    · rw [hcoord]
      refine (hρK.aestronglyMeasurable.mul
        (hL_cont.clm_apply continuous_const).aestronglyMeasurable).add
        (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
          ((continuous_apply i).comp_aestronglyMeasurable hmK.aestronglyMeasurable).mul
            (hL_cont.clm_apply continuous_const).aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem hK_closed.measurableSet] with p hp
      refine (ContinuousLinearMap.le_opNorm (fderiv ℝ φ p) _).trans ?_
      exact mul_le_mul (hC p hp) (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _))
        (norm_nonneg _) ((norm_nonneg _).trans (hC p hp))
  have hΦ_eq : EqOn (fun p : ℝ × (Fin n → ℝ) ↦ fderiv ℝ φ p (ρ p.1 p.2, m p.1 p.2))
      (K.indicator fun p ↦ fderiv ℝ φ p (ρ p.1 p.2, m p.1 p.2)) (Ioo 0 1 ×ˢ univ) := fun p _ ↦ by
    by_cases hp : p ∈ K
    · simp [indicator_of_mem hp]
    · simp [indicator_of_notMem hp, fderiv_of_notMem_tsupport ℝ hp]
  rw [integrableOn_congr_fun hΦ_eq (measurableSet_Ioo.prod MeasurableSet.univ)]
  exact ((integrable_indicator_iff hK_closed.measurableSet).2 hΦK).integrableOn.mono_set
    (subset_univ _)

private lemma continuity_add_smul {n : ℕ}
    {ρ₁ ρ₂ : ℝ → (Fin n → ℝ) → ℝ} {m₁ m₂ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hρ₁ : LocallyIntegrableOn (fun p : ℝ × (Fin n → ℝ) ↦ ρ₁ p.1 p.2) (Ioo 0 1 ×ˢ univ))
    (hm₁ : LocallyIntegrableOn (fun p : ℝ × (Fin n → ℝ) ↦ m₁ p.1 p.2) (Ioo 0 1 ×ˢ univ))
    (hρ₂ : LocallyIntegrableOn (fun p : ℝ × (Fin n → ℝ) ↦ ρ₂ p.1 p.2) (Ioo 0 1 ×ˢ univ))
    (hm₂ : LocallyIntegrableOn (fun p : ℝ × (Fin n → ℝ) ↦ m₂ p.1 p.2) (Ioo 0 1 ×ˢ univ))
    (hw₁ : ∀ ⦃φ : ℝ × (Fin n → ℝ) → ℝ⦄, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo 0 1 ×ˢ univ →
      ∫ t in Ioo (0 : ℝ) 1, ∫ x, fderiv ℝ φ (t, x) (ρ₁ t x, m₁ t x) = 0)
    (hw₂ : ∀ ⦃φ : ℝ × (Fin n → ℝ) → ℝ⦄, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo 0 1 ×ˢ univ →
      ∫ t in Ioo (0 : ℝ) 1, ∫ x, fderiv ℝ φ (t, x) (ρ₂ t x, m₂ t x) = 0)
    (a b : ℝ) ⦃φ : ℝ × (Fin n → ℝ) → ℝ⦄ (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ioo 0 1 ×ˢ univ) :
    ∫ t in Ioo (0 : ℝ) 1,
      ∫ x, fderiv ℝ φ (t, x) ((a • ρ₁ + b • ρ₂) t x, (a • m₁ + b • m₂) t x) = 0 := by
  have hint₁ := integrableOn_fderiv_continuity hρ₁ hm₁ hφ hφc hφs
  have hint₂ := integrableOn_fderiv_continuity hρ₂ hm₂ hφ hφc hφs
  have hprod : volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set (Fin n → ℝ))) =
      (volume.restrict (Ioo (0 : ℝ) 1)).prod volume := by
    rw [show (volume : Measure (ℝ × (Fin n → ℝ))) = volume.prod volume from rfl,
      ← Measure.prod_restrict, Measure.restrict_univ]
  rw [IntegrableOn, hprod] at hint₁ hint₂
  have hcongr : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      (∫ x, fderiv ℝ φ (t, x) ((a • ρ₁ + b • ρ₂) t x, (a • m₁ + b • m₂) t x)) =
      a * (∫ x, fderiv ℝ φ (t, x) (ρ₁ t x, m₁ t x)) +
      b * (∫ x, fderiv ℝ φ (t, x) (ρ₂ t x, m₂ t x)) := by
    filter_upwards [hint₁.prod_right_ae, hint₂.prod_right_ae] with t ht₁ ht₂
    have hpt : (fun x ↦ fderiv ℝ φ (t, x) ((a • ρ₁ + b • ρ₂) t x, (a • m₁ + b • m₂) t x)) =
        fun x ↦ a * fderiv ℝ φ (t, x) (ρ₁ t x, m₁ t x) +
          b * fderiv ℝ φ (t, x) (ρ₂ t x, m₂ t x) := by
      ext x
      have hpair : ((a • ρ₁ + b • ρ₂) t x, (a • m₁ + b • m₂) t x) =
          a • (ρ₁ t x, m₁ t x) + b • (ρ₂ t x, m₂ t x) := by
        ext <;> simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hpair, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [hpt, integral_add (ht₁.const_mul a) (ht₂.const_mul b),
      integral_const_mul, integral_const_mul]
  rw [setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).1 hcongr),
    integral_add (hint₁.integral_prod_left.const_mul a) (hint₂.integral_prod_left.const_mul b),
    integral_const_mul, integral_const_mul, hw₁ hφ hφc hφs, hw₂ hφ hφc hφs]
  ring

/-- Benamou–Brenier dynamical squared 2-Wasserstein distance
$\mathcal{W}_2^2(\rho_0, \rho_1) = \inf \{ \mathcal{A}(\rho, m) \mid
\mathrm{IsContinuitySolution}\,n\,\rho_0\,\rho_1\,\rho\,m \}$. -/
def benamouBrenierW2Sq (n : ℕ) (ρ₀ ρ₁ : (Fin n → ℝ) → ℝ) : ℝ≥0∞ :=
  ⨅ (ρ : ℝ → (Fin n → ℝ) → ℝ) (m : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (_ : IsContinuitySolution n ρ₀ ρ₁ ρ m), continuousKineticAction n ρ m

/-- Definitional unfolding lemma for `benamouBrenierW2Sq`. -/
theorem benamouBrenierW2Sq_def (n : ℕ) (ρ₀ ρ₁ : (Fin n → ℝ) → ℝ) :
    benamouBrenierW2Sq n ρ₀ ρ₁ =
      ⨅ (ρ : ℝ → (Fin n → ℝ) → ℝ) (m : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
        (_ : IsContinuitySolution n ρ₀ ρ₁ ρ m), continuousKineticAction n ρ m := rfl

/-- McCann displacement interpolation $\rho_t = ((1 - t)\mathrm{Id} + t T)_{\#}\mu_0$ along a
transport map $T : \mathbb{R}^n \to \mathbb{R}^n$. -/
def displacementInterpolation (n : ℕ) (μ₀ : Measure (Fin n → ℝ))
    (T : (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ) : Measure (Fin n → ℝ) :=
  μ₀.map fun x ↦ (1 - t) • x + t • T x

/-- Definitional unfolding lemma for `displacementInterpolation`. -/
theorem displacementInterpolation_def (n : ℕ) (μ₀ : Measure (Fin n → ℝ))
    (T : (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ) :
    displacementInterpolation n μ₀ T t = μ₀.map fun x ↦ (1 - t) • x + t • T x := rfl

/-- At $t = 0$, displacement interpolation recovers the initial measure $\mu_0$. -/
@[simp]
theorem displacementInterpolation_zero (n : ℕ) (μ₀ : Measure (Fin n → ℝ))
    (T : (Fin n → ℝ) → (Fin n → ℝ)) :
    displacementInterpolation n μ₀ T 0 = μ₀ := by simp [displacementInterpolation]

/-- At $t = 1$, displacement interpolation recovers the pushforward $T_{\#}\mu_0$. -/
@[simp]
theorem displacementInterpolation_one (n : ℕ) (μ₀ : Measure (Fin n → ℝ))
    (T : (Fin n → ℝ) → (Fin n → ℝ)) :
    displacementInterpolation n μ₀ T 1 = μ₀.map T := by simp [displacementInterpolation]

/-- Displacement interpolation preserves probability measures for any `μ₀`-almost-everywhere
measurable map `T`. -/
theorem displacementInterpolation_isProbabilityMeasure (n : ℕ)
    (μ₀ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ₀]
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hT : AEMeasurable T μ₀) (t : ℝ) :
    IsProbabilityMeasure (displacementInterpolation n μ₀ T t) :=
  ⟨by
    have hmeas : AEMeasurable (fun x : Fin n → ℝ ↦ (1 - t) • x + t • T x) μ₀ :=
      (measurable_id.const_smul (1 - t)).aemeasurable.add (hT.const_smul t)
    rw [displacementInterpolation, Measure.map_apply_of_aemeasurable hmeas MeasurableSet.univ,
      preimage_univ, measure_univ]⟩

/-! ### Section 2.2: Fundamental Diagram and LWR Model -/

/-- Greenshields velocity–density relation $v(\rho) = v_0 (1 - \rho / \hat{\rho})$ for free-flow
speed $v_0$ and jam density $\hat{\rho}$. -/
def greenshieldsVelocity (v₀ rhoHat rho : ℝ) : ℝ := v₀ * (1 - rho / rhoHat)

/-- Greenshields fundamental diagram flux $\mathcal{Q}(\rho) = v_0 \rho (1 - \rho / \hat{\rho})$
for free-flow speed $v_0$ and jam density $\hat{\rho}$. -/
def greenshieldsFlux (v₀ rhoHat rho : ℝ) : ℝ := v₀ * rho * (1 - rho / rhoHat)

/-- Definitional unfolding lemma for `greenshieldsVelocity`. -/
theorem greenshieldsVelocity_def (v₀ rhoHat rho : ℝ) :
    greenshieldsVelocity v₀ rhoHat rho = v₀ * (1 - rho / rhoHat) := rfl

/-- Definitional unfolding lemma for `greenshieldsFlux`. -/
theorem greenshieldsFlux_def (v₀ rhoHat rho : ℝ) :
    greenshieldsFlux v₀ rhoHat rho = v₀ * rho * (1 - rho / rhoHat) := rfl

/-- Flux equals density times Greenshields velocity: $\mathcal{Q}(\rho) = \rho v(\rho)$. -/
theorem greenshieldsFlux_eq_mul_velocity (v₀ rhoHat rho : ℝ) :
    greenshieldsFlux v₀ rhoHat rho = rho * greenshieldsVelocity v₀ rhoHat rho := by
  simp only [greenshieldsFlux, greenshieldsVelocity]; ring

/-- Greenshields flux vanishes at vacuum density $\rho = 0$. -/
@[simp]
theorem greenshieldsFlux_zero (v₀ rhoHat : ℝ) :
    greenshieldsFlux v₀ rhoHat 0 = 0 := by simp [greenshieldsFlux]

/-- Greenshields flux vanishes at jam density $\rho = \hat{\rho}$. -/
@[simp]
theorem greenshieldsFlux_jam (v₀ rhoHat : ℝ) :
    greenshieldsFlux v₀ rhoHat rhoHat = 0 := by
  by_cases h : rhoHat = 0 <;> simp [greenshieldsFlux, h]

/-- For positive free-flow speed $v_0 > 0$ and jam density $\hat{\rho} > 0$, the Greenshields
flux is nonnegative if and only if $0 \le \rho \le \hat{\rho}$. -/
theorem greenshieldsFlux_nonneg_iff {v₀ rhoHat : ℝ} (hv₀ : 0 < v₀) (hrhoHat : 0 < rhoHat)
    (rho : ℝ) :
    0 ≤ greenshieldsFlux v₀ rhoHat rho ↔ 0 ≤ rho ∧ rho ≤ rhoHat := by
  rw [greenshieldsFlux_def]
  constructor
  · intro h
    have h1 : 0 ≤ rho * (1 - rho / rhoHat) :=
      nonneg_of_mul_nonneg_right (by simpa [mul_assoc] using h) hv₀
    refine ⟨?_, ?_⟩
    · by_contra! hneg
      linarith [mul_neg_of_neg_of_pos hneg (by linarith [div_neg_of_neg_of_pos hneg hrhoHat] :
        0 < 1 - rho / rhoHat)]
    · by_contra! hgt
      linarith [mul_neg_of_pos_of_neg (lt_trans hrhoHat hgt)
        (by linarith [(one_lt_div hrhoHat).2 hgt] : 1 - rho / rhoHat < 0)]
  · rintro ⟨h0, h1⟩
    exact mul_nonneg (mul_nonneg hv₀.le h0) (sub_nonneg.2 ((div_le_one hrhoHat).2 h1))

/-- Maximum capacity bound $\mathcal{Q}(\rho) \le v_0 \hat{\rho} / 4$ for $v_0 \ge 0$ and
$\hat{\rho} > 0$. -/
theorem greenshieldsFlux_le_max {v₀ rhoHat : ℝ} (hv₀ : 0 ≤ v₀) (hrhoHat : 0 < rhoHat)
    (rho : ℝ) :
    greenshieldsFlux v₀ rhoHat rho ≤ v₀ * rhoHat / 4 := by
  have hdiff : v₀ * rhoHat / 4 - greenshieldsFlux v₀ rhoHat rho =
      (v₀ / rhoHat) * (rho - rhoHat / 2) ^ 2 := by
    rw [greenshieldsFlux_def]; field_simp [hrhoHat.ne']; ring
  linarith [mul_nonneg (div_nonneg hv₀ hrhoHat.le) (sq_nonneg (rho - rhoHat / 2))]

/-- Optimal flux $m_{\mathrm{opt}} = v_0 \hat{\rho} / 4$ is attained at half the jam density
$\rho_{\mathrm{opt}} = \hat{\rho} / 2$. -/
theorem greenshieldsFlux_at_half_jam (v₀ : ℝ) {rhoHat : ℝ} (hrhoHat : rhoHat ≠ 0) :
    greenshieldsFlux v₀ rhoHat (rhoHat / 2) = v₀ * rhoHat / 4 := by
  rw [greenshieldsFlux_def]; field_simp [hrhoHat]; ring

/-- Optimal velocity at half the jam density equals half the free-flow speed:
$v(\hat{\rho} / 2) = v_0 / 2$. -/
theorem greenshieldsVelocity_at_half_jam (v₀ : ℝ) {rhoHat : ℝ} (hrhoHat : rhoHat ≠ 0) :
    greenshieldsVelocity v₀ rhoHat (rhoHat / 2) = v₀ / 2 := by
  rw [greenshieldsVelocity_def]; field_simp [hrhoHat]; ring

private lemma greenshieldsFlux_convex_comb_sub {v₀ rhoHat : ℝ} (hrhoHat : rhoHat ≠ 0)
    (x y a b : ℝ) (hab : a + b = 1) :
    greenshieldsFlux v₀ rhoHat (a * x + b * y) -
      (a * greenshieldsFlux v₀ rhoHat x + b * greenshieldsFlux v₀ rhoHat y) =
      (v₀ / rhoHat) * a * b * (x - y) ^ 2 := by
  obtain rfl : b = 1 - a := eq_sub_of_add_eq' hab
  simp only [greenshieldsFlux]; field_simp [hrhoHat]; ring

/-- Concavity of the Greenshields fundamental diagram $\mathcal{Q}$ on $\mathbb{R}$ when $v_0 \ge 0$
and $\hat{\rho} > 0$. -/
theorem concaveOn_greenshieldsFlux {v₀ rhoHat : ℝ} (hv₀ : 0 ≤ v₀) (hrhoHat : 0 < rhoHat) :
    ConcaveOn ℝ univ (greenshieldsFlux v₀ rhoHat) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hdiff := greenshieldsFlux_convex_comb_sub (v₀ := v₀) hrhoHat.ne' x y a b hab
  linarith [mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hv₀ hrhoHat.le) ha) hb)
    (sq_nonneg (x - y))]

/-- Strict concavity of the Greenshields fundamental diagram $\mathcal{Q}$ on $\mathbb{R}$ when
$v_0 > 0$ and $\hat{\rho} > 0$. -/
theorem strictConcaveOn_greenshieldsFlux {v₀ rhoHat : ℝ} (hv₀ : 0 < v₀) (hrhoHat : 0 < rhoHat) :
    StrictConcaveOn ℝ univ (greenshieldsFlux v₀ rhoHat) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hdiff := greenshieldsFlux_convex_comb_sub (v₀ := v₀) hrhoHat.ne' x y a b hab
  linarith [mul_pos (mul_pos (mul_pos (div_pos hv₀ hrhoHat) ha) hb)
    (sq_pos_of_ne_zero (sub_ne_zero.2 hxy))]

/-- Derivative $\mathcal{Q}'(\rho) = v_0 (1 - 2\rho / \hat{\rho})$ of the Greenshields flux. -/
theorem hasDerivAt_greenshieldsFlux (v₀ rhoHat rho : ℝ) :
    HasDerivAt (greenshieldsFlux v₀ rhoHat) (v₀ * (1 - 2 * rho / rhoHat)) rho := by
  have h1 : HasDerivAt (fun r : ℝ ↦ v₀ * r) v₀ rho := by
    simpa using (hasDerivAt_id rho).const_mul v₀
  have h2 : HasDerivAt (fun r : ℝ ↦ 1 - r / rhoHat) (-(1 / rhoHat)) rho := by
    simpa using ((hasDerivAt_id rho).div_const rhoHat).const_sub (1 : ℝ)
  convert h1.mul h2 using 1
  · ext r; simp [greenshieldsFlux, div_eq_mul_inv]
  · ring

/-- Smoothness of the Greenshields flux function $\mathcal{Q}$. -/
theorem contDiff_greenshieldsFlux (v₀ rhoHat : ℝ) (k : WithTop ℕ∞) :
    ContDiff ℝ k (greenshieldsFlux v₀ rhoHat) :=
  (contDiff_const.mul contDiff_id).mul (contDiff_const.sub (contDiff_id.div_const rhoHat))

/-- Weak solution of the one-dimensional Lighthill–Whitham–Richards (LWR) conservation law
$\partial_t \rho(t, x) + \partial_x \mathcal{Q}(\rho(t, x)) = 0$ on $(0, \infty) \times \mathbb{R}$
against $C_c^1$ test functions. -/
structure IsLWRWeakSolution (v₀ rhoHat : ℝ) (ρ : ℝ → ℝ → ℝ) : Prop where
  /-- Local integrability of the density field on $(0, \infty) \times \mathbb{R}$. -/
  locallyIntegrable_density : LocallyIntegrableOn (Function.uncurry ρ) (Ioi (0 : ℝ) ×ˢ univ)
  /-- Local integrability of the Greenshields flux on $(0, \infty) \times \mathbb{R}$. -/
  locallyIntegrable_flux :
    LocallyIntegrableOn (fun p : ℝ × ℝ ↦ greenshieldsFlux v₀ rhoHat (ρ p.1 p.2))
      (Ioi (0 : ℝ) ×ˢ univ)
  /-- Weak conservation law identity against $C_c^1$ test functions supported in
  $(0, \infty) \times \mathbb{R}$. -/
  weak_eq : ∀ ⦃φ : ℝ × ℝ → ℝ⦄,
    ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioi (0 : ℝ) ×ˢ univ →
    ∫ t in Ioi (0 : ℝ), ∫ x : ℝ,
      (ρ t x * deriv (fun s ↦ φ (s, x)) t +
        greenshieldsFlux v₀ rhoHat (ρ t x) * deriv (fun y ↦ φ (t, y)) x) = 0

/-- Classical $C^1$ solution of the one-dimensional LWR PDE
$\partial_t \rho(t, x) + \partial_x \mathcal{Q}(\rho(t, x)) = 0$ on
$(0, \infty) \times \mathbb{R}$. -/
structure IsLWRClassicalSolution (v₀ rhoHat : ℝ) (ρ : ℝ → ℝ → ℝ) : Prop where
  /-- Continuous differentiability of $(t, x) \mapsto \rho(t, x)$ on
  $(0, \infty) \times \mathbb{R}$. -/
  contDiff : ContDiffOn ℝ 1 (Function.uncurry ρ) (Ioi (0 : ℝ) ×ˢ univ)
  /-- Pointwise LWR conservation law on $(0, \infty) \times \mathbb{R}$. -/
  pde : ∀ t > (0 : ℝ), ∀ x : ℝ,
    deriv (fun s ↦ ρ s x) t + deriv (fun y ↦ greenshieldsFlux v₀ rhoHat (ρ t y)) x = 0

private lemma hasDerivAt_uncurry_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × E → ℝ} {t : ℝ} {x : E} (hf : DifferentiableAt ℝ f (t, x)) :
    HasDerivAt (fun s ↦ f (s, x)) (fderiv ℝ f (t, x) (1, 0)) t :=
  hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

private lemma hasDerivAt_uncurry_snd {f : ℝ × ℝ → ℝ} {t x : ℝ}
    (hf : DifferentiableAt ℝ f (t, x)) :
    HasDerivAt (fun y ↦ f (t, y)) (fderiv ℝ f (t, x) (0, 1)) x :=
  hf.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))

private lemma continuous_of_open_cover {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f : α → β} {U₁ U₂ : Set α} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hcov : U₁ ∪ U₂ = univ) (hf₁ : ContinuousOn f U₁) (hf₂ : ContinuousOn f U₂) :
    Continuous f := by
  rw [continuous_iff_continuousAt]; intro x
  rcases (hcov ▸ mem_univ x : x ∈ U₁ ∪ U₂) with hx | hx
  · exact hf₁.continuousAt (hU₁.mem_nhds hx)
  · exact hf₂.continuousAt (hU₂.mem_nhds hx)

private lemma deriv_mul_eq_zero_of_eventually {g : ℝ → ℝ} {φ : ℝ × ℝ → ℝ} {t x : ℝ}
    (h : ∀ᶠ s in 𝓝 t, (s, x) ∉ tsupport φ) :
    deriv (fun s ↦ g s * φ (s, x)) t = 0 :=
  have hev : (fun s ↦ g s * φ (s, x)) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
    h.mono fun s hs ↦ by simp [image_eq_zero_of_notMem_tsupport hs]
  by simp [hev.deriv_eq]

private lemma deriv_mul_eq_zero_of_eventually_snd {g : ℝ → ℝ} {φ : ℝ × ℝ → ℝ} {t x : ℝ}
    (h : ∀ᶠ y in 𝓝 x, (t, y) ∉ tsupport φ) :
    deriv (fun y ↦ g y * φ (t, y)) x = 0 :=
  have hev : (fun y ↦ g y * φ (t, y)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
    h.mono fun y hy ↦ by simp [image_eq_zero_of_notMem_tsupport hy]
  by simp [hev.deriv_eq]

/-- Every classical $C^1$ solution of the LWR equation is a weak solution, proved via Fubini's
theorem and integration by parts against compactly supported $C^1$ test functions. -/
theorem IsLWRClassicalSolution.isLWRWeakSolution {v₀ rhoHat : ℝ} {ρ : ℝ → ℝ → ℝ}
    (h : IsLWRClassicalSolution v₀ rhoHat ρ) :
    IsLWRWeakSolution v₀ rhoHat ρ := by
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  refine ⟨h.contDiff.continuousOn.locallyIntegrableOn hopen.measurableSet,
    ((contDiff_greenshieldsFlux v₀ rhoHat ⊤).continuous.comp_continuousOn
      h.contDiff.continuousOn).locallyIntegrableOn hopen.measurableSet, ?_⟩
  intro φ hφ hφc hφs
  by_cases hne : (tsupport φ).Nonempty
  · obtain ⟨p_tmin, hp_tmin, hmin_t⟩ := hφc.exists_isMinOn hne continuous_fst.continuousOn
    obtain ⟨p_tmax, hp_tmax, hmax_t⟩ := hφc.exists_isMaxOn hne continuous_fst.continuousOn
    obtain ⟨p_xmin, hp_xmin, hmin_x⟩ := hφc.exists_isMinOn hne continuous_snd.continuousOn
    obtain ⟨p_xmax, hp_xmax, hmax_x⟩ := hφc.exists_isMaxOn hne continuous_snd.continuousOn
    set t₀ := p_tmin.1; set T := p_tmax.1; set a := p_xmin.2; set b := p_xmax.2
    have ht₀_pos : 0 < t₀ := (hφs hp_tmin).1
    have ht₀_le_T : t₀ ≤ T := hmin_t hp_tmax; have ha_le_b : a ≤ b := hmin_x hp_xmax
    have hbox : tsupport φ ⊆ Icc t₀ T ×ˢ Icc a b := fun p hp ↦
      ⟨⟨hmin_t hp, hmax_t hp⟩, ⟨hmin_x hp, hmax_x hp⟩⟩
    set F₁ : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ ρ s p.2 * φ (s, p.2)) p.1
    set F₂ : ℝ × ℝ → ℝ :=
      fun p ↦ deriv (fun y ↦ greenshieldsFlux v₀ rhoHat (ρ p.1 y) * φ (p.1, y)) p.2
    have hρ_diff : ∀ t > (0 : ℝ), ∀ x : ℝ,
        DifferentiableAt ℝ (Function.uncurry ρ) (t, x) := fun t ht x ↦
      (h.contDiff.differentiableOn one_ne_zero (t, x) ⟨ht, mem_univ _⟩).differentiableAt
        (hopen.mem_nhds ⟨ht, mem_univ _⟩)
    have hF₁_deriv : ∀ t x : ℝ, HasDerivAt (fun s ↦ ρ s x * φ (s, x)) (F₁ (t, x)) t := by
      intro t x
      rcases lt_or_ge t t₀ with htt₀ | ht₀t
      · have hev : (fun s ↦ ρ s x * φ (s, x)) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
          (eventually_lt_nhds htt₀).mono fun s hs ↦ by
            have hnot : (s, x) ∉ tsupport φ := fun hm ↦ by linarith [(hbox hm).1.1]
            simp [image_eq_zero_of_notMem_tsupport hnot]
        have hd := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
        rwa [show F₁ (t, x) = 0 from hd.deriv]
      · have ht_pos : 0 < t := lt_of_lt_of_le ht₀_pos ht₀t
        exact ((hasDerivAt_uncurry_fst (hρ_diff t ht_pos x)).differentiableAt.mul
          (hasDerivAt_uncurry_fst
            (hφ.differentiable one_ne_zero (t, x))).differentiableAt).hasDerivAt
    have hF₂_deriv : ∀ t > (0 : ℝ), ∀ x : ℝ,
        HasDerivAt (fun y ↦ greenshieldsFlux v₀ rhoHat (ρ t y) * φ (t, y)) (F₂ (t, x)) x :=
      fun t ht x ↦ (((hasDerivAt_greenshieldsFlux v₀ rhoHat (ρ t x)).comp x
        (hasDerivAt_uncurry_snd (hρ_diff t ht x))).differentiableAt.mul
        (hasDerivAt_uncurry_snd
          (hφ.differentiable one_ne_zero (t, x))).differentiableAt).hasDerivAt
    have hU₁ : IsOpen (Iio t₀ ×ˢ (univ : Set ℝ)) := isOpen_Iio.prod isOpen_univ
    have hU₂ : IsOpen (Ioi (t₀ / 2) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
    have hcov : (Iio t₀ ×ˢ (univ : Set ℝ)) ∪ (Ioi (t₀ / 2) ×ˢ (univ : Set ℝ)) = univ := by
      ext ⟨t, x⟩
      simp only [mem_union, mem_prod, mem_Iio, mem_Ioi, mem_univ, and_true, iff_true]
      rcases lt_or_ge t t₀ with hlt | hle
      · exact Or.inl hlt
      · exact Or.inr (by linarith)
    have hsub : Ioi (t₀ / 2) ×ˢ (univ : Set ℝ) ⊆ Ioi (0 : ℝ) ×ˢ univ :=
      prod_mono (Ioi_subset_Ioi (by linarith)) subset_rfl
    have hDρ_cont := h.contDiff.continuousOn_fderiv_of_isOpen hopen le_rfl
    have hDφ_cont := hφ.continuous_fderiv one_ne_zero
    have hF₁_cont : Continuous F₁ := by
      refine continuous_of_open_cover hU₁ hU₂ hcov ?_ ?_
      · intro ⟨t, x⟩ ⟨(ht : t < t₀), _⟩
        have hev : F₁ =ᶠ[𝓝 (t, x)] fun _ ↦ (0 : ℝ) :=
          (continuous_fst.continuousAt.eventually (eventually_lt_nhds ht)).mono
            fun p (hp : p.1 < t₀) ↦ deriv_mul_eq_zero_of_eventually
              ((eventually_lt_nhds hp).mono fun s hs hm ↦ by linarith [(hbox hm).1.1])
        exact (continuousAt_const.congr hev.symm).continuousWithinAt
      · have heq : EqOn F₁ (fun p : ℝ × ℝ ↦
            fderiv ℝ (Function.uncurry ρ) p (1, 0) * φ p +
            Function.uncurry ρ p * fderiv ℝ φ p (1, 0)) (Ioi (t₀ / 2) ×ˢ univ) := by
          intro ⟨t, x⟩ ⟨(ht : t₀ / 2 < t), _⟩
          exact ((hasDerivAt_uncurry_fst (hρ_diff t (by linarith) x)).mul
            (hasDerivAt_uncurry_fst (hφ.differentiable one_ne_zero (t, x)))).deriv
        refine ContinuousOn.congr ?_ heq
        exact (((hDρ_cont.mono hsub).clm_apply continuousOn_const).mul
          hφ.continuous.continuousOn).add ((h.contDiff.continuousOn.mono hsub).mul
          (hDφ_cont.continuousOn.clm_apply continuousOn_const))
    have hF₂_cont : Continuous F₂ := by
      refine continuous_of_open_cover hU₁ hU₂ hcov ?_ ?_
      · intro ⟨t, x⟩ ⟨(ht : t < t₀), _⟩
        have hev : F₂ =ᶠ[𝓝 (t, x)] fun _ ↦ (0 : ℝ) :=
          (continuous_fst.continuousAt.eventually (eventually_lt_nhds ht)).mono
            fun p (hp : p.1 < t₀) ↦ deriv_mul_eq_zero_of_eventually_snd
              (Eventually.of_forall fun y hm ↦ by linarith [(hbox hm).1.1])
        exact (continuousAt_const.congr hev.symm).continuousWithinAt
      · have heq : EqOn F₂ (fun p : ℝ × ℝ ↦
            v₀ * (1 - 2 * Function.uncurry ρ p / rhoHat) *
              fderiv ℝ (Function.uncurry ρ) p (0, 1) * φ p +
            greenshieldsFlux v₀ rhoHat (Function.uncurry ρ p) *
              fderiv ℝ φ p (0, 1)) (Ioi (t₀ / 2) ×ˢ univ) := by
          intro ⟨t, x⟩ ⟨(ht : t₀ / 2 < t), _⟩
          exact (((hasDerivAt_greenshieldsFlux v₀ rhoHat (ρ t x)).comp x
            (hasDerivAt_uncurry_snd (hρ_diff t (by linarith) x))).mul
            (hasDerivAt_uncurry_snd (hφ.differentiable one_ne_zero (t, x)))).deriv
        refine ContinuousOn.congr ?_ heq
        have hρ_on := h.contDiff.continuousOn.mono hsub
        have hQ'_on : ContinuousOn
            (fun p : ℝ × ℝ ↦ v₀ * (1 - 2 * Function.uncurry ρ p / rhoHat))
            (Ioi (t₀ / 2) ×ˢ univ) :=
          continuousOn_const.mul (continuousOn_const.sub
            ((continuousOn_const.mul hρ_on).div_const rhoHat))
        have hQ_on : ContinuousOn
            (fun p : ℝ × ℝ ↦ greenshieldsFlux v₀ rhoHat (Function.uncurry ρ p))
            (Ioi (t₀ / 2) ×ˢ univ) :=
          (contDiff_greenshieldsFlux v₀ rhoHat ⊤).continuous.comp_continuousOn hρ_on
        exact ((hQ'_on.mul ((hDρ_cont.mono hsub).clm_apply continuousOn_const)).mul
          hφ.continuous.continuousOn).add
          (hQ_on.mul (hDφ_cont.continuousOn.clm_apply continuousOn_const))
    have hF₁_supp : ∀ p ∉ Icc t₀ T ×ˢ Icc a b, F₁ p = 0 := by
      rintro ⟨t, x⟩ hp
      simp only [mem_prod, mem_Icc, not_and_or, not_le] at hp
      rcases hp with (ht | ht) | (hx | hx)
      · exact deriv_mul_eq_zero_of_eventually
          ((eventually_lt_nhds ht).mono fun s hs hm ↦ by linarith [(hbox hm).1.1])
      · exact deriv_mul_eq_zero_of_eventually
          ((eventually_gt_nhds ht).mono fun s hs hm ↦ by linarith [(hbox hm).1.2])
      · exact deriv_mul_eq_zero_of_eventually
          (Eventually.of_forall fun s hm ↦ by linarith [(hbox hm).2.1])
      · exact deriv_mul_eq_zero_of_eventually
          (Eventually.of_forall fun s hm ↦ by linarith [(hbox hm).2.2])
    have hF₂_supp : ∀ p ∉ Icc t₀ T ×ˢ Icc a b, F₂ p = 0 := by
      rintro ⟨t, x⟩ hp
      simp only [mem_prod, mem_Icc, not_and_or, not_le] at hp
      rcases hp with (ht | ht) | (hx | hx)
      · exact deriv_mul_eq_zero_of_eventually_snd
          (Eventually.of_forall fun y hm ↦ by linarith [(hbox hm).1.1])
      · exact deriv_mul_eq_zero_of_eventually_snd
          (Eventually.of_forall fun y hm ↦ by linarith [(hbox hm).1.2])
      · exact deriv_mul_eq_zero_of_eventually_snd
          ((eventually_lt_nhds hx).mono fun y hy hm ↦ by linarith [(hbox hm).2.1])
      · exact deriv_mul_eq_zero_of_eventually_snd
          ((eventually_gt_nhds hx).mono fun y hy hm ↦ by linarith [(hbox hm).2.2])
    have hKbox : IsCompact (Icc t₀ T ×ˢ Icc a b) := isCompact_Icc.prod isCompact_Icc
    have hF₁_int : IntegrableOn F₁ (Ioi (0 : ℝ) ×ˢ univ) :=
      (hF₁_cont.integrable_of_hasCompactSupport (.of_support_subset_isCompact hKbox
        fun p hp ↦ by_contra fun hn ↦ hp (hF₁_supp p hn))).integrableOn
    have hF₂_int : IntegrableOn F₂ (Ioi (0 : ℝ) ×ˢ univ) :=
      (hF₂_cont.integrable_of_hasCompactSupport (.of_support_subset_isCompact hKbox
        fun p hp ↦ by_contra fun hn ↦ hp (hF₂_supp p hn))).integrableOn
    have hprod : volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) =
        (volume.restrict (Ioi (0 : ℝ))).prod volume := by
      rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
        ← Measure.prod_restrict, Measure.restrict_univ]
    have hInt₁ : ∫ p in Ioi (0 : ℝ) ×ˢ univ, F₁ p = 0 := by
      rw [IntegrableOn, hprod] at hF₁_int; rw [hprod, integral_prod_symm _ hF₁_int]
      refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      have hsub_t : Icc t₀ T ⊆ Ioc (0 : ℝ) (T + 1) :=
        fun t ht ↦ ⟨lt_of_lt_of_le ht₀_pos ht.1, by linarith [ht.2]⟩
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
          (fun t (ht : t ∈ Ioc (0 : ℝ) (T + 1)) ↦ ht.1)
          (fun t ⟨_, hnot⟩ ↦ hF₁_supp (t, x) fun hm ↦ hnot (hsub_t hm.1)),
        ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ T + 1),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF₁_deriv t x)
          ((hF₁_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 (T + 1))]
      have hnot0 : ((0 : ℝ), x) ∉ tsupport φ := fun hm ↦ by linarith [(hbox hm).1.1]
      have hnotT : (T + 1, x) ∉ tsupport φ := fun hm ↦ by linarith [(hbox hm).1.2]
      simp [image_eq_zero_of_notMem_tsupport hnot0, image_eq_zero_of_notMem_tsupport hnotT]
    have hInt₂ : ∫ p in Ioi (0 : ℝ) ×ˢ univ, F₂ p = 0 := by
      rw [IntegrableOn, hprod] at hF₂_int; rw [hprod, integral_prod _ hF₂_int]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t (ht : 0 < t) ↦ ?_
      have hsub_x : Icc a b ⊆ Ioc (a - 1) (b + 1) :=
        fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun x hnot ↦ hF₂_supp (t, x) fun hm ↦ hnot (hsub_x hm.2)),
        ← intervalIntegral.integral_of_le (by linarith : a - 1 ≤ b + 1),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF₂_deriv t ht x)
          ((hF₂_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable
            (a - 1) (b + 1))]
      have hnota : (t, a - 1) ∉ tsupport φ := fun hm ↦ by linarith [(hbox hm).2.1]
      have hnotb : (t, b + 1) ∉ tsupport φ := fun hm ↦ by linarith [(hbox hm).2.2]
      simp [image_eq_zero_of_notMem_tsupport hnota, image_eq_zero_of_notMem_tsupport hnotb]
    have hsum_int : IntegrableOn (fun p : ℝ × ℝ ↦ F₁ p + F₂ p) (Ioi (0 : ℝ) ×ˢ univ) :=
      hF₁_int.add hF₂_int
    have hsum_eq : EqOn (fun p : ℝ × ℝ ↦
        ρ p.1 p.2 * deriv (fun s ↦ φ (s, p.2)) p.1 +
        greenshieldsFlux v₀ rhoHat (ρ p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2)
        (fun p : ℝ × ℝ ↦ F₁ p + F₂ p) (Ioi (0 : ℝ) ×ˢ univ) := by
      intro ⟨t, x⟩ ⟨(ht : 0 < t), _⟩
      have hmul₁ := (hasDerivAt_uncurry_fst (hρ_diff t ht x)).mul
        (hasDerivAt_uncurry_fst (hφ.differentiable one_ne_zero (t, x)))
      have hchain := (hasDerivAt_greenshieldsFlux v₀ rhoHat (ρ t x)).comp x
        (hasDerivAt_uncurry_snd (hρ_diff t ht x))
      have hmul₂ := hchain.mul
        (hasDerivAt_uncurry_snd (hφ.differentiable one_ne_zero (t, x)))
      have hF1 : F₁ (t, x) = fderiv ℝ (Function.uncurry ρ) (t, x) (1, 0) * φ (t, x) +
          ρ t x * fderiv ℝ φ (t, x) (1, 0) := hmul₁.deriv
      have hF2 : F₂ (t, x) = v₀ * (1 - 2 * ρ t x / rhoHat) *
          fderiv ℝ (Function.uncurry ρ) (t, x) (0, 1) * φ (t, x) +
          greenshieldsFlux v₀ rhoHat (ρ t x) * fderiv ℝ φ (t, x) (0, 1) := hmul₂.deriv
      have hQx : deriv (fun y ↦ greenshieldsFlux v₀ rhoHat (ρ t y)) x =
          v₀ * (1 - 2 * ρ t x / rhoHat) * fderiv ℝ (Function.uncurry ρ) (t, x) (0, 1) :=
        hchain.deriv
      have hφt := (hasDerivAt_uncurry_fst (hφ.differentiable one_ne_zero (t, x))).deriv
      have hφx := (hasDerivAt_uncurry_snd (hφ.differentiable one_ne_zero (t, x))).deriv
      have hρt : deriv (fun s ↦ ρ s x) t = fderiv ℝ (Function.uncurry ρ) (t, x) (1, 0) :=
        (hasDerivAt_uncurry_fst (hρ_diff t ht x)).deriv
      dsimp only
      rw [hφt, hφx, hF1, hF2, ← hρt, ← hQx, eq_neg_of_add_eq_zero_right (h.pde t ht x)]
      ring
    have htarget_int : IntegrableOn (fun p : ℝ × ℝ ↦
        ρ p.1 p.2 * deriv (fun s ↦ φ (s, p.2)) p.1 +
        greenshieldsFlux v₀ rhoHat (ρ p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2)
        (Ioi (0 : ℝ) ×ˢ univ) :=
      hsum_int.congr_fun hsum_eq.symm (measurableSet_Ioi.prod MeasurableSet.univ)
    rw [IntegrableOn, hprod] at htarget_int
    rw [← integral_prod _ htarget_int, ← hprod,
      setIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ) hsum_eq,
      integral_add hF₁_int hF₂_int, hInt₁, hInt₂, add_zero]
  · rw [not_nonempty_iff_eq_empty, tsupport_eq_empty_iff] at hne
    simp [hne]

/-- Any constant (uniform) density profile is a classical $C^1$ solution of the LWR equation. -/
theorem isLWRClassicalSolution_const (v₀ rhoHat c : ℝ) :
    IsLWRClassicalSolution v₀ rhoHat (fun _ _ ↦ c) :=
  ⟨contDiff_const.contDiffOn, fun _ _ _ ↦ by simp⟩

/-- Any constant (uniform) density profile is a weak solution of the LWR equation. -/
theorem isLWRWeakSolution_const (v₀ rhoHat c : ℝ) :
    IsLWRWeakSolution v₀ rhoHat (fun _ _ ↦ c) :=
  (isLWRClassicalSolution_const v₀ rhoHat c).isLWRWeakSolution

/-! ### Section 2.3: Fundamental-Diagram-Constrained Optimal Transport -/

/-- Fundamental-diagram-constrained continuity solution: a solution $(\rho, m)$ of the continuity
equation satisfying the pointwise Greenshields capacity bound
$\|m(t, x)\|_2 \le \mathcal{Q}(\rho(t, x))$ for all $t \in [0, 1]$ and $x \in \mathbb{R}^n$. -/
structure IsContinuousFDConstrained (n : ℕ) (v₀ rhoHat : ℝ)
    (ρ₀ ρ₁ : (Fin n → ℝ) → ℝ) (ρ : ℝ → (Fin n → ℝ) → ℝ)
    (m : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) : Prop where
  /-- Underlying weak solution of the continuity equation. -/
  toIsContinuitySolution : IsContinuitySolution n ρ₀ ρ₁ ρ m
  /-- Pointwise Greenshields fundamental-diagram flux constraint
  $\|m(t, x)\|_2 \le \mathcal{Q}(\rho(t, x))$. -/
  flux_le : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖WithLp.toLp 2 (m t x)‖ ≤ greenshieldsFlux v₀ rhoHat (ρ t x)

/-- Characterization of `IsContinuousFDConstrained` as the conjunction of `IsContinuitySolution`
and the pointwise Greenshields flux bound. -/
theorem isContinuousFDConstrained_iff (n : ℕ) (v₀ rhoHat : ℝ)
    (ρ₀ ρ₁ : (Fin n → ℝ) → ℝ) (ρ : ℝ → (Fin n → ℝ) → ℝ)
    (m : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) :
    IsContinuousFDConstrained n v₀ rhoHat ρ₀ ρ₁ ρ m ↔
      IsContinuitySolution n ρ₀ ρ₁ ρ m ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
          ‖WithLp.toLp 2 (m t x)‖ ≤ greenshieldsFlux v₀ rhoHat (ρ t x) :=
  ⟨fun h ↦ ⟨h.toIsContinuitySolution, h.flux_le⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- When $v_0 > 0$ and $\hat{\rho} > 0$, any fundamental-diagram-constrained trajectory satisfies
the physical density bounds $0 \le \rho(t, x) \le \hat{\rho}$ on $[0, 1] \times \mathbb{R}^n$. -/
theorem IsContinuousFDConstrained.density_mem_Icc {n : ℕ} {v₀ rhoHat : ℝ}
    (hv₀ : 0 < v₀) (hrhoHat : 0 < rhoHat) {ρ₀ ρ₁ : (Fin n → ℝ) → ℝ}
    {ρ : ℝ → (Fin n → ℝ) → ℝ} {m : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (h : IsContinuousFDConstrained n v₀ rhoHat ρ₀ ρ₁ ρ m)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : Fin n → ℝ) :
    ρ t x ∈ Icc (0 : ℝ) rhoHat :=
  (greenshieldsFlux_nonneg_iff hv₀ hrhoHat (ρ t x)).1
    ((norm_nonneg _).trans (h.flux_le t ht x))

/-- Fundamental-diagram-constrained dynamic optimal transport cost $\mathcal{W}_{\mathrm{FD}}^2$,
minimizing kinetic action over all continuity-equation solutions satisfying the Greenshields
flux constraint. -/
def continuousFDConstrainedOT (n : ℕ) (v₀ rhoHat : ℝ) (ρ₀ ρ₁ : (Fin n → ℝ) → ℝ) : ℝ≥0∞ :=
  ⨅ (ρ : ℝ → (Fin n → ℝ) → ℝ) (m : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (_ : IsContinuousFDConstrained n v₀ rhoHat ρ₀ ρ₁ ρ m), continuousKineticAction n ρ m

/-- Definitional unfolding lemma for `continuousFDConstrainedOT`. -/
theorem continuousFDConstrainedOT_def (n : ℕ) (v₀ rhoHat : ℝ) (ρ₀ ρ₁ : (Fin n → ℝ) → ℝ) :
    continuousFDConstrainedOT n v₀ rhoHat ρ₀ ρ₁ =
      ⨅ (ρ : ℝ → (Fin n → ℝ) → ℝ) (m : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
        (_ : IsContinuousFDConstrained n v₀ rhoHat ρ₀ ρ₁ ρ m), continuousKineticAction n ρ m := rfl

/-- Adding fundamental-diagram capacity constraints never decreases the optimal transport cost:
$\mathcal{W}_2^2(\rho_0, \rho_1) \le \mathcal{W}_{\mathrm{FD}}^2(\rho_0, \rho_1)$. -/
theorem benamouBrenierW2Sq_le_continuousFDConstrainedOT (n : ℕ) (v₀ rhoHat : ℝ)
    (ρ₀ ρ₁ : (Fin n → ℝ) → ℝ) :
    benamouBrenierW2Sq n ρ₀ ρ₁ ≤ continuousFDConstrainedOT n v₀ rhoHat ρ₀ ρ₁ :=
  le_iInf fun ρ ↦ le_iInf fun m ↦ le_iInf fun h ↦
    iInf_le_of_le ρ (iInf_le_of_le m (iInf_le _ h.toIsContinuitySolution))

/-- Convexity of the fundamental-diagram-constrained feasible set of pairs $(\rho, m)$ for
$v_0 \ge 0$ and $\hat{\rho} > 0$, following from linearity of the weak continuity equation and
concavity of `greenshieldsFlux`. -/
theorem convex_continuousFDConstrained_set {v₀ rhoHat : ℝ} (hv₀ : 0 ≤ v₀)
    (hrhoHat : 0 < rhoHat) (n : ℕ) (ρ₀ ρ₁ : (Fin n → ℝ) → ℝ) :
    Convex ℝ
      { p : (ℝ → (Fin n → ℝ) → ℝ) × (ℝ → (Fin n → ℝ) → (Fin n → ℝ)) |
        IsContinuousFDConstrained n v₀ rhoHat ρ₀ ρ₁ p.1 p.2 } := by
  rintro ⟨ρₐ, mₐ⟩ hₐ ⟨ρ_b, m_b⟩ h_b a b ha hb hab
  rw [mem_ofPred_eq] at hₐ h_b ⊢
  have hca : IsContinuitySolution n ρ₀ ρ₁ ρₐ mₐ := hₐ.toIsContinuitySolution
  have hcb : IsContinuitySolution n ρ₀ ρ₁ ρ_b m_b := h_b.toIsContinuitySolution
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · ext x; change a * ρₐ 0 x + b * ρ_b 0 x = ρ₀ x
    rw [congrFun hca.marginal_zero x, congrFun hcb.marginal_zero x, ← add_mul, hab, one_mul]
  · ext x; change a * ρₐ 1 x + b * ρ_b 1 x = ρ₁ x
    rw [congrFun hca.marginal_one x, congrFun hcb.marginal_one x, ← add_mul, hab, one_mul]
  · exact fun t ht x ↦
      add_nonneg (mul_nonneg ha (hca.nonneg t ht x)) (mul_nonneg hb (hcb.nonneg t ht x))
  · intro t ht
    have hfun : ((a • (ρₐ, mₐ) + b • (ρ_b, m_b)).1) t = fun x ↦ a * ρₐ t x + b * ρ_b t x := rfl
    rw [hfun, integral_add ((hca.integrable ht).const_mul a) ((hcb.integrable ht).const_mul b),
      integral_const_mul, integral_const_mul, hca.integral_eq_one t ht,
      hcb.integral_eq_one t ht, mul_one, mul_one, hab]
  · exact (hca.locallyIntegrable_density.smul a).add (hcb.locallyIntegrable_density.smul b)
  · exact (hca.locallyIntegrable_momentum.smul a).add (hcb.locallyIntegrable_momentum.smul b)
  · exact continuity_add_smul hca.locallyIntegrable_density hca.locallyIntegrable_momentum
      hcb.locallyIntegrable_density hcb.locallyIntegrable_momentum hca.weak_eq hcb.weak_eq a b
  · intro t ht x
    calc ‖WithLp.toLp 2 ((a • mₐ + b • m_b) t x)‖
        = ‖a • WithLp.toLp 2 (mₐ t x) + b • WithLp.toLp 2 (m_b t x)‖ := rfl
      _ ≤ ‖a • WithLp.toLp 2 (mₐ t x)‖ + ‖b • WithLp.toLp 2 (m_b t x)‖ := norm_add_le _ _
      _ = a * ‖WithLp.toLp 2 (mₐ t x)‖ + b * ‖WithLp.toLp 2 (m_b t x)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * greenshieldsFlux v₀ rhoHat (ρₐ t x) +
            b * greenshieldsFlux v₀ rhoHat (ρ_b t x) :=
          add_le_add (mul_le_mul_of_nonneg_left (hₐ.flux_le t ht x) ha)
            (mul_le_mul_of_nonneg_left (h_b.flux_le t ht x) hb)
      _ ≤ greenshieldsFlux v₀ rhoHat (a * ρₐ t x + b * ρ_b t x) := by
          simpa [smul_eq_mul] using
            (concaveOn_greenshieldsFlux hv₀ hrhoHat).2 (mem_univ _) (mem_univ _) ha hb hab

/-- Stationary unit-cube probability density $\rho(t, x) = \mathbf{1}_{[0, 1]^n}(x)$ on
$\mathbb{R}^n$, serving as a canonical non-vacuity benchmark for `IsContinuitySolution` and
`IsContinuousFDConstrained`. -/
def stationaryBoxDensity (n : ℕ) (_ : ℝ) (x : Fin n → ℝ) : ℝ :=
  (Set.pi univ fun _ : Fin n ↦ Icc (0 : ℝ) 1).indicator (fun _ ↦ 1) x

/-- The stationary unit-cube density with zero momentum solves the continuity equation. -/
theorem isContinuitySolution_stationaryBox (n : ℕ) :
    IsContinuitySolution n (stationaryBoxDensity n 0) (stationaryBoxDensity n 1)
      (stationaryBoxDensity n) 0 := by
  have hmeas : MeasurableSet (Set.pi univ fun _ : Fin n ↦ Icc (0 : ℝ) 1) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hloc : LocallyIntegrableOn
      (fun p : ℝ × (Fin n → ℝ) ↦ stationaryBoxDensity n p.1 p.2) (Ioo 0 1 ×ˢ univ) :=
    ((locallyIntegrable_const (1 : ℝ)).locallyIntegrableOn _).mono
      ((measurable_const.indicator hmeas).comp continuous_snd.measurable).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        dsimp only [stationaryBoxDensity]
        rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _), norm_one]
        exact indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) _)
  refine ⟨rfl, rfl, fun _ _ x ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x,
    fun _ _ ↦ ?_, hloc, locallyIntegrableOn_zero, ?_⟩
  · dsimp only [stationaryBoxDensity]
    rw [integral_indicator_const _ hmeas, smul_eq_mul, mul_one, volume_pi, Measure.real_def,
      Measure.pi_pi]; simp
  · intro φ hφ hφc hφs
    have hint := integrableOn_fderiv_continuity (m := fun _ _ ↦ 0)
      hloc locallyIntegrableOn_zero hφ hφc hφs
    have hprod : volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set (Fin n → ℝ))) =
        (volume.restrict (Ioo (0 : ℝ) 1)).prod volume := by
      rw [show (volume : Measure (ℝ × (Fin n → ℝ))) = volume.prod volume from rfl,
        ← Measure.prod_restrict, Measure.restrict_univ]
    rw [IntegrableOn, hprod] at hint; simp only [Pi.zero_apply]
    rw [← integral_prod _ hint, ← hprod, hprod, integral_prod_symm _ hint]
    refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_); dsimp only
    have hpt : (fun t ↦ fderiv ℝ φ (t, x) (stationaryBoxDensity n t x, (0 : Fin n → ℝ))) =
        fun t ↦ stationaryBoxDensity n 0 x * deriv (fun s ↦ φ (s, x)) t := by
      ext t
      have hvec : (stationaryBoxDensity n t x, (0 : Fin n → ℝ)) =
          stationaryBoxDensity n 0 x • (1, (0 : Fin n → ℝ)) := by
        ext <;> simp [stationaryBoxDensity]
      rw [hvec, map_smul, smul_eq_mul,
        (hasDerivAt_uncurry_fst (hφ.differentiable one_ne_zero (t, x))).deriv]
    have hslice : ContDiff ℝ 1 (fun s : ℝ ↦ φ (s, x)) :=
      hφ.comp (contDiff_id.prodMk contDiff_const)
    have hcont_d : Continuous (deriv (fun s : ℝ ↦ φ (s, x))) :=
      ((hslice.continuous_fderiv one_ne_zero).clm_apply
        (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ))).congr fun s ↦
        (hslice.differentiable one_ne_zero s).hasFDerivAt.hasDerivAt.unique
          (hslice.differentiable one_ne_zero s).hasDerivAt
    rw [hpt, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ (hslice.differentiable one_ne_zero s).hasDerivAt)
        (hcont_d.intervalIntegrable 0 1)]
    have h0 : ((0 : ℝ), x) ∉ tsupport φ := fun hm ↦ by linarith [(hφs hm).1.1]
    have h1 : ((1 : ℝ), x) ∉ tsupport φ := fun hm ↦ by linarith [(hφs hm).1.2]
    simp [image_eq_zero_of_notMem_tsupport h0, image_eq_zero_of_notMem_tsupport h1]

/-- For $v_0 \ge 0$ and $\hat{\rho} \ge 1$, the stationary unit-cube trajectory is
fundamental-diagram-constrained with zero kinetic action. -/
theorem isContinuousFDConstrained_stationaryBox {v₀ rhoHat : ℝ} (hv₀ : 0 ≤ v₀)
    (hrhoHat : 1 ≤ rhoHat) (n : ℕ) :
    IsContinuousFDConstrained n v₀ rhoHat
      (stationaryBoxDensity n 0) (stationaryBoxDensity n 1)
      (stationaryBoxDensity n) 0 where
  toIsContinuitySolution := isContinuitySolution_stationaryBox n
  flux_le t _ x := by
    simp only [Pi.zero_apply, WithLp.toLp_zero, norm_zero]
    dsimp only [stationaryBoxDensity]
    by_cases hx : x ∈ Set.pi univ fun _ : Fin n ↦ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hx, greenshieldsFlux, mul_one]
      exact mul_nonneg hv₀ (sub_nonneg.2 ((div_le_one (by linarith)).2 hrhoHat))
    · rw [indicator_of_notMem hx, greenshieldsFlux_zero]

/-- The Benamou–Brenier squared 2-Wasserstein distance from `stationaryBoxDensity n 0` to
itself vanishes. -/
theorem benamouBrenierW2Sq_stationaryBox (n : ℕ) :
    benamouBrenierW2Sq n (stationaryBoxDensity n 0) (stationaryBoxDensity n 1) = 0 :=
  le_antisymm (iInf_le_of_le (stationaryBoxDensity n) (iInf_le_of_le 0
    (iInf_le_of_le (isContinuitySolution_stationaryBox n) (by simp)))) zero_le

/-- The fundamental-diagram-constrained optimal transport cost from `stationaryBoxDensity n 0` to
itself vanishes for $v_0 \ge 0$ and $\hat{\rho} \ge 1$. -/
theorem continuousFDConstrainedOT_stationaryBox {v₀ rhoHat : ℝ} (hv₀ : 0 ≤ v₀)
    (hrhoHat : 1 ≤ rhoHat) (n : ℕ) :
    continuousFDConstrainedOT n v₀ rhoHat
      (stationaryBoxDensity n 0) (stationaryBoxDensity n 1) = 0 :=
  le_antisymm (iInf_le_of_le (stationaryBoxDensity n) (iInf_le_of_le 0
    (iInf_le_of_le (isContinuousFDConstrained_stationaryBox hv₀ hrhoHat n) (by simp)))) zero_le

end Papers.arxiv_2511_00500
