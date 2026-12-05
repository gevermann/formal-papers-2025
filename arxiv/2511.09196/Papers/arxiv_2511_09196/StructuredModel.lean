module

/- Source paper attribution (adapted work):
   Adapted from: Francesca Scarabel, Harry Coldwell, and Tyler Cassidy,
   "Genuine and spurious bistability in a simple epidemic model with waning immunity",
   arXiv:2511.09196 (v1), https://arxiv.org/abs/2511.09196.
   Copyright (c) 2025 Francesca Scarabel, Harry Coldwell, and Tyler Cassidy,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the preprint; no endorsement by the original authors is implied.
-/

public import TauCeti.Probability.Distributions.Hypoexponential.PDF
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Time-Since-Infection Structured SIS Model and Generational Renewal Equation

This module formalizes the mathematical foundations of the infection-age structured SIS epidemic
model with waning immunity studied by Scarabel, Coldwell, and Cassidy (`arXiv:2511.09196v1`,
Sections 2.1–2.3):

1. **Unstructured classical SIS ODE model**: Basic reproduction number `classicalSISR0`, ODE
   solution predicate `IsClassicalSISOde`, conservation of total population, reduction on the
   unit-population invariant line `S + I = 1` to the scalar logistic differential equation,
   characterization of the disease-free and positive endemic equilibria, and absence of
   non-constant periodic solutions (`IsClassicalSISOde.eq_const_of_periodic`).
2. **Sojourn-duration distributions, survival, and hazard**: Duration probability density predicate
   `IsDurationPDF` instantiated on continuous-shape Gamma densities (`isDurationPDF_gammaPDFReal`)
   and finite-stage hypoexponential densities (`isDurationPDF_hypoexponentialPDFReal`), survival
   probability `survivalProb`, mean duration `meanDuration`, and infection-age hazard rate
   `hazardRate` together with cumulative-hazard differentiation.
3. **Cohort PDE and generational renewal formulations**: Infectivity kernel predicate
   `IsInfectivityKernel` and exponentially waning infectivity `expInfectivity`; total infected
   fraction `totalInfected`, susceptible fraction `susceptibleFrac`, and mass-action force of
   infection `forceOfInfection`; directional differentiation along characteristic lines
   `HasCharacteristicDerivAt` (linked to partial derivatives for Fréchet-differentiable densities
   via `hasCharacteristicDerivAt_of_differentiableAt`) and cohort integro-PDE solutions
   `IsCohortPDESolution`; generational effective infectivity kernel `effectiveKernel`, nonlinear
   renewal operator `renewalRHS`, renewal solutions `IsRenewalSolution`, and characteristic cohort
   representation `characteristicDensity`.
4. **Equivalence of cohort PDE and generational renewal formulations**: Bidirectional equivalence
   between renewal solutions and cohort PDE solutions along characteristics
   (`isCohortPDESolution_characteristicDensity_of_isRenewalSolution` and
   `eq_characteristicDensity_and_isRenewalSolution_of_isCohortPDESolution`), together with the
   bijective correspondence (`initialDistOfHistory`, `historyOfInitialDist`,
   `initialDist_eq_iff_history_eq`) between initial infection-age profiles on `(0, ∞)` and past
   incidence histories on `(-∞, 0)`.

## Main declarations

* `Papers.arxiv_2511_09196.classicalSISR0`
* `Papers.arxiv_2511_09196.IsClassicalSISOde`
* `Papers.arxiv_2511_09196.isClassicalSISOde_diseaseFree`
* `Papers.arxiv_2511_09196.isClassicalSISOde_const_pos_iff`
* `Papers.arxiv_2511_09196.IsClassicalSISOde.eq_const_of_periodic`
* `Papers.arxiv_2511_09196.IsDurationPDF`
* `Papers.arxiv_2511_09196.isDurationPDF_gammaPDFReal`
* `Papers.arxiv_2511_09196.isDurationPDF_hypoexponentialPDFReal`
* `Papers.arxiv_2511_09196.survivalProb`
* `Papers.arxiv_2511_09196.meanDuration`
* `Papers.arxiv_2511_09196.hazardRate`
* `Papers.arxiv_2511_09196.IsInfectivityKernel`
* `Papers.arxiv_2511_09196.expInfectivity`
* `Papers.arxiv_2511_09196.totalInfected`
* `Papers.arxiv_2511_09196.susceptibleFrac`
* `Papers.arxiv_2511_09196.forceOfInfection`
* `Papers.arxiv_2511_09196.HasCharacteristicDerivAt`
* `Papers.arxiv_2511_09196.IsCohortPDESolution`
* `Papers.arxiv_2511_09196.effectiveKernel`
* `Papers.arxiv_2511_09196.renewalRHS`
* `Papers.arxiv_2511_09196.IsRenewalSolution`
* `Papers.arxiv_2511_09196.characteristicDensity`
* `Papers.arxiv_2511_09196.isCohortPDESolution_characteristicDensity_of_isRenewalSolution`
* `Papers.arxiv_2511_09196.eq_characteristicDensity_and_isRenewalSolution_of_isCohortPDESolution`
* `Papers.arxiv_2511_09196.initialDistOfHistory`
* `Papers.arxiv_2511_09196.historyOfInitialDist`
* `Papers.arxiv_2511_09196.initialDist_eq_iff_history_eq`

## Source correspondence

* `main.tex`, Section 2.1, `\label{Eq:SISModelODE}` (lines 161–171)
  and Sections 1 & 4.2 (lines 151, 522): `classicalSISR0`, `IsClassicalSISOde`,
  `IsClassicalSISOde.add_eq_const`, `IsClassicalSISOde.hasDerivAt_infected_logistic`,
  `isClassicalSISOde_diseaseFree`, `isClassicalSISOde_const_pos_iff`,
  `IsClassicalSISOde.eq_const_of_periodic`.
* `main.tex`, Section 2.2, `\label{Eq:totalInfected}`,
  `\label{Eq:ForceOfInfection}`, `\label{Eq:HazardRate}`, `\label{Eq:InfectedStructuredPDEandBC}`
  (lines 175–223) and Section 3, `\label{Eq:ForceInfectionDefinition}` (lines 314–316):
  `IsDurationPDF`, `isDurationPDF_gammaPDFReal`, `isDurationPDF_hypoexponentialPDFReal`,
  `hazardRate`, `IsInfectivityKernel`, `expInfectivity`, `totalInfected`, `susceptibleFrac`,
  `forceOfInfection`, `HasCharacteristicDerivAt`, `hasCharacteristicDerivAt_of_differentiableAt`,
  `IsCohortPDESolution`.
* `main.tex`, Section 2.3, `\label{Eq:InfectedRenewalEquation}`
  (lines 225–245): `survivalProb`, `meanDuration`, `effectiveKernel`, `renewalRHS`,
  `IsRenewalSolution`, `characteristicDensity`,
  `isCohortPDESolution_characteristicDensity_of_isRenewalSolution`,
  `eq_characteristicDensity_and_isRenewalSolution_of_isCohortPDESolution`,
  `initialDistOfHistory`, `historyOfInitialDist`, `initialDist_eq_iff_history_eq`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2511_09196

/-! ### Classical unstructured SIS ODE model -/

/-- Basic reproduction number `β / γ` of the classical SIS ordinary differential equation model
with transmission rate `β` and recovery rate `γ`. -/
def classicalSISR0 (β γ : ℝ) : ℝ := β / γ

/-- Unfolding identity for `classicalSISR0`. -/
theorem classicalSISR0_def (β γ : ℝ) : classicalSISR0 β γ = β / γ := (rfl)

/-- When the recovery rate `γ` is positive, the classical SIS basic reproduction number exceeds `1`
if and only if `γ < β`. -/
@[simp, grind =]
theorem one_lt_classicalSISR0_iff {β γ : ℝ} (hγ : 0 < γ) :
    1 < classicalSISR0 β γ ↔ γ < β :=
  one_lt_div hγ

/-- Predicate asserting that `S` and `I` solve the classical SIS ordinary differential equation
system `S'(t) = γ I(t) - β S(t) I(t)` and `I'(t) = β S(t) I(t) - γ I(t)` on `ℝ`. -/
def IsClassicalSISOde (β γ : ℝ) (S I : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt S (γ * I t - β * S t * I t) t ∧ HasDerivAt I (β * S t * I t - γ * I t) t

/-- Unfolding identity for `IsClassicalSISOde`. -/
theorem isClassicalSISOde_def (β γ : ℝ) (S I : ℝ → ℝ) :
    IsClassicalSISOde β γ S I =
      (∀ t, HasDerivAt S (γ * I t - β * S t * I t) t ∧
        HasDerivAt I (β * S t * I t - γ * I t) t) :=
  (rfl)

@[simp, grind =]
theorem isClassicalSISOde_iff {β γ : ℝ} {S I : ℝ → ℝ} :
    IsClassicalSISOde β γ S I ↔
      ∀ t, HasDerivAt S (γ * I t - β * S t * I t) t ∧
        HasDerivAt I (β * S t * I t - γ * I t) t :=
  Iff.rfl

/-- Time derivative of the susceptible fraction along a classical SIS solution. -/
theorem IsClassicalSISOde.hasDerivAt_susceptible {β γ : ℝ} {S I : ℝ → ℝ}
    (h : IsClassicalSISOde β γ S I) (t : ℝ) :
    HasDerivAt S (γ * I t - β * S t * I t) t :=
  (h t).1

/-- Time derivative of the infected fraction along a classical SIS solution. -/
theorem IsClassicalSISOde.hasDerivAt_infected {β γ : ℝ} {S I : ℝ → ℝ}
    (h : IsClassicalSISOde β γ S I) (t : ℝ) :
    HasDerivAt I (β * S t * I t - γ * I t) t :=
  (h t).2

/-- Total population `S(t) + I(t)` is constant along any solution of the classical SIS system. -/
theorem IsClassicalSISOde.add_eq_const {β γ : ℝ} {S I : ℝ → ℝ}
    (h : IsClassicalSISOde β γ S I) (t : ℝ) :
    S t + I t = S 0 + I 0 := by
  have hd : ∀ s, HasDerivAt (fun u ↦ S u + I u) 0 s := fun s ↦ by
    simpa [add_sub_cancel] using (h.hasDerivAt_susceptible s).fun_add (h.hasDerivAt_infected s)
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-- If `S(t₀) + I(t₀) = 1` at some time `t₀`, then `S(t) + I(t) = 1` for all `t`. -/
theorem IsClassicalSISOde.add_eq_one {β γ : ℝ} {S I : ℝ → ℝ}
    (h : IsClassicalSISOde β γ S I) {t₀ : ℝ} (h0 : S t₀ + I t₀ = 1) (t : ℝ) :
    S t + I t = 1 := by
  rw [h.add_eq_const t, ← h.add_eq_const t₀, h0]

/-- Under unit total population at `t₀`, the susceptible fraction satisfies `S(t) = 1 - I(t)`. -/
theorem IsClassicalSISOde.susceptible_eq_one_sub {β γ : ℝ} {S I : ℝ → ℝ}
    (h : IsClassicalSISOde β γ S I) {t₀ : ℝ} (h0 : S t₀ + I t₀ = 1) (t : ℝ) :
    S t = 1 - I t := by
  linarith [h.add_eq_one h0 t]

/-- Under unit total population at `t₀`, the infected fraction satisfies the scalar logistic
ordinary differential equation `I'(t) = (β (1 - I(t)) - γ) I(t)`. -/
theorem IsClassicalSISOde.hasDerivAt_infected_logistic {β γ : ℝ} {S I : ℝ → ℝ}
    (h : IsClassicalSISOde β γ S I) {t₀ : ℝ} (h0 : S t₀ + I t₀ = 1) (t : ℝ) :
    HasDerivAt I ((β * (1 - I t) - γ) * I t) t := by
  have hS := h.susceptible_eq_one_sub h0 t
  have hI := h.hasDerivAt_infected t
  have heq : β * S t * I t - γ * I t = (β * (1 - I t) - γ) * I t := by
    rw [hS]
    ring
  rwa [← heq]

/-- The disease-free state `(S, I) = (1, 0)` is an equilibrium solution of the classical SIS
system for all parameter values `β` and `γ`. -/
theorem isClassicalSISOde_diseaseFree (β γ : ℝ) :
    IsClassicalSISOde β γ (fun _ ↦ 1) (fun _ ↦ 0) := by
  intro t
  simp [hasDerivAt_const]

/-- For positive transmission rate `β` and recovery rate `γ`, a constant pair `(S₀, I₀)` with
`S₀ + I₀ = 1` and `0 < I₀` solves the classical SIS system if and only if
`1 < classicalSISR0 β γ`, `S₀ = 1 / classicalSISR0 β γ`, and `I₀ = 1 - 1 / classicalSISR0 β γ`. -/
theorem isClassicalSISOde_const_pos_iff {β γ S₀ I₀ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    (IsClassicalSISOde β γ (fun _ ↦ S₀) (fun _ ↦ I₀) ∧ S₀ + I₀ = 1 ∧ 0 < I₀) ↔
      1 < classicalSISR0 β γ ∧ S₀ = 1 / classicalSISR0 β γ ∧ I₀ = 1 - 1 / classicalSISR0 β γ := by
  constructor
  · rintro ⟨hode, hsum, hIpos⟩
    have hd0 : β * S₀ * I₀ - γ * I₀ = 0 :=
      (hode.hasDerivAt_infected 0).unique (hasDerivAt_const 0 I₀)
    have hfac : (β * S₀ - γ) * I₀ = 0 := by linarith
    have hβS : β * S₀ = γ := by
      rcases mul_eq_zero.mp hfac with h0 | hI0
      · linarith
      · exact absurd hI0 hIpos.ne'
    have hSlt : S₀ < 1 := by linarith
    have hγltβ : γ < β := by nlinarith
    have hR0 : 1 < classicalSISR0 β γ := (one_lt_classicalSISR0_iff hγ).mpr hγltβ
    have hS0 : S₀ = 1 / classicalSISR0 β γ := by
      rw [classicalSISR0_def, one_div_div]
      exact eq_div_of_mul_eq hβ.ne' (by linarith)
    exact ⟨hR0, hS0, by linarith⟩
  · rintro ⟨hR0, rfl, rfl⟩
    have hγltβ : γ < β := (one_lt_classicalSISR0_iff hγ).mp hR0
    have hR0pos : 0 < classicalSISR0 β γ := div_pos hβ hγ
    have hinv_lt : 1 / classicalSISR0 β γ < 1 := by
      rw [div_lt_one hR0pos]
      exact hR0
    have hβS : β * (1 / classicalSISR0 β γ) = γ := by
      rw [classicalSISR0_def, one_div_div, mul_div_cancel₀ _ hβ.ne']
    refine ⟨fun t ↦ ?_, by ring, sub_pos.mpr hinv_lt⟩
    have h1 : γ * (1 - 1 / classicalSISR0 β γ) -
        β * (1 / classicalSISR0 β γ) * (1 - 1 / classicalSISR0 β γ) = 0 := by
      rw [hβS, sub_self]
    have h2 : β * (1 / classicalSISR0 β γ) * (1 - 1 / classicalSISR0 β γ) -
        γ * (1 - 1 / classicalSISR0 β γ) = 0 := by
      rw [hβS, sub_self]
    rw [h1, h2]
    exact ⟨hasDerivAt_const t _, hasDerivAt_const t _⟩

/-- Integrating-factor uniqueness for scalar linear homogeneous differential equations `u' = c u`
with continuous coefficient `c`: any solution vanishing at one point vanishes identically. -/
private lemma eq_zero_of_hasDerivAt_mul {u c : ℝ → ℝ} (hc : Continuous c)
    (hu : ∀ t, HasDerivAt u (c t * u t) t) {t₀ : ℝ} (hu0 : u t₀ = 0) (t : ℝ) :
    u t = 0 := by
  let g : ℝ → ℝ := fun s ↦ -c s
  have hg : Continuous g := hc.neg
  let G : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, g τ
  have hG : ∀ s, HasDerivAt G (g s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 s)
      (hg.stronglyMeasurableAtFilter volume (nhds s)) hg.continuousAt
  let H : ℝ → ℝ := fun s ↦ u s * Real.exp (G s)
  have hH : ∀ s, HasDerivAt H 0 s := fun s ↦ by
    have hd := (hu s).mul ((hG s).exp)
    have hzero : c s * u s * Real.exp (G s) + u s * (Real.exp (G s) * g s) = 0 := by
      dsimp only [g]
      ring
    rwa [hzero] at hd
  have hconst : H t = H t₀ :=
    is_const_of_deriv_eq_zero (fun s ↦ (hH s).differentiableAt) (fun s ↦ (hH s).deriv) t t₀
  dsimp only [H] at hconst
  rw [hu0, zero_mul] at hconst
  exact (mul_eq_zero.mp hconst).resolve_right (Real.exp_ne_zero (G t))

/-- Absence of non-constant periodic solutions in the classical SIS model: any solution on the
unit-population invariant line `S(0) + I(0) = 1` whose infected fraction `I` is periodic with
positive period `T` is constant in time. -/
theorem IsClassicalSISOde.eq_const_of_periodic {β γ : ℝ} {S I : ℝ → ℝ}
    (h : IsClassicalSISOde β γ S I) {T : ℝ} (hT : 0 < T) (hsum : S 0 + I 0 = 1)
    (hper : Function.Periodic I T) (t : ℝ) :
    I t = I 0 ∧ S t = S 0 := by
  have hlog : ∀ s, HasDerivAt I ((β * (1 - I s) - γ) * I s) s :=
    h.hasDerivAt_infected_logistic hsum
  have hIcont : Continuous I :=
    Differentiable.continuous fun s ↦ (hlog s).differentiableAt
  obtain ⟨tₘ, -, htₘ⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le) hIcont.continuousOn
  have hglobal : ∀ x, I x ≤ I tₘ := fun x ↦ by
    let k : ℤ := ⌊x / T⌋
    let y : ℝ := x - k * T
    have hy0 : 0 ≤ y := by
      have hle : (k : ℝ) * T ≤ x := (le_div_iff₀ hT).mp (Int.floor_le (x / T))
      linarith
    have hyT : y ≤ T := by
      have hlt : x < ((k : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (x / T))
      linarith
    have hper_k : I (y + k * T) = I y := hper.int_mul k y
    have hyx : y + k * T = x := sub_add_cancel x (k * T)
    rw [← hyx, hper_k]
    exact htₘ ⟨hy0, hyT⟩
  have hloc : IsLocalMax I tₘ := Filter.Eventually.of_forall hglobal
  have hcrit : (β * (1 - I tₘ) - γ) * I tₘ = 0 := hloc.hasDerivAt_eq_zero (hlog tₘ)
  have hIconst : ∀ s, I s = I tₘ := by
    rcases mul_eq_zero.mp hcrit with hB | hI0
    · intro s
      have hu : ∀ τ, HasDerivAt (fun u ↦ I u - I tₘ) ((-(β * I τ)) * (I τ - I tₘ)) τ := fun τ ↦ by
        have hd := (hlog τ).sub_const (I tₘ)
        have halg : (β * (1 - I τ) - γ) * I τ = (-(β * I τ)) * (I τ - I tₘ) := by
          linear_combination I τ * hB
        rwa [halg] at hd
      have hsub : I s - I tₘ = 0 :=
        eq_zero_of_hasDerivAt_mul (by fun_prop) hu (sub_self (I tₘ)) s
      exact sub_eq_zero.mp hsub
    · intro s
      have hs0 : I s = 0 :=
        eq_zero_of_hasDerivAt_mul (by fun_prop) hlog hI0 s
      rw [hs0, hI0]
  have hIt : I t = I 0 := by rw [hIconst t, hIconst 0]
  refine ⟨hIt, ?_⟩
  rw [h.susceptible_eq_one_sub hsum t, h.susceptible_eq_one_sub hsum 0, hIt]

/-! ### Duration distributions, survival probability, mean duration, and hazard rate -/

/-- Predicate asserting that `K : ℝ → ℝ` is a probability density function on `(0, ∞)` modeling the
duration of infection and temporary immunity: `K` is nonnegative on `[0, ∞)`, integrable on
`(0, ∞)`, and has unit integral over `(0, ∞)`. -/
def IsDurationPDF (K : ℝ → ℝ) : Prop :=
  (∀ a, 0 ≤ a → 0 ≤ K a) ∧ IntegrableOn K (Ioi 0) ∧ ∫ a in Ioi 0, K a = 1

/-- Unfolding identity for `IsDurationPDF`. -/
theorem isDurationPDF_def (K : ℝ → ℝ) :
    IsDurationPDF K =
      ((∀ a, 0 ≤ a → 0 ≤ K a) ∧ IntegrableOn K (Ioi 0) ∧ ∫ a in Ioi 0, K a = 1) :=
  (rfl)

@[simp, grind =]
theorem isDurationPDF_iff {K : ℝ → ℝ} :
    IsDurationPDF K ↔
      (∀ a, 0 ≤ a → 0 ≤ K a) ∧ IntegrableOn K (Ioi 0) ∧ ∫ a in Ioi 0, K a = 1 :=
  Iff.rfl

/-- Nonnegativity of a duration probability density function on `[0, ∞)`. -/
theorem IsDurationPDF.nonneg {K : ℝ → ℝ} (hK : IsDurationPDF K) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ K a :=
  hK.1 a ha

/-- Integrability of a duration probability density function on `(0, ∞)`. -/
theorem IsDurationPDF.integrableOn {K : ℝ → ℝ} (hK : IsDurationPDF K) :
    IntegrableOn K (Ioi 0) :=
  hK.2.1

/-- Normalization of a duration probability density function on `(0, ∞)`. -/
theorem IsDurationPDF.integral_eq_one {K : ℝ → ℝ} (hK : IsDurationPDF K) :
    ∫ a in Ioi 0, K a = 1 :=
  hK.2.2

/-- Integrability of a duration probability density function on `(0, a]`. -/
theorem IsDurationPDF.integrableOn_Ioc {K : ℝ → ℝ} (hK : IsDurationPDF K) (a : ℝ) :
    IntegrableOn K (Ioc 0 a) :=
  hK.integrableOn.mono_set Ioc_subset_Ioi_self

/-- Integrability of a duration probability density function on `[0, a]`. -/
theorem IsDurationPDF.integrableOn_Icc {K : ℝ → ℝ} (hK : IsDurationPDF K) (a : ℝ) :
    IntegrableOn K (Icc 0 a) := by
  rw [integrableOn_Icc_iff_integrableOn_Ioc]
  exact hK.integrableOn_Ioc a

/-- Interval integrability of a duration probability density function on `0..a` for `0 ≤ a`. -/
theorem IsDurationPDF.intervalIntegrable {K : ℝ → ℝ} (hK : IsDurationPDF K) {a : ℝ} (ha : 0 ≤ a) :
    IntervalIntegrable K volume 0 a :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mpr (hK.integrableOn_Ioc a)

/-- For positive shape `j` and positive rate `b`, the Gamma probability density function
`ProbabilityTheory.gammaPDFReal j b` is a valid duration probability density function. -/
theorem isDurationPDF_gammaPDFReal {j b : ℝ} (hj : 0 < j) (hb : 0 < b) :
    IsDurationPDF (ProbabilityTheory.gammaPDFReal j b) := by
  refine ⟨fun a _ ↦ ProbabilityTheory.gammaPDFReal_nonneg hj hb a,
    (TauCeti.Probability.integrable_gammaPDFReal hj hb).integrableOn, ?_⟩
  have hcompl : ∀ a ∉ Ici (0 : ℝ), ProbabilityTheory.gammaPDFReal j b a = 0 := fun a ha ↦ by
    rw [ProbabilityTheory.gammaPDFReal, ite_eq_right (show ¬ 0 ≤ a from ha)]
  have hlin : ∫⁻ a, ENNReal.ofReal (ProbabilityTheory.gammaPDFReal j b a) = 1 :=
    ProbabilityTheory.lintegral_gammaPDF_eq_one hj hb
  rw [← integral_Ici_eq_integral_Ioi, setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ (ProbabilityTheory.gammaPDFReal_nonneg hj hb))
      (ProbabilityTheory.measurable_gammaPDFReal j b).aestronglyMeasurable,
    hlin, ENNReal.toReal_one]

/-- For any nonempty finite family of positive exponential rates `r`, the hypoexponential
probability density function `TauCeti.Probability.hypoexponentialPDFReal r` is a valid duration
probability density function. -/
theorem isDurationPDF_hypoexponentialPDFReal {ι : Type*} [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    (hr : ∀ i, 0 < r i) :
    IsDurationPDF (TauCeti.Probability.hypoexponentialPDFReal r) := by
  have hint : Integrable (TauCeti.Probability.hypoexponentialPDFReal r) := by
    refine ⟨(TauCeti.Probability.measurable_hypoexponentialPDFReal r).aestronglyMeasurable, ?_⟩
    have hlin : ∫⁻ y, ENNReal.ofReal (TauCeti.Probability.hypoexponentialPDFReal r y) = 1 := by
      simp_rw [← TauCeti.Probability.hypoexponentialPDF_eq_ofReal]
      exact TauCeti.Probability.lintegral_hypoexponentialPDF_eq_one hr
    rw [hasFiniteIntegral_iff_ofReal
      (ae_of_all _ (TauCeti.Probability.hypoexponentialPDFReal_nonneg r)), hlin]
    exact ENNReal.one_lt_top
  refine ⟨fun a _ ↦ TauCeti.Probability.hypoexponentialPDFReal_nonneg r a, hint.integrableOn, ?_⟩
  have hcompl : ∀ a ∉ Ioi (0 : ℝ), TauCeti.Probability.hypoexponentialPDFReal r a = 0 :=
    fun a ha ↦ TauCeti.Probability.hypoexponentialPDFReal_of_nonpos r (not_lt.mp ha)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  exact TauCeti.Probability.integral_hypoexponentialPDFReal_eq_one hr

/-- Survival probability `ℱ(a) = 1 - ∫₀ᵃ K(s) ds` of remaining in the infected compartment up to
infection-age `a`. -/
def survivalProb (K : ℝ → ℝ) (a : ℝ) : ℝ :=
  1 - ∫ s in (0 : ℝ)..a, K s

/-- Unfolding identity for `survivalProb`. -/
theorem survivalProb_def (K : ℝ → ℝ) (a : ℝ) :
    survivalProb K a = 1 - ∫ s in (0 : ℝ)..a, K s :=
  (rfl)

@[simp, grind =]
theorem survivalProb_zero (K : ℝ → ℝ) : survivalProb K 0 = 1 := by
  simp [survivalProb]

/-- For a duration probability density `K` and `0 ≤ a`, the survival probability at age `a` equals
the upper-tail integral `∫_(a, ∞) K(s) ds`. -/
theorem survivalProb_eq_integral_Ioi {K : ℝ → ℝ} (hK : IsDurationPDF K) {a : ℝ} (ha : 0 ≤ a) :
    survivalProb K a = ∫ s in Ioi a, K s := by
  have hsplit : ∫ s in Ioi (0 : ℝ), K s = (∫ s in Ioc 0 a, K s) + ∫ s in Ioi a, K s := by
    rw [← Ioc_union_Ioi_eq_Ioi ha,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hK.integrableOn_Ioc a) (hK.integrableOn.mono_set (Ioi_subset_Ioi ha))]
  rw [survivalProb_def, ← hK.integral_eq_one, hsplit, intervalIntegral.integral_of_le ha]
  ring

/-- Survival probability is nonnegative on `[0, ∞)` for any duration probability density `K`. -/
theorem survivalProb_nonneg {K : ℝ → ℝ} (hK : IsDurationPDF K) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ survivalProb K a := by
  rw [survivalProb_eq_integral_Ioi hK ha]
  exact setIntegral_nonneg measurableSet_Ioi fun s hs ↦ hK.nonneg (ha.trans hs.out.le)

/-- Survival probability is bounded above by `1` on `[0, ∞)` for any duration probability density
`K`. -/
theorem survivalProb_le_one {K : ℝ → ℝ} (hK : IsDurationPDF K) {a : ℝ} (ha : 0 ≤ a) :
    survivalProb K a ≤ 1 := by
  have hint_nonneg : 0 ≤ ∫ s in (0 : ℝ)..a, K s :=
    intervalIntegral.integral_nonneg ha fun s hs ↦ hK.nonneg hs.1
  rw [survivalProb_def]
  linarith

/-- Survival probability is antitone (nonincreasing) on `[0, ∞)` for any duration probability
density `K`. -/
theorem antitoneOn_survivalProb {K : ℝ → ℝ} (hK : IsDurationPDF K) :
    AntitoneOn (survivalProb K) (Ici 0) := by
  intro a ha b hb hab
  rw [survivalProb_eq_integral_Ioi hK ha, survivalProb_eq_integral_Ioi hK hb]
  exact setIntegral_mono_set (hK.integrableOn.mono_set (Ioi_subset_Ioi ha))
    ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ hK.nonneg (ha.trans hs.out.le))
    (Filter.Eventually.of_forall (Ioi_subset_Ioi hab))

/-- Continuity of `survivalProb K` on `[0, ∞)` for any duration probability density `K`. -/
theorem continuousOn_survivalProb {K : ℝ → ℝ} (hK : IsDurationPDF K) :
    ContinuousOn (survivalProb K) (Ici 0) := by
  refine continuousOn_const.sub fun x hx ↦ ?_
  have hx1 : (0 : ℝ) ≤ x + 1 := by linarith [mem_Ici.mp hx]
  have hprim : ContinuousOn (fun b ↦ ∫ s in (0 : ℝ)..b, K s) (uIcc 0 (x + 1)) :=
    intervalIntegral.continuousOn_primitive_interval' (hK.intervalIntegrable hx1) left_mem_uIcc
  rw [uIcc_of_le hx1] at hprim
  have hcwa : ContinuousWithinAt (fun b ↦ ∫ s in (0 : ℝ)..b, K s) (Icc 0 (x + 1)) x :=
    hprim x ⟨hx, by linarith⟩
  refine hcwa.mono_of_mem_nhdsWithin ?_
  exact mem_nhdsWithin.mpr ⟨Iio (x + 1), isOpen_Iio, mem_Iio.mpr (lt_add_one x),
    fun y hy ↦ ⟨hy.2, hy.1.le⟩⟩

/-- General derivative formula for `survivalProb K` at a continuity point of an interval-integrable
kernel `K`. -/
theorem hasDerivAt_survivalProb_of_intervalIntegrable {K : ℝ → ℝ} {a : ℝ}
    (hint : IntervalIntegrable K volume 0 a)
    (hmeas : StronglyMeasurableAtFilter K (nhds a) volume) (hcont : ContinuousAt K a) :
    HasDerivAt (survivalProb K) (-K a) a := by
  unfold survivalProb
  simpa only [zero_sub] using
    (intervalIntegral.integral_hasDerivAt_right hint hmeas hcont).const_sub 1

/-- For a duration probability density `K` continuous at `a > 0`, the survival probability has
derivative `-K(a)` at `a`. -/
theorem hasDerivAt_survivalProb {K : ℝ → ℝ} (hK : IsDurationPDF K) {a : ℝ} (ha : 0 < a)
    (hcont : ContinuousAt K a) :
    HasDerivAt (survivalProb K) (-K a) a :=
  hasDerivAt_survivalProb_of_intervalIntegrable (hK.intervalIntegrable ha.le)
    ⟨Ioi 0, Ioi_mem_nhds ha, hK.integrableOn.aestronglyMeasurable⟩ hcont

/-- For positive shape `j` and positive rate `b`, the Gamma survival probability is strictly
positive at every nonnegative infection-age `a ≥ 0`. -/
theorem survivalProb_gammaPDFReal_pos {j b a : ℝ} (hj : 0 < j) (hb : 0 < b) (ha : 0 ≤ a) :
    0 < survivalProb (ProbabilityTheory.gammaPDFReal j b) a := by
  have hint := TauCeti.Probability.integrable_gammaPDFReal hj hb
  have hneg : ∫ s in Iic (0 : ℝ), ProbabilityTheory.gammaPDFReal j b s = 0 := by
    rw [integral_Iic_eq_integral_Iio, setIntegral_congr_fun measurableSet_Iio
      (fun s hs ↦ by rw [ProbabilityTheory.gammaPDFReal, ite_eq_right (not_le.mpr hs)]),
      integral_zero]
  have hcdf : ProbabilityTheory.cdf (ProbabilityTheory.gammaMeasure j b) a =
      ∫ s in (0 : ℝ)..a, ProbabilityTheory.gammaPDFReal j b s := by
    rw [ProbabilityTheory.cdf_gammaMeasure_eq_integral hj hb a, ← Iic_union_Ioc_eq_Iic ha,
      setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hint.integrableOn hint.integrableOn,
      hneg, zero_add, intervalIntegral.integral_of_le ha]
  rw [survivalProb_def, ← hcdf, sub_pos]
  exact TauCeti.Probability.cdf_gammaMeasure_lt_one hj hb a

/-- Mean duration of infection `∫₀^∞ ℱ(a) da` associated with duration density `K`. -/
def meanDuration (K : ℝ → ℝ) : ℝ :=
  ∫ a in Ioi 0, survivalProb K a

/-- Unfolding identity for `meanDuration`. -/
theorem meanDuration_def (K : ℝ → ℝ) :
    meanDuration K = ∫ a in Ioi 0, survivalProb K a :=
  (rfl)

/-- Mean duration is nonnegative for any duration probability density `K`. -/
theorem meanDuration_nonneg {K : ℝ → ℝ} (hK : IsDurationPDF K) :
    0 ≤ meanDuration K :=
  setIntegral_nonneg measurableSet_Ioi fun _ ha ↦ survivalProb_nonneg hK ha.out.le

/-- Infection-age hazard rate `h(a) = K(a) / (1 - ∫₀ᵃ K(s) ds)` at which infected individuals of
infection-age `a` return to the susceptible compartment. -/
def hazardRate (K : ℝ → ℝ) (a : ℝ) : ℝ :=
  K a / survivalProb K a

/-- Unfolding identity for `hazardRate`. -/
theorem hazardRate_def (K : ℝ → ℝ) (a : ℝ) :
    hazardRate K a = K a / survivalProb K a :=
  (rfl)

@[simp, grind =]
theorem hazardRate_zero (K : ℝ → ℝ) : hazardRate K 0 = K 0 := by
  simp [hazardRate]

/-- The hazard rate is nonnegative on `[0, ∞)` for any duration probability density `K`. -/
theorem hazardRate_nonneg {K : ℝ → ℝ} (hK : IsDurationPDF K) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ hazardRate K a :=
  div_nonneg (hK.nonneg ha) (survivalProb_nonneg hK ha)

/-- Multiplying the hazard rate by a nonzero survival probability recovers the density `K(a)`. -/
theorem hazardRate_mul_survivalProb {K : ℝ → ℝ} {a : ℝ} (hS : survivalProb K a ≠ 0) :
    hazardRate K a * survivalProb K a = K a :=
  div_mul_cancel₀ (K a) hS

/-- Where survival is strictly positive and `survivalProb K` has derivative `-K(a)`, the negative
logarithm of survival has derivative equal to the hazard rate `hazardRate K a`. -/
theorem hasDerivAt_neg_log_survivalProb {K : ℝ → ℝ} {a : ℝ} (hS : 0 < survivalProb K a)
    (hd : HasDerivAt (survivalProb K) (-K a) a) :
    HasDerivAt (fun s ↦ -Real.log (survivalProb K s)) (hazardRate K a) a := by
  simpa only [hazardRate_def, neg_div, neg_neg] using (hd.log hS.ne').fun_neg

/-! ### Infectivity kernels and exponentially waning infectivity -/

/-- Predicate asserting that `β : ℝ → ℝ` is an admissible infection-age infectivity kernel:
nonnegative on `[0, ∞)` and integrable on `(0, ∞)`. -/
def IsInfectivityKernel (β : ℝ → ℝ) : Prop :=
  (∀ a, 0 ≤ a → 0 ≤ β a) ∧ IntegrableOn β (Ioi 0)

/-- Unfolding identity for `IsInfectivityKernel`. -/
theorem isInfectivityKernel_def (β : ℝ → ℝ) :
    IsInfectivityKernel β = ((∀ a, 0 ≤ a → 0 ≤ β a) ∧ IntegrableOn β (Ioi 0)) :=
  (rfl)

@[simp, grind =]
theorem isInfectivityKernel_iff {β : ℝ → ℝ} :
    IsInfectivityKernel β ↔ (∀ a, 0 ≤ a → 0 ≤ β a) ∧ IntegrableOn β (Ioi 0) :=
  Iff.rfl

/-- Nonnegativity of an infectivity kernel on `[0, ∞)`. -/
theorem IsInfectivityKernel.nonneg {β : ℝ → ℝ} (hβ : IsInfectivityKernel β) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ β a :=
  hβ.1 a ha

/-- Integrability of an infectivity kernel on `(0, ∞)`. -/
theorem IsInfectivityKernel.integrableOn {β : ℝ → ℝ} (hβ : IsInfectivityKernel β) :
    IntegrableOn β (Ioi 0) :=
  hβ.2

/-- Exponentially waning infection-age infectivity profile `β(a) = β₀ exp(-k_d a)`. -/
def expInfectivity (β₀ k_d a : ℝ) : ℝ :=
  β₀ * Real.exp (-(k_d * a))

/-- Unfolding identity for `expInfectivity`. -/
theorem expInfectivity_def (β₀ k_d a : ℝ) :
    expInfectivity β₀ k_d a = β₀ * Real.exp (-(k_d * a)) :=
  (rfl)

@[simp, grind =]
theorem expInfectivity_zero (β₀ k_d : ℝ) : expInfectivity β₀ k_d 0 = β₀ := by
  simp [expInfectivity]

/-- Derivative of the exponentially waning infectivity profile `expInfectivity β₀ k_d`. -/
theorem hasDerivAt_expInfectivity (β₀ k_d a : ℝ) :
    HasDerivAt (expInfectivity β₀ k_d) (-k_d * expInfectivity β₀ k_d a) a := by
  have hd : HasDerivAt (fun s ↦ -(k_d * s)) (-k_d) a := by
    simpa using ((hasDerivAt_id a).const_mul k_d).fun_neg
  have hexp := (hd.exp).const_mul β₀
  have halg : β₀ * (Real.exp (-(k_d * a)) * -k_d) = -k_d * expInfectivity β₀ k_d a := by
    rw [expInfectivity_def]
    ring
  rw [halg] at hexp
  unfold expInfectivity
  exact hexp

/-- For `0 ≤ β₀` and `0 < k_d`, `expInfectivity β₀ k_d` is a valid integrable infectivity kernel on
`(0, ∞)`. -/
theorem isInfectivityKernel_expInfectivity {β₀ k_d : ℝ} (hβ₀ : 0 ≤ β₀) (hk : 0 < k_d) :
    IsInfectivityKernel (expInfectivity β₀ k_d) := by
  refine ⟨fun a _ ↦ mul_nonneg hβ₀ (Real.exp_nonneg _), ?_⟩
  have hexp : IntegrableOn (fun a ↦ Real.exp (-k_d * a)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos hk) 0
  have heq : expInfectivity β₀ k_d = fun a ↦ β₀ * Real.exp (-k_d * a) := by
    ext a
    simp [expInfectivity, neg_mul]
  rw [heq]
  exact hexp.const_mul β₀

/-! ### Cohort structured PDE and generational renewal formulations -/

/-- Total infected population fraction `I(t) = ∫₀^∞ i(t, a) da` at chronological time `t`. -/
def totalInfected (i : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ a in Ioi 0, i t a

/-- Unfolding identity for `totalInfected`. -/
theorem totalInfected_def (i : ℝ → ℝ → ℝ) (t : ℝ) :
    totalInfected i t = ∫ a in Ioi 0, i t a :=
  (rfl)

/-- Susceptible population fraction `S(t) = 1 - I(t)` in a closed unit population. -/
def susceptibleFrac (i : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  1 - totalInfected i t

/-- Unfolding identity for `susceptibleFrac`. -/
theorem susceptibleFrac_def (i : ℝ → ℝ → ℝ) (t : ℝ) :
    susceptibleFrac i t = 1 - totalInfected i t :=
  (rfl)

@[simp, grind =]
theorem susceptibleFrac_add_totalInfected (i : ℝ → ℝ → ℝ) (t : ℝ) :
    susceptibleFrac i t + totalInfected i t = 1 :=
  sub_add_cancel 1 (totalInfected i t)

@[simp, grind =]
theorem totalInfected_add_susceptibleFrac (i : ℝ → ℝ → ℝ) (t : ℝ) :
    totalInfected i t + susceptibleFrac i t = 1 :=
  add_sub_cancel (totalInfected i t) 1

/-- Per-capita force of infection `Λ(t) = ∫₀^∞ β(a) i(t, a) da` at chronological time `t`. -/
def forceOfInfection (β : ℝ → ℝ) (i : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ a in Ioi 0, β a * i t a

/-- Unfolding identity for `forceOfInfection`. -/
theorem forceOfInfection_def (β : ℝ → ℝ) (i : ℝ → ℝ → ℝ) (t : ℝ) :
    forceOfInfection β i t = ∫ a in Ioi 0, β a * i t a :=
  (rfl)

/-- Directional derivative `(∂_t + ∂_a) i(t, a) = d/dξ|_{ξ=0} i(t + ξ, a + ξ)` along the
characteristic line through `(t, a)`. -/
def HasCharacteristicDerivAt (i : ℝ → ℝ → ℝ) (d t a : ℝ) : Prop :=
  HasDerivAt (fun ξ ↦ i (t + ξ) (a + ξ)) d 0

/-- Unfolding identity for `HasCharacteristicDerivAt`. -/
theorem hasCharacteristicDerivAt_def (i : ℝ → ℝ → ℝ) (d t a : ℝ) :
    HasCharacteristicDerivAt i d t a = HasDerivAt (fun ξ ↦ i (t + ξ) (a + ξ)) d 0 :=
  (rfl)

@[simp, grind =]
theorem hasCharacteristicDerivAt_iff {i : ℝ → ℝ → ℝ} {d t a : ℝ} :
    HasCharacteristicDerivAt i d t a ↔ HasDerivAt (fun ξ ↦ i (t + ξ) (a + ξ)) d 0 :=
  Iff.rfl

/-- If the uncurried density `(τ, α) ↦ i τ α` is Fréchet-differentiable at `(t, a)`, then its
characteristic directional derivative at `(t, a)` equals `∂_t i(t, a) + ∂_a i(t, a)`. -/
theorem hasCharacteristicDerivAt_of_differentiableAt {i : ℝ → ℝ → ℝ} {t a : ℝ}
    (hi : DifferentiableAt ℝ (Function.uncurry i) (t, a)) :
    HasCharacteristicDerivAt i (deriv (fun τ ↦ i τ a) t + deriv (fun α ↦ i t α) a) t a := by
  let L := fderiv ℝ (Function.uncurry i) (t, a)
  have hu : HasFDerivAt (Function.uncurry i) L (t, a) := hi.hasFDerivAt
  have h₁ : HasDerivAt (fun τ ↦ i τ a) (L (1, 0)) t :=
    hu.comp_hasDerivAt_of_eq t ((hasDerivAt_id t).prodMk (hasDerivAt_const t a)) rfl
  have h₂ : HasDerivAt (fun α ↦ i t α) (L (0, 1)) a :=
    hu.comp_hasDerivAt_of_eq a ((hasDerivAt_const a t).prodMk (hasDerivAt_id a)) rfl
  have h₃ : HasDerivAt (fun ξ ↦ i (t + ξ) (a + ξ)) (L (1, 1)) 0 := by
    have hcurve : HasDerivAt (fun ξ : ℝ ↦ (t + id ξ, a + id ξ)) (1, 1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add t).prodMk ((hasDerivAt_id (0 : ℝ)).const_add a)
    exact hu.comp_hasDerivAt_of_eq (0 : ℝ) hcurve (by simp)
  have hlin : L (1, 1) = L (1, 0) + L (0, 1) := by
    have hpair : ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) := by ext <;> simp
    rw [hpair, map_add]
  rw [hasCharacteristicDerivAt_iff, h₁.deriv, h₂.deriv, ← hlin]
  exact h₃

/-- Predicate asserting that `i(t, a)` solves the infection-age structured SIS cohort partial
differential equation along characteristics for `a > 0` with inflow boundary condition
`i(t, 0) = Λ(t) S(t)`. -/
def IsCohortPDESolution (β K : ℝ → ℝ) (i : ℝ → ℝ → ℝ) : Prop :=
  (∀ t, ∀ a > 0, HasCharacteristicDerivAt i (-hazardRate K a * i t a) t a) ∧
    (∀ t, i t 0 = forceOfInfection β i t * susceptibleFrac i t)

/-- Unfolding identity for `IsCohortPDESolution`. -/
theorem isCohortPDESolution_def (β K : ℝ → ℝ) (i : ℝ → ℝ → ℝ) :
    IsCohortPDESolution β K i =
      ((∀ t, ∀ a > 0, HasCharacteristicDerivAt i (-hazardRate K a * i t a) t a) ∧
        (∀ t, i t 0 = forceOfInfection β i t * susceptibleFrac i t)) :=
  (rfl)

@[simp, grind =]
theorem isCohortPDESolution_iff {β K : ℝ → ℝ} {i : ℝ → ℝ → ℝ} :
    IsCohortPDESolution β K i ↔
      (∀ t, ∀ a > 0, HasCharacteristicDerivAt i (-hazardRate K a * i t a) t a) ∧
        (∀ t, i t 0 = forceOfInfection β i t * susceptibleFrac i t) :=
  Iff.rfl

/-- Characteristic transport-loss equation satisfied by a cohort PDE solution for `a > 0`. -/
theorem IsCohortPDESolution.hasCharacteristicDerivAt {β K : ℝ → ℝ} {i : ℝ → ℝ → ℝ}
    (h : IsCohortPDESolution β K i) (t : ℝ) {a : ℝ} (ha : 0 < a) :
    HasCharacteristicDerivAt i (-hazardRate K a * i t a) t a :=
  h.1 t a ha

/-- Mass-action infection inflow boundary condition satisfied by a cohort PDE solution at
`a = 0`. -/
theorem IsCohortPDESolution.boundary {β K : ℝ → ℝ} {i : ℝ → ℝ → ℝ}
    (h : IsCohortPDESolution β K i) (t : ℝ) :
    i t 0 = forceOfInfection β i t * susceptibleFrac i t :=
  h.2 t

/-- Effective generational infectivity kernel `A(a) = β(a) ℱ(a)` combining infectiousness and
survival at infection-age `a`. -/
def effectiveKernel (β K : ℝ → ℝ) (a : ℝ) : ℝ :=
  β a * survivalProb K a

/-- Unfolding identity for `effectiveKernel`. -/
theorem effectiveKernel_def (β K : ℝ → ℝ) (a : ℝ) :
    effectiveKernel β K a = β a * survivalProb K a :=
  (rfl)

/-- Nonnegativity of `effectiveKernel β K` on `[0, ∞)`. -/
theorem effectiveKernel_nonneg {β K : ℝ → ℝ} (hβ : IsInfectivityKernel β) (hK : IsDurationPDF K)
    {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ effectiveKernel β K a :=
  mul_nonneg (hβ.nonneg ha) (survivalProb_nonneg hK ha)

/-- Integrability of `effectiveKernel β K` on `(0, ∞)` whenever `β` is an infectivity kernel and
`K` is a duration probability density function. -/
theorem integrableOn_effectiveKernel {β K : ℝ → ℝ} (hβ : IsInfectivityKernel β)
    (hK : IsDurationPDF K) :
    IntegrableOn (effectiveKernel β K) (Ioi 0) := by
  have hmeas : AEStronglyMeasurable (survivalProb K) (volume.restrict (Ioi 0)) :=
    ((continuousOn_survivalProb hK).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hbdd : ∀ᵐ a ∂volume.restrict (Ioi 0), ‖survivalProb K a‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    rw [Real.norm_of_nonneg (survivalProb_nonneg hK ha.out.le)]
    exact survivalProb_le_one hK ha.out.le
  exact hβ.integrableOn.mul_bdd hmeas hbdd

/-- Right-hand side operator of the nonlinear renewal equation for incidence `b(t) = i(t, 0)`. -/
def renewalRHS (β K : ℝ → ℝ) (b : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 - ∫ a in Ioi 0, b (t - a) * survivalProb K a) *
    ∫ a in Ioi 0, effectiveKernel β K a * b (t - a)

/-- Unfolding identity for `renewalRHS`. -/
theorem renewalRHS_def (β K : ℝ → ℝ) (b : ℝ → ℝ) (t : ℝ) :
    renewalRHS β K b t =
      (1 - ∫ a in Ioi 0, b (t - a) * survivalProb K a) *
        ∫ a in Ioi 0, effectiveKernel β K a * b (t - a) :=
  (rfl)

/-- Predicate asserting that `b : ℝ → ℝ` solves the generational nonlinear renewal equation
`b(t) = renewalRHS β K b t` for all `t ∈ ℝ`. -/
def IsRenewalSolution (β K : ℝ → ℝ) (b : ℝ → ℝ) : Prop :=
  ∀ t, b t = renewalRHS β K b t

/-- Unfolding identity for `IsRenewalSolution`. -/
theorem isRenewalSolution_def (β K : ℝ → ℝ) (b : ℝ → ℝ) :
    IsRenewalSolution β K b = ∀ t, b t = renewalRHS β K b t :=
  (rfl)

@[simp, grind =]
theorem isRenewalSolution_iff {β K : ℝ → ℝ} {b : ℝ → ℝ} :
    IsRenewalSolution β K b ↔ ∀ t, b t = renewalRHS β K b t :=
  Iff.rfl

/-- Cohort infection-age density `i(t, a) = b(t - a) ℱ(a)` reconstructed along characteristics from
the incidence function `b`. -/
def characteristicDensity (K b : ℝ → ℝ) (t a : ℝ) : ℝ :=
  b (t - a) * survivalProb K a

/-- Unfolding identity for `characteristicDensity`. -/
theorem characteristicDensity_def (K b : ℝ → ℝ) (t a : ℝ) :
    characteristicDensity K b t a = b (t - a) * survivalProb K a :=
  (rfl)

@[simp, grind =]
theorem characteristicDensity_zero_right (K b : ℝ → ℝ) (t : ℝ) :
    characteristicDensity K b t 0 = b t := by
  simp [characteristicDensity]

/-- Total infected fraction associated with a characteristic cohort density `b(t - a) ℱ(a)`. -/
theorem totalInfected_characteristicDensity (K b : ℝ → ℝ) (t : ℝ) :
    totalInfected (characteristicDensity K b) t =
      ∫ a in Ioi 0, b (t - a) * survivalProb K a :=
  (rfl)

/-- Susceptible fraction associated with a characteristic cohort density `b(t - a) ℱ(a)`. -/
theorem susceptibleFrac_characteristicDensity (K b : ℝ → ℝ) (t : ℝ) :
    susceptibleFrac (characteristicDensity K b) t =
      1 - ∫ a in Ioi 0, b (t - a) * survivalProb K a :=
  (rfl)

/-- Force of infection associated with a characteristic cohort density `b(t - a) ℱ(a)`. -/
theorem forceOfInfection_characteristicDensity (β K b : ℝ → ℝ) (t : ℝ) :
    forceOfInfection β (characteristicDensity K b) t =
      ∫ a in Ioi 0, effectiveKernel β K a * b (t - a) := by
  refine setIntegral_congr_fun measurableSet_Ioi fun a _ ↦ ?_
  rw [characteristicDensity_def, effectiveKernel_def]
  ring

/-! ### Equivalence between cohort PDE and generational renewal formulations -/

/-- Any solution `b` of the generational nonlinear renewal equation generates a cohort density
`characteristicDensity K b` solving the infection-age structured SIS PDE along characteristics,
provided `K` is a duration density continuous on `(0, ∞)` with positive survival on `(0, ∞)`. -/
theorem isCohortPDESolution_characteristicDensity_of_isRenewalSolution {β K b : ℝ → ℝ}
    (hK : IsDurationPDF K) (hKcont : ContinuousOn K (Ioi 0))
    (hSpos : ∀ a > 0, 0 < survivalProb K a) (hb : IsRenewalSolution β K b) :
    IsCohortPDESolution β K (characteristicDensity K b) := by
  refine ⟨fun t a ha ↦ ?_, fun t ↦ ?_⟩
  · rw [hasCharacteristicDerivAt_iff]
    have hshift : (fun ξ ↦ characteristicDensity K b (t + ξ) (a + ξ)) =
        fun ξ ↦ b (t - a) * survivalProb K (a + ξ) := by
      ext ξ
      simp only [characteristicDensity_def]
      congr 2
      ring
    rw [hshift]
    have hSderiv : HasDerivAt (survivalProb K) (-K a) a :=
      hasDerivAt_survivalProb hK ha (hKcont.continuousAt (Ioi_mem_nhds ha))
    have hcomp : HasDerivAt (fun ξ ↦ survivalProb K (a + ξ)) (-K a) 0 := by
      have hc := hSderiv.comp_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add a) (add_zero a).symm
      simpa only [Function.comp_def, mul_one, id_eq] using hc
    have hmul := hcomp.const_mul (b (t - a))
    have hval : b (t - a) * -K a = -hazardRate K a * characteristicDensity K b t a := by
      rw [characteristicDensity_def, ← hazardRate_mul_survivalProb (hSpos a ha).ne']
      ring
    rwa [hval] at hmul
  · rw [characteristicDensity_zero_right, hb t, renewalRHS_def,
      forceOfInfection_characteristicDensity, susceptibleFrac_characteristicDensity, mul_comm]

/-- Any solution `i` of the cohort structured PDE that is continuous along characteristic segments
`[0, a]` satisfies the characteristic representation `i(t, a) = i(t - a, 0) ℱ(a)` for all `a ≥ 0`,
and its boundary incidence `s ↦ i(s, 0)` solves the generational nonlinear renewal equation. -/
theorem eq_characteristicDensity_and_isRenewalSolution_of_isCohortPDESolution {β K : ℝ → ℝ}
    {i : ℝ → ℝ → ℝ} (hK : IsDurationPDF K) (hKcont : ContinuousOn K (Ioi 0))
    (hSpos : ∀ a > 0, 0 < survivalProb K a) (hi : IsCohortPDESolution β K i)
    (hcont : ∀ t, ∀ a > 0, ContinuousOn (fun ξ ↦ i (t - a + ξ) ξ) (Icc 0 a)) :
    (∀ t, ∀ a ≥ 0, i t a = characteristicDensity K (fun s ↦ i s 0) t a) ∧
      IsRenewalSolution β K (fun s ↦ i s 0) := by
  have hchar : ∀ t, ∀ a ≥ 0, i t a = characteristicDensity K (fun s ↦ i s 0) t a := by
    intro t a ha
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp
    · let g : ℝ → ℝ := fun ξ ↦ i (t - a + ξ) ξ
      let q : ℝ → ℝ := fun ξ ↦ g ξ / survivalProb K ξ
      have hSnz : ∀ ξ ∈ Icc (0 : ℝ) a, survivalProb K ξ ≠ 0 := by
        intro ξ hξ
        rcases hξ.1.eq_or_lt with rfl | hξ_pos
        · simp
        · exact (hSpos ξ hξ_pos).ne'
      have hqc : ContinuousOn q (Icc 0 a) :=
        (hcont t a ha_pos).div ((continuousOn_survivalProb hK).mono Icc_subset_Ici_self) hSnz
      have hqd : ∀ ξ ∈ Ioo (0 : ℝ) a, HasDerivAt q 0 ξ := by
        intro ξ hξ
        have hchar_ξ : HasDerivAt (fun u ↦ i (t - a + ξ + u) (ξ + u))
            (-hazardRate K ξ * g ξ) 0 :=
          hi.hasCharacteristicDerivAt (t - a + ξ) hξ.1
        have hg_deriv : HasDerivAt g (-hazardRate K ξ * g ξ) ξ := by
          have hc := hchar_ξ.comp_of_eq ξ ((hasDerivAt_id ξ).sub_const ξ) (sub_self ξ).symm
          have hgc : (fun u ↦ i (t - a + ξ + u) (ξ + u)) ∘ (fun y ↦ id y - ξ) = g := by
            ext y
            dsimp only [Function.comp_apply, id_eq, g]
            congr 1 <;> ring
          simpa only [hgc, mul_one] using hc
        have hS_deriv : HasDerivAt (survivalProb K) (-K ξ) ξ :=
          hasDerivAt_survivalProb hK hξ.1 (hKcont.continuousAt (Ioi_mem_nhds hξ.1))
        have hq_raw := hg_deriv.div hS_deriv (hSpos ξ hξ.1).ne'
        have hnum : (-hazardRate K ξ * g ξ * survivalProb K ξ - g ξ * -K ξ) /
            survivalProb K ξ ^ 2 = 0 := by
          have hK_eq : hazardRate K ξ * survivalProb K ξ = K ξ :=
            hazardRate_mul_survivalProb (hSpos ξ hξ.1).ne'
          have htop : -hazardRate K ξ * g ξ * survivalProb K ξ - g ξ * -K ξ = 0 := by
            linear_combination -g ξ * hK_eq
          rw [htop, zero_div]
        rwa [hnum] at hq_raw
      obtain ⟨_, -, hslope⟩ := exists_hasDerivAt_eq_slope q (fun _ ↦ 0) ha_pos hqc hqd
      have hq_eq : q a = q 0 := by
        have hsub0 : q a - q 0 = 0 :=
          (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr ha_pos.ne')
        exact sub_eq_zero.mp hsub0
      dsimp only [q, g] at hq_eq
      rw [sub_add_cancel, add_zero, survivalProb_zero, div_one,
        div_eq_iff (hSpos a ha_pos).ne'] at hq_eq
      simpa only [characteristicDensity_def] using hq_eq
  refine ⟨hchar, fun t ↦ ?_⟩
  have hS_eq : susceptibleFrac i t =
      susceptibleFrac (characteristicDensity K (fun s ↦ i s 0)) t := by
    simp only [susceptibleFrac_def, totalInfected_def]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun a ha ↦ hchar t a ha.out.le
  have hF_eq : forceOfInfection β i t =
      forceOfInfection β (characteristicDensity K (fun s ↦ i s 0)) t := by
    simp only [forceOfInfection_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun a ha ↦ ?_
    rw [hchar t a ha.out.le]
  dsimp only
  rw [hi.boundary t, hF_eq, hS_eq, forceOfInfection_characteristicDensity,
    susceptibleFrac_characteristicDensity, renewalRHS_def, mul_comm]

/-! ### Initial age distribution and incidence history correspondence -/

/-- Initial infection-age profile `ϕ₀(a) = b(-a) ℱ(a)` at `t = 0` induced by a past incidence
history `b` on `(-∞, 0)`. -/
def initialDistOfHistory (K b : ℝ → ℝ) (a : ℝ) : ℝ :=
  b (-a) * survivalProb K a

/-- Unfolding identity for `initialDistOfHistory`. -/
theorem initialDistOfHistory_def (K b : ℝ → ℝ) (a : ℝ) :
    initialDistOfHistory K b a = b (-a) * survivalProb K a :=
  (rfl)

/-- Evaluating `characteristicDensity K b` at `t = 0` recovers `initialDistOfHistory K b`. -/
@[simp, grind =]
theorem characteristicDensity_zero_left (K b : ℝ → ℝ) (a : ℝ) :
    characteristicDensity K b 0 a = initialDistOfHistory K b a := by
  simp [characteristicDensity_def, initialDistOfHistory_def]

/-- Past incidence history `b(s) = ϕ₀(-s) / ℱ(-s)` for `s < 0` reconstructed by tracing an initial
infection-age distribution `ϕ₀` back to infection time `s = -a < 0`. -/
def historyOfInitialDist (K ϕ₀ : ℝ → ℝ) (s : ℝ) : ℝ :=
  ϕ₀ (-s) / survivalProb K (-s)

/-- Unfolding identity for `historyOfInitialDist`. -/
theorem historyOfInitialDist_def (K ϕ₀ : ℝ → ℝ) (s : ℝ) :
    historyOfInitialDist K ϕ₀ s = ϕ₀ (-s) / survivalProb K (-s) :=
  (rfl)

/-- Right-inverse identity: reconstructing the initial age distribution from
`historyOfInitialDist K ϕ₀` recovers `ϕ₀(a)` for all `a > 0` whenever survival is positive on
`(0, ∞)`. -/
theorem initialDistOfHistory_historyOfInitialDist {K ϕ₀ : ℝ → ℝ}
    (hSpos : ∀ a > 0, 0 < survivalProb K a) {a : ℝ} (ha : 0 < a) :
    initialDistOfHistory K (historyOfInitialDist K ϕ₀) a = ϕ₀ a := by
  rw [initialDistOfHistory_def, historyOfInitialDist_def, neg_neg,
    div_mul_cancel₀ _ (hSpos a ha).ne']

/-- Left-inverse identity: tracing `initialDistOfHistory K b` back to `s < 0` via
`historyOfInitialDist` recovers `b(s)` whenever survival is positive on `(0, ∞)`. -/
theorem historyOfInitialDist_initialDistOfHistory {K b : ℝ → ℝ}
    (hSpos : ∀ a > 0, 0 < survivalProb K a) {s : ℝ} (hs : s < 0) :
    historyOfInitialDist K (initialDistOfHistory K b) s = b s := by
  have hns : 0 < -s := neg_pos.mpr hs
  rw [historyOfInitialDist_def, initialDistOfHistory_def, neg_neg,
    mul_div_cancel_right₀ _ (hSpos (-s) hns).ne']

/-- Bijective correspondence between initial age profiles `ϕ₀` on `(0, ∞)` and past incidence
histories `b` on `(-∞, 0)` when survival is positive on `(0, ∞)`. -/
theorem initialDist_eq_iff_history_eq {K ϕ₀ b : ℝ → ℝ} (hSpos : ∀ a > 0, 0 < survivalProb K a) :
    (∀ a > 0, ϕ₀ a = initialDistOfHistory K b a) ↔
      (∀ s < 0, b s = historyOfInitialDist K ϕ₀ s) := by
  constructor
  · intro h s hs
    have hns : 0 < -s := neg_pos.mpr hs
    rw [historyOfInitialDist_def, h (-s) hns, ← historyOfInitialDist_def,
      historyOfInitialDist_initialDistOfHistory hSpos hs]
  · intro h a ha
    have hna : -a < 0 := neg_lt_zero.mpr ha
    rw [initialDistOfHistory_def, h (-a) hna, ← initialDistOfHistory_def,
      initialDistOfHistory_historyOfInitialDist hSpos ha]

end Papers.arxiv_2511_09196
