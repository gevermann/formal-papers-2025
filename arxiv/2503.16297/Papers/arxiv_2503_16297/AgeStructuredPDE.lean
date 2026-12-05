module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Viguerie and Elisa Iacomini,
   "Aging and mortality of persons with HIV: a novel Kalman Filtering and DMD framework",
   arXiv:2503.16297v1, https://arxiv.org/abs/2503.16297v1. Original paper copyright (c) 2025
   Alex Viguerie and Elisa Iacomini, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Age-Structured McKendrick--von Foerster Population PDE

Continuous age-structured McKendrick--von Foerster PDE modeling the diagnosed population of persons
with HIV (`u(a, t)`) under age- and time-dependent mortality (`μ(a, t)`), new-diagnosis source rate
(`src(a, t)`), initial age profile (`u₀(a)`), and inflow boundary datum (`g(t)`), together with
the method of characteristics, integrating-factor Duhamel representation, solution uniqueness,
nonnegativity and survival bounds, and a smooth strictly positive demographic witness.

## Main declarations

* **Classical PDE solution predicates**: `IsAgeStructuredSol`, `isAgeStructuredSol_def`,
  `isAgeStructuredSol_iff`, `IsZeroInflowAgeStructuredSol`, `isZeroInflowAgeStructuredSol_def`,
  `isZeroInflowAgeStructuredSol_iff`, projection lemmas, and corner compatibility
  `IsAgeStructuredSol.initial_zero_eq_boundary`.
* **Characteristic curves and directional derivatives**: `characteristicCurve`,
  `characteristicCurve_def`, `characteristicCurve_apply`, `characteristicCurve_zero`,
  `characteristicCurve_zero_time`, `hasDerivAt_characteristicCurve`, `deriv_characteristicCurve`,
  `hasDerivAt_characteristicCurve_zero_time`, `deriv_characteristicCurve_zero_time`, and
  characteristic ODE reductions `IsAgeStructuredSol.hasDerivAt_characteristicCurve`,
  `IsAgeStructuredSol.deriv_characteristicCurve`.
* **Integrating-factor identity, Duhamel representation, and uniqueness**:
  `IsAgeStructuredSol.characteristicCurve_mul_exp_integral_eq`,
  `IsAgeStructuredSol.cohort_eq_duhamel`, `IsAgeStructuredSol.cohort_eq_duhamel_zero`,
  `IsAgeStructuredSol.boundary_eq_duhamel`, `IsAgeStructuredSol.eqOn_of_eq`,
  `IsZeroInflowAgeStructuredSol.eqOn_of_eq`.
* **Positivity and survival bounds**: `IsAgeStructuredSol.characteristic_nonneg`,
  `IsAgeStructuredSol.boundary_nonneg`, `IsAgeStructuredSol.nonneg`,
  `IsZeroInflowAgeStructuredSol.nonneg`,
  `IsAgeStructuredSol.characteristic_nonneg_of_continuousOn`,
  `IsAgeStructuredSol.boundary_nonneg_of_continuousOn`,
  `IsAgeStructuredSol.nonneg_of_continuousOn`,
  `IsZeroInflowAgeStructuredSol.nonneg_of_continuousOn`,
  `IsAgeStructuredSol.le_initial_add_integral_of_mortality_nonneg`,
  `IsAgeStructuredSol.characteristic_pos_of_initial_pos`.
* **Intended-domain non-vacuity witness**: `demoPop`, `demoMortality`, `demoDiagnoses`,
  `demoInit`, `isZeroInflowAgeStructuredSol_demoPop`, `demoMortality_pos`, `demoDiagnoses_pos`,
  `demoInit_pos`, `demoPop_pos`.

## Source correspondence

`arXiv:2503.16297v1`, Section 2.1:
* `\eqref{eq:model}`: `IsAgeStructuredSol`, `IsZeroInflowAgeStructuredSol`,
  `IsAgeStructuredSol.initial_zero_eq_boundary`.
* `\eqref{eq:defCurveU}`: `characteristicCurve`, `characteristicCurve_zero_time`.
* `\eqref{eq:curveDiff}` and characteristic ODE: `hasDerivAt_characteristicCurve`,
  `deriv_characteristicCurve`, `hasDerivAt_characteristicCurve_zero_time`,
  `deriv_characteristicCurve_zero_time`, `IsAgeStructuredSol.hasDerivAt_characteristicCurve`,
  `IsAgeStructuredSol.deriv_characteristicCurve`.
* Integrating-factor identity and closed-form solution:
  `IsAgeStructuredSol.characteristicCurve_mul_exp_integral_eq`,
  `IsAgeStructuredSol.cohort_eq_duhamel`, `IsAgeStructuredSol.cohort_eq_duhamel_zero`,
  `IsAgeStructuredSol.boundary_eq_duhamel`, `IsAgeStructuredSol.eqOn_of_eq`.
* Theorem 1, `\eqref{a0bound}`, and `\eqref{positivityResult}`:
  `IsAgeStructuredSol.characteristic_nonneg`, `IsAgeStructuredSol.boundary_nonneg`,
  `IsAgeStructuredSol.nonneg`, `IsZeroInflowAgeStructuredSol.nonneg` (exact hypotheses `u₀ ≥ 0`,
  `μ ≥ 0`, `λ ≥ 0` without continuity assumptions),
  `IsAgeStructuredSol.characteristic_nonneg_of_continuousOn`,
  `IsAgeStructuredSol.boundary_nonneg_of_continuousOn`,
  `IsAgeStructuredSol.nonneg_of_continuousOn`,
  `IsZeroInflowAgeStructuredSol.nonneg_of_continuousOn` (sign-indefinite `μ` under
  `ContinuousOn`), `IsAgeStructuredSol.le_initial_add_integral_of_mortality_nonneg`,
  `IsAgeStructuredSol.characteristic_pos_of_initial_pos`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped intervalIntegral

namespace Papers.arxiv_2503_16297

/-! ### 1. Classical PDE Solution Predicates -/

section SolutionPredicates

/-- Classical solution of the age-structured McKendrick--von Foerster PDE
`∂_t u + ∂_a u = -μ(a, t) u + src(a, t)` on `[0, ∞) × [t₀, t_end]` with initial age profile
`u(·, t₀) = u₀` and inflow boundary datum `u(0, ·) = g`. Joint differentiability of
`Function.uncurry u` guards against totalized `deriv` defaults. -/
def IsAgeStructuredSol (u μ src : ℝ → ℝ → ℝ) (u₀ g : ℝ → ℝ) (t₀ t_end : ℝ) : Prop :=
  (∀ a ≥ 0, ∀ t ∈ Set.Icc t₀ t_end, DifferentiableAt ℝ (Function.uncurry u) (a, t)) ∧
  (∀ a ≥ 0, ∀ t ∈ Set.Icc t₀ t_end,
    deriv (u a) t + deriv (fun a' ↦ u a' t) a = -μ a t * u a t + src a t) ∧
  (∀ a ≥ 0, u a t₀ = u₀ a) ∧
  (∀ t ∈ Set.Icc t₀ t_end, u 0 t = g t)

/-- Definitional unfolding of `IsAgeStructuredSol`. -/
theorem isAgeStructuredSol_def (u μ src : ℝ → ℝ → ℝ) (u₀ g : ℝ → ℝ) (t₀ t_end : ℝ) :
    IsAgeStructuredSol u μ src u₀ g t₀ t_end =
      ((∀ a ≥ 0, ∀ t ∈ Set.Icc t₀ t_end, DifferentiableAt ℝ (Function.uncurry u) (a, t)) ∧
      (∀ a ≥ 0, ∀ t ∈ Set.Icc t₀ t_end,
        deriv (u a) t + deriv (fun a' ↦ u a' t) a = -μ a t * u a t + src a t) ∧
      (∀ a ≥ 0, u a t₀ = u₀ a) ∧ (∀ t ∈ Set.Icc t₀ t_end, u 0 t = g t)) := rfl

@[simp, grind =]
theorem isAgeStructuredSol_iff (u μ src : ℝ → ℝ → ℝ) (u₀ g : ℝ → ℝ) (t₀ t_end : ℝ) :
    IsAgeStructuredSol u μ src u₀ g t₀ t_end ↔
      (∀ a ≥ 0, ∀ t ∈ Set.Icc t₀ t_end, DifferentiableAt ℝ (Function.uncurry u) (a, t)) ∧
      (∀ a ≥ 0, ∀ t ∈ Set.Icc t₀ t_end,
        deriv (u a) t + deriv (fun a' ↦ u a' t) a = -μ a t * u a t + src a t) ∧
      (∀ a ≥ 0, u a t₀ = u₀ a) ∧ (∀ t ∈ Set.Icc t₀ t_end, u 0 t = g t) := Iff.rfl

/-- Classical solution of the age-structured McKendrick--von Foerster PDE with zero inflow
boundary condition `g = 0`. -/
def IsZeroInflowAgeStructuredSol (u μ src : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) (t₀ t_end : ℝ) : Prop :=
  IsAgeStructuredSol u μ src u₀ 0 t₀ t_end

/-- Definitional unfolding of `IsZeroInflowAgeStructuredSol`. -/
theorem isZeroInflowAgeStructuredSol_def (u μ src : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) (t₀ t_end : ℝ) :
    IsZeroInflowAgeStructuredSol u μ src u₀ t₀ t_end =
      IsAgeStructuredSol u μ src u₀ 0 t₀ t_end := rfl

@[simp, grind =]
theorem isZeroInflowAgeStructuredSol_iff (u μ src : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) (t₀ t_end : ℝ) :
    IsZeroInflowAgeStructuredSol u μ src u₀ t₀ t_end ↔
      IsAgeStructuredSol u μ src u₀ 0 t₀ t_end := Iff.rfl

/-- Joint differentiability of a classical age-structured PDE solution at `(a, t)`. -/
theorem IsAgeStructuredSol.differentiableAt {u μ src : ℝ → ℝ → ℝ} {u₀ g : ℝ → ℝ} {t₀ t_end : ℝ}
    (hu : IsAgeStructuredSol u μ src u₀ g t₀ t_end) {a t : ℝ} (ha : 0 ≤ a)
    (ht : t ∈ Set.Icc t₀ t_end) : DifferentiableAt ℝ (Function.uncurry u) (a, t) :=
  hu.1 a ha t ht

/-- Temporal differentiability of a classical age-structured PDE solution at `(a, t)`. -/
theorem IsAgeStructuredSol.differentiableAt_time {u μ src : ℝ → ℝ → ℝ} {u₀ g : ℝ → ℝ}
    {t₀ t_end : ℝ} (hu : IsAgeStructuredSol u μ src u₀ g t₀ t_end) {a t : ℝ} (ha : 0 ≤ a)
    (ht : t ∈ Set.Icc t₀ t_end) : DifferentiableAt ℝ (u a) t := by
  have hL := (hu.differentiableAt ha ht).hasFDerivAt
  exact (hL.comp_hasDerivAt t ((hasDerivAt_const t a).prodMk (hasDerivAt_id t))).differentiableAt

/-- Age differentiability of a classical age-structured PDE solution at `(a, t)`. -/
theorem IsAgeStructuredSol.differentiableAt_age {u μ src : ℝ → ℝ → ℝ} {u₀ g : ℝ → ℝ}
    {t₀ t_end : ℝ} (hu : IsAgeStructuredSol u μ src u₀ g t₀ t_end) {a t : ℝ} (ha : 0 ≤ a)
    (ht : t ∈ Set.Icc t₀ t_end) : DifferentiableAt ℝ (fun a' ↦ u a' t) a := by
  have hL := (hu.differentiableAt ha ht).hasFDerivAt
  exact (hL.comp_hasDerivAt a ((hasDerivAt_id a).prodMk (hasDerivAt_const a t))).differentiableAt

/-- Pointwise PDE balance `∂_t u + ∂_a u = -μ u + src` for a classical solution. -/
theorem IsAgeStructuredSol.pde_eq {u μ src : ℝ → ℝ → ℝ} {u₀ g : ℝ → ℝ} {t₀ t_end : ℝ}
    (hu : IsAgeStructuredSol u μ src u₀ g t₀ t_end) {a t : ℝ} (ha : 0 ≤ a)
    (ht : t ∈ Set.Icc t₀ t_end) :
    deriv (u a) t + deriv (fun a' ↦ u a' t) a = -μ a t * u a t + src a t :=
  hu.2.1 a ha t ht

/-- Initial age profile condition `u a t₀ = u₀ a` for a classical solution. -/
theorem IsAgeStructuredSol.initial_eq {u μ src : ℝ → ℝ → ℝ} {u₀ g : ℝ → ℝ} {t₀ t_end : ℝ}
    (hu : IsAgeStructuredSol u μ src u₀ g t₀ t_end) {a : ℝ} (ha : 0 ≤ a) : u a t₀ = u₀ a :=
  hu.2.2.1 a ha

/-- Inflow boundary condition `u 0 t = g t` for a classical solution. -/
theorem IsAgeStructuredSol.boundary_eq {u μ src : ℝ → ℝ → ℝ} {u₀ g : ℝ → ℝ} {t₀ t_end : ℝ}
    (hu : IsAgeStructuredSol u μ src u₀ g t₀ t_end) {t : ℝ} (ht : t ∈ Set.Icc t₀ t_end) :
    u 0 t = g t :=
  hu.2.2.2 t ht

/-- Corner compatibility `u₀ 0 = g t₀` on a nonempty time interval `t₀ ≤ t_end`. -/
theorem IsAgeStructuredSol.initial_zero_eq_boundary {u μ src : ℝ → ℝ → ℝ} {u₀ g : ℝ → ℝ}
    {t₀ t_end : ℝ} (hu : IsAgeStructuredSol u μ src u₀ g t₀ t_end) (ht₀ : t₀ ≤ t_end) :
    u₀ 0 = g t₀ := by
  rw [← hu.initial_eq le_rfl, hu.boundary_eq (Set.left_mem_Icc.mpr ht₀)]

/-- Every zero-inflow classical solution is a classical solution with `g = 0`. -/
theorem IsZeroInflowAgeStructuredSol.isAgeStructuredSol {u μ src : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ}
    {t₀ t_end : ℝ} (hu : IsZeroInflowAgeStructuredSol u μ src u₀ t₀ t_end) :
    IsAgeStructuredSol u μ src u₀ 0 t₀ t_end := hu

/-- Zero inflow boundary value `u 0 t = 0` for a zero-inflow classical solution. -/
theorem IsZeroInflowAgeStructuredSol.boundary_eq {u μ src : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ}
    {t₀ t_end t : ℝ} (hu : IsZeroInflowAgeStructuredSol u μ src u₀ t₀ t_end)
    (ht : t ∈ Set.Icc t₀ t_end) : u 0 t = 0 :=
  hu.isAgeStructuredSol.boundary_eq ht

/-- Corner compatibility `u₀ 0 = 0` for a zero-inflow classical solution on `t₀ ≤ t_end`. -/
theorem IsZeroInflowAgeStructuredSol.initial_zero_eq_zero {u μ src : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ}
    {t₀ t_end : ℝ} (hu : IsZeroInflowAgeStructuredSol u μ src u₀ t₀ t_end) (ht₀ : t₀ ≤ t_end) :
    u₀ 0 = 0 :=
  hu.initial_zero_eq_boundary ht₀

end SolutionPredicates

/-! ### 2. Characteristic Curves and Directional Derivative -/

section Characteristics

/-- Cohort restriction of `u` along the unit-speed age-time characteristic passing through
`(a₀, t₀)`: `τ ↦ u (a₀ + τ) (t₀ + τ)`. -/
def characteristicCurve (u : ℝ → ℝ → ℝ) (a₀ t₀ τ : ℝ) : ℝ := u (a₀ + τ) (t₀ + τ)

/-- Definitional unfolding of `characteristicCurve`. -/
theorem characteristicCurve_def (u : ℝ → ℝ → ℝ) (a₀ t₀ : ℝ) :
    characteristicCurve u a₀ t₀ = fun τ ↦ u (a₀ + τ) (t₀ + τ) := rfl

@[simp, grind =]
theorem characteristicCurve_apply (u : ℝ → ℝ → ℝ) (a₀ t₀ τ : ℝ) :
    characteristicCurve u a₀ t₀ τ = u (a₀ + τ) (t₀ + τ) := rfl

/- Kept off `@[simp]` so `characteristicCurve_apply` and `add_zero` keep `simpNF` clean. -/
@[grind =]
theorem characteristicCurve_zero (u : ℝ → ℝ → ℝ) (a₀ t₀ : ℝ) :
    characteristicCurve u a₀ t₀ 0 = u a₀ t₀ := by simp

/-- Specialization of `characteristicCurve` at initial time `t₀ = 0`. -/
theorem characteristicCurve_zero_time (u : ℝ → ℝ → ℝ) (a₀ t : ℝ) :
    characteristicCurve u a₀ 0 t = u (a₀ + t) t := by simp

/-- Chain rule along the cohort characteristic `(a₀ + τ, t₀ + τ)` for a function jointly
differentiable at `(a₀ + τ, t₀ + τ)`. -/
theorem hasDerivAt_characteristicCurve {u : ℝ → ℝ → ℝ} {a₀ t₀ τ : ℝ}
    (hu : DifferentiableAt ℝ (Function.uncurry u) (a₀ + τ, t₀ + τ)) :
    HasDerivAt (characteristicCurve u a₀ t₀)
      (deriv (u (a₀ + τ)) (t₀ + τ) + deriv (fun a' ↦ u a' (t₀ + τ)) (a₀ + τ)) τ := by
  let L := fderiv ℝ (Function.uncurry u) (a₀ + τ, t₀ + τ)
  have hL : HasFDerivAt (Function.uncurry u) L (a₀ + τ, t₀ + τ) := hu.hasFDerivAt
  have ha : HasDerivAt (fun a' ↦ u a' (t₀ + τ)) (L (1, 0)) (a₀ + τ) := by
    simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using
      hL.comp_hasDerivAt (a₀ + τ)
        ((hasDerivAt_id (a₀ + τ)).prodMk (hasDerivAt_const _ (t₀ + τ)))
  have ht : HasDerivAt (u (a₀ + τ)) (L (0, 1)) (t₀ + τ) := by
    simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using
      hL.comp_hasDerivAt (t₀ + τ)
        ((hasDerivAt_const _ (a₀ + τ)).prodMk (hasDerivAt_id (t₀ + τ)))
  have hcomp : HasDerivAt (characteristicCurve u a₀ t₀) (L (1, 1)) τ := by
    simpa only [Function.comp_def, Function.uncurry_apply_pair, characteristicCurve_def,
      id_eq] using
      hL.comp_hasDerivAt τ
        (((hasDerivAt_id τ).const_add a₀).prodMk ((hasDerivAt_id τ).const_add t₀))
  refine hcomp.congr_deriv ?_
  have hsplit : ((1 : ℝ), (1 : ℝ)) = (0, 1) + (1, 0) := by ext <;> norm_num
  rw [hsplit, map_add, ← ht.deriv, ← ha.deriv]

/-- Pointwise derivative identity along a characteristic curve. -/
theorem deriv_characteristicCurve {u : ℝ → ℝ → ℝ} {a₀ t₀ τ : ℝ}
    (hu : DifferentiableAt ℝ (Function.uncurry u) (a₀ + τ, t₀ + τ)) :
    deriv (characteristicCurve u a₀ t₀) τ =
      deriv (u (a₀ + τ)) (t₀ + τ) + deriv (fun a' ↦ u a' (t₀ + τ)) (a₀ + τ) :=
  (hasDerivAt_characteristicCurve hu).deriv

/-- Chain rule along a cohort characteristic starting at `t₀ = 0`. -/
theorem hasDerivAt_characteristicCurve_zero_time {u : ℝ → ℝ → ℝ} {a₀ t : ℝ}
    (hu : DifferentiableAt ℝ (Function.uncurry u) (a₀ + t, t)) :
    HasDerivAt (characteristicCurve u a₀ 0)
      (deriv (u (a₀ + t)) t + deriv (fun a' ↦ u a' t) (a₀ + t)) t := by
  simpa only [zero_add] using hasDerivAt_characteristicCurve (t₀ := 0) (τ := t) (by simpa using hu)

/-- Pointwise derivative identity along a cohort characteristic starting at `t₀ = 0`. -/
theorem deriv_characteristicCurve_zero_time {u : ℝ → ℝ → ℝ} {a₀ t : ℝ}
    (hu : DifferentiableAt ℝ (Function.uncurry u) (a₀ + t, t)) :
    deriv (characteristicCurve u a₀ 0) t =
      deriv (u (a₀ + t)) t + deriv (fun a' ↦ u a' t) (a₀ + t) :=
  (hasDerivAt_characteristicCurve_zero_time hu).deriv

/-- Reduction of the PDE along any shifted characteristic `(a₁ + τ, t₁ + τ)` inside
`[0, ∞) × [t₀, t_end]` to the scalar linear ODE `v' = -μ v + src`. -/
theorem IsAgeStructuredSol.hasDerivAt_characteristicCurve_of_mem {u μ src : ℝ → ℝ → ℝ}
    {u₀ g : ℝ → ℝ} {t₀ t_end a₁ t₁ τ : ℝ} (hu : IsAgeStructuredSol u μ src u₀ g t₀ t_end)
    (ha : 0 ≤ a₁ + τ) (ht : t₁ + τ ∈ Set.Icc t₀ t_end) :
    HasDerivAt (characteristicCurve u a₁ t₁)
      (-μ (a₁ + τ) (t₁ + τ) * characteristicCurve u a₁ t₁ τ + src (a₁ + τ) (t₁ + τ)) τ :=
  (hasDerivAt_characteristicCurve (hu.differentiableAt ha ht)).congr_deriv
    (hu.pde_eq ha ht)

/-- Reduction of a classical PDE solution along a cohort characteristic `(a₀ + τ, t₀ + τ)` for
`0 ≤ a₀`, `0 ≤ τ`, and `t₀ + τ ≤ t_end` to the linear ODE `v' = -μ v + src`. -/
theorem IsAgeStructuredSol.hasDerivAt_characteristicCurve {u μ src : ℝ → ℝ → ℝ} {u₀ g : ℝ → ℝ}
    {t₀ t_end a₀ τ : ℝ} (hu : IsAgeStructuredSol u μ src u₀ g t₀ t_end) (ha₀ : 0 ≤ a₀)
    (hτ : 0 ≤ τ) (ht : t₀ + τ ≤ t_end) :
    HasDerivAt (characteristicCurve u a₀ t₀)
      (-μ (a₀ + τ) (t₀ + τ) * characteristicCurve u a₀ t₀ τ + src (a₀ + τ) (t₀ + τ)) τ :=
  hu.hasDerivAt_characteristicCurve_of_mem (add_nonneg ha₀ hτ)
    ⟨le_add_of_nonneg_right hτ, ht⟩

/-- Derivative equation along a cohort characteristic `(a₀ + τ, t₀ + τ)` for a classical
solution. -/
theorem IsAgeStructuredSol.deriv_characteristicCurve {u μ src : ℝ → ℝ → ℝ} {u₀ g : ℝ → ℝ}
    {t₀ t_end a₀ τ : ℝ} (hu : IsAgeStructuredSol u μ src u₀ g t₀ t_end) (ha₀ : 0 ≤ a₀)
    (hτ : 0 ≤ τ) (ht : t₀ + τ ≤ t_end) :
    deriv (characteristicCurve u a₀ t₀) τ =
      -μ (a₀ + τ) (t₀ + τ) * characteristicCurve u a₀ t₀ τ + src (a₀ + τ) (t₀ + τ) :=
  (hu.hasDerivAt_characteristicCurve ha₀ hτ ht).deriv

/-- Reduction of a classical PDE solution along a cohort characteristic starting at `t₀ = 0` to
the linear ODE `dv/dt = -μ(a₀ + t, t) v(t) + src(a₀ + t, t)`. -/
theorem IsAgeStructuredSol.hasDerivAt_characteristicCurve_zero_time {u μ src : ℝ → ℝ → ℝ}
    {u₀ g : ℝ → ℝ} {t_end a₀ t : ℝ} (hu : IsAgeStructuredSol u μ src u₀ g 0 t_end)
    (ha₀ : 0 ≤ a₀) (ht₀ : 0 ≤ t) (ht : t ≤ t_end) :
    HasDerivAt (characteristicCurve u a₀ 0)
      (-μ (a₀ + t) t * characteristicCurve u a₀ 0 t + src (a₀ + t) t) t := by
  simpa only [zero_add] using
    hu.hasDerivAt_characteristicCurve ha₀ ht₀ (by simpa only [zero_add] using ht)

/-- Derivative equation along a cohort characteristic starting at `t₀ = 0`. -/
theorem IsAgeStructuredSol.deriv_characteristicCurve_zero_time {u μ src : ℝ → ℝ → ℝ}
    {u₀ g : ℝ → ℝ} {t_end a₀ t : ℝ} (hu : IsAgeStructuredSol u μ src u₀ g 0 t_end)
    (ha₀ : 0 ≤ a₀) (ht₀ : 0 ≤ t) (ht : t ≤ t_end) :
    deriv (characteristicCurve u a₀ 0) t =
      -μ (a₀ + t) t * characteristicCurve u a₀ 0 t + src (a₀ + t) t :=
  (hu.hasDerivAt_characteristicCurve_zero_time ha₀ ht₀ ht).deriv

end Characteristics

/-! ### 3. Integrating-Factor Identity, Duhamel Representation, and Uniqueness -/

section IntegratingFactorAndUniqueness

private lemma integratingFactor_identity {T : ℝ} {v c f : ℝ → ℝ} (hT : 0 ≤ T)
    (hc : ContinuousOn c (Set.Icc 0 T)) (hf : ContinuousOn f (Set.Icc 0 T))
    (hv : ∀ s ∈ Set.Icc 0 T, HasDerivAt v (-c s * v s + f s) s) :
    v T * Real.exp (∫ s in (0 : ℝ)..T, c s) =
      v 0 + ∫ ξ in (0 : ℝ)..T, f ξ * Real.exp (∫ s in (0 : ℝ)..ξ, c s) := by
  let M : ℝ → ℝ := fun ξ ↦ ∫ s in (0 : ℝ)..ξ, c s
  have hcInt : IntervalIntegrable c volume 0 T := hc.intervalIntegrable_of_Icc hT
  have hM : ContinuousOn M (Set.Icc 0 T) := by
    simpa only [M, uIcc_of_le hT] using
      (intervalIntegral.continuousOn_primitive_interval' hcInt left_mem_uIcc)
  have hM' (ξ : ℝ) (hξ : ξ ∈ Set.Ioo 0 T) : HasDerivAt M (c ξ) ξ := by
    apply intervalIntegral.integral_hasDerivAt_right
    · exact hcInt.mono_set (uIcc_subset_uIcc_left (by
        simpa only [uIcc_of_le hT] using Ioo_subset_Icc_self hξ))
    · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hc.mono Ioo_subset_Icc_self) ξ hξ
    · exact hc.continuousAt (Icc_mem_nhds hξ.1 hξ.2)
  have hv_cont : ContinuousOn v (Set.Icc 0 T) :=
    fun s hs ↦ (hv s hs).continuousAt.continuousWithinAt
  have hF_cont : ContinuousOn (fun ξ ↦ v ξ * Real.exp (M ξ)) (Set.Icc 0 T) :=
    hv_cont.mul (Real.continuous_exp.comp_continuousOn hM)
  have hF_deriv (ξ : ℝ) (hξ : ξ ∈ Set.Ioo 0 T) :
      HasDerivAt (fun s ↦ v s * Real.exp (M s)) (f ξ * Real.exp (M ξ)) ξ := by
    have hmul := (hv ξ (Ioo_subset_Icc_self hξ)).mul (hM' ξ hξ).exp
    convert hmul using 1
    ring
  have hF'_int : IntervalIntegrable (fun ξ ↦ f ξ * Real.exp (M ξ)) volume 0 T :=
    (hf.mul (Real.continuous_exp.comp_continuousOn hM)).intervalIntegrable_of_Icc hT
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hF_cont hF_deriv hF'_int
  have hM0 : M 0 = 0 := intervalIntegral.integral_same
  rw [hM0, Real.exp_zero, mul_one] at hftc
  linarith

private lemma continuousOn_along_characteristic {f : ℝ → ℝ → ℝ} {t₀ t_end a₁ t₁ T : ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.Icc t₀ t_end))
    (ha₁ : ∀ s ∈ Set.Icc 0 T, 0 ≤ a₁ + s)
    (ht₁ : ∀ s ∈ Set.Icc 0 T, t₁ + s ∈ Set.Icc t₀ t_end) :
    ContinuousOn (fun s ↦ f (a₁ + s) (t₁ + s)) (Set.Icc 0 T) := by
  have hmap : MapsTo (fun s : ℝ ↦ (a₁ + s, t₁ + s)) (Set.Icc 0 T)
      (Set.Ici 0 ×ˢ Set.Icc t₀ t_end) :=
    fun s hs ↦ ⟨ha₁ s hs, ht₁ s hs⟩
  have hcont : Continuous (fun s : ℝ ↦ (a₁ + s, t₁ + s)) :=
    (continuous_const.add continuous_id).prodMk (continuous_const.add continuous_id)
  exact hf.comp hcont.continuousOn hmap

/-- Integrating-factor identity along a cohort characteristic `(a₀ + τ, t₀ + τ)` for a classical
solution with continuous mortality and diagnosis rates. -/
theorem IsAgeStructuredSol.characteristicCurve_mul_exp_integral_eq {u μ src : ℝ → ℝ → ℝ}
    {u₀ g : ℝ → ℝ} {t₀ t_end a₀ τ : ℝ} (hu : IsAgeStructuredSol u μ src u₀ g t₀ t_end)
    (hμ : ContinuousOn (Function.uncurry μ) (Set.Ici 0 ×ˢ Set.Icc t₀ t_end))
    (hsrc : ContinuousOn (Function.uncurry src) (Set.Ici 0 ×ˢ Set.Icc t₀ t_end))
    (ha₀ : 0 ≤ a₀) (hτ : 0 ≤ τ) (ht : t₀ + τ ≤ t_end) :
    characteristicCurve u a₀ t₀ τ * Real.exp (∫ s in (0 : ℝ)..τ, μ (a₀ + s) (t₀ + s)) =
      u₀ a₀ + ∫ ξ in (0 : ℝ)..τ,
        src (a₀ + ξ) (t₀ + ξ) * Real.exp (∫ s in (0 : ℝ)..ξ, μ (a₀ + s) (t₀ + s)) := by
  have ha_mem : ∀ s ∈ Set.Icc 0 τ, 0 ≤ a₀ + s := fun s hs ↦ add_nonneg ha₀ hs.1
  have ht_mem : ∀ s ∈ Set.Icc 0 τ, t₀ + s ∈ Set.Icc t₀ t_end :=
    fun s hs ↦ ⟨le_add_of_nonneg_right hs.1, by linarith [hs.2]⟩
  have hid := integratingFactor_identity hτ
    (continuousOn_along_characteristic hμ ha_mem ht_mem)
    (continuousOn_along_characteristic hsrc ha_mem ht_mem)
    (fun s hs ↦ hu.hasDerivAt_characteristicCurve ha₀ hs.1 (by linarith [hs.2]))
  simpa only [characteristicCurve_zero, hu.initial_eq ha₀] using hid

/-- Closed-form Duhamel representation along a cohort characteristic `(a₀ + τ, t₀ + τ)` for
`0 ≤ a₀`, `0 ≤ τ`, and `t₀ + τ ≤ t_end`. -/
theorem IsAgeStructuredSol.cohort_eq_duhamel {u μ src : ℝ → ℝ → ℝ} {u₀ g : ℝ → ℝ}
    {t₀ t_end a₀ τ : ℝ} (hu : IsAgeStructuredSol u μ src u₀ g t₀ t_end)
    (hμ : ContinuousOn (Function.uncurry μ) (Set.Ici 0 ×ˢ Set.Icc t₀ t_end))
    (hsrc : ContinuousOn (Function.uncurry src) (Set.Ici 0 ×ˢ Set.Icc t₀ t_end))
    (ha₀ : 0 ≤ a₀) (hτ : 0 ≤ τ) (ht : t₀ + τ ≤ t_end) :
    u (a₀ + τ) (t₀ + τ) =
      Real.exp (-∫ s in (0 : ℝ)..τ, μ (a₀ + s) (t₀ + s)) *
        (u₀ a₀ + ∫ ξ in (0 : ℝ)..τ,
          src (a₀ + ξ) (t₀ + ξ) * Real.exp (∫ s in (0 : ℝ)..ξ, μ (a₀ + s) (t₀ + s))) := by
  have hid := hu.characteristicCurve_mul_exp_integral_eq hμ hsrc ha₀ hτ ht
  rw [← hid, characteristicCurve_apply, mul_left_comm, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, mul_one]

/-- Closed-form cohort representation at initial time `t₀ = 0` for `0 ≤ a₀` and `0 ≤ t ≤ t_end`. -/
theorem IsAgeStructuredSol.cohort_eq_duhamel_zero {u μ src : ℝ → ℝ → ℝ} {u₀ g : ℝ → ℝ}
    {t_end a₀ t : ℝ} (hu : IsAgeStructuredSol u μ src u₀ g 0 t_end)
    (hμ : ContinuousOn (Function.uncurry μ) (Set.Ici 0 ×ˢ Set.Icc 0 t_end))
    (hsrc : ContinuousOn (Function.uncurry src) (Set.Ici 0 ×ˢ Set.Icc 0 t_end))
    (ha₀ : 0 ≤ a₀) (ht₀ : 0 ≤ t) (ht : t ≤ t_end) :
    u (a₀ + t) t =
      Real.exp (-∫ s in (0 : ℝ)..t, μ (a₀ + s) s) *
        (u₀ a₀ + ∫ ξ in (0 : ℝ)..t,
          src (a₀ + ξ) ξ * Real.exp (∫ s in (0 : ℝ)..ξ, μ (a₀ + s) s)) := by
  simpa only [zero_add] using
    hu.cohort_eq_duhamel hμ hsrc ha₀ ht₀ (by simpa only [zero_add] using ht)

/-- Closed-form Duhamel representation along a boundary-originating characteristic `(s, t - a + s)`
for `0 ≤ a`, `t ∈ [t₀, t_end]`, and `a ≤ t - t₀`. -/
theorem IsAgeStructuredSol.boundary_eq_duhamel {u μ src : ℝ → ℝ → ℝ} {u₀ g : ℝ → ℝ}
    {t₀ t_end a t : ℝ} (hu : IsAgeStructuredSol u μ src u₀ g t₀ t_end)
    (hμ : ContinuousOn (Function.uncurry μ) (Set.Ici 0 ×ˢ Set.Icc t₀ t_end))
    (hsrc : ContinuousOn (Function.uncurry src) (Set.Ici 0 ×ˢ Set.Icc t₀ t_end))
    (ha : 0 ≤ a) (ht : t ∈ Set.Icc t₀ t_end) (hat : a ≤ t - t₀) :
    u a t =
      Real.exp (-∫ s in (0 : ℝ)..a, μ s (t - a + s)) *
        (g (t - a) + ∫ ξ in (0 : ℝ)..a,
          src ξ (t - a + ξ) * Real.exp (∫ s in (0 : ℝ)..ξ, μ s (t - a + s))) := by
  have ha_mem : ∀ s ∈ Set.Icc 0 a, 0 ≤ 0 + s := fun s hs ↦ by simpa using hs.1
  have ht_mem : ∀ s ∈ Set.Icc 0 a, t - a + s ∈ Set.Icc t₀ t_end :=
    fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩
  have hid := integratingFactor_identity ha
    (continuousOn_along_characteristic hμ ha_mem ht_mem)
    (continuousOn_along_characteristic hsrc ha_mem ht_mem)
    (fun s hs ↦ hu.hasDerivAt_characteristicCurve_of_mem (ha_mem s hs) (ht_mem s hs))
  rw [characteristicCurve_zero, hu.boundary_eq ⟨by linarith, by linarith [ht.2]⟩] at hid
  simp only [zero_add, characteristicCurve_apply, sub_add_cancel] at hid
  rw [← hid, mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- Uniqueness of classical age-structured PDE solutions on `[0, ∞) × [t₀, t_end]` for continuous
mortality and source rates. -/
theorem IsAgeStructuredSol.eqOn_of_eq {u₁ u₂ μ src : ℝ → ℝ → ℝ} {u₀ g : ℝ → ℝ} {t₀ t_end : ℝ}
    (hu₁ : IsAgeStructuredSol u₁ μ src u₀ g t₀ t_end)
    (hu₂ : IsAgeStructuredSol u₂ μ src u₀ g t₀ t_end)
    (hμ : ContinuousOn (Function.uncurry μ) (Set.Ici 0 ×ˢ Set.Icc t₀ t_end))
    (hsrc : ContinuousOn (Function.uncurry src) (Set.Ici 0 ×ˢ Set.Icc t₀ t_end)) :
    ∀ a ≥ 0, ∀ t ∈ Set.Icc t₀ t_end, u₁ a t = u₂ a t := by
  intro a ha t ht
  rcases le_or_gt (t - t₀) a with hta | hat
  · have h1 := hu₁.cohort_eq_duhamel hμ hsrc (a₀ := a - (t - t₀)) (τ := t - t₀)
      (sub_nonneg.mpr hta) (sub_nonneg.mpr ht.1) (by linarith [ht.2])
    have h2 := hu₂.cohort_eq_duhamel hμ hsrc (a₀ := a - (t - t₀)) (τ := t - t₀)
      (sub_nonneg.mpr hta) (sub_nonneg.mpr ht.1) (by linarith [ht.2])
    simp only [sub_add_cancel, add_sub_cancel] at h1 h2
    exact h1.trans h2.symm
  · exact (hu₁.boundary_eq_duhamel hμ hsrc ha ht hat.le).trans
      (hu₂.boundary_eq_duhamel hμ hsrc ha ht hat.le).symm

/-- Uniqueness of zero-inflow classical age-structured PDE solutions on `[0, ∞) × [t₀, t_end]`. -/
theorem IsZeroInflowAgeStructuredSol.eqOn_of_eq {u₁ u₂ μ src : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ}
    {t₀ t_end : ℝ} (hu₁ : IsZeroInflowAgeStructuredSol u₁ μ src u₀ t₀ t_end)
    (hu₂ : IsZeroInflowAgeStructuredSol u₂ μ src u₀ t₀ t_end)
    (hμ : ContinuousOn (Function.uncurry μ) (Set.Ici 0 ×ˢ Set.Icc t₀ t_end))
    (hsrc : ContinuousOn (Function.uncurry src) (Set.Ici 0 ×ˢ Set.Icc t₀ t_end)) :
    ∀ a ≥ 0, ∀ t ∈ Set.Icc t₀ t_end, u₁ a t = u₂ a t :=
  hu₁.isAgeStructuredSol.eqOn_of_eq hu₂.isAgeStructuredSol hμ hsrc

end IntegratingFactorAndUniqueness

/-! ### 4. Positivity and Survival Bounds -/

section PositivityAndBounds

private lemma scalar_ode_nonneg {v μ_c src_c : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hv₀ : 0 ≤ v 0)
    (hderiv : ∀ τ ∈ Set.Icc 0 T, HasDerivAt v (-μ_c τ * v τ + src_c τ) τ)
    (hμ : ∀ τ ∈ Set.Icc 0 T, 0 ≤ μ_c τ)
    (hsrc : ∀ τ ∈ Set.Icc 0 T, 0 ≤ src_c τ) :
    0 ≤ v T := by
  by_contra hnot
  have hneg : v T < 0 := lt_of_not_ge hnot
  let S : Set ℝ := Set.Icc 0 T ∩ v ⁻¹' Set.Ici 0
  have hv_cont : ContinuousOn v (Set.Icc 0 T) :=
    fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt
  have hS_nonempty : S.Nonempty := ⟨0, ⟨le_rfl, hT⟩, hv₀⟩
  have hS_bdd : BddAbove S := ⟨T, fun s hs ↦ hs.1.2⟩
  have hS_closed : IsClosed S :=
    hv_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  set sStar : ℝ := sSup S
  have hsStar_mem : sStar ∈ S := hS_closed.csSup_mem hS_nonempty hS_bdd
  have hsStar_lt : sStar < T := lt_of_le_of_ne hsStar_mem.1.2 fun hEq ↦ by
    have h0 : 0 ≤ v T := hEq ▸ hsStar_mem.2
    exact not_lt_of_ge h0 hneg
  have hmono : MonotoneOn v (Set.Icc sStar T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc sStar T)
      (hv_cont.mono (Set.Icc_subset_Icc hsStar_mem.1.1 le_rfl))
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Icc] at hs
      have hs_Icc : s ∈ Set.Icc 0 T := ⟨hsStar_mem.1.1.trans hs.1.le, hs.2.le⟩
      exact (hderiv s hs_Icc).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hs
      have hs_Icc : s ∈ Set.Icc 0 T := ⟨hsStar_mem.1.1.trans hs.1.le, hs.2.le⟩
      have hvs_neg : v s < 0 := lt_of_not_ge fun hge ↦
        not_le_of_gt hs.1 (le_csSup hS_bdd ⟨hs_Icc, hge⟩)
      rw [(hderiv s hs_Icc).deriv]
      exact add_nonneg
        (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hμ s hs_Icc)) hvs_neg.le)
        (hsrc s hs_Icc)
  have hle : v sStar ≤ v T :=
    hmono (left_mem_Icc.mpr hsStar_lt.le) (right_mem_Icc.mpr hsStar_lt.le) hsStar_lt.le
  exact not_lt_of_ge (hsStar_mem.2.trans hle) hneg

/-- Cohort nonnegativity along characteristics without continuity assumptions on `μ` or `src`:
if `u₀ ≥ 0`, `μ ≥ 0`, and `src ≥ 0`, then `0 ≤ u (a₀ + τ) (t₀ + τ)` for `0 ≤ a₀`, `0 ≤ τ`, and
`t₀ + τ ≤ t_end`. -/
theorem IsAgeStructuredSol.characteristic_nonneg {u μ src : ℝ → ℝ → ℝ} {u₀ g : ℝ → ℝ}
    {t₀ t_end a₀ τ : ℝ} (hu : IsAgeStructuredSol u μ src u₀ g t₀ t_end)
    (hu₀ : ∀ a ≥ 0, 0 ≤ u₀ a)
    (hμ : ∀ a ≥ 0, ∀ t ∈ Set.Icc t₀ t_end, 0 ≤ μ a t)
    (hsrc : ∀ a ≥ 0, ∀ t ∈ Set.Icc t₀ t_end, 0 ≤ src a t)
    (ha₀ : 0 ≤ a₀) (hτ : 0 ≤ τ) (ht : t₀ + τ ≤ t_end) :
    0 ≤ u (a₀ + τ) (t₀ + τ) := by
  have hv₀ : 0 ≤ characteristicCurve u a₀ t₀ 0 := by
    rw [characteristicCurve_zero, hu.initial_eq ha₀]
    exact hu₀ a₀ ha₀
  exact scalar_ode_nonneg (v := characteristicCurve u a₀ t₀)
    (μ_c := fun s ↦ μ (a₀ + s) (t₀ + s)) (src_c := fun s ↦ src (a₀ + s) (t₀ + s))
    hτ hv₀
    (fun s hs ↦ hu.hasDerivAt_characteristicCurve ha₀ hs.1 (by linarith [hs.2]))
    (fun s hs ↦ hμ (a₀ + s) (add_nonneg ha₀ hs.1) (t₀ + s)
      ⟨le_add_of_nonneg_right hs.1, by linarith [hs.2]⟩)
    (fun s hs ↦ hsrc (a₀ + s) (add_nonneg ha₀ hs.1) (t₀ + s)
      ⟨le_add_of_nonneg_right hs.1, by linarith [hs.2]⟩)

/-- Boundary-characteristic nonnegativity without continuity assumptions on `μ` or `src`:
if `g ≥ 0`, `μ ≥ 0`, and `src ≥ 0`, then `0 ≤ u a t` for `0 ≤ a`, `t ∈ [t₀, t_end]`, and
`a ≤ t - t₀`. -/
theorem IsAgeStructuredSol.boundary_nonneg {u μ src : ℝ → ℝ → ℝ} {u₀ g : ℝ → ℝ}
    {t₀ t_end a t : ℝ} (hu : IsAgeStructuredSol u μ src u₀ g t₀ t_end)
    (hg : ∀ t ∈ Set.Icc t₀ t_end, 0 ≤ g t)
    (hμ : ∀ a ≥ 0, ∀ t ∈ Set.Icc t₀ t_end, 0 ≤ μ a t)
    (hsrc : ∀ a ≥ 0, ∀ t ∈ Set.Icc t₀ t_end, 0 ≤ src a t)
    (ha : 0 ≤ a) (ht : t ∈ Set.Icc t₀ t_end) (hat : a ≤ t - t₀) :
    0 ≤ u a t := by
  have ht_base : t - a ∈ Set.Icc t₀ t_end := ⟨by linarith, by linarith [ht.2]⟩
  have hv₀ : 0 ≤ characteristicCurve u 0 (t - a) 0 := by
    rw [characteristicCurve_zero, hu.boundary_eq ht_base]
    exact hg (t - a) ht_base
  have hres := scalar_ode_nonneg (v := characteristicCurve u 0 (t - a))
    (μ_c := fun s ↦ μ (0 + s) (t - a + s)) (src_c := fun s ↦ src (0 + s) (t - a + s))
    ha hv₀
    (fun s hs ↦ hu.hasDerivAt_characteristicCurve_of_mem (by linarith [hs.1])
      ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩)
    (fun s hs ↦ hμ (0 + s) (by linarith [hs.1]) (t - a + s)
      ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩)
    (fun s hs ↦ hsrc (0 + s) (by linarith [hs.1]) (t - a + s)
      ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩)
  simpa only [characteristicCurve_apply, zero_add, sub_add_cancel] using hres

/-- Full-domain nonnegativity (Theorem 1) without continuity assumptions on `μ` or `src`:
for any classical solution with `u₀ ≥ 0`, `g ≥ 0`, `μ ≥ 0`, and `src ≥ 0`, one has `0 ≤ u a t`
for all `a ≥ 0` and `t ∈ [t₀, t_end]`. -/
theorem IsAgeStructuredSol.nonneg
    {u μ src : ℝ → ℝ → ℝ} {u₀ g : ℝ → ℝ} {t₀ t_end : ℝ}
    (hu : IsAgeStructuredSol u μ src u₀ g t₀ t_end)
    (hu₀ : ∀ a ≥ 0, 0 ≤ u₀ a)
    (hg : ∀ t ∈ Set.Icc t₀ t_end, 0 ≤ g t)
    (hμ : ∀ a ≥ 0, ∀ t ∈ Set.Icc t₀ t_end, 0 ≤ μ a t)
    (hsrc : ∀ a ≥ 0, ∀ t ∈ Set.Icc t₀ t_end, 0 ≤ src a t)
    {a t : ℝ} (ha : 0 ≤ a) (ht : t ∈ Set.Icc t₀ t_end) :
    0 ≤ u a t := by
  rcases le_or_gt (t - t₀) a with hta | hat
  · have h := hu.characteristic_nonneg hu₀ hμ hsrc (a₀ := a - (t - t₀)) (τ := t - t₀)
      (sub_nonneg.mpr hta) (sub_nonneg.mpr ht.1) (by linarith [ht.2])
    simpa only [sub_add_cancel, add_sub_cancel] using h
  · exact hu.boundary_nonneg hg hμ hsrc ha ht hat.le

/-- Full-domain nonnegativity (Theorem 1, zero-inflow case) without continuity assumptions on `μ`
or `src`: for any zero-inflow classical solution with `u₀ ≥ 0`, `μ ≥ 0`, and `src ≥ 0`, one has
`0 ≤ u a t` for all `a ≥ 0` and `t ∈ [t₀, t_end]`. -/
theorem IsZeroInflowAgeStructuredSol.nonneg
    {u μ src : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {t₀ t_end : ℝ}
    (hu : IsZeroInflowAgeStructuredSol u μ src u₀ t₀ t_end)
    (hu₀ : ∀ a ≥ 0, 0 ≤ u₀ a)
    (hμ : ∀ a ≥ 0, ∀ t ∈ Set.Icc t₀ t_end, 0 ≤ μ a t)
    (hsrc : ∀ a ≥ 0, ∀ t ∈ Set.Icc t₀ t_end, 0 ≤ src a t)
    {a t : ℝ} (ha : 0 ≤ a) (ht : t ∈ Set.Icc t₀ t_end) :
    0 ≤ u a t :=
  hu.isAgeStructuredSol.nonneg hu₀ (fun _ _ ↦ le_rfl) hμ hsrc ha ht

/-- Cohort nonnegativity along characteristics for continuous data: if `u₀ ≥ 0` and `src ≥ 0`,
then `u (a₀ + τ) (t₀ + τ) ≥ 0` for `0 ≤ a₀`, `0 ≤ τ`, and `t₀ + τ ≤ t_end`, without requiring a
sign condition on `μ`. -/
theorem IsAgeStructuredSol.characteristic_nonneg_of_continuousOn {u μ src : ℝ → ℝ → ℝ}
    {u₀ g : ℝ → ℝ} {t₀ t_end a₀ τ : ℝ} (hu : IsAgeStructuredSol u μ src u₀ g t₀ t_end)
    (hμ : ContinuousOn (Function.uncurry μ) (Set.Ici 0 ×ˢ Set.Icc t₀ t_end))
    (hsrc : ContinuousOn (Function.uncurry src) (Set.Ici 0 ×ˢ Set.Icc t₀ t_end))
    (hu₀ : ∀ a ≥ 0, 0 ≤ u₀ a) (hsrc_nonneg : ∀ a ≥ 0, ∀ t ∈ Set.Icc t₀ t_end, 0 ≤ src a t)
    (ha₀ : 0 ≤ a₀) (hτ : 0 ≤ τ) (ht : t₀ + τ ≤ t_end) :
    0 ≤ u (a₀ + τ) (t₀ + τ) := by
  rw [hu.cohort_eq_duhamel hμ hsrc ha₀ hτ ht]
  refine mul_nonneg (Real.exp_pos _).le (add_nonneg (hu₀ a₀ ha₀) ?_)
  refine intervalIntegral.integral_nonneg hτ fun ξ hξ ↦ ?_
  refine mul_nonneg ?_ (Real.exp_pos _).le
  exact hsrc_nonneg (a₀ + ξ) (add_nonneg ha₀ hξ.1) (t₀ + ξ) ⟨by linarith [hξ.1], by linarith [hξ.2]⟩

/-- Boundary-characteristic nonnegativity for continuous data: if `g ≥ 0` and `src ≥ 0`, then
`0 ≤ u a t` for `0 ≤ a`, `t ∈ [t₀, t_end]`, and `a ≤ t - t₀`, without requiring a sign condition
on `μ`. -/
theorem IsAgeStructuredSol.boundary_nonneg_of_continuousOn {u μ src : ℝ → ℝ → ℝ} {u₀ g : ℝ → ℝ}
    {t₀ t_end a t : ℝ} (hu : IsAgeStructuredSol u μ src u₀ g t₀ t_end)
    (hμ : ContinuousOn (Function.uncurry μ) (Set.Ici 0 ×ˢ Set.Icc t₀ t_end))
    (hsrc : ContinuousOn (Function.uncurry src) (Set.Ici 0 ×ˢ Set.Icc t₀ t_end))
    (hg : ∀ t ∈ Set.Icc t₀ t_end, 0 ≤ g t)
    (hsrc_nonneg : ∀ a ≥ 0, ∀ t ∈ Set.Icc t₀ t_end, 0 ≤ src a t)
    (ha : 0 ≤ a) (ht : t ∈ Set.Icc t₀ t_end) (hat : a ≤ t - t₀) :
    0 ≤ u a t := by
  rw [hu.boundary_eq_duhamel hμ hsrc ha ht hat]
  refine mul_nonneg (Real.exp_pos _).le ?_
  refine add_nonneg (hg (t - a) ⟨by linarith, by linarith [ht.2]⟩) ?_
  refine intervalIntegral.integral_nonneg ha fun ξ hξ ↦ ?_
  refine mul_nonneg ?_ (Real.exp_pos _).le
  exact hsrc_nonneg ξ hξ.1 (t - a + ξ) ⟨by linarith [hξ.1], by linarith [hξ.2, ht.2]⟩

/-- Full-domain nonnegativity for continuous data with general inflow datum `g ≥ 0`, initial datum
`u₀ ≥ 0`, and source `src ≥ 0` on `[0, ∞) × [t₀, t_end]`, without requiring a sign condition on
`μ`. -/
theorem IsAgeStructuredSol.nonneg_of_continuousOn {u μ src : ℝ → ℝ → ℝ} {u₀ g : ℝ → ℝ}
    {t₀ t_end : ℝ} (hu : IsAgeStructuredSol u μ src u₀ g t₀ t_end)
    (hμ : ContinuousOn (Function.uncurry μ) (Set.Ici 0 ×ˢ Set.Icc t₀ t_end))
    (hsrc : ContinuousOn (Function.uncurry src) (Set.Ici 0 ×ˢ Set.Icc t₀ t_end))
    (hu₀ : ∀ a ≥ 0, 0 ≤ u₀ a) (hg : ∀ t ∈ Set.Icc t₀ t_end, 0 ≤ g t)
    (hsrc_nonneg : ∀ a ≥ 0, ∀ t ∈ Set.Icc t₀ t_end, 0 ≤ src a t) :
    ∀ a ≥ 0, ∀ t ∈ Set.Icc t₀ t_end, 0 ≤ u a t := by
  intro a ha t ht
  rcases le_or_gt (t - t₀) a with hta | hat
  · have h := hu.characteristic_nonneg_of_continuousOn hμ hsrc hu₀ hsrc_nonneg
      (a₀ := a - (t - t₀)) (τ := t - t₀)
      (sub_nonneg.mpr hta) (sub_nonneg.mpr ht.1) (by linarith [ht.2])
    simpa only [sub_add_cancel, add_sub_cancel] using h
  · exact hu.boundary_nonneg_of_continuousOn hμ hsrc hg hsrc_nonneg ha ht hat.le

/-- Full-domain nonnegativity for a zero-inflow classical solution with continuous data `μ`, `src`,
`u₀ ≥ 0`, and `src ≥ 0`, without requiring a sign condition on `μ`. -/
theorem IsZeroInflowAgeStructuredSol.nonneg_of_continuousOn {u μ src : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ}
    {t₀ t_end : ℝ} (hu : IsZeroInflowAgeStructuredSol u μ src u₀ t₀ t_end)
    (hμ : ContinuousOn (Function.uncurry μ) (Set.Ici 0 ×ˢ Set.Icc t₀ t_end))
    (hsrc : ContinuousOn (Function.uncurry src) (Set.Ici 0 ×ˢ Set.Icc t₀ t_end))
    (hu₀ : ∀ a ≥ 0, 0 ≤ u₀ a) (hsrc_nonneg : ∀ a ≥ 0, ∀ t ∈ Set.Icc t₀ t_end, 0 ≤ src a t) :
    ∀ a ≥ 0, ∀ t ∈ Set.Icc t₀ t_end, 0 ≤ u a t :=
  hu.isAgeStructuredSol.nonneg_of_continuousOn hμ hsrc hu₀ (fun _ _ ↦ le_rfl) hsrc_nonneg

/-- Survival-attenuation upper bound along cohort characteristics under nonnegative mortality
`μ ≥ 0`, nonnegative initial data `u₀ ≥ 0`, and nonnegative source `src ≥ 0`. -/
theorem IsAgeStructuredSol.le_initial_add_integral_of_mortality_nonneg {u μ src : ℝ → ℝ → ℝ}
    {u₀ g : ℝ → ℝ} {t₀ t_end a₀ τ : ℝ} (hu : IsAgeStructuredSol u μ src u₀ g t₀ t_end)
    (hμ : ContinuousOn (Function.uncurry μ) (Set.Ici 0 ×ˢ Set.Icc t₀ t_end))
    (hsrc : ContinuousOn (Function.uncurry src) (Set.Ici 0 ×ˢ Set.Icc t₀ t_end))
    (hu₀ : ∀ a ≥ 0, 0 ≤ u₀ a) (hμ_nonneg : ∀ a ≥ 0, ∀ t ∈ Set.Icc t₀ t_end, 0 ≤ μ a t)
    (hsrc_nonneg : ∀ a ≥ 0, ∀ t ∈ Set.Icc t₀ t_end, 0 ≤ src a t)
    (ha₀ : 0 ≤ a₀) (hτ : 0 ≤ τ) (ht : t₀ + τ ≤ t_end) :
    u (a₀ + τ) (t₀ + τ) ≤ u₀ a₀ + ∫ ξ in (0 : ℝ)..τ, src (a₀ + ξ) (t₀ + ξ) := by
  have ha_mem : ∀ s ∈ Set.Icc 0 τ, 0 ≤ a₀ + s := fun s hs ↦ add_nonneg ha₀ hs.1
  have ht_mem : ∀ s ∈ Set.Icc 0 τ, t₀ + s ∈ Set.Icc t₀ t_end :=
    fun s hs ↦ ⟨le_add_of_nonneg_right hs.1, by linarith [hs.2]⟩
  have hμ_c := continuousOn_along_characteristic hμ ha_mem ht_mem
  have hsrc_c := continuousOn_along_characteristic hsrc ha_mem ht_mem
  have hμInt : IntervalIntegrable (fun s ↦ μ (a₀ + s) (t₀ + s)) volume 0 τ :=
    hμ_c.intervalIntegrable_of_Icc hτ
  have hMτ_nonneg : 0 ≤ ∫ s in (0 : ℝ)..τ, μ (a₀ + s) (t₀ + s) :=
    intervalIntegral.integral_nonneg hτ fun s hs ↦
      hμ_nonneg (a₀ + s) (ha_mem s hs) (t₀ + s) (ht_mem s hs)
  have hexp_le_one : Real.exp (-∫ s in (0 : ℝ)..τ, μ (a₀ + s) (t₀ + s)) ≤ 1 := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (neg_nonpos.mpr hMτ_nonneg)
  have hint_le : ∀ ξ ∈ Set.Icc 0 τ,
      ∫ s in (0 : ℝ)..ξ, μ (a₀ + s) (t₀ + s) ≤ ∫ s in (0 : ℝ)..τ, μ (a₀ + s) (t₀ + s) := by
    intro ξ hξ
    have h0ξ := hμInt.mono_set (uIcc_subset_uIcc_left (by simpa only [uIcc_of_le hτ] using hξ))
    have hξτ := hμInt.mono_set (uIcc_subset_uIcc_right (by simpa only [uIcc_of_le hτ] using hξ))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals h0ξ hξτ
    have htail : 0 ≤ ∫ s in ξ..τ, μ (a₀ + s) (t₀ + s) :=
      intervalIntegral.integral_nonneg hξ.2 fun s hs ↦
        hμ_nonneg (a₀ + s) (ha_mem s ⟨hξ.1.trans hs.1, hs.2⟩) (t₀ + s)
          (ht_mem s ⟨hξ.1.trans hs.1, hs.2⟩)
    linarith
  have hM_cont : ContinuousOn (fun ξ ↦ ∫ s in (0 : ℝ)..ξ, μ (a₀ + s) (t₀ + s)) (Set.Icc 0 τ) := by
    simpa only [uIcc_of_le hτ] using
      (intervalIntegral.continuousOn_primitive_interval' hμInt left_mem_uIcc)
  have hsrc_int_le :
      ∫ ξ in (0 : ℝ)..τ,
        src (a₀ + ξ) (t₀ + ξ) * Real.exp (∫ s in (0 : ℝ)..ξ, μ (a₀ + s) (t₀ + s)) ≤
      (∫ ξ in (0 : ℝ)..τ, src (a₀ + ξ) (t₀ + ξ)) *
        Real.exp (∫ s in (0 : ℝ)..τ, μ (a₀ + s) (t₀ + s)) := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_mono_on hτ
      ((hsrc_c.mul (Real.continuous_exp.comp_continuousOn hM_cont)).intervalIntegrable_of_Icc hτ)
      ((hsrc_c.intervalIntegrable_of_Icc hτ).mul_const _) fun ξ hξ ↦ ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hint_le ξ hξ))
      (hsrc_nonneg (a₀ + ξ) (ha_mem ξ hξ) (t₀ + ξ) (ht_mem ξ hξ))
  rw [hu.cohort_eq_duhamel hμ hsrc ha₀ hτ ht, mul_add]
  have hterm1 : Real.exp (-∫ s in (0 : ℝ)..τ, μ (a₀ + s) (t₀ + s)) * u₀ a₀ ≤ u₀ a₀ :=
    mul_le_of_le_one_left (hu₀ a₀ ha₀) hexp_le_one
  have hterm2 := mul_le_mul_of_nonneg_left hsrc_int_le
    (Real.exp_pos (-∫ s in (0 : ℝ)..τ, μ (a₀ + s) (t₀ + s))).le
  rw [mul_left_comm _ _ (Real.exp (∫ s in (0 : ℝ)..τ, μ (a₀ + s) (t₀ + s))),
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hterm2
  exact add_le_add hterm1 hterm2

/-- Strict positivity along a cohort characteristic when `u₀ a₀ > 0` and `src ≥ 0`. -/
theorem IsAgeStructuredSol.characteristic_pos_of_initial_pos {u μ src : ℝ → ℝ → ℝ}
    {u₀ g : ℝ → ℝ} {t₀ t_end a₀ τ : ℝ} (hu : IsAgeStructuredSol u μ src u₀ g t₀ t_end)
    (hμ : ContinuousOn (Function.uncurry μ) (Set.Ici 0 ×ˢ Set.Icc t₀ t_end))
    (hsrc : ContinuousOn (Function.uncurry src) (Set.Ici 0 ×ˢ Set.Icc t₀ t_end))
    (hu₀ : 0 < u₀ a₀) (hsrc_nonneg : ∀ a ≥ 0, ∀ t ∈ Set.Icc t₀ t_end, 0 ≤ src a t)
    (ha₀ : 0 ≤ a₀) (hτ : 0 ≤ τ) (ht : t₀ + τ ≤ t_end) :
    0 < u (a₀ + τ) (t₀ + τ) := by
  rw [hu.cohort_eq_duhamel hμ hsrc ha₀ hτ ht]
  refine mul_pos (Real.exp_pos _) (add_pos_of_pos_of_nonneg hu₀ ?_)
  refine intervalIntegral.integral_nonneg hτ fun ξ hξ ↦ ?_
  refine mul_nonneg ?_ (Real.exp_pos _).le
  exact hsrc_nonneg (a₀ + ξ) (add_nonneg ha₀ hξ.1) (t₀ + ξ) ⟨by linarith [hξ.1], by linarith [hξ.2]⟩

end PositivityAndBounds

/-! ### 5. Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

/-- Smooth, non-constant, strictly positive demographic population density
`u(a, t) = (1 - exp (-a)) * exp (-t / 20)`. -/
def demoPop (a t : ℝ) : ℝ := (1 - Real.exp (-a)) * Real.exp (-t / 20)

/-- Definitional unfolding of `demoPop`. -/
theorem demoPop_def : demoPop = fun a t ↦ (1 - Real.exp (-a)) * Real.exp (-t / 20) := rfl

@[simp, grind =]
theorem demoPop_apply (a t : ℝ) : demoPop a t = (1 - Real.exp (-a)) * Real.exp (-t / 20) := rfl

/-- Strictly positive age-dependent mortality rate `(1 + a) / 20`. -/
def demoMortality (a _t : ℝ) : ℝ := (1 + a) / 20

/-- Definitional unfolding of `demoMortality`. -/
theorem demoMortality_def : demoMortality = fun a _t ↦ (1 + a) / 20 := rfl

@[simp, grind =]
theorem demoMortality_apply (a t : ℝ) : demoMortality a t = (1 + a) / 20 := rfl

/-- Strictly positive diagnosis source term balancing `demoPop` and `demoMortality`. -/
def demoDiagnoses (a t : ℝ) : ℝ :=
  (Real.exp (-a) + a / 20 * (1 - Real.exp (-a))) * Real.exp (-t / 20)

/-- Definitional unfolding of `demoDiagnoses`. -/
theorem demoDiagnoses_def :
    demoDiagnoses = fun a t ↦
      (Real.exp (-a) + a / 20 * (1 - Real.exp (-a))) * Real.exp (-t / 20) := rfl

@[simp, grind =]
theorem demoDiagnoses_apply (a t : ℝ) :
    demoDiagnoses a t =
      (Real.exp (-a) + a / 20 * (1 - Real.exp (-a))) * Real.exp (-t / 20) := rfl

/-- Initial age profile `1 - exp (-a)` of the demographic witness. -/
def demoInit (a : ℝ) : ℝ := 1 - Real.exp (-a)

/-- Definitional unfolding of `demoInit`. -/
theorem demoInit_def : demoInit = fun a ↦ 1 - Real.exp (-a) := rfl

@[simp, grind =]
theorem demoInit_apply (a : ℝ) : demoInit a = 1 - Real.exp (-a) := rfl

/-- Continuity of `Function.uncurry demoMortality` on `ℝ × ℝ`. -/
theorem continuous_uncurry_demoMortality : Continuous (Function.uncurry demoMortality) := by
  rw [Function.uncurry_def]; simp only [demoMortality_apply]; fun_prop

/-- Continuity of `Function.uncurry demoDiagnoses` on `ℝ × ℝ`. -/
theorem continuous_uncurry_demoDiagnoses : Continuous (Function.uncurry demoDiagnoses) := by
  rw [Function.uncurry_def]; simp only [demoDiagnoses_apply]; fun_prop

/-- The demographic witness `(demoPop, demoMortality, demoDiagnoses, demoInit)` is a zero-inflow
classical solution on `[0, T]` for every `T : ℝ`. -/
theorem isZeroInflowAgeStructuredSol_demoPop (T : ℝ) :
    IsZeroInflowAgeStructuredSol demoPop demoMortality demoDiagnoses demoInit 0 T := by
  refine ⟨fun a _ t _ ↦ ?_, fun a _ t _ ↦ ?_, fun a _ ↦ ?_, fun t _ ↦ ?_⟩
  · exact (by fun_prop : DifferentiableAt ℝ
      (fun p : ℝ × ℝ ↦ (1 - Real.exp (-p.1)) * Real.exp (-p.2 / 20)) (a, t))
  · have ht : HasDerivAt (demoPop a)
        ((1 - Real.exp (-a)) * (Real.exp (-t / 20) * (-1 / 20))) t := by
      have hlin : HasDerivAt (fun s ↦ -s / 20) (-1 / 20) t := by
        simpa [neg_div] using ((hasDerivAt_id t).neg.div_const (20 : ℝ))
      exact ((hasDerivAt_const t (1 - Real.exp (-a))).mul hlin.exp).congr_deriv (by ring)
    have ha : HasDerivAt (fun a' ↦ demoPop a' t) (Real.exp (-a) * Real.exp (-t / 20)) a := by
      have hsub : HasDerivAt (fun a' ↦ 1 - Real.exp (-a')) (-(Real.exp (-a) * (-1))) a :=
        ((hasDerivAt_const a 1).sub (hasDerivAt_neg a).exp).congr_deriv (by ring)
      exact (hsub.mul (hasDerivAt_const a (Real.exp (-t / 20)))).congr_deriv (by ring)
    rw [ht.deriv, ha.deriv]
    simp only [demoPop_apply, demoMortality_apply, demoDiagnoses_apply]; ring
  · simp [demoPop_apply, demoInit_apply]
  · simp [demoPop_apply]

/-- Strict positivity of `demoMortality` for all `a ≥ 0` and all `t : ℝ`. -/
theorem demoMortality_pos : ∀ a ≥ 0, ∀ t, 0 < demoMortality a t := by
  intro a ha t; rw [demoMortality_apply]; linarith

/-- Strict positivity of `demoDiagnoses` for all `a ≥ 0` and all `t : ℝ`. -/
theorem demoDiagnoses_pos : ∀ a ≥ 0, ∀ t, 0 < demoDiagnoses a t := by
  intro a ha t; rw [demoDiagnoses_apply]
  have hterm : 0 ≤ a / 20 * (1 - Real.exp (-a)) :=
    mul_nonneg (div_nonneg ha (by norm_num))
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)))
  exact mul_pos (add_pos_of_pos_of_nonneg (Real.exp_pos (-a)) hterm) (Real.exp_pos _)

/-- Strict positivity of `demoInit` for all `a > 0`. -/
theorem demoInit_pos : ∀ a > 0, 0 < demoInit a := by
  intro a ha; rw [demoInit_apply]
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))

/-- Strict positivity of `demoPop` for all `a > 0` and all `t : ℝ`. -/
theorem demoPop_pos : ∀ a > 0, ∀ t, 0 < demoPop a t := by
  intro a ha t; rw [demoPop_apply]
  exact mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))) (Real.exp_pos _)

end NonVacuityWitness

end Papers.arxiv_2503_16297
