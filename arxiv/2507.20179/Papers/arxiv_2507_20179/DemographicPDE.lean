module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Giulia Bertaglia, Elisa Iacomini, and
Alex Viguerie, "Ensemble-Based Estimation of Alzheimer's Disease Incidence from Dynamic
Population Reconstructions", arXiv:2507.20179 (v1), https://arxiv.org/abs/2507.20179v1.
Original paper copyright (c) 2025 Giulia Bertaglia, Elisa Iacomini, and Alex Viguerie,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2507_20179.DemographicModel
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Classical Well-Posedness of the McKendrick–von Foerster Demographic PDE

This module establishes classical uniqueness and $C^1$ existence for the age-structured
McKendrick–von Foerster demographic initial-boundary value problem on $\{a > 0,\, t > t_0\}$:
$$\frac{\partial u}{\partial t} + \frac{\partial u}{\partial a} = -\mu(a, t)\,u(a, t) + \xi(a, t),
  \qquad u(0, t) = \alpha(t), \qquad u(a, t_0) = u_0(a),$$
connecting classical solutions (`IsDemographicPDESol`) to the two-cohort method-of-characteristics
solution `demographicSol`, and instantiating the PDE on a concrete non-constant smooth strictly
positive benchmark model (`sampleDemographicSol`).

## Main declarations

* `Papers.arxiv_2507_20179.IsDemographicPDESol`,
  `Papers.arxiv_2507_20179.hasDerivAt_characteristic_of_isDemographicPDESol`: classical PDE
  solution predicate and characteristic directional derivative.
* `Papers.arxiv_2507_20179.eq_demographicSol_of_isDemographicPDESol_of_sub_lt`,
  `Papers.arxiv_2507_20179.eq_demographicSol_of_isDemographicPDESol_of_lt_sub`,
  `Papers.arxiv_2507_20179.eq_at_corner_of_isDemographicPDESol`,
  `Papers.arxiv_2507_20179.eq_demographicSol_of_isDemographicPDESol`,
  `Papers.arxiv_2507_20179.eq_of_isDemographicPDESol`: cohort-wise and global uniqueness of
  classical solutions.
* `Papers.arxiv_2507_20179.contDiff_uncurry_charPropagate`,
  `Papers.arxiv_2507_20179.isDemographicPDESol_demographicSol`,
  `Papers.arxiv_2507_20179.isDemographicPDESol_sampleDemographicSol`: $C^1$ existence under
  corner compatibility at $(0, t_0)$ and concrete non-constant smooth witness.

## Source correspondence

* `templateArxiv.tex` (`arXiv:2507.20179v1`), Section 2
  (`\label{sec:model}`, lines 119–132) and Eq. (1) (`\label{demographicModel}`, lines 126–131).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_20179

open MeasureTheory Set intervalIntegral
open scoped Topology

section ClassicalPDE

/-- Classical solution predicate for the McKendrick–von Foerster age-structured demographic PDE
with mortality hazard `μ`, immigration source `ξ`, birth boundary inflow `α`, and initial age
profile `u₀` at time `t₀`. Joint differentiability of `Function.uncurry u` on `{a > 0, t > t₀}` is
required explicitly so partial derivatives are genuine rather than totalized defaults. -/
def IsDemographicPDESol (t₀ : ℝ) (μ ξ : ℝ → ℝ → ℝ) (α u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ a t, 0 < a → t₀ < t → DifferentiableAt ℝ (Function.uncurry u) (a, t)) ∧
  (∀ a t, 0 < a → t₀ < t →
    deriv (fun τ ↦ u a τ) t + deriv (fun α' ↦ u α' t) a = -μ a t * u a t + ξ a t) ∧
  (∀ t, t₀ < t → u 0 t = α t) ∧
  (∀ a, 0 < a → u a t₀ = u₀ a)

/-- Unfolded definition of `IsDemographicPDESol`. -/
theorem isDemographicPDESol_def (t₀ : ℝ) (μ ξ : ℝ → ℝ → ℝ) (α u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsDemographicPDESol t₀ μ ξ α u₀ u =
      ((∀ a t, 0 < a → t₀ < t → DifferentiableAt ℝ (Function.uncurry u) (a, t)) ∧
        (∀ a t, 0 < a → t₀ < t →
          deriv (fun τ ↦ u a τ) t + deriv (fun α' ↦ u α' t) a = -μ a t * u a t + ξ a t) ∧
        (∀ t, t₀ < t → u 0 t = α t) ∧
        (∀ a, 0 < a → u a t₀ = u₀ a)) := rfl

@[simp, grind =]
theorem isDemographicPDESol_iff {t₀ : ℝ} {μ ξ : ℝ → ℝ → ℝ} {α u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsDemographicPDESol t₀ μ ξ α u₀ u ↔
      (∀ a t, 0 < a → t₀ < t → DifferentiableAt ℝ (Function.uncurry u) (a, t)) ∧
        (∀ a t, 0 < a → t₀ < t →
          deriv (fun τ ↦ u a τ) t + deriv (fun α' ↦ u α' t) a = -μ a t * u a t + ξ a t) ∧
        (∀ t, t₀ < t → u 0 t = α t) ∧
        (∀ a, 0 < a → u a t₀ = u₀ a) := Iff.rfl

private lemma hasDerivAt_diag_eq_add_partials {u : ℝ → ℝ → ℝ} {a t : ℝ}
    (hDiff : DifferentiableAt ℝ (Function.uncurry u) (a, t)) :
    HasDerivAt (fun s ↦ u (a + s) (t + s))
      (deriv (fun τ ↦ u a τ) t + deriv (fun α' ↦ u α' t) a) 0 := by
  let L := fderiv ℝ (Function.uncurry u) (a, t)
  have hF : HasFDerivAt (Function.uncurry u) L (a, t) := hDiff.hasFDerivAt
  have hPartT : HasDerivAt (fun τ ↦ u a τ) (L (0, 1)) t := by
    change HasDerivAt (Function.uncurry u ∘ fun τ ↦ (a, τ)) (L (0, 1)) t
    exact hF.comp_hasDerivAt t (HasDerivAt.prodMk (hasDerivAt_const t a) (hasDerivAt_id' t))
  have hPartA : HasDerivAt (fun α' ↦ u α' t) (L (1, 0)) a := by
    change HasDerivAt (Function.uncurry u ∘ fun α' ↦ (α', t)) (L (1, 0)) a
    exact hF.comp_hasDerivAt a (HasDerivAt.prodMk (hasDerivAt_id' a) (hasDerivAt_const a t))
  have hCurve : HasDerivAt (fun s : ℝ ↦ (a + s, t + s)) (1, 1) 0 :=
    HasDerivAt.prodMk ((hasDerivAt_id' (0 : ℝ)).const_add a) ((hasDerivAt_id' (0 : ℝ)).const_add t)
  have hDiag : HasDerivAt (fun s ↦ u (a + s) (t + s)) (L (1, 1)) 0 := by
    change HasDerivAt (Function.uncurry u ∘ fun s ↦ (a + s, t + s)) (L (1, 1)) 0
    exact hF.comp_hasDerivAt_of_eq 0 hCurve (by simp)
  refine hDiag.congr_deriv ?_
  rw [hPartT.deriv, hPartA.deriv, ← L.map_add]
  congr 1; ext <;> simp

/-- **Characteristic chain rule for classical demographic PDE solutions.** Every solution `u` of
`IsDemographicPDESol` satisfies `(d/ds)_{s=0} u(a + s, t + s) = -μ(a, t) u(a, t) + ξ(a, t)` on
the open quadrant `{a > 0, t > t₀}`. -/
theorem hasDerivAt_characteristic_of_isDemographicPDESol {t₀ : ℝ} {μ ξ : ℝ → ℝ → ℝ}
    {α u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hpde : IsDemographicPDESol t₀ μ ξ α u₀ u)
    {a t : ℝ} (ha : 0 < a) (ht : t₀ < t) :
    HasDerivAt (fun s ↦ u (a + s) (t + s)) (-μ a t * u a t + ξ a t) 0 :=
  (hasDerivAt_diag_eq_add_partials (hpde.1 a t ha ht)).congr_deriv (hpde.2.1 a t ha ht)

private lemma hasDerivAt_ray_of_isDemographicPDESol {t₀ : ℝ} {μ ξ : ℝ → ℝ → ℝ}
    {α u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hpde : IsDemographicPDESol t₀ μ ξ α u₀ u)
    {a₀ t₁ r : ℝ} (ha : 0 < a₀ + r) (ht : t₀ < t₁ + r) :
    HasDerivAt (fun σ ↦ u (a₀ + σ) (t₁ + σ))
      (-μ (a₀ + r) (t₁ + r) * u (a₀ + r) (t₁ + r) + ξ (a₀ + r) (t₁ + r)) r := by
  have hcomp := (hasDerivAt_characteristic_of_isDemographicPDESol hpde ha ht).comp_of_eq r
    ((hasDerivAt_id' r).sub_const r) (sub_self r).symm
  have hfun : (fun σ ↦ u (a₀ + σ) (t₁ + σ)) =
      (fun s ↦ u (a₀ + r + s) (t₁ + r + s)) ∘ fun σ ↦ σ - r := by
    ext σ; dsimp only [Function.comp_apply]; congr 1 <;> ring
  rw [hfun]; simpa only [mul_one] using hcomp

private lemma eq_charPropagate_of_ray_ode {μ ξ : ℝ → ℝ → ℝ}
    (hμ : Continuous (Function.uncurry μ)) (hξ : Continuous (Function.uncurry ξ))
    {y : ℝ → ℝ} {a₀ t₁ S : ℝ} (hS : 0 ≤ S) (hyCont : ContinuousOn y (Icc 0 S))
    (hyODE : ∀ r ∈ Ioo 0 S,
      HasDerivAt y (-μ (a₀ + r) (t₁ + r) * y r + ξ (a₀ + r) (t₁ + r)) r) :
    y S = charPropagate μ ξ (y 0) a₀ t₁ S := by
  rcases eq_or_lt_of_le hS with rfl | hSpos
  · simp
  · have hμRay : Continuous (fun r ↦ μ (a₀ + r) (t₁ + r)) := by fun_prop
    have hξRay : Continuous (fun r ↦ ξ (a₀ + r) (t₁ + r)) := by fun_prop
    let z : ℝ → ℝ := charPropagate μ ξ (y 0) a₀ t₁
    have hzDeriv := hasDerivAt_charPropagate (y 0) hμRay hξRay
    have hzCont : Continuous z :=
      (show Differentiable ℝ z from fun r ↦ (hzDeriv r).differentiableAt).continuous
    have hCumCont : Continuous (charCumHazard μ a₀ t₁) :=
      (show Differentiable ℝ (charCumHazard μ a₀ t₁) from
        fun r ↦ (hasDerivAt_charCumHazard hμRay r).differentiableAt).continuous
    let w : ℝ → ℝ := fun r ↦ Real.exp (charCumHazard μ a₀ t₁ r) * (y r - z r)
    have hwCont : ContinuousOn w (Icc 0 S) :=
      ((Real.continuous_exp.comp hCumCont).continuousOn).mul (hyCont.sub hzCont.continuousOn)
    have hwDeriv : ∀ r ∈ Ioo 0 S, HasDerivAt w 0 r := by
      intro r hr
      have h1 := (hasDerivAt_charCumHazard hμRay r).exp
      have h2 : HasDerivAt (fun σ ↦ y σ - z σ)
          ((-μ (a₀ + r) (t₁ + r) * y r + ξ (a₀ + r) (t₁ + r)) -
            (-μ (a₀ + r) (t₁ + r) * z r + ξ (a₀ + r) (t₁ + r))) r :=
        (hyODE r hr).sub (hzDeriv r)
      exact (h1.mul h2).congr_deriv (by ring)
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope w (fun _ ↦ 0) hSpos hwCont hwDeriv
    have hslope : w S - w 0 = 0 :=
      (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hSpos.ne')
    have hw0 : w 0 = 0 := by simp [w, z]
    have hwS : w S = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hwS).resolve_left (Real.exp_pos _).ne')

/-- **Initial-cohort classical uniqueness (`t - t₀ < a`).** Without any compatibility or boundary
continuity assumption at `(0, t₀)`, every continuous solution of `IsDemographicPDESol` coincides
with `demographicSol` throughout `{t ≥ t₀, t - t₀ < a}`. -/
theorem eq_demographicSol_of_isDemographicPDESol_of_sub_lt {t₀ : ℝ} {μ ξ : ℝ → ℝ → ℝ}
    {α u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hpde : IsDemographicPDESol t₀ μ ξ α u₀ u)
    (hu : Continuous (Function.uncurry u)) (hμ : Continuous (Function.uncurry μ))
    (hξ : Continuous (Function.uncurry ξ)) {a t : ℝ} (ht : t₀ ≤ t) (hsub : t - t₀ < a) :
    u a t = demographicSol t₀ μ ξ α u₀ a t := by
  let a₀ := a - (t - t₀)
  let S := t - t₀
  let y : ℝ → ℝ := fun r ↦ u (a₀ + r) (t₀ + r)
  have hyCont : Continuous y := by
    change Continuous (Function.uncurry u ∘ fun r ↦ (a₀ + r, t₀ + r)); fun_prop
  have hyEq := eq_charPropagate_of_ray_ode hμ hξ (sub_nonneg.mpr ht) hyCont.continuousOn fun r hr ↦
    hasDerivAt_ray_of_isDemographicPDESol hpde (by linarith [hr.1]) (by linarith [hr.1])
  have hy0 : y 0 = u₀ a₀ := by simpa only [y, add_zero] using hpde.2.2.2 a₀ (sub_pos.mpr hsub)
  have hyS : y S = u a t := by dsimp only [y, a₀, S]; congr 1 <;> ring
  rw [← hyS, hyEq, hy0, demographicSol_of_sub_le μ ξ α u₀ hsub.le]

/-- **Birth-cohort classical uniqueness (`0 ≤ a < t - t₀`).** Without any compatibility or boundary
continuity assumption at `(0, t₀)`, every continuous solution of `IsDemographicPDESol` coincides
with `demographicSol` throughout `{0 ≤ a, a < t - t₀}`. -/
theorem eq_demographicSol_of_isDemographicPDESol_of_lt_sub {t₀ : ℝ} {μ ξ : ℝ → ℝ → ℝ}
    {α u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hpde : IsDemographicPDESol t₀ μ ξ α u₀ u)
    (hu : Continuous (Function.uncurry u)) (hμ : Continuous (Function.uncurry μ))
    (hξ : Continuous (Function.uncurry ξ)) {a t : ℝ} (ha : 0 ≤ a) (hlt : a < t - t₀) :
    u a t = demographicSol t₀ μ ξ α u₀ a t := by
  let t₁ := t - a
  let y : ℝ → ℝ := fun r ↦ u (0 + r) (t₁ + r)
  have hyCont : Continuous y := by
    change Continuous (Function.uncurry u ∘ fun r ↦ (0 + r, t₁ + r)); fun_prop
  have hyEq := eq_charPropagate_of_ray_ode hμ hξ ha hyCont.continuousOn fun r hr ↦
    hasDerivAt_ray_of_isDemographicPDESol hpde (by linarith [hr.1]) (by linarith [hr.1])
  have hy0 : y 0 = α t₁ := by simpa only [y, add_zero] using hpde.2.2.1 t₁ (by linarith)
  have hyS : y a = u a t := by simp only [y, t₁, zero_add, sub_add_cancel]
  rw [← hyS, hyEq, hy0, demographicSol_of_lt_sub μ ξ α u₀ hlt]

/-- Necessity of zeroth-order corner compatibility `u₀ 0 = α t₀` for any continuous classical
solution when `u₀` is continuous at `0` and `α` is continuous at `t₀`. -/
theorem eq_at_corner_of_isDemographicPDESol {t₀ : ℝ} {μ ξ : ℝ → ℝ → ℝ} {α u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hpde : IsDemographicPDESol t₀ μ ξ α u₀ u)
    (hu : Continuous (Function.uncurry u)) (hu₀ : ContinuousAt u₀ 0) (hα : ContinuousAt α t₀) :
    u₀ 0 = α t₀ := by
  have huA : Continuous (fun a ↦ u a t₀) := by
    change Continuous (Function.uncurry u ∘ fun a ↦ (a, t₀)); fun_prop
  have huT : Continuous (fun t ↦ u 0 t) := by
    change Continuous (Function.uncurry u ∘ fun t ↦ (0, t)); fun_prop
  have h1 : u 0 t₀ = u₀ 0 := tendsto_nhds_unique
    (huA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((hu₀.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (Filter.eventually_of_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
        fun a ha ↦ (hpde.2.2.2 a ha).symm))
  have h2 : u 0 t₀ = α t₀ := tendsto_nhds_unique
    (huT.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((hα.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (Filter.eventually_of_mem (self_mem_nhdsWithin (s := Ioi t₀))
        fun t ht ↦ (hpde.2.2.1 t ht).symm))
  exact h1.symm.trans h2

/-- **Global uniqueness of classical solutions.** Every continuous solution `u` of
`IsDemographicPDESol` under continuous `μ`, continuous `ξ`, and `ContinuousAt u₀ 0` equals
`demographicSol t₀ μ ξ α u₀` on the entire closed quadrant `{a ≥ 0, t ≥ t₀}`. -/
theorem eq_demographicSol_of_isDemographicPDESol {t₀ : ℝ} {μ ξ : ℝ → ℝ → ℝ} {α u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hpde : IsDemographicPDESol t₀ μ ξ α u₀ u)
    (hu : Continuous (Function.uncurry u)) (hμ : Continuous (Function.uncurry μ))
    (hξ : Continuous (Function.uncurry ξ)) (hu₀ : ContinuousAt u₀ 0)
    {a t : ℝ} (ha : 0 ≤ a) (ht : t₀ ≤ t) :
    u a t = demographicSol t₀ μ ξ α u₀ a t := by
  rcases lt_trichotomy (t - t₀) a with hlt | heq | hgt
  · exact eq_demographicSol_of_isDemographicPDESol_of_sub_lt hpde hu hμ hξ ht hlt
  · have huA : Continuous (fun x ↦ u x t₀) := by
      change Continuous (Function.uncurry u ∘ fun x ↦ (x, t₀)); fun_prop
    have hCorner : u 0 t₀ = u₀ 0 := tendsto_nhds_unique
      (huA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hu₀.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (Filter.eventually_of_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
          fun x hx ↦ (hpde.2.2.2 x hx).symm))
    let y : ℝ → ℝ := fun r ↦ u (0 + r) (t₀ + r)
    have hyCont : Continuous y := by
      change Continuous (Function.uncurry u ∘ fun r ↦ (0 + r, t₀ + r)); fun_prop
    have hyEq := eq_charPropagate_of_ray_ode hμ hξ ha hyCont.continuousOn fun r hr ↦
      hasDerivAt_ray_of_isDemographicPDESol hpde (by linarith [hr.1]) (by linarith [hr.1])
    have htEq : t = t₀ + a := by linarith
    have hyS : y a = u a t := by simp only [y, zero_add, htEq]
    have hy0 : y 0 = u₀ 0 := by simpa only [y, add_zero] using hCorner
    rw [← hyS, hyEq, hy0, demographicSol_of_sub_le μ ξ α u₀ heq.le,
      show a - (t - t₀) = 0 by linarith, heq]
  · exact eq_demographicSol_of_isDemographicPDESol_of_lt_sub hpde hu hμ hξ ha hgt

/-- Any two continuous classical solutions of the same demographic boundary-initial value problem
coincide everywhere on `{a ≥ 0, t ≥ t₀}`. -/
theorem eq_of_isDemographicPDESol {t₀ : ℝ} {μ ξ : ℝ → ℝ → ℝ} {α u₀ : ℝ → ℝ}
    {u₁ u₂ : ℝ → ℝ → ℝ} (hpde₁ : IsDemographicPDESol t₀ μ ξ α u₀ u₁)
    (hpde₂ : IsDemographicPDESol t₀ μ ξ α u₀ u₂)
    (hu₁ : Continuous (Function.uncurry u₁)) (hu₂ : Continuous (Function.uncurry u₂))
    (hμ : Continuous (Function.uncurry μ)) (hξ : Continuous (Function.uncurry ξ))
    {a t : ℝ} (ha : 0 ≤ a) (ht : t₀ ≤ t) :
    u₁ a t = u₂ a t := by
  rcases lt_trichotomy (t - t₀) a with hlt | heq | hgt
  · rw [eq_demographicSol_of_isDemographicPDESol_of_sub_lt hpde₁ hu₁ hμ hξ ht hlt,
      eq_demographicSol_of_isDemographicPDESol_of_sub_lt hpde₂ hu₂ hμ hξ ht hlt]
  · have hu₁A : Continuous (fun x ↦ u₁ x t₀) := by
      change Continuous (Function.uncurry u₁ ∘ fun x ↦ (x, t₀)); fun_prop
    have hu₂A : Continuous (fun x ↦ u₂ x t₀) := by
      change Continuous (Function.uncurry u₂ ∘ fun x ↦ (x, t₀)); fun_prop
    have h0 : u₁ 0 t₀ = u₂ 0 t₀ := tendsto_nhds_unique
      (hu₁A.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hu₂A.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (Filter.eventually_of_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) fun x hx ↦
          (hpde₂.2.2.2 x hx).trans (hpde₁.2.2.2 x hx).symm))
    let y₁ : ℝ → ℝ := fun r ↦ u₁ (0 + r) (t₀ + r)
    let y₂ : ℝ → ℝ := fun r ↦ u₂ (0 + r) (t₀ + r)
    have hy₁Cont : Continuous y₁ := by
      change Continuous (Function.uncurry u₁ ∘ fun r ↦ (0 + r, t₀ + r)); fun_prop
    have hy₂Cont : Continuous y₂ := by
      change Continuous (Function.uncurry u₂ ∘ fun r ↦ (0 + r, t₀ + r)); fun_prop
    have hy₁Eq := eq_charPropagate_of_ray_ode hμ hξ ha hy₁Cont.continuousOn fun r hr ↦
      hasDerivAt_ray_of_isDemographicPDESol hpde₁ (by linarith [hr.1]) (by linarith [hr.1])
    have hy₂Eq := eq_charPropagate_of_ray_ode hμ hξ ha hy₂Cont.continuousOn fun r hr ↦
      hasDerivAt_ray_of_isDemographicPDESol hpde₂ (by linarith [hr.1]) (by linarith [hr.1])
    have htEq : t = t₀ + a := by linarith
    calc
      u₁ a t = y₁ a := by simp only [y₁, zero_add, htEq]
      _ = charPropagate μ ξ (y₁ 0) 0 t₀ a := hy₁Eq
      _ = charPropagate μ ξ (y₂ 0) 0 t₀ a := by simp only [y₁, y₂, add_zero, h0]
      _ = y₂ a := hy₂Eq.symm
      _ = u₂ a t := by simp only [y₂, zero_add, htEq]
  · rw [eq_demographicSol_of_isDemographicPDESol_of_lt_sub hpde₁ hu₁ hμ hξ ha hgt,
      eq_demographicSol_of_isDemographicPDESol_of_lt_sub hpde₂ hu₂ hμ hξ ha hgt]

private lemma contDiff_one_parametric_zero_to_var {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {g : H × ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (fun p : H × ℝ ↦ ∫ τ in (0 : ℝ)..p.2, g (p.1, τ)) := by
  have heq : (fun p : H × ℝ ↦ ∫ τ in (0 : ℝ)..p.2, g (p.1, τ)) =
      fun p : H × ℝ ↦ p.2 * ∫ θ in (0 : ℝ)..1, g (p.1, p.2 * θ) := by
    ext p; exact integral_zero_to_eq_mul_unit (fun τ ↦ g (p.1, τ)) p.2
  rw [heq]
  have hSub : ContDiff ℝ (1 : ℕ∞) (fun q : (H × ℝ) × ℝ ↦ g (q.1.1, q.1.2 * q.2)) := by
    change ContDiff ℝ 1 (fun q : (H × ℝ) × ℝ ↦ g (q.1.1, q.1.2 * q.2))
    exact hg.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.mul contDiff_snd))
  exact contDiff_snd.mul (hSub.parametric_intervalIntegral (μ := volume) (a := 0) (b := 1))

/-- Joint $C^1$ regularity of `charPropagate` on `ℝ × ℝ × ℝ × ℝ` when `μ` and `ξ` are $C^1$. -/
theorem contDiff_uncurry_charPropagate {μ ξ : ℝ → ℝ → ℝ}
    (hμ : ContDiff ℝ 1 (Function.uncurry μ)) (hξ : ContDiff ℝ 1 (Function.uncurry ξ)) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ × ℝ ↦ charPropagate μ ξ p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hCum : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ charCumHazard μ q.1.1 q.1.2 q.2) :=
    contDiff_one_parametric_zero_to_var
      (hμ.comp ((contDiff_fst.fst.add contDiff_snd).prodMk (contDiff_fst.snd.add contDiff_snd)))
  have hSrc : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦
      ∫ r in (0 : ℝ)..q.2, ξ (q.1.1 + r) (q.1.2 + r) *
        Real.exp (charCumHazard μ q.1.1 q.1.2 r)) :=
    contDiff_one_parametric_zero_to_var
      ((hξ.comp ((contDiff_fst.fst.add contDiff_snd).prodMk
        (contDiff_fst.snd.add contDiff_snd))).mul (Real.contDiff_exp.comp hCum))
  have hProj : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ × ℝ ↦ ((p.2.1, p.2.2.1), p.2.2.2)) :=
    (contDiff_snd.fst.prodMk contDiff_snd.snd.fst).prodMk contDiff_snd.snd.snd
  exact (Real.contDiff_exp.comp (hCum.comp hProj).neg).mul (contDiff_fst.add (hSrc.comp hProj))

private noncomputable def initBranch (t₀ : ℝ) (μ ξ : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) (a t : ℝ) : ℝ :=
  charPropagate μ ξ (u₀ (a - (t - t₀))) (a - (t - t₀)) t₀ (t - t₀)

private noncomputable def birthBranch (μ ξ : ℝ → ℝ → ℝ) (α : ℝ → ℝ) (a t : ℝ) : ℝ :=
  charPropagate μ ξ (α (t - a)) 0 (t - a) a

private lemma contDiff_initBranch {t₀ : ℝ} {μ ξ : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ}
    (hμ : ContDiff ℝ 1 (Function.uncurry μ)) (hξ : ContDiff ℝ 1 (Function.uncurry ξ))
    (hu₀ : ContDiff ℝ 1 u₀) :
    ContDiff ℝ 1 (Function.uncurry (initBranch t₀ μ ξ u₀)) :=
  (contDiff_uncurry_charPropagate hμ hξ).comp
    ((hu₀.comp (contDiff_fst.sub (contDiff_snd.sub contDiff_const))).prodMk
      ((contDiff_fst.sub (contDiff_snd.sub contDiff_const)).prodMk
        (contDiff_const.prodMk (contDiff_snd.sub contDiff_const))))

private lemma contDiff_birthBranch {μ ξ : ℝ → ℝ → ℝ} {α : ℝ → ℝ}
    (hμ : ContDiff ℝ 1 (Function.uncurry μ)) (hξ : ContDiff ℝ 1 (Function.uncurry ξ))
    (hα : ContDiff ℝ 1 α) :
    ContDiff ℝ 1 (Function.uncurry (birthBranch μ ξ α)) :=
  (contDiff_uncurry_charPropagate hμ hξ).comp
    ((hα.comp (contDiff_snd.sub contDiff_fst)).prodMk
      (contDiff_const.prodMk ((contDiff_snd.sub contDiff_fst).prodMk contDiff_fst)))

private lemma pde_initBranch {t₀ : ℝ} {μ ξ : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ}
    (hμ : ContDiff ℝ 1 (Function.uncurry μ)) (hξ : ContDiff ℝ 1 (Function.uncurry ξ))
    (hu₀ : ContDiff ℝ 1 u₀) (a t : ℝ) :
    deriv (fun τ ↦ initBranch t₀ μ ξ u₀ a τ) t +
        deriv (fun α' ↦ initBranch t₀ μ ξ u₀ α' t) a =
      -μ a t * initBranch t₀ μ ξ u₀ a t + ξ a t := by
  have hDiff : DifferentiableAt ℝ (Function.uncurry (initBranch t₀ μ ξ u₀)) (a, t) :=
    ((contDiff_initBranch hμ hξ hu₀).differentiable one_ne_zero).differentiableAt
  have hDiag := hasDerivAt_diag_eq_add_partials hDiff
  have hμCont := hμ.continuous
  have hξCont := hξ.continuous
  have hμRay : Continuous (fun s ↦ μ (a - (t - t₀) + s) (t₀ + s)) := by fun_prop
  have hξRay : Continuous (fun s ↦ ξ (a - (t - t₀) + s) (t₀ + s)) := by fun_prop
  have hChar := (hasDerivAt_charPropagate (u₀ (a - (t - t₀))) hμRay hξRay (t - t₀)).comp_of_eq
    (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_add (t - t₀)) (add_zero (t - t₀)).symm
  have hEqFun : (fun s ↦ initBranch t₀ μ ξ u₀ (a + s) (t + s)) =
      charPropagate μ ξ (u₀ (a - (t - t₀))) (a - (t - t₀)) t₀ ∘ fun s ↦ t - t₀ + s := by
    ext s; dsimp only [initBranch, Function.comp_apply]
    rw [show a + s - (t + s - t₀) = a - (t - t₀) by ring, show t + s - t₀ = t - t₀ + s by ring]
  rw [hEqFun] at hDiag
  have hVal : -μ (a - (t - t₀) + (t - t₀)) (t₀ + (t - t₀)) *
        charPropagate μ ξ (u₀ (a - (t - t₀))) (a - (t - t₀)) t₀ (t - t₀) +
        ξ (a - (t - t₀) + (t - t₀)) (t₀ + (t - t₀)) =
      -μ a t * initBranch t₀ μ ξ u₀ a t + ξ a t := by
    dsimp only [initBranch]; rw [sub_add_cancel, add_sub_cancel]
  exact hDiag.unique (hChar.congr_deriv (by rw [mul_one, hVal]))

private lemma pde_birthBranch {μ ξ : ℝ → ℝ → ℝ} {α : ℝ → ℝ}
    (hμ : ContDiff ℝ 1 (Function.uncurry μ)) (hξ : ContDiff ℝ 1 (Function.uncurry ξ))
    (hα : ContDiff ℝ 1 α) (a t : ℝ) :
    deriv (fun τ ↦ birthBranch μ ξ α a τ) t + deriv (fun α' ↦ birthBranch μ ξ α α' t) a =
      -μ a t * birthBranch μ ξ α a t + ξ a t := by
  have hDiff : DifferentiableAt ℝ (Function.uncurry (birthBranch μ ξ α)) (a, t) :=
    ((contDiff_birthBranch hμ hξ hα).differentiable one_ne_zero).differentiableAt
  have hDiag := hasDerivAt_diag_eq_add_partials hDiff
  have hμCont := hμ.continuous
  have hξCont := hξ.continuous
  have hμRay : Continuous (fun s ↦ μ (0 + s) (t - a + s)) := by fun_prop
  have hξRay : Continuous (fun s ↦ ξ (0 + s) (t - a + s)) := by fun_prop
  have hChar := (hasDerivAt_charPropagate (α (t - a)) hμRay hξRay a).comp_of_eq
    (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_add a) (add_zero a).symm
  have hEqFun : (fun s ↦ birthBranch μ ξ α (a + s) (t + s)) =
      charPropagate μ ξ (α (t - a)) 0 (t - a) ∘ fun s ↦ a + s := by
    ext s; dsimp only [birthBranch, Function.comp_apply]
    rw [show t + s - (a + s) = t - a by ring]
  rw [hEqFun] at hDiag
  have hVal : -μ (0 + a) (t - a + a) * charPropagate μ ξ (α (t - a)) 0 (t - a) a +
        ξ (0 + a) (t - a + a) = -μ a t * birthBranch μ ξ α a t + ξ a t := by
    dsimp only [birthBranch]; rw [zero_add, sub_add_cancel]
  exact hDiag.unique (hChar.congr_deriv (by rw [mul_one, hVal]))

private lemma fderiv_initBranch_eq_birthBranch {t₀ : ℝ} {μ ξ : ℝ → ℝ → ℝ} {α u₀ : ℝ → ℝ}
    (hμ : ContDiff ℝ 1 (Function.uncurry μ)) (hξ : ContDiff ℝ 1 (Function.uncurry ξ))
    (hα : ContDiff ℝ 1 α) (hu₀ : ContDiff ℝ 1 u₀)
    (hcompat₀ : u₀ 0 = α t₀)
    (hcompat₁ : deriv α t₀ + deriv u₀ 0 = -μ 0 t₀ * u₀ 0 + ξ 0 t₀) (a : ℝ) :
    fderiv ℝ (Function.uncurry (initBranch t₀ μ ξ u₀)) (a, t₀ + a) =
      fderiv ℝ (Function.uncurry (birthBranch μ ξ α)) (a, t₀ + a) := by
  have hf₁Diff : ∀ p, DifferentiableAt ℝ (Function.uncurry (initBranch t₀ μ ξ u₀)) p :=
    fun _ ↦ ((contDiff_initBranch hμ hξ hu₀).differentiable one_ne_zero).differentiableAt
  have hf₂Diff : ∀ p, DifferentiableAt ℝ (Function.uncurry (birthBranch μ ξ α)) p :=
    fun _ ↦ ((contDiff_birthBranch hμ hξ hα).differentiable one_ne_zero).differentiableAt
  have hCornerA : deriv (fun x ↦ birthBranch μ ξ α x t₀) 0 = deriv u₀ 0 := by
    have h0 := pde_birthBranch hμ hξ hα 0 t₀
    have hf₂0 : ∀ τ : ℝ, birthBranch μ ξ α 0 τ = α τ := fun τ ↦ by simp [birthBranch]
    have hdt : deriv (fun τ ↦ birthBranch μ ξ α 0 τ) t₀ = deriv α t₀ := by simp only [hf₂0]
    have hval0 : birthBranch μ ξ α 0 t₀ = u₀ 0 := by rw [hf₂0, hcompat₀.symm]
    rw [hdt, hval0] at h0; linarith
  let L₁ := fderiv ℝ (Function.uncurry (initBranch t₀ μ ξ u₀)) (a, t₀ + a)
  let L₂ := fderiv ℝ (Function.uncurry (birthBranch μ ξ α)) (a, t₀ + a)
  have hDir11 : L₁ (1, 1) = L₂ (1, 1) := by
    have hc : HasDerivAt (fun r : ℝ ↦ (r, t₀ + r)) (1, 1) a :=
      HasDerivAt.prodMk (hasDerivAt_id' a) ((hasDerivAt_id' a).const_add t₀)
    have hd₁ : HasDerivAt (fun r ↦ initBranch t₀ μ ξ u₀ r (t₀ + r)) (L₁ (1, 1)) a := by
      change HasDerivAt (Function.uncurry (initBranch t₀ μ ξ u₀) ∘ fun r ↦ (r, t₀ + r))
        (L₁ (1, 1)) a
      exact (hf₁Diff (a, t₀ + a)).hasFDerivAt.comp_hasDerivAt a hc
    have hd₂ : HasDerivAt (fun r ↦ birthBranch μ ξ α r (t₀ + r)) (L₂ (1, 1)) a := by
      change HasDerivAt (Function.uncurry (birthBranch μ ξ α) ∘ fun r ↦ (r, t₀ + r)) (L₂ (1, 1)) a
      exact (hf₂Diff (a, t₀ + a)).hasFDerivAt.comp_hasDerivAt a hc
    have heqRay : (fun r ↦ initBranch t₀ μ ξ u₀ r (t₀ + r)) =
        fun r ↦ birthBranch μ ξ α r (t₀ + r) := by
      ext r; simp only [initBranch, birthBranch, add_sub_cancel_left, sub_self, hcompat₀]
      rw [show t₀ + r - r = t₀ by ring]
    rw [heqRay] at hd₁; exact hd₁.unique hd₂
  have hDir10 : L₁ (1, 0) = L₂ (1, 0) := by
    have hc : HasDerivAt (fun x : ℝ ↦ (a + x, t₀ + a)) (1, 0) 0 :=
      HasDerivAt.prodMk ((hasDerivAt_id' (0 : ℝ)).const_add a)
        (hasDerivAt_const (0 : ℝ) (t₀ + a))
    have hd₁ : HasDerivAt (fun x ↦ initBranch t₀ μ ξ u₀ (a + x) (t₀ + a)) (L₁ (1, 0)) 0 := by
      change HasDerivAt (Function.uncurry (initBranch t₀ μ ξ u₀) ∘ fun x ↦ (a + x, t₀ + a))
        (L₁ (1, 0)) 0
      exact (hf₁Diff (a, t₀ + a)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hc (by simp)
    have hd₂ : HasDerivAt (fun x ↦ birthBranch μ ξ α (a + x) (t₀ + a)) (L₂ (1, 0)) 0 := by
      change HasDerivAt (Function.uncurry (birthBranch μ ξ α) ∘ fun x ↦ (a + x, t₀ + a))
        (L₂ (1, 0)) 0
      exact (hf₂Diff (a, t₀ + a)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hc (by simp)
    have hDiffFun : (fun x ↦ initBranch t₀ μ ξ u₀ (a + x) (t₀ + a) -
          birthBranch μ ξ α (a + x) (t₀ + a)) =
        fun x ↦ (u₀ x - birthBranch μ ξ α x t₀) * charSurvival μ x t₀ a := by
      ext x
      have hx1 : initBranch t₀ μ ξ u₀ (a + x) (t₀ + a) = charPropagate μ ξ (u₀ x) x t₀ a := by
        dsimp only [initBranch]
        rw [show a + x - (t₀ + a - t₀) = x by ring, show t₀ + a - t₀ = a by ring]
      have hx2 : birthBranch μ ξ α (a + x) (t₀ + a) =
          charPropagate μ ξ (birthBranch μ ξ α x t₀) x t₀ a := by
        dsimp only [birthBranch]
        rw [show t₀ + a - (a + x) = t₀ - x by ring, show a + x = x + a by ring,
          charPropagate_add hμ.continuous hξ.continuous (α (t₀ - x)) 0 (t₀ - x) x a,
          zero_add, sub_add_cancel]
      rw [hx1, hx2, charPropagate_sub_left]
    have hgDeriv : HasDerivAt (fun x ↦ u₀ x - birthBranch μ ξ α x t₀) 0 0 := by
      have hu₀D : HasDerivAt u₀ (deriv u₀ 0) 0 :=
        (hu₀.differentiable one_ne_zero).differentiableAt.hasDerivAt
      have hf₂xD : DifferentiableAt ℝ (fun x ↦ birthBranch μ ξ α x t₀) 0 := by
        change DifferentiableAt ℝ (Function.uncurry (birthBranch μ ξ α) ∘ fun x ↦ (x, t₀)) 0
        exact ((hf₂Diff (0, t₀)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          (HasDerivAt.prodMk (hasDerivAt_id' (0 : ℝ))
            (hasDerivAt_const (0 : ℝ) t₀))).differentiableAt
      have hSub : HasDerivAt (fun x ↦ u₀ x - birthBranch μ ξ α x t₀)
          (deriv u₀ 0 - deriv (fun x ↦ birthBranch μ ξ α x t₀) 0) 0 :=
        hu₀D.sub hf₂xD.hasDerivAt
      exact hSub.congr_deriv (by rw [hCornerA, sub_self])
    have hg0 : u₀ 0 - birthBranch μ ξ α 0 t₀ = 0 := by simp [birthBranch, hcompat₀]
    have hSurvC1 : ContDiff ℝ 1 (fun x : ℝ ↦ charSurvival μ x t₀ a) := by
      have hCum : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ charCumHazard μ q.1.1 q.1.2 q.2) :=
        contDiff_one_parametric_zero_to_var
          (hμ.comp ((contDiff_fst.fst.add contDiff_snd).prodMk
            (contDiff_fst.snd.add contDiff_snd)))
      exact Real.contDiff_exp.comp
        (hCum.comp ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const)).neg
    have hSurvD := ((hSurvC1.differentiable one_ne_zero).differentiableAt (x := 0)).hasDerivAt
    have hProd0 : HasDerivAt
        (fun x ↦ (u₀ x - birthBranch μ ξ α x t₀) * charSurvival μ x t₀ a) 0 0 :=
      (hgDeriv.mul hSurvD).congr_deriv (by rw [hg0]; ring)
    rw [← hDiffFun] at hProd0
    have hSub : HasDerivAt
        (fun x ↦ initBranch t₀ μ ξ u₀ (a + x) (t₀ + a) - birthBranch μ ξ α (a + x) (t₀ + a))
        (L₁ (1, 0) - L₂ (1, 0)) 0 := hd₁.sub hd₂
    exact sub_eq_zero.mp (hSub.unique hProd0)
  refine ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ ?_
  have hv : (v₁, v₂) = (v₁ - v₂) • ((1 : ℝ), (0 : ℝ)) + v₂ • ((1 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hv, L₁.map_add, L₁.map_smul, L₁.map_smul, L₂.map_add, L₂.map_smul, L₂.map_smul,
    hDir10, hDir11]

/-- **Classical PDE existence via the two-cohort Duhamel formula.** For $C^1$ coefficients `μ` and
`ξ`, $C^1$ birth inflow `α`, and $C^1$ initial profile `u₀` satisfying zeroth- and first-order
corner compatibility at `(0, t₀)`:
`u₀ 0 = α t₀` and `deriv α t₀ + deriv u₀ 0 = -μ 0 t₀ * u₀ 0 + ξ 0 t₀`,
`demographicSol t₀ μ ξ α u₀` is jointly differentiable throughout `{a > 0, t > t₀}` and satisfies
`IsDemographicPDESol t₀ μ ξ α u₀ (demographicSol t₀ μ ξ α u₀)`. -/
theorem isDemographicPDESol_demographicSol {t₀ : ℝ} {μ ξ : ℝ → ℝ → ℝ} {α u₀ : ℝ → ℝ}
    (hμ : ContDiff ℝ 1 (Function.uncurry μ)) (hξ : ContDiff ℝ 1 (Function.uncurry ξ))
    (hα : ContDiff ℝ 1 α) (hu₀ : ContDiff ℝ 1 u₀)
    (hcompat₀ : u₀ 0 = α t₀)
    (hcompat₁ : deriv α t₀ + deriv u₀ 0 = -μ 0 t₀ * u₀ 0 + ξ 0 t₀) :
    IsDemographicPDESol t₀ μ ξ α u₀ (demographicSol t₀ μ ξ α u₀) := by
  let f₁ := initBranch t₀ μ ξ u₀
  let f₂ := birthBranch μ ξ α
  let sol := demographicSol t₀ μ ξ α u₀
  have hf₁Diff : ∀ p, DifferentiableAt ℝ (Function.uncurry f₁) p :=
    fun _ ↦ ((contDiff_initBranch hμ hξ hu₀).differentiable one_ne_zero).differentiableAt
  have hf₂Diff : ∀ p, DifferentiableAt ℝ (Function.uncurry f₂) p :=
    fun _ ↦ ((contDiff_birthBranch hμ hξ hα).differentiable one_ne_zero).differentiableAt
  have hSolDiff : ∀ a t : ℝ, DifferentiableAt ℝ (Function.uncurry sol) (a, t) := by
    intro a t
    let S₁ : Set (ℝ × ℝ) := {p | p.2 - t₀ ≤ p.1}
    let S₂ : Set (ℝ × ℝ) := {p | p.1 < p.2 - t₀}
    have hUnion : S₁ ∪ S₂ = univ := by
      ext p; simp only [S₁, S₂, mem_union, Set.mem_ofPred_eq, mem_univ, iff_true]
      exact le_or_gt (p.2 - t₀) p.1
    rcases lt_trichotomy (t - t₀) a with hlt | heq | hgt
    · have hOpen : IsOpen {p : ℝ × ℝ | p.2 - t₀ < p.1} :=
        isOpen_lt (continuous_snd.sub continuous_const) continuous_fst
      exact ((hf₁Diff (a, t)).hasFDerivAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hOpen.mem_nhds hlt) fun p hp ↦
          demographicSol_of_sub_le μ ξ α u₀ (le_of_lt hp))).differentiableAt
    · have htEq : t = t₀ + a := by linarith
      let L := fderiv ℝ (Function.uncurry f₁) (a, t)
      have hL₂ : fderiv ℝ (Function.uncurry f₂) (a, t) = L := by
        dsimp only [L, f₁, f₂]
        rw [htEq, fderiv_initBranch_eq_birthBranch hμ hξ hα hu₀ hcompat₀ hcompat₁ a]
      have hw₁ : HasFDerivWithinAt (Function.uncurry sol) L S₁ (a, t) :=
        ((hf₁Diff (a, t)).hasFDerivAt.hasFDerivWithinAt (s := S₁)).congr
          (fun p hp ↦ demographicSol_of_sub_le μ ξ α u₀ hp)
          (demographicSol_of_sub_le μ ξ α u₀ heq.le)
      have hEqBase : Function.uncurry sol (a, t) = Function.uncurry f₂ (a, t) := by
        dsimp only [Function.uncurry, sol, f₂, birthBranch]
        rw [demographicSol_of_sub_le μ ξ α u₀ heq.le,
          show a - (t - t₀) = 0 by linarith, show t - a = t₀ by linarith, heq, hcompat₀]
      have hw₂ : HasFDerivWithinAt (Function.uncurry sol) L S₂ (a, t) :=
        (hL₂ ▸ (hf₂Diff (a, t)).hasFDerivAt.hasFDerivWithinAt (s := S₂)).congr
          (fun p hp ↦ demographicSol_of_lt_sub μ ξ α u₀ hp) hEqBase
      exact (hasFDerivWithinAt_univ.mp (hUnion ▸ hw₁.union hw₂)).differentiableAt
    · have hOpen : IsOpen S₂ := isOpen_lt continuous_fst (continuous_snd.sub continuous_const)
      exact ((hf₂Diff (a, t)).hasFDerivAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hOpen.mem_nhds hgt) fun p hp ↦
          demographicSol_of_lt_sub μ ξ α u₀ hp)).differentiableAt
  refine ⟨fun a t _ _ ↦ hSolDiff a t, fun a t _ _ ↦ ?_,
    fun t ht ↦ demographicSol_birth μ ξ α u₀ ht,
    fun a ha ↦ demographicSol_init μ ξ α u₀ ha.le⟩
  have hSolDiag := hasDerivAt_diag_eq_add_partials (hSolDiff a t)
  by_cases h : t - t₀ ≤ a
  · have hEqRay : (fun s ↦ sol (a + s) (t + s)) = fun s ↦ f₁ (a + s) (t + s) := by
      ext s; exact demographicSol_of_sub_le μ ξ α u₀ (by linarith)
    have hf₁Diag := (hasDerivAt_diag_eq_add_partials (hf₁Diff (a, t))).congr_deriv
      (pde_initBranch hμ hξ hu₀ a t)
    rw [hEqRay] at hSolDiag
    rw [hSolDiag.unique hf₁Diag]
    dsimp only [sol, initBranch]
    rw [demographicSol_of_sub_le μ ξ α u₀ h]
  · push Not at h
    have hEqRay : (fun s ↦ sol (a + s) (t + s)) = fun s ↦ f₂ (a + s) (t + s) := by
      ext s; exact demographicSol_of_lt_sub μ ξ α u₀ (by linarith)
    have hf₂Diag := (hasDerivAt_diag_eq_add_partials (hf₂Diff (a, t))).congr_deriv
      (pde_birthBranch hμ hξ hα a t)
    rw [hEqRay] at hSolDiag
    rw [hSolDiag.unique hf₂Diag]
    dsimp only [sol, birthBranch]
    rw [demographicSol_of_lt_sub μ ξ α u₀ h]

end ClassicalPDE

/-! ### Concrete Non-Constant Smooth Positive Demographic Model Witness -/

section ConcreteWitness

/-- Non-constant smooth strictly positive benchmark mortality hazard `μ(a, t) = 1 + a² + t²`. -/
def sampleMortalityHazard (a t : ℝ) : ℝ := 1 + a ^ 2 + t ^ 2

/-- Unfolded formula for `sampleMortalityHazard`. -/
theorem sampleMortalityHazard_def :
    sampleMortalityHazard = fun a t ↦ 1 + a ^ 2 + t ^ 2 := rfl

@[simp, grind =]
theorem sampleMortalityHazard_apply (a t : ℝ) :
    sampleMortalityHazard a t = 1 + a ^ 2 + t ^ 2 := rfl

/-- Non-constant smooth strictly positive benchmark immigration rate
`ξ(a, t) = 2 + exp(-a) + exp(-t)`. -/
noncomputable def sampleImmigration (a t : ℝ) : ℝ := 2 + Real.exp (-a) + Real.exp (-t)

/-- Unfolded formula for `sampleImmigration`. -/
theorem sampleImmigration_def :
    sampleImmigration = fun a t ↦ 2 + Real.exp (-a) + Real.exp (-t) := rfl

@[simp, grind =]
theorem sampleImmigration_apply (a t : ℝ) :
    sampleImmigration a t = 2 + Real.exp (-a) + Real.exp (-t) := rfl

/-- Non-constant smooth strictly positive benchmark birth inflow `α(t) = 3 + t²`. -/
def sampleBirths (t : ℝ) : ℝ := 3 + t ^ 2

/-- Unfolded formula for `sampleBirths`. -/
theorem sampleBirths_def : sampleBirths = fun t ↦ 3 + t ^ 2 := rfl

@[simp, grind =]
theorem sampleBirths_apply (t : ℝ) : sampleBirths t = 3 + t ^ 2 := rfl

/-- Non-constant smooth strictly positive benchmark initial population density
`u₀(a) = 2 + exp(a)`. -/
noncomputable def sampleInitPop (a : ℝ) : ℝ := 2 + Real.exp a

/-- Unfolded formula for `sampleInitPop`. -/
theorem sampleInitPop_def : sampleInitPop = fun a ↦ 2 + Real.exp a := rfl

@[simp, grind =]
theorem sampleInitPop_apply (a : ℝ) : sampleInitPop a = 2 + Real.exp a := rfl

/-- Explicit two-cohort demographic trajectory associated with `sampleMortalityHazard`,
`sampleImmigration`, `sampleBirths`, and `sampleInitPop` starting at `t₀ = 0`. -/
noncomputable def sampleDemographicSol (a t : ℝ) : ℝ :=
  demographicSol 0 sampleMortalityHazard sampleImmigration sampleBirths sampleInitPop a t

/-- Unfolded formula for `sampleDemographicSol`. -/
theorem sampleDemographicSol_def :
    sampleDemographicSol =
      demographicSol 0 sampleMortalityHazard sampleImmigration sampleBirths sampleInitPop := rfl

@[simp, grind =]
theorem sampleDemographicSol_apply (a t : ℝ) :
    sampleDemographicSol a t =
      demographicSol 0 sampleMortalityHazard sampleImmigration sampleBirths sampleInitPop a t :=
  rfl

/-- Concrete instantiation of `IsDemographicPDESol` on non-constant smooth strictly positive data
`μ > 0`, `ξ > 0`, `α > 0`, `u₀ > 0` with strictly positive population density `u > 0` on
`[0, ∞) × [0, ∞)`. -/
theorem isDemographicPDESol_sampleDemographicSol :
    IsDemographicPDESol 0 sampleMortalityHazard sampleImmigration sampleBirths sampleInitPop
      sampleDemographicSol ∧
      (∀ a t, 0 < sampleMortalityHazard a t) ∧
      (∀ a t, 0 < sampleImmigration a t) ∧
      (∀ t, 0 < sampleBirths t) ∧
      (∀ a, 0 < sampleInitPop a) ∧
      (∀ a ≥ 0, ∀ t ≥ 0, 0 < sampleDemographicSol a t) := by
  have hμC1 : ContDiff ℝ 1 (Function.uncurry sampleMortalityHazard) := by
    change ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ 1 + p.1 ^ 2 + p.2 ^ 2); fun_prop
  have hξC1 : ContDiff ℝ 1 (Function.uncurry sampleImmigration) := by
    change ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ 2 + Real.exp (-p.1) + Real.exp (-p.2)); fun_prop
  have hαC1 : ContDiff ℝ 1 sampleBirths := by rw [sampleBirths_def]; fun_prop
  have hu₀C1 : ContDiff ℝ 1 sampleInitPop := by rw [sampleInitPop_def]; fun_prop
  have hcompat₀ : sampleInitPop 0 = sampleBirths 0 := by simp; norm_num
  have hdα : deriv sampleBirths 0 = 0 := by
    have hd : HasDerivAt sampleBirths ((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) 0 := by
      rw [sampleBirths_def]; exact (hasDerivAt_pow 2 (0 : ℝ)).const_add 3
    rw [hd.deriv]; norm_num
  have hdu₀ : deriv sampleInitPop 0 = 1 := by
    have hd : HasDerivAt sampleInitPop (Real.exp 0) 0 := by
      rw [sampleInitPop_def]; exact (Real.hasDerivAt_exp 0).const_add 2
    rw [hd.deriv, Real.exp_zero]
  have hcompat₁ : deriv sampleBirths 0 + deriv sampleInitPop 0 =
      -sampleMortalityHazard 0 0 * sampleInitPop 0 + sampleImmigration 0 0 := by
    rw [hdα, hdu₀]
    simp only [sampleMortalityHazard_apply, sampleInitPop_apply, sampleImmigration_apply,
      Real.exp_zero, neg_zero]
    norm_num
  refine ⟨isDemographicPDESol_demographicSol hμC1 hξC1 hαC1 hu₀C1 hcompat₀ hcompat₁,
    fun a t ↦ by rw [sampleMortalityHazard_apply]; positivity,
    fun a t ↦ by rw [sampleImmigration_apply]; positivity,
    fun t ↦ by rw [sampleBirths_apply]; positivity,
    fun a ↦ by rw [sampleInitPop_apply]; positivity,
    fun a ha t ht ↦ demographicSol_pos ha ht
      (fun x _ ↦ by rw [sampleInitPop_apply]; positivity)
      (fun τ _ ↦ by rw [sampleBirths_apply]; positivity)
      (fun x _ τ _ ↦ by rw [sampleImmigration_apply]; positivity)
      hμC1.continuous hξC1.continuous⟩

end ConcreteWitness

end Papers.arxiv_2507_20179
