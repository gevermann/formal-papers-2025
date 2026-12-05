module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Balitactac, C. Rodriguez, "Inclined flow
   of a second-gradient incompressible fluid with pressure-dependent viscosity",
   arXiv:2507.01986 (v1), https://arxiv.org/abs/2507.01986v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01986.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exact Closed-Form Solutions and Non-Dimensionalization Equivalence

Closed-form verification and uniqueness for the dimensional pressure boundary value problem,
verification of constant-viscosity and classical velocity profiles, non-dimensionalization scaling
identities, and equivalence between the dimensional and dimensionless third-order velocity
boundary value problems.

## Main declarations

* Dimensional pressure BVP: `secondGradPressure_solves`, `secondGradPressure_unique`.
* Dimensional velocity solutions: `constViscVelocity_solves`,
  `classicalPressureDepVelocity_solves`, `classicalConstViscVelocity_solves`.
* Non-dimensionalization identities and BVP equivalence: `nondimPressure_eq_rescaled`,
  `nondimConstViscVelocity_eq_rescaled`, `nondimClassicalVelocity_eq_rescaled`,
  `nondimClassicalPressure_eq_rescaled`, `nondimClassicalConstViscVelocity_eq_rescaled`,
  `dim_bvp_iff_nondim_bvp`.

## Source correspondence

`main.tex` (`arXiv:2507.01986v1`):
- `\label{eq:pressureeqn}` (lines 407–420):
  `secondGradPressure_solves`, `secondGradPressure_unique`.
- `\label{eq:constviscsoln}` (lines 439–442): `constViscVelocity_solves`.
- `\label{eq:classicalpressuredependentsoln}` (lines 443–454):
  `classicalPressureDepVelocity_solves`.
- `\label{eq:classicalsoln}` (lines 455–458): `classicalConstViscVelocity_solves`.
- Non-dimensionalization definitions and `\label{eq:nondvelocitypressuredep}` (lines 461–508):
  `nondimPressure_eq_rescaled`, `nondimConstViscVelocity_eq_rescaled`,
  `nondimClassicalVelocity_eq_rescaled`, `nondimClassicalPressure_eq_rescaled`,
  `nondimClassicalConstViscVelocity_eq_rescaled`, `dim_bvp_iff_nondim_bvp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_01986

/-! ### Private Calculus and Scaling Helpers -/

private lemma iteratedDeriv_two_eq_of_hasDerivAt {f f₁ f₂ : ℝ → ℝ}
    (hf₁ : ∀ y, HasDerivAt f (f₁ y) y) (hf₂ : ∀ y, HasDerivAt f₁ (f₂ y) y) (x : ℝ) :
    iteratedDeriv 2 f x = f₂ x := by
  have hd1 : deriv f = f₁ := funext fun y ↦ (hf₁ y).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
  exact (hf₂ x).deriv

private lemma iteratedDeriv_three_eq_of_hasDerivAt {f f₁ f₂ f₃ : ℝ → ℝ}
    (hf₁ : ∀ y, HasDerivAt f (f₁ y) y) (hf₂ : ∀ y, HasDerivAt f₁ (f₂ y) y)
    (hf₃ : ∀ y, HasDerivAt f₂ (f₃ y) y) (x : ℝ) :
    iteratedDeriv 3 f x = f₃ x := by
  have hd2 : iteratedDeriv 2 f = f₂ := funext fun y ↦ iteratedDeriv_two_eq_of_hasDerivAt hf₁ hf₂ y
  rw [iteratedDeriv_succ, hd2]
  exact (hf₃ x).deriv

private lemma hasDerivAt_exp_div (c x : ℝ) :
    HasDerivAt (fun y ↦ Real.exp (y / c)) ((1 / c) * Real.exp (x / c)) x := by
  simpa [mul_comm] using ((hasDerivAt_id' x).div_const c).exp

private lemma hasDerivAt_exp_neg_div (c x : ℝ) :
    HasDerivAt (fun y ↦ Real.exp (-y / c)) (-(1 / c) * Real.exp (-x / c)) x := by
  convert (((hasDerivAt_id' x).fun_neg).div_const c).exp using 1
  ring

private lemma hasDerivAt_cosh_aff (a b x : ℝ) :
    HasDerivAt (fun y ↦ Real.cosh (a + b * y)) (b * Real.sinh (a + b * x)) x := by
  have h1 : HasDerivAt (fun y ↦ a + b * y) b x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul b).const_add a
  simpa [mul_comm] using h1.cosh

private lemma hasDerivAt_sinh_aff (a b x : ℝ) :
    HasDerivAt (fun y ↦ Real.sinh (a + b * y)) (b * Real.cosh (a + b * x)) x := by
  have h1 : HasDerivAt (fun y ↦ a + b * y) b x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul b).const_add a
  simpa [mul_comm] using h1.sinh

private lemma deriv_scale (c h : ℝ) (f : ℝ → ℝ) (σ : ℝ) :
    deriv (fun s ↦ c * f (h * s)) σ = c * h * deriv f (h * σ) := by
  have h1 : deriv (fun s ↦ f (h * s)) σ = h * deriv f (h * σ) := by
    simpa only [smul_eq_mul] using deriv_comp_mul_left h (f := f) (x := σ)
  rw [deriv_const_mul_field']
  dsimp only
  rw [h1]
  ring

private lemma iteratedDeriv_two_scale (c h : ℝ) (f : ℝ → ℝ) (σ : ℝ) :
    iteratedDeriv 2 (fun s ↦ c * f (h * s)) σ = c * h ^ 2 * iteratedDeriv 2 f (h * σ) := by
  have hd1 : deriv (fun s ↦ c * f (h * s)) = fun s ↦ (c * h) * deriv f (h * s) :=
    funext fun s ↦ deriv_scale c h f s
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, deriv_scale, iteratedDeriv_succ,
    iteratedDeriv_one]
  ring

private lemma iteratedDeriv_three_scale (c h : ℝ) (f : ℝ → ℝ) (σ : ℝ) :
    iteratedDeriv 3 (fun s ↦ c * f (h * s)) σ = c * h ^ 3 * iteratedDeriv 3 f (h * σ) := by
  have hd2 : iteratedDeriv 2 (fun s ↦ c * f (h * s)) =
      fun s ↦ (c * h ^ 2) * iteratedDeriv 2 f (h * s) :=
    funext fun s ↦ iteratedDeriv_two_scale c h f s
  rw [iteratedDeriv_succ, hd2, deriv_scale, ← iteratedDeriv_succ (n := 2)]
  ring

private lemma contDiffAt_scale_iff {n : WithTop ℕ∞} {c h : ℝ} (hc : c ≠ 0) (hh : h ≠ 0)
    (f : ℝ → ℝ) (σ : ℝ) :
    ContDiffAt ℝ n (fun s ↦ c * f (h * s)) σ ↔ ContDiffAt ℝ n f (h * σ) := by
  constructor
  · intro hu
    have heq : f = fun y ↦ c⁻¹ * ((fun s ↦ c * f (h * s)) (h⁻¹ * y)) := by
      ext y; simp [inv_mul_cancel_left₀ hc, mul_inv_cancel_left₀ hh]
    rw [heq]
    have hlin : ContDiffAt ℝ n (fun y : ℝ ↦ h⁻¹ * y) (h * σ) :=
      (contDiff_const.mul contDiff_id).contDiffAt
    have hu' : ContDiffAt ℝ n (fun s ↦ c * f (h * s)) (h⁻¹ * (h * σ)) := by
      simpa [inv_mul_cancel_left₀ hh] using hu
    exact contDiffAt_const.mul (hu'.comp (h * σ) hlin)
  · intro hf
    exact contDiffAt_const.mul (hf.comp σ (contDiff_const.mul contDiff_id).contDiffAt)

/-! ### 1. Dimensional Pressure BVP (`eq:pressureeqn`) -/

/-- Exact closed-form pressure `secondGradPressure ℓ ρ g α p₁ h` solves the dimensional
second-gradient pressure boundary value problem `IsDimPressureSol ℓ ρ g α p₁ h` on `[0, h]`. -/
theorem secondGradPressure_solves {ℓ ρ g α p₁ h : ℝ} (hℓ : ℓ ≠ 0) (hh : h ≠ 0) :
    IsDimPressureSol ℓ ρ g α p₁ h (secondGradPressure ℓ ρ g α p₁ h) := by
  rw [isDimPressureSol_iff]
  set A : ℝ := (ℓ * ρ * g * Real.cos α) / (2 * Real.sinh (h / ℓ))
  set c₁ : ℝ := 1 - Real.exp (-h / ℓ)
  set c₂ : ℝ := 1 - Real.exp (h / ℓ)
  set p : ℝ → ℝ := fun y ↦ A * (c₁ * Real.exp (y / ℓ) + c₂ * Real.exp (-y / ℓ)) +
    (p₁ + ρ * g * (h - y) * Real.cos α)
  set p' : ℝ → ℝ := fun y ↦
    A * (c₁ * ((1 / ℓ) * Real.exp (y / ℓ)) + c₂ * (-(1 / ℓ) * Real.exp (-y / ℓ))) -
      ρ * g * Real.cos α
  set p'' : ℝ → ℝ := fun y ↦
    A * (c₁ * ((1 / ℓ) * ((1 / ℓ) * Real.exp (y / ℓ))) +
      c₂ * (-(1 / ℓ) * (-(1 / ℓ) * Real.exp (-y / ℓ))))
  have hp_eq : secondGradPressure ℓ ρ g α p₁ h = p := funext fun y ↦ by
    rw [secondGradPressure_def]; dsimp only [p, A, c₁, c₂]; ring
  rw [hp_eq]
  have hd1 : ∀ y, HasDerivAt p (p' y) y := by
    intro y
    have hsub : HasDerivAt (fun t : ℝ ↦ h - t) (-1) y := by
      simpa using (hasDerivAt_const y h).fun_sub (hasDerivAt_id' y)
    have hlin : HasDerivAt (fun t : ℝ ↦ p₁ + ρ * g * (h - t) * Real.cos α)
        (-(ρ * g * Real.cos α)) y := by
      convert ((hsub.const_mul (ρ * g)).mul_const (Real.cos α)).const_add p₁ using 1; ring
    have hexp : HasDerivAt (fun t : ℝ ↦ A * (c₁ * Real.exp (t / ℓ) + c₂ * Real.exp (-t / ℓ)))
        (A * (c₁ * ((1 / ℓ) * Real.exp (y / ℓ)) + c₂ * (-(1 / ℓ) * Real.exp (-y / ℓ)))) y :=
      (((hasDerivAt_exp_div ℓ y).const_mul c₁).fun_add
        ((hasDerivAt_exp_neg_div ℓ y).const_mul c₂)).const_mul A
    exact hexp.fun_add hlin
  have hd2 : ∀ y, HasDerivAt p' (p'' y) y := by
    intro y
    have hexp : HasDerivAt
        (fun t : ℝ ↦ A * (c₁ * ((1 / ℓ) * Real.exp (t / ℓ)) +
          c₂ * (-(1 / ℓ) * Real.exp (-t / ℓ))))
        (p'' y) y :=
      ((((hasDerivAt_exp_div ℓ y).const_mul (1 / ℓ)).const_mul c₁).fun_add
        (((hasDerivAt_exp_neg_div ℓ y).const_mul (-(1 / ℓ))).const_mul c₂)).const_mul A
    simpa [p'] using hexp.sub_const (ρ * g * Real.cos α)
  have hexp_sub_ne : Real.exp (h / ℓ) - Real.exp (-(h / ℓ)) ≠ 0 := by
    intro h0
    have hsinh : Real.sinh (h / ℓ) = 0 := by rw [Real.sinh_eq, h0, zero_div]
    exact div_ne_zero hh hℓ (Real.sinh_eq_zero.mp hsinh)
  refine ⟨fun y _ ↦ ?_, fun y _ ↦ ?_, ?_, ?_⟩
  · dsimp only [p]; exact (by fun_prop : ContDiff ℝ 2 _).contDiffAt
  · rw [iteratedDeriv_two_eq_of_hasDerivAt hd1 hd2 y]
    dsimp only [p, p'']; field_simp [hℓ]; ring
  · rw [(hd1 0).deriv]
    dsimp only [p', A, c₁, c₂]
    rw [zero_div, show -(0 : ℝ) / ℓ = 0 by simp, neg_div, Real.exp_zero, Real.sinh_eq]
    field_simp [hℓ, hexp_sub_ne]; ring
  · rw [(hd1 h).deriv]
    dsimp only [p', A, c₁, c₂]
    have hexp_prod : Real.exp (-(h / ℓ)) * Real.exp (h / ℓ) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hexp_prod' : Real.exp (h / ℓ) * Real.exp (-(h / ℓ)) = 1 := by
      rw [mul_comm, hexp_prod]
    rw [neg_div, Real.sinh_eq]
    field_simp [hℓ, hexp_sub_ne]
    linear_combination (-(ℓ * ρ * g * Real.cos α)) * hexp_prod +
      (ℓ * ρ * g * Real.cos α) * hexp_prod'

/-- Any `C²` solution `p` of the dimensional second-gradient pressure BVP on `[0, h]` (`h > 0`,
`ℓ ≠ 0`) coincides on `[0, h]` with `secondGradPressure ℓ ρ g α p₁ h`. -/
theorem secondGradPressure_unique {ℓ ρ g α p₁ h : ℝ} (hℓ : ℓ ≠ 0) (hh : 0 < h)
    {p : ℝ → ℝ} (hp : IsDimPressureSol ℓ ρ g α p₁ h p) :
    ∀ y ∈ Set.Icc (0 : ℝ) h, p y = secondGradPressure ℓ ρ g α p₁ h y := by
  set p₀ : ℝ → ℝ := secondGradPressure ℓ ρ g α p₁ h
  have hp₀ : IsDimPressureSol ℓ ρ g α p₁ h p₀ := secondGradPressure_solves hℓ hh.ne'
  rw [isDimPressureSol_iff] at hp hp₀
  set w : ℝ → ℝ := fun y ↦ p y - p₀ y
  have hw_c2 : ∀ y ∈ Set.Icc (0 : ℝ) h, ContDiffAt ℝ 2 w y :=
    fun y hy ↦ (hp.1 y hy).sub (hp₀.1 y hy)
  have hw_c1 : ∀ y ∈ Set.Icc (0 : ℝ) h, ContDiffAt ℝ 1 (deriv w) y := by
    intro y hy
    obtain ⟨f', ⟨u, hu, hff'⟩, hf'⟩ := contDiffAt_succ_iff_hasFDerivAt.mp (hw_c2 y hy)
    exact (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt).comp y hf'
      ).congr_of_eventuallyEq (Filter.eventually_of_mem hu fun τ hτ ↦ (hff' τ hτ).hasDerivAt.deriv)
  have hw_ode : ∀ y ∈ Set.Icc (0 : ℝ) h, ℓ ^ 2 * iteratedDeriv 2 w y = w y := by
    intro y hy
    have hd2 : iteratedDeriv 2 w y = iteratedDeriv 2 p y - iteratedDeriv 2 p₀ y := by
      simpa [w] using iteratedDeriv_fun_sub (hp.1 y hy) (hp₀.1 y hy)
    have h1 := hp.2.1 y hy; have h2 := hp₀.2.1 y hy
    dsimp only [w]; rw [hd2]; linear_combination h1 - h2
  have hw_bdry : ∀ {y : ℝ}, y ∈ Set.Icc (0 : ℝ) h → deriv p y = 0 → deriv p₀ y = 0 →
      deriv w y = 0 := by
    intro y hy hpy hp₀y
    rw [deriv_fun_sub ((hp.1 y hy).differentiableAt (by decide))
      ((hp₀.1 y hy).differentiableAt (by decide)), hpy, hp₀y, sub_self]
  have hw_d0 := hw_bdry (Set.left_mem_Icc.mpr hh.le) hp.2.2.1 hp₀.2.2.1
  have hw_dh := hw_bdry (Set.right_mem_Icc.mpr hh.le) hp.2.2.2 hp₀.2.2.2
  set F : ℝ → ℝ := fun y ↦ ℓ ^ 2 * w y * deriv w y
  set g_en : ℝ → ℝ := fun y ↦ ℓ ^ 2 * deriv w y ^ 2 + w y ^ 2
  have hF_deriv : ∀ y ∈ Set.uIcc (0 : ℝ) h, HasDerivAt F (g_en y) y := by
    intro y hy
    rw [Set.uIcc_of_le hh.le] at hy
    have hdw1 : HasDerivAt w (deriv w y) y :=
      ((hw_c2 y hy).differentiableAt (by decide)).hasDerivAt
    have hdw2 : HasDerivAt (deriv w) (iteratedDeriv 2 w y) y := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ((hw_c1 y hy).differentiableAt (by decide)).hasDerivAt
    convert ((hdw1.fun_mul hdw2).const_mul (ℓ ^ 2)) using 1
    · ext t; dsimp only [F]; ring
    · dsimp only [g_en]; linear_combination -(w y) * hw_ode y hy
  have hg_cont : ContinuousOn g_en (Set.Icc (0 : ℝ) h) := fun y hy ↦
    ((continuousAt_const.mul ((hw_c1 y hy).continuousAt.pow 2)).add
      ((hw_c2 y hy).continuousAt.pow 2)).continuousWithinAt
  have hint : ∫ y in (0 : ℝ)..h, g_en y = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      (hg_cont.intervalIntegrable_of_Icc hh.le)]
    simp [F, hw_d0, hw_dh]
  intro y hy
  have hy0 : g_en y = 0 := by
    by_contra hne
    have hpos : 0 < g_en y := lt_of_le_of_ne (by dsimp only [g_en]; positivity) (Ne.symm hne)
    have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hh
      continuousOn_const hg_cont (fun x _ ↦ by dsimp only [g_en]; positivity) ⟨y, hy, hpos⟩
    simp [hint] at hlt
  dsimp only [g_en] at hy0
  have hsq : w y ^ 2 = 0 := by nlinarith [sq_nonneg (ℓ * deriv w y), sq_nonneg (w y)]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-! ### 2. Closed-Form Dimensional Velocity Solutions (`eq:constviscsoln`–`eq:classicalsoln`) -/

/-- Closed-form profile `constViscVelocity μ₀ ℓ ρ g α h` solves the dimensional velocity BVP
`IsDimVelocitySol μ₀ 0 ℓ ρ g α h p` for constant viscosity (`β = 0`). -/
theorem constViscVelocity_solves {μ₀ ℓ ρ g α h : ℝ} (hℓ : ℓ ≠ 0)
    (hμ₀ : μ₀ ≠ 0) (p : ℝ → ℝ) :
    IsDimVelocitySol μ₀ 0 ℓ ρ g α h p (constViscVelocity μ₀ ℓ ρ g α h) := by
  rw [isDimVelocitySol_iff]
  set C : ℝ := (g * ρ * Real.sin α) / (2 * μ₀)
  set q : ℝ := (Real.cosh (h / (2 * ℓ)))⁻¹
  have harg : ∀ y : ℝ, (h - 2 * y) / (2 * ℓ) = h / (2 * ℓ) + (-1 / ℓ) * y := fun y ↦ by
    field_simp [hℓ]; ring
  set v : ℝ → ℝ := fun y ↦ C * (2 * h * y - y ^ 2 - 2 * ℓ ^ 2 +
    2 * ℓ ^ 2 * Real.cosh (h / (2 * ℓ) + (-1 / ℓ) * y) * q)
  set v' : ℝ → ℝ := fun y ↦
    C * (2 * (h - y) - 2 * ℓ * Real.sinh (h / (2 * ℓ) + (-1 / ℓ) * y) * q)
  set v'' : ℝ → ℝ := fun y ↦
    C * (-2 + 2 * Real.cosh (h / (2 * ℓ) + (-1 / ℓ) * y) * q)
  set v''' : ℝ → ℝ := fun y ↦
    C * (-(2 / ℓ) * Real.sinh (h / (2 * ℓ) + (-1 / ℓ) * y) * q)
  have hv_eq : constViscVelocity μ₀ ℓ ρ g α h = v := funext fun y ↦ by
    rw [constViscVelocity_def, harg y]
  rw [hv_eq]
  have hd1 : ∀ y, HasDerivAt v (v' y) y := by
    intro y
    have hpoly : HasDerivAt (fun t : ℝ ↦ 2 * h * t - t ^ 2 - 2 * ℓ ^ 2) (2 * h - 2 * y) y := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 2 * h * t) (2 * h) y := by
        simpa only [mul_one] using (hasDerivAt_id' y).const_mul (2 * h)
      exact (h1.fun_sub (by simpa using (hasDerivAt_id' y).fun_pow 2)).sub_const (2 * ℓ ^ 2)
    have hch : HasDerivAt (fun t : ℝ ↦ 2 * ℓ ^ 2 * Real.cosh (h / (2 * ℓ) + (-1 / ℓ) * t) * q)
        (2 * ℓ ^ 2 * ((-1 / ℓ) * Real.sinh (h / (2 * ℓ) + (-1 / ℓ) * y)) * q) y :=
      ((hasDerivAt_cosh_aff (h / (2 * ℓ)) (-1 / ℓ) y).const_mul (2 * ℓ ^ 2)).mul_const q
    convert (hpoly.fun_add hch).const_mul C using 1
    dsimp only [v']; field_simp [hℓ]; ring
  have hd2 : ∀ y, HasDerivAt v' (v'' y) y := by
    intro y
    have hsub : HasDerivAt (fun t : ℝ ↦ h - t) (-1) y := by
      simpa using (hasDerivAt_const y h).fun_sub (hasDerivAt_id' y)
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * (h - t)) (-2) y := by
      convert hsub.const_mul 2 using 1; ring
    have hsh : HasDerivAt (fun t : ℝ ↦ 2 * ℓ * Real.sinh (h / (2 * ℓ) + (-1 / ℓ) * t) * q)
        (2 * ℓ * ((-1 / ℓ) * Real.cosh (h / (2 * ℓ) + (-1 / ℓ) * y)) * q) y :=
      ((hasDerivAt_sinh_aff (h / (2 * ℓ)) (-1 / ℓ) y).const_mul (2 * ℓ)).mul_const q
    convert (hlin.fun_sub hsh).const_mul C using 1
    dsimp only [v'']; field_simp [hℓ]; ring
  have hd3 : ∀ y, HasDerivAt v'' (v''' y) y := by
    intro y
    have hch : HasDerivAt (fun t : ℝ ↦ 2 * Real.cosh (h / (2 * ℓ) + (-1 / ℓ) * t) * q)
        (2 * ((-1 / ℓ) * Real.sinh (h / (2 * ℓ) + (-1 / ℓ) * y)) * q) y :=
      ((hasDerivAt_cosh_aff (h / (2 * ℓ)) (-1 / ℓ) y).const_mul 2).mul_const q
    convert (hch.const_add (-2)).const_mul C using 1
    dsimp only [v''']; field_simp [hℓ]
  have hq_mul : Real.cosh (h / (2 * ℓ)) * q = 1 := mul_inv_cancel₀ (Real.cosh_pos _).ne'
  refine ⟨fun y _ ↦ ?_, fun y _ ↦ ?_, ?_, ?_, ?_⟩
  · dsimp only [v]; exact (by fun_prop : ContDiff ℝ 3 _).contDiffAt
  · rw [iteratedDeriv_three_eq_of_hasDerivAt hd1 hd2 hd3 y, (hd1 y).deriv,
      barusViscosity_zero_beta]
    dsimp only [v''', v', C]; field_simp [hℓ, hμ₀]; ring
  · dsimp only [v]; simp only [mul_zero, add_zero]
    linear_combination C * (2 * ℓ ^ 2) * hq_mul
  · rw [iteratedDeriv_two_eq_of_hasDerivAt hd1 hd2 0]
    dsimp only [v'']; simp only [mul_zero, add_zero]
    linear_combination (2 * C) * hq_mul
  · rw [iteratedDeriv_two_eq_of_hasDerivAt hd1 hd2 h]
    dsimp only [v'']
    have hh_arg : h / (2 * ℓ) + -1 / ℓ * h = -(h / (2 * ℓ)) := by field_simp [hℓ]; ring
    rw [hh_arg, Real.cosh_neg]
    linear_combination (2 * C) * hq_mul

/-- Closed-form profile `classicalPressureDepVelocity μ₀ β ρ g α p₁ h` solves the classical
pressure-dependent viscosity BVP `IsClassicalPressureDepSol μ₀ β ρ g α h` with hydrostatic
pressure `classicalPressure ρ g α p₁ h`. -/
theorem classicalPressureDepVelocity_solves {μ₀ β ρ g α p₁ h : ℝ} (hμ₀ : μ₀ ≠ 0)
    (hβ : β ≠ 0) (hρ : ρ ≠ 0) (hg : g ≠ 0) (hcos : Real.cos α ≠ 0) :
    IsClassicalPressureDepSol μ₀ β ρ g α h (classicalPressure ρ g α p₁ h)
      (classicalPressureDepVelocity μ₀ β ρ g α p₁ h) := by
  rw [isClassicalPressureDepSol_iff]
  set k : ℝ := g * β * ρ * Real.cos α
  set K : ℝ := ((Real.cos α)⁻¹ * Real.tan α * Real.exp (-β * (g * h * ρ * Real.cos α + p₁))) /
      (g * β ^ 2 * ρ * μ₀)
  set v : ℝ → ℝ := fun y ↦ K * (Real.exp (k * y) * (1 + k * (h - y)) - k * h - 1)
  set v' : ℝ → ℝ := fun y ↦ K * (k ^ 2 * (h - y) * Real.exp (k * y))
  have hv_eq : classicalPressureDepVelocity μ₀ β ρ g α p₁ h = v := funext fun y ↦ by
    rw [classicalPressureDepVelocity_def]; dsimp only [v, K, k]; ring_nf
  rw [hv_eq]
  have hd1 : ∀ y, HasDerivAt v (v' y) y := by
    intro y
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (k * t)) (k * Real.exp (k * y)) y := by
      have hlin : HasDerivAt (fun t : ℝ ↦ k * t) k y := by
        simpa only [mul_one] using (hasDerivAt_id' y).const_mul k
      simpa [mul_comm] using hlin.exp
    have hsub : HasDerivAt (fun t : ℝ ↦ h - t) (-1) y := by
      simpa using (hasDerivAt_const y h).fun_sub (hasDerivAt_id' y)
    have haff : HasDerivAt (fun t : ℝ ↦ 1 + k * (h - t)) (-k) y := by
      convert (hsub.const_mul k).const_add 1 using 1; ring
    convert (((hexp.fun_mul haff).sub_const (k * h)).sub_const 1).const_mul K using 1
    dsimp only [v']; ring
  refine ⟨fun y _ ↦ ?_, fun y _ ↦ ?_, ?_⟩
  · dsimp only [v]; exact (by fun_prop : ContDiff ℝ 1 _).contDiffAt
  · rw [(hd1 y).deriv, barusViscosity_def, classicalPressure_def]
    dsimp only [v', K, k]
    have hexp_comb :
        Real.exp (β * (p₁ + ρ * g * (h - y) * Real.cos α)) *
          (Real.exp (-β * (g * h * ρ * Real.cos α + p₁)) *
            Real.exp (g * β * ρ * Real.cos α * y)) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]
      have hzero : β * (p₁ + ρ * g * (h - y) * Real.cos α) +
          (-β * (g * h * ρ * Real.cos α + p₁) + g * β * ρ * Real.cos α * y) = 0 := by ring
      rw [hzero, Real.exp_zero]
    rw [Real.tan_eq_sin_div_cos]
    have hsimp : -(μ₀ * Real.exp (β * (p₁ + ρ * g * (h - y) * Real.cos α)) *
        (((Real.cos α)⁻¹ * (Real.sin α / Real.cos α) *
          Real.exp (-β * (g * h * ρ * Real.cos α + p₁))) / (g * β ^ 2 * ρ * μ₀) *
          ((g * β * ρ * Real.cos α) ^ 2 * (h - y) *
            Real.exp (g * β * ρ * Real.cos α * y)))) =
        -(ρ * g * (h - y) * Real.sin α) *
          (Real.exp (β * (p₁ + ρ * g * (h - y) * Real.cos α)) *
            (Real.exp (-β * (g * h * ρ * Real.cos α + p₁)) *
              Real.exp (g * β * ρ * Real.cos α * y))) := by
      field_simp [hμ₀, hβ, hρ, hg, hcos]
    rw [hsimp, hexp_comb, mul_one]
  · dsimp only [v]; rw [mul_zero, Real.exp_zero, sub_zero]; ring

/-- Classical constant-viscosity Nusselt profile `classicalConstViscVelocity μ₀ ρ g α h` solves
the classical velocity BVP `IsClassicalPressureDepSol μ₀ 0 ρ g α h p`. -/
theorem classicalConstViscVelocity_solves {μ₀ ρ g α h : ℝ} (hμ₀ : μ₀ ≠ 0) (p : ℝ → ℝ) :
    IsClassicalPressureDepSol μ₀ 0 ρ g α h p (classicalConstViscVelocity μ₀ ρ g α h) := by
  rw [isClassicalPressureDepSol_iff]
  set C : ℝ := (g * ρ * Real.sin α) / (2 * μ₀)
  set v : ℝ → ℝ := fun y ↦ C * (2 * h * y - y ^ 2)
  set v' : ℝ → ℝ := fun y ↦ C * (2 * h - 2 * y)
  have hv_eq : classicalConstViscVelocity μ₀ ρ g α h = v := funext fun y ↦ by
    rw [classicalConstViscVelocity_def]
  rw [hv_eq]
  have hd1 : ∀ y, HasDerivAt v (v' y) y := by
    intro y
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * h * t) (2 * h) y := by
      simpa only [mul_one] using (hasDerivAt_id' y).const_mul (2 * h)
    exact (h1.fun_sub (by simpa using (hasDerivAt_id' y).fun_pow 2)).const_mul C
  refine ⟨fun y _ ↦ ?_, fun y _ ↦ ?_, ?_⟩
  · dsimp only [v]; exact (by fun_prop : ContDiff ℝ 1 _).contDiffAt
  · rw [(hd1 y).deriv, barusViscosity_zero_beta]
    dsimp only [v', C]; field_simp [hμ₀]
  · dsimp only [v]; ring

/-! ### 3. Non-Dimensionalization Scaling Identities and BVP Equivalence -/

/-- Non-dimensional pressure profile `\pi(\sigma)` equals the rescaled dimensional pressure
`(1 / (\rho g h)) p(h\sigma)` under `\lambda = \ell / h` and `\pi_1 = p_1 / (\rho g h)`. -/
theorem nondimPressure_eq_rescaled {ℓ ρ g α p₁ h : ℝ} (hℓ : ℓ ≠ 0) (hh : h ≠ 0)
    (hρ : ρ ≠ 0) (hg : g ≠ 0) (σ : ℝ) :
    nondimPressure (ℓ / h) α (p₁ / (ρ * g * h)) σ =
      (1 / (ρ * g * h)) * secondGradPressure ℓ ρ g α p₁ h (h * σ) := by
  rw [nondimPressure_def, secondGradPressure_def]
  rw [show 1 / (ℓ / h) = h / ℓ by field_simp [hℓ, hh],
    show -1 / (ℓ / h) = -h / ℓ by field_simp [hℓ, hh],
    show σ / (ℓ / h) = h * σ / ℓ by field_simp [hℓ, hh],
    show -σ / (ℓ / h) = -(h * σ) / ℓ by field_simp [hℓ, hh]]
  field_simp [hℓ, hh, hρ, hg]

/-- Non-dimensional constant-viscosity velocity `u_{\gamma = 0}(\sigma)` equals the rescaled
dimensional velocity `(\mu_0 / (\rho g h^2)) v_{\beta = 0}(h\sigma)`. -/
theorem nondimConstViscVelocity_eq_rescaled {μ₀ ℓ ρ g α h : ℝ} (hℓ : ℓ ≠ 0) (hh : h ≠ 0)
    (hμ₀ : μ₀ ≠ 0) (hρ : ρ ≠ 0) (hg : g ≠ 0) (σ : ℝ) :
    nondimConstViscVelocity (ℓ / h) α σ =
      (μ₀ / (ρ * g * h ^ 2)) * constViscVelocity μ₀ ℓ ρ g α h (h * σ) := by
  rw [nondimConstViscVelocity_def, constViscVelocity_def]
  rw [show (1 - 2 * σ) / (2 * (ℓ / h)) = (h - 2 * (h * σ)) / (2 * ℓ) by field_simp [hℓ, hh],
    show 1 / (2 * (ℓ / h)) = h / (2 * ℓ) by field_simp [hℓ, hh]]
  field_simp [hℓ, hh, hμ₀, hρ, hg]
  ring

/-- Non-dimensional classical pressure-dependent velocity `u_c(\sigma)` equals the rescaled
dimensional velocity `(\mu_0 / (\rho g h^2)) v_c(h\sigma)` under `\gamma = \beta \rho g h`. -/
theorem nondimClassicalVelocity_eq_rescaled {μ₀ β ρ g α p₁ h : ℝ} (hh : h ≠ 0)
    (hμ₀ : μ₀ ≠ 0) (hβ : β ≠ 0) (hρ : ρ ≠ 0) (hg : g ≠ 0) (hcos : Real.cos α ≠ 0) (σ : ℝ) :
    nondimClassicalVelocity (β * ρ * g * h) α (p₁ / (ρ * g * h)) σ =
      (μ₀ / (ρ * g * h ^ 2)) * classicalPressureDepVelocity μ₀ β ρ g α p₁ h (h * σ) := by
  rw [nondimClassicalVelocity_def, classicalPressureDepVelocity_def, Real.tan_eq_sin_div_cos]
  rw [show -(β * ρ * g * h) * (Real.cos α + p₁ / (ρ * g * h)) =
      -β * (g * h * ρ * Real.cos α + p₁) by field_simp [hh, hρ, hg],
    show σ * (β * ρ * g * h) * Real.cos α = h * σ * g * β * ρ * Real.cos α by ring,
    show (1 - σ) * (β * ρ * g * h) * Real.cos α = g * β * ρ * Real.cos α * (h - h * σ) by ring,
    show β * ρ * g * h * Real.cos α = g * h * β * ρ * Real.cos α by ring]
  field_simp [hh, hμ₀, hβ, hρ, hg, hcos]

/-- Non-dimensional classical hydrostatic pressure `\pi_c(\sigma)` equals the rescaled
dimensional hydrostatic pressure `(1 / (\rho g h)) p_c(h\sigma)`. -/
theorem nondimClassicalPressure_eq_rescaled {ρ g α p₁ h : ℝ} (hh : h ≠ 0)
    (hρ : ρ ≠ 0) (hg : g ≠ 0) (σ : ℝ) :
    nondimClassicalPressure α (p₁ / (ρ * g * h)) σ =
      (1 / (ρ * g * h)) * classicalPressure ρ g α p₁ h (h * σ) := by
  rw [nondimClassicalPressure_def, classicalPressure_def]
  field_simp [hh, hρ, hg]

/-- Non-dimensional classical constant-viscosity velocity `u_{c, \gamma = 0}(\sigma)` equals the
rescaled dimensional velocity `(\mu_0 / (\rho g h^2)) v_{c, \beta = 0}(h\sigma)`. -/
theorem nondimClassicalConstViscVelocity_eq_rescaled {μ₀ ρ g α h : ℝ} (hh : h ≠ 0)
    (hμ₀ : μ₀ ≠ 0) (hρ : ρ ≠ 0) (hg : g ≠ 0) (σ : ℝ) :
    nondimClassicalConstViscVelocity α σ =
      (μ₀ / (ρ * g * h ^ 2)) * classicalConstViscVelocity μ₀ ρ g α h (h * σ) := by
  rw [nondimClassicalConstViscVelocity_def, classicalConstViscVelocity_def]
  field_simp [hh, hμ₀, hρ, hg]

/-- Equivalence between the dimensional third-order velocity boundary value problem on `[0, h]`
and the dimensionless third-order velocity boundary value problem on `[0, 1]` under the
rescaling `u(\sigma) = (\mu_0 / (\rho g h^2)) v(h\sigma)`. -/
theorem dim_bvp_iff_nondim_bvp {μ₀ β ℓ ρ g α p₁ h : ℝ} (hh : 0 < h) (hμ₀ : 0 < μ₀)
    (hρ : 0 < ρ) (hg : 0 < g) (hℓ : ℓ ≠ 0) (v : ℝ → ℝ) :
    IsDimVelocitySol μ₀ β ℓ ρ g α h (secondGradPressure ℓ ρ g α p₁ h) v ↔
      IsNondimVelocitySol (ℓ / h) (β * ρ * g * h) α
        (nondimPressure (ℓ / h) α (p₁ / (ρ * g * h)))
        (fun σ ↦ (μ₀ / (ρ * g * h ^ 2)) * v (h * σ)) := by
  rw [isDimVelocitySol_iff, isNondimVelocitySol_iff]
  set cu : ℝ := μ₀ / (ρ * g * h ^ 2)
  set u : ℝ → ℝ := fun σ ↦ cu * v (h * σ)
  have hh0 : h ≠ 0 := hh.ne'
  have hμ0 : μ₀ ≠ 0 := hμ₀.ne'
  have hρ0 : ρ ≠ 0 := hρ.ne'
  have hg0 : g ≠ 0 := hg.ne'
  have hcu0 : cu ≠ 0 := by dsimp only [cu]; positivity
  have hmem_iff : ∀ σ : ℝ, σ ∈ Set.Icc (0 : ℝ) 1 ↔ h * σ ∈ Set.Icc (0 : ℝ) h := by
    intro σ; simp only [Set.mem_Icc]
    exact ⟨fun ⟨h0, h1⟩ ↦ ⟨mul_nonneg hh.le h0, by simpa using mul_le_mul_of_nonneg_left h1 hh.le⟩,
      fun ⟨h0, h1⟩ ↦ ⟨nonneg_of_mul_nonneg_right h0 hh,
        (mul_le_mul_iff_right₀ hh).mp (by simpa using h1)⟩⟩
  have hσ_mem : ∀ y ∈ Set.Icc (0 : ℝ) h, y / h ∈ Set.Icc (0 : ℝ) 1 := fun y hy ↦ by
    rwa [hmem_iff, mul_div_cancel₀ y hh0]
  have hode_pt : ∀ σ : ℝ,
      (ℓ / h) ^ 2 * iteratedDeriv 3 u σ -
        Real.exp ((β * ρ * g * h) * nondimPressure (ℓ / h) α (p₁ / (ρ * g * h)) σ) * deriv u σ +
        (1 - σ) * Real.sin α =
      (1 / (ρ * g * h)) *
        (μ₀ * ℓ ^ 2 * iteratedDeriv 3 v (h * σ) -
          barusViscosity μ₀ β (secondGradPressure ℓ ρ g α p₁ h (h * σ)) * deriv v (h * σ) +
          ρ * g * (h - h * σ) * Real.sin α) := by
    intro σ
    rw [iteratedDeriv_three_scale cu h v σ, deriv_scale cu h v σ,
      nondimPressure_eq_rescaled hℓ hh0 hρ0 hg0 σ, barusViscosity_def]
    rw [show (β * ρ * g * h) * ((1 / (ρ * g * h)) * secondGradPressure ℓ ρ g α p₁ h (h * σ)) =
        β * secondGradPressure ℓ ρ g α p₁ h (h * σ) by field_simp [hh0, hρ0, hg0]]
    dsimp only [cu]; field_simp [hh0, hμ0, hρ0, hg0]
  constructor
  · rintro ⟨hc3, hode, hv0, hvd20, hvd2h⟩
    refine ⟨fun σ hσ ↦ (contDiffAt_scale_iff hcu0 hh0 v σ).mpr (hc3 (h * σ) ((hmem_iff σ).mp hσ)),
      fun σ hσ ↦ ?_, by rw [mul_zero, hv0, mul_zero],
      by rw [iteratedDeriv_two_scale cu h v 0, mul_zero, hvd20, mul_zero],
      by rw [iteratedDeriv_two_scale cu h v 1, mul_one, hvd2h, mul_zero]⟩
    have h1 := hode (h * σ) ((hmem_iff σ).mp hσ)
    have h2 := hode_pt σ
    linear_combination h2 + (1 / (ρ * g * h)) * h1
  · rintro ⟨hc3, hode, hu0, hud20, hud21⟩
    refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_, ?_, ?_, ?_⟩
    · have hc := (contDiffAt_scale_iff hcu0 hh0 v (y / h)).mp (hc3 (y / h) (hσ_mem y hy))
      rwa [mul_div_cancel₀ y hh0] at hc
    · have h1 := hode (y / h) (hσ_mem y hy)
      have h2 := hode_pt (y / h)
      rw [mul_div_cancel₀ y hh0] at h2
      have hscale0 : (1 / (ρ * g * h)) *
          (μ₀ * ℓ ^ 2 * iteratedDeriv 3 v y -
            barusViscosity μ₀ β (secondGradPressure ℓ ρ g α p₁ h y) * deriv v y +
            ρ * g * (h - y) * Real.sin α) = 0 := by linear_combination -h2 + h1
      have hne : (1 : ℝ) / (ρ * g * h) ≠ 0 := by positivity
      have hzero := (mul_eq_zero.mp hscale0).resolve_left hne
      linear_combination hzero
    · rw [mul_zero] at hu0
      exact (mul_eq_zero.mp hu0).resolve_left hcu0
    · rw [iteratedDeriv_two_scale cu h v 0, mul_zero] at hud20
      exact (mul_eq_zero.mp hud20).resolve_left (mul_ne_zero hcu0 (pow_ne_zero 2 hh0))
    · rw [iteratedDeriv_two_scale cu h v 1, mul_one] at hud21
      exact (mul_eq_zero.mp hud21).resolve_left (mul_ne_zero hcu0 (pow_ne_zero 2 hh0))

end Papers.arxiv_2507_01986
