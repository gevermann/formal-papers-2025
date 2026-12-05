module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tan-Dat Khuu, Trung-Hieu Huynh, Hoang-Hung
   Vo, "Liouville--Type Results for Infinity Elliptic Equations Involving Gradient and
   Hardy--Hénon Nonlinearities", arXiv:2511.16116, https://arxiv.org/abs/2511.16116. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.SublinearInfinityComparison

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Radial Calculus, ODE Balance Parameters, LEM Implicit Thickness, and Dead-Core Profiles

This module formalizes in Lean with standard axioms the radial fractional $\infty$-Laplacian
calculus, closed-form power-law ODE balances, generalized Lane–Emden–Matukuma (LEM) implicit
thickness equations, and dead-core radial barrier profiles from Khuu–Huynh–Vo (`arXiv:2511.16116`).

## Main declarations

* `radial_gradient_and_fracInftyLaplacian`, `radial_gradient_and_fracInftyLaplacian_of_lt_two`,
  `radial_fracInftyLaplacian_of_deriv_ne_zero`,
  `radial_gradient_and_fracInftyLaplacian_of_deriv_nonneg`, `boundaryBarrier`,
  `boundaryBarrier_exponent_neg`, `boundaryBarrier_grad_exponent_neg`:
  radial calculus for $\Delta_\infty^\beta(h(\|x - x_0\|)) = |h'(\|x - x_0\|)|^{2-\beta}
  h''(\|x - x_0\|)$ and power-law boundary-barrier identities.
* `powerProfile`, `potentialExp`, `potentialCoeff`, `potentialThickness`, `potentialExp_balance`,
  `potentialCoeff_balance`, `potentialProfile_ode`, `ode_supersol_of_potentialProfile`:
  potential-balance radial parameters and ODE solution.
* `gradExp`, `gradCoeff`, `gradCoeffPrinted`, `gradThickness`, `gradExpPure`, `gradCoeffPure`,
  `gradExp_balance`, `gradCoeff_balance`, `gradProfile_ode`, `ode_supersol_of_gradProfile`,
  `gradCoeffPrinted_fails_balance`:
  gradient-balance parameters, exact balances, and counterexample at $q > 0$.
* `combinedExp`, `combinedCoeff`, `combinedThickness`, `ode_supersol_of_combinedProfile`:
  combined Hardy–Hénon parameters and universal ODE supersolution inequality.
* `lemExp2`, `lemCoeff2Base`, `lemCoeff2`, `lemExp`, `lemCoeff`, `lemChi`, `lemBoundaryMap`,
  `one_add_sq_neg_rpow_le`, `one_add_sq_neg_rpow_le_one`, `existsUnique_lemThickness`,
  `existsUnique_lemThickness_of_table1`, `ode_supersol_of_lemProfile`,
  `not_exists_lemThickness_of_alpha_five_halves`,
  `lemAsymptoticWeight_tendsto_zero_of_alpha_five_halves`:
  LEM parameters, weight bounds, unique implicit thickness, and unguarded-bound counterexample.
* `deadCoreProfile`, `deadCoreBarrier`, `deadCoreBarrier_contDiffAt_one`,
  `deadCoreBarrier_contDiffAt_two_off_sphere`, `deadCoreBarrier_contDiffAt_two`,
  `deadCoreBarrier_annulus_calculus`,
  `gradient_eq_zero_and_inner_hessianOperator_nonpos_of_le_deadCoreBarrier`,
  `plateau_of_le_deadCoreBarrier_sphere`, `plateau_of_sSup_ball_lt`:
  dead-core barrier regularity, annulus PDEs, free-boundary Hessian bound, and plateau criteria.

## Source correspondence

Corresponds to `...tex`: boundary barrier
(`\label{proof:barr2}`–`\label{proof:barr4}`, lines 1370–1416), Section 4 radial calculus
(`\label{sec: 4}`, lines 1471–1500), ODE balances (`\label{eq: rad_2_1}`–`\label{cond_2}`, lines
1542–1679, extending `cases` to cover $p_1 = p_2$), LEM implicit thickness
(`\label{cond:r_finite}`–`\label{1'}`, lines 1689–1752), and dead-core barrier & plateau criterion
(`\label{u_solution_2}`, lines 1817–1858).

## Formalization notes

1. In `\label{gradient_term_2}` and `\label{gradient_term_3}` (lines 1644 and 1655 of
   `arXiv:2511.16116v1`), the denominator of the radicand for $\tau_1(c, \beta, m, q)$ is printed
   as $(4 - m - \beta)^{3 - m - \beta - q}$, missing both $(1 + q)$ from $p_1 - 1$ and the full
   exponent $3 - m - \beta$. Solving `\label{proof_rad_2_1_b}` / `\label{proof_rad_2_1_c}` gives
   $(4 - m - \beta)^{3 - m - \beta} (1 + q)$ (`gradCoeff_balance`; `gradCoeffPrinted_fails_balance`
   witnesses failure at $q = 1$).
2. In `\label{cond_3}`, `\label{1'}`, and Remark 1 (lines 1699, 1751, 2023, 2190 of
   `arXiv:2511.16116v1`), $0 \le \alpha < \frac{(4-\beta-m)(3-\beta-\gamma)}{2(3-\beta-m)}$ omits
   $\alpha < \frac{4 - \beta}{2}$ needed when $p_2^* < p_1^*$. At $\beta = \gamma = q = 0$, $m = 2$,
   $\alpha = 5/2$, `\label{1'}` has no solution for $d \ge \tau^*$
   (`not_exists_lemThickness_of_alpha_five_halves`) and Remark 1's weight tends to $0$
   (`lemAsymptoticWeight_tendsto_zero_of_alpha_five_halves`).
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace Metric Set Topology
open scoped Gradient

namespace Papers.arxiv_2511_16116

/-! ### Section 1: Radial Fractional $\infty$-Laplacian Calculus and Boundary Barrier -/

section BoundaryBarrierNormed
variable {E : Type*} [NormedAddCommGroup E]

/-- Radial power boundary barrier `‖x - y₀‖ ^ α - r₁ ^ α`. -/
@[expose] def boundaryBarrier (α r₁ : ℝ) (y₀ x : E) : ℝ := ‖x - y₀‖ ^ α - r₁ ^ α
theorem boundaryBarrier_def (α r₁ : ℝ) (y₀ x : E) :
    boundaryBarrier α r₁ y₀ x = ‖x - y₀‖ ^ α - r₁ ^ α := rfl
theorem boundaryBarrier_sphere_eq_zero {α r₁ : ℝ} {y₀ x : E}
    (hx : x ∈ Metric.sphere y₀ r₁) : boundaryBarrier α r₁ y₀ x = 0 := by
  rw [boundaryBarrier_def, mem_sphere_iff_norm.mp hx, sub_self]
theorem boundaryBarrier_pos_of_gt {α r₁ : ℝ} (hα : 0 < α) (hr₁ : 0 ≤ r₁) {y₀ x : E}
    (hx : r₁ < ‖x - y₀‖) : 0 < boundaryBarrier α r₁ y₀ x :=
  sub_pos.mpr (Real.rpow_lt_rpow hr₁ hx hα)
end BoundaryBarrierNormed

section RadialCalculus
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem radial_gradient_and_fracInftyLaplacian {h : ℝ → ℝ} {x₀ x : E} (hne : x ≠ x₀)
    (hh : ContDiffAt ℝ 2 h ‖x - x₀‖) {β : ℝ} (hβ : β < 2 ∨ deriv h ‖x - x₀‖ ≠ 0) :
    ContDiffAt ℝ 2 (fun y : E ↦ h ‖y - x₀‖) x ∧
      ∇ (fun y : E ↦ h ‖y - x₀‖) x = (deriv h ‖x - x₀‖ / ‖x - x₀‖) • (x - x₀) ∧
      ‖∇ (fun y : E ↦ h ‖y - x₀‖) x‖ = |deriv h ‖x - x₀‖| ∧
      ‖∇ (fun y : E ↦ h ‖y - x₀‖) x‖ ^ (-β) *
          TauCeti.PDE.infinityLaplacian (fun y : E ↦ h ‖y - x₀‖) x =
        |deriv h ‖x - x₀‖| ^ (2 - β) * iteratedDeriv 2 h ‖x - x₀‖ := by
  obtain ⟨hcd, hgrad_raw, hinf⟩ := TauCeti.PDE.radial_gradient_and_infinityLaplacian hne hh
  have hnorm_pos : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hgrad : ∇ (fun y : E ↦ h ‖y - x₀‖) x = (deriv h ‖x - x₀‖ / ‖x - x₀‖) • (x - x₀) := by
    rw [hgrad_raw, smul_smul, div_eq_mul_inv]
  have hgn : ‖∇ (fun y : E ↦ h ‖y - x₀‖) x‖ = |deriv h ‖x - x₀‖| := by
    rw [hgrad, norm_smul, Real.norm_eq_abs, abs_div, abs_norm, div_mul_cancel₀ _ hnorm_pos.ne']
  refine ⟨hcd, hgrad, hgn, ?_⟩; rw [hgn, hinf]
  by_cases hd : deriv h ‖x - x₀‖ = 0
  · simp [hd, Real.zero_rpow (sub_pos.mpr (hβ.resolve_right (not_not.mpr hd))).ne']
  · have had : 0 < |deriv h ‖x - x₀‖| := abs_pos.mpr hd
    rw [← sq_abs (deriv h ‖x - x₀‖), ← Real.rpow_natCast |deriv h ‖x - x₀‖| 2,
      ← mul_assoc, ← Real.rpow_add had]; congr 2; push_cast; ring

theorem radial_gradient_and_fracInftyLaplacian_of_lt_two {h : ℝ → ℝ} {x₀ x : E} (hne : x ≠ x₀)
    (hh : ContDiffAt ℝ 2 h ‖x - x₀‖) {β : ℝ} (hβ : β < 2) :
    ContDiffAt ℝ 2 (fun y : E ↦ h ‖y - x₀‖) x ∧
      ∇ (fun y : E ↦ h ‖y - x₀‖) x = (deriv h ‖x - x₀‖ / ‖x - x₀‖) • (x - x₀) ∧
      ‖∇ (fun y : E ↦ h ‖y - x₀‖) x‖ = |deriv h ‖x - x₀‖| ∧
      ‖∇ (fun y : E ↦ h ‖y - x₀‖) x‖ ^ (-β) *
          TauCeti.PDE.infinityLaplacian (fun y : E ↦ h ‖y - x₀‖) x =
        |deriv h ‖x - x₀‖| ^ (2 - β) * iteratedDeriv 2 h ‖x - x₀‖ :=
  radial_gradient_and_fracInftyLaplacian hne hh (Or.inl hβ)
theorem radial_fracInftyLaplacian_of_deriv_ne_zero {h : ℝ → ℝ} {x₀ x : E} (hne : x ≠ x₀)
    (hh : ContDiffAt ℝ 2 h ‖x - x₀‖) (hd : deriv h ‖x - x₀‖ ≠ 0) (β : ℝ) :
    ‖∇ (fun y : E ↦ h ‖y - x₀‖) x‖ ^ (-β) *
        TauCeti.PDE.infinityLaplacian (fun y : E ↦ h ‖y - x₀‖) x =
      |deriv h ‖x - x₀‖| ^ (2 - β) * iteratedDeriv 2 h ‖x - x₀‖ :=
  (radial_gradient_and_fracInftyLaplacian hne hh (Or.inr hd)).2.2.2
theorem radial_gradient_and_fracInftyLaplacian_of_deriv_nonneg {h : ℝ → ℝ} {x₀ x : E} (hne : x ≠ x₀)
    (hh : ContDiffAt ℝ 2 h ‖x - x₀‖) (hd : 0 ≤ deriv h ‖x - x₀‖)
    {β : ℝ} (hβ : β < 2 ∨ deriv h ‖x - x₀‖ ≠ 0) :
    ‖∇ (fun y : E ↦ h ‖y - x₀‖) x‖ = deriv h ‖x - x₀‖ ∧
      ‖∇ (fun y : E ↦ h ‖y - x₀‖) x‖ ^ (-β) *
          TauCeti.PDE.infinityLaplacian (fun y : E ↦ h ‖y - x₀‖) x =
        (deriv h ‖x - x₀‖) ^ (2 - β) * iteratedDeriv 2 h ‖x - x₀‖ := by
  obtain ⟨_, _, hgn, hlap⟩ := radial_gradient_and_fracInftyLaplacian hne hh hβ
  rw [abs_of_nonneg hd] at hgn hlap; exact ⟨hgn, hlap⟩

private lemma rpow_sub_const_deriv {α c r : ℝ} (hr : r ≠ 0) :
    ContDiffAt ℝ 2 (fun t : ℝ ↦ t ^ α - c) r ∧
      deriv (fun t : ℝ ↦ t ^ α - c) r = α * r ^ (α - 1) ∧
      iteratedDeriv 2 (fun t : ℝ ↦ t ^ α - c) r = α * (α - 1) * r ^ (α - 2) := by
  have hcd : ContDiffAt ℝ 2 (fun t : ℝ ↦ t ^ α - c) r :=
    (contDiffAt_id.rpow_const_of_ne hr).sub contDiffAt_const
  have hd1_all : ∀ t : ℝ, t ≠ 0 → deriv (fun s : ℝ ↦ s ^ α - c) t = α * t ^ (α - 1) := fun t ht ↦ by
    simpa only [sub_zero, one_mul] using
      ((Real.hasDerivAt_rpow_const (p := α) (Or.inl ht)).fun_sub (hasDerivAt_const t c)).deriv
  have hd1_ev : deriv (fun s : ℝ ↦ s ^ α - c) =ᶠ[𝓝 r] fun s : ℝ ↦ α * s ^ (α - 1) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨{t : ℝ | t ≠ 0}, isOpen_ne.mem_nhds hr, hd1_all⟩
  have hd2 : iteratedDeriv 2 (fun t : ℝ ↦ t ^ α - c) r = α * (α - 1) * r ^ (α - 2) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_ev.deriv_eq]
    have hd := (Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl hr)).const_mul α
    rw [hd.deriv, show α - 1 - 1 = α - 2 by ring]; ring
  exact ⟨hcd, hd1_all r hr, hd2⟩

theorem boundaryBarrier_contDiffAt (α r₁ : ℝ) {y₀ x : E} (hne : x ≠ y₀) :
    ContDiffAt ℝ 2 (boundaryBarrier α r₁ y₀) x :=
  (radial_gradient_and_fracInftyLaplacian hne
    (rpow_sub_const_deriv (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))).1 (Or.inl one_lt_two)).1
theorem boundaryBarrier_gradient (α r₁ : ℝ) {y₀ x : E} (hne : x ≠ y₀) :
    ∇ (boundaryBarrier α r₁ y₀) x = (α * ‖x - y₀‖ ^ (α - 2)) • (x - y₀) := by
  have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨hcd, hd1, _⟩ := rpow_sub_const_deriv (α := α) (c := r₁ ^ α) hpos.ne'
  have hgrad := (radial_gradient_and_fracInftyLaplacian hne hcd (Or.inl one_lt_two)).2.1
  change ∇ (boundaryBarrier α r₁ y₀) x = _ at hgrad
  rw [hgrad, hd1, mul_div_assoc, ← Real.rpow_sub_one hpos.ne']; congr 3; ring
theorem boundaryBarrier_norm_gradient {α : ℝ} (hα : 0 ≤ α) (r₁ : ℝ) {y₀ x : E} (hne : x ≠ y₀) :
    ‖∇ (boundaryBarrier α r₁ y₀) x‖ = α * ‖x - y₀‖ ^ (α - 1) := by
  have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨hcd, hd1, _⟩ := rpow_sub_const_deriv (α := α) (c := r₁ ^ α) hpos.ne'
  have hgn := (radial_gradient_and_fracInftyLaplacian hne hcd (Or.inl one_lt_two)).2.2.1
  change ‖∇ (boundaryBarrier α r₁ y₀) x‖ = _ at hgn
  rw [hgn, hd1, abs_of_nonneg (mul_nonneg hα (Real.rpow_nonneg hpos.le _))]

theorem boundaryBarrier_fracInftyLaplacian {α : ℝ} (hα : 0 < α) (r₁ β : ℝ) {y₀ x : E}
    (hne : x ≠ y₀) :
    ‖∇ (boundaryBarrier α r₁ y₀) x‖ ^ (-β) *
        TauCeti.PDE.infinityLaplacian (boundaryBarrier α r₁ y₀) x =
      α ^ (3 - β) * (α - 1) * ‖x - y₀‖ ^ ((3 - β) * α - 4 + β) := by
  have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨hcd, hd1, hd2⟩ := rpow_sub_const_deriv (α := α) (c := r₁ ^ α) hpos.ne'
  have hlap := radial_fracInftyLaplacian_of_deriv_ne_zero hne hcd
    (by rw [hd1]; exact mul_ne_zero hα.ne' (Real.rpow_pos_of_pos hpos _).ne') β
  change ‖∇ (boundaryBarrier α r₁ y₀) x‖ ^ (-β) *
      TauCeti.PDE.infinityLaplacian (boundaryBarrier α r₁ y₀) x = _ at hlap
  rw [hlap, hd1, hd2, abs_of_nonneg (mul_nonneg hα.le (Real.rpow_nonneg hpos.le _)),
    Real.mul_rpow hα.le (Real.rpow_nonneg hpos.le _), ← Real.rpow_mul hpos.le]
  have hα_pow : α ^ (2 - β) * α = α ^ (3 - β) := by
    conv_lhs => rhs; rw [← Real.rpow_one α]
    rw [← Real.rpow_add hα]; congr 1; ring
  have hr_pow : ‖x - y₀‖ ^ ((α - 1) * (2 - β)) * ‖x - y₀‖ ^ (α - 2) =
      ‖x - y₀‖ ^ ((3 - β) * α - 4 + β) := by rw [← Real.rpow_add hpos]; congr 1; ring
  calc α ^ (2 - β) * ‖x - y₀‖ ^ ((α - 1) * (2 - β)) * (α * (α - 1) * ‖x - y₀‖ ^ (α - 2))
      = (α ^ (2 - β) * α) * (α - 1) *
          (‖x - y₀‖ ^ ((α - 1) * (2 - β)) * ‖x - y₀‖ ^ (α - 2)) := by ring
    _ = α ^ (3 - β) * (α - 1) * ‖x - y₀‖ ^ ((3 - β) * α - 4 + β) := by rw [hα_pow, hr_pow]

theorem boundaryBarrier_fracInftyLaplacian_neg {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (r₁ β : ℝ)
    {y₀ x : E} (hne : x ≠ y₀) :
    ‖∇ (boundaryBarrier α r₁ y₀) x‖ ^ (-β) *
        TauCeti.PDE.infinityLaplacian (boundaryBarrier α r₁ y₀) x < 0 := by
  rw [boundaryBarrier_fracInftyLaplacian hα0 r₁ β hne]
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hα0 _) (sub_neg.mpr hα1))
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) _)

theorem boundaryBarrier_exponent_neg {α β : ℝ} (hβ : β ≤ 2) (hα : α < 1) :
    (3 - β) * α - 4 + β < 0 := by nlinarith
theorem boundaryBarrier_grad_exponent_neg {α m q : ℝ} (hm : 0 < m) (hq : 0 ≤ q)
    (hα : α < m / (m + q)) : (α - 1) * m < 0 ∧ α * q + (α - 1) * m < 0 := by
  have h1 : α * (m + q) < m := (lt_div_iff₀ (by linarith)).mp hα
  exact ⟨mul_neg_of_neg_of_pos (sub_neg.mpr (by nlinarith)) hm, by linarith⟩

end RadialCalculus

/-! ### Section 2: Power-Profile Calculus and Potential / Gradient / Combined ODE Balances -/

section PowerProfiles

/-- Radial power profile $h(s) = \tau s^p$. -/
@[expose] def powerProfile (τ p s : ℝ) : ℝ := τ * s ^ p
theorem powerProfile_def (τ p s : ℝ) : powerProfile τ p s = τ * s ^ p := rfl
@[simp] theorem powerProfile_zero (τ : ℝ) {p : ℝ} (hp : 0 < p) : powerProfile τ p 0 = 0 := by
  rw [powerProfile_def, Real.zero_rpow hp.ne', mul_zero]
theorem powerProfile_nonneg {τ p s : ℝ} (hτ : 0 ≤ τ) (hs : 0 ≤ s) : 0 ≤ powerProfile τ p s :=
  mul_nonneg hτ (Real.rpow_nonneg hs p)
theorem powerProfile_contDiffAt (τ p : ℝ) {s : ℝ} (hs : 0 < s) :
    ContDiffAt ℝ 2 (powerProfile τ p) s :=
  contDiffAt_const.mul (contDiffAt_id.rpow_const_of_ne hs.ne')
theorem powerProfile_deriv (τ p : ℝ) {s : ℝ} (hs : 0 < s) :
    deriv (powerProfile τ p) s = τ * p * s ^ (p - 1) := by
  have h := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hs.ne')).const_mul τ
  rw [show powerProfile τ p = fun y : ℝ ↦ τ * y ^ p from rfl, h.deriv, mul_assoc]
theorem powerProfile_deriv_pos {τ p s : ℝ} (hτ : 0 < τ) (hp : 0 < p) (hs : 0 < s) :
    0 < deriv (powerProfile τ p) s := by
  rw [powerProfile_deriv τ p hs]; exact mul_pos (mul_pos hτ hp) (Real.rpow_pos_of_pos hs _)
theorem powerProfile_iteratedDeriv_two (τ p : ℝ) {s : ℝ} (hs : 0 < s) :
    iteratedDeriv 2 (powerProfile τ p) s = τ * p * (p - 1) * s ^ (p - 2) := by
  have hd1_ev : deriv (powerProfile τ p) =ᶠ[𝓝 s] fun t : ℝ ↦ τ * p * t ^ (p - 1) := by
    filter_upwards [Ioi_mem_nhds hs] with t ht; exact powerProfile_deriv τ p ht
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_ev.deriv_eq]
  have h := (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hs.ne')).const_mul (τ * p)
  rw [h.deriv, show p - 1 - 1 = p - 2 by ring]; ring

theorem powerProfile_lhs_eq {τ p s : ℝ} (hτ : 0 < τ) (hp : 0 < p) (hs : 0 < s) (β : ℝ) :
    iteratedDeriv 2 (powerProfile τ p) s * (deriv (powerProfile τ p) s) ^ (2 - β) =
      τ ^ (3 - β) * p ^ (3 - β) * (p - 1) * s ^ ((p - 2) + (p - 1) * (2 - β)) := by
  rw [powerProfile_iteratedDeriv_two τ p hs, powerProfile_deriv τ p hs,
    Real.mul_rpow (mul_pos hτ hp).le (Real.rpow_nonneg hs.le _),
    Real.mul_rpow hτ.le hp.le, ← Real.rpow_mul hs.le]
  have hτ_pow : τ * τ ^ (2 - β) = τ ^ (3 - β) := by
    conv_lhs => lhs; rw [← Real.rpow_one τ]
    rw [← Real.rpow_add hτ]; congr 1; ring
  have hp_pow : p * p ^ (2 - β) = p ^ (3 - β) := by
    conv_lhs => lhs; rw [← Real.rpow_one p]
    rw [← Real.rpow_add hp]; congr 1; ring
  have hs_pow : s ^ (p - 2) * s ^ ((p - 1) * (2 - β)) = s ^ ((p - 2) + (p - 1) * (2 - β)) :=
    (Real.rpow_add hs _ _).symm
  calc τ * p * (p - 1) * s ^ (p - 2) * (τ ^ (2 - β) * p ^ (2 - β) * s ^ ((p - 1) * (2 - β)))
      = (τ * τ ^ (2 - β)) * (p * p ^ (2 - β)) * (p - 1) *
          (s ^ (p - 2) * s ^ ((p - 1) * (2 - β))) := by ring
    _ = τ ^ (3 - β) * p ^ (3 - β) * (p - 1) * s ^ ((p - 2) + (p - 1) * (2 - β)) := by
        rw [hτ_pow, hp_pow, hs_pow]

theorem powerProfile_at_thickness {τ p d : ℝ} (hτ : 0 < τ) (hp : 0 < p) (hd : 0 ≤ d) :
    powerProfile τ p ((d / τ) ^ (1 / p)) = d := by
  rw [powerProfile_def, one_div, Real.rpow_inv_rpow (div_nonneg hd hτ.le) hp.ne',
    mul_div_cancel₀ _ hτ.ne']

/-! #### Potential-Balance Parameters -/
/-- Potential-balance exponent $p_2 = (4 - \beta + \alpha) / (3 - \beta - \gamma)$. -/
@[expose] def potentialExp (β γ α : ℝ) : ℝ := (4 - β + α) / (3 - β - γ)
/-- Potential-balance coefficient $\tau_2(\lambda, \gamma, \beta, \alpha)$. -/
@[expose] def potentialCoeff (lam γ β α : ℝ) : ℝ :=
  (lam * (3 - β - γ) ^ (4 - β) / ((4 - β + α) ^ (3 - β) * (1 + α + γ))) ^ (1 / (3 - β - γ))
/-- Annulus thickness $(d / \tau_2)^{1 / p_2}$ attaining height $d$ (`\label{radial_sol_c=0}`). -/
@[expose] def potentialThickness (d lam γ β α : ℝ) : ℝ :=
  (d / potentialCoeff lam γ β α) ^ (1 / potentialExp β γ α)
theorem potentialExp_def (β γ α : ℝ) : potentialExp β γ α = (4 - β + α) / (3 - β - γ) := rfl
theorem potentialCoeff_def (lam γ β α : ℝ) :
    potentialCoeff lam γ β α = (lam * (3 - β - γ) ^ (4 - β) /
      ((4 - β + α) ^ (3 - β) * (1 + α + γ))) ^ (1 / (3 - β - γ)) := rfl
theorem potentialThickness_def (d lam γ β α : ℝ) : potentialThickness d lam γ β α =
    (d / potentialCoeff lam γ β α) ^ (1 / potentialExp β γ α) := rfl
theorem one_lt_potentialExp {β γ α : ℝ} (hβγ : β + γ < 3) (hαγ : -1 < α + γ) :
    1 < potentialExp β γ α := by rw [potentialExp_def, lt_div_iff₀ (by linarith)]; linarith
theorem potentialExp_pos {β γ α : ℝ} (hβγ : β + γ < 3) (hαγ : -1 < α + γ) :
    0 < potentialExp β γ α := zero_lt_one.trans (one_lt_potentialExp hβγ hαγ)
theorem potentialCoeff_pos {lam γ β α : ℝ} (hlam : 0 < lam) (hβγ : β + γ < 3)
    (hαγ : -1 < α + γ) : 0 < potentialCoeff lam γ β α := by
  rw [potentialCoeff_def]
  exact Real.rpow_pos_of_pos (div_pos (mul_pos hlam (Real.rpow_pos_of_pos (by linarith) _))
    (mul_pos (Real.rpow_pos_of_pos (by linarith) _) (by linarith))) _
theorem potentialThickness_nonneg {d lam γ β α : ℝ} (hd : 0 ≤ d) (hlam : 0 < lam)
    (hβγ : β + γ < 3) (hαγ : -1 < α + γ) : 0 ≤ potentialThickness d lam γ β α :=
  Real.rpow_nonneg (div_nonneg hd (potentialCoeff_pos hlam hβγ hαγ).le) _
theorem potentialThickness_pos {d lam γ β α : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hβγ : β + γ < 3) (hαγ : -1 < α + γ) : 0 < potentialThickness d lam γ β α :=
  Real.rpow_pos_of_pos (div_pos hd (potentialCoeff_pos hlam hβγ hαγ)) _
theorem potentialExp_balance {β γ α : ℝ} (hβγ : β + γ < 3) :
    (potentialExp β γ α - 2) + (potentialExp β γ α - 1) * (2 - β) =
      potentialExp β γ α * γ + α := by
  rw [potentialExp_def]; have hden : 3 - β - γ ≠ 0 := by linarith
  field_simp [hden]; ring

theorem potentialCoeff_balance {lam γ β α : ℝ} (hlam : 0 < lam) (hβγ : β + γ < 3)
    (hαγ : -1 < α + γ) :
    (potentialCoeff lam γ β α) ^ (3 - β) * (potentialExp β γ α) ^ (3 - β) *
        (potentialExp β γ α - 1) = lam * (potentialCoeff lam γ β α) ^ γ := by
  set τ := potentialCoeff lam γ β α; set p := potentialExp β γ α
  have hτ := potentialCoeff_pos hlam hβγ hαγ
  have hden : 0 < 3 - β - γ := by linarith
  have hnum : 0 < 4 - β + α := by linarith
  have h1 : 0 < 1 + α + γ := by linarith
  have hτ_pow : τ ^ (3 - β - γ) =
      lam * (3 - β - γ) ^ (4 - β) / ((4 - β + α) ^ (3 - β) * (1 + α + γ)) := by
    dsimp [τ]; rw [potentialCoeff_def, one_div, Real.rpow_inv_rpow
      (div_nonneg (mul_nonneg hlam.le (Real.rpow_nonneg hden.le _))
        (mul_nonneg (Real.rpow_nonneg hnum.le _) h1.le)) hden.ne']
  have hp_pow : p ^ (3 - β) * (p - 1) =
      ((4 - β + α) ^ (3 - β) * (1 + α + γ)) / (3 - β - γ) ^ (4 - β) := by
    rw [show p - 1 = (1 + α + γ) / (3 - β - γ) by
      dsimp [p]; rw [potentialExp_def]; field_simp [hden.ne']; ring]
    dsimp [p]; rw [potentialExp_def, Real.div_rpow hnum.le hden.le, div_mul_div_comm,
      ← Real.rpow_add_one hden.ne']; congr 2; ring
  have hmain : τ ^ (3 - β - γ) * (p ^ (3 - β) * (p - 1)) = lam := by
    rw [hτ_pow, hp_pow]
    have h4 : (3 - β - γ) ^ (4 - β) ≠ 0 := (Real.rpow_pos_of_pos hden _).ne'
    have h3 : (4 - β + α) ^ (3 - β) ≠ 0 := (Real.rpow_pos_of_pos hnum _).ne'
    field_simp [h4, h3, h1.ne']
  calc τ ^ (3 - β) * p ^ (3 - β) * (p - 1)
      = (τ ^ (3 - β - γ) * (p ^ (3 - β) * (p - 1))) * τ ^ γ := by
        rw [show τ ^ (3 - β) = τ ^ (3 - β - γ) * τ ^ γ by
          rw [← Real.rpow_add hτ]; congr 1; ring]; ring
    _ = lam * τ ^ γ := by rw [hmain]

theorem potentialProfile_ode {lam γ β α s : ℝ} (hlam : 0 < lam) (hβγ : β + γ < 3)
    (hαγ : -1 < α + γ) (hs : 0 < s) :
    let h := powerProfile (potentialCoeff lam γ β α) (potentialExp β γ α)
    iteratedDeriv 2 h s * (deriv h s) ^ (2 - β) = lam * s ^ α * (h s) ^ γ := by
  intro h; set τ := potentialCoeff lam γ β α; set p := potentialExp β γ α
  rw [show h = powerProfile τ p from rfl,
    powerProfile_lhs_eq (potentialCoeff_pos hlam hβγ hαγ) (potentialExp_pos hβγ hαγ) hs β,
    potentialCoeff_balance hlam hβγ hαγ, potentialExp_balance hβγ, powerProfile_def,
    Real.mul_rpow (potentialCoeff_pos hlam hβγ hαγ).le (Real.rpow_nonneg hs.le p),
    ← Real.rpow_mul hs.le, Real.rpow_add hs]; ring

theorem potentialProfile_zero (lam γ β α : ℝ) (hβγ : β + γ < 3) (hαγ : -1 < α + γ) :
    powerProfile (potentialCoeff lam γ β α) (potentialExp β γ α) 0 = 0 :=
  powerProfile_zero _ (potentialExp_pos hβγ hαγ)
theorem potentialProfile_at_thickness {d lam γ β α : ℝ} (hd : 0 ≤ d) (hlam : 0 < lam)
    (hβγ : β + γ < 3) (hαγ : -1 < α + γ) :
    powerProfile (potentialCoeff lam γ β α) (potentialExp β γ α)
      (potentialThickness d lam γ β α) = d :=
  powerProfile_at_thickness (potentialCoeff_pos hlam hβγ hαγ) (potentialExp_pos hβγ hαγ) hd
theorem ode_supersol_of_potentialProfile {c_abs lam γ β α m q s : ℝ} (hc : 0 ≤ c_abs)
    (hlam : 0 < lam) (hβγ : β + γ < 3) (hαγ : -1 < α + γ) (hs : 0 < s) :
    let h := powerProfile (potentialCoeff lam γ β α) (potentialExp β γ α)
    iteratedDeriv 2 h s * (deriv h s) ^ (2 - β) ≤
      c_abs * (h s) ^ q * (deriv h s) ^ m + lam * s ^ α * (h s) ^ γ := by
  intro h; rw [potentialProfile_ode hlam hβγ hαγ hs]
  have hτ := potentialCoeff_pos hlam hβγ hαγ
  have hnn : 0 ≤ c_abs * (h s) ^ q * (deriv h s) ^ m :=
    mul_nonneg (mul_nonneg hc (Real.rpow_nonneg (powerProfile_nonneg hτ.le hs.le) q))
      (Real.rpow_nonneg (powerProfile_deriv_pos hτ (potentialExp_pos hβγ hαγ) hs).le m)
  linarith

/-! #### Gradient-Balance Parameters -/
/-- Gradient-balance exponent $p_1 = (4 - \beta - m) / (3 - m - \beta - q)$. -/
@[expose] def gradExp (β m q : ℝ) : ℝ := (4 - β - m) / (3 - m - β - q)
/-- Exact gradient-balance coefficient $\tau_1(|c|, \beta, m, q)$ (`gradCoeff_balance`). -/
@[expose] def gradCoeff (c_abs β m q : ℝ) : ℝ :=
  (c_abs * (3 - m - β - q) ^ (4 - m - β) / ((4 - m - β) ^ (3 - m - β) * (1 + q))) ^
    (1 / (3 - m - β - q))
/-- Printed radicand formula in `\label{gradient_term_2}`–`\label{gradient_term_3}`
(Formalization Note 1). -/
@[expose] def gradCoeffPrinted (c_abs β m q : ℝ) : ℝ :=
  (c_abs * (3 - m - β - q) ^ (4 - m - β) / (4 - m - β) ^ (3 - m - β - q)) ^
    (1 / (3 - m - β - q))
/-- Annulus thickness $(d / \tau_1)^{1 / p_1}$ attaining height $d$ for gradient balance. -/
@[expose] def gradThickness (d c_abs β m q : ℝ) : ℝ :=
  (d / gradCoeff c_abs β m q) ^ (1 / gradExp β m q)
/-- Pure gradient-balance exponent $p_1(\beta, m, 0)$ (`\label{gradient_term_1}`). -/
@[expose] def gradExpPure (β m : ℝ) : ℝ := gradExp β m 0
/-- Pure gradient-balance coefficient $\tau_1(c, \beta, m, 0)$ (`\label{gradient_term_1}`). -/
@[expose] def gradCoeffPure (c β m : ℝ) : ℝ := gradCoeff c β m 0
/-- Pure gradient-balance annulus thickness for $q = 0$. -/
@[expose] def gradThicknessPure (d c β m : ℝ) : ℝ := gradThickness d c β m 0
theorem gradExp_def (β m q : ℝ) : gradExp β m q = (4 - β - m) / (3 - m - β - q) := rfl
theorem gradCoeff_def (c_abs β m q : ℝ) :
    gradCoeff c_abs β m q = (c_abs * (3 - m - β - q) ^ (4 - m - β) /
      ((4 - m - β) ^ (3 - m - β) * (1 + q))) ^ (1 / (3 - m - β - q)) := rfl
theorem gradCoeffPrinted_def (c_abs β m q : ℝ) :
    gradCoeffPrinted c_abs β m q = (c_abs * (3 - m - β - q) ^ (4 - m - β) /
      (4 - m - β) ^ (3 - m - β - q)) ^ (1 / (3 - m - β - q)) := rfl
theorem gradThickness_def (d c_abs β m q : ℝ) :
    gradThickness d c_abs β m q = (d / gradCoeff c_abs β m q) ^ (1 / gradExp β m q) := rfl
theorem gradExpPure_eq (β m : ℝ) : gradExpPure β m = (4 - m - β) / (3 - m - β) := by
  simp only [gradExpPure, gradExp, sub_zero]; ring
theorem gradCoeffPure_eq (c β m : ℝ) :
    gradCoeffPure c β m =
      (c * (3 - m - β) ^ (4 - m - β) / (4 - m - β) ^ (3 - m - β)) ^ (1 / (3 - m - β)) := by
  simp only [gradCoeffPure, gradCoeff, sub_zero, add_zero, mul_one]
theorem gradCoeffPrinted_zero (c β m : ℝ) : gradCoeffPrinted c β m 0 = gradCoeffPure c β m := by
  simp only [gradCoeffPrinted, gradCoeffPure_eq, sub_zero]
theorem one_lt_gradExp {β m q : ℝ} (hq : 0 ≤ q) (hmqβ : m + q + β < 3) : 1 < gradExp β m q := by
  rw [gradExp_def, lt_div_iff₀ (by linarith)]; linarith
theorem gradExp_pos {β m q : ℝ} (hq : 0 ≤ q) (hmqβ : m + q + β < 3) : 0 < gradExp β m q :=
  zero_lt_one.trans (one_lt_gradExp hq hmqβ)
theorem gradCoeff_pos {c_abs β m q : ℝ} (hc : 0 < c_abs) (hq : 0 ≤ q) (hmqβ : m + q + β < 3) :
    0 < gradCoeff c_abs β m q := by
  rw [gradCoeff_def]
  exact Real.rpow_pos_of_pos (div_pos (mul_pos hc (Real.rpow_pos_of_pos (by linarith) _))
    (mul_pos (Real.rpow_pos_of_pos (by linarith) _) (by linarith))) _
theorem gradThickness_nonneg {d c_abs β m q : ℝ} (hd : 0 ≤ d) (hc : 0 < c_abs) (hq : 0 ≤ q)
    (hmqβ : m + q + β < 3) : 0 ≤ gradThickness d c_abs β m q :=
  Real.rpow_nonneg (div_nonneg hd (gradCoeff_pos hc hq hmqβ).le) _
theorem gradThickness_pos {d c_abs β m q : ℝ} (hd : 0 < d) (hc : 0 < c_abs) (hq : 0 ≤ q)
    (hmqβ : m + q + β < 3) : 0 < gradThickness d c_abs β m q :=
  Real.rpow_pos_of_pos (div_pos hd (gradCoeff_pos hc hq hmqβ)) _
theorem gradExp_balance {β m q : ℝ} (hmqβ : m + q + β < 3) :
    (gradExp β m q - 2) + (gradExp β m q - 1) * (2 - β) =
      (gradExp β m q - 1) * m + gradExp β m q * q := by
  rw [gradExp_def]; have hden : 3 - m - β - q ≠ 0 := by linarith
  field_simp [hden]; ring
theorem gradExpPure_balance {β m : ℝ} (hmβ : m + β < 3) :
    (gradExpPure β m - 2) + (gradExpPure β m - 1) * (2 - β) = (gradExpPure β m - 1) * m := by
  simpa [gradExpPure, mul_zero, add_zero] using
    gradExp_balance (β := β) (m := m) (q := 0) (by linarith)

theorem gradCoeff_balance {c_abs β m q : ℝ} (hc : 0 < c_abs) (hq : 0 ≤ q) (hmqβ : m + q + β < 3) :
    (gradCoeff c_abs β m q) ^ (3 - β) * (gradExp β m q) ^ (3 - β) * (gradExp β m q - 1) =
      c_abs * (gradCoeff c_abs β m q) ^ (q + m) * (gradExp β m q) ^ m := by
  set τ := gradCoeff c_abs β m q; set p := gradExp β m q
  have hτ := gradCoeff_pos hc hq hmqβ; have hp := gradExp_pos hq hmqβ
  have hden : 0 < 3 - m - β - q := by linarith
  have hnum : 0 < 4 - m - β := by linarith
  have h1q : 0 < 1 + q := by linarith
  have hτ_pow : τ ^ (3 - m - β - q) =
      c_abs * (3 - m - β - q) ^ (4 - m - β) / ((4 - m - β) ^ (3 - m - β) * (1 + q)) := by
    dsimp [τ]; rw [gradCoeff_def, one_div, Real.rpow_inv_rpow
      (div_nonneg (mul_nonneg hc.le (Real.rpow_nonneg hden.le _))
        (mul_nonneg (Real.rpow_nonneg hnum.le _) h1q.le)) hden.ne']
  have hp_pow : p ^ (3 - m - β) * (p - 1) =
      ((4 - m - β) ^ (3 - m - β) * (1 + q)) / (3 - m - β - q) ^ (4 - m - β) := by
    rw [show p - 1 = (1 + q) / (3 - m - β - q) by
      dsimp [p]; rw [gradExp_def]; field_simp [hden.ne']; ring]
    rw [show p = (4 - m - β) / (3 - m - β - q) by dsimp [p]; rw [gradExp_def]; ring_nf,
      Real.div_rpow hnum.le hden.le, div_mul_div_comm, ← Real.rpow_add_one hden.ne']; congr 2; ring
  have hmain : τ ^ (3 - m - β - q) * (p ^ (3 - m - β) * (p - 1)) = c_abs := by
    rw [hτ_pow, hp_pow]
    have h4 : (3 - m - β - q) ^ (4 - m - β) ≠ 0 := (Real.rpow_pos_of_pos hden _).ne'
    have h3 : (4 - m - β) ^ (3 - m - β) ≠ 0 := (Real.rpow_pos_of_pos hnum _).ne'
    field_simp [h4, h3, h1q.ne']
  calc τ ^ (3 - β) * p ^ (3 - β) * (p - 1)
      = (τ ^ (3 - m - β - q) * (p ^ (3 - m - β) * (p - 1))) * τ ^ (q + m) * p ^ m := by
        rw [show τ ^ (3 - β) = τ ^ (3 - m - β - q) * τ ^ (q + m) by
          rw [← Real.rpow_add hτ]; congr 1; ring,
          show p ^ (3 - β) = p ^ (3 - m - β) * p ^ m by
          rw [← Real.rpow_add hp]; congr 1; ring]; ring
    _ = c_abs * τ ^ (q + m) * p ^ m := by rw [hmain]

theorem gradCoeffPure_balance {c β m : ℝ} (hc : 0 < c) (hmβ : m + β < 3) :
    (gradCoeffPure c β m) ^ (3 - β) * (gradExpPure β m) ^ (3 - β) * (gradExpPure β m - 1) =
      c * (gradCoeffPure c β m) ^ m * (gradExpPure β m) ^ m := by
  simpa [gradCoeffPure, gradExpPure, zero_add] using
    gradCoeff_balance hc le_rfl (show m + 0 + β < 3 by linarith)
theorem gradCoeff_neg_balance {c β m q : ℝ} (hc : c < 0) (hq : 0 ≤ q) (hmqβ : m + q + β < 3) :
    (gradCoeff (-c) β m q) ^ (3 - β) * (gradExp β m q) ^ (3 - β) * (gradExp β m q - 1) =
      -c * (gradCoeff (-c) β m q) ^ (q + m) * (gradExp β m q) ^ m :=
  gradCoeff_balance (neg_pos.mpr hc) hq hmqβ

theorem gradProfile_ode {c_abs β m q s : ℝ} (hc : 0 < c_abs) (hq : 0 ≤ q) (hmqβ : m + q + β < 3)
    (hs : 0 < s) :
    let h := powerProfile (gradCoeff c_abs β m q) (gradExp β m q)
    iteratedDeriv 2 h s * (deriv h s) ^ (2 - β) = c_abs * (h s) ^ q * (deriv h s) ^ m := by
  intro h; set τ := gradCoeff c_abs β m q; set p := gradExp β m q
  have hτ := gradCoeff_pos hc hq hmqβ; have hp := gradExp_pos hq hmqβ
  rw [show h = powerProfile τ p from rfl, powerProfile_lhs_eq hτ hp hs β,
    gradCoeff_balance hc hq hmqβ, gradExp_balance hmqβ, powerProfile_def,
    powerProfile_deriv τ p hs, Real.mul_rpow hτ.le (Real.rpow_nonneg hs.le p),
    Real.mul_rpow (mul_pos hτ hp).le (Real.rpow_nonneg hs.le _), Real.mul_rpow hτ.le hp.le,
    ← Real.rpow_mul hs.le, ← Real.rpow_mul hs.le, Real.rpow_add hs, Real.rpow_add hτ]; ring

theorem gradProfile_ode_pure {c β m s : ℝ} (hc : 0 < c) (hmβ : m + β < 3) (hs : 0 < s) :
    let h := powerProfile (gradCoeffPure c β m) (gradExpPure β m)
    iteratedDeriv 2 h s * (deriv h s) ^ (2 - β) = c * (deriv h s) ^ m := by
  intro h; dsimp only [h]
  simpa [gradCoeffPure, gradExpPure, Real.rpow_zero, mul_one] using
    gradProfile_ode hc le_rfl (show m + 0 + β < 3 by linarith) hs
theorem gradProfile_ode_neg {c β m q s : ℝ} (hc : c < 0) (hq : 0 ≤ q) (hmqβ : m + q + β < 3)
    (hs : 0 < s) :
    let h := powerProfile (gradCoeff (-c) β m q) (gradExp β m q)
    iteratedDeriv 2 h s * (deriv h s) ^ (2 - β) = -c * (h s) ^ q * (deriv h s) ^ m :=
  gradProfile_ode (neg_pos.mpr hc) hq hmqβ hs
theorem gradProfile_zero (c_abs β m q : ℝ) (hq : 0 ≤ q) (hmqβ : m + q + β < 3) :
    powerProfile (gradCoeff c_abs β m q) (gradExp β m q) 0 = 0 :=
  powerProfile_zero _ (gradExp_pos hq hmqβ)
theorem gradProfile_at_thickness {d c_abs β m q : ℝ} (hd : 0 ≤ d) (hc : 0 < c_abs) (hq : 0 ≤ q)
    (hmqβ : m + q + β < 3) :
    powerProfile (gradCoeff c_abs β m q) (gradExp β m q) (gradThickness d c_abs β m q) = d :=
  powerProfile_at_thickness (gradCoeff_pos hc hq hmqβ) (gradExp_pos hq hmqβ) hd
theorem ode_supersol_of_gradProfile {c_abs lam β m q γ α s : ℝ} (hc : 0 < c_abs) (hlam : 0 ≤ lam)
    (hq : 0 ≤ q) (hmqβ : m + q + β < 3) (hs : 0 < s) :
    let h := powerProfile (gradCoeff c_abs β m q) (gradExp β m q)
    iteratedDeriv 2 h s * (deriv h s) ^ (2 - β) ≤
      c_abs * (h s) ^ q * (deriv h s) ^ m + lam * s ^ α * (h s) ^ γ := by
  intro h; rw [gradProfile_ode hc hq hmqβ hs]
  have hnn : 0 ≤ lam * s ^ α * (h s) ^ γ :=
    mul_nonneg (mul_nonneg hlam (Real.rpow_nonneg hs.le α))
      (Real.rpow_nonneg (powerProfile_nonneg (gradCoeff_pos hc hq hmqβ).le hs.le) γ)
  linarith

theorem gradCoeff_lt_gradCoeffPrinted {c_abs β m q : ℝ} (hc : 0 < c_abs) (hq : 0 < q)
    (hmqβ : m + q + β < 3) : gradCoeff c_abs β m q < gradCoeffPrinted c_abs β m q := by
  rw [gradCoeff_def, gradCoeffPrinted_def]
  have hden : 0 < 3 - m - β - q := by linarith
  have hpow_lt := Real.rpow_lt_rpow_of_exponent_lt (by linarith : 1 < 4 - m - β)
    (by linarith : 3 - m - β - q < 3 - m - β)
  have hpow_pos : 0 < (4 - m - β) ^ (3 - m - β - q) := Real.rpow_pos_of_pos (by linarith) _
  have hmul_lt := hpow_lt.trans_le
    (le_mul_of_one_le_right (Real.rpow_nonneg (by linarith) _) (by linarith : 1 ≤ 1 + q))
  have htop : 0 < c_abs * (3 - m - β - q) ^ (4 - m - β) :=
    mul_pos hc (Real.rpow_pos_of_pos hden _)
  exact Real.rpow_lt_rpow
    (div_nonneg htop.le (mul_nonneg (Real.rpow_nonneg (by linarith) _) (by linarith)))
    (div_lt_div_of_pos_left htop hpow_pos hmul_lt) (one_div_pos.mpr hden)

theorem gradCoeffPrinted_fails_balance :
    let τ_p := gradCoeffPrinted 1 0 1 1; let p₁ := gradExp 0 1 1; let h := powerProfile τ_p p₁
    τ_p = (1 : ℝ) / 3 ∧ gradCoeff 1 0 1 1 = (1 : ℝ) / 18 ∧ p₁ = 3 ∧
      τ_p ^ (3 - 0 : ℝ) * p₁ ^ (3 - 0 : ℝ) * (p₁ - 1) ≠
        1 * τ_p ^ (1 + 1 : ℝ) * p₁ ^ (1 : ℝ) ∧
      (deriv h 1) ^ (2 - 0 : ℝ) * iteratedDeriv 2 h 1 >
        1 * (h 1) ^ (1 : ℝ) * (deriv h 1) ^ (1 : ℝ) := by
  have hp : gradExp 0 1 1 = 3 := by norm_num [gradExp]
  have hτp : gradCoeffPrinted 1 0 1 1 = (1 : ℝ) / 3 := by norm_num [gradCoeffPrinted]
  have hτ : gradCoeff 1 0 1 1 = (1 : ℝ) / 18 := by norm_num [gradCoeff]
  have hne : ((1 : ℝ) / 3) ^ (3 - 0 : ℝ) * (3 : ℝ) ^ (3 - 0 : ℝ) * ((3 : ℝ) - 1) ≠
      1 * ((1 : ℝ) / 3) ^ (1 + 1 : ℝ) * (3 : ℝ) ^ (1 : ℝ) := by norm_num
  have hode : (deriv (powerProfile (1 / 3) 3) 1) ^ (2 - 0 : ℝ) *
      iteratedDeriv 2 (powerProfile (1 / 3) 3) 1 >
      1 * (powerProfile (1 / 3) 3 1) ^ (1 : ℝ) * (deriv (powerProfile (1 / 3) 3) 1) ^ (1 : ℝ) := by
    rw [powerProfile_deriv _ _ one_pos, powerProfile_iteratedDeriv_two _ _ one_pos,
      powerProfile_def]; norm_num
  refine ⟨hτp, hτ, hp, ?_, ?_⟩
  · simpa only [hτp, hp] using hne
  · simpa only [hτp, hp] using hode

/-! #### Combined Hardy–Hénon Parameters -/
/-- Combined Hardy–Hénon critical exponent $p = \min(p_1, p_2)$ (`\label{cond_2}`). -/
@[expose] def combinedExp (β m q γ α : ℝ) : ℝ := min (gradExp β m q) (potentialExp β γ α)
/-- Combined Hardy–Hénon critical coefficient $\tau = \tau_1$ if $p_1 < p_2$ else $\tau_2$. -/
@[expose] def combinedCoeff (c_abs lam β m q γ α : ℝ) : ℝ :=
  if gradExp β m q < potentialExp β γ α then gradCoeff c_abs β m q else potentialCoeff lam γ β α
/-- Combined Hardy–Hénon annulus thickness $(d / \tau)^{1 / p}$ (`\label{cond_2}`). -/
@[expose] def combinedThickness (d c_abs lam β m q γ α : ℝ) : ℝ :=
  (d / combinedCoeff c_abs lam β m q γ α) ^ (1 / combinedExp β m q γ α)
theorem combinedExp_def (β m q γ α : ℝ) :
    combinedExp β m q γ α = min (gradExp β m q) (potentialExp β γ α) := rfl
theorem combinedCoeff_def (c_abs lam β m q γ α : ℝ) :
    combinedCoeff c_abs lam β m q γ α =
      if gradExp β m q < potentialExp β γ α then gradCoeff c_abs β m q
      else potentialCoeff lam γ β α := rfl
theorem combinedThickness_def (d c_abs lam β m q γ α : ℝ) :
    combinedThickness d c_abs lam β m q γ α =
      (d / combinedCoeff c_abs lam β m q γ α) ^ (1 / combinedExp β m q γ α) := rfl
theorem one_lt_combinedExp {β m q γ α : ℝ} (hq : 0 ≤ q) (hmqβ : m + q + β < 3)
    (hβγ : β + γ < 3) (hαγ : -1 < α + γ) : 1 < combinedExp β m q γ α :=
  lt_min (one_lt_gradExp hq hmqβ) (one_lt_potentialExp hβγ hαγ)
theorem combinedExp_pos {β m q γ α : ℝ} (hq : 0 ≤ q) (hmqβ : m + q + β < 3)
    (hβγ : β + γ < 3) (hαγ : -1 < α + γ) : 0 < combinedExp β m q γ α :=
  zero_lt_one.trans (one_lt_combinedExp hq hmqβ hβγ hαγ)
theorem combinedCoeff_pos {c_abs lam β m q γ α : ℝ} (hc : 0 < c_abs) (hlam : 0 < lam)
    (hq : 0 ≤ q) (hmqβ : m + q + β < 3) (hβγ : β + γ < 3) (hαγ : -1 < α + γ) :
    0 < combinedCoeff c_abs lam β m q γ α := by
  rw [combinedCoeff_def]; split_ifs
  · exact gradCoeff_pos hc hq hmqβ
  · exact potentialCoeff_pos hlam hβγ hαγ
theorem combinedThickness_nonneg {d c_abs lam β m q γ α : ℝ} (hd : 0 ≤ d) (hc : 0 < c_abs)
    (hlam : 0 < lam) (hq : 0 ≤ q) (hmqβ : m + q + β < 3) (hβγ : β + γ < 3)
    (hαγ : -1 < α + γ) : 0 ≤ combinedThickness d c_abs lam β m q γ α :=
  Real.rpow_nonneg (div_nonneg hd (combinedCoeff_pos hc hlam hq hmqβ hβγ hαγ).le) _
theorem combinedThickness_pos {d c_abs lam β m q γ α : ℝ} (hd : 0 < d) (hc : 0 < c_abs)
    (hlam : 0 < lam) (hq : 0 ≤ q) (hmqβ : m + q + β < 3) (hβγ : β + γ < 3)
    (hαγ : -1 < α + γ) : 0 < combinedThickness d c_abs lam β m q γ α :=
  Real.rpow_pos_of_pos (div_pos hd (combinedCoeff_pos hc hlam hq hmqβ hβγ hαγ)) _
theorem combinedProfile_zero (c_abs lam β m q γ α : ℝ) (hq : 0 ≤ q) (hmqβ : m + q + β < 3)
    (hβγ : β + γ < 3) (hαγ : -1 < α + γ) :
    powerProfile (combinedCoeff c_abs lam β m q γ α) (combinedExp β m q γ α) 0 = 0 :=
  powerProfile_zero _ (combinedExp_pos hq hmqβ hβγ hαγ)
theorem combinedProfile_at_thickness {d c_abs lam β m q γ α : ℝ} (hd : 0 ≤ d) (hc : 0 < c_abs)
    (hlam : 0 < lam) (hq : 0 ≤ q) (hmqβ : m + q + β < 3) (hβγ : β + γ < 3)
    (hαγ : -1 < α + γ) :
    powerProfile (combinedCoeff c_abs lam β m q γ α) (combinedExp β m q γ α)
      (combinedThickness d c_abs lam β m q γ α) = d :=
  powerProfile_at_thickness (combinedCoeff_pos hc hlam hq hmqβ hβγ hαγ)
    (combinedExp_pos hq hmqβ hβγ hαγ) hd
theorem ode_supersol_of_combinedProfile {c_abs lam β m q γ α s : ℝ} (hc : 0 < c_abs)
    (hlam : 0 < lam) (hq : 0 ≤ q) (hmqβ : m + q + β < 3) (hβγ : β + γ < 3) (hαγ : -1 < α + γ)
    (hs : 0 < s) :
    let h := powerProfile (combinedCoeff c_abs lam β m q γ α) (combinedExp β m q γ α)
    iteratedDeriv 2 h s * (deriv h s) ^ (2 - β) ≤
      c_abs * (h s) ^ q * (deriv h s) ^ m + lam * s ^ α * (h s) ^ γ := by
  intro h; dsimp only [h, combinedCoeff, combinedExp]; split_ifs with hlt
  · rw [min_eq_left hlt.le]; exact ode_supersol_of_gradProfile hc hlam.le hq hmqβ hs
  · rw [min_eq_right (not_lt.mp hlt)]; exact ode_supersol_of_potentialProfile hc.le hlam hβγ hαγ hs

end PowerProfiles

/-! ### Section 3: Generalized Lane–Emden–Matukuma Parameters and Implicit Thickness -/

section LEMParameters

/-- LEM potential-balance exponent $p_2^* = (4 - \beta) / (3 - \beta - \gamma)$ (`\label{2'}`). -/
@[expose] def lemExp2 (β γ : ℝ) : ℝ := (4 - β) / (3 - β - γ)
/-- Unweighted LEM potential-balance coefficient $\tau_2(\lambda, \gamma, \beta, 0)$. -/
@[expose] def lemCoeff2Base (lam γ β : ℝ) : ℝ := potentialCoeff lam γ β 0
/-- Thickness-weighted LEM coefficient $\tau_2^*(T)$ (`\label{2'}`). -/
@[expose] def lemCoeff2 (lam T γ β α : ℝ) : ℝ :=
  (1 + T ^ 2) ^ (-α / (3 - β - γ)) * lemCoeff2Base lam γ β
/-- LEM critical exponent $p^* = \min(p_1, p_2^*)$ (`\label{cond_3}`). -/
@[expose] def lemExp (β m q γ : ℝ) : ℝ := min (gradExp β m q) (lemExp2 β γ)
/-- LEM base coefficient $\tau^*$ (`\label{cond_3}`). -/
@[expose] def lemCoeff (c_abs lam β m q γ : ℝ) : ℝ :=
  if gradExp β m q < lemExp2 β γ then gradCoeff c_abs β m q else lemCoeff2Base lam γ β
/-- LEM thickness weight factor $\chi(T)$ (`\label{5'}`). -/
@[expose] def lemChi (β m q γ α T : ℝ) : ℝ :=
  if gradExp β m q < lemExp2 β γ then 1 else (1 + T ^ 2) ^ (-α / (3 - β - γ))
/-- Implicit boundary map $T \mapsto \chi(T) \tau^* T^{p^*}$ solving `\label{1'}` for height $d$. -/
@[expose] def lemBoundaryMap (c_abs lam β m q γ α T : ℝ) : ℝ :=
  lemChi β m q γ α T * lemCoeff c_abs lam β m q γ * T ^ lemExp β m q γ
theorem lemExp2_def (β γ : ℝ) : lemExp2 β γ = (4 - β) / (3 - β - γ) := rfl
theorem lemCoeff2Base_def (lam γ β : ℝ) : lemCoeff2Base lam γ β = potentialCoeff lam γ β 0 := rfl
theorem lemCoeff2_def (lam T γ β α : ℝ) :
    lemCoeff2 lam T γ β α = (1 + T ^ 2) ^ (-α / (3 - β - γ)) * lemCoeff2Base lam γ β := rfl
theorem lemExp_def (β m q γ : ℝ) : lemExp β m q γ = min (gradExp β m q) (lemExp2 β γ) := rfl
theorem lemCoeff_def (c_abs lam β m q γ : ℝ) : lemCoeff c_abs lam β m q γ =
    if gradExp β m q < lemExp2 β γ then gradCoeff c_abs β m q else lemCoeff2Base lam γ β := rfl
theorem lemChi_def (β m q γ α T : ℝ) : lemChi β m q γ α T =
    if gradExp β m q < lemExp2 β γ then 1 else (1 + T ^ 2) ^ (-α / (3 - β - γ)) := rfl
theorem lemBoundaryMap_def (c_abs lam β m q γ α T : ℝ) : lemBoundaryMap c_abs lam β m q γ α T =
    lemChi β m q γ α T * lemCoeff c_abs lam β m q γ * T ^ lemExp β m q γ := rfl
theorem lemExp2_eq_potentialExp (β γ : ℝ) : lemExp2 β γ = potentialExp β γ 0 := by
  simp only [lemExp2, potentialExp, add_zero]
theorem lemCoeff2Base_eq (lam γ β : ℝ) : lemCoeff2Base lam γ β =
    (lam * (3 - β - γ) ^ (4 - β) / ((4 - β) ^ (3 - β) * (1 + γ))) ^ (1 / (3 - β - γ)) := by
  simp only [lemCoeff2Base, potentialCoeff, add_zero]
theorem lemCoeff2_eq_potentialCoeff {lam T γ β α : ℝ} (hlam : 0 ≤ lam) (hβγ : β + γ < 3)
    (hγ : -1 < γ) (hβ4 : 0 < 4 - β) :
    lemCoeff2 lam T γ β α = potentialCoeff (lam * (1 + T ^ 2) ^ (-α)) γ β 0 := by
  rw [lemCoeff2_def, lemCoeff2Base_eq, potentialCoeff_def]; simp only [add_zero]
  have h1T : 0 < 1 + T ^ 2 := by positivity
  have hbase : 0 ≤ lam * (3 - β - γ) ^ (4 - β) / ((4 - β) ^ (3 - β) * (1 + γ)) :=
    div_nonneg (mul_nonneg hlam (Real.rpow_nonneg (by linarith) _))
      (mul_nonneg (Real.rpow_nonneg hβ4.le _) (by linarith))
  rw [show (lam * (1 + T ^ 2) ^ (-α)) * (3 - β - γ) ^ (4 - β) / ((4 - β) ^ (3 - β) * (1 + γ)) =
      (1 + T ^ 2) ^ (-α) * (lam * (3 - β - γ) ^ (4 - β) / ((4 - β) ^ (3 - β) * (1 + γ))) by
        ring,
    Real.mul_rpow (Real.rpow_nonneg h1T.le _) hbase, ← Real.rpow_mul h1T.le]
  congr 2; ring
theorem one_lt_lemExp2 {β γ : ℝ} (hβγ : β + γ < 3) (hγ : -1 < γ) : 1 < lemExp2 β γ := by
  rw [lemExp2_eq_potentialExp]; exact one_lt_potentialExp hβγ (by linarith)
theorem lemCoeff2Base_pos {lam γ β : ℝ} (hlam : 0 < lam) (hβγ : β + γ < 3) (hγ : -1 < γ) :
    0 < lemCoeff2Base lam γ β := potentialCoeff_pos hlam hβγ (by linarith)
theorem lemCoeff2_pos {lam T γ β α : ℝ} (hlam : 0 < lam) (hβγ : β + γ < 3) (hγ : -1 < γ) :
    0 < lemCoeff2 lam T γ β α :=
  mul_pos (Real.rpow_pos_of_pos (by positivity) _) (lemCoeff2Base_pos hlam hβγ hγ)
theorem one_lt_lemExp {β m q γ : ℝ} (hq : 0 ≤ q) (hmqβ : m + q + β < 3) (hβγ : β + γ < 3)
    (hγ : -1 < γ) : 1 < lemExp β m q γ :=
  lt_min (one_lt_gradExp hq hmqβ) (one_lt_lemExp2 hβγ hγ)
theorem lemCoeff_pos {c_abs lam β m q γ : ℝ} (hc : 0 < c_abs) (hlam : 0 < lam) (hq : 0 ≤ q)
    (hmqβ : m + q + β < 3) (hβγ : β + γ < 3) (hγ : -1 < γ) :
    0 < lemCoeff c_abs lam β m q γ := by
  rw [lemCoeff_def]; split_ifs
  · exact gradCoeff_pos hc hq hmqβ
  · exact lemCoeff2Base_pos hlam hβγ hγ
theorem lemChi_pos (β m q γ α T : ℝ) : 0 < lemChi β m q γ α T := by
  rw [lemChi_def]; split_ifs
  · exact zero_lt_one
  · exact Real.rpow_pos_of_pos (by positivity) _
theorem one_add_sq_neg_rpow_le {α s T : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s) (hsT : s ≤ T) :
    (1 + T ^ 2) ^ (-α) ≤ (1 + s ^ 2) ^ (-α) :=
  Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (neg_nonpos.mpr hα)
theorem one_add_sq_neg_rpow_le_one {α s : ℝ} (hα : 0 ≤ α) : (1 + s ^ 2) ^ (-α) ≤ 1 := by
  simpa using
    Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [sq_nonneg s]) (neg_nonpos.mpr hα)
theorem ode_supersol_of_lemProfile {c_abs lam β m q γ α T s : ℝ} (hc : 0 < c_abs) (hlam : 0 < lam)
    (hq : 0 ≤ q) (hmqβ : m + q + β < 3) (hβγ : β + γ < 3) (hγ : -1 < γ) (hα : 0 ≤ α)
    (hs : 0 < s) (hsT : s ≤ T) :
    let h := powerProfile (lemChi β m q γ α T * lemCoeff c_abs lam β m q γ) (lemExp β m q γ)
    iteratedDeriv 2 h s * (deriv h s) ^ (2 - β) ≤
      c_abs * (h s) ^ q * (deriv h s) ^ m + lam * (1 + s ^ 2) ^ (-α) * (h s) ^ γ := by
  intro h; dsimp only [h, lemChi, lemCoeff, lemExp]; split_ifs with hlt
  · rw [one_mul, min_eq_left hlt.le, gradProfile_ode hc hq hmqβ hs]
    have hpot : 0 ≤ lam * (1 + s ^ 2) ^ (-α) *
        (powerProfile (gradCoeff c_abs β m q) (gradExp β m q) s) ^ γ :=
      mul_nonneg (mul_nonneg hlam.le (Real.rpow_nonneg (by positivity) _))
        (Real.rpow_nonneg (powerProfile_nonneg (gradCoeff_pos hc hq hmqβ).le hs.le) _)
    linarith
  · rw [min_eq_right (not_lt.mp hlt), ← lemCoeff2_def,
      lemCoeff2_eq_potentialCoeff hlam.le hβγ hγ (by linarith), lemExp2_eq_potentialExp,
      potentialProfile_ode (α := 0)
        (mul_pos hlam (Real.rpow_pos_of_pos (by positivity : 0 < 1 + T ^ 2) (-α))) hβγ
        (by linarith) hs]
    simp only [Real.rpow_zero, mul_one]
    have hτ := potentialCoeff_pos (α := 0)
      (mul_pos hlam (Real.rpow_pos_of_pos (by positivity : 0 < 1 + T ^ 2) (-α))) hβγ (by linarith)
    have hp := potentialExp_pos hβγ (show -1 < (0 : ℝ) + γ by linarith)
    set h₂ := powerProfile (potentialCoeff (lam * (1 + T ^ 2) ^ (-α)) γ β 0) (potentialExp β γ 0)
    have hgrad_nn : 0 ≤ c_abs * (h₂ s) ^ q * (deriv h₂ s) ^ m :=
      mul_nonneg (mul_nonneg hc.le (Real.rpow_nonneg (powerProfile_nonneg hτ.le hs.le) _))
        (Real.rpow_nonneg (powerProfile_deriv_pos hτ hp hs).le _)
    have hw : lam * (1 + T ^ 2) ^ (-α) * (h₂ s) ^ γ ≤ lam * (1 + s ^ 2) ^ (-α) * (h₂ s) ^ γ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (one_add_sq_neg_rpow_le hα hs.le hsT) hlam.le)
        (Real.rpow_nonneg (powerProfile_nonneg hτ.le hs.le) _)
    linarith
theorem lemProfile_at_thickness {c_abs lam β m q γ α T d : ℝ}
    (hT : lemBoundaryMap c_abs lam β m q γ α T = d) :
    powerProfile (lemChi β m q γ α T * lemCoeff c_abs lam β m q γ) (lemExp β m q γ) T = d := by
  simpa [powerProfile_def, lemBoundaryMap_def] using hT
@[simp] theorem lemBoundaryMap_zero (c_abs lam β m q γ α : ℝ) {hq : 0 ≤ q}
    {hmqβ : m + q + β < 3} {hβγ : β + γ < 3} {hγ : -1 < γ} :
    lemBoundaryMap c_abs lam β m q γ α 0 = 0 := by
  rw [lemBoundaryMap_def, Real.zero_rpow (zero_lt_one.trans (one_lt_lemExp hq hmqβ hβγ hγ)).ne',
    mul_zero]
private lemma rpow_neg_mul_rpow_eq_factor {a b T : ℝ} (hT : 0 < T) :
    (1 + T ^ 2) ^ (-a) * T ^ b = T ^ (b - 2 * a) * (T ^ 2 / (1 + T ^ 2)) ^ a := by
  have hT2 : T ^ 2 = T ^ (2 : ℝ) := (Real.rpow_natCast T 2).symm
  have h1 : (T ^ 2 / (1 + T ^ 2)) ^ a = (T ^ (2 : ℝ)) ^ a * (1 + T ^ 2) ^ (-a) := by
    rw [Real.div_rpow (sq_nonneg T) (by positivity), div_eq_mul_inv, Real.rpow_neg (by positivity)]
    nth_rw 1 [hT2]
  rw [h1, ← mul_assoc, ← Real.rpow_mul hT.le, ← Real.rpow_add hT,
    show b - 2 * a + 2 * a = b by ring, mul_comm (T ^ b) _]
private lemma sq_div_one_add_sq_strictMono {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    s ^ 2 / (1 + s ^ 2) < t ^ 2 / (1 + t ^ 2) := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]; have hsq : s ^ 2 < t ^ 2 := by nlinarith
  nlinarith
theorem lemBoundaryMap_strictMonoOn {c_abs lam β m q γ α : ℝ} (hc : 0 < c_abs) (hlam : 0 < lam)
    (hq : 0 ≤ q) (hmqβ : m + q + β < 3) (hβγ : β + γ < 3) (hγ : -1 < γ) (hα0 : 0 ≤ α)
    (hα_exp : 2 * α / (3 - β - γ) < lemExp β m q γ) :
    StrictMonoOn (lemBoundaryMap c_abs lam β m q γ α) (Ici 0) := by
  intro s hs t ht hst; have hp_pos := zero_lt_one.trans (one_lt_lemExp hq hmqβ hβγ hγ)
  have hτ_pos := lemCoeff_pos hc hlam hq hmqβ hβγ hγ
  rw [lemBoundaryMap_def, lemBoundaryMap_def, lemChi_def, lemChi_def]; split_ifs with hlt
  · simp only [one_mul]; exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hs hst hp_pos) hτ_pos
  · have hexp_eq : lemExp β m q γ = lemExp2 β γ := min_eq_right (not_lt.mp hlt)
    rw [hexp_eq]; set a : ℝ := α / (3 - β - γ); set b : ℝ := lemExp2 β γ
    have ha0 : 0 ≤ a := div_nonneg hα0 (by linarith)
    have h2a_lt : 2 * a < b := by
      have : 2 * α / (3 - β - γ) = 2 * a := by dsimp [a]; ring
      rwa [← this, ← hexp_eq]
    have hb_gt : 0 < b - 2 * a := sub_pos.mpr h2a_lt
    rw [show -α / (3 - β - γ) = -a by dsimp [a]; ring]
    suffices h : (1 + s ^ 2) ^ (-a) * s ^ b < (1 + t ^ 2) ^ (-a) * t ^ b by
      rw [show (1 + s ^ 2) ^ (-a) * lemCoeff c_abs lam β m q γ * s ^ b =
          lemCoeff c_abs lam β m q γ * ((1 + s ^ 2) ^ (-a) * s ^ b) by ring,
        show (1 + t ^ 2) ^ (-a) * lemCoeff c_abs lam β m q γ * t ^ b =
          lemCoeff c_abs lam β m q γ * ((1 + t ^ 2) ^ (-a) * t ^ b) by ring]
      exact mul_lt_mul_of_pos_left h hτ_pos
    have ht_pos : 0 < t := lt_of_le_of_lt hs hst
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · rw [Real.zero_rpow (lt_of_le_of_lt (mul_nonneg two_pos.le ha0) h2a_lt).ne', mul_zero]
      exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos ht_pos _)
    · rw [rpow_neg_mul_rpow_eq_factor hs_pos, rpow_neg_mul_rpow_eq_factor ht_pos]
      have hratio_pos : 0 < s ^ 2 / (1 + s ^ 2) := by positivity
      calc s ^ (b - 2 * a) * (s ^ 2 / (1 + s ^ 2)) ^ a
          < t ^ (b - 2 * a) * (s ^ 2 / (1 + s ^ 2)) ^ a :=
          mul_lt_mul_of_pos_right (Real.rpow_lt_rpow hs_pos.le hst hb_gt)
            (Real.rpow_pos_of_pos hratio_pos _)
        _ ≤ t ^ (b - 2 * a) * (t ^ 2 / (1 + t ^ 2)) ^ a :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hratio_pos.le
            (sq_div_one_add_sq_strictMono hs_pos.le hst).le ha0) (Real.rpow_nonneg ht_pos.le _)
theorem lemBoundaryMap_continuousOn (c_abs lam β m q γ α : ℝ) {hq : 0 ≤ q}
    {hmqβ : m + q + β < 3} {hβγ : β + γ < 3} {hγ : -1 < γ} :
    ContinuousOn (lemBoundaryMap c_abs lam β m q γ α) (Ici 0) := by
  have hp_pos := zero_lt_one.trans (one_lt_lemExp hq hmqβ hβγ hγ)
  have hpow := continuous_id.rpow_const fun (_ : ℝ) ↦ Or.inr hp_pos.le
  have hchi : Continuous (lemChi β m q γ α) := by
    rw [funext fun T ↦ lemChi_def β m q γ α T]; split_ifs
    · exact continuous_const
    · exact (continuous_const.add (continuous_id.pow 2)).rpow_const fun T ↦
        Or.inl (by positivity : 1 + T ^ 2 ≠ 0)
  exact ((hchi.mul continuous_const).mul hpow).continuousOn
theorem existsUnique_lemThickness {c_abs lam β m q γ α d : ℝ} (hc : 0 < c_abs) (hlam : 0 < lam)
    (hd : 0 < d) (hq : 0 ≤ q) (hmqβ : m + q + β < 3) (hβγ : β + γ < 3) (hγ : -1 < γ)
    (hα0 : 0 ≤ α) (hα_exp : 2 * α / (3 - β - γ) < lemExp β m q γ) :
    ∃! T : ℝ, 0 ≤ T ∧ lemBoundaryMap c_abs lam β m q γ α T = d ∧ 0 < T ∧
      T = (d / (lemChi β m q γ α T * lemCoeff c_abs lam β m q γ)) ^ (1 / lemExp β m q γ) := by
  have hp_pos := zero_lt_one.trans (one_lt_lemExp hq hmqβ hβγ hγ)
  have hτ_pos := lemCoeff_pos hc hlam hq hmqβ hβγ hγ
  have hmono := lemBoundaryMap_strictMonoOn hc hlam hq hmqβ hβγ hγ hα0 hα_exp (α := α)
  have hcont := lemBoundaryMap_continuousOn c_abs lam β m q γ α
    (hq := hq) (hmqβ := hmqβ) (hβγ := hβγ) (hγ := hγ)
  have h0_eq := lemBoundaryMap_zero c_abs lam β m q γ α
    (hq := hq) (hmqβ := hmqβ) (hβγ := hβγ) (hγ := hγ)
  have hex : ∃ T : ℝ, 0 ≤ T ∧ lemBoundaryMap c_abs lam β m q γ α T = d := by
    by_cases hlt : gradExp β m q < lemExp2 β γ
    · refine ⟨(d / lemCoeff c_abs lam β m q γ) ^ (1 / lemExp β m q γ),
        Real.rpow_nonneg (div_nonneg hd.le hτ_pos.le) _, ?_⟩
      rw [lemBoundaryMap_def, lemChi_def]; split_ifs
      rw [one_mul, one_div, Real.rpow_inv_rpow (div_nonneg hd.le hτ_pos.le) hp_pos.ne',
        mul_div_cancel₀ _ hτ_pos.ne']
    · have hexp_eq : lemExp β m q γ = lemExp2 β γ := min_eq_right (not_lt.mp hlt)
      set a : ℝ := α / (3 - β - γ); set b : ℝ := lemExp2 β γ
      have ha0 : 0 ≤ a := div_nonneg hα0 (by linarith)
      have hb_gt : 0 < b - 2 * a := sub_pos.mpr (by
        have : 2 * α / (3 - β - γ) = 2 * a := by dsimp [a]; ring
        rwa [← this, ← hexp_eq])
      set M : ℝ := max 1 ((d / lemCoeff c_abs lam β m q γ * 2 ^ a) ^ (1 / (b - 2 * a)))
      have hM1 : 1 ≤ M := le_max_left _ _; have hM0 : 0 ≤ M := zero_le_one.trans hM1
      have hM_ge : d ≤ lemBoundaryMap c_abs lam β m q γ α M := by
        rw [lemBoundaryMap_def, lemChi_def]; split_ifs with h'
        · exact (hlt h').elim
        rw [hexp_eq, show -α / (3 - β - γ) = -a by dsimp [a]; ring,
          show (1 + M ^ 2) ^ (-a) * lemCoeff c_abs lam β m q γ * M ^ b =
            lemCoeff c_abs lam β m q γ * ((1 + M ^ 2) ^ (-a) * M ^ b) by ring,
          rpow_neg_mul_rpow_eq_factor (zero_lt_one.trans_le hM1)]
        have hM2_ge : (1 / 2 : ℝ) ≤ M ^ 2 / (1 + M ^ 2) := by
          rw [div_le_div_iff₀ two_pos (by positivity)]
          nlinarith [sq_nonneg M, show (1 : ℝ) ≤ M ^ 2 by nlinarith]
        have hbase_nn : 0 ≤ d / lemCoeff c_abs lam β m q γ * 2 ^ a :=
          mul_nonneg (div_nonneg hd.le hτ_pos.le) (Real.rpow_nonneg two_pos.le a)
        have hpow_ge : d / lemCoeff c_abs lam β m q γ * 2 ^ a ≤ M ^ (b - 2 * a) := by
          have hrp := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _)
            (le_max_right (1 : ℝ) ((d / lemCoeff c_abs lam β m q γ * 2 ^ a) ^
              (1 / (b - 2 * a)))) hb_gt.le
          change _ ≤ M ^ (b - 2 * a) at hrp
          rwa [one_div, Real.rpow_inv_rpow hbase_nn hb_gt.ne'] at hrp
        have h2a : (1 / 2 : ℝ) ^ a * (2 : ℝ) ^ a = 1 := by
          rw [← Real.mul_rpow (by norm_num) two_pos.le]; norm_num
        have hprod := mul_le_mul hpow_ge (Real.rpow_le_rpow (by norm_num) hM2_ge ha0)
          (Real.rpow_nonneg (by norm_num) a) (Real.rpow_nonneg hM0 _)
        have hd_eq : lemCoeff c_abs lam β m q γ *
            ((d / lemCoeff c_abs lam β m q γ * 2 ^ a) * (1 / 2 : ℝ) ^ a) = d := by
          rw [mul_assoc, mul_comm (2 ^ a), h2a, mul_one, mul_div_cancel₀ _ hτ_pos.ne']
        exact hd_eq.symm.trans_le (mul_le_mul_of_nonneg_left hprod hτ_pos.le)
      obtain ⟨T, hT_mem, hT_eq⟩ := intermediate_value_Icc hM0 (hcont.mono Icc_subset_Ici_self)
        ⟨h0_eq.le.trans hd.le, hM_ge⟩
      exact ⟨T, hT_mem.1, hT_eq⟩
  obtain ⟨T, hT0, hTeq⟩ := hex
  have hT_pos : 0 < T := lt_of_le_of_ne hT0 fun h0 ↦ by
    rw [← h0, h0_eq] at hTeq; exact hd.ne' hTeq.symm
  have hT_fp : T = (d / (lemChi β m q γ α T * lemCoeff c_abs lam β m q γ)) ^
      (1 / lemExp β m q γ) := by
    have hmul_pos := mul_pos (lemChi_pos β m q γ α T) hτ_pos
    rw [← hTeq, lemBoundaryMap_def, mul_div_cancel_left₀ _ hmul_pos.ne', one_div,
      Real.rpow_rpow_inv hT0 hp_pos.ne']
  exact ⟨T, ⟨hT0, hTeq, hT_pos, hT_fp⟩, fun S ⟨hS0, hSeq, _⟩ ↦
    hmono.injOn hS0 hT0 (hSeq.trans hTeq.symm)⟩
theorem existsUnique_lemThickness_of_table1 {c_abs lam β m q γ α d : ℝ} (hc : 0 < c_abs)
    (hlam : 0 < lam) (hd : 0 < d) (hq : 0 ≤ q) (hmqβ : m + q + β < 3) (hβγ : β + γ < 3)
    (hγ : -1 < γ) (hα0 : 0 ≤ α) (hα_half : α < (4 - β) / 2)
    (hα_grad : α < (4 - β - m) * (3 - β - γ) / (2 * (3 - β - m))) :
    ∃! T : ℝ, 0 ≤ T ∧ lemBoundaryMap c_abs lam β m q γ α T = d ∧ 0 < T ∧
      T = (d / (lemChi β m q γ α T * lemCoeff c_abs lam β m q γ)) ^ (1 / lemExp β m q γ) := by
  have hden : 0 < 3 - β - γ := by linarith
  have hden_m : 0 < 3 - β - m := by linarith
  have hα_lem2 : 2 * α / (3 - β - γ) < lemExp2 β γ := by
    rw [lemExp2_def]; exact div_lt_div_of_pos_right (by linarith) hden
  have hα_grad1 : 2 * α / (3 - β - γ) < (4 - β - m) / (3 - β - m) := by
    rw [div_lt_div_iff₀ hden hden_m]
    have hmul := (lt_div_iff₀ (by positivity : 0 < 2 * (3 - β - m))).mp hα_grad
    linarith
  have hα_grad2 : 2 * α / (3 - β - γ) < gradExp β m q := by
    refine hα_grad1.trans_le ?_
    rw [gradExp_def]; exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  exact existsUnique_lemThickness hc hlam hd hq hmqβ hβγ hγ hα0 (lt_min hα_grad2 hα_lem2)
theorem lemBoundaryMap_eq_iff_explicit_of_grad_lt {c_abs lam β m q γ α d T : ℝ} (hc : 0 < c_abs)
    (hd : 0 ≤ d) (hT : 0 ≤ T) (hq : 0 ≤ q) (hmqβ : m + q + β < 3)
    (hlt : gradExp β m q < lemExp2 β γ) :
    lemBoundaryMap c_abs lam β m q γ α T = d ↔ T = gradThickness d c_abs β m q := by
  have hp := gradExp_pos hq hmqβ; have hτ := gradCoeff_pos hc hq hmqβ
  rw [lemBoundaryMap_def, lemChi_def, lemCoeff_def, lemExp_def, min_eq_left hlt.le]
  split_ifs; rw [one_mul]; constructor
  · intro h; rw [gradThickness_def, ← h, mul_div_cancel_left₀ _ hτ.ne', one_div,
      Real.rpow_rpow_inv hT hp.ne']
  · intro h; rw [h, gradThickness_def, one_div, Real.rpow_inv_rpow (div_nonneg hd hτ.le) hp.ne',
      mul_div_cancel₀ _ hτ.ne']
theorem lemBoundaryMap_lt_of_alpha_five_halves {c_abs lam : ℝ} (hc : 0 < c_abs) (hlam : 0 < lam)
    {T : ℝ} (hT : 0 ≤ T) :
    lemBoundaryMap c_abs lam 0 2 0 0 (5 / 2) T < lemCoeff c_abs lam 0 2 0 0 := by
  have hp1 : gradExp 0 2 0 = 2 := by norm_num [gradExp]
  have hp2 : lemExp2 0 0 = 4 / 3 := by norm_num [lemExp2]
  have hnot : ¬ gradExp 0 2 0 < lemExp2 0 0 := by rw [hp1, hp2]; norm_num
  have hτ := lemCoeff_pos hc hlam (β := 0) (m := 2) (q := 0) (γ := 0) le_rfl (by norm_num)
    (by norm_num) (by norm_num)
  rw [lemBoundaryMap_def, lemChi_def]; split_ifs
  rw [lemExp_def, min_eq_right (not_lt.mp hnot), hp2,
    show -(5 / 2 : ℝ) / (3 - 0 - 0) = -(5 / 6 : ℝ) by norm_num]
  suffices hlt : (1 + T ^ 2) ^ (-(5 / 6 : ℝ)) * T ^ (4 / 3 : ℝ) < 1 by
    calc (1 + T ^ 2) ^ (-(5 / 6 : ℝ)) * lemCoeff c_abs lam 0 2 0 0 * T ^ (4 / 3 : ℝ)
        = lemCoeff c_abs lam 0 2 0 0 * ((1 + T ^ 2) ^ (-(5 / 6 : ℝ)) * T ^ (4 / 3 : ℝ)) := by ring
      _ < lemCoeff c_abs lam 0 2 0 0 * 1 := mul_lt_mul_of_pos_left hlt hτ
      _ = lemCoeff c_abs lam 0 2 0 0 := mul_one _
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · norm_num [Real.zero_rpow]
  · by_cases hT1 : T ≤ 1
    · have h1 : (1 + T ^ 2) ^ (-(5 / 6 : ℝ)) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by nlinarith [sq_pos_of_pos hT_pos]) (by norm_num)
      have h2 := Real.rpow_le_one hT_pos.le hT1 (by norm_num : (0 : ℝ) ≤ 4 / 3)
      have h3 := mul_le_mul_of_nonneg_left h2
        (Real.rpow_nonneg (by positivity : 0 ≤ 1 + T ^ 2) (-(5 / 6 : ℝ)))
      linarith
    · have hbound : (1 + T ^ 2) ^ (-(5 / 6 : ℝ)) < (T ^ 2) ^ (-(5 / 6 : ℝ)) :=
        Real.rpow_lt_rpow_of_neg (sq_pos_of_pos hT_pos) (by linarith) (by norm_num)
      have hprod : (T ^ 2) ^ (-(5 / 6 : ℝ)) * T ^ (4 / 3 : ℝ) = T ^ (-(1 / 3 : ℝ)) := by
        rw [← Real.rpow_natCast T 2, ← Real.rpow_mul hT_pos.le, ← Real.rpow_add hT_pos]
        congr 1; norm_num
      calc (1 + T ^ 2) ^ (-(5 / 6 : ℝ)) * T ^ (4 / 3 : ℝ)
          < (T ^ 2) ^ (-(5 / 6 : ℝ)) * T ^ (4 / 3 : ℝ) :=
          mul_lt_mul_of_pos_right hbound (Real.rpow_pos_of_pos hT_pos _)
        _ = T ^ (-(1 / 3 : ℝ)) := hprod
        _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (not_le.mp hT1) (by norm_num)
theorem not_exists_lemThickness_of_alpha_five_halves {c_abs lam d : ℝ} (hc : 0 < c_abs)
    (hlam : 0 < lam) (hd : lemCoeff c_abs lam 0 2 0 0 ≤ d) :
    ¬ ∃ T : ℝ, 0 ≤ T ∧ lemBoundaryMap c_abs lam 0 2 0 0 (5 / 2) T = d := by
  rintro ⟨T, hT, hTeq⟩; linarith [lemBoundaryMap_lt_of_alpha_five_halves hc hlam hT]
theorem lemAsymptoticWeight_tendsto_zero_of_alpha_five_halves :
    Tendsto (fun r : ℝ ↦
      r ^ lemExp 0 2 0 0 * (1 + r ^ 2) ^ (-(5 / 2 : ℝ) / (3 - 0 - 0))) atTop (𝓝 0) := by
  have hp : lemExp 0 2 0 0 = 4 / 3 := by norm_num [lemExp, gradExp, lemExp2]
  have hneg : -(5 / 2 : ℝ) / (3 - 0 - 0) = -(5 / 6 : ℝ) := by norm_num
  simp_rw [hp, hneg]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_rpow_neg_atTop (y := (1 / 3 : ℝ)) (by norm_num)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hr) _)
      (Real.rpow_nonneg (by positivity) _)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hr0 : 0 < r := zero_lt_one.trans_le hr
    have hle := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hr0)
      (by linarith : r ^ 2 ≤ 1 + r ^ 2) (by norm_num : -(5 / 6 : ℝ) ≤ 0)
    have heq : r ^ (4 / 3 : ℝ) * (r ^ 2) ^ (-(5 / 6 : ℝ)) = r ^ (-(1 / 3 : ℝ)) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le, ← Real.rpow_add hr0]; congr 1; norm_num
    exact (mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hr0.le _)).trans_eq heq

end LEMParameters

/-! ### Section 4: Dead-Core Radial Barrier, Regularity, Annulus PDEs, and Plateau Criterion -/

section DeadCoreBarrier

/-- One-dimensional dead-core radial profile $\Lambda \max(r - \rho, 0)^\nu$. -/
@[expose] def deadCoreProfile (Λ ν ρ r : ℝ) : ℝ := Λ * (max (r - ρ) 0) ^ ν
/-- Dead-core radial barrier at center `x₀` and radius `R` (`\label{u_solution_2}`). -/
@[expose] def deadCoreBarrier {E : Type*} [NormedAddCommGroup E] (Λ ν R d : ℝ) (x₀ x : E) : ℝ :=
  Λ * (max (‖x - x₀‖ - R + (d / Λ) ^ (1 / ν)) 0) ^ ν
theorem deadCoreProfile_def (Λ ν ρ r : ℝ) :
    deadCoreProfile Λ ν ρ r = Λ * (max (r - ρ) 0) ^ ν := rfl
theorem deadCoreBarrier_def {E : Type*} [NormedAddCommGroup E] (Λ ν R d : ℝ) (x₀ x : E) :
    deadCoreBarrier Λ ν R d x₀ x = Λ * (max (‖x - x₀‖ - R + (d / Λ) ^ (1 / ν)) 0) ^ ν := rfl
theorem deadCoreBarrier_eq_deadCoreProfile {E : Type*} [NormedAddCommGroup E]
    (Λ ν R d : ℝ) (x₀ x : E) :
    deadCoreBarrier Λ ν R d x₀ x = deadCoreProfile Λ ν (R - (d / Λ) ^ (1 / ν)) ‖x - x₀‖ := by
  rw [deadCoreBarrier_def, deadCoreProfile_def,
    show ‖x - x₀‖ - R + (d / Λ) ^ (1 / ν) = ‖x - x₀‖ - (R - (d / Λ) ^ (1 / ν)) by ring]
@[simp] theorem deadCoreProfile_nonneg {Λ : ℝ} (hΛ : 0 ≤ Λ) (ν ρ r : ℝ) :
    0 ≤ deadCoreProfile Λ ν ρ r := mul_nonneg hΛ (Real.rpow_nonneg (le_max_right _ 0) ν)
@[simp] theorem deadCoreBarrier_nonneg {E : Type*} [NormedAddCommGroup E] {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (ν R d : ℝ) (x₀ x : E) : 0 ≤ deadCoreBarrier Λ ν R d x₀ x := by
  rw [deadCoreBarrier_eq_deadCoreProfile]; exact deadCoreProfile_nonneg hΛ _ _ _
theorem deadCoreProfile_eq_zero_of_le (Λ : ℝ) {ν : ℝ} (hν : ν ≠ 0) {ρ r : ℝ} (hr : r ≤ ρ) :
    deadCoreProfile Λ ν ρ r = 0 := by
  rw [deadCoreProfile_def, max_eq_right (sub_nonpos.mpr hr), Real.zero_rpow hν, mul_zero]
theorem deadCoreBarrier_eq_zero_of_mem_closedBall {E : Type*} [NormedAddCommGroup E]
    (Λ : ℝ) {ν : ℝ} (hν : ν ≠ 0) (R d : ℝ) {x₀ x : E}
    (hx : x ∈ Metric.closedBall x₀ (R - (d / Λ) ^ (1 / ν))) :
    deadCoreBarrier Λ ν R d x₀ x = 0 := by
  rw [deadCoreBarrier_eq_deadCoreProfile]
  exact deadCoreProfile_eq_zero_of_le Λ hν (mem_closedBall_iff_norm.mp hx)
theorem deadCoreBarrier_eq_on_sphere {E : Type*} [NormedAddCommGroup E] {Λ ν R d : ℝ}
    (hΛ : 0 < Λ) (hν : ν ≠ 0) (hd : 0 ≤ d) {x₀ x : E} (hx : x ∈ Metric.sphere x₀ R) :
    deadCoreBarrier Λ ν R d x₀ x = d := by
  rw [deadCoreBarrier_def, mem_sphere_iff_norm.mp hx, sub_self, zero_add,
    max_eq_left (Real.rpow_nonneg (div_nonneg hd hΛ.le) _), one_div,
    Real.rpow_inv_rpow (div_nonneg hd hΛ.le) hν, mul_div_cancel₀ _ hΛ.ne']
theorem deadCoreProfile_continuous (Λ : ℝ) {ν : ℝ} (hν : 0 < ν) (ρ : ℝ) :
    Continuous (deadCoreProfile Λ ν ρ) :=
  continuous_const.mul
    (((continuous_id.sub continuous_const).max continuous_const).rpow_const fun _ ↦ Or.inr hν.le)
theorem deadCoreBarrier_continuous {E : Type*} [NormedAddCommGroup E] (Λ : ℝ) {ν : ℝ}
    (hν : 0 < ν) (R d : ℝ) (x₀ : E) : Continuous (deadCoreBarrier Λ ν R d x₀) := by
  rw [show deadCoreBarrier Λ ν R d x₀ =
      fun x ↦ deadCoreProfile Λ ν (R - (d / Λ) ^ (1 / ν)) ‖x - x₀‖ from
    funext (deadCoreBarrier_eq_deadCoreProfile Λ ν R d x₀)]
  exact (deadCoreProfile_continuous Λ hν _).comp
    (continuous_norm.comp (continuous_id.sub continuous_const))

theorem hasDerivAt_posPart_rpow {ν : ℝ} (hν : 1 < ν) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max s 0) ^ ν) (ν * (max t 0) ^ (ν - 1)) t := by
  have hν_pos := zero_lt_one.trans hν; have hν1_pos := sub_pos.mpr hν
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have hev : (fun s : ℝ ↦ (max s 0) ^ ν) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht_neg] with s hs
      rw [max_eq_right hs.le, Real.zero_rpow hν_pos.ne']
    rw [max_eq_right ht_neg.le, Real.zero_rpow hν1_pos.ne', mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, Real.zero_rpow hν1_pos.ne', mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hcont : ContinuousAt (fun s : ℝ ↦ (max s 0) ^ (ν - 1)) 0 :=
      ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hν1_pos.le).continuousAt
    have hlim : Tendsto (fun s : ℝ ↦ (max s 0) ^ (ν - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have h0 : (max (0 : ℝ) 0) ^ (ν - 1) = 0 := by simp [Real.zero_rpow hν1_pos.ne']
      simpa only [h0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm ?_ hlim
    intro s; simp only [zero_add, max_self, Real.zero_rpow hν_pos.ne', sub_zero, smul_eq_mul,
      Real.norm_eq_abs]
    rcases le_or_gt s 0 with hs0 | hs0
    · rw [max_eq_right hs0, Real.zero_rpow hν_pos.ne', mul_zero, abs_zero]
      exact Real.rpow_nonneg le_rfl (ν - 1)
    · rw [max_eq_left hs0.le, abs_of_pos (mul_pos (inv_pos.mpr hs0) (Real.rpow_pos_of_pos hs0 _)),
        ← Real.rpow_neg_one s, ← Real.rpow_add hs0, neg_add_eq_sub]
  · have hev : (fun s : ℝ ↦ (max s 0) ^ ν) =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ ν := by
      filter_upwards [Ioi_mem_nhds ht_pos] with s hs; rw [max_eq_left hs.le]
    rw [max_eq_left ht_pos.le]
    exact (Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')).congr_of_eventuallyEq hev

theorem contDiff_posPart_rpow_one {ν : ℝ} (hν : 1 < ν) :
    ContDiff ℝ 1 (fun t : ℝ ↦ (max t 0) ^ ν) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_posPart_rpow hν t).differentiableAt, ?_⟩
  rw [show deriv (fun t : ℝ ↦ (max t 0) ^ ν) = fun t ↦ ν * (max t 0) ^ (ν - 1) from
    funext fun t ↦ (hasDerivAt_posPart_rpow hν t).deriv]
  exact continuous_const.mul
    ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr (sub_pos.mpr hν).le)

theorem contDiff_posPart_rpow_two {ν : ℝ} (hν : 2 < ν) :
    ContDiff ℝ 2 (fun t : ℝ ↦ (max t 0) ^ ν) := by
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
  have hν1 := one_lt_two.trans hν
  refine ⟨fun t ↦ (hasDerivAt_posPart_rpow hν1 t).differentiableAt, fun h ↦ by simp at h, ?_⟩
  rw [show deriv (fun t : ℝ ↦ (max t 0) ^ ν) = fun t ↦ ν * (max t 0) ^ (ν - 1) from
    funext fun t ↦ (hasDerivAt_posPart_rpow hν1 t).deriv]
  exact contDiff_const.mul (contDiff_posPart_rpow_one (by linarith))

theorem deadCoreProfile_contDiff_one (Λ : ℝ) {ν : ℝ} (hν : 1 < ν) (ρ : ℝ) :
    ContDiff ℝ 1 (deadCoreProfile Λ ν ρ) :=
  contDiff_const.mul ((contDiff_posPart_rpow_one hν).comp (contDiff_id.sub contDiff_const))

theorem deadCoreProfile_deriv (Λ : ℝ) {ν : ℝ} (hν : 1 < ν) (ρ r : ℝ) :
    deriv (deadCoreProfile Λ ν ρ) r = Λ * ν * (max (r - ρ) 0) ^ (ν - 1) := by
  have hd : HasDerivAt (fun t : ℝ ↦ t - ρ) 1 r := by simpa using (hasDerivAt_id' r).sub_const ρ
  have hcomp := ((hasDerivAt_posPart_rpow hν (r - ρ)).comp r hd).const_mul Λ
  have heq : deriv (deadCoreProfile Λ ν ρ) r =
      deriv (fun y ↦ Λ * ((fun s ↦ (max s 0) ^ ν) ∘ fun t ↦ t - ρ) y) r := rfl
  rw [heq, hcomp.deriv, mul_one, mul_assoc]

theorem deadCoreProfile_contDiff_two (Λ : ℝ) {ν : ℝ} (hν : 2 < ν) (ρ : ℝ) :
    ContDiff ℝ 2 (deadCoreProfile Λ ν ρ) :=
  contDiff_const.mul ((contDiff_posPart_rpow_two hν).comp (contDiff_id.sub contDiff_const))

theorem deadCoreProfile_iteratedDeriv_two (Λ : ℝ) {ν : ℝ} (hν : 2 < ν) (ρ r : ℝ) :
    iteratedDeriv 2 (deadCoreProfile Λ ν ρ) r =
      Λ * ν * (ν - 1) * (max (r - ρ) 0) ^ (ν - 2) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (deadCoreProfile Λ ν ρ) = fun t ↦ Λ * ν * (max (t - ρ) 0) ^ (ν - 1) from
      funext (deadCoreProfile_deriv Λ (one_lt_two.trans hν) ρ)]
  have hd : HasDerivAt (fun t : ℝ ↦ t - ρ) 1 r := by simpa using (hasDerivAt_id' r).sub_const ρ
  have hcomp := ((hasDerivAt_posPart_rpow (by linarith : 1 < ν - 1) (r - ρ)).comp r hd).const_mul
    (Λ * ν)
  have heq : deriv (fun t ↦ Λ * ν * (max (t - ρ) 0) ^ (ν - 1)) r =
      deriv (fun y ↦ Λ * ν * ((fun s ↦ (max s 0) ^ (ν - 1)) ∘ fun t ↦ t - ρ) y) r := rfl
  rw [heq, hcomp.deriv, show ν - 1 - 1 = ν - 2 by ring]; ring

section DeadCoreHilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private lemma deadCoreBarrier_contDiffAt_of_profile {n : ℕ∞} (Λ : ℝ) {ν : ℝ} (hν : ν ≠ 0)
    {R d : ℝ} (hρ : 0 < R - (d / Λ) ^ (1 / ν))
    (hprof : ContDiff ℝ n (deadCoreProfile Λ ν (R - (d / Λ) ^ (1 / ν)))) (x₀ x : E) :
    ContDiffAt ℝ n (deadCoreBarrier Λ ν R d x₀) x := by
  set ρ := R - (d / Λ) ^ (1 / ν)
  rw [show deadCoreBarrier Λ ν R d x₀ = fun y ↦ deadCoreProfile Λ ν ρ ‖y - x₀‖ from
    funext (deadCoreBarrier_eq_deadCoreProfile Λ ν R d x₀)]
  by_cases hx : x = x₀
  · subst hx
    have hev : (fun y : E ↦ deadCoreProfile Λ ν ρ ‖y - x‖) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds x hρ] with y hy
      exact deadCoreProfile_eq_zero_of_le Λ hν (mem_ball_iff_norm.mp hy).le
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · exact hprof.contDiffAt.comp x
      ((contDiffAt_norm ℝ (sub_ne_zero.mpr hx)).comp x (contDiffAt_id.sub contDiffAt_const))

omit [CompleteSpace E] in
theorem deadCoreBarrier_contDiffAt_one (Λ : ℝ) {ν : ℝ} (hν : 1 < ν) {R d : ℝ}
    (hρ : 0 < R - (d / Λ) ^ (1 / ν)) (x₀ x : E) :
    ContDiffAt ℝ 1 (deadCoreBarrier Λ ν R d x₀) x :=
  deadCoreBarrier_contDiffAt_of_profile Λ (zero_lt_one.trans hν).ne' hρ
    (deadCoreProfile_contDiff_one Λ hν _) x₀ x

theorem deadCoreBarrier_gradient_eq_zero_of_mem_closedBall (Λ : ℝ) {ν : ℝ} (hν : 1 < ν)
    {R d : ℝ} (hρ : 0 < R - (d / Λ) ^ (1 / ν)) {x₀ x : E}
    (hx : x ∈ Metric.closedBall x₀ (R - (d / Λ) ^ (1 / ν))) :
    ∇ (deadCoreBarrier Λ ν R d x₀) x = 0 := by
  set ρ := R - (d / Λ) ^ (1 / ν)
  by_cases hx0 : x = x₀
  · subst hx0
    have hev : deadCoreBarrier Λ ν R d x =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds x hρ] with y hy
      exact deadCoreBarrier_eq_zero_of_mem_closedBall Λ (zero_lt_one.trans hν).ne' R d
        (ball_subset_closedBall hy)
    simp only [gradient, ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev).fderiv, map_zero]
  · have hd1 : deriv (deadCoreProfile Λ ν ρ) ‖x - x₀‖ = 0 := by
      rw [deadCoreProfile_deriv Λ hν ρ ‖x - x₀‖,
        max_eq_right (sub_nonpos.mpr (mem_closedBall_iff_norm.mp hx)),
        Real.zero_rpow (sub_pos.mpr hν).ne', mul_zero]
    have hcomp : HasDerivAt (deadCoreProfile Λ ν ρ) 0 ‖x - x₀‖ := by
      rw [← hd1]
      exact ((deadCoreProfile_contDiff_one Λ hν ρ).differentiable one_ne_zero _).hasDerivAt
    have hn : HasFDerivAt (fun y : E ↦ ‖y - x₀‖) (‖x - x₀‖⁻¹ • innerSL ℝ (x - x₀)) x := by
      simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
        (TauCeti.hasFDerivAt_norm_of_ne (sub_ne_zero.mpr hx0)).comp x
          ((hasFDerivAt_id x).sub_const x₀)
    have hf : fderiv ℝ (deadCoreBarrier Λ ν R d x₀) x = 0 := by
      rw [show deadCoreBarrier Λ ν R d x₀ = (deadCoreProfile Λ ν ρ ∘ fun y : E ↦ ‖y - x₀‖) from
          funext (deadCoreBarrier_eq_deadCoreProfile Λ ν R d x₀),
        (hcomp.comp_hasFDerivAt x hn).fderiv]
      ext v; simp
    simp only [gradient, hf, map_zero]

omit [CompleteSpace E] in
theorem deadCoreBarrier_contDiffAt_two_off_sphere (Λ : ℝ) {ν : ℝ} (hν : 1 < ν) {R d : ℝ}
    (hρ : 0 < R - (d / Λ) ^ (1 / ν)) {x₀ x : E}
    (hx : ‖x - x₀‖ ≠ R - (d / Λ) ^ (1 / ν)) :
    ContDiffAt ℝ 2 (deadCoreBarrier Λ ν R d x₀) x := by
  set ρ := R - (d / Λ) ^ (1 / ν)
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hev : deadCoreBarrier Λ ν R d x₀ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_iff_norm.mpr hlt)] with y hy
      exact deadCoreBarrier_eq_zero_of_mem_closedBall Λ (zero_lt_one.trans hν).ne' R d
        (ball_subset_closedBall hy)
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hne : x ≠ x₀ := sub_ne_zero.mp (norm_pos_iff.mp (hρ.trans hgt))
    have hev : deadCoreBarrier Λ ν R d x₀ =ᶠ[𝓝 x] fun y : E ↦ Λ * (‖y - x₀‖ - ρ) ^ ν := by
      have hopen : IsOpen {y : E | ρ < ‖y - x₀‖} :=
        isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
      filter_upwards [hopen.mem_nhds hgt] with y hy
      rw [deadCoreBarrier_eq_deadCoreProfile, deadCoreProfile_def,
        max_eq_left (sub_nonneg.mpr hy.le)]
    have h1d : ContDiffAt ℝ 2 (fun t : ℝ ↦ Λ * (t - ρ) ^ ν) ‖x - x₀‖ :=
      contDiffAt_const.mul
        ((contDiffAt_id.sub contDiffAt_const).rpow_const_of_ne (sub_pos.mpr hgt).ne')
    exact (h1d.fun_comp x ((contDiffAt_norm ℝ (sub_ne_zero.mpr hne)).comp x
      (contDiffAt_id.sub contDiffAt_const))).congr_of_eventuallyEq hev

omit [CompleteSpace E] in
theorem deadCoreBarrier_contDiffAt_two (Λ : ℝ) {ν : ℝ} (hν : 2 < ν) {R d : ℝ}
    (hρ : 0 < R - (d / Λ) ^ (1 / ν)) (x₀ x : E) :
    ContDiffAt ℝ 2 (deadCoreBarrier Λ ν R d x₀) x :=
  deadCoreBarrier_contDiffAt_of_profile Λ (by linarith) hρ
    (deadCoreProfile_contDiff_two Λ hν _) x₀ x

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma deadCoreBarrier_annulus_equiv (Λ ν R d : ℝ) (x₀ : E) {x : E}
    (hx : R - (d / Λ) ^ (1 / ν) < ‖x - x₀‖) :
    deadCoreBarrier Λ ν R d x₀ =ᶠ[𝓝 x]
      fun y : E ↦ powerProfile Λ ν (‖y - x₀‖ - (R - (d / Λ) ^ (1 / ν))) := by
  have hopen : IsOpen {y : E | R - (d / Λ) ^ (1 / ν) < ‖y - x₀‖} :=
    isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
  filter_upwards [hopen.mem_nhds hx] with y hy
  rw [deadCoreBarrier_eq_deadCoreProfile, deadCoreProfile_def, powerProfile_def,
    max_eq_left (sub_nonneg.mpr hy.le)]

private lemma powerProfile_shift_derivs (Λ ν ρ : ℝ) {r : ℝ} (hr : ρ < r) :
    ContDiffAt ℝ 2 (fun t : ℝ ↦ powerProfile Λ ν (t - ρ)) r ∧
      deriv (fun t : ℝ ↦ powerProfile Λ ν (t - ρ)) r = deriv (powerProfile Λ ν) (r - ρ) ∧
      iteratedDeriv 2 (fun t : ℝ ↦ powerProfile Λ ν (t - ρ)) r =
        iteratedDeriv 2 (powerProfile Λ ν) (r - ρ) := by
  have hcd := (powerProfile_contDiffAt Λ ν (sub_pos.mpr hr)).fun_comp r
    (contDiffAt_id.sub contDiffAt_const)
  have hsub : (fun u : ℝ ↦ powerProfile Λ ν (u - ρ)) =
      fun u : ℝ ↦ powerProfile Λ ν ((-ρ) + u) := funext fun u ↦ by ring_nf
  exact ⟨hcd, by rw [hsub, deriv_comp_const_add]; ring_nf,
    by rw [hsub, congrFun (iteratedDeriv_comp_const_add 2 (powerProfile Λ ν) (-ρ)) r]; ring_nf⟩

theorem deadCoreBarrier_annulus_calculus {Λ ν R d : ℝ} (hΛ : 0 < Λ) (hν : 0 < ν)
    (hρ : 0 ≤ R - (d / Λ) ^ (1 / ν)) {x₀ x : E} (hx : R - (d / Λ) ^ (1 / ν) < ‖x - x₀‖)
    (β : ℝ) :
    ContDiffAt ℝ 2 (deadCoreBarrier Λ ν R d x₀) x ∧
      ∇ (deadCoreBarrier Λ ν R d x₀) x =
        (Λ * ν * (‖x - x₀‖ - (R - (d / Λ) ^ (1 / ν))) ^ (ν - 1) / ‖x - x₀‖) • (x - x₀) ∧
      ‖∇ (deadCoreBarrier Λ ν R d x₀) x‖ =
        Λ * ν * (‖x - x₀‖ - (R - (d / Λ) ^ (1 / ν))) ^ (ν - 1) ∧
      ‖∇ (deadCoreBarrier Λ ν R d x₀) x‖ ^ (-β) *
          TauCeti.PDE.infinityLaplacian (deadCoreBarrier Λ ν R d x₀) x =
        Λ ^ (3 - β) * ν ^ (3 - β) * (ν - 1) *
          (‖x - x₀‖ - (R - (d / Λ) ^ (1 / ν))) ^ ((ν - 2) + (ν - 1) * (2 - β)) := by
  set ρ := R - (d / Λ) ^ (1 / ν); set s := ‖x - x₀‖ - ρ; have hs : 0 < s := sub_pos.mpr hx
  have hne : x ≠ x₀ := sub_ne_zero.mp (norm_pos_iff.mp (hρ.trans_lt hx))
  obtain ⟨hcd1, hd1, hd2⟩ := powerProfile_shift_derivs Λ ν ρ hx
  have hd_pos : 0 < deriv (fun t : ℝ ↦ powerProfile Λ ν (t - ρ)) ‖x - x₀‖ := by
    rw [hd1]; exact powerProfile_deriv_pos hΛ hν hs
  obtain ⟨hcd, hgrad, hgn, hlap⟩ := radial_gradient_and_fracInftyLaplacian hne hcd1
    (Or.inr hd_pos.ne')
  have hev : deadCoreBarrier Λ ν R d x₀ =ᶠ[𝓝 x] fun y : E ↦ powerProfile Λ ν (‖y - x₀‖ - ρ) :=
    deadCoreBarrier_annulus_equiv Λ ν R d x₀ hx
  have hev_grad : ∇ (deadCoreBarrier Λ ν R d x₀) x =
      ∇ (fun y : E ↦ powerProfile Λ ν (‖y - x₀‖ - ρ)) x := by
    simp only [gradient, Filter.EventuallyEq.fderiv_eq hev]
  have hev_hess : TauCeti.hessianOperator (deadCoreBarrier Λ ν R d x₀) x =
      TauCeti.hessianOperator (fun y : E ↦ powerProfile Λ ν (‖y - x₀‖ - ρ)) x := by
    rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient]
    exact Filter.EventuallyEq.fderiv_eq ((eventually_eventually_nhds.mpr hev).mono fun y hy ↦ by
      simp only [gradient, Filter.EventuallyEq.fderiv_eq hy])
  have hev_inf : TauCeti.PDE.infinityLaplacian (deadCoreBarrier Λ ν R d x₀) x =
      TauCeti.PDE.infinityLaplacian (fun y : E ↦ powerProfile Λ ν (‖y - x₀‖ - ρ)) x := by
    rw [TauCeti.PDE.infinityLaplacian_def, TauCeti.PDE.infinityLaplacian_def, hev_grad, hev_hess]
  rw [hev_grad, hev_inf]
  refine ⟨hcd.congr_of_eventuallyEq hev, ?_, ?_, ?_⟩
  · rw [hgrad, hd1, powerProfile_deriv Λ ν hs]
  · rw [hgn, abs_of_pos hd_pos, hd1, powerProfile_deriv Λ ν hs]
  · rw [hlap, abs_of_pos hd_pos, hd1, hd2, mul_comm, powerProfile_lhs_eq hΛ hν hs β]

private lemma deadCoreBarrier_annulus_bridge {Λ ν R d : ℝ} (hΛ : 0 < Λ) (hν : 0 < ν)
    (hρ : 0 ≤ R - (d / Λ) ^ (1 / ν)) {x₀ x : E} (hx : R - (d / Λ) ^ (1 / ν) < ‖x - x₀‖)
    (β : ℝ) :
    let u := deadCoreBarrier Λ ν R d x₀; let s := ‖x - x₀‖ - (R - (d / Λ) ^ (1 / ν))
    u x = powerProfile Λ ν s ∧ ‖∇ u x‖ = deriv (powerProfile Λ ν) s ∧
      ‖∇ u x‖ ^ (-β) * TauCeti.PDE.infinityLaplacian u x =
        iteratedDeriv 2 (powerProfile Λ ν) s * (deriv (powerProfile Λ ν) s) ^ (2 - β) := by
  intro u s; have hs : 0 < s := sub_pos.mpr hx
  have hcalc := deadCoreBarrier_annulus_calculus hΛ hν hρ hx β
  refine ⟨?_, ?_, ?_⟩
  · rw [show u x = deadCoreBarrier Λ ν R d x₀ x from rfl, deadCoreBarrier_eq_deadCoreProfile,
      deadCoreProfile_def, powerProfile_def, max_eq_left hs.le]
  · rw [show ‖∇ u x‖ = ‖∇ (deadCoreBarrier Λ ν R d x₀) x‖ from rfl, hcalc.2.2.1,
      powerProfile_deriv Λ ν hs]
  · rw [show ‖∇ u x‖ ^ (-β) * TauCeti.PDE.infinityLaplacian u x =
        ‖∇ (deadCoreBarrier Λ ν R d x₀) x‖ ^ (-β) *
          TauCeti.PDE.infinityLaplacian (deadCoreBarrier Λ ν R d x₀) x from rfl,
      hcalc.2.2.2, powerProfile_lhs_eq hΛ hν hs β]

theorem deadCoreBarrier_potential_pde_annulus {lam γ β α R d : ℝ} (hlam : 0 < lam)
    (hβγ : β + γ < 3) (hαγ : -1 < α + γ)
    (hρ : 0 ≤ R - (d / potentialCoeff lam γ β α) ^ (1 / potentialExp β γ α))
    {x₀ x : E} (hx : R - (d / potentialCoeff lam γ β α) ^ (1 / potentialExp β γ α) < ‖x - x₀‖) :
    let u := deadCoreBarrier (potentialCoeff lam γ β α) (potentialExp β γ α) R d x₀
    ‖∇ u x‖ ^ (-β) * TauCeti.PDE.infinityLaplacian u x =
      lam * (‖x - x₀‖ - (R - (d / potentialCoeff lam γ β α) ^ (1 / potentialExp β γ α))) ^ α *
        (u x) ^ γ := by
  intro u
  obtain ⟨hu, _, hlap⟩ := deadCoreBarrier_annulus_bridge (potentialCoeff_pos hlam hβγ hαγ)
    (potentialExp_pos hβγ hαγ) hρ hx β
  change u x = _ at hu; change ‖∇ u x‖ ^ (-β) * TauCeti.PDE.infinityLaplacian u x = _ at hlap
  rw [hlap, hu, potentialProfile_ode hlam hβγ hαγ (sub_pos.mpr hx)]

theorem deadCoreBarrier_combined_pde_annulus {c_abs lam β m q γ α R d : ℝ} (hc : 0 < c_abs)
    (hlam : 0 < lam) (hq : 0 ≤ q) (hmqβ : m + q + β < 3) (hβγ : β + γ < 3) (hαγ : -1 < α + γ)
    (hρ : 0 ≤ R - (d / combinedCoeff c_abs lam β m q γ α) ^ (1 / combinedExp β m q γ α))
    {x₀ x : E}
    (hx : R - (d / combinedCoeff c_abs lam β m q γ α) ^ (1 / combinedExp β m q γ α) < ‖x - x₀‖) :
    let u := deadCoreBarrier (combinedCoeff c_abs lam β m q γ α) (combinedExp β m q γ α) R d x₀
    ‖∇ u x‖ ^ (-β) * TauCeti.PDE.infinityLaplacian u x ≤
      c_abs * (u x) ^ q * ‖∇ u x‖ ^ m +
        lam * (‖x - x₀‖ -
          (R - (d / combinedCoeff c_abs lam β m q γ α) ^ (1 / combinedExp β m q γ α))) ^ α *
          (u x) ^ γ := by
  intro u
  obtain ⟨hu, hg, hlap⟩ := deadCoreBarrier_annulus_bridge
    (combinedCoeff_pos hc hlam hq hmqβ hβγ hαγ) (combinedExp_pos hq hmqβ hβγ hαγ) hρ hx β
  change u x = _ at hu; change ‖∇ u x‖ = _ at hg
  change ‖∇ u x‖ ^ (-β) * TauCeti.PDE.infinityLaplacian u x = _ at hlap
  rw [hlap, hu, hg]; exact ode_supersol_of_combinedProfile hc hlam hq hmqβ hβγ hαγ (sub_pos.mpr hx)

theorem deadCoreBarrier_lem_pde_annulus {c_abs lam β m q γ α R d T : ℝ} (hc : 0 < c_abs)
    (hlam : 0 < lam) (hq : 0 ≤ q) (hmqβ : m + q + β < 3) (hβγ : β + γ < 3) (hγ : -1 < γ)
    (hα : 0 ≤ α) (hT : 0 < T) (hTR : T ≤ R)
    (hTeq : lemBoundaryMap c_abs lam β m q γ α T = d) {x₀ x : E}
    (hx_lo : R - T < ‖x - x₀‖) (hx_hi : ‖x - x₀‖ ≤ R) :
    let Λ := lemChi β m q γ α T * lemCoeff c_abs lam β m q γ
    let ν := lemExp β m q γ; let u := deadCoreBarrier Λ ν R d x₀
    ‖∇ u x‖ ^ (-β) * TauCeti.PDE.infinityLaplacian u x ≤
      c_abs * (u x) ^ q * ‖∇ u x‖ ^ m +
        lam * (1 + (‖x - x₀‖ - (R - T)) ^ 2) ^ (-α) * (u x) ^ γ := by
  intro Λ ν u
  have hΛ := mul_pos (lemChi_pos β m q γ α T) (lemCoeff_pos hc hlam hq hmqβ hβγ hγ)
  have hν := zero_lt_one.trans (one_lt_lemExp hq hmqβ hβγ hγ)
  have hrad_eq : (d / Λ) ^ (1 / ν) = T := by
    rw [← hTeq, lemBoundaryMap_def,
      show lemChi β m q γ α T * lemCoeff c_abs lam β m q γ = Λ from rfl,
      mul_div_cancel_left₀ _ hΛ.ne', one_div, Real.rpow_rpow_inv hT.le hν.ne']
  have hρ : 0 ≤ R - (d / Λ) ^ (1 / ν) := by rw [hrad_eq]; linarith
  have hx : R - (d / Λ) ^ (1 / ν) < ‖x - x₀‖ := by rwa [hrad_eq]
  obtain ⟨hu, hg, hlap⟩ := deadCoreBarrier_annulus_bridge hΛ hν hρ hx β
  change u x = _ at hu; change ‖∇ u x‖ = _ at hg
  change ‖∇ u x‖ ^ (-β) * TauCeti.PDE.infinityLaplacian u x = _ at hlap
  rw [hrad_eq] at hu hg hlap; rw [hlap, hu, hg]
  exact ode_supersol_of_lemProfile hc hlam hq hmqβ hβγ hγ hα (sub_pos.mpr hx_lo) (by linarith)

theorem gradient_eq_zero_and_inner_hessianOperator_nonpos_of_le_deadCoreBarrier
    {Λ ν R d : ℝ} (hν : 1 < ν) (hρ : 0 < R - (d / Λ) ^ (1 / ν))
    {x₀ x : E} (hx_norm : ‖x - x₀‖ = R - (d / Λ) ^ (1 / ν))
    {φ : E → ℝ} (hφ_cd : ContDiffAt ℝ 2 φ x) (hφ_x : φ x = 0)
    (hφ_le : ∀ᶠ y in 𝓝 x, φ y ≤ deadCoreBarrier Λ ν R d x₀ y) :
    ∇ φ x = 0 ∧ ∀ v : E, ⟪TauCeti.hessianOperator φ x v, v⟫_ℝ ≤ 0 := by
  set ρ := R - (d / Λ) ^ (1 / ν); set u := deadCoreBarrier Λ ν R d x₀
  have hx_cb : x ∈ Metric.closedBall x₀ ρ := mem_closedBall_iff_norm.mpr hx_norm.le
  have hu_x : u x = 0 :=
    deadCoreBarrier_eq_zero_of_mem_closedBall Λ (zero_lt_one.trans hν).ne' R d hx_cb
  have hmin : IsLocalMin (u - φ) x := hφ_le.mono fun y hy ↦ by
    change u x - φ x ≤ u y - φ y; linarith [hu_x, hφ_x]
  have hf_diff := hφ_cd.differentiableAt (by norm_num)
  have hu_diff := (deadCoreBarrier_contDiffAt_one Λ hν hρ x₀ x).differentiableAt one_ne_zero
  have hfderiv_0 := hmin.fderiv_eq_zero; rw [fderiv_sub hu_diff hf_diff] at hfderiv_0
  have hfderiv_φ : fderiv ℝ φ x = 0 := by
    have hfd_u : fderiv ℝ u x = 0 := by
      have : fderiv ℝ u x = InnerProductSpace.toDual ℝ E (∇ u x) := by simp [gradient]
      rw [this, deadCoreBarrier_gradient_eq_zero_of_mem_closedBall Λ hν hρ hx_cb, map_zero]
    rwa [hfd_u, zero_sub, neg_eq_zero] at hfderiv_0
  have hgrad_φ : ∇ φ x = 0 := by simp only [gradient, hfderiv_φ, map_zero]
  refine ⟨hgrad_φ, fun v ↦ ?_⟩
  have hneg_dir : ∀ w : E, ⟪x - x₀, w⟫_ℝ < 0 → ⟪TauCeti.hessianOperator φ x w, w⟫_ℝ ≤ 0 :=
    fun w hw ↦ by
      set ψ : ℝ → ℝ := fun t ↦ φ (x + t • w)
      have hline : ContDiff ℝ ⊤ (fun t : ℝ ↦ x + t • w) :=
        contDiff_const.add (contDiff_id.smul contDiff_const)
      have hψ_cd : ContDiffAt ℝ 2 ψ 0 :=
        (by simpa using hφ_cd : ContDiffAt ℝ 2 φ (x + (0 : ℝ) • w)).fun_comp 0
          (hline.contDiffAt.of_le (by simp))
      have hψ_d2_eq := TauCeti.PDE.iteratedDeriv_two_line_eq_inner_hessianOperator hφ_cd w
      have hψ_d1_0 : deriv ψ 0 = 0 := by
        have hln : HasDerivAt (fun t : ℝ ↦ x + t • w) w 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id' (0 : ℝ)).smul_const w)
        have hd := (by simpa using hf_diff.hasFDerivAt :
          HasFDerivAt φ (fderiv ℝ φ x) (x + (0 : ℝ) • w)).comp_hasDerivAt 0 hln
        rw [show (φ ∘ fun t : ℝ ↦ x + t • w) = ψ from rfl] at hd
        rw [hd.deriv, hfderiv_φ, zero_apply]
      have hψ_0 : ψ 0 = 0 := by simpa [ψ] using hφ_x
      have hψ_le : ∀ᶠ t in 𝓝[>] (0 : ℝ), ψ t ≤ 0 := by
        have hc : Continuous (fun t : ℝ ↦ x + t • w) :=
          continuous_const.add (continuous_id.smul continuous_const)
        have htend : Tendsto (fun t : ℝ ↦ x + t • w) (𝓝[>] 0) (𝓝 x) :=
          ((hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds).trans (by simp)
        have hδ : 0 < (-2 * ⟪x - x₀, w⟫_ℝ) / (‖w‖ ^ 2 + 1) := div_pos (by linarith) (by positivity)
        filter_upwards [Ioo_mem_nhdsGT hδ, htend.eventually hφ_le] with t ht hφt
        have hsq : ‖(x + t • w) - x₀‖ ^ 2 < ρ ^ 2 := by
          rw [show (x + t • w) - x₀ = (x - x₀) + t • w by abel, norm_add_sq_real,
            real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht.1.le, hx_norm]
          have : t * (‖w‖ ^ 2 + 1) < -2 * ⟪x - x₀, w⟫_ℝ := (lt_div_iff₀ (by positivity)).mp ht.2
          nlinarith [ht.1]
        exact hφt.trans_eq (deadCoreBarrier_eq_zero_of_mem_closedBall Λ (zero_lt_one.trans hν).ne'
          R d (mem_closedBall_iff_norm.mpr (by nlinarith [norm_nonneg ((x + t • w) - x₀), hρ])))
      by_contra hpos; push Not at hpos; rw [← hψ_d2_eq] at hpos
      have hd_deriv : HasDerivAt (deriv ψ) (iteratedDeriv 2 ψ 0) 0 := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact ((hψ_cd.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
      have hpos_slope : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < t⁻¹ * deriv ψ t := by
        simpa only [zero_add, hψ_d1_0, sub_zero, smul_eq_mul] using
          hd_deriv.tendsto_slope_zero.eventually (Ioi_mem_nhds hpos)
      have hcomb : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ * deriv ψ t ∧ ContDiffAt ℝ 2 ψ t ∧ ψ t ≤ 0 :=
        (hpos_slope.filter_mono (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)).and
          (((hψ_cd.eventually (by norm_num)).filter_mono nhdsWithin_le_nhds).and hψ_le)
      obtain ⟨δ, hδ_pos, hδ_prop⟩ := Metric.mem_nhdsWithin_iff.mp hcomb
      set t₁ : ℝ := δ / 2; have ht₁_pos : 0 < t₁ := half_pos hδ_pos
      have hδ_lt : ∀ s : ℝ, 0 < s → s ≤ t₁ → dist s 0 < δ := fun s hs0 hs1 ↦ by
        rw [Real.dist_eq, sub_zero, abs_of_pos hs0]; exact hs1.trans_lt (half_lt_self hδ_pos)
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope ψ (deriv ψ) ht₁_pos
        (fun s hs ↦ (eq_or_lt_of_le hs.1).elim (fun h0 ↦ h0 ▸ hψ_cd.continuousAt.continuousWithinAt)
          fun hs0 ↦ ((hδ_prop ⟨hδ_lt s hs0 hs.2, hs0⟩).2.1.continuousAt).continuousWithinAt)
        fun s hs ↦ ((hδ_prop ⟨hδ_lt s hs.1 hs.2.le, hs.1⟩).2.1.differentiableAt
          (by norm_num)).hasDerivAt
      have hc_deriv_pos : 0 < deriv ψ c := pos_of_mul_pos_right
        (hδ_prop ⟨hδ_lt c hc_mem.1 hc_mem.2.le, hc_mem.1⟩).1 (inv_pos.mpr hc_mem.1).le
      have hψ_t₁_le := (hδ_prop ⟨hδ_lt t₁ ht₁_pos le_rfl, ht₁_pos⟩).2.2
      have hψ_t₁_pos : 0 < ψ t₁ := by
        have := hc_eq.symm; rw [hψ_0, sub_zero, sub_zero, div_eq_iff ht₁_pos.ne'] at this
        rw [this]; exact mul_pos hc_deriv_pos ht₁_pos
      linarith
  rcases lt_trichotomy ⟪x - x₀, v⟫_ℝ 0 with hv_neg | hv_zero | hv_pos
  · exact hneg_dir v hv_neg
  · have hdir_seq : ∀ k : ℕ, ⟪TauCeti.hessianOperator φ x (v - ((1 : ℝ) / (k + 1 : ℝ)) • (x - x₀)),
        v - ((1 : ℝ) / (k + 1 : ℝ)) • (x - x₀)⟫_ℝ ≤ 0 := fun k ↦ by
      apply hneg_dir; rw [inner_sub_right, hv_zero, zero_sub, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hx_norm]
      exact neg_neg_of_pos (mul_pos (by positivity) (sq_pos_of_pos hρ))
    have hvec : Tendsto (fun k : ℕ ↦ v - ((1 : ℝ) / (k + 1 : ℝ)) • (x - x₀)) atTop (𝓝 v) := by
      simpa only [zero_smul, sub_zero] using (tendsto_const_nhds (x := v)).sub
        ((tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto _ atTop (𝓝 (0 : ℝ))).smul (tendsto_const_nhds (x := x - x₀)))
    exact le_of_tendsto (((TauCeti.hessianOperator φ x).continuous.inner
      continuous_id).continuousAt.tendsto.comp hvec) (.of_forall hdir_seq)
  · simpa only [map_neg, inner_neg_left, inner_neg_right, neg_neg] using
      hneg_dir (-v) (by rw [inner_neg_right]; exact neg_neg_of_pos hv_pos)

end DeadCoreHilbert

/-! #### Abstract Plateau-Point Criterion -/

theorem plateau_of_le_deadCoreBarrier_sphere {E : Type*} [NormedAddCommGroup E]
    {Λ ν R d : ℝ} (hΛ : 0 < Λ) (hν : 0 < ν) (hR : 0 < R) (hd0 : 0 ≤ d) (hdR : d < Λ * R ^ ν)
    {x₀ : E} {v : E → ℝ} (hv_nonneg : ∀ x ∈ Metric.ball x₀ R, 0 ≤ v x)
    (hv_le : ∀ x ∈ Metric.ball x₀ R, v x ≤ deadCoreBarrier Λ ν R d x₀ x) :
    let ρ := R - (d / Λ) ^ (1 / ν)
    0 < ρ ∧ ρ ≤ R ∧ ∀ x ∈ Metric.ball x₀ ρ, v x = 0 := by
  intro ρ
  have hlt_rad : (d / Λ) ^ (1 / ν) < R := by
    have h := Real.rpow_lt_rpow (div_nonneg hd0 hΛ.le) ((div_lt_iff₀ hΛ).mpr (by linarith))
      (one_div_pos.mpr hν)
    rw [one_div] at h ⊢; rwa [Real.rpow_rpow_inv hR.le hν.ne'] at h
  have hρ_le : ρ ≤ R := sub_le_self R (Real.rpow_nonneg (div_nonneg hd0 hΛ.le) _)
  refine ⟨sub_pos.mpr hlt_rad, hρ_le, fun x hx ↦ ?_⟩
  have h1 := hv_nonneg x (Metric.ball_subset_ball hρ_le hx)
  have h2 := hv_le x (Metric.ball_subset_ball hρ_le hx)
  rw [deadCoreBarrier_eq_zero_of_mem_closedBall Λ hν.ne' R d (ball_subset_closedBall hx)] at h2
  exact le_antisymm h2 h1

theorem plateau_of_sSup_ball_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Λ ν R : ℝ} (hΛ : 0 < Λ) (hν : 0 < ν) (hR : 0 < R) {x₀ : E} {v : E → ℝ}
    (hv_cont : ContinuousOn v (Metric.closedBall x₀ R))
    (hv_bdd : BddAbove (v '' Metric.ball x₀ R))
    (hv_nonneg : ∀ x ∈ Metric.closedBall x₀ R, 0 ≤ v x)
    (hN : sSup (v '' Metric.ball x₀ R) < Λ * R ^ ν)
    (hv_le : ∀ x ∈ Metric.ball x₀ R,
      v x ≤ deadCoreBarrier Λ ν R (sSup (v '' Metric.sphere x₀ R)) x₀ x) :
    let d := sSup (v '' Metric.sphere x₀ R); let ρ := R - (d / Λ) ^ (1 / ν)
    0 < ρ ∧ ρ ≤ R ∧ ∀ x ∈ Metric.ball x₀ ρ, v x = 0 := by
  intro d ρ
  have hsphere_le : ∀ y ∈ Metric.sphere x₀ R, v y ≤ sSup (v '' Metric.ball x₀ R) := fun y hy ↦ by
    have hy_norm := mem_sphere_iff_norm.mp hy
    have hmem : ∀ᶠ t : ℝ in 𝓝[<] 1, x₀ + t • (y - x₀) ∈ Metric.ball x₀ R := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le, hy_norm]
      nlinarith [ht.2]
    have htend0 : Tendsto (fun t : ℝ ↦ x₀ + t • (y - x₀)) (𝓝[<] 1) (𝓝 y) := by
      have hc : Continuous (fun t : ℝ ↦ x₀ + t • (y - x₀)) :=
        continuous_const.add (continuous_id.smul continuous_const)
      simpa only [one_smul, add_sub_cancel] using
        (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have htend : Tendsto (fun t : ℝ ↦ x₀ + t • (y - x₀)) (𝓝[<] 1)
        (𝓝[Metric.closedBall x₀ R] y) :=
      tendsto_nhdsWithin_iff.mpr ⟨htend0, hmem.mono fun _ ht ↦ ball_subset_closedBall ht⟩
    exact le_of_tendsto ((hv_cont y (sphere_subset_closedBall hy)).tendsto.comp htend)
      (hmem.mono fun t ht ↦ le_csSup hv_bdd ⟨x₀ + t • (y - x₀), ht, rfl⟩)
  have ⟨hd0, hd_le_N⟩ : 0 ≤ d ∧ d ≤ sSup (v '' Metric.ball x₀ R) := by
    by_cases hne : (v '' Metric.sphere x₀ R).Nonempty
    · obtain ⟨_, y, hy, rfl⟩ := hne
      have hbdd : BddAbove (v '' Metric.sphere x₀ R) :=
        ⟨sSup (v '' Metric.ball x₀ R), fun _ ⟨z, hz, hzr⟩ ↦ hzr ▸ hsphere_le z hz⟩
      exact ⟨(hv_nonneg y (sphere_subset_closedBall hy)).trans (le_csSup hbdd ⟨y, hy, rfl⟩),
        csSup_le ⟨v y, y, hy, rfl⟩ fun _ ⟨z, hz, hzr⟩ ↦ hzr ▸ hsphere_le z hz⟩
    · dsimp only [d]; rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
      exact ⟨le_rfl, (hv_nonneg x₀ (mem_closedBall_self hR.le)).trans
        (le_csSup hv_bdd ⟨x₀, mem_ball_self hR, rfl⟩)⟩
  exact plateau_of_le_deadCoreBarrier_sphere hΛ hν hR hd0 (hd_le_N.trans_lt hN)
    (fun x hx ↦ hv_nonneg x (ball_subset_closedBall hx)) hv_le

theorem plateau_of_sSup_ball_lt_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {Λ ν R : ℝ} (hΛ : 0 < Λ) (hν : 0 < ν) (hR : 0 < R)
    {x₀ : E} {v : E → ℝ} (hv_cont : ContinuousOn v (Metric.closedBall x₀ R))
    (hv_nonneg : ∀ x ∈ Metric.closedBall x₀ R, 0 ≤ v x)
    (hN : sSup (v '' Metric.ball x₀ R) < Λ * R ^ ν)
    (hv_le : ∀ x ∈ Metric.ball x₀ R,
      v x ≤ deadCoreBarrier Λ ν R (sSup (v '' Metric.sphere x₀ R)) x₀ x) :
    let d := sSup (v '' Metric.sphere x₀ R); let ρ := R - (d / Λ) ^ (1 / ν)
    0 < ρ ∧ ρ ≤ R ∧ ∀ x ∈ Metric.ball x₀ ρ, v x = 0 :=
  plateau_of_sSup_ball_lt hΛ hν hR hv_cont
    (((isCompact_closedBall x₀ R).bddAbove_image hv_cont).mono
      (image_mono ball_subset_closedBall)) hv_nonneg hN hv_le

end DeadCoreBarrier

end Papers.arxiv_2511_16116
