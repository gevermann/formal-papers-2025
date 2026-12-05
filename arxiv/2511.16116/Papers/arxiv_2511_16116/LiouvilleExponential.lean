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

public import PaperLib.Analysis.Viscosity.ConeComparison
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2511_16116.Defs

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.ProperSpace
import Papers.arxiv_2511_16116.RadialParameters
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Exponential-Nonlinearity Liouville Theorem, Doubling Setup, and Gaussian Supersolution

This module formalizes the exponential-nonlinearity Liouville theory at the end of Section 5 of
Khuu–Huynh–Vo (`arXiv:2511.16116v1`, lines 2192–2373) in Lean with standard axioms:

1. **Ball oscillation API** (`oscOnBall`): oscillation $\mathrm{osc}_{B_R} u = \sup_{B_R} u -
   \inf_{B_R} u$ on open balls centered at the origin, boundedness on finite-dimensional inner
   product spaces, nonnegativity, and pairwise difference bounds on open and closed balls.
2. **Variable-doubling analytical ingredients** (`doublingModulus`, `doublingCoupling`,
   `doublingModulus_deriv_bounds`, `exists_isMaxOn_doublingCoupling`,
   `abs_sub_le_of_doublingCoupling_nonpos`, `const_of_doublingCoupling_nonpos`,
   `mem_ball_and_ne_of_doublingCoupling_pos`, `doubling_radial_hessian_quad_le`,
   `doubling_gradient_norm_le`, `doubling_case2_sInf_nonpos`): the quadratic-adjusted modulus
   $\omega_R(t) = -t + \vartheta t^2$, coupling functional $\Phi_R$, Case 1 constancy limit, Case 2
   positivity of oscillation, interior localization $|x_i|, |y_i| < R_i$, off-diagonal separation
   $x_i \neq y_i$, radial Hessian quadratic bound, gradient norm bound, and asymptotic
   contradiction $\inf a \le 0$.
3. **Downward-cone comparison bridge and Liouville theorems**
   (`isInftySuperharmonicOn_const_sub_of_fracInftySubsolOn_nonneg`,
   `const_of_fracInftySubsolOn_nonneg_of_osc_div_tendsto_zero`,
   `liouville_exponential_subsolution`, `liouville_exponential`,
   `eq_zero_of_const_sol_exponential`, `false_of_const_sol_exponential_gamma_zero`,
   `isFracInftySolOn_zero_exponential`): viscosity $\infty$-superharmonicity of $C - u$ for
   subsolutions with nonnegative forcing, constancy under sublinear oscillation growth, Corollary 17
   and Theorem 15, and classification of constant solutions.
4. **Gaussian supersolution sharpness counterexample** (`gaussianSupersolWitness`,
   `gradient_gaussianSupersolWitness`, `fracInftyLaplacian_gaussianSupersolWitness`,
   `oscOnBall_gaussianSupersolWitness`, `corollary_16_gaussian_supersolution`): the smooth radial
   profile $u(x) = 1 - e^{-\|x\|^2}$ violating constancy in the supersolution direction with
   $a_0 = 2^{3 - \beta - m - \alpha}$.
5. **Intended-domain non-vacuity witnesses** (`witness_theorem15_R2`, `witness_theorem15_R3`,
   `witness_corollary16_R2`, `witness_corollary16_R3`): concrete instantiations on
   `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 3)` with spatially varying coefficient
   $a(x) = 1 + \sin^2 \|x\|$.

## Main declarations

* `oscOnBall`, `oscOnBall_nonneg`, `abs_sub_le_oscOnBall`, `abs_sub_le_oscOnBall_of_mem_closedBall`.
* `doublingModulus`, `doublingModulus_deriv_bounds`, `doublingCoupling`,
  `const_of_doublingCoupling_nonpos`, `mem_ball_and_ne_of_doublingCoupling_pos`,
  `doubling_radial_hessian_quad_le`, `doubling_gradient_norm_le`, `doubling_case2_sInf_nonpos`.
* `isInftySuperharmonicOn_const_sub_of_fracInftySubsolOn_nonneg`,
  `const_of_fracInftySubsolOn_nonneg_of_osc_div_tendsto_zero`,
  `liouville_exponential_subsolution`, `liouville_exponential`,
  `eq_zero_of_const_sol_exponential`, `false_of_const_sol_exponential_gamma_zero`.
* `gaussianSupersolWitness`, `gradient_gaussianSupersolWitness`,
  `fracInftyLaplacian_gaussianSupersolWitness`, `oscOnBall_gaussianSupersolWitness`,
  `corollary_16_gaussian_supersolution`.
* `witness_theorem15_R2`, `witness_theorem15_R3`, `witness_corollary16_R2`,
  `witness_corollary16_R3`.

## Source correspondence

Corresponds to `...tex` (`arXiv:2511.16116v1`, lines 2192–2373):
* `\label{e}` (lines 2201–2204): `oscOnBall`, `oscOnBall_def`, `oscOnBall_nonneg`,
  `abs_sub_le_oscOnBall`.
* `\label{cxmodel}` (Theorem 15, lines 2193–2205): `liouville_exponential`.
* `\label{1}`, `\label{3.1}`, `\label{6}`, `\label{9}`, `\label{10}` (proof of Theorem 15,
  lines 2207–2338): `doublingModulus`, `doublingCoupling`, `doublingModulus_deriv_bounds`,
  `abs_sub_le_of_doublingCoupling_nonpos`, `const_of_doublingCoupling_nonpos`,
  `mem_ball_and_ne_of_doublingCoupling_pos`, `doubling_radial_hessian_quad_le`,
  `doubling_gradient_norm_le`, `doubling_case2_sInf_nonpos`.
* `\label{14*}`, `\label{14}`, `\label{15}` (Corollary 16, lines 2339–2370):
  `gaussianSupersolWitness`, `gradient_gaussianSupersolWitness`,
  `fracInftyLaplacian_gaussianSupersolWitness`, `oscOnBall_gaussianSupersolWitness`,
  `corollary_16_gaussian_supersolution`.
* Corollary 17 (lines 2371–2373): `liouville_exponential_subsolution`,
  `const_of_fracInftySubsolOn_nonneg_of_osc_div_tendsto_zero`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient

namespace Papers.arxiv_2511_16116

/-! ### Section 1: Ball Oscillation API -/

section BallOscillationDef

/-- Oscillation of `u : E → ℝ` on the open ball `Metric.ball 0 R`:
$\mathrm{osc}_{B_R} u = \sup_{B_R} u - \inf_{B_R} u$. -/
def oscOnBall {E : Type*} [SeminormedAddCommGroup E] (u : E → ℝ) (R : ℝ) : ℝ :=
  sSup (u '' Metric.ball 0 R) - sInf (u '' Metric.ball 0 R)

theorem oscOnBall_def {E : Type*} [SeminormedAddCommGroup E] (u : E → ℝ) (R : ℝ) :
    oscOnBall u R = sSup (u '' Metric.ball 0 R) - sInf (u '' Metric.ball 0 R) := by
  rw [oscOnBall]

end BallOscillationDef

section BallOscillationFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A continuous scalar function on a finite-dimensional real inner product space is bounded above
on every open ball centered at the origin. -/
theorem bddAbove_image_ball_of_continuous {u : E → ℝ} (hu : Continuous u) (R : ℝ) :
    BddAbove (u '' Metric.ball (0 : E) R) :=
  ((isCompact_closedBall (0 : E) R).bddAbove_image hu.continuousOn).mono
    (Set.image_mono Metric.ball_subset_closedBall)

/-- A continuous scalar function on a finite-dimensional real inner product space is bounded below
on every open ball centered at the origin. -/
theorem bddBelow_image_ball_of_continuous {u : E → ℝ} (hu : Continuous u) (R : ℝ) :
    BddBelow (u '' Metric.ball (0 : E) R) :=
  ((isCompact_closedBall (0 : E) R).bddBelow_image hu.continuousOn).mono
    (Set.image_mono Metric.ball_subset_closedBall)

private lemma le_sSup_image_ball {u : E → ℝ} (hu : Continuous u) {R : ℝ} {z : E}
    (hz : z ∈ Metric.ball (0 : E) R) : u z ≤ sSup (u '' Metric.ball (0 : E) R) :=
  le_csSup (bddAbove_image_ball_of_continuous hu R) (Set.mem_image_of_mem u hz)

private lemma sInf_image_ball_le {u : E → ℝ} (hu : Continuous u) {R : ℝ} {z : E}
    (hz : z ∈ Metric.ball (0 : E) R) : sInf (u '' Metric.ball (0 : E) R) ≤ u z :=
  csInf_le (bddBelow_image_ball_of_continuous hu R) (Set.mem_image_of_mem u hz)

private lemma le_sSup_image_ball_of_mem_closedBall {u : E → ℝ} (hu : Continuous u) {R : ℝ}
    (hR : 0 < R) {z : E} (hz : z ∈ Metric.closedBall (0 : E) R) :
    u z ≤ sSup (u '' Metric.ball (0 : E) R) := by
  have hz_cl : z ∈ closure (Metric.ball (0 : E) R) := by rwa [closure_ball (0 : E) hR.ne']
  exact closure_minimal (fun w hw ↦ le_sSup_image_ball hu hw) (isClosed_le hu continuous_const)
    hz_cl

private lemma sInf_image_ball_le_of_mem_closedBall {u : E → ℝ} (hu : Continuous u) {R : ℝ}
    (hR : 0 < R) {z : E} (hz : z ∈ Metric.closedBall (0 : E) R) :
    sInf (u '' Metric.ball (0 : E) R) ≤ u z := by
  have hz_cl : z ∈ closure (Metric.ball (0 : E) R) := by rwa [closure_ball (0 : E) hR.ne']
  exact closure_minimal (fun w hw ↦ sInf_image_ball_le hu hw) (isClosed_le continuous_const hu)
    hz_cl

/-- For a continuous function `u` and positive radius `R > 0`, `oscOnBall u R` is nonnegative. -/
theorem oscOnBall_nonneg {u : E → ℝ} (hu : Continuous u) {R : ℝ} (hR : 0 < R) :
    0 ≤ oscOnBall u R := by
  rw [oscOnBall_def]
  have h0 : (0 : E) ∈ Metric.ball (0 : E) R := Metric.mem_ball_self hR
  linarith [le_sSup_image_ball hu h0, sInf_image_ball_le hu h0]

/-- On `Metric.ball 0 R`, `sSup (u '' Metric.ball 0 R) - u z` is nonnegative for continuous `u`. -/
theorem sub_nonneg_sSup_image_ball {u : E → ℝ} (hu : Continuous u) {R : ℝ} {z : E}
    (hz : z ∈ Metric.ball (0 : E) R) : 0 ≤ sSup (u '' Metric.ball (0 : E) R) - u z :=
  sub_nonneg.mpr (le_sSup_image_ball hu hz)

/-- On `Metric.ball 0 R`, `sSup (u '' Metric.ball 0 R) - u z` is bounded above by
`oscOnBall u R`. -/
theorem sSup_image_ball_sub_le_oscOnBall {u : E → ℝ} (hu : Continuous u) {R : ℝ} {z : E}
    (hz : z ∈ Metric.ball (0 : E) R) :
    sSup (u '' Metric.ball (0 : E) R) - u z ≤ oscOnBall u R := by
  rw [oscOnBall_def]
  linarith [sInf_image_ball_le hu hz]

/-- Pointwise oscillation bound `|u x - u y| ≤ oscOnBall u R` for `x, y ∈ Metric.ball 0 R`. -/
theorem abs_sub_le_oscOnBall {u : E → ℝ} (hu : Continuous u) {R : ℝ} {x y : E}
    (hx : x ∈ Metric.ball (0 : E) R) (hy : y ∈ Metric.ball (0 : E) R) :
    |u x - u y| ≤ oscOnBall u R := by
  rw [oscOnBall_def, abs_sub_le_iff]
  exact ⟨by linarith [le_sSup_image_ball hu hx, sInf_image_ball_le hu hy],
    by linarith [le_sSup_image_ball hu hy, sInf_image_ball_le hu hx]⟩

/-- By continuity and density of `Metric.ball 0 R` in `Metric.closedBall 0 R` for `0 < R`,
`|u x - u y| ≤ oscOnBall u R` extends to `x, y ∈ Metric.closedBall 0 R`. -/
theorem abs_sub_le_oscOnBall_of_mem_closedBall {u : E → ℝ} (hu : Continuous u) {R : ℝ}
    (hR : 0 < R) {x y : E} (hx : x ∈ Metric.closedBall (0 : E) R)
    (hy : y ∈ Metric.closedBall (0 : E) R) : |u x - u y| ≤ oscOnBall u R := by
  rw [oscOnBall_def, abs_sub_le_iff]
  exact ⟨by linarith [le_sSup_image_ball_of_mem_closedBall hu hR hx,
      sInf_image_ball_le_of_mem_closedBall hu hR hy],
    by linarith [le_sSup_image_ball_of_mem_closedBall hu hR hy,
      sInf_image_ball_le_of_mem_closedBall hu hR hx]⟩

end BallOscillationFiniteDim

/-! ### Section 2: Variable-Doubling Ingredients -/

section DoublingModulus

/-- Quadratic-adjusted doubling modulus $\omega_R(t) = -t + \vartheta t^2$. -/
def doublingModulus (ϑ t : ℝ) : ℝ :=
  -t + ϑ * t ^ 2

theorem doublingModulus_def (ϑ t : ℝ) : doublingModulus ϑ t = -t + ϑ * t ^ 2 := by
  rw [doublingModulus]

@[simp] theorem doublingModulus_zero (ϑ : ℝ) : doublingModulus ϑ 0 = 0 := by
  simp [doublingModulus_def]

/-- Smoothness of `doublingModulus ϑ`. -/
theorem contDiff_doublingModulus (ϑ : ℝ) : ContDiff ℝ ⊤ (doublingModulus ϑ) := by
  rw [show doublingModulus ϑ = fun t : ℝ ↦ -t + ϑ * t ^ 2 from funext (doublingModulus_def ϑ)]
  fun_prop

/-- First derivative $\omega_R'(t) = -1 + 2 \vartheta t$ of `doublingModulus ϑ`. -/
theorem deriv_doublingModulus (ϑ t : ℝ) : deriv (doublingModulus ϑ) t = -1 + 2 * ϑ * t := by
  rw [show doublingModulus ϑ = fun s : ℝ ↦ -s + ϑ * s ^ 2 from funext (doublingModulus_def ϑ)]
  have hd : HasDerivAt (fun s : ℝ ↦ -s + ϑ * s ^ 2) (-1 + ϑ * ((2 : ℕ) * t ^ (2 - 1))) t :=
    (hasDerivAt_id t).neg.add ((hasDerivAt_pow 2 t).const_mul ϑ)
  rw [hd.deriv]; push_cast; ring

/-- Second derivative $\omega_R''(t) = 2 \vartheta$ of `doublingModulus ϑ`. -/
theorem iteratedDeriv_two_doublingModulus (ϑ t : ℝ) :
    iteratedDeriv 2 (doublingModulus ϑ) t = 2 * ϑ := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (doublingModulus ϑ) = fun s : ℝ ↦ -1 + 2 * ϑ * s from
      funext (deriv_doublingModulus ϑ)]
  have hd : HasDerivAt (fun s : ℝ ↦ -1 + 2 * ϑ * s) (0 + (2 * ϑ) * 1) t :=
    (hasDerivAt_const t (-1)).add ((hasDerivAt_id t).const_mul (2 * ϑ))
  rw [hd.deriv]; ring

/-- For `0 < R`, `0 < ϑ ≤ 1 / (4 * R)`, and `t ∈ Icc 0 R`, `doublingModulus ϑ` satisfies
$-1 \le \omega_R'(t) \le -1 / 2$ and $0 \le \omega_R''(t)$. -/
theorem doublingModulus_deriv_bounds {R ϑ t : ℝ} (hR : 0 < R) (hϑ_pos : 0 < ϑ)
    (hϑ_le : ϑ ≤ 1 / (4 * R)) (ht : t ∈ Icc 0 R) :
    -1 ≤ deriv (doublingModulus ϑ) t ∧ deriv (doublingModulus ϑ) t ≤ -1 / 2 ∧
      0 ≤ iteratedDeriv 2 (doublingModulus ϑ) t := by
  rw [deriv_doublingModulus, iteratedDeriv_two_doublingModulus]
  have h4R : ϑ * (4 * R) ≤ 1 := (le_div_iff₀ (by positivity)).mp hϑ_le
  have htR : ϑ * t ≤ ϑ * R := mul_le_mul_of_nonneg_left ht.2 hϑ_pos.le
  exact ⟨by nlinarith [ht.1], by linarith, by linarith⟩

end DoublingModulus

section DoublingCoupling

/-- Variable-doubling coupling functional
$\Phi_R(x, y) = u(x) - u(y) - \kappa \omega_R(\|x - y\|) - 2 \kappa (\|x\|^2 + \|y\|^2)$. -/
def doublingCoupling {E : Type*} [SeminormedAddCommGroup E] (u : E → ℝ) (κ ϑ : ℝ) (x y : E) :
    ℝ :=
  u x - u y - κ * doublingModulus ϑ ‖x - y‖ - 2 * κ * (‖x‖ ^ 2 + ‖y‖ ^ 2)

theorem doublingCoupling_def {E : Type*} [SeminormedAddCommGroup E] (u : E → ℝ) (κ ϑ : ℝ)
    (x y : E) :
    doublingCoupling u κ ϑ x y =
      u x - u y - κ * doublingModulus ϑ ‖x - y‖ - 2 * κ * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  rw [doublingCoupling]

/-- Pointwise quadratic upper bound when `doublingCoupling u κ ϑ` is nonpositive on `(x, y)` and
`(y, x)` with `0 ≤ κ` and `ϑ ≤ 1`. -/
theorem abs_sub_le_of_doublingCoupling_nonpos {E : Type*} [SeminormedAddCommGroup E]
    {u : E → ℝ} {κ ϑ : ℝ} {x y : E} (hκ : 0 ≤ κ) (hϑ : ϑ ≤ 1)
    (hxy : doublingCoupling u κ ϑ x y ≤ 0) (hyx : doublingCoupling u κ ϑ y x ≤ 0) :
    |u x - u y| ≤ κ * doublingModulus ϑ ‖x - y‖ + 2 * κ * (‖x‖ ^ 2 + ‖y‖ ^ 2) ∧
      κ * doublingModulus ϑ ‖x - y‖ + 2 * κ * (‖x‖ ^ 2 + ‖y‖ ^ 2) ≤
        κ * ‖x - y‖ ^ 2 + 2 * κ * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  rw [doublingCoupling_def] at hxy hyx
  rw [norm_sub_rev] at hyx
  refine ⟨abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩, ?_⟩
  rw [doublingModulus_def]
  have hmod : -‖x - y‖ + ϑ * ‖x - y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    nlinarith [norm_nonneg (x - y), sq_nonneg ‖x - y‖]
  nlinarith [mul_le_mul_of_nonneg_left hmod hκ]

/-- Constancy criterion from nonpositivity of `doublingCoupling`: if `oscOnBall u R / R → 0` as
`R → ∞` and for all sufficiently large `R` the coupling functional
`doublingCoupling u (oscOnBall u R / R ^ 2) ϑ` is nonpositive on
`Metric.closedBall 0 R ×ˢ Metric.closedBall 0 R` for some `ϑ ∈ Ioc 0 (1 / (4 * R))`, then `u` is
constant on `E`. -/
theorem const_of_doublingCoupling_nonpos {E : Type*} [SeminormedAddCommGroup E] {u : E → ℝ}
    (hosc : Tendsto (fun R : ℝ ↦ oscOnBall u R / R) atTop (𝓝 0))
    (hcase1 : ∃ R₀ > 0, ∀ R > R₀, ∃ ϑ ∈ Ioc 0 (1 / (4 * R)),
      ∀ x ∈ Metric.closedBall (0 : E) R, ∀ y ∈ Metric.closedBall (0 : E) R,
        doublingCoupling u (oscOnBall u R / R ^ 2) ϑ x y ≤ 0) :
    ∀ x y : E, u x = u y := by
  obtain ⟨R₀, hR₀_pos, hR₀⟩ := hcase1
  have hle : ∀ x y : E, u x - u y ≤ 0 := fun x y ↦ by
    set C : ℝ := ‖x - y‖ + ‖x - y‖ ^ 2 + 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)
    have hκ_lim : Tendsto (fun R : ℝ ↦ |oscOnBall u R / R ^ 2| * C) atTop (𝓝 0) := by
      have hdiv : (fun R : ℝ ↦ oscOnBall u R / R ^ 2) =
          fun R : ℝ ↦ (oscOnBall u R / R) * R⁻¹ := by
        ext R; rw [sq, div_mul_eq_div_div, div_eq_mul_inv]
      have h1 : Tendsto (fun R : ℝ ↦ oscOnBall u R / R ^ 2) atTop (𝓝 0) := by
        rw [hdiv]; simpa using hosc.mul tendsto_inv_atTop_zero
      simpa using (continuous_abs.continuousAt.tendsto.comp h1).mul_const C
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hκ_lim ?_
    filter_upwards [eventually_gt_atTop (max R₀ (max 1 (max ‖x‖ ‖y‖)))] with R hR_gt
    have hR_R₀ : R₀ < R := lt_of_le_of_lt (le_max_left _ _) hR_gt
    have hR_one : 1 < R := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hR_gt
    have hx_mem : x ∈ Metric.closedBall (0 : E) R := by
      rw [mem_closedBall_zero_iff]
      exact ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hR_gt.le
    have hy_mem : y ∈ Metric.closedBall (0 : E) R := by
      rw [mem_closedBall_zero_iff]
      exact ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hR_gt.le
    obtain ⟨ϑ, ⟨hϑ_pos, hϑ_le⟩, hΦ⟩ := hR₀ R hR_R₀
    have hϑ1 : ϑ ≤ 1 := hϑ_le.trans (by rw [div_le_one (by linarith)]; linarith)
    have hxy := hΦ x hx_mem y hy_mem
    rw [doublingCoupling_def, doublingModulus_def] at hxy
    set κ : ℝ := oscOnBall u R / R ^ 2
    have hmod_abs : |-‖x - y‖ + ϑ * ‖x - y‖ ^ 2| ≤ ‖x - y‖ + ‖x - y‖ ^ 2 := by
      calc |-‖x - y‖ + ϑ * ‖x - y‖ ^ 2|
          ≤ ‖x - y‖ + |ϑ * ‖x - y‖ ^ 2| :=
            (abs_add_le _ _).trans (by rw [abs_neg, abs_norm])
        _ = ‖x - y‖ + ϑ * ‖x - y‖ ^ 2 := by rw [abs_of_nonneg (by positivity)]
        _ ≤ ‖x - y‖ + ‖x - y‖ ^ 2 := by nlinarith [sq_nonneg ‖x - y‖]
    have hterm1 : κ * (-‖x - y‖ + ϑ * ‖x - y‖ ^ 2) ≤ |κ| * (‖x - y‖ + ‖x - y‖ ^ 2) := by
      calc κ * (-‖x - y‖ + ϑ * ‖x - y‖ ^ 2)
          ≤ |κ * (-‖x - y‖ + ϑ * ‖x - y‖ ^ 2)| := le_abs_self _
        _ = |κ| * |-‖x - y‖ + ϑ * ‖x - y‖ ^ 2| := abs_mul _ _
        _ ≤ |κ| * (‖x - y‖ + ‖x - y‖ ^ 2) := mul_le_mul_of_nonneg_left hmod_abs (abs_nonneg κ)
    have hterm2 : 2 * κ * (‖x‖ ^ 2 + ‖y‖ ^ 2) ≤ |κ| * (2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) := by
      have hκ_le : κ ≤ |κ| := le_abs_self κ
      nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]
    dsimp only [C]; linarith
  exact fun x y ↦ le_antisymm (sub_nonpos.mp (hle x y)) (sub_nonpos.mp (hle y x))

end DoublingCoupling

section DoublingCase2Normed

variable {E : Type*} [NormedAddCommGroup E]

/-- Asymptotic lower-bound collapse for spatially weighted gradient inequalities: if along a
sequence $R_i \to \infty$ with $1 \le R_i$ and $0 \le L_i \to 0$ we have $\|x_i\| \le R_i$,
$p_i \neq 0$, $\|p_i\| \le 5 L_i$, and $a(x_i) (\|x_i\| + 1)^\alpha \|p_i\|^m \le C (L_i / R_i)
\|p_i\|^{2 - \beta}$ with $m \le 2 - \beta$, $-1 < \alpha \le 0$, and $a$ bounded below, then
$\inf a \le 0$. -/
theorem doubling_case2_sInf_nonpos {β m α C : ℝ} {a : E → ℝ} {Rs Ls : ℕ → ℝ} {xs ps : ℕ → E}
    (hm_le : m ≤ 2 - β) (hα_gt : -1 < α) (hα_le : α ≤ 0) (hC : 0 ≤ C)
    (ha_bdd : BddBelow (Set.range a))
    (hRs_lim : Tendsto Rs atTop atTop) (hRs_ge : ∀ i, 1 ≤ Rs i)
    (hLs_nonneg : ∀ i, 0 ≤ Ls i) (hLs_lim : Tendsto Ls atTop (𝓝 0))
    (hxs : ∀ i, ‖xs i‖ ≤ Rs i) (hps_ne : ∀ i, ps i ≠ 0) (hps_le : ∀ i, ‖ps i‖ ≤ 5 * Ls i)
    (hineq : ∀ i, a (xs i) * (‖xs i‖ + 1) ^ α * ‖ps i‖ ^ m ≤
      C * (Ls i / Rs i) * ‖ps i‖ ^ (2 - β)) :
    sInf (Set.range a) ≤ 0 := by
  set K : ℝ := C * (5 : ℝ) ^ (2 - β - m) * (2 : ℝ) ^ (-α)
  have hlim_L : Tendsto (fun i : ℕ ↦ (Ls i) ^ (3 - β - m)) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) ^ (3 - β - m) = 0 := Real.zero_rpow (by linarith)
    rw [← h0]
    exact (Real.continuousAt_rpow_const 0 (3 - β - m) (Or.inr (by linarith))).tendsto.comp hLs_lim
  have hlim_R : Tendsto (fun i : ℕ ↦ (Rs i) ^ (-α - 1)) atTop (𝓝 0) := by
    have heq : -α - 1 = -(1 + α) := by ring
    rw [heq]
    exact (tendsto_rpow_neg_atTop (by linarith : 0 < 1 + α)).comp hRs_lim
  have hlim : Tendsto (fun i : ℕ ↦ K * (Ls i) ^ (3 - β - m) * (Rs i) ^ (-α - 1)) atTop (𝓝 0) := by
    simpa using (hlim_L.const_mul K).mul hlim_R
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds (x := sInf (Set.range a))) hlim
    (.of_forall fun i ↦ ?_)
  have hp_pos : 0 < ‖ps i‖ := norm_pos_iff.mpr (hps_ne i)
  have hR_pos : 0 < Rs i := lt_of_lt_of_le one_pos (hRs_ge i)
  have hL_pos : 0 < Ls i := by linarith [hps_le i]
  have hpm_pos : 0 < ‖ps i‖ ^ m := Real.rpow_pos_of_pos hp_pos m
  have hdiv_p : a (xs i) * (‖xs i‖ + 1) ^ α ≤ C * (Ls i / Rs i) * ‖ps i‖ ^ (2 - β - m) := by
    have h1 := (le_div_iff₀ hpm_pos).mpr (hineq i)
    have hpow : ‖ps i‖ ^ (2 - β) / ‖ps i‖ ^ m = ‖ps i‖ ^ (2 - β - m) :=
      (Real.rpow_sub hp_pos (2 - β) m).symm
    rwa [mul_div_assoc, hpow] at h1
  have hp_rpow : ‖ps i‖ ^ (2 - β - m) ≤ (5 : ℝ) ^ (2 - β - m) * (Ls i) ^ (2 - β - m) := by
    rw [← Real.mul_rpow (by positivity) (hLs_nonneg i)]
    exact Real.rpow_le_rpow hp_pos.le (hps_le i) (by linarith)
  have hL_comb : (Ls i / Rs i) * ((5 : ℝ) ^ (2 - β - m) * (Ls i) ^ (2 - β - m)) =
      (5 : ℝ) ^ (2 - β - m) * (Ls i) ^ (3 - β - m) / Rs i := by
    have hadd : Ls i * (Ls i) ^ (2 - β - m) = (Ls i) ^ (3 - β - m) := by
      conv_lhs => lhs; rw [← Real.rpow_one (Ls i)]
      rw [← Real.rpow_add hL_pos]; congr 1; ring
    calc (Ls i / Rs i) * ((5 : ℝ) ^ (2 - β - m) * (Ls i) ^ (2 - β - m))
        = (5 : ℝ) ^ (2 - β - m) * (Ls i * (Ls i) ^ (2 - β - m)) / Rs i := by ring
      _ = (5 : ℝ) ^ (2 - β - m) * (Ls i) ^ (3 - β - m) / Rs i := by rw [hadd]
  have hstep10 : a (xs i) * (‖xs i‖ + 1) ^ α ≤
      C * ((5 : ℝ) ^ (2 - β - m) * (Ls i) ^ (3 - β - m) / Rs i) := by
    calc a (xs i) * (‖xs i‖ + 1) ^ α
        ≤ C * (Ls i / Rs i) * ‖ps i‖ ^ (2 - β - m) := hdiv_p
      _ ≤ C * (Ls i / Rs i) * ((5 : ℝ) ^ (2 - β - m) * (Ls i) ^ (2 - β - m)) :=
          mul_le_mul_of_nonneg_left hp_rpow (mul_nonneg hC (div_nonneg (hLs_nonneg i) hR_pos.le))
      _ = C * ((5 : ℝ) ^ (2 - β - m) * (Ls i) ^ (3 - β - m) / Rs i) := by
          rw [mul_assoc, hL_comb]
  have hx1_pos : 0 < ‖xs i‖ + 1 := by positivity
  have hx1_rpow_pos : 0 < (‖xs i‖ + 1) ^ α := Real.rpow_pos_of_pos hx1_pos α
  have hx_le_2R : (‖xs i‖ + 1) ^ (-α) ≤ (2 : ℝ) ^ (-α) * (Rs i) ^ (-α) := by
    rw [← Real.mul_rpow two_pos.le hR_pos.le]
    exact Real.rpow_le_rpow hx1_pos.le (by linarith [hxs i, hRs_ge i]) (by linarith)
  have ha_le : a (xs i) ≤ K * (Ls i) ^ (3 - β - m) * (Rs i) ^ (-α - 1) := by
    have hmul := (le_div_iff₀ hx1_rpow_pos).mpr hstep10
    have hinv : ((‖xs i‖ + 1) ^ α)⁻¹ = (‖xs i‖ + 1) ^ (-α) := (Real.rpow_neg hx1_pos.le α).symm
    rw [div_eq_mul_inv, hinv] at hmul
    have hR_comb : (Rs i)⁻¹ * (Rs i) ^ (-α) = (Rs i) ^ (-α - 1) := by
      rw [← Real.rpow_neg_one (Rs i), ← Real.rpow_add hR_pos]; congr 1; ring
    calc a (xs i)
        ≤ C * ((5 : ℝ) ^ (2 - β - m) * (Ls i) ^ (3 - β - m) / Rs i) * (‖xs i‖ + 1) ^ (-α) := hmul
      _ ≤ C * ((5 : ℝ) ^ (2 - β - m) * (Ls i) ^ (3 - β - m) / Rs i) *
            ((2 : ℝ) ^ (-α) * (Rs i) ^ (-α)) :=
          mul_le_mul_of_nonneg_left hx_le_2R (by positivity)
      _ = K * (Ls i) ^ (3 - β - m) * ((Rs i)⁻¹ * (Rs i) ^ (-α)) := by
          dsimp only [K]; rw [div_eq_mul_inv]; ring
      _ = K * (Ls i) ^ (3 - β - m) * (Rs i) ^ (-α - 1) := by rw [hR_comb]
  exact (csInf_le ha_bdd (Set.mem_range_self (xs i))).trans ha_le

end DoublingCase2Normed

section DoublingCase2InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Radial Hessian quadratic-form upper bound along $w \neq 0$ when $0 \le \kappa$,
$\omega' \le 0$, and $0 \le \omega''$: the tangential projection term is nonpositive by
Cauchy–Schwarz, yielding $\langle Z p, p \rangle \le \kappa \omega'' \|p\|^2$. -/
theorem doubling_radial_hessian_quad_le {w p : E} (hw : w ≠ 0) {κ d₁ d₂ : ℝ}
    (hκ : 0 ≤ κ) (hd₁ : d₁ ≤ 0) (hd₂ : 0 ≤ d₂) :
    κ * d₂ * (⟪w, p⟫_ℝ ^ 2 / ‖w‖ ^ 2) +
        κ * (d₁ / ‖w‖) * (‖p‖ ^ 2 - ⟪w, p⟫_ℝ ^ 2 / ‖w‖ ^ 2) ≤
      κ * d₂ * ‖p‖ ^ 2 := by
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hcs : ⟪w, p⟫_ℝ ^ 2 ≤ ‖w‖ ^ 2 * ‖p‖ ^ 2 := by
    have habs := abs_real_inner_le_norm w p
    nlinarith [abs_nonneg ⟪w, p⟫_ℝ, sq_abs ⟪w, p⟫_ℝ, norm_nonneg w, norm_nonneg p]
  have hquot : ⟪w, p⟫_ℝ ^ 2 / ‖w‖ ^ 2 ≤ ‖p‖ ^ 2 :=
    (div_le_iff₀ (sq_pos_of_pos hw_pos)).mpr (by linarith)
  have hterm1 : κ * d₂ * (⟪w, p⟫_ℝ ^ 2 / ‖w‖ ^ 2) ≤ κ * d₂ * ‖p‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hquot (mul_nonneg hκ hd₂)
  have hterm2 : κ * (d₁ / ‖w‖) * (‖p‖ ^ 2 - ⟪w, p⟫_ℝ ^ 2 / ‖w‖ ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hκ (div_nonpos_of_nonpos_of_nonneg hd₁ hw_pos.le))
      (sub_nonneg.mpr hquot)
  linarith

section DoublingCase2FiniteDim

variable [FiniteDimensional ℝ E]

/-- Attainment of the maximum of `doublingCoupling u κ ϑ` on the compact product
`Metric.closedBall 0 R ×ˢ Metric.closedBall 0 R` for continuous `u` and `0 ≤ R`. -/
theorem exists_isMaxOn_doublingCoupling {u : E → ℝ} (hu : Continuous u) (κ ϑ : ℝ) {R : ℝ}
    (hR : 0 ≤ R) :
    ∃ p ∈ Metric.closedBall (0 : E) R ×ˢ Metric.closedBall (0 : E) R,
      IsMaxOn (Function.uncurry (doublingCoupling u κ ϑ))
        (Metric.closedBall (0 : E) R ×ˢ Metric.closedBall (0 : E) R) p := by
  have hK : IsCompact (Metric.closedBall (0 : E) R ×ˢ Metric.closedBall (0 : E) R) :=
    (isCompact_closedBall (0 : E) R).prod (isCompact_closedBall (0 : E) R)
  have hne : (Metric.closedBall (0 : E) R ×ˢ Metric.closedBall (0 : E) R).Nonempty :=
    ⟨(0, 0), Metric.mem_closedBall_self hR, Metric.mem_closedBall_self hR⟩
  have hcont : Continuous (Function.uncurry (doublingCoupling u κ ϑ)) := by
    have heq : Function.uncurry (doublingCoupling u κ ϑ) =
        fun p : E × E ↦ u p.1 - u p.2 - κ * (-‖p.1 - p.2‖ + ϑ * ‖p.1 - p.2‖ ^ 2) -
          2 * κ * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
      ext ⟨x, y⟩; simp [doublingCoupling_def, doublingModulus_def]
    rw [heq]; fun_prop
  exact hK.exists_isMaxOn hne hcont.continuousOn

/-- Interior localization and off-diagonal distinctness: for continuous `u`, `2 ≤ R`, `0 ≤ ϑ`, and
`x₀, y₀ ∈ Metric.closedBall 0 R`, positivity of
`doublingCoupling u (oscOnBall u R / R ^ 2) ϑ x₀ y₀` forces `0 < oscOnBall u R`,
`x₀ ∈ Metric.ball 0 R`, `y₀ ∈ Metric.ball 0 R`, and `x₀ ≠ y₀`. -/
theorem mem_ball_and_ne_of_doublingCoupling_pos {u : E → ℝ} (hu : Continuous u) {R ϑ : ℝ}
    (hR : 2 ≤ R) (hϑ : 0 ≤ ϑ) {x₀ y₀ : E}
    (hx₀ : x₀ ∈ Metric.closedBall (0 : E) R) (hy₀ : y₀ ∈ Metric.closedBall (0 : E) R)
    (hpos : 0 < doublingCoupling u (oscOnBall u R / R ^ 2) ϑ x₀ y₀) :
    0 < oscOnBall u R ∧ x₀ ∈ Metric.ball (0 : E) R ∧ y₀ ∈ Metric.ball (0 : E) R ∧ x₀ ≠ y₀ := by
  have hR_pos : 0 < R := by linarith
  set osc : ℝ := oscOnBall u R
  set κ : ℝ := osc / R ^ 2
  have hosc_nonneg : 0 ≤ osc := oscOnBall_nonneg hu hR_pos
  have hdiff_le : u x₀ - u y₀ ≤ osc :=
    (le_abs_self _).trans (abs_sub_le_oscOnBall_of_mem_closedBall hu hR_pos hx₀ hy₀)
  rw [doublingCoupling_def, doublingModulus_def] at hpos
  have hosc_pos : 0 < osc := lt_of_le_of_ne hosc_nonneg fun h0 ↦ by
    have hκ0 : κ = 0 := by simp [κ, ← h0]
    rw [hκ0] at hpos; linarith
  have hκ_pos : 0 < κ := div_pos hosc_pos (sq_pos_of_pos hR_pos)
  have hx₀_norm : ‖x₀‖ ≤ R := mem_closedBall_zero_iff.mp hx₀
  have hy₀_norm : ‖y₀‖ ≤ R := mem_closedBall_zero_iff.mp hy₀
  have hdist_le : ‖x₀ - y₀‖ ≤ 2 * R := by
    calc ‖x₀ - y₀‖ ≤ ‖x₀‖ + ‖y₀‖ := norm_sub_le x₀ y₀
      _ ≤ 2 * R := by linarith
  have hκ_dist : κ * ‖x₀ - y₀‖ ≤ osc := by
    calc κ * ‖x₀ - y₀‖ ≤ (osc / R ^ 2) * (2 * R) :=
          mul_le_mul_of_nonneg_left hdist_le hκ_pos.le
      _ = osc * (2 / R) := by field_simp [hR_pos.ne']
      _ ≤ osc * 1 := mul_le_mul_of_nonneg_left ((div_le_one hR_pos).mpr hR) hosc_pos.le
      _ = osc := mul_one osc
  have hsum_sq : 2 * κ * (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) < 2 * κ * R ^ 2 := by
    have hκR2 : κ * R ^ 2 = osc := div_mul_cancel₀ osc (sq_pos_of_pos hR_pos).ne'
    have hϑ_nonneg : 0 ≤ κ * (ϑ * ‖x₀ - y₀‖ ^ 2) := by positivity
    linarith
  have hx₀_lt : ‖x₀‖ < R := by
    have hsq : ‖x₀‖ ^ 2 < R ^ 2 := by nlinarith [sq_nonneg ‖y₀‖]
    nlinarith [norm_nonneg x₀]
  have hy₀_lt : ‖y₀‖ < R := by
    have hsq : ‖y₀‖ ^ 2 < R ^ 2 := by nlinarith [sq_nonneg ‖x₀‖]
    nlinarith [norm_nonneg y₀]
  have hne : x₀ ≠ y₀ := fun heq ↦ by
    subst heq
    simp only [sub_self, norm_zero, neg_zero, sq, mul_zero, add_zero] at hpos
    nlinarith [sq_nonneg ‖x₀‖]
  exact ⟨hosc_pos, mem_ball_zero_iff.mpr hx₀_lt, mem_ball_zero_iff.mpr hy₀_lt, hne⟩

/-- Doubling penalty gradient norm bound on `Metric.closedBall 0 R`: for continuous `u`,
`1 ≤ R`, `0 < ϑ ≤ 1 / (4 * R)`, and distinct `x, y ∈ Metric.closedBall 0 R`, with
`κ = oscOnBall u R / R ^ 2` and `L = oscOnBall u R / R`, the spatial gradient vector
`(κ * deriv (doublingModulus ϑ) ‖x - y‖ / ‖x - y‖) • (x - y) + (4 * κ) • x` has norm at most
`5 * L`. -/
theorem doubling_gradient_norm_le {u : E → ℝ} (hu : Continuous u) {R ϑ : ℝ}
    (hR : 1 ≤ R) (hϑ_pos : 0 < ϑ) (hϑ_le : ϑ ≤ 1 / (4 * R)) {x y : E}
    (hx : x ∈ Metric.closedBall (0 : E) R) (hy : y ∈ Metric.closedBall (0 : E) R) (hxy : x ≠ y) :
    let κ : ℝ := oscOnBall u R / R ^ 2
    ‖(κ * deriv (doublingModulus ϑ) ‖x - y‖ / ‖x - y‖) • (x - y) + (4 * κ) • x‖ ≤
      5 * (oscOnBall u R / R) := by
  intro κ
  have hR_pos : 0 < R := by linarith
  have hw_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hosc_nonneg : 0 ≤ oscOnBall u R := oscOnBall_nonneg hu hR_pos
  set L : ℝ := oscOnBall u R / R
  have hL_nonneg : 0 ≤ L := div_nonneg hosc_nonneg hR_pos.le
  have hκ_eq : κ = L / R := by dsimp only [κ, L]; rw [sq, div_mul_eq_div_div]
  have hκ_nonneg : 0 ≤ κ := by rw [hκ_eq]; exact div_nonneg hL_nonneg hR_pos.le
  have hκ_le : κ ≤ L := by rw [hκ_eq]; exact div_le_self hL_nonneg hR
  have hκR : κ * R = L := by rw [hκ_eq]; exact div_mul_cancel₀ L hR_pos.ne'
  have hx_norm : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hx
  have hy_norm : ‖y‖ ≤ R := mem_closedBall_zero_iff.mp hy
  have hd_abs : |deriv (doublingModulus ϑ) ‖x - y‖| ≤ 1 := by
    rw [deriv_doublingModulus, abs_le]
    have h4R : ϑ * (4 * R) ≤ 1 := (le_div_iff₀ (by positivity)).mp hϑ_le
    have hdist : ‖x - y‖ ≤ 2 * R := (norm_sub_le x y).trans (by linarith)
    have hϑd : ϑ * ‖x - y‖ ≤ ϑ * (2 * R) := mul_le_mul_of_nonneg_left hdist hϑ_pos.le
    exact ⟨by nlinarith [hw_pos], by linarith⟩
  calc ‖(κ * deriv (doublingModulus ϑ) ‖x - y‖ / ‖x - y‖) • (x - y) + (4 * κ) • x‖
      ≤ ‖(κ * deriv (doublingModulus ϑ) ‖x - y‖ / ‖x - y‖) • (x - y)‖ + ‖(4 * κ) • x‖ :=
        norm_add_le _ _
    _ = κ * |deriv (doublingModulus ϑ) ‖x - y‖| + 4 * κ * ‖x‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul,
          abs_of_nonneg hκ_nonneg, abs_norm, div_mul_cancel₀ _ hw_pos.ne',
          abs_of_nonneg (by positivity : 0 ≤ 4 * κ)]
    _ ≤ κ * 1 + 4 * κ * R := by
        nlinarith [abs_nonneg (deriv (doublingModulus ϑ) ‖x - y‖), norm_nonneg x]
    _ = κ + 4 * L := by rw [mul_one, mul_assoc, hκR]
    _ ≤ 5 * L := by linarith

end DoublingCase2FiniteDim

end DoublingCase2InnerProduct

/-! ### Section 3: Cone-Comparison Bridge, Corollary 17, and Theorem 15 -/

section ConeBridgeAndLiouville

section CompleteSpaceBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma gradient_const (c : ℝ) (x : E) : ∇ (fun _ : E ↦ c) x = 0 := by
  simp [gradient]

private lemma hessianOperator_const (c : ℝ) (x : E) :
    TauCeti.hessianOperator (fun _ : E ↦ c) x = 0 := by
  rw [← TauCeti.fderiv_gradient,
    show ∇ (fun _ : E ↦ c) = fun _ : E ↦ (0 : E) from funext (gradient_const c)]
  exact (hasFDerivAt_const (0 : E) x).fderiv

private lemma gradient_const_sub (C : ℝ) (φ : E → ℝ) :
    ∇ (fun y ↦ C - φ y) = -∇ φ := by
  funext y; simp [gradient, fderiv_const_sub]

private lemma hessianOperator_const_sub (C : ℝ) (φ : E → ℝ) (x : E) :
    TauCeti.hessianOperator (fun y ↦ C - φ y) x = -TauCeti.hessianOperator φ x := by
  rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient, gradient_const_sub, fderiv_neg]

/-- If `u` is a viscosity subsolution of $\Delta_\infty^\beta u \ge F(x, u, \nabla u)$ on `Ω` and
`F x (u x) p ≥ 0` for all `x ∈ Ω` and `p : E`, then `z ↦ C - u z` is viscosity
$\infty$-superharmonic on `Ω` for every constant `C : ℝ`. -/
theorem isInftySuperharmonicOn_const_sub_of_fracInftySubsolOn_nonneg {Ω : Set E} {β : ℝ}
    {F : E → ℝ → E → ℝ} {u : E → ℝ} (hu_sub : IsFracInftySubsolOn Ω β F u)
    (hF_nonneg : ∀ x ∈ Ω, ∀ p : E, 0 ≤ F x (u x) p) (C : ℝ) :
    TauCeti.PDE.IsInftySuperharmonicOn Ω (fun z ↦ C - u z) := by
  have hns : UpperSemicontinuousOn u Ω ∧ ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ →
      TauCeti.PDE.TouchesFromAboveOn Ω u φ x₀ →
      F x₀ (u x₀) (∇ φ x₀) ≤ fracInftyUpperJet β (∇ φ x₀) (TauCeti.hessianOperator φ x₀) :=
    ((isFracInftySubsolOn_tfae Ω β F u).out 1 2).mp hu_sub
  intro x₀ hx₀ φ hφ ht
  by_cases hg : ∇ φ x₀ = 0
  · rw [TauCeti.PDE.infinityLaplacian_def, hg, inner_zero_right]
  · set ψ : E → ℝ := fun y ↦ C - φ y
    have hψ_cd : ContDiffAt ℝ 2 ψ x₀ := contDiffAt_const.sub hφ
    rw [TauCeti.PDE.touchesFromBelowOn_iff] at ht
    have ht_above : TauCeti.PDE.TouchesFromAboveOn Ω u ψ x₀ :=
      TauCeti.PDE.touchesFromAboveOn_iff.mpr
        ⟨hx₀, by dsimp only [ψ]; linarith [ht.2.1],
         ht.2.2.mono fun y hy ↦ by dsimp only [ψ]; linarith⟩
    have hv := hns.2 x₀ hx₀ ψ hψ_cd ht_above
    have hgrad_ψ : ∇ ψ x₀ = -∇ φ x₀ := congrFun (gradient_const_sub C φ) x₀
    have hhess_ψ : TauCeti.hessianOperator ψ x₀ = -TauCeti.hessianOperator φ x₀ :=
      hessianOperator_const_sub C φ x₀
    have hg_ψ : ∇ ψ x₀ ≠ 0 := by rw [hgrad_ψ]; exact neg_ne_zero.mpr hg
    rw [fracInftyUpperJet_eq_fracInftyJet_of_ne_zero β hg_ψ, hgrad_ψ, hhess_ψ,
      fracInftyJet_neg_neg, fracInftyJet_def, ← TauCeti.PDE.infinityLaplacian_def] at hv
    have h0_le : 0 ≤ -(‖∇ φ x₀‖ ^ (-β) * TauCeti.PDE.infinityLaplacian φ x₀) :=
      (hF_nonneg x₀ hx₀ (-∇ φ x₀)).trans hv
    have hpos_rpow : 0 < ‖∇ φ x₀‖ ^ (-β) := Real.rpow_pos_of_pos (norm_pos_iff.mpr hg) (-β)
    exact nonpos_of_mul_nonpos_right (by linarith) hpos_rpow

/-- Every constant solution $u \equiv c$ of $\Delta_\infty^\beta u = a(x)(\|x\| + 1)^\alpha
\|\nabla u\|^m + \lambda |u|^\gamma e^u$ on `Set.univ` with $0 < m$ and $0 < \lambda$ satisfies
$c = 0$. -/
theorem eq_zero_of_const_sol_exponential {β m lam γ α c : ℝ} {a : E → ℝ}
    (hm0 : 0 < m) (hlam : 0 < lam)
    (hsol : IsFracInftySolOn Set.univ β
      (fun x r p ↦ a x * (‖x‖ + 1) ^ α * ‖p‖ ^ m + lam * expNonlinearity γ r)
      (fun _ : E ↦ c)) :
    c = 0 := by
  have hsub := (isFracInftySubsolOn_iff_classical isOpen_univ contDiff_const.contDiffOn).mp
    (isFracInftySolOn_iff.mp hsol).1 (0 : E) (mem_univ _)
  have hjet : fracInftyUpperJet β (0 : E) (0 : E →L[ℝ] E) = 0 := by
    by_cases hβ : β = 2 <;> simp [hβ]
  rw [gradient_const c 0, hessianOperator_const c 0, hjet, norm_zero, Real.zero_rpow hm0.ne',
    mul_zero, zero_add, expNonlinearity_def] at hsub
  by_contra hc
  have hpos : 0 < lam * (|c| ^ γ * Real.exp c) :=
    mul_pos hlam (mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr hc) γ) (Real.exp_pos c))
  linarith

/-- For $0 < m$, $0 < \lambda$, and $\gamma = 0$, no constant function $u \equiv c$ can be a
viscosity solution (or subsolution) of $\Delta_\infty^\beta u = a(x)(\|x\| + 1)^\alpha
\|\nabla u\|^m + \lambda |u|^\gamma e^u$ on `Set.univ`, since $\lambda e^c > 0$. -/
theorem false_of_const_sol_exponential_gamma_zero {β m lam α c : ℝ} {a : E → ℝ}
    (hm0 : 0 < m) (hlam : 0 < lam)
    (hsub : IsFracInftySubsolOn Set.univ β
      (fun x r p ↦ a x * (‖x‖ + 1) ^ α * ‖p‖ ^ m + lam * expNonlinearity 0 r)
      (fun _ : E ↦ c)) :
    False := by
  have h0 := (isFracInftySubsolOn_iff_classical isOpen_univ contDiff_const.contDiffOn).mp
    hsub (0 : E) (mem_univ _)
  have hjet : fracInftyUpperJet β (0 : E) (0 : E →L[ℝ] E) = 0 := by
    by_cases hβ : β = 2 <;> simp [hβ]
  rw [gradient_const c 0, hessianOperator_const c 0, hjet, norm_zero, Real.zero_rpow hm0.ne',
    mul_zero, zero_add, expNonlinearity_def, Real.rpow_zero, one_mul] at h0
  linarith [mul_pos hlam (Real.exp_pos c)]

/-- For $0 < m$ and $0 < \gamma$, the zero function $u \equiv 0$ is a global viscosity solution of
$\Delta_\infty^\beta u = a(x)(\|x\| + 1)^\alpha \|\nabla u\|^m + \lambda |u|^\gamma e^u$ on
`Set.univ`. -/
theorem isFracInftySolOn_zero_exponential {β m lam γ α : ℝ} {a : E → ℝ}
    (hm0 : 0 < m) (hγ0 : 0 < γ) :
    IsFracInftySolOn Set.univ β
      (fun x r p ↦ a x * (‖x‖ + 1) ^ α * ‖p‖ ^ m + lam * expNonlinearity γ r)
      (fun _ : E ↦ (0 : ℝ)) := by
  refine isFracInftySolOn_of_contDiffOn isOpen_univ contDiff_const.contDiffOn
    (fun x _ ↦ ?_) (fun x _ ↦ ?_)
  · rw [gradient_const 0 x, hessianOperator_const 0 x, norm_zero, Real.zero_rpow hm0.ne',
      mul_zero, zero_add, expNonlinearity_def, abs_zero, Real.zero_rpow hγ0.ne', zero_mul,
      mul_zero]
    by_cases hβ : β = 2 <;> simp [hβ]
  · rw [gradient_const 0 x, hessianOperator_const 0 x, norm_zero, Real.zero_rpow hm0.ne',
      mul_zero, zero_add, expNonlinearity_def, abs_zero, Real.zero_rpow hγ0.ne', zero_mul,
      mul_zero]
    by_cases hβ : β = 2 <;> simp [hβ]

end CompleteSpaceBridge

section FiniteDimLiouville

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- General downward-cone Liouville theorem for global fractional $\infty$-subsolutions: if
`u : E → ℝ` is continuous on a finite-dimensional real inner product space `E`, satisfies
`IsFracInftySubsolOn Set.univ β F u` with `0 ≤ F x (u x) p` for all `x, p : E`, and has sublinear
ball oscillation `oscOnBall u R / R → 0` as `R → ∞`, then `u` is constant. -/
theorem const_of_fracInftySubsolOn_nonneg_of_osc_div_tendsto_zero {β : ℝ} {F : E → ℝ → E → ℝ}
    {u : E → ℝ} (hu_cont : Continuous u) (hu_sub : IsFracInftySubsolOn Set.univ β F u)
    (hF_nonneg : ∀ x : E, ∀ p : E, 0 ≤ F x (u x) p)
    (hosc : Tendsto (fun R : ℝ ↦ oscOnBall u R / R) atTop (𝓝 0)) :
    ∀ x y : E, u x = u y := by
  have hle : ∀ x₀ y : E, u y - u x₀ ≤ 0 := fun x₀ y ↦ by
    have hlim_ratio : Tendsto (fun R : ℝ ↦ ‖x₀‖ / R) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := ‖x₀‖)).mul tendsto_inv_atTop_zero
    have hlim_sub : Tendsto (fun R : ℝ ↦ 1 - ‖x₀‖ / R) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim_ratio
    have hlim_inv : Tendsto (fun R : ℝ ↦ (1 - ‖x₀‖ / R)⁻¹) atTop (𝓝 1⁻¹) :=
      hlim_sub.inv₀ one_ne_zero
    have hlim_rhs : Tendsto
        (fun R : ℝ ↦ ((oscOnBall u R / R) * (1 - ‖x₀‖ / R)⁻¹) * ‖y - x₀‖) atTop (𝓝 0) := by
      simpa using (hosc.mul hlim_inv).mul_const ‖y - x₀‖
    refine le_of_tendsto_of_tendsto (tendsto_const_nhds (x := u y - u x₀)) hlim_rhs ?_
    filter_upwards [eventually_gt_atTop (‖x₀‖ + ‖y - x₀‖ + 1)] with R hR
    have hR_pos : 0 < R := by linarith [norm_nonneg x₀, norm_nonneg (y - x₀)]
    have hx₀_ball : x₀ ∈ Metric.ball (0 : E) R := by
      rw [mem_ball_zero_iff]; linarith [norm_nonneg (y - x₀)]
    have hy_subball : y ∈ Metric.ball x₀ (R - ‖x₀ - 0‖) := by
      rw [mem_ball, dist_eq_norm, sub_zero]; linarith
    set C_R : ℝ := sSup (u '' Metric.ball (0 : E) R)
    set w_R : E → ℝ := fun z ↦ C_R - u z
    have hw_cont : ContinuousOn w_R (Metric.ball (0 : E) R) :=
      (continuous_const.sub hu_cont).continuousOn
    have hw_nonneg : ∀ z ∈ Metric.ball (0 : E) R, 0 ≤ w_R z :=
      fun z hz ↦ sub_nonneg_sSup_image_ball hu_cont hz
    have hw_sup : TauCeti.PDE.IsInftySuperharmonicOn (Metric.ball (0 : E) R) w_R :=
      isInftySuperharmonicOn_const_sub_of_fracInftySubsolOn_nonneg
        (hu_sub.mono isOpen_ball (Set.subset_univ _))
        (fun z _ p ↦ hF_nonneg z p) C_R
    have hcone := TauCeti.PDE.le_of_isInftySuperharmonicOn_ball_cone hw_cont hw_nonneg hw_sup
      hx₀_ball hy_subball
    rw [sub_zero] at hcone
    have hd_pos : 0 < R - ‖x₀‖ := by linarith [norm_nonneg (y - x₀)]
    have hw_le_osc : w_R x₀ ≤ oscOnBall u R := sSup_image_ball_sub_le_oscOnBall hu_cont hx₀_ball
    have hstep1 : u y - u x₀ ≤ (oscOnBall u R / (R - ‖x₀‖)) * ‖y - x₀‖ := by
      have hdiff : u y - u x₀ ≤ (w_R x₀ / (R - ‖x₀‖)) * ‖y - x₀‖ := by
        dsimp only [w_R] at hcone; linarith
      exact hdiff.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hw_le_osc hd_pos.le) (norm_nonneg (y - x₀)))
    have hrew : oscOnBall u R / (R - ‖x₀‖) = (oscOnBall u R / R) * (1 - ‖x₀‖ / R)⁻¹ := by
      have hfac : R - ‖x₀‖ = R * (1 - ‖x₀‖ / R) := by field_simp [hR_pos.ne']
      rw [hfac, div_mul_eq_div_div, div_eq_mul_inv]
    rwa [hrew] at hstep1
  exact fun x y ↦ le_antisymm (sub_nonpos.mp (hle y x)) (sub_nonpos.mp (hle x y))

/-- **Liouville theorem for subsolutions with exponential and gradient nonlinearities**: on a
finite-dimensional real inner product space `E`, if $a(x) \ge 0$ for all $x : E$, $\lambda \ge 0$,
and $u : E \to \mathbb{R}$ is a continuous viscosity subsolution of $\Delta_\infty^\beta u \ge
a(x)(\|x\| + 1)^\alpha \|\nabla u\|^m + \lambda |u|^\gamma e^u$ on `Set.univ` satisfying
$\lim_{R \to \infty} (\mathrm{osc}_{B_R} u) / R = 0$, then $u$ is constant (valid for arbitrary
real exponents $\beta, m, \gamma, \alpha$). -/
theorem liouville_exponential_subsolution {β m lam γ α : ℝ} {a u : E → ℝ}
    (ha : ∀ x : E, 0 ≤ a x) (hlam : 0 ≤ lam) (hu_cont : Continuous u)
    (hu_sub : IsFracInftySubsolOn Set.univ β
      (fun x r p ↦ a x * (‖x‖ + 1) ^ α * ‖p‖ ^ m + lam * expNonlinearity γ r) u)
    (hosc : Tendsto (fun R : ℝ ↦ oscOnBall u R / R) atTop (𝓝 0)) :
    ∃ c : ℝ, ∀ x : E, u x = c := by
  have hF_nonneg : ∀ x : E, ∀ p : E,
      0 ≤ a x * (‖x‖ + 1) ^ α * ‖p‖ ^ m + lam * expNonlinearity γ (u x) := fun x p ↦
    add_nonneg
      (mul_nonneg (mul_nonneg (ha x) (Real.rpow_nonneg (by positivity) α))
        (Real.rpow_nonneg (norm_nonneg p) m))
      (mul_nonneg hlam (expNonlinearity_nonneg γ (u x)))
  have hconst := const_of_fracInftySubsolOn_nonneg_of_osc_div_tendsto_zero hu_cont hu_sub
    hF_nonneg hosc
  exact ⟨u 0, fun x ↦ hconst x 0⟩

/-- **Liouville theorem for viscosity solutions with exponential and gradient nonlinearities**: on
a finite-dimensional real inner product space `E`, if $a(x) \ge 0$ for all $x : E$,
$\lambda \ge 0$, and $u : E \to \mathbb{R}$ is a continuous viscosity solution of
$\Delta_\infty^\beta u = a(x)(\|x\| + 1)^\alpha \|\nabla u\|^m + \lambda |u|^\gamma e^u$ on
`Set.univ` satisfying $\lim_{R \to \infty} (\mathrm{osc}_{B_R} u) / R = 0$, then $u$ is constant
(valid for arbitrary real exponents $\beta, m, \gamma, \alpha$). -/
theorem liouville_exponential {β m lam γ α : ℝ} {a u : E → ℝ}
    (ha : ∀ x : E, 0 ≤ a x) (hlam : 0 ≤ lam) (hu_cont : Continuous u)
    (hu_sol : IsFracInftySolOn Set.univ β
      (fun x r p ↦ a x * (‖x‖ + 1) ^ α * ‖p‖ ^ m + lam * expNonlinearity γ r) u)
    (hosc : Tendsto (fun R : ℝ ↦ oscOnBall u R / R) atTop (𝓝 0)) :
    ∃ c : ℝ, ∀ x : E, u x = c :=
  liouville_exponential_subsolution ha hlam hu_cont (isFracInftySolOn_iff.mp hu_sol).1 hosc

/-- Strengthened Liouville conclusion when $0 < m$ and $0 < \lambda$: every continuous viscosity
solution with sublinear oscillation vanishes identically on `E`. -/
theorem liouville_exponential_eq_zero {β m lam γ α : ℝ} {a u : E → ℝ}
    (hm0 : 0 < m) (ha : ∀ x : E, 0 ≤ a x) (hlam : 0 < lam)
    (hu_cont : Continuous u)
    (hu_sol : IsFracInftySolOn Set.univ β
      (fun x r p ↦ a x * (‖x‖ + 1) ^ α * ‖p‖ ^ m + lam * expNonlinearity γ r) u)
    (hosc : Tendsto (fun R : ℝ ↦ oscOnBall u R / R) atTop (𝓝 0)) :
    ∀ x : E, u x = 0 := by
  obtain ⟨c, hc⟩ := liouville_exponential ha hlam.le hu_cont hu_sol hosc
  have hu_eq : u = fun _ : E ↦ c := funext hc
  rw [hu_eq] at hu_sol
  have hc0 := eq_zero_of_const_sol_exponential hm0 hlam hu_sol
  exact fun x ↦ (hc x).trans hc0

end FiniteDimLiouville

end ConeBridgeAndLiouville

/-! ### Section 4: Gaussian Supersolution Counterexample -/

section GaussianSupersolution

section NormedGaussian

variable {E : Type*} [NormedAddCommGroup E]

/-- Radial Gaussian supersolution profile $u(x) = 1 - e^{-\|x\|^2}$ witnessing failure of the
exponential Liouville property for viscosity supersolutions. -/
def gaussianSupersolWitness (x : E) : ℝ :=
  1 - Real.exp (-‖x‖ ^ 2)

theorem gaussianSupersolWitness_def (x : E) :
    gaussianSupersolWitness x = 1 - Real.exp (-‖x‖ ^ 2) := by
  rw [gaussianSupersolWitness]

@[simp] theorem gaussianSupersolWitness_zero : gaussianSupersolWitness (0 : E) = 0 := by
  simp [gaussianSupersolWitness_def]

/-- Nonnegativity $0 \le 1 - e^{-\|x\|^2}$ for all $x : E$. -/
theorem gaussianSupersolWitness_nonneg (x : E) : 0 ≤ gaussianSupersolWitness x := by
  rw [gaussianSupersolWitness_def, sub_nonneg]
  exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖])

/-- Strict upper bound $1 - e^{-\|x\|^2} < 1$ for all $x : E$. -/
theorem gaussianSupersolWitness_lt_one (x : E) : gaussianSupersolWitness x < 1 := by
  rw [gaussianSupersolWitness_def]
  linarith [Real.exp_pos (-‖x‖ ^ 2)]

/-- Strict positivity $0 < 1 - e^{-\|x\|^2}$ away from the origin. -/
theorem gaussianSupersolWitness_pos_of_ne_zero {x : E} (hx : x ≠ 0) :
    0 < gaussianSupersolWitness x := by
  rw [gaussianSupersolWitness_def, sub_pos, Real.exp_lt_one_iff]
  nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hx)]

/-- Continuity of `gaussianSupersolWitness`. -/
theorem continuous_gaussianSupersolWitness : Continuous (gaussianSupersolWitness : E → ℝ) := by
  rw [show (gaussianSupersolWitness : E → ℝ) = fun x ↦ 1 - Real.exp (-‖x‖ ^ 2) from
    funext gaussianSupersolWitness_def]
  fun_prop

end NormedGaussian

section InnerProductGaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Smoothness ($C^\infty$) of `gaussianSupersolWitness` on any real inner product space. -/
theorem contDiff_gaussianSupersolWitness : ContDiff ℝ ⊤ (gaussianSupersolWitness : E → ℝ) := by
  rw [show (gaussianSupersolWitness : E → ℝ) = fun x ↦ 1 - Real.exp (-‖x‖ ^ 2) from
    funext gaussianSupersolWitness_def]
  exact contDiff_const.sub (Real.contDiff_exp.comp (contDiff_norm_sq ℝ).neg)

section CompleteSpaceGaussian

variable [CompleteSpace E]

private def gaussianRadialProfile (r : ℝ) : ℝ := 1 - Real.exp (-r ^ 2)

private lemma contDiff_gaussianRadialProfile : ContDiff ℝ ⊤ gaussianRadialProfile := by
  unfold gaussianRadialProfile; fun_prop

private lemma deriv_gaussianRadialProfile (r : ℝ) :
    deriv gaussianRadialProfile r = 2 * r * Real.exp (-r ^ 2) := by
  unfold gaussianRadialProfile
  have hd : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s ^ 2))
      (0 - Real.exp (-r ^ 2) * -(((2 : ℕ) : ℝ) * r ^ (2 - 1))) r :=
    (hasDerivAt_const r 1).sub (((hasDerivAt_pow 2 r).neg).exp)
  rw [hd.deriv]; push_cast; ring

private lemma iteratedDeriv_two_gaussianRadialProfile (r : ℝ) :
    iteratedDeriv 2 gaussianRadialProfile r = 2 * Real.exp (-r ^ 2) * (1 - 2 * r ^ 2) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv gaussianRadialProfile = fun s : ℝ ↦ 2 * s * Real.exp (-s ^ 2) from
      funext deriv_gaussianRadialProfile]
  have hd : HasDerivAt (fun s : ℝ ↦ 2 * s * Real.exp (-s ^ 2))
      ((2 * 1) * Real.exp (-r ^ 2) +
        (2 * r) * (Real.exp (-r ^ 2) * -(((2 : ℕ) : ℝ) * r ^ (2 - 1)))) r :=
    ((hasDerivAt_id r).const_mul 2).mul (((hasDerivAt_pow 2 r).neg).exp)
  rw [hd.deriv]; push_cast; ring

/-- Exact gradient formula $\nabla u(x) = (2 e^{-\|x\|^2}) x$ for `gaussianSupersolWitness`. -/
theorem gradient_gaussianSupersolWitness (x : E) :
    ∇ (gaussianSupersolWitness : E → ℝ) x = (2 * Real.exp (-‖x‖ ^ 2)) • x := by
  have hnorm_fd : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) (toDual ℝ E ((2 : ℝ) • x)) x := by
    simpa only [sub_zero] using
      (TauCeti.hasGradientAt_norm_sq_sub (x₀ := (0 : E)) x).hasFDerivAt
  have hexp_d : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s)) (Real.exp (-‖x‖ ^ 2)) (‖x‖ ^ 2) := by
    have hd := (hasDerivAt_const (‖x‖ ^ 2) (1 : ℝ)).fun_sub
      (((hasDerivAt_id' (‖x‖ ^ 2)).neg).exp)
    simpa using hd
  have hcomp : HasFDerivAt (gaussianSupersolWitness : E → ℝ)
      (toDual ℝ E ((2 * Real.exp (-‖x‖ ^ 2)) • x)) x := by
    have hc := hexp_d.comp_hasFDerivAt x hnorm_fd
    have hfun : ((fun s : ℝ ↦ 1 - Real.exp (-s)) ∘ fun y : E ↦ ‖y‖ ^ 2) =
        gaussianSupersolWitness := funext fun y ↦ (gaussianSupersolWitness_def y).symm
    rw [hfun] at hc
    refine hc.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [toDual_apply_apply]; ring
  exact (hasGradientAt_iff_hasFDerivAt.mpr hcomp).gradient

/-- Gradient norm $\|\nabla u(x)\| = 2 \|x\| e^{-\|x\|^2}$ for `gaussianSupersolWitness`. -/
theorem norm_gradient_gaussianSupersolWitness (x : E) :
    ‖∇ (gaussianSupersolWitness : E → ℝ) x‖ = 2 * ‖x‖ * Real.exp (-‖x‖ ^ 2) := by
  rw [gradient_gaussianSupersolWitness, norm_smul,
    Real.norm_of_nonneg (mul_nonneg two_pos.le (Real.exp_pos _).le)]
  ring

/-- Fractional $\infty$-Laplacian of `gaussianSupersolWitness` at $x \neq 0$ for all $\beta$:
$\Delta_\infty^\beta u(x) = 2^{3 - \beta} \|x\|^{2 - \beta} e^{(\beta - 3) \|x\|^2}
(1 - 2 \|x\|^2)$. -/
theorem fracInftyLaplacian_gaussianSupersolWitness_of_ne_zero (β : ℝ) {x : E} (hx : x ≠ 0) :
    fracInftyLaplacian β (gaussianSupersolWitness : E → ℝ) x =
      2 ^ (3 - β) * ‖x‖ ^ (2 - β) * Real.exp ((β - 3) * ‖x‖ ^ 2) * (1 - 2 * ‖x‖ ^ 2) := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hd_pos : 0 < deriv gaussianRadialProfile ‖x - 0‖ := by
    rw [sub_zero, deriv_gaussianRadialProfile]
    exact mul_pos (mul_pos two_pos hx_pos) (Real.exp_pos _)
  have hrad := (radial_gradient_and_fracInftyLaplacian_of_deriv_nonneg (β := β) hx
    (contDiff_gaussianRadialProfile.contDiffAt.of_le (by simp)) hd_pos.le (Or.inr hd_pos.ne')).2
  have heq_fn : (fun y : E ↦ gaussianRadialProfile ‖y - 0‖) = gaussianSupersolWitness := by
    ext y; simp [gaussianRadialProfile, gaussianSupersolWitness_def]
  rw [heq_fn, sub_zero, deriv_gaussianRadialProfile, iteratedDeriv_two_gaussianRadialProfile]
    at hrad
  rw [fracInftyLaplacian_def, fracInftyJet_def, ← TauCeti.PDE.infinityLaplacian_def, hrad]
  rw [Real.mul_rpow (mul_nonneg two_pos.le hx_pos.le) (Real.exp_pos _).le,
    Real.mul_rpow two_pos.le hx_pos.le, ← Real.exp_mul]
  have h2_pow : (2 : ℝ) ^ (2 - β) * 2 = 2 ^ (3 - β) := by
    rw [← Real.rpow_add_one two_pos.ne']; congr 1; ring
  have hexp_comb : Real.exp (-‖x‖ ^ 2 * (2 - β)) * Real.exp (-‖x‖ ^ 2) =
      Real.exp ((β - 3) * ‖x‖ ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (2 : ℝ) ^ (2 - β) * ‖x‖ ^ (2 - β) * Real.exp (-‖x‖ ^ 2 * (2 - β)) *
        (2 * Real.exp (-‖x‖ ^ 2) * (1 - 2 * ‖x‖ ^ 2))
      = ((2 : ℝ) ^ (2 - β) * 2) * ‖x‖ ^ (2 - β) *
          (Real.exp (-‖x‖ ^ 2 * (2 - β)) * Real.exp (-‖x‖ ^ 2)) * (1 - 2 * ‖x‖ ^ 2) := by ring
    _ = 2 ^ (3 - β) * ‖x‖ ^ (2 - β) * Real.exp ((β - 3) * ‖x‖ ^ 2) * (1 - 2 * ‖x‖ ^ 2) := by
          rw [h2_pow, hexp_comb]

/-- Global formula for $\Delta_\infty^\beta u(x)$ of `gaussianSupersolWitness` across all $x : E$
when $\beta < 2$. -/
theorem fracInftyLaplacian_gaussianSupersolWitness {β : ℝ} (hβ : β < 2) (x : E) :
    fracInftyLaplacian β (gaussianSupersolWitness : E → ℝ) x =
      2 ^ (3 - β) * ‖x‖ ^ (2 - β) * Real.exp ((β - 3) * ‖x‖ ^ 2) * (1 - 2 * ‖x‖ ^ 2) := by
  by_cases hx : x = 0
  · subst hx
    rw [fracInftyLaplacian_def, gradient_gaussianSupersolWitness, smul_zero,
      fracInftyJet_zero_left, norm_zero, Real.zero_rpow (sub_pos.mpr hβ).ne']
    ring
  · exact fracInftyLaplacian_gaussianSupersolWitness_of_ne_zero β hx

end CompleteSpaceGaussian

section FiniteDimGaussian

variable [FiniteDimensional ℝ E] [Nontrivial E]

/-- Exact ball oscillation $\mathrm{osc}_{B_R} u = 1 - e^{-R^2}$ of `gaussianSupersolWitness` for
every radius $R > 0$ on a nontrivial finite-dimensional real inner product space. -/
theorem oscOnBall_gaussianSupersolWitness {R : ℝ} (hR : 0 < R) :
    oscOnBall (gaussianSupersolWitness : E → ℝ) R = 1 - Real.exp (-R ^ 2) := by
  have h0_mem : (0 : E) ∈ Metric.ball (0 : E) R := Metric.mem_ball_self hR
  have hne_img : ((gaussianSupersolWitness : E → ℝ) '' Metric.ball (0 : E) R).Nonempty :=
    ⟨gaussianSupersolWitness 0, Set.mem_image_of_mem _ h0_mem⟩
  have hinf : sInf ((gaussianSupersolWitness : E → ℝ) '' Metric.ball (0 : E) R) = 0 := by
    refine le_antisymm ?_ ?_
    · simpa using sInf_image_ball_le continuous_gaussianSupersolWitness h0_mem
    · refine le_csInf hne_img ?_
      rintro _ ⟨z, _, rfl⟩; exact gaussianSupersolWitness_nonneg z
  have hsup : sSup ((gaussianSupersolWitness : E → ℝ) '' Metric.ball (0 : E) R) =
      1 - Real.exp (-R ^ 2) := by
    refine le_antisymm (csSup_le hne_img ?_) ?_
    · rintro _ ⟨z, hz, rfl⟩
      rw [gaussianSupersolWitness_def]
      have hz_lt : ‖z‖ < R := mem_ball_zero_iff.mp hz
      have hexp : Real.exp (-R ^ 2) ≤ Real.exp (-‖z‖ ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith [norm_nonneg z])
      linarith
    · obtain ⟨e, he⟩ := sphere_zero_one_nonempty (E := E)
      have he_norm : ‖e‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using he
      have hcont_r : Continuous fun r : ℝ ↦ 1 - Real.exp (-r ^ 2) := by fun_prop
      have hlim : Tendsto (fun r : ℝ ↦ 1 - Real.exp (-r ^ 2)) (𝓝[<] R)
          (𝓝 (1 - Real.exp (-R ^ 2))) :=
        hcont_r.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT hR] with r ⟨hr0, hrR⟩
      have hre_mem : r • e ∈ Metric.ball (0 : E) R := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr0.le, he_norm, mul_one]; exact hrR
      have hval : gaussianSupersolWitness (r • e) = 1 - Real.exp (-r ^ 2) := by
        rw [gaussianSupersolWitness_def, norm_smul, Real.norm_of_nonneg hr0.le, he_norm, mul_one]
      rw [← hval]
      exact le_sSup_image_ball continuous_gaussianSupersolWitness hre_mem
  rw [oscOnBall_def, hsup, hinf, sub_zero]

/-- **Gaussian supersolution counterexample**: on any nontrivial finite-dimensional real inner
product space `E`, for $0 < m \le 2 - \beta$, $\lambda \ge 0$, $\alpha \le 0$, and arbitrary
$\gamma \in \mathbb{R}$, the constant $a_0 = 2^{3 - \beta - m - \alpha} > 0$ and smooth profile
$u(x) = 1 - e^{-\|x\|^2}$ satisfy $\inf a_0 > 0$, global viscosity supersolution inequality
$\Delta_\infty^\beta u \le a_0 (\|x\| + 1)^\alpha \|\nabla u\|^m + \lambda |u|^\gamma e^u$, and
sublinear oscillation $\lim_{R \to \infty} (\mathrm{osc}_{B_R} u) / R = 0$, yet $u$ is not
constant. -/
theorem corollary_16_gaussian_supersolution {β m lam γ α : ℝ}
    (hm0 : 0 < m) (hm_le : m ≤ 2 - β) (hlam : 0 ≤ lam) (hα_le : α ≤ 0) :
    let a₀ : ℝ := (2 : ℝ) ^ (3 - β - m - α)
    0 < a₀ ∧
      0 < sInf (Set.range (fun _ : E ↦ a₀)) ∧
      Continuous (gaussianSupersolWitness : E → ℝ) ∧
      IsFracInftySupersolOn Set.univ β
        (fun x r p ↦ a₀ * (‖x‖ + 1) ^ α * ‖p‖ ^ m + lam * expNonlinearity γ r)
        (gaussianSupersolWitness : E → ℝ) ∧
      Tendsto (fun R : ℝ ↦ oscOnBall (gaussianSupersolWitness : E → ℝ) R / R) atTop (𝓝 0) ∧
      ¬ ∃ c : ℝ, ∀ x : E, gaussianSupersolWitness x = c := by
  intro a₀
  have ha₀_pos : 0 < a₀ := Real.rpow_pos_of_pos two_pos _
  have hβ_lt : β < 2 := by linarith
  have hrange : Set.range (fun _ : E ↦ a₀) = {a₀} := Set.range_const
  have ha₀_inf : 0 < sInf (Set.range (fun _ : E ↦ a₀)) := by
    rw [hrange, csInf_singleton]; exact ha₀_pos
  refine ⟨ha₀_pos, ha₀_inf, continuous_gaussianSupersolWitness, ?_, ?_, ?_⟩
  · refine isFracInftySupersolOn_of_contDiffOn isOpen_univ
      (contDiff_gaussianSupersolWitness.contDiffOn.of_le (by simp)) fun x _ ↦ ?_
    rw [fracInftyLowerJet_eq_fracInftyJet_of_ne hβ_lt.ne, ← fracInftyLaplacian_def,
      fracInftyLaplacian_gaussianSupersolWitness hβ_lt x]
    have hrhs_grad_nonneg :
        0 ≤ a₀ * (‖x‖ + 1) ^ α * ‖∇ (gaussianSupersolWitness : E → ℝ) x‖ ^ m :=
      mul_nonneg (mul_nonneg ha₀_pos.le (Real.rpow_nonneg (by positivity) α))
        (Real.rpow_nonneg (norm_nonneg _) m)
    have hrhs_exp_nonneg : 0 ≤ lam * expNonlinearity γ (gaussianSupersolWitness x) :=
      mul_nonneg hlam (expNonlinearity_nonneg γ (gaussianSupersolWitness x))
    by_cases hx0 : x = 0
    · have hlhs0 :
          2 ^ (3 - β) * ‖x‖ ^ (2 - β) * Real.exp ((β - 3) * ‖x‖ ^ 2) * (1 - 2 * ‖x‖ ^ 2) = 0 := by
        rw [hx0, norm_zero, Real.zero_rpow (sub_pos.mpr hβ_lt).ne']
        ring
      linarith
    · by_cases hlarge : 1 ≤ 2 * ‖x‖ ^ 2
      · have hnonpos :
            2 ^ (3 - β) * ‖x‖ ^ (2 - β) * Real.exp ((β - 3) * ‖x‖ ^ 2) * (1 - 2 * ‖x‖ ^ 2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (mul_nonneg (Real.rpow_nonneg two_pos.le _)
              (Real.rpow_nonneg (norm_nonneg x) _)) (Real.exp_pos _).le)
            (by linarith)
        linarith
      · push Not at hlarge
        have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        have hx_le_one : ‖x‖ ≤ 1 := by nlinarith
        have hw_ge : (2 : ℝ) ^ α ≤ (‖x‖ + 1) ^ α :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hα_le
        have hpow_le : ‖x‖ ^ (2 - β) ≤ ‖x‖ ^ m := by
          have hsub_le : ‖x‖ ^ (2 - β - m) ≤ 1 := by
            simpa using Real.rpow_le_rpow hx_pos.le hx_le_one (by linarith : 0 ≤ 2 - β - m)
          calc ‖x‖ ^ (2 - β)
              = ‖x‖ ^ (2 - β - m) * ‖x‖ ^ m := by
                  rw [← Real.rpow_add hx_pos]; congr 1; ring
            _ ≤ 1 * ‖x‖ ^ m := mul_le_mul_of_nonneg_right hsub_le (Real.rpow_nonneg hx_pos.le m)
            _ = ‖x‖ ^ m := one_mul _
        have hexp_le : Real.exp ((β - 3) * ‖x‖ ^ 2) ≤ Real.exp (-m * ‖x‖ ^ 2) :=
          Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖x‖])
        have hfac_le : 1 - 2 * ‖x‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖x‖]
        have hfac_nonneg : 0 ≤ 1 - 2 * ‖x‖ ^ 2 := by linarith
        have hgrad_m : ‖∇ (gaussianSupersolWitness : E → ℝ) x‖ ^ m =
            2 ^ m * ‖x‖ ^ m * Real.exp (-m * ‖x‖ ^ 2) := by
          rw [norm_gradient_gaussianSupersolWitness,
            Real.mul_rpow (mul_nonneg two_pos.le hx_pos.le) (Real.exp_pos _).le,
            Real.mul_rpow two_pos.le hx_pos.le, ← Real.exp_mul]
          congr 2; ring
        have ha₀_comb : a₀ * (2 : ℝ) ^ α * (2 : ℝ) ^ m = (2 : ℝ) ^ (3 - β) := by
          dsimp only [a₀]
          rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; ring
        have hlhs_le :
            2 ^ (3 - β) * ‖x‖ ^ (2 - β) * Real.exp ((β - 3) * ‖x‖ ^ 2) * (1 - 2 * ‖x‖ ^ 2) ≤
              a₀ * (‖x‖ + 1) ^ α * ‖∇ (gaussianSupersolWitness : E → ℝ) x‖ ^ m := by
          calc 2 ^ (3 - β) * ‖x‖ ^ (2 - β) * Real.exp ((β - 3) * ‖x‖ ^ 2) * (1 - 2 * ‖x‖ ^ 2)
              ≤ 2 ^ (3 - β) * ‖x‖ ^ (2 - β) * Real.exp ((β - 3) * ‖x‖ ^ 2) * 1 :=
                mul_le_mul_of_nonneg_left hfac_le (by positivity)
            _ ≤ 2 ^ (3 - β) * ‖x‖ ^ m * Real.exp (-m * ‖x‖ ^ 2) * 1 := by
                refine mul_le_mul_of_nonneg_right ?_ zero_le_one
                exact mul_le_mul (mul_le_mul_of_nonneg_left hpow_le
                  (Real.rpow_nonneg two_pos.le _)) hexp_le (Real.exp_pos _).le (by positivity)
            _ = a₀ * (2 : ℝ) ^ α * (2 ^ m * ‖x‖ ^ m * Real.exp (-m * ‖x‖ ^ 2)) := by
                rw [mul_one, ← ha₀_comb]; ring
            _ = a₀ * (2 : ℝ) ^ α * ‖∇ (gaussianSupersolWitness : E → ℝ) x‖ ^ m := by
                rw [hgrad_m]
            _ ≤ a₀ * (‖x‖ + 1) ^ α * ‖∇ (gaussianSupersolWitness : E → ℝ) x‖ ^ m :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw_ge ha₀_pos.le)
                  (Real.rpow_nonneg (norm_nonneg _) m)
        linarith
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_inv_atTop_zero ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      exact div_nonneg (oscOnBall_nonneg continuous_gaussianSupersolWitness hR) hR.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      rw [oscOnBall_gaussianSupersolWitness hR, ← one_div]
      exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-R ^ 2)]) hR.le
  · rintro ⟨c, hc⟩
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have h0 := hc 0
    have hv_eq := hc v
    rw [gaussianSupersolWitness_zero] at h0
    linarith [gaussianSupersolWitness_pos_of_ne_zero hv]

end FiniteDimGaussian

end InnerProductGaussian

end GaussianSupersolution

/-! ### Section 5: Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private lemma tendsto_oscOnBall_zero_div {E : Type*} [SeminormedAddCommGroup E] :
    Tendsto (fun R : ℝ ↦ oscOnBall (fun _ : E ↦ (0 : ℝ)) R / R) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have h0_mem : (0 : E) ∈ Metric.ball (0 : E) R := Metric.mem_ball_self hR
  have himg : (fun _ : E ↦ (0 : ℝ)) '' Metric.ball (0 : E) R = {0} :=
    Set.Nonempty.image_const ⟨0, h0_mem⟩ 0
  simp [oscOnBall_def, himg]

/-- Joint intended-domain non-vacuity witness for `liouville_exponential` on
`EuclideanSpace ℝ (Fin 2)` with spatially varying coefficient $a(x) = 1 + \sin^2 \|x\|$. -/
theorem witness_theorem15_R2 :
    let a : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 + (Real.sin ‖x‖) ^ 2
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    (∀ x, 0 < a x) ∧
      0 < sInf (Set.range a) ∧
      Continuous u ∧
      IsFracInftySolOn Set.univ 1
        (fun x r p ↦ a x * (‖x‖ + 1) ^ (-1 / 2 : ℝ) * ‖p‖ ^ (1 / 2 : ℝ) +
          1 * expNonlinearity 2 r) u ∧
      Tendsto (fun R : ℝ ↦ oscOnBall u R / R) atTop (𝓝 0) ∧
      (∃ c : ℝ, ∀ x, u x = c) := by
  intro a u
  have ha_pos : ∀ x, 0 < a x := fun x ↦ by dsimp only [a]; positivity
  have ha_inf : 0 < sInf (Set.range a) := by
    have h1 : (1 : ℝ) ≤ sInf (Set.range a) := by
      refine le_csInf ⟨a 0, Set.mem_range_self 0⟩ ?_
      rintro _ ⟨x, rfl⟩; dsimp only [a]; nlinarith [sq_nonneg (Real.sin ‖x‖)]
    linarith
  have hu_cont : Continuous u := continuous_const
  have hu_sol : IsFracInftySolOn Set.univ 1
      (fun x r p ↦ a x * (‖x‖ + 1) ^ (-1 / 2 : ℝ) * ‖p‖ ^ (1 / 2 : ℝ) +
        1 * expNonlinearity 2 r) u :=
    isFracInftySolOn_zero_exponential (by norm_num) (by norm_num)
  have hosc : Tendsto (fun R : ℝ ↦ oscOnBall u R / R) atTop (𝓝 0) := tendsto_oscOnBall_zero_div
  exact ⟨ha_pos, ha_inf, hu_cont, hu_sol, hosc,
    liouville_exponential (fun x ↦ (ha_pos x).le) (by norm_num) hu_cont hu_sol hosc⟩

/-- Joint intended-domain non-vacuity witness for `liouville_exponential` on
`EuclideanSpace ℝ (Fin 3)` with spatially varying coefficient $a(x) = 1 + \sin^2 \|x\|$. -/
theorem witness_theorem15_R3 :
    let a : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ 1 + (Real.sin ‖x‖) ^ 2
    let u : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 0
    (∀ x, 0 < a x) ∧
      0 < sInf (Set.range a) ∧
      Continuous u ∧
      IsFracInftySolOn Set.univ 1
        (fun x r p ↦ a x * (‖x‖ + 1) ^ (-1 / 2 : ℝ) * ‖p‖ ^ (1 / 2 : ℝ) +
          1 * expNonlinearity 2 r) u ∧
      Tendsto (fun R : ℝ ↦ oscOnBall u R / R) atTop (𝓝 0) ∧
      (∃ c : ℝ, ∀ x, u x = c) := by
  intro a u
  have ha_pos : ∀ x, 0 < a x := fun x ↦ by dsimp only [a]; positivity
  have ha_inf : 0 < sInf (Set.range a) := by
    have h1 : (1 : ℝ) ≤ sInf (Set.range a) := by
      refine le_csInf ⟨a 0, Set.mem_range_self 0⟩ ?_
      rintro _ ⟨x, rfl⟩; dsimp only [a]; nlinarith [sq_nonneg (Real.sin ‖x‖)]
    linarith
  have hu_cont : Continuous u := continuous_const
  have hu_sol : IsFracInftySolOn Set.univ 1
      (fun x r p ↦ a x * (‖x‖ + 1) ^ (-1 / 2 : ℝ) * ‖p‖ ^ (1 / 2 : ℝ) +
        1 * expNonlinearity 2 r) u :=
    isFracInftySolOn_zero_exponential (by norm_num) (by norm_num)
  have hosc : Tendsto (fun R : ℝ ↦ oscOnBall u R / R) atTop (𝓝 0) := tendsto_oscOnBall_zero_div
  exact ⟨ha_pos, ha_inf, hu_cont, hu_sol, hosc,
    liouville_exponential (fun x ↦ (ha_pos x).le) (by norm_num) hu_cont hu_sol hosc⟩

/-- Concrete instantiation of `corollary_16_gaussian_supersolution` on
`EuclideanSpace ℝ (Fin 2)` at $(\beta, m, \lambda, \gamma, \alpha) = (1, 1/2, 1, 2, -1/2)$,
where $a_0 = 2^2 = 4$. -/
theorem witness_corollary16_R2 :
    IsFracInftySupersolOn Set.univ 1
      (fun (x : EuclideanSpace ℝ (Fin 2)) r p ↦
        (4 : ℝ) * (‖x‖ + 1) ^ (-1 / 2 : ℝ) * ‖p‖ ^ (1 / 2 : ℝ) + 1 * expNonlinearity 2 r)
      (gaussianSupersolWitness : EuclideanSpace ℝ (Fin 2) → ℝ) ∧
    Tendsto (fun R : ℝ ↦ oscOnBall (gaussianSupersolWitness : EuclideanSpace ℝ (Fin 2) → ℝ) R / R)
      atTop (𝓝 0) ∧
    ¬ ∃ c : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2), gaussianSupersolWitness x = c := by
  have h := corollary_16_gaussian_supersolution (E := EuclideanSpace ℝ (Fin 2))
    (β := 1) (m := 1 / 2) (lam := 1) (γ := 2) (α := -1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ha₀ : (2 : ℝ) ^ (3 - (1 : ℝ) - (1 / 2 : ℝ) - (-1 / 2 : ℝ)) = 4 := by norm_num
  refine ⟨?_, h.2.2.2.2.1, h.2.2.2.2.2⟩
  simpa only [ha₀] using h.2.2.2.1

/-- Concrete instantiation of `corollary_16_gaussian_supersolution` on
`EuclideanSpace ℝ (Fin 3)` at $(\beta, m, \lambda, \gamma, \alpha) = (1, 1/2, 1, 2, -1/2)$,
where $a_0 = 2^2 = 4$. -/
theorem witness_corollary16_R3 :
    IsFracInftySupersolOn Set.univ 1
      (fun (x : EuclideanSpace ℝ (Fin 3)) r p ↦
        (4 : ℝ) * (‖x‖ + 1) ^ (-1 / 2 : ℝ) * ‖p‖ ^ (1 / 2 : ℝ) + 1 * expNonlinearity 2 r)
      (gaussianSupersolWitness : EuclideanSpace ℝ (Fin 3) → ℝ) ∧
    Tendsto (fun R : ℝ ↦ oscOnBall (gaussianSupersolWitness : EuclideanSpace ℝ (Fin 3) → ℝ) R / R)
      atTop (𝓝 0) ∧
    ¬ ∃ c : ℝ, ∀ x : EuclideanSpace ℝ (Fin 3), gaussianSupersolWitness x = c := by
  have h := corollary_16_gaussian_supersolution (E := EuclideanSpace ℝ (Fin 3))
    (β := 1) (m := 1 / 2) (lam := 1) (γ := 2) (α := -1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ha₀ : (2 : ℝ) ^ (3 - (1 : ℝ) - (1 / 2 : ℝ) - (-1 / 2 : ℝ)) = 4 := by norm_num
  refine ⟨?_, h.2.2.2.2.1, h.2.2.2.2.2⟩
  simpa only [ha₀] using h.2.2.2.1

end NonVacuityWitnesses

end Papers.arxiv_2511_16116
