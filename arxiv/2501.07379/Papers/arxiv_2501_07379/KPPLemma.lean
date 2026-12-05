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

public import Papers.arxiv_2501_07379.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fast-Timescale Logistic Tracking and Boundary-Layer Relaxation

This module establishes the fast-timescale logistic (KPP-type) positivity, reciprocal Bernoulli
Duhamel formulas, uniform two-sided barriers, quantitative `O(ε)` and perturbed tracking bounds,
boundary-layer relaxation estimates, time-derivative bounds, and universal exponential convolution
estimates for `arXiv:2501.07379`. All proofs hold under standard Lean axioms.

## Main results

* `eq_mul_exp_of_hasDerivWithinAt_mul`, `kpp_pos_of_pos_init`, `kpp_perturbed_pos_of_pos_init`,
  `hasDerivWithinAt_inv_kpp`, `inv_kpp_eq_duhamel`, `kpp_mem_Icc_min_max`,
  `kpp_perturbed_mem_Icc_min_max`: automatic positivity, reciprocal Bernoulli differential and
  Duhamel identities, and uniform two-sided barriers for unperturbed and perturbed fast-timescale
  logistic equations.
* `kpp_abs_sub_le_exp_add_sq`, `kpp_abs_sub_le_mul_eps`, `kpp_abs_sub_le_mul_eps_on_Ici`,
  `kpp_perturbed_abs_sub_le`, `kpp_perturbed_abs_sub_le_on_Ici`: quantitative
  exponential-plus-`O(ε ^ 2)` tracking and `O(ε)` error bounds for unperturbed and perturbed
  fast-timescale logistic ODEs.
* `exp_neg_mul_rpow_le`, `perturbed_abs_sub_le_on_Ici_rpow_of_bounded_init`,
  `abs_sub_le_on_Ici_rpow_of_bounded_init`,
  `perturbed_abs_sub_le_on_Ici_rpow_of_bounded_init_global`: initial-layer relaxation on
  `[ε ^ β, T]` and `[ε ^ β, ∞)` (`1 < β < 2`) from arbitrary positive bounded initial mass.
* `kpp_abs_deriv_le`, `kpp_abs_deriv_le_on_Ici`, `integral_const_add_inv_eps_exp_mul_exp_le`:
  two-sided time-derivative bound and universal exponential convolution estimate valid for all
  positive decay rates without resonance case splits.

## Source correspondence

* Fast-timescale logistic tracking lemma and reciprocal Bernoulli proof: `\label{lma:KPPBound}`,
  `\label{eqn:GenKPP}`.
* Initial-layer relaxation for bounded positive initial mass: `\label{as-rho}`, `\label{thm:main}`.
* Perturbed population tracking and exponential convolution estimate:
  `\label{eqn:pop_dymn_app1}`, `\label{thm:IP_main}`.
-/

public section

namespace Papers.arxiv_2501_07379

open MeasureTheory Set

/-! ### 1. Positivity, Reciprocal Bernoulli Identity, and Barriers for Fast Logistic ODEs -/

/-- Exponential representation `y t = y 0 * exp (∫₀ᵗ g)` for right-differentiable solutions of the
homogeneous linear equation `y' = g * y` on `[0, T]`. -/
theorem eq_mul_exp_of_hasDerivWithinAt_mul {T : ℝ} (hT : 0 ≤ T) {y g : ℝ → ℝ}
    (hy : ContinuousOn y (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hderiv : ∀ t ∈ Ico 0 T, HasDerivWithinAt y (g t * y t) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    y t = y 0 * Real.exp (∫ τ in (0 : ℝ)..t, g τ) := by
  have hduh := eq_duhamel_of_hasDerivWithinAt_Ici hT hy hg.neg
    (b := fun _ ↦ (0 : ℝ)) continuousOn_const hderiv
    (fun s _ ↦ by change g s * y s + (-g s) * y s = 0; ring) ht
  simp only [zero_mul, intervalIntegral.integral_zero, add_zero] at hduh
  have hneg : -(∫ τ in (0 : ℝ)..t, -g τ) = ∫ τ in (0 : ℝ)..t, g τ := by
    rw [intervalIntegral.integral_neg, neg_neg]
  simpa [hneg] using hduh

/-- Any solution of the perturbed fast-timescale logistic ODE on `[0, T]` with strictly positive
initial value `0 < y 0` remains strictly positive throughout `[0, T]`. -/
theorem kpp_perturbed_pos_of_pos_init {T ε : ℝ} (hT : 0 ≤ T) {α H err y : ℝ → ℝ}
    (hy0 : 0 < y 0) (hy : ContinuousOn y (Icc 0 T)) (hα : ContinuousOn α (Icc 0 T))
    (hH : ContinuousOn H (Icc 0 T)) (herr : ContinuousOn err (Icc 0 T))
    (hderiv : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt y (α t * (H t - y t + err t) * y t / ε ^ 2) (Ici 0) t) :
    ∀ t ∈ Icc 0 T, 0 < y t := by
  intro t ht
  let g : ℝ → ℝ := fun s ↦ α s * (H s - y s + err s) / ε ^ 2
  have hg : ContinuousOn g (Icc 0 T) :=
    (hα.mul ((hH.sub hy).add herr)).div_const (ε ^ 2)
  have hderiv' : ∀ s ∈ Ico 0 T, HasDerivWithinAt y (g s * y s) (Ici 0) s := fun s hs ↦
    (hderiv s hs).congr_deriv (by dsimp [g]; ring)
  rw [eq_mul_exp_of_hasDerivWithinAt_mul hT hy hg hderiv' ht]
  exact mul_pos hy0 (Real.exp_pos _)

/-- Any solution of the fast-timescale logistic ODE on `[0, T]` with `0 < y 0` remains strictly
positive throughout `[0, T]`. -/
theorem kpp_pos_of_pos_init {T ε : ℝ} (hT : 0 ≤ T) {α H y : ℝ → ℝ}
    (hy0 : 0 < y 0) (hy : ContinuousOn y (Icc 0 T)) (hα : ContinuousOn α (Icc 0 T))
    (hH : ContinuousOn H (Icc 0 T))
    (hderiv : ∀ t ∈ Ico 0 T, HasDerivWithinAt y (α t * (H t - y t) * y t / ε ^ 2) (Ici 0) t) :
    ∀ t ∈ Icc 0 T, 0 < y t :=
  kpp_perturbed_pos_of_pos_init (ε := ε) (err := fun _ ↦ (0 : ℝ))
    hT hy0 hy hα hH continuousOn_const (fun t ht ↦ by simpa only [add_zero] using hderiv t ht)

/-- Reciprocal Bernoulli differential equation satisfied by `J(t) = (y(t))⁻¹` for a positive
solution of the fast-timescale logistic equation. -/
theorem hasDerivWithinAt_inv_kpp {T ε : ℝ} {α H y : ℝ → ℝ}
    (hy_pos : ∀ t ∈ Icc 0 T, 0 < y t)
    (hderiv : ∀ t ∈ Ico 0 T, HasDerivWithinAt y (α t * (H t - y t) * y t / ε ^ 2) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun s ↦ (y s)⁻¹) ((α t - α t * H t * (y t)⁻¹) / ε ^ 2) (Ici 0) t := by
  have hyt : y t ≠ 0 := (hy_pos t ⟨ht.1, ht.2.le⟩).ne'
  refine ((hderiv t ht).inv hyt).congr_deriv ?_
  field_simp [hyt]
  ring

/-- Exact Duhamel representation formula for `J(t) = (y(t))⁻¹` solving the reciprocal Bernoulli
equation on `[0, T]`. -/
theorem inv_kpp_eq_duhamel {T ε : ℝ} (hT : 0 ≤ T) {α H y : ℝ → ℝ}
    (hy0 : 0 < y 0) (hy : ContinuousOn y (Icc 0 T)) (hα : ContinuousOn α (Icc 0 T))
    (hH : ContinuousOn H (Icc 0 T))
    (hderiv : ∀ t ∈ Ico 0 T, HasDerivWithinAt y (α t * (H t - y t) * y t / ε ^ 2) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (y t)⁻¹ =
      (y 0)⁻¹ * Real.exp (-(∫ τ in (0 : ℝ)..t, α τ * H τ) / ε ^ 2) +
        (ε ^ 2)⁻¹ * ∫ s in (0 : ℝ)..t,
          α s * Real.exp (-(∫ τ in s..t, α τ * H τ) / ε ^ 2) := by
  have hy_pos : ∀ s ∈ Icc 0 T, 0 < y s := kpp_pos_of_pos_init hT hy0 hy hα hH hderiv
  have hJ_cont : ContinuousOn (fun s ↦ (y s)⁻¹) (Icc 0 T) :=
    hy.inv₀ fun s hs ↦ (hy_pos s hs).ne'
  have ha_cont : ContinuousOn (fun s ↦ α s * H s / ε ^ 2) (Icc 0 T) :=
    (hα.mul hH).div_const (ε ^ 2)
  have hb_cont : ContinuousOn (fun s ↦ α s / ε ^ 2) (Icc 0 T) :=
    hα.div_const (ε ^ 2)
  have hduh := eq_duhamel_of_hasDerivWithinAt_Ici hT hJ_cont ha_cont hb_cont
    (fun s hs ↦ hasDerivWithinAt_inv_kpp hy_pos hderiv hs) (fun _ _ ↦ by ring) ht
  rw [hduh, intervalIntegral.integral_div, neg_div]
  congr 1
  simp_rw [div_eq_inv_mul (α _), mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [intervalIntegral.integral_div, neg_div]

/-- Uniform two-sided barrier `min (y 0) H_L ≤ y t ≤ max (y 0) H_U` on `[0, T]` for any positive
solution of the fast-timescale logistic ODE with nonnegative rate `α` and target `H ∈ [H_L, H_U]`.
-/
theorem kpp_mem_Icc_min_max {T ε H_L H_U : ℝ} (hT : 0 ≤ T) {α H y : ℝ → ℝ}
    (hHL_pos : 0 < H_L) (hy0 : 0 < y 0)
    (hy : ContinuousOn y (Icc 0 T)) (hα : ContinuousOn α (Icc 0 T))
    (hH : ContinuousOn H (Icc 0 T))
    (hα_nn : ∀ t ∈ Icc 0 T, 0 ≤ α t)
    (hH_bounds : ∀ t ∈ Icc 0 T, H_L ≤ H t ∧ H t ≤ H_U)
    (hderiv : ∀ t ∈ Ico 0 T, HasDerivWithinAt y (α t * (H t - y t) * y t / ε ^ 2) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    min (y 0) H_L ≤ y t ∧ y t ≤ max (y 0) H_U := by
  have hy_pos : ∀ s ∈ Icc 0 T, 0 < y s := kpp_pos_of_pos_init hT hy0 hy hα hH hderiv
  have hJ_cont : ContinuousOn (fun s ↦ (y s)⁻¹) (Icc 0 T) :=
    hy.inv₀ fun s hs ↦ (hy_pos s hs).ne'
  have ha_cont : ContinuousOn (fun s ↦ α s * H s / ε ^ 2) (Icc 0 T) :=
    (hα.mul hH).div_const (ε ^ 2)
  let m := min (y 0) H_L
  have hm_pos : 0 < m := lt_min hy0 hHL_pos
  let M := max (y 0) H_U
  have hM_pos : 0 < M := lt_of_lt_of_le hy0 (le_max_left _ _)
  constructor
  · have hu_cont : ContinuousOn (fun s ↦ (y s)⁻¹ - m⁻¹) (Icc 0 T) :=
      hJ_cont.sub continuousOn_const
    have hduh := le_duhamel_of_hasDerivWithinAt_Ici hT hu_cont ha_cont
      (b := fun _ ↦ (0 : ℝ)) continuousOn_const
      (fun s hs ↦ (hasDerivWithinAt_inv_kpp hy_pos hderiv hs).sub_const m⁻¹)
      (fun s hs ↦ by
        have hsIcc : s ∈ Icc 0 T := ⟨hs.1, hs.2.le⟩
        have h1 : 1 - H s * m⁻¹ ≤ 0 := by
          have : 1 ≤ H s * m⁻¹ := by
            rw [← div_eq_mul_inv, one_le_div hm_pos]
            exact (min_le_right (y 0) H_L).trans (hH_bounds s hsIcc).1
          linarith
        have hrew : (α s - α s * H s * (y s)⁻¹) / ε ^ 2 +
            (α s * H s / ε ^ 2) * ((y s)⁻¹ - m⁻¹) = (α s / ε ^ 2) * (1 - H s * m⁻¹) := by ring
        rw [hrew]
        exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hα_nn s hsIcc) (sq_nonneg ε)) h1) ht
    simp only [zero_mul, intervalIntegral.integral_zero, add_zero] at hduh
    have hu0 : (y 0)⁻¹ - m⁻¹ ≤ 0 := sub_nonpos.mpr (inv_anti₀ hm_pos (min_le_left (y 0) H_L))
    have hut : (y t)⁻¹ - m⁻¹ ≤ 0 :=
      hduh.trans (mul_nonpos_of_nonpos_of_nonneg hu0 (Real.exp_pos _).le)
    exact (inv_le_inv₀ (hy_pos t ht) hm_pos).mp (sub_nonpos.mp hut)
  · have hv_cont : ContinuousOn (fun s ↦ M⁻¹ - (y s)⁻¹) (Icc 0 T) :=
      continuousOn_const.sub hJ_cont
    have hduh := le_duhamel_of_hasDerivWithinAt_Ici hT hv_cont ha_cont
      (b := fun _ ↦ (0 : ℝ)) continuousOn_const
      (fun s hs ↦ (hasDerivWithinAt_inv_kpp hy_pos hderiv hs).const_sub M⁻¹)
      (fun s hs ↦ by
        have hsIcc : s ∈ Icc 0 T := ⟨hs.1, hs.2.le⟩
        have h1 : H s * M⁻¹ - 1 ≤ 0 := by
          have : H s * M⁻¹ ≤ 1 := by
            rw [← div_eq_mul_inv, div_le_one hM_pos]
            exact (hH_bounds s hsIcc).2.trans (le_max_right (y 0) H_U)
          linarith
        have hrew : -((α s - α s * H s * (y s)⁻¹) / ε ^ 2) +
            (α s * H s / ε ^ 2) * (M⁻¹ - (y s)⁻¹) = (α s / ε ^ 2) * (H s * M⁻¹ - 1) := by ring
        rw [hrew]
        exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hα_nn s hsIcc) (sq_nonneg ε)) h1) ht
    simp only [zero_mul, intervalIntegral.integral_zero, add_zero] at hduh
    have hv0 : M⁻¹ - (y 0)⁻¹ ≤ 0 := sub_nonpos.mpr (inv_anti₀ hy0 (le_max_left (y 0) H_U))
    have hvt : M⁻¹ - (y t)⁻¹ ≤ 0 :=
      hduh.trans (mul_nonpos_of_nonpos_of_nonneg hv0 (Real.exp_pos _).le)
    exact (inv_le_inv₀ hM_pos (hy_pos t ht)).mp (sub_nonpos.mp hvt)

/-- Uniform two-sided barrier for the perturbed fast-timescale logistic ODE when `|err t| ≤ E₀`
and `E₀ < H_L`. -/
theorem kpp_perturbed_mem_Icc_min_max {T ε H_L H_U E₀ : ℝ} (hT : 0 ≤ T) {α H err y : ℝ → ℝ}
    (hHL_sub : 0 < H_L - E₀) (hy0 : 0 < y 0)
    (hy : ContinuousOn y (Icc 0 T)) (hα : ContinuousOn α (Icc 0 T))
    (hH : ContinuousOn H (Icc 0 T)) (herr : ContinuousOn err (Icc 0 T))
    (hα_nn : ∀ t ∈ Icc 0 T, 0 ≤ α t)
    (hH_bounds : ∀ t ∈ Icc 0 T, H_L ≤ H t ∧ H t ≤ H_U)
    (herr_ub : ∀ t ∈ Icc 0 T, |err t| ≤ E₀)
    (hderiv : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt y (α t * (H t - y t + err t) * y t / ε ^ 2) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    min (y 0) (H_L - E₀) ≤ y t ∧ y t ≤ max (y 0) (H_U + E₀) := by
  refine kpp_mem_Icc_min_max (ε := ε) (H := fun s ↦ H s + err s) hT hHL_sub hy0 hy hα
    (hH.add herr) hα_nn (fun s hs ↦ ?_) (fun s hs ↦ (hderiv s hs).congr_deriv (by ring)) ht
  have hHs := hH_bounds s hs
  have hEs := abs_le.mp (herr_ub s hs)
  exact ⟨by linarith, by linarith⟩

/-! ### 2. Quantitative `O(ε)` and Perturbed Tracking Bounds -/

/-- Exact exponential integral identity
`∫ s in 0..t, r s * exp (-∫ τ in s..t, r τ) = 1 - exp (-∫ τ in 0..t, r τ)`. -/
private theorem intervalIntegral_mul_exp_neg_integral {T : ℝ} (hT : 0 ≤ T) {r : ℝ → ℝ}
    (hr : ContinuousOn r (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ s in (0 : ℝ)..t, r s * Real.exp (-∫ τ in s..t, r τ)) =
      1 - Real.exp (-∫ τ in (0 : ℝ)..t, r τ) := by
  let clamp : ℝ → ℝ := fun x ↦ max 0 (min T x)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ x, clamp x ∈ Icc 0 T := fun x ↦
    ⟨le_max_left 0 _, max_le hT (min_le_left T x)⟩
  have hclamp_eq : ∀ x ∈ Icc 0 T, clamp x = x := fun x hx ↦
    (max_eq_right (by simpa [min_eq_right hx.2] using hx.1)).trans (min_eq_right hx.2)
  let rExt : ℝ → ℝ := fun x ↦ r (clamp x)
  have hrExt_cont : Continuous rExt := hr.comp_continuous hclamp_cont hclamp_mem
  let R : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, rExt τ
  have hR_deriv : ∀ s, HasDerivAt R (rExt s) s := fun s ↦
    (hrExt_cont.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hR_cont : Continuous R :=
    continuous_iff_continuousAt.mpr fun s ↦ (hR_deriv s).continuousAt
  have hR_eq : ∀ s ∈ Icc 0 T, R s = ∫ τ in (0 : ℝ)..s, r τ := fun s hs ↦
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [uIcc_of_le hs.1] at hτ
      exact congrArg r (hclamp_eq τ ⟨hτ.1, hτ.2.trans hs.2⟩)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := t) (f := fun s ↦ Real.exp (R s - R t))
    (f' := fun s ↦ rExt s * Real.exp (R s - R t))
    (fun s _ ↦ ((Real.hasDerivAt_exp _).comp s ((hR_deriv s).sub_const (R t))).congr_deriv
      (by ring))
    ((hrExt_cont.mul (Real.continuous_exp.comp (hR_cont.sub continuous_const))).intervalIntegrable
      0 t)
  have hcongr : (∫ s in (0 : ℝ)..t, r s * Real.exp (-∫ τ in s..t, r τ)) =
      ∫ s in (0 : ℝ)..t, rExt s * Real.exp (R s - R t) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hadj : (∫ τ in (0 : ℝ)..s, r τ) + (∫ τ in s..t, r τ) = ∫ τ in (0 : ℝ)..t, r τ :=
      intervalIntegral.integral_add_adjacent_intervals
        ((hr.mono (Icc_subset_Icc_right hsT.2)).intervalIntegrable_of_Icc hs.1)
        ((hr.mono (Icc_subset_Icc hs.1 ht.2)).intervalIntegrable_of_Icc hs.2)
    dsimp [rExt]
    rw [hclamp_eq s hsT, hR_eq s hsT, hR_eq t ht]
    congr 2
    linarith
  have hR0 : R 0 = 0 := by simp [R]
  rw [hcongr, hftc, hR_eq t ht, hR0, sub_self, Real.exp_zero, zero_sub]

/-- Variable-rate Duhamel quadratic-energy estimate for `E = y - H` under a uniform lower bound
`y_min ≤ y t`, parameterized by a decay-splitting weight `θ ∈ (0, 2)`. -/
private theorem abs_sub_le_of_lower_bound_param {T ε α_L y_min C_H E₀ θ : ℝ}
    (hT : 0 ≤ T) (hε : 0 < ε) (hαL : 0 < α_L) (hy_min : 0 < y_min)
    (hCH : 0 ≤ C_H) (hE₀ : 0 ≤ E₀) (hθ0 : 0 < θ) (hθ2 : θ < 2)
    {α H H' err y : ℝ → ℝ}
    (hy : ContinuousOn y (Icc 0 T)) (hα : ContinuousOn α (Icc 0 T))
    (hH : ContinuousOn H (Icc 0 T))
    (hα_lb : ∀ t ∈ Icc 0 T, α_L ≤ α t)
    (hy_lb : ∀ t ∈ Icc 0 T, y_min ≤ y t)
    (herr_ub : ∀ t ∈ Icc 0 T, |err t| ≤ E₀)
    (hH_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt H (H' t) (Ici 0) t)
    (hH'_ub : ∀ t ∈ Icc 0 T, |H' t| ≤ C_H)
    (hy_deriv : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt y (α t * (H t - y t + err t) * y t / ε ^ 2) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    |y t - H t| ≤
      |y 0 - H 0| * Real.exp (-(θ * α_L * y_min / (2 * ε ^ 2)) * t) +
        Real.sqrt (2 / (θ * (2 - θ))) * E₀ +
        Real.sqrt (2 / (θ * (2 - θ))) * (C_H / (α_L * y_min)) * ε ^ 2 := by
  let E : ℝ → ℝ := fun s ↦ y s - H s
  let u : ℝ → ℝ := fun s ↦ (E s) ^ 2
  let r : ℝ → ℝ := fun s ↦ α s * y s / ε ^ 2
  let c : ℝ := α_L * y_min / ε ^ 2
  have hc_pos : 0 < c := div_pos (mul_pos hαL hy_min) (sq_pos_of_pos hε)
  have h2mθ : 0 < 2 - θ := by linarith
  let w : ℝ := 2 / (θ * (2 - θ))
  have hw_pos : 0 < w := div_pos two_pos (mul_pos hθ0 h2mθ)
  let K : ℝ := w * (E₀ ^ 2 + (C_H / (α_L * y_min) * ε ^ 2) ^ 2)
  have hK_nn : 0 ≤ K := by positivity
  have hr_cont : ContinuousOn r (Icc 0 T) := (hα.mul hy).div_const (ε ^ 2)
  have hr_ge : ∀ s ∈ Icc 0 T, c ≤ r s := fun s hs ↦
    div_le_div_of_nonneg_right (mul_le_mul (hα_lb s hs) (hy_lb s hs) hy_min.le
      (lt_of_lt_of_le hαL (hα_lb s hs)).le) (sq_nonneg ε)
  let u' : ℝ → ℝ := fun s ↦ 2 * E s * (r s * (-E s + err s) - H' s)
  have hu_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt u (u' s) (Ici 0) s := fun s hs ↦ by
    have hEs : HasDerivWithinAt E (r s * (-E s + err s) - H' s) (Ici 0) s :=
      ((hy_deriv s hs).sub (hH_deriv s hs)).congr_deriv (by dsimp [E, r]; ring)
    exact (hEs.pow 2).congr_deriv (by dsimp [u']; ring)
  have hu_ineq : ∀ s ∈ Ico 0 T, u' s + (θ * r s) * u s ≤ K * (θ * r s) := by
    intro s hs
    have hsIcc : s ∈ Icc 0 T := ⟨hs.1, hs.2.le⟩
    have hcs : c ≤ r s := hr_ge s hsIcc
    have hrs : 0 < r s := lt_of_lt_of_le hc_pos hcs
    have h1 : 2 * r s * E s * err s ≤
        ((2 - θ) / 2) * r s * (E s) ^ 2 + (2 / (2 - θ)) * r s * E₀ ^ 2 := by
      have hsq : 0 ≤ r s * (((2 - θ) * E s - 2 * err s) ^ 2 / (2 * (2 - θ))) := by positivity
      have hexp : r s * (((2 - θ) * E s - 2 * err s) ^ 2 / (2 * (2 - θ))) =
          ((2 - θ) / 2) * r s * (E s) ^ 2 - 2 * r s * E s * err s +
            (2 / (2 - θ)) * r s * (err s) ^ 2 := by field_simp [h2mθ.ne']; ring
      have herr2 : (err s) ^ 2 ≤ E₀ ^ 2 := by
        rw [← sq_abs (err s)]
        exact sq_le_sq' (by linarith [abs_nonneg (err s), herr_ub s hsIcc]) (herr_ub s hsIcc)
      have hmul : (2 / (2 - θ)) * r s * (err s) ^ 2 ≤ (2 / (2 - θ)) * r s * E₀ ^ 2 :=
        mul_le_mul_of_nonneg_left herr2 (by positivity)
      linarith
    have h2 : -2 * E s * H' s ≤
        ((2 - θ) / 2) * r s * (E s) ^ 2 + (2 / (2 - θ)) * C_H ^ 2 / r s := by
      have hsq : 0 ≤ ((2 - θ) * r s * E s + 2 * H' s) ^ 2 / (2 * (2 - θ) * r s) := by positivity
      have hexp : ((2 - θ) * r s * E s + 2 * H' s) ^ 2 / (2 * (2 - θ) * r s) =
          ((2 - θ) / 2) * r s * (E s) ^ 2 + 2 * E s * H' s +
            (2 / (2 - θ)) * (H' s) ^ 2 / r s := by field_simp [h2mθ.ne', hrs.ne']; ring
      have hH2 : (H' s) ^ 2 ≤ C_H ^ 2 := by
        rw [← sq_abs (H' s)]
        exact sq_le_sq' (by linarith [abs_nonneg (H' s), hH'_ub s hsIcc]) (hH'_ub s hsIcc)
      have hmul : (2 / (2 - θ)) * (H' s) ^ 2 / r s ≤ (2 / (2 - θ)) * C_H ^ 2 / r s :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hH2 (by positivity)) hrs.le
      linarith
    have h3 : (2 / (2 - θ)) * C_H ^ 2 / r s ≤
        (2 / (2 - θ)) * r s * (C_H / (α_L * y_min) * ε ^ 2) ^ 2 := by
      have hinv : C_H / c = C_H / (α_L * y_min) * ε ^ 2 := by
        dsimp [c]; field_simp [hαL.ne', hy_min.ne', hε.ne']
      rw [← hinv, div_le_iff₀ hrs]
      have hcr : c ^ 2 ≤ (r s) ^ 2 := sq_le_sq' (by linarith) hcs
      have hrew : (2 / (2 - θ)) * r s * (C_H / c) ^ 2 * r s =
          (2 / (2 - θ)) * C_H ^ 2 * ((r s) ^ 2 / c ^ 2) := by field_simp [hc_pos.ne', h2mθ.ne']
      rw [hrew]
      exact le_mul_of_one_le_right (by positivity) ((one_le_div (sq_pos_of_pos hc_pos)).mpr hcr)
    have hKθ : K * (θ * r s) =
        (2 / (2 - θ)) * r s * E₀ ^ 2 +
          (2 / (2 - θ)) * r s * (C_H / (α_L * y_min) * ε ^ 2) ^ 2 := by
      dsimp [K, w]; field_simp [hθ0.ne', h2mθ.ne']
    have hexpand : u' s + (θ * r s) * u s =
        -(2 - θ) * r s * (E s) ^ 2 + 2 * r s * E s * err s + (-2 * E s * H' s) := by
      dsimp [u', u]; ring
    rw [hexpand, hKθ]
    linarith
  have hduh := le_duhamel_of_hasDerivWithinAt_Ici hT ((hy.sub hH).pow 2) (hr_cont.const_mul θ)
    ((hr_cont.const_mul θ).const_mul K) hu_deriv hu_ineq ht
  have hconv : (∫ s in (0 : ℝ)..t,
      K * (θ * r s) * Real.exp (-∫ τ in s..t, θ * r τ)) =
        K * (1 - Real.exp (-∫ τ in (0 : ℝ)..t, θ * r τ)) := by
    simp_rw [mul_assoc K (θ * r _)]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral_mul_exp_neg_integral hT (hr_cont.const_mul θ) ht]
  have hint_ge : (θ * c) * t ≤ ∫ τ in (0 : ℝ)..t, θ * r τ := by
    have h1 := intervalIntegral.integral_mono_on ht.1
      (continuousOn_const.intervalIntegrable_of_Icc (μ := volume) ht.1)
      (((hr_cont.const_mul θ).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
      (fun s hs ↦ mul_le_mul_of_nonneg_left (hr_ge s ⟨hs.1, hs.2.trans ht.2⟩) hθ0.le)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at h1
    exact h1
  have hu_bound : (E t) ^ 2 ≤ (E 0) ^ 2 * Real.exp (-(θ * c * t)) + K := by
    rw [hconv] at hduh
    have h1 : (E 0) ^ 2 * Real.exp (-∫ τ in (0 : ℝ)..t, θ * r τ) ≤
        (E 0) ^ 2 * Real.exp (-(θ * c * t)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hint_ge)) (sq_nonneg _)
    have h2 : K * (1 - Real.exp (-∫ τ in (0 : ℝ)..t, θ * r τ)) ≤ K := by
      nlinarith [Real.exp_pos (-∫ τ in (0 : ℝ)..t, θ * r τ)]
    dsimp [u] at hduh
    linarith
  have hsqrt : |E t| ≤
      |E 0| * Real.exp (-(θ * c / 2) * t) + Real.sqrt w * E₀ +
        Real.sqrt w * (C_H / (α_L * y_min)) * ε ^ 2 := by
    rw [← Real.sqrt_sq_eq_abs (E t)]
    refine (Real.sqrt_le_sqrt hu_bound).trans (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    have hexp_sq : (Real.exp (-(θ * c / 2) * t)) ^ 2 = Real.exp (-(θ * c * t)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hA : (|E 0| * Real.exp (-(θ * c / 2) * t)) ^ 2 =
        (E 0) ^ 2 * Real.exp (-(θ * c * t)) := by rw [mul_pow, sq_abs, hexp_sq]
    have hB : (Real.sqrt w * E₀) ^ 2 = w * E₀ ^ 2 := by rw [mul_pow, Real.sq_sqrt hw_pos.le]
    have hC : (Real.sqrt w * (C_H / (α_L * y_min)) * ε ^ 2) ^ 2 =
        w * (C_H / (α_L * y_min) * ε ^ 2) ^ 2 := by
      rw [show Real.sqrt w * (C_H / (α_L * y_min)) * ε ^ 2 =
        Real.sqrt w * (C_H / (α_L * y_min) * ε ^ 2) by ring, mul_pow, Real.sq_sqrt hw_pos.le]
    dsimp [K]
    nlinarith [abs_nonneg (E 0), Real.exp_pos (-(θ * c / 2) * t), Real.sqrt_nonneg w,
      mul_nonneg (abs_nonneg (E 0)) (Real.exp_pos (-(θ * c / 2) * t)).le,
      mul_nonneg (Real.sqrt_nonneg w) hE₀,
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg w) (div_nonneg hCH (mul_pos hαL hy_min).le))
        (sq_nonneg ε)]
  rwa [show -(θ * c / 2) * t = -(θ * α_L * y_min / (2 * ε ^ 2)) * t by dsimp [c]; ring] at hsqrt

/-- Quantitative exponential-plus-`O(ε ^ 2)` tracking bound for the fast-timescale logistic ODE.
Under `C_init * ε ≤ H_L / 4`, we have `y t ≥ 3 * H_L / 4` on `[0, T]` and exact decay rate
`α_L * H_L / (2 * ε ^ 2)`. -/
theorem kpp_abs_sub_le_exp_add_sq {T ε α_L H_L H_U C_H C_init : ℝ}
    (hT : 0 ≤ T) (hε : 0 < ε) (hαL : 0 < α_L) (hHL : 0 < H_L) (hCH : 0 ≤ C_H)
    (hsmall : C_init * ε ≤ H_L / 4)
    {α H H' y : ℝ → ℝ}
    (hy : ContinuousOn y (Icc 0 T)) (hα : ContinuousOn α (Icc 0 T))
    (hH : ContinuousOn H (Icc 0 T))
    (hα_lb : ∀ t ∈ Icc 0 T, α_L ≤ α t)
    (hH_bounds : ∀ t ∈ Icc 0 T, H_L ≤ H t ∧ H t ≤ H_U)
    (hH_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt H (H' t) (Ici 0) t)
    (hH'_ub : ∀ t ∈ Icc 0 T, |H' t| ≤ C_H)
    (hinit : |y 0 - H 0| ≤ C_init * ε)
    (hy_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt y (α t * (H t - y t) * y t / ε ^ 2) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    |y t - H t| ≤
      |y 0 - H 0| * Real.exp (-(α_L * H_L / (2 * ε ^ 2)) * t) +
        (2 * C_H / (α_L * H_L)) * ε ^ 2 := by
  have hH0 : H_L ≤ H 0 := (hH_bounds 0 ⟨le_rfl, hT⟩).1
  have hy0_ge : 3 * H_L / 4 ≤ y 0 := by linarith [(abs_sub_le_iff.mp hinit).2]
  have hbar : ∀ s ∈ Icc 0 T, 3 * H_L / 4 ≤ y s := fun s hs ↦
    (le_min hy0_ge (by linarith)).trans (kpp_mem_Icc_min_max hT hHL (by linarith) hy hα hH
      (fun τ hτ ↦ hαL.le.trans (hα_lb τ hτ)) hH_bounds hy_deriv hs).1
  have hraw := abs_sub_le_of_lower_bound_param (θ := (4 : ℝ) / 3) (y_min := 3 * H_L / 4)
    (err := fun _ ↦ (0 : ℝ)) hT hε hαL (by linarith) hCH le_rfl (by norm_num) (by norm_num)
    hy hα hH hα_lb hbar (fun _ _ ↦ by simp) hH_deriv hH'_ub
    (fun s hs ↦ by simpa only [add_zero] using hy_deriv s hs) ht
  have hexp_eq : -((4 : ℝ) / 3 * α_L * (3 * H_L / 4) / (2 * ε ^ 2)) * t =
      -(α_L * H_L / (2 * ε ^ 2)) * t := by ring
  have hsqrt_eq : Real.sqrt (2 / ((4 : ℝ) / 3 * (2 - 4 / 3))) = 3 / 2 := by
    rw [show (2 : ℝ) / ((4 : ℝ) / 3 * (2 - 4 / 3)) = (3 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hexp_eq, hsqrt_eq, mul_zero, add_zero] at hraw
  refine hraw.trans_eq ?_
  field_simp [hαL.ne', hHL.ne']
  ring

/-- Uniform `O(ε)` tracking bound for the fast-timescale logistic ODE on `[0, T]` when `0 < ε ≤ 1`
and `C_init * ε ≤ H_L / 4`. -/
theorem kpp_abs_sub_le_mul_eps {T ε α_L H_L H_U C_H C_init : ℝ}
    (hT : 0 ≤ T) (hε : 0 < ε) (hε1 : ε ≤ 1) (hαL : 0 < α_L) (hHL : 0 < H_L) (hCH : 0 ≤ C_H)
    (hsmall : C_init * ε ≤ H_L / 4)
    {α H H' y : ℝ → ℝ}
    (hy : ContinuousOn y (Icc 0 T)) (hα : ContinuousOn α (Icc 0 T))
    (hH : ContinuousOn H (Icc 0 T))
    (hα_lb : ∀ t ∈ Icc 0 T, α_L ≤ α t)
    (hH_bounds : ∀ t ∈ Icc 0 T, H_L ≤ H t ∧ H t ≤ H_U)
    (hH_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt H (H' t) (Ici 0) t)
    (hH'_ub : ∀ t ∈ Icc 0 T, |H' t| ≤ C_H)
    (hinit : |y 0 - H 0| ≤ C_init * ε)
    (hy_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt y (α t * (H t - y t) * y t / ε ^ 2) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    |y t - H t| ≤ (C_init + 2 * C_H / (α_L * H_L)) * ε := by
  have h1 := kpp_abs_sub_le_exp_add_sq hT hε hαL hHL hCH hsmall
    hy hα hH hα_lb hH_bounds hH_deriv hH'_ub hinit hy_deriv ht
  have hexp_le : Real.exp (-(α_L * H_L / (2 * ε ^ 2)) * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) ht.1)
  have hterm1 : |y 0 - H 0| * Real.exp (-(α_L * H_L / (2 * ε ^ 2)) * t) ≤ C_init * ε :=
    (mul_le_of_le_one_right (abs_nonneg _) hexp_le).trans hinit
  have hterm2 : (2 * C_H / (α_L * H_L)) * ε ^ 2 ≤ (2 * C_H / (α_L * H_L)) * ε :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  linarith

/-- Global `[0, ∞)` uniform `O(ε)` tracking bound for the fast-timescale logistic ODE. -/
theorem kpp_abs_sub_le_mul_eps_on_Ici {ε α_L H_L H_U C_H C_init : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hαL : 0 < α_L) (hHL : 0 < H_L) (hCH : 0 ≤ C_H)
    (hsmall : C_init * ε ≤ H_L / 4)
    {α H H' y : ℝ → ℝ}
    (hy : ContinuousOn y (Ici 0)) (hα : ContinuousOn α (Ici 0))
    (hH : ContinuousOn H (Ici 0))
    (hα_lb : ∀ t ≥ 0, α_L ≤ α t)
    (hH_bounds : ∀ t ≥ 0, H_L ≤ H t ∧ H t ≤ H_U)
    (hH_deriv : ∀ t ≥ 0, HasDerivWithinAt H (H' t) (Ici 0) t)
    (hH'_ub : ∀ t ≥ 0, |H' t| ≤ C_H)
    (hinit : |y 0 - H 0| ≤ C_init * ε)
    (hy_deriv : ∀ t ≥ 0, HasDerivWithinAt y (α t * (H t - y t) * y t / ε ^ 2) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    |y t - H t| ≤ (C_init + 2 * C_H / (α_L * H_L)) * ε :=
  kpp_abs_sub_le_mul_eps ht hε hε1 hαL hHL hCH hsmall
    (hy.mono Icc_subset_Ici_self) (hα.mono Icc_subset_Ici_self) (hH.mono Icc_subset_Ici_self)
    (fun s hs ↦ hα_lb s hs.1) (fun s hs ↦ hH_bounds s hs.1)
    (fun s hs ↦ hH_deriv s hs.1) (fun s hs ↦ hH'_ub s hs.1) hinit
    (fun s hs ↦ hy_deriv s hs.1) ⟨ht, le_rfl⟩

/-- Perturbed fast-timescale logistic tracking bound: when `|err t| ≤ E₀ ≤ H_L / 4` and
`|y 0 - H 0| ≤ C_init * ε ≤ H_L / 4`, we have `y t ≥ H_L / 2` and exponential-plus-perturbation
tracking with decay rate `α_L * H_L / (4 * ε ^ 2)`. -/
theorem kpp_perturbed_abs_sub_le {T ε α_L H_L H_U C_H C_init E₀ : ℝ}
    (hT : 0 ≤ T) (hε : 0 < ε) (hαL : 0 < α_L) (hHL : 0 < H_L) (hCH : 0 ≤ C_H) (hE₀ : 0 ≤ E₀)
    (hE₀_small : E₀ ≤ H_L / 4) (hinit_small : C_init * ε ≤ H_L / 4)
    {α H H' err y : ℝ → ℝ}
    (hy : ContinuousOn y (Icc 0 T)) (hα : ContinuousOn α (Icc 0 T))
    (hH : ContinuousOn H (Icc 0 T)) (herr : ContinuousOn err (Icc 0 T))
    (hα_lb : ∀ t ∈ Icc 0 T, α_L ≤ α t)
    (hH_bounds : ∀ t ∈ Icc 0 T, H_L ≤ H t ∧ H t ≤ H_U)
    (herr_ub : ∀ t ∈ Icc 0 T, |err t| ≤ E₀)
    (hH_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt H (H' t) (Ici 0) t)
    (hH'_ub : ∀ t ∈ Icc 0 T, |H' t| ≤ C_H)
    (hinit : |y 0 - H 0| ≤ C_init * ε)
    (hy_deriv : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt y (α t * (H t - y t + err t) * y t / ε ^ 2) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    |y t - H t| ≤
      |y 0 - H 0| * Real.exp (-(α_L * H_L / (4 * ε ^ 2)) * t) +
        Real.sqrt 2 * E₀ + (2 * Real.sqrt 2 * C_H / (α_L * H_L)) * ε ^ 2 := by
  have hH0 : H_L ≤ H 0 := (hH_bounds 0 ⟨le_rfl, hT⟩).1
  have hy0_ge : 3 * H_L / 4 ≤ y 0 := by linarith [(abs_sub_le_iff.mp hinit).2]
  have hbar : ∀ s ∈ Icc 0 T, H_L / 2 ≤ y s := fun s hs ↦
    (le_min (by linarith) (by linarith)).trans
      (kpp_perturbed_mem_Icc_min_max hT (by linarith) (by linarith) hy hα hH herr
        (fun τ hτ ↦ hαL.le.trans (hα_lb τ hτ)) hH_bounds herr_ub hy_deriv hs).1
  have hraw := abs_sub_le_of_lower_bound_param (θ := 1) (y_min := H_L / 2)
    hT hε hαL (by linarith) hCH hE₀ zero_lt_one one_lt_two
    hy hα hH hα_lb hbar herr_ub hH_deriv hH'_ub hy_deriv ht
  have hexp_eq : -(1 * α_L * (H_L / 2) / (2 * ε ^ 2)) * t = -(α_L * H_L / (4 * ε ^ 2)) * t := by
    ring
  have hsqrt_eq : Real.sqrt (2 / (1 * (2 - 1))) = Real.sqrt 2 := by norm_num
  rw [hexp_eq, hsqrt_eq] at hraw
  refine hraw.trans_eq ?_
  field_simp [hαL.ne', hHL.ne']

/-- Global `[0, ∞)` version of the perturbed fast-timescale logistic tracking bound. -/
theorem kpp_perturbed_abs_sub_le_on_Ici {ε α_L H_L H_U C_H C_init E₀ : ℝ}
    (hε : 0 < ε) (hαL : 0 < α_L) (hHL : 0 < H_L) (hCH : 0 ≤ C_H) (hE₀ : 0 ≤ E₀)
    (hE₀_small : E₀ ≤ H_L / 4) (hinit_small : C_init * ε ≤ H_L / 4)
    {α H H' err y : ℝ → ℝ}
    (hy : ContinuousOn y (Ici 0)) (hα : ContinuousOn α (Ici 0))
    (hH : ContinuousOn H (Ici 0)) (herr : ContinuousOn err (Ici 0))
    (hα_lb : ∀ t ≥ 0, α_L ≤ α t)
    (hH_bounds : ∀ t ≥ 0, H_L ≤ H t ∧ H t ≤ H_U)
    (herr_ub : ∀ t ≥ 0, |err t| ≤ E₀)
    (hH_deriv : ∀ t ≥ 0, HasDerivWithinAt H (H' t) (Ici 0) t)
    (hH'_ub : ∀ t ≥ 0, |H' t| ≤ C_H)
    (hinit : |y 0 - H 0| ≤ C_init * ε)
    (hy_deriv : ∀ t ≥ 0,
      HasDerivWithinAt y (α t * (H t - y t + err t) * y t / ε ^ 2) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    |y t - H t| ≤
      |y 0 - H 0| * Real.exp (-(α_L * H_L / (4 * ε ^ 2)) * t) +
        Real.sqrt 2 * E₀ + (2 * Real.sqrt 2 * C_H / (α_L * H_L)) * ε ^ 2 :=
  kpp_perturbed_abs_sub_le ht hε hαL hHL hCH hE₀ hE₀_small hinit_small
    (hy.mono Icc_subset_Ici_self) (hα.mono Icc_subset_Ici_self) (hH.mono Icc_subset_Ici_self)
    (herr.mono Icc_subset_Ici_self) (fun s hs ↦ hα_lb s hs.1) (fun s hs ↦ hH_bounds s hs.1)
    (fun s hs ↦ herr_ub s hs.1) (fun s hs ↦ hH_deriv s hs.1) (fun s hs ↦ hH'_ub s hs.1)
    hinit (fun s hs ↦ hy_deriv s hs.1) ⟨ht, le_rfl⟩

/-! ### 3. Boundary-Layer Relaxation on `[ε ^ β, T]` and `[ε ^ β, ∞)` (`1 < β < 2`) -/

/-- Super-polynomial exponential decay bound: for `0 < c`, `0 < ε`, and `k : ℕ`,
`Real.exp (-c * ε ^ (β - 2)) ≤ (k ! / c ^ k) * ε ^ ((2 - β) * k)`. -/
theorem exp_neg_mul_rpow_le {c ε β : ℝ} (hc : 0 < c) (hε : 0 < ε) (k : ℕ) :
    Real.exp (-(c * ε ^ (β - 2))) ≤
      ((k.factorial : ℝ) / c ^ k) * ε ^ ((2 - β) * (k : ℝ)) := by
  have harg_pos : 0 < c * ε ^ (β - 2) := mul_pos hc (Real.rpow_pos_of_pos hε _)
  have hpow : (c * ε ^ (β - 2)) ^ k / (k.factorial : ℝ) ≤ Real.exp (c * ε ^ (β - 2)) :=
    Real.pow_div_factorial_le_exp _ harg_pos.le k
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [Real.exp_neg]
  refine (inv_anti₀ (div_pos (pow_pos harg_pos k) hfac_pos) hpow).trans_eq ?_
  rw [inv_div, mul_pow, ← Real.rpow_natCast (ε ^ (β - 2)) k, ← Real.rpow_mul hε.le,
    div_mul_eq_div_div, div_eq_mul_inv (k.factorial / c ^ k), ← Real.rpow_neg hε.le]
  congr 2
  ring

/-- Uniform-in-`(ε, T, E₀)` boundary-layer relaxation on `[ε ^ β, T]` for perturbed fast-timescale
logistic ODEs from arbitrary positive bounded initial data `0 < ρ_m ≤ y 0 ≤ ρ_M`: for `β < 2`,
there is an explicit `(ε, T)`-independent constant `C_β ≥ 0` such that whenever `0 < ε ≤ 1`,
`0 ≤ E₀ ≤ H_L / 2`, and `t ∈ [ε ^ β, T]`, `|y t - H t| ≤ √2 * E₀ + C_β * ε ^ 2`. -/
theorem perturbed_abs_sub_le_on_Ici_rpow_of_bounded_init
    {β α_L H_L H_U ρ_m ρ_M C_H : ℝ}
    (hβ2 : β < 2) (hαL : 0 < α_L) (hHL : 0 < H_L) (hρm : 0 < ρ_m) (hCH : 0 ≤ C_H) :
    ∃ C_β ≥ 0, ∀ {ε T E₀ : ℝ} (_ : 0 < ε) (_ : ε ≤ 1) (_ : 0 ≤ T) (_ : 0 ≤ E₀)
      (_ : E₀ ≤ H_L / 2) {α H H' err y : ℝ → ℝ},
      ContinuousOn y (Icc 0 T) → ContinuousOn α (Icc 0 T) → ContinuousOn H (Icc 0 T) →
      ContinuousOn err (Icc 0 T) →
      (∀ t ∈ Icc 0 T, α_L ≤ α t) →
      (∀ t ∈ Icc 0 T, H_L ≤ H t ∧ H t ≤ H_U) →
      (∀ t ∈ Icc 0 T, |err t| ≤ E₀) →
      (∀ t ∈ Ico 0 T, HasDerivWithinAt H (H' t) (Ici 0) t) →
      (∀ t ∈ Icc 0 T, |H' t| ≤ C_H) →
      (ρ_m ≤ y 0 ∧ y 0 ≤ ρ_M) →
      (∀ t ∈ Ico 0 T,
        HasDerivWithinAt y (α t * (H t - y t + err t) * y t / ε ^ 2) (Ici 0) t) →
      ∀ t ∈ Icc 0 T, ε ^ β ≤ t → |y t - H t| ≤ Real.sqrt 2 * E₀ + C_β * ε ^ 2 := by
  let y_min : ℝ := min ρ_m (H_L / 2)
  have hy_min_pos : 0 < y_min := lt_min hρm (half_pos hHL)
  let c : ℝ := α_L * y_min / 2
  have hc_pos : 0 < c := div_pos (mul_pos hαL hy_min_pos) two_pos
  have h2mβ : 0 < 2 - β := by linarith
  let k : ℕ := Nat.ceil (2 / (2 - β))
  have hk_ge : (2 : ℝ) ≤ (2 - β) * (k : ℝ) :=
    ((div_le_iff₀ h2mβ).mp (Nat.le_ceil _)).trans_eq (mul_comm _ _)
  let D_init : ℝ := max (max (ρ_M - H_L) (H_U - ρ_m)) 0
  have hD_nn : 0 ≤ D_init := le_max_right _ _
  let C_β : ℝ :=
    D_init * ((k.factorial : ℝ) / c ^ k) + Real.sqrt 2 * C_H / (α_L * y_min)
  refine ⟨C_β, by positivity, ?_⟩
  intro ε T E₀ hε hε1 hT hE₀ hE₀_small α H H' err y hy hα hH herr hα_lb hH_bounds herr_ub
    hH_deriv hH'_ub hy0_bounds hy_deriv t ht htβ
  have hy0_pos : 0 < y 0 := lt_of_lt_of_le hρm hy0_bounds.1
  have hH0 := hH_bounds 0 ⟨le_rfl, hT⟩
  have hD_ge : |y 0 - H 0| ≤ D_init := abs_le.mpr
    ⟨by linarith [(le_max_right (ρ_M - H_L) (H_U - ρ_m)).trans (le_max_left _ 0)],
     by linarith [(le_max_left (ρ_M - H_L) (H_U - ρ_m)).trans (le_max_left _ 0)]⟩
  have hbar : ∀ s ∈ Icc 0 T, y_min ≤ y s := fun s hs ↦
    (min_le_min hy0_bounds.1 (by linarith)).trans
      (kpp_perturbed_mem_Icc_min_max hT (by linarith) hy0_pos hy hα hH herr
        (fun τ hτ ↦ hαL.le.trans (hα_lb τ hτ)) hH_bounds herr_ub hy_deriv hs).1
  have hraw := abs_sub_le_of_lower_bound_param (θ := 1) (y_min := y_min)
    hT hε hαL hy_min_pos hCH hE₀ zero_lt_one one_lt_two
    hy hα hH hα_lb hbar herr_ub hH_deriv hH'_ub hy_deriv ht
  rw [show Real.sqrt (2 / (1 * (2 - 1))) = Real.sqrt 2 by norm_num] at hraw
  have hexp_arg : -(1 * α_L * y_min / (2 * ε ^ 2)) * t ≤ -(c * ε ^ (β - 2)) := by
    have hmul : c * ε ^ (β - 2) = (1 * α_L * y_min / (2 * ε ^ 2)) * ε ^ β := by
      rw [← show ε ^ β / ε ^ 2 = ε ^ (β - 2) by rw [Real.rpow_sub hε, Real.rpow_two]]
      dsimp [c]; ring
    rw [hmul]
    have hrate_nn : 0 ≤ 1 * α_L * y_min / (2 * ε ^ 2) := by positivity
    nlinarith
  have hexp_bound : Real.exp (-(1 * α_L * y_min / (2 * ε ^ 2)) * t) ≤
      ((k.factorial : ℝ) / c ^ k) * ε ^ 2 := by
    calc
      Real.exp (-(1 * α_L * y_min / (2 * ε ^ 2)) * t)
          ≤ Real.exp (-(c * ε ^ (β - 2))) := Real.exp_le_exp.mpr hexp_arg
      _ ≤ ((k.factorial : ℝ) / c ^ k) * ε ^ ((2 - β) * (k : ℝ)) :=
          exp_neg_mul_rpow_le hc_pos hε k
      _ ≤ ((k.factorial : ℝ) / c ^ k) * ε ^ (2 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hε hε1 hk_ge) (by positivity)
      _ = ((k.factorial : ℝ) / c ^ k) * ε ^ 2 := by rw [Real.rpow_two]
  have hterm1 : |y 0 - H 0| * Real.exp (-(1 * α_L * y_min / (2 * ε ^ 2)) * t) ≤
      D_init * ((k.factorial : ℝ) / c ^ k) * ε ^ 2 :=
    (mul_le_mul hD_ge hexp_bound (Real.exp_pos _).le hD_nn).trans_eq (by ring)
  have hrew : Real.sqrt 2 * (C_H / (α_L * y_min)) * ε ^ 2 =
      Real.sqrt 2 * C_H / (α_L * y_min) * ε ^ 2 := by ring
  dsimp [C_β]
  linarith

/-- Uniform-in-`(ε, T)` boundary-layer relaxation on `[ε ^ β, T]` for unperturbed fast-timescale
logistic ODEs from arbitrary positive bounded initial data `0 < ρ_m ≤ y 0 ≤ ρ_M`. -/
theorem abs_sub_le_on_Ici_rpow_of_bounded_init
    {β α_L H_L H_U ρ_m ρ_M C_H : ℝ}
    (hβ2 : β < 2) (hαL : 0 < α_L) (hHL : 0 < H_L) (hρm : 0 < ρ_m) (hCH : 0 ≤ C_H) :
    ∃ C_β ≥ 0, ∀ {ε T : ℝ} (_ : 0 < ε) (_ : ε ≤ 1) (_ : 0 ≤ T) {α H H' y : ℝ → ℝ},
      ContinuousOn y (Icc 0 T) → ContinuousOn α (Icc 0 T) → ContinuousOn H (Icc 0 T) →
      (∀ t ∈ Icc 0 T, α_L ≤ α t) →
      (∀ t ∈ Icc 0 T, H_L ≤ H t ∧ H t ≤ H_U) →
      (∀ t ∈ Ico 0 T, HasDerivWithinAt H (H' t) (Ici 0) t) →
      (∀ t ∈ Icc 0 T, |H' t| ≤ C_H) →
      (ρ_m ≤ y 0 ∧ y 0 ≤ ρ_M) →
      (∀ t ∈ Ico 0 T, HasDerivWithinAt y (α t * (H t - y t) * y t / ε ^ 2) (Ici 0) t) →
      ∀ t ∈ Icc 0 T, ε ^ β ≤ t → |y t - H t| ≤ C_β * ε ^ 2 := by
  obtain ⟨C_β, hC_nn, hmain⟩ :=
    perturbed_abs_sub_le_on_Ici_rpow_of_bounded_init (H_U := H_U) (ρ_M := ρ_M)
      hβ2 hαL hHL hρm hCH
  refine ⟨C_β, hC_nn, ?_⟩
  intro ε T hε hε1 hT α H H' y hy hα hH hα_lb hH_bounds hH_deriv hH'_ub hy0 hy_deriv t ht htβ
  have h := hmain (err := fun _ ↦ (0 : ℝ)) hε hε1 hT le_rfl (half_pos hHL).le
    hy hα hH continuousOn_const hα_lb hH_bounds (fun _ _ ↦ by simp)
    hH_deriv hH'_ub hy0 (fun s hs ↦ by simpa only [add_zero] using hy_deriv s hs) t ht htβ
  simpa only [mul_zero, zero_add] using h

/-- Global `[ε ^ β, ∞)` boundary-layer relaxation for perturbed fast-timescale logistic ODEs with
`ε`-independent constant `C_β` depending only on `(β, α_L, H_L, H_U, ρ_m, ρ_M, C_H)`. -/
theorem perturbed_abs_sub_le_on_Ici_rpow_of_bounded_init_global
    {β α_L H_L H_U ρ_m ρ_M C_H : ℝ}
    (hβ2 : β < 2) (hαL : 0 < α_L) (hHL : 0 < H_L) (hρm : 0 < ρ_m) (hCH : 0 ≤ C_H) :
    ∃ C_β ≥ 0, ∀ {ε E₀ : ℝ} (_ : 0 < ε) (_ : ε ≤ 1) (_ : 0 ≤ E₀) (_ : E₀ ≤ H_L / 2)
      {α H H' err y : ℝ → ℝ},
      ContinuousOn y (Ici 0) → ContinuousOn α (Ici 0) → ContinuousOn H (Ici 0) →
      ContinuousOn err (Ici 0) →
      (∀ t ≥ 0, α_L ≤ α t) →
      (∀ t ≥ 0, H_L ≤ H t ∧ H t ≤ H_U) →
      (∀ t ≥ 0, |err t| ≤ E₀) →
      (∀ t ≥ 0, HasDerivWithinAt H (H' t) (Ici 0) t) →
      (∀ t ≥ 0, |H' t| ≤ C_H) →
      (ρ_m ≤ y 0 ∧ y 0 ≤ ρ_M) →
      (∀ t ≥ 0, HasDerivWithinAt y (α t * (H t - y t + err t) * y t / ε ^ 2) (Ici 0) t) →
      ∀ t ≥ ε ^ β, |y t - H t| ≤ Real.sqrt 2 * E₀ + C_β * ε ^ 2 := by
  obtain ⟨C_β, hC_nn, hmain⟩ :=
    perturbed_abs_sub_le_on_Ici_rpow_of_bounded_init (H_U := H_U) (ρ_M := ρ_M)
      hβ2 hαL hHL hρm hCH
  refine ⟨C_β, hC_nn, ?_⟩
  intro ε E₀ hε hε1 hE₀ hE₀_small α H H' err y hy hα hH herr hα_lb hH_bounds herr_ub
    hH_deriv hH'_ub hy0 hy_deriv t htβ
  have ht0 : 0 ≤ t := (Real.rpow_pos_of_pos hε β).le.trans htβ
  exact hmain (T := t) hε hε1 ht0 hE₀ hE₀_small
    (hy.mono Icc_subset_Ici_self) (hα.mono Icc_subset_Ici_self)
    (hH.mono Icc_subset_Ici_self) (herr.mono Icc_subset_Ici_self)
    (fun s hs ↦ hα_lb s hs.1) (fun s hs ↦ hH_bounds s hs.1)
    (fun s hs ↦ herr_ub s hs.1) (fun s hs ↦ hH_deriv s hs.1)
    (fun s hs ↦ hH'_ub s hs.1) hy0 (fun s hs ↦ hy_deriv s hs.1)
    t ⟨ht0, le_rfl⟩ htβ

/-! ### 4. Time-Derivative Bound and Universal Exponential Convolution Estimate -/

/-- Two-sided time-derivative bound for solutions of the fast-timescale logistic ODE under
`C_init * ε ≤ H_L / 4`, with explicit `ε`-independent constants depending only on
`(α_L, α_U, H_L, H_U, C_H, C_init)`. -/
theorem kpp_abs_deriv_le {T ε α_L α_U H_L H_U C_H C_init : ℝ}
    (hT : 0 ≤ T) (hε : 0 < ε) (hαL : 0 < α_L) (hHL : 0 < H_L)
    (hCH : 0 ≤ C_H) (hsmall : C_init * ε ≤ H_L / 4)
    {α H H' y : ℝ → ℝ}
    (hy : ContinuousOn y (Icc 0 T)) (hα : ContinuousOn α (Icc 0 T))
    (hH : ContinuousOn H (Icc 0 T))
    (hα_bounds : ∀ t ∈ Icc 0 T, α_L ≤ α t ∧ α t ≤ α_U)
    (hH_bounds : ∀ t ∈ Icc 0 T, H_L ≤ H t ∧ H t ≤ H_U)
    (hH_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt H (H' t) (Ici 0) t)
    (hH'_ub : ∀ t ∈ Icc 0 T, |H' t| ≤ C_H)
    (hinit : |y 0 - H 0| ≤ C_init * ε)
    (hy_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt y (α t * (H t - y t) * y t / ε ^ 2) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    |α t * (H t - y t) * y t / ε ^ 2| ≤
      α_U * (H_U + H_L / 4) * (2 * C_H / (α_L * H_L)) +
        (α_U * (H_U + H_L / 4) * C_init) * ε⁻¹ *
          Real.exp (-(α_L * H_L / (2 * ε ^ 2)) * t) := by
  have hH0 := hH_bounds 0 ⟨le_rfl, hT⟩
  have hαt := hα_bounds t ht
  have hα_pos : 0 < α t := lt_of_lt_of_le hαL hαt.1
  have hαU_pos : 0 < α_U := lt_of_lt_of_le hα_pos hαt.2
  have hy0_bounds : 3 * H_L / 4 ≤ y 0 ∧ y 0 ≤ H_U + H_L / 4 := by
    have hab := abs_sub_le_iff.mp hinit
    exact ⟨by linarith, by linarith⟩
  have hy0_pos : 0 < y 0 := by linarith
  have hy_pos : 0 < y t := kpp_pos_of_pos_init hT hy0_pos hy hα hH hy_deriv t ht
  have hy_ub : y t ≤ H_U + H_L / 4 :=
    (kpp_mem_Icc_min_max hT hHL hy0_pos hy hα hH
      (fun τ hτ ↦ hαL.le.trans (hα_bounds τ hτ).1) hH_bounds hy_deriv ht).2.trans
      (max_le hy0_bounds.2 (by linarith))
  have htrack := kpp_abs_sub_le_exp_add_sq hT hε hαL hHL hCH hsmall
    hy hα hH (fun τ hτ ↦ (hα_bounds τ hτ).1) hH_bounds hH_deriv hH'_ub hinit hy_deriv ht
  have hαy : α t * y t ≤ α_U * (H_U + H_L / 4) :=
    mul_le_mul hαt.2 hy_ub hy_pos.le hαU_pos.le
  have hM_nn : 0 ≤ H_U + H_L / 4 := by linarith [hH0.1, hH0.2]
  calc
    |α t * (H t - y t) * y t / ε ^ 2|
        = (α t * y t) * |y t - H t| / ε ^ 2 := by
          rw [abs_div, abs_of_pos (sq_pos_of_pos hε), abs_mul, abs_mul, abs_of_pos hα_pos,
            abs_of_pos hy_pos, abs_sub_comm]
          ring
    _ ≤ (α_U * (H_U + H_L / 4)) *
          (|y 0 - H 0| * Real.exp (-(α_L * H_L / (2 * ε ^ 2)) * t) +
            (2 * C_H / (α_L * H_L)) * ε ^ 2) / ε ^ 2 := by gcongr
    _ ≤ (α_U * (H_U + H_L / 4)) *
          ((C_init * ε) * Real.exp (-(α_L * H_L / (2 * ε ^ 2)) * t) +
            (2 * C_H / (α_L * H_L)) * ε ^ 2) / ε ^ 2 := by gcongr
    _ = α_U * (H_U + H_L / 4) * (2 * C_H / (α_L * H_L)) +
          (α_U * (H_U + H_L / 4) * C_init) * ε⁻¹ *
            Real.exp (-(α_L * H_L / (2 * ε ^ 2)) * t) := by field_simp [hε.ne']; ring

/-- Global `[0, ∞)` two-sided time-derivative bound for solutions of the fast-timescale logistic
ODE. -/
theorem kpp_abs_deriv_le_on_Ici {ε α_L α_U H_L H_U C_H C_init : ℝ}
    (hε : 0 < ε) (hαL : 0 < α_L) (hHL : 0 < H_L)
    (hCH : 0 ≤ C_H) (hsmall : C_init * ε ≤ H_L / 4)
    {α H H' y : ℝ → ℝ}
    (hy : ContinuousOn y (Ici 0)) (hα : ContinuousOn α (Ici 0))
    (hH : ContinuousOn H (Ici 0))
    (hα_bounds : ∀ t ≥ 0, α_L ≤ α t ∧ α t ≤ α_U)
    (hH_bounds : ∀ t ≥ 0, H_L ≤ H t ∧ H t ≤ H_U)
    (hH_deriv : ∀ t ≥ 0, HasDerivWithinAt H (H' t) (Ici 0) t)
    (hH'_ub : ∀ t ≥ 0, |H' t| ≤ C_H)
    (hinit : |y 0 - H 0| ≤ C_init * ε)
    (hy_deriv : ∀ t ≥ 0, HasDerivWithinAt y (α t * (H t - y t) * y t / ε ^ 2) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    |α t * (H t - y t) * y t / ε ^ 2| ≤
      α_U * (H_U + H_L / 4) * (2 * C_H / (α_L * H_L)) +
        (α_U * (H_U + H_L / 4) * C_init) * ε⁻¹ *
          Real.exp (-(α_L * H_L / (2 * ε ^ 2)) * t) :=
  kpp_abs_deriv_le ht hε hαL hHL hCH hsmall
    (hy.mono Icc_subset_Ici_self) (hα.mono Icc_subset_Ici_self) (hH.mono Icc_subset_Ici_self)
    (fun s hs ↦ hα_bounds s hs.1) (fun s hs ↦ hH_bounds s hs.1)
    (fun s hs ↦ hH_deriv s hs.1) (fun s hs ↦ hH'_ub s hs.1) hinit
    (fun s hs ↦ hy_deriv s hs.1) ⟨ht, le_rfl⟩

/-- Universal exponential convolution estimate: for all `0 < ε`, `0 < η`, `0 < γ`, `0 ≤ C₁`,
`0 ≤ C₂`, and `0 ≤ t`, without any non-resonance restriction on `γ` relative to `η`,
`∫₀ᵗ (C₁ + C₂ ε⁻¹ e^{-(γ/ε²)s}) e^{-(η/ε²)(t-s)} ds ≤ (C₁ / η) ε² + (2 C₂ / η) ε`. -/
theorem integral_const_add_inv_eps_exp_mul_exp_le {ε η γ C₁ C₂ t : ℝ}
    (hε : 0 < ε) (hη : 0 < η) (hγ : 0 < γ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t,
        (C₁ + C₂ * ε⁻¹ * Real.exp (-(γ / ε ^ 2) * s)) *
          Real.exp (-(η / ε ^ 2) * (t - s))) ≤
      (C₁ / η) * ε ^ 2 + (2 * C₂ / η) * ε := by
  let μ : ℝ := min γ (η / 2)
  have hμ_pos : 0 < μ := lt_min hγ (half_pos hη)
  have hη_sub_μ : η / 2 ≤ η - μ := by linarith [min_le_right γ (η / 2)]
  have hη_sub_pos : 0 < η - μ := lt_of_lt_of_le (half_pos hη) hη_sub_μ
  have hdom : ∀ s ∈ Icc 0 t,
      (C₁ + C₂ * ε⁻¹ * Real.exp (-(γ / ε ^ 2) * s)) * Real.exp (-(η / ε ^ 2) * (t - s)) ≤
        C₁ * Real.exp (-(η / ε ^ 2) * (t - s)) +
          C₂ * ε⁻¹ * Real.exp (-(η / ε ^ 2) * t) *
            Real.exp (((η - μ) / ε ^ 2) * s) := by
    intro s hs
    have hγμ : -(γ / ε ^ 2) * s ≤ -(μ / ε ^ 2) * s := by
      have hdiv : μ / ε ^ 2 ≤ γ / ε ^ 2 :=
        div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg ε)
      exact mul_le_mul_of_nonneg_right (neg_le_neg hdiv) hs.1
    have hexp_split :
        Real.exp (-(μ / ε ^ 2) * s) * Real.exp (-(η / ε ^ 2) * (t - s)) =
          Real.exp (-(η / ε ^ 2) * t) * Real.exp (((η - μ) / ε ^ 2) * s) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [add_mul]
    have hterm2 : C₂ * ε⁻¹ * Real.exp (-(γ / ε ^ 2) * s) * Real.exp (-(η / ε ^ 2) * (t - s)) ≤
        C₂ * ε⁻¹ * Real.exp (-(η / ε ^ 2) * t) * Real.exp (((η - μ) / ε ^ 2) * s) := by
      calc
        C₂ * ε⁻¹ * Real.exp (-(γ / ε ^ 2) * s) * Real.exp (-(η / ε ^ 2) * (t - s))
            ≤ C₂ * ε⁻¹ * Real.exp (-(μ / ε ^ 2) * s) *
                Real.exp (-(η / ε ^ 2) * (t - s)) := by gcongr
        _ = C₂ * ε⁻¹ * (Real.exp (-(μ / ε ^ 2) * s) *
              Real.exp (-(η / ε ^ 2) * (t - s))) := by ring
        _ = C₂ * ε⁻¹ * Real.exp (-(η / ε ^ 2) * t) *
              Real.exp (((η - μ) / ε ^ 2) * s) := by rw [hexp_split]; ring
    linarith
  have hint_lhs : IntervalIntegrable (fun s ↦
      (C₁ + C₂ * ε⁻¹ * Real.exp (-(γ / ε ^ 2) * s)) * Real.exp (-(η / ε ^ 2) * (t - s)))
      volume 0 t := Continuous.intervalIntegrable (by fun_prop) 0 t
  have hint_rhs1 : IntervalIntegrable (fun s ↦ C₁ * Real.exp (-(η / ε ^ 2) * (t - s))) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) 0 t
  have hint_rhs2 : IntervalIntegrable (fun s ↦
      C₂ * ε⁻¹ * Real.exp (-(η / ε ^ 2) * t) * Real.exp (((η - μ) / ε ^ 2) * s)) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) 0 t
  have hmono := intervalIntegral.integral_mono_on ht hint_lhs (hint_rhs1.add hint_rhs2) hdom
  rw [intervalIntegral.integral_add hint_rhs1 hint_rhs2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  have hI1 : (∫ s in (0 : ℝ)..t, Real.exp (-(η / ε ^ 2) * (t - s))) =
      (ε ^ 2 / η) * (1 - Real.exp (-(η / ε ^ 2) * t)) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (f := fun s ↦ (ε ^ 2 / η) * Real.exp (-(η / ε ^ 2) * (t - s)))
      (f' := fun s ↦ Real.exp (-(η / ε ^ 2) * (t - s))) (fun s _ ↦ by
        have hlin : HasDerivAt (fun x ↦ -(η / ε ^ 2) * (t - x)) (η / ε ^ 2) s := by
          simpa using ((hasDerivAt_id s).const_sub t).const_mul (-(η / ε ^ 2))
        exact (((Real.hasDerivAt_exp _).comp s hlin).const_mul (ε ^ 2 / η)).congr_deriv
          (by field_simp [hη.ne', hε.ne']))
      (Continuous.intervalIntegrable (by fun_prop) 0 t)
    simpa [sub_self, Real.exp_zero, mul_sub] using hftc
  have hI2 : (∫ s in (0 : ℝ)..t, Real.exp (((η - μ) / ε ^ 2) * s)) =
      (ε ^ 2 / (η - μ)) * (Real.exp (((η - μ) / ε ^ 2) * t) - 1) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (f := fun s ↦ (ε ^ 2 / (η - μ)) * Real.exp (((η - μ) / ε ^ 2) * s))
      (f' := fun s ↦ Real.exp (((η - μ) / ε ^ 2) * s)) (fun s _ ↦ by
        have hlin : HasDerivAt (fun x ↦ ((η - μ) / ε ^ 2) * x) ((η - μ) / ε ^ 2) s := by
          simpa using (hasDerivAt_id s).const_mul ((η - μ) / ε ^ 2)
        exact (((Real.hasDerivAt_exp _).comp s hlin).const_mul (ε ^ 2 / (η - μ))).congr_deriv
          (by field_simp [hη_sub_pos.ne', hε.ne']))
      (Continuous.intervalIntegrable (by fun_prop) 0 t)
    simpa [mul_zero, Real.exp_zero, mul_sub] using hftc
  rw [hI1, hI2] at hmono
  have hbound1 : C₁ * ((ε ^ 2 / η) * (1 - Real.exp (-(η / ε ^ 2) * t))) ≤ (C₁ / η) * ε ^ 2 := by
    have h1 : 1 - Real.exp (-(η / ε ^ 2) * t) ≤ 1 := by linarith [Real.exp_pos (-(η / ε ^ 2) * t)]
    have h2 : C₁ * ((ε ^ 2 / η) * (1 - Real.exp (-(η / ε ^ 2) * t))) ≤ C₁ * (ε ^ 2 / η * 1) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) hC₁
    linarith [show C₁ * (ε ^ 2 / η * 1) = (C₁ / η) * ε ^ 2 by ring]
  have hbound2 : C₂ * ε⁻¹ * Real.exp (-(η / ε ^ 2) * t) *
      ((ε ^ 2 / (η - μ)) * (Real.exp (((η - μ) / ε ^ 2) * t) - 1)) ≤ (2 * C₂ / η) * ε := by
    have hprod : Real.exp (-(η / ε ^ 2) * t) * (Real.exp (((η - μ) / ε ^ 2) * t) - 1) ≤ 1 := by
      have h1 : Real.exp (-(η / ε ^ 2) * t) * Real.exp (((η - μ) / ε ^ 2) * t) =
          Real.exp (-(μ / ε ^ 2) * t) := by rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-(μ / ε ^ 2) * t) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) ht)
      rw [mul_sub, mul_one, h1]
      linarith [Real.exp_pos (-(η / ε ^ 2) * t)]
    have hinv_le : ε ^ 2 / (η - μ) ≤ 2 * ε ^ 2 / η := by
      rw [div_le_div_iff₀ hη_sub_pos hη]; nlinarith [sq_nonneg ε]
    rw [show C₂ * ε⁻¹ * Real.exp (-(η / ε ^ 2) * t) *
        ((ε ^ 2 / (η - μ)) * (Real.exp (((η - μ) / ε ^ 2) * t) - 1)) =
      C₂ * ε⁻¹ * (ε ^ 2 / (η - μ)) *
        (Real.exp (-(η / ε ^ 2) * t) * (Real.exp (((η - μ) / ε ^ 2) * t) - 1)) by ring]
    have hstep2 := mul_le_of_le_one_right (a := C₂ * ε⁻¹ * (ε ^ 2 / (η - μ))) (by positivity) hprod
    have hstep3 : C₂ * ε⁻¹ * (ε ^ 2 / (η - μ)) ≤ C₂ * ε⁻¹ * (2 * ε ^ 2 / η) :=
      mul_le_mul_of_nonneg_left hinv_le (by positivity)
    have hstep4 : C₂ * ε⁻¹ * (2 * ε ^ 2 / η) = (2 * C₂ / η) * ε := by field_simp [hε.ne', hη.ne']
    linarith
  linarith

end Papers.arxiv_2501_07379
