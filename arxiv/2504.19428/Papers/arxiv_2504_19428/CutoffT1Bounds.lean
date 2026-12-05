/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conrad J. Burden, Robert C. Griffiths, "The
   Feller diffusion conditioned on a single ancestral founder", arXiv:2504.19428,
   https://arxiv.org/abs/2504.19428, DOI: https://doi.org/10.1016/j.tpb.2025.09.001. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19428.FellerLimits

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Regularity Bounds and Finite-Cutoff Uniform Prior on $T_1$

Establishes modified Bessel growth bounds, uniform small-$x_0$ domination estimates and time/initial
continuity for the Feller regular transition density `fellerRegularDensity`, together with the
finite-cutoff uniform prior density `uniformPriorCutoffDensity` on $[0, \Lambda]$ and the resulting
Bayes posterior density `cutoffPosteriorT1` on $(0, \Lambda]$ from Burden and Griffiths, *The Feller
diffusion conditioned on a single ancestral founder* (`arXiv:2504.19428`). All declarations are
proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2504.19428».fellerRegularDensity_le_small_x0`: uniform small-$x_0$ upper bound on
  $f(x_0, x; \xi) / x_0$ over $\xi \in (0, \Lambda]$ for dominated convergence as $x_0 \to 0^+$.
* `Papers.«arxiv-2504.19428».continuousOn_fellerRegularDensity_t`,
  `Papers.«arxiv-2504.19428».continuousOn_fellerRegularDensity_x0`: continuity of
  $t \mapsto f(x_0, x; t)$ and $x_0 \mapsto f(x_0, x; t)$ on $(0, \infty)$.
* `Papers.«arxiv-2504.19428».uniformPriorCutoffDensity`,
  `Papers.«arxiv-2504.19428».integral_uniformPriorCutoffDensity_eq_one`: uniform prior density on
  $[0, \Lambda]$ and its unit normalization on $(0, \infty)$ for $\Lambda > 0$.
* `Papers.«arxiv-2504.19428».cutoffPosteriorT1`,
  `Papers.«arxiv-2504.19428».integrableOn_fellerRegularDensity_t_Ioc`,
  `Papers.«arxiv-2504.19428».integral_fellerRegularDensity_t_Ioc_pos`,
  `Papers.«arxiv-2504.19428».cutoffPosteriorT1_eq_prior_weighted`,
  `Papers.«arxiv-2504.19428».integral_cutoffPosteriorT1_eq_one`: finite-cutoff Bayes posterior
  density of $T_1$ given $X(0) = x_0 > 0$ and $X(T_1) = x > 0$, integrability and positivity of its
  normalizing integral on $(0, \Lambda]$, Bayes ratio equivalence, and unit normalization.

## Source correspondence

* Section 5 (`\label{sec:UnifT1}`):
  - Definition (cutoff uniform prior on $T_1$): `uniformPriorCutoffDensity`,
    `integral_uniformPriorCutoffDensity_eq_one`, `cutoffPosteriorT1`,
    `cutoffPosteriorT1_eq_prior_weighted`, `integral_cutoffPosteriorT1_eq_one`.
  - Supporting regularity and dominated-convergence bounds for `\label{lemma:PosteriorT1}`:
    `fellerRegularDensity_le_small_x0`, `continuousOn_fellerRegularDensity_t`,
    `integrableOn_fellerRegularDensity_t_Ioc`, `integral_fellerRegularDensity_t_Ioc_pos`.
* Section 6 (`\label{sec:improperUnifX0}`): `continuousOn_fellerRegularDensity_x0`,
  `tendsto_integral_Ioc_atTop`, and reuse of `uniformPriorCutoffDensity`.

-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Nat NNReal

namespace Papers.arxiv_2504_19428

/-! ### Modified Bessel and Small-$x_0$ Transition Density Bounds -/

private lemma besselI_one_le_two_exp_div_sqrt {κ : ℝ} (hκ : 0 < κ) :
    Real.besselI 1 κ ≤ 2 * Real.exp κ / Real.sqrt κ := by
  have hcirc := Real.integral_exp_mul_cos_mul_cos κ 1
  simp only [Nat.cast_one, one_mul] at hcirc
  have hpi : 0 < Real.pi := Real.pi_pos
  have hint_cos : IntervalIntegrable (fun θ : ℝ ↦ Real.exp (κ * Real.cos θ) * Real.cos θ)
      volume (-Real.pi) Real.pi :=
    ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
      Real.continuous_cos).intervalIntegrable _ _
  have hint_exp : IntervalIntegrable (fun θ : ℝ ↦ Real.exp (κ * Real.cos θ))
      volume (-Real.pi) Real.pi :=
    (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).intervalIntegrable _ _
  have hle1 : 2 * Real.pi * Real.besselI 1 κ ≤
      ∫ θ in (-Real.pi)..Real.pi, Real.exp (κ * Real.cos θ) := by
    rw [← hcirc]
    refine intervalIntegral.integral_mono_on (by linarith) hint_cos hint_exp fun θ _ ↦ ?_
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one θ)
  have heven : ∫ θ in (-Real.pi)..Real.pi, Real.exp (κ * Real.cos θ) =
      2 * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (κ * Real.cos θ) := by
    have hcont_exp : Continuous (fun θ : ℝ ↦ Real.exp (κ * Real.cos θ)) :=
      Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)
    have hsplit : ∫ θ in (-Real.pi)..Real.pi, Real.exp (κ * Real.cos θ) =
        (∫ θ in (-Real.pi)..0, Real.exp (κ * Real.cos θ)) +
          ∫ θ in (0 : ℝ)..Real.pi, Real.exp (κ * Real.cos θ) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont_exp.intervalIntegrable _ _) (hcont_exp.intervalIntegrable _ _)).symm
    have hneg : ∫ θ in (-Real.pi)..0, Real.exp (κ * Real.cos θ) =
        ∫ θ in (0 : ℝ)..Real.pi, Real.exp (κ * Real.cos θ) := by
      have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi)
        (fun θ ↦ Real.exp (κ * Real.cos θ))
      simp only [neg_zero, Real.cos_neg] at h; exact h.symm
    linarith
  let c : ℝ := 2 * κ / Real.pi ^ 2
  have hc : 0 < c := by positivity
  have hint_rat : IntervalIntegrable (fun θ : ℝ ↦ (1 + c * θ ^ 2)⁻¹) volume 0 Real.pi := by
    refine Continuous.intervalIntegrable ?_ 0 Real.pi
    exact (continuous_const.add (continuous_const.mul (continuous_id.pow 2))).inv₀
      fun θ ↦ (by positivity : 1 + c * θ ^ 2 ≠ 0)
  have hle2 : ∫ θ in (0 : ℝ)..Real.pi, Real.exp (κ * Real.cos θ) ≤
      Real.exp κ * ∫ θ in (0 : ℝ)..Real.pi, (1 + c * θ ^ 2)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    have hcont_exp : Continuous (fun θ : ℝ ↦ Real.exp (κ * Real.cos θ)) :=
      Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)
    refine intervalIntegral.integral_mono_on hpi.le (hcont_exp.intervalIntegrable _ _)
      (hint_rat.const_mul _) fun θ hθ ↦ ?_
    have hcos : Real.cos θ ≤ 1 - 2 / Real.pi ^ 2 * θ ^ 2 :=
      Real.cos_le_one_sub_mul_cos_sq (by rw [abs_of_nonneg hθ.1]; exact hθ.2)
    have hexp_le : Real.exp (κ * Real.cos θ) ≤ Real.exp κ * Real.exp (-(c * θ ^ 2)) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have h1 : κ * Real.cos θ ≤ κ * (1 - 2 / Real.pi ^ 2 * θ ^ 2) :=
        mul_le_mul_of_nonneg_left hcos hκ.le
      have h2 : κ * (1 - 2 / Real.pi ^ 2 * θ ^ 2) = κ - c * θ ^ 2 := by dsimp only [c]; ring
      linarith
    have hinv_le : Real.exp (-(c * θ ^ 2)) ≤ (1 + c * θ ^ 2)⁻¹ := by
      have hpos : 0 < 1 + c * θ ^ 2 := by positivity
      rw [Real.exp_neg, inv_eq_one_div, inv_eq_one_div]
      exact one_div_le_one_div_of_le hpos (by linarith [Real.add_one_le_exp (c * θ ^ 2)])
    exact hexp_le.trans (mul_le_mul_of_nonneg_left hinv_le (Real.exp_pos _).le)
  have hrat_val : ∫ θ in (0 : ℝ)..Real.pi, (1 + c * θ ^ 2)⁻¹ =
      (Real.sqrt c)⁻¹ * Real.arctan (Real.sqrt c * Real.pi) := by
    have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
    have hderiv : ∀ θ ∈ Set.uIcc 0 Real.pi,
        HasDerivAt (fun t ↦ (Real.sqrt c)⁻¹ * Real.arctan (Real.sqrt c * t))
          ((1 + c * θ ^ 2)⁻¹) θ := fun θ _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.sqrt c * t) (Real.sqrt c) θ := by
        simpa using (hasDerivAt_id θ).const_mul (Real.sqrt c)
      have h2 :=
        ((Real.hasDerivAt_arctan' (Real.sqrt c * θ)).comp θ h1).const_mul (Real.sqrt c)⁻¹
      have hval : (Real.sqrt c)⁻¹ * ((1 + (Real.sqrt c * θ) ^ 2)⁻¹ * Real.sqrt c) =
          (1 + c * θ ^ 2)⁻¹ := by
        rw [mul_pow, Real.sq_sqrt hc.le]; field_simp [hsc.ne']
      rwa [hval] at h2
    simpa [Real.arctan_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_rat
  have harctan_le : (Real.sqrt c)⁻¹ * Real.arctan (Real.sqrt c * Real.pi) ≤
      (Real.sqrt c)⁻¹ * (Real.pi / 2) :=
    mul_le_mul_of_nonneg_left (Real.arctan_lt_pi_div_two _).le (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hsqrt_c : (Real.sqrt c)⁻¹ * (Real.pi / 2) = Real.pi ^ 2 / (2 * Real.sqrt (2 * κ)) := by
    have hsq : Real.sqrt c = Real.sqrt (2 * κ) / Real.pi := by
      dsimp only [c]; rw [Real.sqrt_div (by positivity), Real.sqrt_sq hpi.le]
    rw [hsq, inv_div]; ring
  have hpi_le : Real.pi < 2 * Real.sqrt 2 * 2 := by
    have h1 : Real.pi < 4 := Real.pi_lt_four
    have h2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    nlinarith
  calc
    Real.besselI 1 κ = (2 * Real.pi * Real.besselI 1 κ) / (2 * Real.pi) := by field_simp [hpi.ne']
    _ ≤ (2 * (Real.exp κ * (Real.pi ^ 2 / (2 * Real.sqrt (2 * κ))))) / (2 * Real.pi) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      calc
        2 * Real.pi * Real.besselI 1 κ ≤
            2 * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (κ * Real.cos θ) := by linarith
        _ ≤ 2 * (Real.exp κ * ∫ θ in (0 : ℝ)..Real.pi, (1 + c * θ ^ 2)⁻¹) := by linarith
        _ ≤ 2 * (Real.exp κ * (Real.pi ^ 2 / (2 * Real.sqrt (2 * κ)))) := by
          rw [hrat_val, ← hsqrt_c]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left harctan_le (Real.exp_pos _).le) zero_le_two
    _ = Real.pi / (2 * Real.sqrt 2) * (Real.exp κ / Real.sqrt κ) := by
      rw [Real.sqrt_mul zero_le_two]
      field_simp [hpi.ne', (Real.sqrt_pos.mpr hκ).ne', Real.sqrt_ne_zero'.mpr zero_lt_two]
    _ ≤ 2 * Real.exp κ / Real.sqrt κ := by
      rw [show 2 * Real.exp κ / Real.sqrt κ = 2 * (Real.exp κ / Real.sqrt κ) by ring]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [div_le_iff₀ (by positivity)]; linarith

private lemma fellerBeta_ge_linear_Ioc (α : ℝ) {Λ ξ : ℝ} (hξ : 0 < ξ) (hξΛ : ξ ≤ Λ) :
    (min 1 (Real.exp (α * Λ)) / 2) * ξ ≤ fellerBeta α ξ := by
  by_cases hα : α = 0
  · subst hα; rw [fellerBeta_zero_left]
    have hmin : min 1 (Real.exp (0 * Λ)) ≤ 1 := min_le_left _ _; nlinarith
  · rw [fellerBeta_of_ne_zero hα]
    rcases lt_or_gt_of_ne hα with hneg | hpos
    · have hexp_le : Real.exp (α * Λ) ≤ Real.exp (α * ξ) := Real.exp_le_exp.mpr (by nlinarith)
      have h1 : -(α * ξ) + 1 ≤ Real.exp (-(α * ξ)) := Real.add_one_le_exp _
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (α * ξ)).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
      have h3 : (-α * ξ) * Real.exp (α * Λ) ≤ 1 - Real.exp (α * ξ) := by
        nlinarith [mul_pos (neg_pos.mpr hneg) hξ]
      have h4 : (Real.exp (α * ξ) - 1) / (2 * α) = (1 - Real.exp (α * ξ)) / (-2 * α) := by
        field_simp [hα]; ring
      rw [h4, le_div_iff₀ (by linarith)]
      have hmin : min 1 (Real.exp (α * Λ)) ≤ Real.exp (α * Λ) := min_le_right _ _
      nlinarith [mul_pos (neg_pos.mpr hneg) hξ]
    · have h1 : α * ξ + 1 ≤ Real.exp (α * ξ) := Real.add_one_le_exp _
      have h2 : ξ / 2 ≤ (Real.exp (α * ξ) - 1) / (2 * α) := by
        rw [le_div_iff₀ (by linarith)]; nlinarith
      have hmin : min 1 (Real.exp (α * Λ)) ≤ 1 := min_le_left _ _; nlinarith

private lemma fellerMu_le_const_div_fellerBeta (α : ℝ) {Λ ξ : ℝ} (hξ : 0 < ξ) (hξΛ : ξ ≤ Λ) :
    fellerMu α ξ ≤ (1 + 2 * |α| * fellerBeta α Λ) / fellerBeta α ξ := by
  have hβξ := fellerBeta_pos α hξ
  have hsub := fellerMu_sub_inv_fellerBeta α hξ
  have hmono : fellerBeta α ξ ≤ fellerBeta α Λ := hξΛ.eq_or_lt.elim
    (fun h ↦ h ▸ le_rfl) fun hlt ↦ (strictMonoOn_fellerBeta α hξ (lt_trans hξ hlt) hlt).le
  rw [le_div_iff₀ hβξ]
  have hmul : fellerMu α ξ * fellerBeta α ξ = 1 + 2 * α * fellerBeta α ξ := by
    field_simp [hβξ.ne'] at hsub ⊢; linarith
  rw [hmul]
  have hle : α * fellerBeta α ξ ≤ |α| * fellerBeta α Λ :=
    mul_le_mul (le_abs_self α) hmono hβξ.le (abs_nonneg α)
  linarith

/-- Uniform small-$x_0$ upper bound on $f(x_0, x; \xi) / x_0$ for $\xi \in (0, \Lambda]$:
whenever $0 < x_0 \le x / (16 (1 + 2 |\alpha| \beta(\Lambda; \alpha)))$,
$$\frac{f(x_0, x; \xi)}{x_0} \le \frac{\mu(\xi; \alpha)}{\beta(\xi; \alpha)}
e^{-(x / 2) / \beta(\xi; \alpha)}.$$ -/
theorem fellerRegularDensity_le_small_x0 (α : ℝ) {Λ x₀ x ξ : ℝ} (hx₀ : 0 < x₀) (hx : 0 < x)
    (hξ : 0 < ξ) (hξΛ : ξ ≤ Λ)
    (hx₀_le : x₀ ≤ x / (16 * (1 + 2 * |α| * fellerBeta α Λ))) :
    fellerRegularDensity α x₀ x ξ / x₀ ≤
      (fellerMu α ξ / fellerBeta α ξ) * Real.exp (-(x / 2) / fellerBeta α ξ) := by
  have hμ := fellerMu_pos α hξ
  have hβ := fellerBeta_pos α hξ
  let C : ℝ := 1 + 2 * |α| * fellerBeta α Λ
  have hC : 0 < C := by
    have hβΛ := fellerBeta_pos α (lt_of_lt_of_le hξ hξΛ)
    positivity
  let w : ℝ := Real.sqrt (x * x₀ * fellerMu α ξ / fellerBeta α ξ)
  have hw_sq : w ^ 2 = x * x₀ * fellerMu α ξ / fellerBeta α ξ := by
    dsimp only [w]; exact Real.sq_sqrt (by positivity)
  have hsum := hasSum_fellerRegularDensity α hx₀ hx hξ
  rw [fellerRegularDensity_def, ← tsum_div_const]
  have hexp_ser : HasSum (fun n : ℕ ↦ (2 * w) ^ n / (n ! : ℝ)) (Real.exp (2 * w)) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (2 * w)
  have hfac_bound : ∀ j : ℕ, (2 * j)! ≤ 2 ^ (2 * j) * (j ! * (j + 1)!) := fun j ↦ by
    have hch_le : (2 * j).choose j ≤ 2 ^ (2 * j) := by
      have h1 : (2 * j).choose j ≤ ∑ m ∈ Finset.range (2 * j + 1), (2 * j).choose m :=
        Finset.single_le_sum (f := fun m ↦ (2 * j).choose m) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_range.mpr (by omega : j < 2 * j + 1))
      rwa [Nat.sum_range_choose] at h1
    have hfac_eq : (2 * j)! = (2 * j).choose j * (j ! * j !) := by
      simpa [show 2 * j - j = j by omega, mul_assoc] using
        (Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ 2 * j)).symm
    have hj_le : j ! ≤ (j + 1)! := Nat.factorial_le (Nat.le_succ j)
    rw [hfac_eq]
    calc
      (2 * j).choose j * (j ! * j !)
        ≤ 2 ^ (2 * j) * (j ! * j !) := Nat.mul_le_mul_right _ hch_le
      _ ≤ 2 ^ (2 * j) * (j ! * (j + 1)!) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hj_le)
  have heven_inj : Function.Injective (fun j : ℕ ↦ 2 * j) := fun a b hab ↦ by dsimp at hab; omega
  have heven_sum : Summable (fun j : ℕ ↦ (2 * w) ^ (2 * j) / ((2 * j)! : ℝ)) :=
    hexp_ser.summable.comp_injective heven_inj
  have heven_le : ∑' j : ℕ, (2 * w) ^ (2 * j) / ((2 * j)! : ℝ) ≤ Real.exp (2 * w) := by
    rw [← hexp_ser.tsum_eq]
    exact heven_sum.tsum_le_tsum_of_inj (fun j ↦ 2 * j) heven_inj (fun _ _ ↦ by positivity)
      (fun _ ↦ le_rfl) hexp_ser.summable
  have hser_le : ∑' l : ℕ, fellerTerm α l x₀ x ξ / x₀ ≤
      (fellerMu α ξ / fellerBeta α ξ) * Real.exp (-x / fellerBeta α ξ) *
        ∑' j : ℕ, (2 * w) ^ (2 * j) / ((2 * j)! : ℝ) := by
    rw [← tsum_mul_left]
    have hshift : ∑' l : ℕ, fellerTerm α l x₀ x ξ / x₀ =
        ∑' j : ℕ, fellerTerm α (j + 1) x₀ x ξ / x₀ := by
      rw [← (hsum.summable.div_const x₀).sum_add_tsum_nat_add 1]
      simp [fellerTerm_zero_index]
    rw [hshift]
    refine Summable.tsum_le_tsum (fun j ↦ ?_) ?_ (heven_sum.mul_left _)
    · rw [fellerTerm_apply α (Nat.succ_le_succ (Nat.zero_le j)) x₀ hx.le ξ,
        Nat.succ_sub_one, Nat.succ_eq_add_one]
      have hexp_le : Real.exp (-x₀ * fellerMu α ξ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      have hj_ne : (j ! : ℝ) ≠ 0 := by positivity
      have hj1_ne : ((j + 1)! : ℝ) ≠ 0 := by positivity
      have hβ_p : fellerBeta α ξ ^ j ≠ 0 := by positivity
      have hpow_w : (2 * w) ^ (2 * j) =
          2 ^ (2 * j) * (x * x₀ * fellerMu α ξ / fellerBeta α ξ) ^ j := by
        rw [mul_pow, pow_mul w 2 j, hw_sq]
      have hterm_eq : (x₀ * fellerMu α ξ) ^ (j + 1) / ((j + 1)! : ℝ) *
          Real.exp (-x₀ * fellerMu α ξ) *
          (x ^ j * Real.exp (-x / fellerBeta α ξ) / (fellerBeta α ξ ^ (j + 1) * (j ! : ℝ))) /
          x₀ =
          Real.exp (-x₀ * fellerMu α ξ) *
            ((fellerMu α ξ / fellerBeta α ξ) * Real.exp (-x / fellerBeta α ξ) *
              ((x * x₀ * fellerMu α ξ / fellerBeta α ξ) ^ j /
                ((j ! : ℝ) * ((j + 1)! : ℝ)))) := by
        rw [pow_succ, pow_succ, mul_pow, div_pow, mul_pow, mul_pow]
        field_simp [hx₀.ne', hβ.ne', hj_ne, hj1_ne, hβ_p]
      rw [hterm_eq, hpow_w]
      have hle_j : (x * x₀ * fellerMu α ξ / fellerBeta α ξ) ^ j / ((j ! : ℝ) * ((j + 1)! : ℝ)) ≤
          2 ^ (2 * j) * (x * x₀ * fellerMu α ξ / fellerBeta α ξ) ^ j / ((2 * j)! : ℝ) := by
        have hfb : ((2 * j)! : ℝ) ≤ (2 : ℝ) ^ (2 * j) * ((j ! : ℝ) * ((j + 1)! : ℝ)) := by
          exact_mod_cast hfac_bound j
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc
          (x * x₀ * fellerMu α ξ / fellerBeta α ξ) ^ j * ((2 * j)! : ℝ)
            ≤ (x * x₀ * fellerMu α ξ / fellerBeta α ξ) ^ j *
                ((2 : ℝ) ^ (2 * j) * ((j ! : ℝ) * ((j + 1)! : ℝ))) :=
              mul_le_mul_of_nonneg_left hfb (by positivity)
          _ = 2 ^ (2 * j) * (x * x₀ * fellerMu α ξ / fellerBeta α ξ) ^ j *
                ((j ! : ℝ) * ((j + 1)! : ℝ)) := by ring
      calc
        Real.exp (-x₀ * fellerMu α ξ) * ((fellerMu α ξ / fellerBeta α ξ) *
            Real.exp (-x / fellerBeta α ξ) *
            ((x * x₀ * fellerMu α ξ / fellerBeta α ξ) ^ j / ((j ! : ℝ) * ((j + 1)! : ℝ))))
          ≤ 1 * ((fellerMu α ξ / fellerBeta α ξ) * Real.exp (-x / fellerBeta α ξ) *
              (2 ^ (2 * j) * (x * x₀ * fellerMu α ξ / fellerBeta α ξ) ^ j / ((2 * j)! : ℝ))) :=
            mul_le_mul hexp_le (mul_le_mul_of_nonneg_left hle_j (by positivity))
              (by positivity) zero_le_one
        _ = _ := by ring
    · exact (summable_nat_add_iff 1).mpr (hsum.summable.div_const x₀)
  have h1 : ∑' l : ℕ, fellerTerm α l x₀ x ξ / x₀ ≤
      (fellerMu α ξ / fellerBeta α ξ) * Real.exp (-x / fellerBeta α ξ + 2 * w) := by
    refine hser_le.trans ?_
    rw [mul_assoc, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left heven_le (Real.exp_pos _).le)
      (by positivity)
  refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  have hw_le : 2 * w ≤ (x / 2) / fellerBeta α ξ := by
    have hμ_le := fellerMu_le_const_div_fellerBeta α hξ hξΛ
    have harg_le : x * x₀ * fellerMu α ξ / fellerBeta α ξ ≤ (x / (4 * fellerBeta α ξ)) ^ 2 := by
      have h1 : x * x₀ * fellerMu α ξ ≤ x * (x / (16 * C)) * (C / fellerBeta α ξ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hx₀_le hx.le) hμ_le hμ.le (by positivity)
      calc
        x * x₀ * fellerMu α ξ / fellerBeta α ξ
          ≤ (x * (x / (16 * C)) * (C / fellerBeta α ξ)) / fellerBeta α ξ :=
            div_le_div_of_nonneg_right h1 hβ.le
        _ = (x / (4 * fellerBeta α ξ)) ^ 2 := by field_simp [hC.ne', hβ.ne']; ring
    have hw_bound : w ≤ x / (4 * fellerBeta α ξ) := by
      dsimp only [w]
      calc
        Real.sqrt (x * x₀ * fellerMu α ξ / fellerBeta α ξ)
          ≤ Real.sqrt ((x / (4 * fellerBeta α ξ)) ^ 2) := Real.sqrt_le_sqrt harg_le
        _ = x / (4 * fellerBeta α ξ) := Real.sqrt_sq (by positivity)
    linarith [show 2 * (x / (4 * fellerBeta α ξ)) = (x / 2) / fellerBeta α ξ by ring]
  linarith [show -x / fellerBeta α ξ + 2 * w = -(x / fellerBeta α ξ) + 2 * w by ring,
    show -(x / 2) / fellerBeta α ξ = -(x / fellerBeta α ξ) + (x / 2) / fellerBeta α ξ by ring]

/-- Continuity of $t \mapsto f(x_0, x; t)$ on $(0, \infty)$ for $x_0 > 0$ and $x > 0$. -/
theorem continuousOn_fellerRegularDensity_t (α : ℝ) {x₀ x : ℝ} (hx₀ : 0 < x₀) (hx : 0 < x) :
    ContinuousOn (fun t ↦ fellerRegularDensity α x₀ x t) (Set.Ioi 0) := by
  have hcont : ContinuousOn
      (fun t ↦ Real.exp (-x₀ * fellerMu α t - x / fellerBeta α t) *
        Real.sqrt (x₀ * fellerMu α t / (x * fellerBeta α t)) *
        Real.besselI 1 (2 * Real.sqrt (x * x₀ * fellerMu α t / fellerBeta α t)))
      (Set.Ioi 0) := by
    have hμ := continuousOn_fellerMu α
    have hβ := continuousOn_fellerBeta α
    have h1 : ContinuousOn (fun t ↦ Real.exp (-x₀ * fellerMu α t - x / fellerBeta α t))
        (Set.Ioi 0) :=
      Real.continuous_exp.comp_continuousOn ((continuousOn_const.mul hμ).sub
        (continuousOn_const.div hβ fun t ht ↦ fellerBeta_ne_zero α ht))
    have h2 : ContinuousOn (fun t ↦ Real.sqrt (x₀ * fellerMu α t / (x * fellerBeta α t)))
        (Set.Ioi 0) :=
      Real.continuous_sqrt.comp_continuousOn ((continuousOn_const.mul hμ).div
        (continuousOn_const.mul hβ) fun t ht ↦ mul_ne_zero hx.ne' (fellerBeta_ne_zero α ht))
    have h3 : ContinuousOn
        (fun t ↦ Real.besselI 1 (2 * Real.sqrt (x * x₀ * fellerMu α t / fellerBeta α t)))
        (Set.Ioi 0) := by
      have hB : Continuous (Real.besselI 1) := by
        simpa only [Nat.cast_one] using Real.continuous_besselI_natCast 1
      exact hB.comp_continuousOn (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
        ((continuousOn_const.mul hμ).div hβ fun t ht ↦ fellerBeta_ne_zero α ht)))
    exact (h1.mul h2).mul h3
  exact hcont.congr fun t ht ↦ fellerRegularDensity_eq_besselI α hx₀ hx ht

/-- Continuity of $x_0 \mapsto f(x_0, x; t)$ on $(0, \infty)$ for $x > 0$ and $t > 0$. -/
theorem continuousOn_fellerRegularDensity_x0 (α : ℝ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    ContinuousOn (fun x₀ ↦ fellerRegularDensity α x₀ x t) (Set.Ioi 0) := by
  have hcont : ContinuousOn
      (fun x₀ ↦ Real.exp (-x₀ * fellerMu α t - x / fellerBeta α t) *
        Real.sqrt (x₀ * fellerMu α t / (x * fellerBeta α t)) *
        Real.besselI 1 (2 * Real.sqrt (x * x₀ * fellerMu α t / fellerBeta α t)))
      (Set.Ioi 0) := by
    have h1 : ContinuousOn (fun x₀ ↦ Real.exp (-x₀ * fellerMu α t - x / fellerBeta α t))
        (Set.Ioi 0) :=
      (Real.continuous_exp.comp ((continuous_id.neg.mul continuous_const).sub
        continuous_const)).continuousOn
    have h2 : ContinuousOn (fun x₀ ↦ Real.sqrt (x₀ * fellerMu α t / (x * fellerBeta α t)))
        (Set.Ioi 0) :=
      (Real.continuous_sqrt.comp ((continuous_id.mul continuous_const).div_const _)).continuousOn
    have h3 : ContinuousOn
        (fun x₀ ↦ Real.besselI 1 (2 * Real.sqrt (x * x₀ * fellerMu α t / fellerBeta α t)))
        (Set.Ioi 0) := by
      have hB : Continuous (Real.besselI 1) := by
        simpa only [Nat.cast_one] using Real.continuous_besselI_natCast 1
      exact (hB.comp (continuous_const.mul (Real.continuous_sqrt.comp
        (((continuous_const.mul continuous_id).mul continuous_const).div_const _)))).continuousOn
    exact (h1.mul h2).mul h3
  exact hcont.congr fun x₀ hx₀ ↦ fellerRegularDensity_eq_besselI α hx₀ hx ht

/-- Monotone-cutoff convergence of $\int_0^\Lambda f(\xi)\,d\xi$ to $\int_0^\infty f(\xi)\,d\xi$ as
$\Lambda \to \infty$ for any function integrable on $(0, \infty)$. -/
theorem tendsto_integral_Ioc_atTop {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioi 0)) :
    Tendsto (fun Λ ↦ ∫ ξ in Set.Ioc 0 Λ, f ξ) atTop (𝓝 (∫ ξ in Set.Ioi (0 : ℝ), f ξ)) := by
  refine (intervalIntegral_tendsto_integral_Ioi 0 hf tendsto_id).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with Λ hΛ
  exact intervalIntegral.integral_of_le hΛ

private lemma integrableOn_inv_sqrt_Ioc {Λ : ℝ} :
    IntegrableOn (fun ξ : ℝ ↦ (Real.sqrt ξ)⁻¹) (Set.Ioc 0 Λ) := by
  have hcont : ContinuousOn (fun ξ : ℝ ↦ 2 * Real.sqrt ξ) (Set.Icc 0 Λ) :=
    (continuous_const.mul Real.continuous_sqrt).continuousOn
  have hderiv : ∀ ξ ∈ Set.Ioo 0 Λ, HasDerivAt (fun ξ : ℝ ↦ 2 * Real.sqrt ξ) (Real.sqrt ξ)⁻¹ ξ :=
    fun ξ hξ ↦ by
      have h := (Real.hasDerivAt_sqrt hξ.1.ne').const_mul 2
      have hval : 2 * (1 / (2 * Real.sqrt ξ)) = (Real.sqrt ξ)⁻¹ := by
        field_simp [Real.sqrt_ne_zero'.mpr hξ.1]
      rwa [hval] at h
  exact intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv
    (fun ξ _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _))

/-! ### Finite-Cutoff Uniform Prior and Bayes Posterior Density on $T_1$ -/

/-- Uniform cutoff prior density on $[0, \Lambda]$ for the time $T_1$ since initiation (or for the
initial population $X(0)$): $\Lambda^{-1}$ on $[0, \Lambda]$, and $0$ otherwise. -/
def uniformPriorCutoffDensity (Λ t : ℝ) : ℝ :=
  if 0 ≤ t ∧ t ≤ Λ then Λ⁻¹ else 0

/-- Definitional unfolding of `uniformPriorCutoffDensity`. -/
theorem uniformPriorCutoffDensity_def (Λ t : ℝ) :
    uniformPriorCutoffDensity Λ t = if 0 ≤ t ∧ t ≤ Λ then Λ⁻¹ else 0 := (rfl)

/-- On $[0, \Lambda]$, `uniformPriorCutoffDensity Λ t` evaluates to $\Lambda^{-1}$. -/
@[simp, grind =]
theorem uniformPriorCutoffDensity_of_mem {Λ t : ℝ} (ht0 : 0 ≤ t) (htΛ : t ≤ Λ) :
    uniformPriorCutoffDensity Λ t = Λ⁻¹ := by
  simp [uniformPriorCutoffDensity_def, ht0, htΛ]

/-- Outside $[0, \Lambda]$, `uniformPriorCutoffDensity` vanishes. -/
theorem uniformPriorCutoffDensity_of_notMem {Λ t : ℝ} (ht : ¬(0 ≤ t ∧ t ≤ Λ)) :
    uniformPriorCutoffDensity Λ t = 0 := by
  simp [uniformPriorCutoffDensity_def, ht]

/-- Nonnegativity of `uniformPriorCutoffDensity` for all $\Lambda, t \in \mathbb{R}$. -/
theorem uniformPriorCutoffDensity_nonneg (Λ t : ℝ) :
    0 ≤ uniformPriorCutoffDensity Λ t := by
  rw [uniformPriorCutoffDensity_def]
  split_ifs with h
  · exact inv_nonneg.mpr (h.1.trans h.2)
  · exact le_rfl

/-- Unit normalization of `uniformPriorCutoffDensity` on $(0, \infty)$ for $\Lambda > 0$. -/
theorem integral_uniformPriorCutoffDensity_eq_one {Λ : ℝ} (hΛ : 0 < Λ) :
    ∫ t in Set.Ioi (0 : ℝ), uniformPriorCutoffDensity Λ t = 1 := by
  have heq : Set.EqOn (uniformPriorCutoffDensity Λ) (fun _ ↦ Λ⁻¹) (Set.Ioc 0 Λ) :=
    fun t ht ↦ uniformPriorCutoffDensity_of_mem ht.1.le ht.2
  have hind : ∫ t in Set.Ioi (0 : ℝ), uniformPriorCutoffDensity Λ t =
      ∫ t in Set.Ioc (0 : ℝ) Λ, uniformPriorCutoffDensity Λ t := by
    have h1 : IntegrableOn (uniformPriorCutoffDensity Λ) (Set.Ioc 0 Λ) :=
      (integrableOn_const (C := Λ⁻¹)
        (hs := (Real.volume_Ioc.trans_lt ENNReal.ofReal_lt_top).ne)).congr_fun
        (fun t ht ↦ (heq ht).symm) measurableSet_Ioc
    have h2 : IntegrableOn (uniformPriorCutoffDensity Λ) (Set.Ioi Λ) :=
      IntegrableOn.congr_fun integrableOn_zero
        (fun t ht ↦ (uniformPriorCutoffDensity_of_notMem
          (by intro h; exact absurd (Set.mem_Ioi.mp ht) (not_lt.mpr h.2))).symm)
        measurableSet_Ioi
    rw [← Set.Ioc_union_Ioi_eq_Ioi hΛ.le,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi h1 h2]
    have hzero : ∫ t in Set.Ioi Λ, uniformPriorCutoffDensity Λ t = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
        uniformPriorCutoffDensity_of_notMem (by intro h; exact absurd ht (not_lt.mpr h.2))
    rw [hzero, add_zero]
  rw [hind, setIntegral_congr_fun measurableSet_Ioc heq, setIntegral_const, smul_eq_mul,
    Real.volume_real_Ioc_of_le hΛ.le, sub_zero, mul_inv_cancel₀ hΛ.ne']

/-- Cutoff posterior density of $T_1$ given $X(0) = x_0 > 0$, $X(T_1) = x > 0$, and a uniform prior
on $[0, \Lambda]$:
$$f_{T_1 \mid X(T_1) = x}^{(\Lambda)}(t; x_0) =
\frac{f(x_0, x; t)}{\int_0^\Lambda f(x_0, x; \xi)\,d\xi}, \qquad 0 < t \le \Lambda.$$ -/
def cutoffPosteriorT1 (α Λ x₀ x t : ℝ) : ℝ :=
  if 0 < t ∧ t ≤ Λ then
    fellerRegularDensity α x₀ x t / ∫ ξ in Set.Ioc 0 Λ, fellerRegularDensity α x₀ x ξ
  else 0

/-- Definitional unfolding of `cutoffPosteriorT1`. -/
theorem cutoffPosteriorT1_def (α Λ x₀ x t : ℝ) :
    cutoffPosteriorT1 α Λ x₀ x t =
      if 0 < t ∧ t ≤ Λ then
        fellerRegularDensity α x₀ x t / ∫ ξ in Set.Ioc 0 Λ, fellerRegularDensity α x₀ x ξ
      else 0 := (rfl)

/-- On $(0, \Lambda]$, `cutoffPosteriorT1` equals the normalized regular transition density. -/
@[simp, grind =]
theorem cutoffPosteriorT1_of_mem (α Λ x₀ x : ℝ) {t : ℝ} (ht0 : 0 < t) (htΛ : t ≤ Λ) :
    cutoffPosteriorT1 α Λ x₀ x t =
      fellerRegularDensity α x₀ x t / ∫ ξ in Set.Ioc 0 Λ, fellerRegularDensity α x₀ x ξ := by
  simp [cutoffPosteriorT1_def, ht0, htΛ]

/-- Outside $(0, \Lambda]$, `cutoffPosteriorT1` vanishes. -/
theorem cutoffPosteriorT1_of_notMem (α Λ x₀ x : ℝ) {t : ℝ} (ht : ¬(0 < t ∧ t ≤ Λ)) :
    cutoffPosteriorT1 α Λ x₀ x t = 0 := by
  simp [cutoffPosteriorT1_def, ht]

/-- Nonnegativity of `cutoffPosteriorT1` for $x_0 \ge 0$. -/
theorem cutoffPosteriorT1_nonneg (α Λ : ℝ) {x₀ : ℝ} (hx₀ : 0 ≤ x₀) (x t : ℝ) :
    0 ≤ cutoffPosteriorT1 α Λ x₀ x t := by
  rw [cutoffPosteriorT1_def]
  split_ifs with h
  · refine div_nonneg (fellerRegularDensity_nonneg α hx₀ x h.1) ?_
    exact setIntegral_nonneg measurableSet_Ioc fun ξ hξ ↦
      fellerRegularDensity_nonneg α hx₀ x hξ.1
  · exact le_rfl

/-- Integrability of $\xi \mapsto f(x_0, x; \xi)$ on $(0, \Lambda]$ for all $\Lambda, x_0, x > 0$.
-/
theorem integrableOn_fellerRegularDensity_t_Ioc (α : ℝ) {Λ x₀ x : ℝ} (hΛ : 0 < Λ) (hx₀ : 0 < x₀)
    (hx : 0 < x) :
    IntegrableOn (fun ξ ↦ fellerRegularDensity α x₀ x ξ) (Set.Ioc 0 Λ) := by
  let C : ℝ := 1 + 2 * |α| * fellerBeta α Λ
  have hC : 0 < C := by have := fellerBeta_pos α hΛ; positivity
  let m : ℝ := min 1 (Real.exp (α * Λ))
  have hm : 0 < m := lt_min zero_lt_one (Real.exp_pos _)
  let K : ℝ := Real.exp (2 * |α| * (x₀ + Real.sqrt (x * x₀))) *
    (Real.sqrt 2 / x) * Real.sqrt (Real.sqrt (x * x₀ * C)) * Real.sqrt (2 / m)
  have hmeas : AEStronglyMeasurable (fun ξ ↦ fellerRegularDensity α x₀ x ξ)
      (volume.restrict (Set.Ioc 0 Λ)) :=
    ((continuousOn_fellerRegularDensity_t α hx₀ hx).mono
      Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
  refine (integrableOn_inv_sqrt_Ioc.const_mul K).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
  have hξ_pos : 0 < ξ := hξ.1
  have hξ_le : ξ ≤ Λ := hξ.2
  have hμ := fellerMu_pos α hξ_pos
  have hβ := fellerBeta_pos α hξ_pos
  have hnn := fellerRegularDensity_nonneg α hx₀.le x hξ_pos
  rw [Real.norm_eq_abs, abs_of_nonneg hnn, fellerRegularDensity_eq_besselI α hx₀ hx hξ_pos]
  let w : ℝ := Real.sqrt (x * x₀ * fellerMu α ξ / fellerBeta α ξ)
  have hw_pos : 0 < w := by dsimp only [w]; positivity
  have hB : Real.besselI 1 (2 * w) ≤ 2 * Real.exp (2 * w) / Real.sqrt (2 * w) :=
    besselI_one_le_two_exp_div_sqrt (by positivity)
  have hsq_eq : Real.sqrt (x₀ * fellerMu α ξ / (x * fellerBeta α ξ)) = w / x := by
    rw [eq_div_iff hx.ne']
    have hmul : Real.sqrt (x₀ * fellerMu α ξ / (x * fellerBeta α ξ)) * Real.sqrt (x ^ 2) = w := by
      rw [← Real.sqrt_mul (by positivity)]
      dsimp only [w]
      congr 1
      field_simp [hx.ne', hβ.ne']
    rwa [Real.sqrt_sq hx.le] at hmul
  have hpre_le : Real.sqrt (x₀ * fellerMu α ξ / (x * fellerBeta α ξ)) * Real.besselI 1 (2 * w) ≤
      (Real.sqrt 2 / x) * Real.sqrt w * Real.exp (2 * w) := by
    rw [hsq_eq]
    have h1 := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ w / x)
    refine h1.trans_eq ?_
    have hsqrt_w : w / Real.sqrt (2 * w) = Real.sqrt w / Real.sqrt 2 := by
      have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
      have hsw : Real.sqrt w ≠ 0 := Real.sqrt_ne_zero'.mpr hw_pos
      rw [Real.sqrt_mul zero_le_two, div_eq_div_iff (mul_ne_zero hs2 hsw) hs2]
      calc
        w * Real.sqrt 2 = Real.sqrt w * Real.sqrt w * Real.sqrt 2 := by
          rw [Real.mul_self_sqrt hw_pos.le]
        _ = Real.sqrt w * (Real.sqrt 2 * Real.sqrt w) := by ring
    calc
      w / x * (2 * Real.exp (2 * w) / Real.sqrt (2 * w))
        = (2 / x) * (w / Real.sqrt (2 * w)) * Real.exp (2 * w) := by ring
      _ = (2 / x) * (Real.sqrt w / Real.sqrt 2) * Real.exp (2 * w) := by rw [hsqrt_w]
      _ = (2 / Real.sqrt 2 / x) * Real.sqrt w * Real.exp (2 * w) := by ring
      _ = (Real.sqrt 2 / x) * Real.sqrt w * Real.exp (2 * w) := by
          rw [show (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 by
            rw [div_eq_iff (Real.sqrt_ne_zero'.mpr zero_lt_two), Real.mul_self_sqrt zero_le_two]]
  have hμ_le := fellerMu_le_const_div_fellerBeta α hξ_pos hξ_le
  have hw_le : w ≤ Real.sqrt (x * x₀ * C) / fellerBeta α ξ := by
    have harg : x * x₀ * fellerMu α ξ / fellerBeta α ξ ≤ x * x₀ * C / fellerBeta α ξ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hμ_le (by positivity : 0 ≤ x * x₀)
      calc
        x * x₀ * fellerMu α ξ / fellerBeta α ξ
          ≤ x * x₀ * (C / fellerBeta α ξ) / fellerBeta α ξ :=
            div_le_div_of_nonneg_right h1 hβ.le
        _ = x * x₀ * C / fellerBeta α ξ ^ 2 := by ring
    calc
      w ≤ Real.sqrt (x * x₀ * C / fellerBeta α ξ ^ 2) := Real.sqrt_le_sqrt harg
      _ = Real.sqrt (x * x₀ * C) / fellerBeta α ξ := by
          rw [Real.sqrt_div (by positivity), Real.sqrt_sq hβ.le]
  have hβ_le : (fellerBeta α ξ)⁻¹ ≤ (2 / m) * ξ⁻¹ := by
    have hlin := fellerBeta_ge_linear_Ioc α hξ_pos hξ_le
    rw [inv_le_iff_one_le_mul₀ hβ]
    calc
      1 = (2 / m) * (m / 2) := by field_simp [hm.ne']
      _ = (2 / m) * ξ⁻¹ * ((m / 2) * ξ) := by field_simp [hξ_pos.ne']
      _ ≤ (2 / m) * ξ⁻¹ * fellerBeta α ξ :=
          mul_le_mul_of_nonneg_left hlin (by positivity)
  have hsqrt_w_le : Real.sqrt w ≤ Real.sqrt (Real.sqrt (x * x₀ * C)) * Real.sqrt (2 / m) *
      (Real.sqrt ξ)⁻¹ := by
    calc
      Real.sqrt w ≤ Real.sqrt (Real.sqrt (x * x₀ * C) * (fellerBeta α ξ)⁻¹) := by
        rw [← div_eq_mul_inv]; exact Real.sqrt_le_sqrt hw_le
      _ ≤ Real.sqrt (Real.sqrt (x * x₀ * C) * ((2 / m) * ξ⁻¹)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hβ_le (Real.sqrt_nonneg _))
      _ = Real.sqrt (Real.sqrt (x * x₀ * C)) * Real.sqrt (2 / m) * (Real.sqrt ξ)⁻¹ := by
        rw [Real.sqrt_mul (Real.sqrt_nonneg _), Real.sqrt_mul (by positivity : 0 ≤ 2 / m),
          Real.sqrt_inv]
        ring
  have hexp_le : Real.exp (-x₀ * fellerMu α ξ - x / fellerBeta α ξ + 2 * w) ≤
      Real.exp (2 * |α| * (x₀ + Real.sqrt (x * x₀))) := by
    refine Real.exp_le_exp.mpr ?_
    have hsub := fellerMu_sub_inv_fellerBeta α hξ_pos
    have hμ_ge : (fellerBeta α ξ)⁻¹ - 2 * |α| ≤ fellerMu α ξ := by
      have : α ≥ -|α| := neg_abs_le α
      linarith
    have hw_exp_le : w ≤ Real.sqrt (x * x₀) * ((fellerBeta α ξ)⁻¹ + |α|) := by
      have hμ_sq : fellerMu α ξ / fellerBeta α ξ ≤ ((fellerBeta α ξ)⁻¹ + |α|) ^ 2 := by
        have h1 : fellerMu α ξ = (fellerBeta α ξ)⁻¹ + 2 * α := by linarith
        rw [h1]
        have h2 : ((fellerBeta α ξ)⁻¹ + 2 * α) / fellerBeta α ξ ≤
            ((fellerBeta α ξ)⁻¹ + |α|) ^ 2 := by
          have ha_le : α ≤ |α| := le_abs_self α
          have hsq : ((fellerBeta α ξ)⁻¹ + |α|) ^ 2 =
              (fellerBeta α ξ)⁻¹ ^ 2 + 2 * |α| / fellerBeta α ξ + |α| ^ 2 := by ring
          rw [hsq, add_div, sq, ← div_eq_mul_inv]
          have h3 : 2 * α / fellerBeta α ξ ≤ 2 * |α| / fellerBeta α ξ :=
            div_le_div_of_nonneg_right (by linarith) hβ.le
          linarith [sq_nonneg |α|]
        exact h2
      have harg2 : x * x₀ * fellerMu α ξ / fellerBeta α ξ ≤
          (Real.sqrt (x * x₀) * ((fellerBeta α ξ)⁻¹ + |α|)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        calc
          x * x₀ * fellerMu α ξ / fellerBeta α ξ
            = x * x₀ * (fellerMu α ξ / fellerBeta α ξ) := by ring
          _ ≤ x * x₀ * ((fellerBeta α ξ)⁻¹ + |α|) ^ 2 :=
            mul_le_mul_of_nonneg_left hμ_sq (by positivity)
      calc
        w ≤ Real.sqrt ((Real.sqrt (x * x₀) * ((fellerBeta α ξ)⁻¹ + |α|)) ^ 2) :=
          Real.sqrt_le_sqrt harg2
        _ = Real.sqrt (x * x₀) * ((fellerBeta α ξ)⁻¹ + |α|) :=
          Real.sqrt_sq (by positivity)
    have hsq_nonneg : 0 ≤ (Real.sqrt x - Real.sqrt x₀) ^ 2 / fellerBeta α ξ := by positivity
    have hsqrt_prod : Real.sqrt (x * x₀) = Real.sqrt x * Real.sqrt x₀ :=
      Real.sqrt_mul hx.le x₀
    have hsq_id : (Real.sqrt x - Real.sqrt x₀) ^ 2 = x - 2 * Real.sqrt (x * x₀) + x₀ := by
      rw [sub_sq, Real.sq_sqrt hx.le, Real.sq_sqrt hx₀.le, hsqrt_prod]; ring
    have hmain : -x₀ * fellerMu α ξ - x / fellerBeta α ξ + 2 * w ≤
        -(Real.sqrt x - Real.sqrt x₀) ^ 2 / fellerBeta α ξ +
          2 * |α| * (x₀ + Real.sqrt (x * x₀)) := by
      have h1 : -x₀ * fellerMu α ξ ≤ -x₀ * ((fellerBeta α ξ)⁻¹ - 2 * |α|) :=
        by nlinarith
      have h2 : 2 * w ≤ 2 * (Real.sqrt (x * x₀) * ((fellerBeta α ξ)⁻¹ + |α|)) := by linarith
      have hid1 : -x₀ * ((fellerBeta α ξ)⁻¹ - 2 * |α|) =
          -x₀ / fellerBeta α ξ + 2 * |α| * x₀ := by
        rw [div_eq_mul_inv]; ring
      have hid2 : -(Real.sqrt x - Real.sqrt x₀) ^ 2 / fellerBeta α ξ =
          -x₀ / fellerBeta α ξ - x / fellerBeta α ξ +
            2 * Real.sqrt (x * x₀) / fellerBeta α ξ := by
        rw [hsq_id]; ring
      have hid3 : 2 * (Real.sqrt (x * x₀) * ((fellerBeta α ξ)⁻¹ + |α|)) =
          2 * Real.sqrt (x * x₀) / fellerBeta α ξ + 2 * |α| * Real.sqrt (x * x₀) := by
        rw [div_eq_mul_inv]; ring
      linarith
    have hneg_sq : -(Real.sqrt x - Real.sqrt x₀) ^ 2 / fellerBeta α ξ ≤ 0 := by
      rw [neg_div]; exact neg_nonpos.mpr hsq_nonneg
    linarith
  have hcomb : Real.exp (-x₀ * fellerMu α ξ - x / fellerBeta α ξ) *
      Real.sqrt (x₀ * fellerMu α ξ / (x * fellerBeta α ξ)) * Real.besselI 1 (2 * w) ≤
      Real.exp (-x₀ * fellerMu α ξ - x / fellerBeta α ξ + 2 * w) *
        ((Real.sqrt 2 / x) * Real.sqrt w) := by
    rw [mul_assoc, Real.exp_add]
    calc
      Real.exp (-x₀ * fellerMu α ξ - x / fellerBeta α ξ) *
          (Real.sqrt (x₀ * fellerMu α ξ / (x * fellerBeta α ξ)) * Real.besselI 1 (2 * w))
        ≤ Real.exp (-x₀ * fellerMu α ξ - x / fellerBeta α ξ) *
            ((Real.sqrt 2 / x) * Real.sqrt w * Real.exp (2 * w)) :=
          mul_le_mul_of_nonneg_left hpre_le (Real.exp_pos _).le
      _ = Real.exp (-x₀ * fellerMu α ξ - x / fellerBeta α ξ) * Real.exp (2 * w) *
            ((Real.sqrt 2 / x) * Real.sqrt w) := by ring
  refine hcomb.trans ?_
  calc
    Real.exp (-x₀ * fellerMu α ξ - x / fellerBeta α ξ + 2 * w) * ((Real.sqrt 2 / x) * Real.sqrt w)
      ≤ Real.exp (2 * |α| * (x₀ + Real.sqrt (x * x₀))) *
          ((Real.sqrt 2 / x) * (Real.sqrt (Real.sqrt (x * x₀ * C)) * Real.sqrt (2 / m) *
            (Real.sqrt ξ)⁻¹)) :=
        mul_le_mul hexp_le (mul_le_mul_of_nonneg_left hsqrt_w_le (by positivity))
          (by positivity) (Real.exp_pos _).le
    _ = K * (Real.sqrt ξ)⁻¹ := by dsimp only [K]; ring

/-- Strict positivity of $\int_0^\Lambda f(x_0, x; \xi)\,d\xi$ for $\Lambda, x_0, x > 0$. -/
theorem integral_fellerRegularDensity_t_Ioc_pos (α : ℝ) {Λ x₀ x : ℝ} (hΛ : 0 < Λ) (hx₀ : 0 < x₀)
    (hx : 0 < x) :
    0 < ∫ ξ in Set.Ioc 0 Λ, fellerRegularDensity α x₀ x ξ := by
  rw [integral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioc fun ξ hξ ↦
      fellerRegularDensity_nonneg α hx₀.le x hξ.1)
    (integrableOn_fellerRegularDensity_t_Ioc α hΛ hx₀ hx)]
  have hsub : Set.Ioc 0 Λ ⊆ Function.support (fun ξ ↦ fellerRegularDensity α x₀ x ξ) :=
    fun ξ hξ ↦ (fellerRegularDensity_pos α hx₀ hx hξ.1).ne'
  have hmeas_pos : 0 < (volume.restrict (Set.Ioc 0 Λ)) (Set.Ioc 0 Λ) := by
    rw [Measure.restrict_apply measurableSet_Ioc, Set.inter_self, Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  exact lt_of_lt_of_le hmeas_pos (measure_mono hsub)

/-- Equivalence of `cutoffPosteriorT1` on $(0, \Lambda]$ with the Bayes posterior ratio formed from
`fellerRegularDensity` and `uniformPriorCutoffDensity` over $(0, \infty)$. -/
theorem cutoffPosteriorT1_eq_prior_weighted (α : ℝ) {Λ x₀ x t : ℝ} (hΛ : 0 < Λ) (hx₀ : 0 < x₀)
    (hx : 0 < x) (ht0 : 0 < t) (htΛ : t ≤ Λ) :
    (fellerRegularDensity α x₀ x t * uniformPriorCutoffDensity Λ t) /
        ∫ ξ in Set.Ioi (0 : ℝ),
          fellerRegularDensity α x₀ x ξ * uniformPriorCutoffDensity Λ ξ =
      cutoffPosteriorT1 α Λ x₀ x t := by
  have hint : IntegrableOn (fun ξ ↦ fellerRegularDensity α x₀ x ξ * uniformPriorCutoffDensity Λ ξ)
      (Set.Ioi 0) := by
    have hIoc : IntegrableOn
        (fun ξ ↦ fellerRegularDensity α x₀ x ξ * uniformPriorCutoffDensity Λ ξ)
        (Set.Ioc 0 Λ) :=
      IntegrableOn.congr_fun ((integrableOn_fellerRegularDensity_t_Ioc α hΛ hx₀ hx).mul_const Λ⁻¹)
        (fun ξ hξ ↦ by rw [uniformPriorCutoffDensity_of_mem hξ.1.le hξ.2]) measurableSet_Ioc
    have hIoi : IntegrableOn
        (fun ξ ↦ fellerRegularDensity α x₀ x ξ * uniformPriorCutoffDensity Λ ξ)
        (Set.Ioi Λ) :=
      IntegrableOn.congr_fun integrableOn_zero
        (fun ξ hξ ↦ by
          rw [uniformPriorCutoffDensity_of_notMem
            (by intro h; exact absurd (Set.mem_Ioi.mp hξ) (not_lt.mpr h.2)), mul_zero])
        measurableSet_Ioi
    rw [← Set.Ioc_union_Ioi_eq_Ioi hΛ.le, integrableOn_union]
    exact ⟨hIoc, hIoi⟩
  have hden : ∫ ξ in Set.Ioi (0 : ℝ),
      fellerRegularDensity α x₀ x ξ * uniformPriorCutoffDensity Λ ξ =
      Λ⁻¹ * ∫ ξ in Set.Ioc 0 Λ, fellerRegularDensity α x₀ x ξ := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hΛ.le, setIntegral_union Set.Ioc_disjoint_Ioi_same
      measurableSet_Ioi (hint.mono_set Set.Ioc_subset_Ioi_self)
      (hint.mono_set (Set.Ioi_subset_Ioi hΛ.le))]
    have h1 : ∫ ξ in Set.Ioc 0 Λ, fellerRegularDensity α x₀ x ξ * uniformPriorCutoffDensity Λ ξ =
        Λ⁻¹ * ∫ ξ in Set.Ioc 0 Λ, fellerRegularDensity α x₀ x ξ := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun ξ hξ ↦ ?_
      rw [uniformPriorCutoffDensity_of_mem hξ.1.le hξ.2, mul_comm]
    have h2 : ∫ ξ in Set.Ioi Λ, fellerRegularDensity α x₀ x ξ * uniformPriorCutoffDensity Λ ξ =
        0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun ξ hξ ↦ by
        rw [uniformPriorCutoffDensity_of_notMem (by intro h; exact absurd hξ (not_lt.mpr h.2)),
          mul_zero]
    rw [h1, h2, add_zero]
  rw [hden, uniformPriorCutoffDensity_of_mem ht0.le htΛ, cutoffPosteriorT1_of_mem α Λ x₀ x ht0 htΛ,
    mul_comm (fellerRegularDensity α x₀ x t) Λ⁻¹,
    mul_div_mul_left _ _ (inv_ne_zero hΛ.ne')]

/-- Unit normalization of `cutoffPosteriorT1` on $(0, \infty)$ for $\Lambda, x_0, x > 0$. -/
theorem integral_cutoffPosteriorT1_eq_one (α : ℝ) {Λ x₀ x : ℝ} (hΛ : 0 < Λ) (hx₀ : 0 < x₀)
    (hx : 0 < x) :
    ∫ t in Set.Ioi (0 : ℝ), cutoffPosteriorT1 α Λ x₀ x t = 1 := by
  have hpos := integral_fellerRegularDensity_t_Ioc_pos α hΛ hx₀ hx
  have hint : IntegrableOn (cutoffPosteriorT1 α Λ x₀ x) (Set.Ioi 0) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hΛ.le, integrableOn_union]
    refine ⟨IntegrableOn.congr_fun
      ((integrableOn_fellerRegularDensity_t_Ioc α hΛ hx₀ hx).div_const _)
      (fun t ht ↦ (cutoffPosteriorT1_of_mem α Λ x₀ x ht.1 ht.2).symm) measurableSet_Ioc, ?_⟩
    exact IntegrableOn.congr_fun integrableOn_zero (fun t ht ↦ by
      simp [cutoffPosteriorT1_def, not_le.mpr (Set.mem_Ioi.mp ht)]) measurableSet_Ioi
  rw [← Set.Ioc_union_Ioi_eq_Ioi hΛ.le, setIntegral_union Set.Ioc_disjoint_Ioi_same
    measurableSet_Ioi (hint.mono_set Set.Ioc_subset_Ioi_self)
    (hint.mono_set (Set.Ioi_subset_Ioi hΛ.le))]
  have h1 : ∫ t in Set.Ioc 0 Λ, cutoffPosteriorT1 α Λ x₀ x t = 1 := by
    have heq : Set.EqOn (cutoffPosteriorT1 α Λ x₀ x)
        (fun t ↦ fellerRegularDensity α x₀ x t /
          ∫ ξ in Set.Ioc 0 Λ, fellerRegularDensity α x₀ x ξ) (Set.Ioc 0 Λ) :=
      fun t ht ↦ cutoffPosteriorT1_of_mem α Λ x₀ x ht.1 ht.2
    rw [setIntegral_congr_fun measurableSet_Ioc heq, integral_div, div_self hpos.ne']
  have h2 : ∫ t in Set.Ioi Λ, cutoffPosteriorT1 α Λ x₀ x t = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
      simp [cutoffPosteriorT1_def, not_le.mpr ht]
  rw [h1, h2, add_zero]

end Papers.arxiv_2504_19428
