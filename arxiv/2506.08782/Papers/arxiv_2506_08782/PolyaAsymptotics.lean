module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Volkov, Magnus Wiktorsson, "First
   to reach $n$ game", arXiv:2506.08782 (v4), https://arxiv.org/abs/2506.08782v4. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08782.PolyaModel
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

import Papers.arxiv_2506_08782.ConstantAsymptotics
import PaperLib.Combinatorics.Enumerative.CentralBinomialAsymptotics
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Asymptotic Distribution and Symmetric Profit Expansion in Pólya's Urn Model

This module formalizes the limiting score density $f_\zeta$, the limiting law `polyaLimitMeasure`,
convergence in distribution of $\tilde Z_n / n$ to $\zeta$ and of $\mathbb{E}|Z_n| / n$ to
$\int_{-1}^1 |x| f_\zeta(x)\,dx$, and the fixed-$r$ ($r \ge 2$, $N_1 = N_2 = r$, $n \to \infty$)
symmetric Pólya expected winning profit identities and $2/\sqrt{\pi r} + O(r^{-1})$ and
$2n/\sqrt{\pi r} + O(n/r)$ expansions from Section 3 (`lines 177–227`) of Volkov and Wiktorsson,
*First to reach $n$ game* (`arXiv:2506.08782v4`).

## Main declarations

- `Papers.arxiv_2506_08782.polyaLimitDensity`, `polyaLimitDensity_nonneg`,
  `polyaLimitDensity_of_Ioo_zero_one`, `integral_polyaLimitDensity_zero_one`,
  `integral_polyaLimitDensity_neg_one_one`: limiting normalized score density $f_\zeta$.
- `Papers.arxiv_2506_08782.polyaLimitMeasure`, `isProbabilityMeasure_polyaLimitMeasure`,
  `polyaLimitMeasure_real_Ioo_zero_one`: limiting probability law on `ℝ` and its $(0, 1)$ mass.
- `Papers.arxiv_2506_08782.tendstoInDistribution_polyaUrnMeasure_netProfit_div_n`,
  `abs_netProfit_div_le_one`, `tendsto_polyaUrnMeasure_expected_abs_netProfit_div_n`: convergence in
  distribution of $\tilde Z_n / n$ under `polyaUrnMeasure N₁ N₂ n` to `polyaLimitMeasure N₁ N₂`,
  uniform bound $|Z_n / n| \le 1$, and convergence of $\mathbb{E}|Z_n| / n$ as $n \to \infty$.
- `Papers.arxiv_2506_08782.integral_abs_mul_polyaLimitDensity_symm`,
  `factorial_ratio_mul_integral_eq`, `isBigO_polya_symm_expected_win_sub`,
  `tendsto_integral_abs_mul_polyaLimitDensity_symm_mul_sqrt`,
  `tendsto_polyaUrnMeasure_symm_expected_abs_netProfit_div_n`,
  `isBigO_limUnder_polyaUrnMeasure_symm_expected_abs_sub`,
  `exists_bound_polyaUrnMeasure_symm_expected_abs_netProfit`: fixed-$r$ ($r \ge 2$,
  $N_1 = N_2 = r$, $n \to \infty$) symmetric Pólya Remark identities, $O(r^{-1})$ error estimates,
  and $2n / \sqrt{\pi r} + O(n/r)$ expected winning profit expansion.
- `Papers.arxiv_2506_08782.exists_nondegenerate_polyaAsymptotics_witness`: non-vacuity witness
  at $N_1 = 2, N_2 = 1$.

## Axioms

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2506_08782

open Asymptotics Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators BoundedContinuousFunction ENNReal Interval

/-! ### Limiting normalized score density and probability measure -/

section PolyaLimitDistribution

/-- Limiting normalized score density $f_\zeta(x)$ on $(-1, 1)$ in Pólya's urn model. -/
@[expose] noncomputable def polyaLimitDensity (N₁ N₂ x : ℝ) : ℝ :=
  if |x| < 1 then
    (Real.Gamma (N₁ + N₂) / (Real.Gamma N₁ * Real.Gamma N₂ * (2 - |x|) ^ (N₁ + N₂))) *
      (if 0 ≤ x then (1 - |x|) ^ (N₂ - 1) else (1 - |x|) ^ (N₁ - 1))
  else 0

/-- Definitional expansion of `polyaLimitDensity`. -/
theorem polyaLimitDensity_def (N₁ N₂ x : ℝ) :
    polyaLimitDensity N₁ N₂ x =
      if |x| < 1 then
        (Real.Gamma (N₁ + N₂) / (Real.Gamma N₁ * Real.Gamma N₂ * (2 - |x|) ^ (N₁ + N₂))) *
          (if 0 ≤ x then (1 - |x|) ^ (N₂ - 1) else (1 - |x|) ^ (N₁ - 1))
      else 0 := rfl

/-- Nonnegativity of `polyaLimitDensity N₁ N₂ x` for $N_1, N_2 > 0$. -/
theorem polyaLimitDensity_nonneg {N₁ N₂ : ℝ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (x : ℝ) :
    0 ≤ polyaLimitDensity N₁ N₂ x := by
  rw [polyaLimitDensity_def]
  have hg1 := Real.Gamma_pos_of_pos hN₁
  have hg2 := Real.Gamma_pos_of_pos hN₂
  have hg12 := Real.Gamma_pos_of_pos (add_pos hN₁ hN₂)
  split_ifs with hx h0 <;> [skip; skip; exact le_rfl] <;>
    exact mul_nonneg (div_nonneg hg12.le (mul_nonneg (mul_nonneg hg1.le hg2.le)
      (Real.rpow_nonneg (by linarith) _))) (Real.rpow_nonneg (by linarith) _)

/-- Evaluation of `polyaLimitDensity N₁ N₂ x` on $(0, 1)$. -/
theorem polyaLimitDensity_of_Ioo_zero_one {N₁ N₂ x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    polyaLimitDensity N₁ N₂ x =
      (Real.Gamma (N₁ + N₂) / (Real.Gamma N₁ * Real.Gamma N₂)) *
        ((1 - x) ^ (N₂ - 1) / (2 - x) ^ (N₁ + N₂)) := by
  have habs : |x| = x := abs_of_pos hx0
  rw [polyaLimitDensity_def, ite_eq_left_iff.mpr (fun h ↦ (h (by rwa [habs])).elim),
    ite_eq_left_iff.mpr (fun h ↦ (h hx0.le).elim), habs]; ring

private lemma polyaLimitDensity_neg_of_pos (N₁ N₂ : ℝ) {x : ℝ} (hx : 0 < x) :
    polyaLimitDensity N₁ N₂ (-x) = polyaLimitDensity N₂ N₁ x := by
  rw [polyaLimitDensity_def, polyaLimitDensity_def, abs_neg]
  by_cases hx1 : |x| < 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hx1).elim), ite_eq_left_iff.mpr (fun h ↦ (h hx1).elim),
      ite_eq_right_iff.mpr (fun h ↦ by linarith), ite_eq_left_iff.mpr (fun h ↦ (h hx.le).elim),
      add_comm N₁ N₂, mul_comm (Real.Gamma N₁)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hx1 h).elim), ite_eq_right_iff.mpr (fun h ↦ (hx1 h).elim)]

/-- The integral of `polyaLimitDensity N₁ N₂` over $[0, 1]$ equals the Pólya win integral. -/
theorem integral_polyaLimitDensity_zero_one (N₁ N₂ : ℝ) :
    ∫ x in (0 : ℝ)..1, polyaLimitDensity N₁ N₂ x =
      (Real.Gamma (N₁ + N₂) / (Real.Gamma N₁ * Real.Gamma N₂)) *
        ∫ x in (0 : ℝ)..1, (1 - x) ^ (N₂ - 1) / (2 - x) ^ (N₁ + N₂) := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [volume.ae_ne (1 : ℝ)] with x hx1 hx_mem
  rw [Set.uIoc_of_le zero_le_one] at hx_mem
  exact polyaLimitDensity_of_Ioo_zero_one hx_mem.1 (lt_of_le_of_ne hx_mem.2 hx1)

private lemma measurable_polyaLimitDensity (N₁ N₂ : ℝ) : Measurable (polyaLimitDensity N₁ N₂) := by
  rw [show polyaLimitDensity N₁ N₂ = fun x ↦
    if |x| < 1 then
      (Real.Gamma (N₁ + N₂) / (Real.Gamma N₁ * Real.Gamma N₂ * (2 - |x|) ^ (N₁ + N₂))) *
        (if 0 ≤ x then (1 - |x|) ^ (N₂ - 1) else (1 - |x|) ^ (N₁ - 1))
    else 0 from funext (polyaLimitDensity_def N₁ N₂)]
  exact Measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const)
    ((measurable_const.div (measurable_const.mul
      ((measurable_const.sub continuous_abs.measurable).pow_const _))).mul
      (Measurable.ite (measurableSet_le measurable_const measurable_id)
        ((measurable_const.sub continuous_abs.measurable).pow_const _)
        ((measurable_const.sub continuous_abs.measurable).pow_const _)))
    measurable_const

private lemma integrable_polyaLimitDensity {N₁ N₂ : ℝ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) :
    Integrable (polyaLimitDensity N₁ N₂) volume := by
  have hN₁_pos : 0 < N₁ := by linarith
  have hN₂_pos : 0 < N₂ := by linarith
  let C : ℝ := Real.Gamma (N₁ + N₂) / (Real.Gamma N₁ * Real.Gamma N₂)
  have hC_pos : 0 < C := div_pos (Real.Gamma_pos_of_pos (by linarith))
    (mul_pos (Real.Gamma_pos_of_pos hN₁_pos) (Real.Gamma_pos_of_pos hN₂_pos))
  have hint_ind : Integrable ((Ioo (-1 : ℝ) 1).indicator (fun _ ↦ C)) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const (by simp))
  refine Integrable.mono' hint_ind
    (measurable_polyaLimitDensity N₁ N₂).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (polyaLimitDensity_nonneg hN₁_pos hN₂_pos x)]
  by_cases hx : |x| < 1
  · rw [indicator_of_mem (abs_lt.mp hx), polyaLimitDensity_def,
      ite_eq_left_iff.mpr (fun h ↦ (h hx).elim)]
    have hfrac :
        Real.Gamma (N₁ + N₂) / (Real.Gamma N₁ * Real.Gamma N₂ * (2 - |x|) ^ (N₁ + N₂)) ≤ C := by
      rw [div_mul_eq_div_div]
      exact div_le_self hC_pos.le (Real.one_le_rpow (by linarith) (by linarith))
    refine (mul_le_mul hfrac ?_ ?_ hC_pos.le).trans_eq (mul_one C)
    · split_ifs <;> exact Real.rpow_le_one (by linarith) (by linarith [abs_nonneg x]) (by linarith)
    · split_ifs <;> exact Real.rpow_nonneg (by linarith) _
  · rw [indicator_of_notMem (fun hm ↦ hx (abs_lt.mpr hm)), polyaLimitDensity_def,
      ite_eq_right_iff.mpr (fun h ↦ (hx h).elim)]

/-- Limiting probability measure of the normalized net profit $\tilde Z_n / n$ in Pólya's urn
model, given by Lebesgue measure weighted by `polyaLimitDensity N₁ N₂`. -/
@[expose] noncomputable def polyaLimitMeasure (N₁ N₂ : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (polyaLimitDensity N₁ N₂ x))

/-- Definitional expansion of `polyaLimitMeasure`. -/
theorem polyaLimitMeasure_def (N₁ N₂ : ℝ) :
    polyaLimitMeasure N₁ N₂ =
      volume.withDensity (fun x ↦ ENNReal.ofReal (polyaLimitDensity N₁ N₂ x)) := rfl

private lemma integral_polyaLimitMeasure_eq_interval {N₁ N₂ : ℝ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (g : ℝ → ℝ) :
    ∫ x, g x ∂polyaLimitMeasure N₁ N₂ =
      ∫ x in (-1 : ℝ)..1, polyaLimitDensity N₁ N₂ x * g x := by
  have hmeas_wd : Measurable (fun x ↦ ENNReal.ofReal (polyaLimitDensity N₁ N₂ x)) :=
    ENNReal.measurable_ofReal.comp (measurable_polyaLimitDensity N₁ N₂)
  rw [polyaLimitMeasure_def, integral_withDensity_eq_integral_toReal_smul hmeas_wd
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (polyaLimitDensity_nonneg hN₁ hN₂ x), smul_eq_mul]
  by_cases hx : x ∈ Ioc (-1 : ℝ) 1
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx, polyaLimitDensity_def,
      ite_eq_right_iff.mpr (fun hlt ↦ (hx ⟨(abs_lt.mp hlt).1, (abs_lt.mp hlt).2.le⟩).elim),
      zero_mul]

private lemma integral_cov_upper_weighted {N₁ N₂ : ℝ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂)
    {h : ℝ → ℝ} (hh : Continuous h) :
    ∫ x in (0 : ℝ)..1, ((1 - x) ^ (N₂ - 1) / (2 - x) ^ (N₁ + N₂)) * h (1 / (2 - x)) =
      ∫ θ in (1 / 2 : ℝ)..1, θ ^ (N₁ - 1) * (1 - θ) ^ (N₂ - 1) * h θ := by
  let f : ℝ → ℝ := fun θ ↦ θ ^ (N₁ - 1) * (1 - θ) ^ (N₂ - 1) * h θ
  let F : ℝ → ℝ := fun θ ↦ ∫ u in (1 / 2 : ℝ)..θ, f u
  let g : ℝ → ℝ := fun x ↦ 1 / (2 - x)
  have hf_cont : Continuous f :=
    ((continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).mul
      ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr (by linarith))).mul hh
  have hcomp_deriv :
      ∀ x ∈ ([[(0 : ℝ), 1]] : Set ℝ),
        HasDerivAt (F ∘ g) (((1 - x) ^ (N₂ - 1) / (2 - x) ^ (N₁ + N₂)) * h (1 / (2 - x))) x := by
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    have h2x_pos : 0 < 2 - x := by linarith [hx.2]
    have hg : HasDerivAt g (1 / (2 - x) ^ 2) x := by
      convert ((hasDerivAt_id x).const_sub (2 : ℝ)).inv h2x_pos.ne' using 1
      · ext t; simp [g]
      · dsimp; field_simp
    convert (intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable _ _)
      hf_cont.stronglyMeasurable.stronglyMeasurableAtFilter hf_cont.continuousAt).comp x hg using 1
    dsimp only [f, g]
    rw [show 1 - 1 / (2 - x) = (1 - x) / (2 - x) by field_simp; ring, one_div,
      Real.inv_rpow h2x_pos.le, Real.div_rpow (by linarith [hx.2]) h2x_pos.le]
    have hpow : (2 - x) ^ (N₁ - 1) * (2 - x) ^ (N₂ - 1) * (2 - x) ^ 2 = (2 - x) ^ (N₁ + N₂) := by
      rw [show (2 - x) ^ (2 : ℕ) = (2 - x) ^ (2 : ℝ) by norm_cast,
        ← Real.rpow_add h2x_pos, ← Real.rpow_add h2x_pos]; congr 1; ring
    rw [← hpow]; field_simp [(Real.rpow_pos_of_pos h2x_pos _).ne', h2x_pos.ne']
  have hint_lhs : IntervalIntegrable
      (fun x : ℝ ↦ ((1 - x) ^ (N₂ - 1) / (2 - x) ^ (N₁ + N₂)) * h (1 / (2 - x))) volume 0 1 :=
    ((ContinuousOn.div
      ((ContinuousOn.sub continuousOn_const continuousOn_id).rpow_const
        fun _ _ ↦ Or.inr (by linarith))
      ((ContinuousOn.sub continuousOn_const continuousOn_id).rpow_const
        fun _ _ ↦ Or.inr (by linarith))
      fun x hx ↦ (Real.rpow_pos_of_pos (by dsimp; linarith [hx.2]) _).ne').mul
      (hh.comp_continuousOn (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
        fun x hx ↦ by dsimp; linarith [hx.2]))).intervalIntegrable_of_Icc zero_le_one
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp_deriv hint_lhs]
  simp only [Function.comp_apply, F, f, g]; norm_num

private lemma integral_beta_comp_limitMap_eq {N₁ N₂ : ℝ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂)
    (f : ℝ →ᵇ ℝ) :
    ∫ p, f ((2 * p - 1) / max p (1 - p)) ∂betaMeasure N₁ N₂ =
      ∫ x, f x ∂polyaLimitMeasure N₁ N₂ := by
  have hN₁_pos : 0 < N₁ := by linarith
  have hN₂_pos : 0 < N₂ := by linarith
  let φ : ℝ → ℝ := fun p ↦ (2 * p - 1) / max p (1 - p)
  have hφ_cont : Continuous φ :=
    ((continuous_const.mul continuous_id).sub continuous_const).div
      (continuous_id.max (continuous_const.sub continuous_id)) fun p ↦ by
        rcases le_total p (1 - p) with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; linarith
  have hφ_inv : ∀ x ∈ Icc (0 : ℝ) 1, φ (1 / (2 - x)) = x := fun x hx ↦ by
    have h2x : 0 < 2 - x := by linarith [hx.2]
    have hge : 1 - 1 / (2 - x) ≤ 1 / (2 - x) := by
      rw [sub_le_iff_le_add, ← two_mul, mul_one_div, le_div_iff₀ h2x]; linarith [hx.1]
    dsimp only [φ]; rw [max_eq_left hge]; field_simp [h2x.ne']; ring
  have hint_prod : Integrable (fun x ↦ polyaLimitDensity N₁ N₂ x * f x) volume :=
    Integrable.mono' ((integrable_polyaLimitDensity hN₁ hN₂).mul_const ‖f‖)
      ((measurable_polyaLimitDensity N₁ N₂).mul f.continuous.measurable).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (polyaLimitDensity_nonneg hN₁_pos hN₂_pos x)]
        exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x)
          (polyaLimitDensity_nonneg hN₁_pos hN₂_pos x))
  rw [integral_polyaLimitMeasure_eq_interval hN₁_pos hN₂_pos,
    ← intervalIntegral.integral_add_adjacent_intervals (hint_prod.intervalIntegrable (a := -1) (b :=
      0))
      (hint_prod.intervalIntegrable (a := 0) (b := 1))]
  have hfφ_cont : Continuous (fun θ : ℝ ↦ f (φ θ)) := f.continuous.comp hφ_cont
  have hfnφ_cont : Continuous (fun θ : ℝ ↦ f (-φ θ)) := f.continuous.comp hφ_cont.neg
  have hupper : ∫ x in (0 : ℝ)..1, polyaLimitDensity N₁ N₂ x * f x = (1 / beta N₁ N₂) *
      ∫ θ in (1 / 2 : ℝ)..1, θ ^ (N₁ - 1) * (1 - θ) ^ (N₂ - 1) * f (φ θ) := by
    rw [← integral_cov_upper_weighted hN₁ hN₂ hfφ_cont, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [volume.ae_ne (1 : ℝ)] with x hx1 hx_mem
    rw [Set.uIoc_of_le zero_le_one] at hx_mem
    rw [polyaLimitDensity_of_Ioo_zero_one hx_mem.1 (lt_of_le_of_ne hx_mem.2 hx1), beta, one_div_div,
      hφ_inv x ⟨hx_mem.1.le, hx_mem.2⟩]; ring
  have hlower : ∫ x in (-1 : ℝ)..0, polyaLimitDensity N₁ N₂ x * f x = (1 / beta N₁ N₂) *
      ∫ θ in (0 : ℝ)..(1 / 2 : ℝ), θ ^ (N₁ - 1) * (1 - θ) ^ (N₂ - 1) * f (φ θ) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (fun x : ℝ ↦ polyaLimitDensity N₁ N₂ x * f x) (a := 0) (b := 1)
    simp only [neg_zero] at hcomp
    rw [← hcomp]
    have hneg_eq : ∫ x in (0 : ℝ)..1, polyaLimitDensity N₁ N₂ (-x) * f (-x) = (1 / beta N₁ N₂) *
        ∫ x in (0 : ℝ)..1, ((1 - x) ^ (N₁ - 1) / (2 - x) ^ (N₂ + N₁)) * f (-φ (1 / (2 - x))) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [volume.ae_ne (1 : ℝ)] with x hx1 hx_mem
      rw [Set.uIoc_of_le zero_le_one] at hx_mem
      rw [polyaLimitDensity_neg_of_pos N₁ N₂ hx_mem.1,
        polyaLimitDensity_of_Ioo_zero_one hx_mem.1 (lt_of_le_of_ne hx_mem.2 hx1), beta, one_div_div,
        add_comm N₂ N₁, mul_comm (Real.Gamma N₂), hφ_inv x ⟨hx_mem.1.le, hx_mem.2⟩]; ring
    rw [hneg_eq, integral_cov_upper_weighted hN₂ hN₁ hfnφ_cont]
    congr 1
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun θ : ℝ ↦ θ ^ (N₂ - 1) * (1 - θ) ^ (N₁ - 1) * f (-φ θ)) (1 : ℝ) (a := 0) (b := 1 / 2)
    simp only [sub_zero, sub_sub_cancel, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [show φ (1 - θ) = -φ θ by dsimp only [φ]; rw [sub_sub_cancel, max_comm]; ring, neg_neg]; ring
  have hcont_beta : Continuous (fun θ : ℝ ↦ θ ^ (N₁ - 1) * (1 - θ) ^ (N₂ - 1) * f (φ θ)) :=
    ((continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).mul
      ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr (by linarith))).mul hfφ_cont
  rw [hlower, hupper, ← mul_add,
    intervalIntegral.integral_add_adjacent_intervals
      (hcont_beta.intervalIntegrable 0 (1 / 2)) (hcont_beta.intervalIntegrable (1 / 2) 1),
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul hN₁_pos hN₂_pos]
  simp only [smul_eq_mul, φ]

/-- For $N_1, N_2 \ge 1$, the limiting score density $f_\zeta$ integrates to $1$ over $[-1, 1]$. -/
theorem integral_polyaLimitDensity_neg_one_one {N₁ N₂ : ℝ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) :
    ∫ x in (-1 : ℝ)..1, polyaLimitDensity N₁ N₂ x = 1 := by
  have : IsProbabilityMeasure (betaMeasure N₁ N₂) :=
    isProbabilityMeasureBeta (by linarith) (by linarith)
  have h1 := integral_beta_comp_limitMap_eq hN₁ hN₂ (BoundedContinuousFunction.const ℝ (1 : ℝ))
  simp only [BoundedContinuousFunction.const_apply] at h1
  rw [integral_const, smul_eq_mul, mul_one, probReal_univ,
    integral_polyaLimitMeasure_eq_interval (by linarith) (by linarith)] at h1
  simpa only [mul_one] using h1.symm

/-- For $N_1, N_2 \ge 1$, `polyaLimitMeasure N₁ N₂` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_polyaLimitMeasure {N₁ N₂ : ℝ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) :
    IsProbabilityMeasure (polyaLimitMeasure N₁ N₂) := by
  have hN₁_pos : 0 < N₁ := by linarith
  have hN₂_pos : 0 < N₂ := by linarith
  refine ⟨?_⟩
  rw [polyaLimitMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_polyaLimitDensity hN₁ hN₂)
      (ae_of_all _ fun x ↦ polyaLimitDensity_nonneg hN₁_pos hN₂_pos x)]
  have hmeas_wd : Measurable (fun x ↦ ENNReal.ofReal (polyaLimitDensity N₁ N₂ x)) :=
    ENNReal.measurable_ofReal.comp (measurable_polyaLimitDensity N₁ N₂)
  have h1 := integral_polyaLimitMeasure_eq_interval hN₁_pos hN₂_pos (fun _ ↦ (1 : ℝ))
  rw [polyaLimitMeasure_def, integral_withDensity_eq_integral_toReal_smul hmeas_wd
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h1
  have heq : ∫ x, polyaLimitDensity N₁ N₂ x = ∫ x in (-1 : ℝ)..1, polyaLimitDensity N₁ N₂ x := by
    simpa only [ENNReal.toReal_ofReal (polyaLimitDensity_nonneg hN₁_pos hN₂_pos _),
      smul_eq_mul, mul_one] using h1
  rw [heq, integral_polyaLimitDensity_neg_one_one hN₁ hN₂, ENNReal.ofReal_one]

/-- The mass assigned by `polyaLimitMeasure N₁ N₂` to $(0, 1)$ equals the Pólya limiting
win-probability integral. -/
theorem polyaLimitMeasure_real_Ioo_zero_one {N₁ N₂ : ℝ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) :
    (polyaLimitMeasure N₁ N₂).real (Ioo 0 1) =
      (Real.Gamma (N₁ + N₂) / (Real.Gamma N₁ * Real.Gamma N₂)) *
        ∫ x in (0 : ℝ)..1, (1 - x) ^ (N₂ - 1) / (2 - x) ^ (N₁ + N₂) := by
  have hN₁_pos : 0 < N₁ := by linarith
  have hN₂_pos : 0 < N₂ := by linarith
  rw [measureReal_def, polyaLimitMeasure_def, withDensity_apply _ measurableSet_Ioo,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_polyaLimitDensity hN₁ hN₂).integrableOn
      (ae_of_all _ fun x ↦ polyaLimitDensity_nonneg hN₁_pos hN₂_pos x),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun x _ ↦
      polyaLimitDensity_nonneg hN₁_pos hN₂_pos x),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_polyaLimitDensity_zero_one]

/-! ### Convergence in distribution of $\tilde Z_n / n$ under Pólya's urn model -/

private lemma measurable_constRoundMeasure_real_singleton' (n : ℕ) (ω : GamePath n) :
    Measurable (fun p : ℝ ↦ (constRoundMeasure p n).real {ω}) :=
  ENNReal.measurable_toReal.comp
    ((Measure.measurable_coe (measurableSet_singleton ω)).comp (measurable_constRoundMeasure n))

private lemma integral_polyaUrnMeasure {N₁ N₂ : ℝ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (n : ℕ)
    (g : GamePath n → ℝ) :
    ∫ ω, g ω ∂polyaUrnMeasure N₁ N₂ n =
      ∫ p, (∫ ω, g ω ∂constRoundMeasure p n) ∂betaMeasure N₁ N₂ := by
  have : IsProbabilityMeasure (betaMeasure N₁ N₂) := isProbabilityMeasureBeta hN₁ hN₂
  have : IsProbabilityMeasure (polyaUrnMeasure N₁ N₂ n) :=
    isProbabilityMeasure_polyaUrnMeasure hN₁ hN₂ n
  rw [integral_fintype Integrable.of_finite,
    show (∑ ω : GamePath n, (polyaUrnMeasure N₁ N₂ n).real {ω} • g ω) =
        ∑ ω : GamePath n, ∫ p, (constRoundMeasure p n).real {ω} * g ω ∂betaMeasure N₁ N₂ from
      Finset.sum_congr rfl fun ω _ ↦ by
        rw [smul_eq_mul, polyaUrnMeasure_real_apply hN₁ hN₂ n {ω}, ← integral_mul_const],
    ← integral_finsetSum]
  · exact integral_congr_ae (ae_of_all _ fun p ↦ (integral_constRoundMeasure p n g).symm)
  · intro ω _
    refine Integrable.mono' (integrable_const (|g ω|))
      ((measurable_constRoundMeasure_real_singleton' n ω).mul_const (g ω)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
    exact mul_le_of_le_one_left (abs_nonneg _)
      ((measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq
        (by simp [measureReal_def]))

private lemma tendsto_integral_bcf_of_tendsto_in_prob {p c : ℝ}
    (hprob : ∀ ε > 0, Tendsto (fun n ↦ (constRoundMeasure p n).real
      {ω : GamePath n | ε ≤ |(netProfit n ω : ℝ) / (n : ℝ) - c|}) atTop (𝓝 0))
    (f : ℝ →ᵇ ℝ) :
    Tendsto (fun n ↦ ∫ ω, f ((netProfit n ω : ℝ) / (n : ℝ)) ∂constRoundMeasure p n)
      atTop (𝓝 (f c)) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  rcases Metric.continuousAt_iff.mp f.continuous.continuousAt (η / 2) (half_pos hη) with
    ⟨δ, hδ, hδ_lt⟩
  let M : ℝ := ‖f‖ + 1
  have hM_pos : 0 < M := by positivity
  rcases Metric.tendsto_atTop.mp (hprob δ hδ) (η / (4 * M)) (by positivity) with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  let bad : Set (GamePath n) := {ω | δ ≤ |(netProfit n ω : ℝ) / (n : ℝ) - c|}
  have hbad_lt : (constRoundMeasure p n).real bad < η / (4 * M) := by
    simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hN n hn
  have hsub : ∫ ω, f ((netProfit n ω : ℝ) / (n : ℝ)) ∂constRoundMeasure p n - f c =
      ∫ ω, (f ((netProfit n ω : ℝ) / (n : ℝ)) - f c) ∂constRoundMeasure p n := by
    rw [integral_sub Integrable.of_finite (integrable_const _), integral_const]
    simp [measureReal_def]
  rw [Real.dist_eq, hsub]
  have hpt : ∀ ω : GamePath n, |f ((netProfit n ω : ℝ) / (n : ℝ)) - f c| ≤
      η / 2 + (2 * M) * bad.indicator (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
    by_cases hω : ω ∈ bad
    · rw [indicator_of_mem hω, mul_one]
      have h1 : |f ((netProfit n ω : ℝ) / (n : ℝ))| ≤ ‖f‖ := by
        simpa [Real.norm_eq_abs] using f.norm_coe_le_norm _
      have h2 : |f c| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm c
      have htri := (abs_sub (f ((netProfit n ω : ℝ) / (n : ℝ))) (f c)).trans (by linarith : _ ≤
        2 * ‖f‖)
      have hM_ge : ‖f‖ ≤ M := by dsimp only [M]; linarith
      linarith
    · rw [indicator_of_notMem hω, mul_zero, add_zero]
      exact le_of_lt (by
        simpa [Real.dist_eq] using hδ_lt (by rw [Real.dist_eq]; exact lt_of_not_ge hω))
  have hle : |∫ ω, (f ((netProfit n ω : ℝ) / (n : ℝ)) - f c) ∂constRoundMeasure p n| ≤
      η / 2 + (2 * M) * (constRoundMeasure p n).real bad := by
    refine abs_integral_le_integral_abs.trans
      ((integral_mono Integrable.of_finite Integrable.of_finite hpt).trans_eq ?_)
    rw [integral_add (integrable_const _) Integrable.of_finite, integral_const_mul, integral_const,
      integral_indicator (Set.to_countable _).measurableSet, setIntegral_const]
    simp [measureReal_def]
  have h2m : (2 * M) * (constRoundMeasure p n).real bad < η / 2 :=
    (mul_lt_mul_of_pos_left hbad_lt (by positivity)).trans_eq (by field_simp [hM_pos.ne']; ring)
  linarith

private lemma netProfit_flipConfig {n : ℕ} (hn : 1 ≤ n) (ω : GamePath n) :
    netProfit n (flipConfig ω) = -netProfit n ω := by
  have hw1 : ∀ m, wins1Before (flipConfig ω) m = wins2Before ω m := fun m ↦ by
    simp [wins1Before_def, wins2Before_def, flipConfig_apply]
  have hw2 : ∀ m, wins2Before (flipConfig ω) m = wins1Before ω m := fun m ↦ by
    simp [wins1Before_def, wins2Before_def, flipConfig_apply]
  have hstop : stoppingRound n (flipConfig ω) = stoppingRound n ω := by
    simp only [stoppingRound_def, dite_eq_left hn, hw1, hw2, or_comm]
  rw [← winDiff_stoppingRound_eq_netProfit hn, ← winDiff_stoppingRound_eq_netProfit hn,
    winDiff_def, winDiff_def, hstop, hw1, hw2]; ring

private lemma map_flipConfig_constRoundMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    (constRoundMeasure p n).map flipConfig = constRoundMeasure (1 - p) n := by
  have hsymm : unitInterval.symm (Set.projIcc 0 1 zero_le_one p) =
      Set.projIcc 0 1 zero_le_one (1 - p) := by
    ext
    have h1 : 0 ≤ 1 - p := by linarith
    have h2 : 1 - p ≤ 1 := by linarith
    simp [unitInterval.symm, congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hp0, hp1⟩),
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨h1, h2⟩)]
  exact (map_flipConfig_bernoulliHomMeasure _ _).trans (by rw [hsymm]; rfl)

/-- In Pólya's urn model with $N_1, N_2 \ge 1$, the normalized net profit $\tilde Z_n / n$
converges in distribution as $n \to \infty$ to `polyaLimitMeasure N₁ N₂`. -/
theorem tendstoInDistribution_polyaUrnMeasure_netProfit_div_n {N₁ N₂ : ℝ}
    (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) :
    have : ∀ n, IsProbabilityMeasure (polyaUrnMeasure N₁ N₂ n) :=
      fun n ↦ isProbabilityMeasure_polyaUrnMeasure (by linarith) (by linarith) n
    have : IsProbabilityMeasure (polyaLimitMeasure N₁ N₂) :=
      isProbabilityMeasure_polyaLimitMeasure hN₁ hN₂
    TendstoInDistribution
      (fun (n : ℕ) (ω : GamePath n) ↦ (netProfit n ω : ℝ) / (n : ℝ))
      atTop (id : ℝ → ℝ) (fun n ↦ polyaUrnMeasure N₁ N₂ n) (polyaLimitMeasure N₁ N₂) := by
  have : ∀ n, IsProbabilityMeasure (polyaUrnMeasure N₁ N₂ n) :=
    fun n ↦ isProbabilityMeasure_polyaUrnMeasure (by linarith) (by linarith) n
  have : IsProbabilityMeasure (polyaLimitMeasure N₁ N₂) :=
    isProbabilityMeasure_polyaLimitMeasure hN₁ hN₂
  have hN₁_pos : 0 < N₁ := by linarith
  have hN₂_pos : 0 < N₂ := by linarith
  have : IsProbabilityMeasure (betaMeasure N₁ N₂) := isProbabilityMeasureBeta hN₁_pos hN₂_pos
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun _ ↦ (measurable_of_countable _).aemeasurable) aemeasurable_id]
  intro f; simp only [id_eq]
  rw [show (fun n : ℕ ↦ ∫ ω, f ((netProfit n ω : ℝ) / (n : ℝ)) ∂polyaUrnMeasure N₁ N₂ n) =
      fun n : ℕ ↦ ∫ p, (∫ ω, f ((netProfit n ω : ℝ) / (n : ℝ)) ∂constRoundMeasure p n)
        ∂betaMeasure N₁ N₂ from funext fun n ↦ integral_polyaUrnMeasure hN₁_pos hN₂_pos n _,
    ← integral_beta_comp_limitMap_eq hN₁ hN₂ f]
  have hmeas_n : ∀ n : ℕ, AEStronglyMeasurable
      (fun p : ℝ ↦ ∫ ω, f ((netProfit n ω : ℝ) / (n : ℝ)) ∂constRoundMeasure p n)
      (betaMeasure N₁ N₂) := fun n ↦ by
    rw [show (fun p : ℝ ↦ ∫ ω, f ((netProfit n ω : ℝ) / (n : ℝ)) ∂constRoundMeasure p n) =
        fun p : ℝ ↦ ∑ ω : GamePath n, (constRoundMeasure p n).real {ω} *
          f ((netProfit n ω : ℝ) / (n : ℝ)) from funext fun p ↦ integral_constRoundMeasure p n _]
    exact (Finset.measurable_sum Finset.univ fun ω _ ↦
      (measurable_constRoundMeasure_real_singleton' n ω).mul_const _).aestronglyMeasurable
  have hbound : ∀ n : ℕ, ∀ᵐ p ∂betaMeasure N₁ N₂,
      ‖∫ ω, f ((netProfit n ω : ℝ) / (n : ℝ)) ∂constRoundMeasure p n‖ ≤ ‖f‖ := fun n ↦
    ae_of_all _ fun p ↦ (norm_integral_le_integral_norm _).trans
      ((integral_mono Integrable.of_finite (integrable_const ‖f‖)
        fun ω ↦ f.norm_coe_le_norm _).trans_eq (by rw [integral_const]; simp [measureReal_def]))
  have hae_ne_half : ∀ᵐ p ∂betaMeasure N₁ N₂, p ≠ (1 / 2 : ℝ) := by
    have hmeas_pdf : Measurable (betaPDF N₁ N₂) :=
      ENNReal.measurable_ofReal.comp (measurable_betaPDFReal N₁ N₂)
    rw [betaMeasure, ae_withDensity_iff hmeas_pdf]
    filter_upwards [volume.ae_ne (1 / 2 : ℝ)] with p hp _; exact hp
  have hae_lim : ∀ᵐ p ∂betaMeasure N₁ N₂,
      Tendsto (fun n ↦ ∫ ω, f ((netProfit n ω : ℝ) / (n : ℝ)) ∂constRoundMeasure p n)
        atTop (𝓝 (f ((2 * p - 1) / max p (1 - p)))) := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure N₁ N₂, hae_ne_half] with p hp hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [max_eq_right (by linarith)]
      let fneg : ℝ →ᵇ ℝ := f.compContinuous ⟨Neg.neg, continuous_neg⟩
      have hconv := tendsto_integral_bcf_of_tendsto_in_prob
        (fun ε hε ↦ tendsto_constRoundMeasure_netProfit_div_n (p := 1 - p) (by linarith)
          (by linarith [hp.1]) hε) fneg
      rw [show fneg (1 - (1 - (1 - p)) / (1 - p)) = f ((2 * p - 1) / (1 - p)) by
        dsimp only [fneg, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]
        congr 1; field_simp [(by linarith : 1 - p ≠ 0)]; ring] at hconv
      refine hconv.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [← map_flipConfig_constRoundMeasure hp.1.le hp.2.le n,
        integral_map measurable_flipConfig.aemeasurable
          (measurable_of_countable _).aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only [fneg, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]
      rw [netProfit_flipConfig hn ω, Int.cast_neg, neg_div, neg_neg]
    · rw [max_eq_left (by linarith),
        show (2 * p - 1) / p = 1 - (1 - p) / p by field_simp [(by linarith : p ≠ 0)]; ring]
      exact tendsto_integral_bcf_of_tendsto_in_prob
        (fun ε hε ↦ tendsto_constRoundMeasure_netProfit_div_n hgt.le hp.2 hε) f
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖) hmeas_n
    (integrable_const ‖f‖) hbound hae_lim

/-- For $n \ge 1$, the normalized net profit satisfies $|Z_n / n| \le 1$. -/
theorem abs_netProfit_div_le_one {n : ℕ} (hn : 1 ≤ n) (ω : GamePath n) :
    |(netProfit n ω : ℝ) / (n : ℝ)| ≤ 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hge : (n : ℝ) ≤ (stoppingRound n ω : ℝ) := Nat.cast_le.mpr (ge_stoppingRound hn ω)
  rw [abs_div, abs_of_pos hn_pos, abs_netProfit_eq_two_mul_sub_stoppingRound hn ω,
    div_le_one hn_pos]
  linarith

/-- For fixed $N_1, N_2 \ge 1$, convergence in distribution of $\tilde Z_n / n$ together with
$|Z_n| / n \le 1$ yields convergence of the normalized expected winning profit
$\mathbb{E}|Z_n| / n \to \int_{-1}^1 |x| f_\zeta(x)\,dx$ as $n \to \infty$. -/
theorem tendsto_polyaUrnMeasure_expected_abs_netProfit_div_n {N₁ N₂ : ℝ}
    (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) :
    Tendsto
      (fun n : ℕ ↦ ∫ ω, |(netProfit n ω : ℝ)| / (n : ℝ) ∂polyaUrnMeasure N₁ N₂ n)
      atTop
      (𝓝 (∫ x in (-1 : ℝ)..1, |x| * polyaLimitDensity N₁ N₂ x)) := by
  have hN₁_pos : 0 < N₁ := by linarith
  have hN₂_pos : 0 < N₂ := by linarith
  have : ∀ n, IsProbabilityMeasure (polyaUrnMeasure N₁ N₂ n) :=
    fun n ↦ isProbabilityMeasure_polyaUrnMeasure hN₁_pos hN₂_pos n
  have : IsProbabilityMeasure (polyaLimitMeasure N₁ N₂) :=
    isProbabilityMeasure_polyaLimitMeasure hN₁ hN₂
  let g : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x : ℝ ↦ min |x| 1, continuous_abs.min continuous_const⟩ 1
    (fun x y ↦ by
      rw [Real.dist_eq, abs_le]
      dsimp only [ContinuousMap.coe_mk]
      have hx0 : 0 ≤ min |x| (1 : ℝ) := le_min (abs_nonneg x) zero_le_one
      have hx1 : min |x| (1 : ℝ) ≤ 1 := min_le_right _ _
      have hy0 : 0 ≤ min |y| (1 : ℝ) := le_min (abs_nonneg y) zero_le_one
      have hy1 : min |y| (1 : ℝ) ≤ 1 := min_le_right _ _
      constructor <;> linarith)
  have hdist := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun _ ↦ (measurable_of_countable _).aemeasurable) aemeasurable_id).mp
    (tendstoInDistribution_polyaUrnMeasure_netProfit_div_n hN₁ hN₂) g
  change Tendsto
      (fun n : ℕ ↦ ∫ ω, min |(netProfit n ω : ℝ) / (n : ℝ)| 1 ∂polyaUrnMeasure N₁ N₂ n)
      atTop (𝓝 (∫ x, min |x| 1 ∂polyaLimitMeasure N₁ N₂)) at hdist
  have hrhs : ∫ x, min |x| 1 ∂polyaLimitMeasure N₁ N₂ =
      ∫ x in (-1 : ℝ)..1, |x| * polyaLimitDensity N₁ N₂ x := by
    rw [integral_polyaLimitMeasure_eq_interval hN₁_pos hN₂_pos]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    have habs : |x| ≤ 1 := abs_le.mpr hx
    rw [min_eq_left habs, mul_comm]
  rw [hrhs] at hdist
  refine hdist.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [min_eq_left (abs_netProfit_div_le_one hn ω), abs_div, abs_of_pos hn_pos]

end PolyaLimitDistribution

/-! ### Section 3 Remark: Symmetric $N_1 = N_2 = r$ Expected Profit Asymptotics -/

section SymmetricPolyaRemark

private lemma gamma_nat_sub_one_eq {m : ℕ} (hm : 1 ≤ m) :
    Real.Gamma (m : ℝ) = (Nat.factorial (m - 1) : ℝ) := by
  rw [show (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 by rw [Nat.cast_sub hm, Nat.cast_one]; ring,
    Real.Gamma_nat_eq_factorial]

/-- Symmetric Pólya expected profit integral representation: for fixed $r \ge 2$ and
$N_1 = N_2 = r$, $\int_{-1}^{1} |x| f_{\zeta,r}(x) \, dx = \frac{2(2r - 1)!}{((r - 1)!)^2}
\int_0^1 \frac{x (1 - x)^{r - 1}}{(2 - x)^{2r}} \, dx$. -/
theorem integral_abs_mul_polyaLimitDensity_symm {r : ℕ} (hr : 2 ≤ r) :
    ∫ x in (-1 : ℝ)..1, |x| * polyaLimitDensity r r x =
      (2 * (Nat.factorial (2 * r - 1) : ℝ) / ((Nat.factorial (r - 1) : ℝ) ^ 2)) *
        ∫ x in (0 : ℝ)..1, x * (1 - x) ^ (r - 1) / (2 - x) ^ (2 * r) := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hint_all : Integrable (fun x : ℝ ↦ |x| * polyaLimitDensity r r x) volume :=
    Integrable.mono' (integrable_polyaLimitDensity hr1 hr1)
      (continuous_abs.measurable.mul (measurable_polyaLimitDensity r r)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        have hr_pos : (0 : ℝ) < r := by linarith
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _)
          (polyaLimitDensity_nonneg hr_pos hr_pos x))]
        by_cases hx : |x| < 1
        · exact mul_le_of_le_one_left (polyaLimitDensity_nonneg hr_pos hr_pos x) hx.le
        · rw [polyaLimitDensity_def, ite_eq_right_iff.mpr (fun h ↦ (hx h).elim)]; simp)
  have hsplit : ∫ x in (-1 : ℝ)..1, |x| * polyaLimitDensity r r x =
      2 * ∫ x in (0 : ℝ)..1, |x| * polyaLimitDensity r r x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint_all.intervalIntegrable (a := -1) (b := 0))
      (hint_all.intervalIntegrable (a := 0) (b := 1))]
    have hcomp := intervalIntegral.integral_comp_neg
      (fun x : ℝ ↦ |x| * polyaLimitDensity r r x) (a := 0) (b := 1)
    simp only [neg_zero] at hcomp
    have heven : ∫ x in (0 : ℝ)..1, |(-x)| * polyaLimitDensity r r (-x) =
        ∫ x in (0 : ℝ)..1, |x| * polyaLimitDensity r r x :=
      intervalIntegral.integral_congr fun x _ ↦ by
        simp only [abs_neg, polyaLimitDensity_def, ite_self]
    rw [← hcomp, heven]; ring
  have hconst : 2 * (Real.Gamma ((r : ℝ) + r) / (Real.Gamma r * Real.Gamma r)) =
      2 * (Nat.factorial (2 * r - 1) : ℝ) / ((Nat.factorial (r - 1) : ℝ) ^ 2) := by
    have hg2r : Real.Gamma ((r : ℝ) + r) = (Nat.factorial (2 * r - 1) : ℝ) := by
      rw [show (r : ℝ) + r = ((2 * r : ℕ) : ℝ) by push_cast; ring]
      exact gamma_nat_sub_one_eq (by omega)
    rw [gamma_nat_sub_one_eq (by omega), hg2r, sq]; ring
  rw [hsplit, ← intervalIntegral.integral_const_mul, ← hconst,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [volume.ae_ne (1 : ℝ)] with x hx1 hx_mem
  rw [Set.uIoc_of_le zero_le_one] at hx_mem
  rw [polyaLimitDensity_of_Ioo_zero_one hx_mem.1 (lt_of_le_of_ne hx_mem.2 hx1), abs_of_pos hx_mem.1,
    show (1 - x) ^ ((r : ℝ) - 1) = (1 - x) ^ (r - 1) by
      rw [← Real.rpow_natCast, Nat.cast_sub (by omega), Nat.cast_one],
    show (2 - x) ^ ((r : ℝ) + r) = (2 - x) ^ (2 * r) by
      rw [← Real.rpow_natCast]; congr 1; push_cast; ring]; ring

/-- Closed-form evaluation of the symmetric Pólya expected profit integral: for $r \ge 2$,
$\frac{2(2r - 1)!}{((r - 1)!)^2} \int_0^1 \frac{x (1 - x)^{r - 1}}{(2 - x)^{2r}} \, dx =
\frac{2}{r - 1}\left(\frac{(2r - 1)!}{((r - 1)!)^2 \cdot 2^{2r - 1}} - \frac{1}{2}\right)$. -/
theorem factorial_ratio_mul_integral_eq {r : ℕ} (hr : 2 ≤ r) :
    (2 * (Nat.factorial (2 * r - 1) : ℝ) / ((Nat.factorial (r - 1) : ℝ) ^ 2)) *
        ∫ x in (0 : ℝ)..1, x * (1 - x) ^ (r - 1) / (2 - x) ^ (2 * r) =
      (2 / ((r : ℝ) - 1)) *
        ((Nat.factorial (2 * r - 1) : ℝ) / ((Nat.factorial (r - 1) : ℝ) ^ 2 * 2 ^ (2 * r - 1)) -
          1 / 2) := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hfac_ne : (Nat.factorial (r - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  let H : ℝ → ℝ := fun x ↦ -((1 - x) ^ r / (2 - x) ^ (2 * r - 1))
  let h1 : ℝ → ℝ := fun x ↦ x * (1 - x) ^ (r - 1) / (2 - x) ^ (2 * r)
  let h2 : ℝ → ℝ := fun x ↦ (1 - x) ^ (r - 1) / (2 - x) ^ (2 * r)
  have hH_deriv :
      ∀ x ∈ ([[(0 : ℝ), 1]] : Set ℝ), HasDerivAt H (((r : ℝ) - 1) * h1 x + h2 x) x := by
    intro x hx; rw [Set.uIcc_of_le zero_le_one] at hx
    have h2x : 2 - x ≠ 0 := by linarith [hx.2]
    have hd_num : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ r) ((r : ℝ) * (1 - x) ^ (r - 1) * (-1)) x :=
      (hasDerivAt_pow r (1 - x)).comp x (by simpa using (hasDerivAt_id x).const_sub (1 : ℝ))
    have hd_den : HasDerivAt (fun t : ℝ ↦ (2 - t) ^ (2 * r - 1))
        (((2 * r - 1 : ℕ) : ℝ) * (2 - x) ^ (2 * r - 1 - 1) * (-1)) x :=
      (hasDerivAt_pow (2 * r - 1) (2 - x)).comp x
        (by simpa using (hasDerivAt_id x).const_sub (2 : ℝ))
    convert (hd_num.div hd_den (pow_ne_zero _ h2x)).neg using 1; dsimp only [h1, h2]
    have hpow_num : (1 - x) ^ r = (1 - x) * (1 - x) ^ (r - 1) := by
      cases hr0 : r with | zero => omega | succ m => rw [pow_succ']; simp
    have hpow1 : (2 - x) ^ (2 * r - 1) = (2 - x) * (2 - x) ^ (2 * r - 2) := by
      conv_lhs => rw [show 2 * r - 1 = (2 * r - 2) + 1 by omega, pow_succ']
    have hpow3 : (2 - x) ^ (2 * r) = (2 - x) ^ 2 * (2 - x) ^ (2 * r - 2) := by
      conv_lhs => rw [show 2 * r = 2 + (2 * r - 2) by omega, pow_add]
    rw [hpow_num, hpow1, hpow3, show ((2 * r - 1 : ℕ) : ℝ) = 2 * (r : ℝ) - 1 by
        rw [Nat.cast_sub (by omega)]; push_cast; ring, show 2 * r - 1 - 1 = 2 * r - 2 by omega]
    field_simp [h2x, pow_ne_zero (2 * r - 2) h2x]; ring
  have hint_h1 : IntervalIntegrable h1 volume 0 1 :=
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦
      pow_ne_zero _ (by linarith [hx.2])).intervalIntegrable_of_Icc zero_le_one
  have hint_h2 : IntervalIntegrable h2 volume 0 1 :=
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦
      pow_ne_zero _ (by linarith [hx.2])).intervalIntegrable_of_Icc zero_le_one
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv ((hint_h1.const_mul _).add hint_h2)
  rw [show H 1 = 0 by simp [H, zero_pow (by omega : r ≠ 0)],
    show H 0 = -(1 / (2 : ℝ) ^ (2 * r - 1)) by simp [H], zero_sub, neg_neg,
    intervalIntegral.integral_add (hint_h1.const_mul _) hint_h2,
    intervalIntegral.integral_const_mul] at hftc
  set c : ℝ := 2 * (Nat.factorial (2 * r - 1) : ℝ) / ((Nat.factorial (r - 1) : ℝ) ^ 2)
  have h2_val : c * ∫ x in (0 : ℝ)..1, h2 x = 1 := by
    have htot := integral_polyaLimitDensity_neg_one_one (N₁ := r) (N₂ := r)
      (by linarith) (by linarith)
    have hcomp := intervalIntegral.integral_comp_neg (polyaLimitDensity r r) (a := 0) (b := 1)
    simp only [neg_zero] at hcomp
    have heven : ∫ x in (0 : ℝ)..1, polyaLimitDensity r r (-x) =
        ∫ x in (0 : ℝ)..1, polyaLimitDensity r r x :=
      intervalIntegral.integral_congr fun x _ ↦ by
        simp only [polyaLimitDensity_def, abs_neg, ite_self]
    have hhalf : ∫ x in (0 : ℝ)..1, polyaLimitDensity r r x = 1 / 2 := by
      have hs : ∫ x in (-1 : ℝ)..1, polyaLimitDensity r r x =
          2 * ∫ x in (0 : ℝ)..1, polyaLimitDensity r r x := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          ((integrable_polyaLimitDensity (by linarith : (1 : ℝ) ≤ r)
            (by linarith)).intervalIntegrable)
          ((integrable_polyaLimitDensity (by linarith : (1 : ℝ) ≤ r)
            (by linarith)).intervalIntegrable),
          ← hcomp, heven]; ring
      linarith
    have h2_eq : ∫ x in (0 : ℝ)..1, (1 - x) ^ ((r : ℝ) - 1) / (2 - x) ^ ((r : ℝ) + r) =
        ∫ x in (0 : ℝ)..1, h2 x := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      dsimp only [h2]
      rw [← Real.rpow_natCast, Nat.cast_sub (by omega), Nat.cast_one,
        show (2 - x) ^ ((r : ℝ) + r) = (2 - x) ^ (2 * r) by
          rw [← Real.rpow_natCast]; congr 1; push_cast; ring]
    have hg2r : Real.Gamma ((r : ℝ) + r) = (Nat.factorial (2 * r - 1) : ℝ) := by
      rw [show (r : ℝ) + r = ((2 * r : ℕ) : ℝ) by push_cast; ring]
      exact gamma_nat_sub_one_eq (by omega)
    rw [integral_polyaLimitDensity_zero_one, h2_eq, gamma_nat_sub_one_eq (by omega), hg2r] at hhalf
    dsimp only [c]
    field_simp [hfac_ne] at hhalf ⊢; linarith
  have hmul := congrArg (fun z : ℝ ↦ c * z) hftc
  rw [mul_add, h2_val] at hmul
  have hdiv : c * (1 / (2 : ℝ) ^ (2 * r - 1)) =
      2 * ((Nat.factorial (2 * r - 1) : ℝ) / ((Nat.factorial (r - 1) : ℝ) ^ 2 * 2 ^ (2 * r -
        1))) := by
    dsimp only [c]; ring
  have hring : ((r : ℝ) - 1) * (c * ∫ x in (0 : ℝ)..1, h1 x) =
      c * (((r : ℝ) - 1) * ∫ x in (0 : ℝ)..1, h1 x) := by ring
  change c * ∫ x in (0 : ℝ)..1, h1 x = _
  have hfac_id : c * ∫ x in (0 : ℝ)..1, h1 x =
      (2 / ((r : ℝ) - 1)) * (((r : ℝ) - 1) * (c * ∫ x in (0 : ℝ)..1, h1 x) / 2) := by
    field_simp [(by linarith : (r : ℝ) - 1 ≠ 0)]
  rw [hfac_id, hring]
  congr 1; linarith

private lemma isBigO_polya_symm_closed_form_sub :
    (fun n : ℕ ↦
      (1 / ((n : ℝ) - 1)) *
          ((Nat.factorial (2 * n) : ℝ) / ((Nat.factorial (n - 1) : ℝ) ^ 2 * 2 ^ (2 * n - 1)) -
            (n : ℝ)) -
        (2 * Real.sqrt ((n : ℝ) / Real.pi) - 1))
      =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
  rcases Nat.isBigO_centralBinom_div_four_pow_expansion.bound with ⟨C, hC⟩
  let C' : ℝ := max C 0
  let B : ℝ := 2 * (2 * (C' + (Real.sqrt Real.pi)⁻¹) + 2 / Real.sqrt Real.pi + 1)
  refine IsBigO.of_bound B ?_
  filter_upwards [hC, eventually_ge_atTop 2] with n hCn hn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsqrt_pi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsqrt_n : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqrt_pin : Real.sqrt (Real.pi * n) = Real.sqrt Real.pi * Real.sqrt n :=
    Real.sqrt_mul Real.pi_pos.le n
  have hfac_rel :
      (Nat.factorial (2 * n) : ℝ) / ((Nat.factorial (n - 1) : ℝ) ^ 2 * 2 ^ (2 * n - 1)) =
        2 * (n : ℝ) ^ 2 * ((n.centralBinom : ℝ) / (4 : ℝ) ^ n) := by
    have hnat : n.centralBinom * Nat.factorial n * Nat.factorial n = Nat.factorial (2 * n) := by
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left n zero_lt_two)
      rwa [show 2 * n - n = n by omega, ← Nat.centralBinom_eq_two_mul_choose] at h
    have hfac2n : (Nat.factorial (2 * n) : ℝ) =
      (n.centralBinom : ℝ) * (Nat.factorial n : ℝ) ^ 2 := by
      have hr : ((n.centralBinom * Nat.factorial n * Nat.factorial n : ℕ) : ℝ) =
          (Nat.factorial (2 * n) : ℝ) := by exact_mod_cast hnat
      push_cast at hr; linear_combination -hr
    have hpow4 : (4 : ℝ) ^ n = 2 * (2 : ℝ) ^ (2 * n - 1) := by
      rw [show (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) by rw [pow_mul]; norm_num]
      conv_lhs => rw [show 2 * n = (2 * n - 1) + 1 by omega, pow_succ']
    rw [hfac2n, factorial_eq_mul_sub_one_real (m := n) (by omega), hpow4, mul_pow]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1)),
      (by positivity : (2 : ℝ) ^ (2 * n - 1) ≠ 0)]
  set r : ℝ := (n.centralBinom : ℝ) / (4 : ℝ) ^ n - 1 / Real.sqrt (Real.pi * n)
  have hmain_id : (1 / ((n : ℝ) - 1)) * ((Nat.factorial (2 * n) : ℝ) /
      ((Nat.factorial (n - 1) : ℝ) ^ 2 * 2 ^ (2 * n - 1)) - (n : ℝ)) -
        (2 * Real.sqrt ((n : ℝ) / Real.pi) - 1) =
      (2 * (n : ℝ) ^ 2 * r + 2 * Real.sqrt ((n : ℝ) / Real.pi) - 1) / ((n : ℝ) - 1) := by
    rw [hfac_rel]
    have hlead : 2 * (n : ℝ) ^ 2 * (1 / Real.sqrt (Real.pi * n)) =
        2 * (n : ℝ) * Real.sqrt ((n : ℝ) / Real.pi) := by
      rw [hsqrt_pin, Real.sqrt_div hn_pos.le Real.pi]
      field_simp [hsqrt_pi.ne', hsqrt_n.ne']; nlinarith [Real.sq_sqrt hn_pos.le]
    rw [show 2 * (n : ℝ) ^ 2 * ((n.centralBinom : ℝ) / (4 : ℝ) ^ n) =
        2 * (n : ℝ) ^ 2 * r +
          2 * (n : ℝ) * Real.sqrt ((n : ℝ) / Real.pi) by dsimp only [r]; linarith]
    field_simp [(by linarith : (n : ℝ) - 1 ≠ 0)]; ring
  have hr_bound : |r| ≤ (C' + (Real.sqrt Real.pi)⁻¹) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    let errTail : ℝ := -1 / (8 * (n : ℝ)) + 1 / (128 * (n : ℝ) ^ 2) + 5 / (1024 * (n : ℝ) ^ 3)
    have h1_le : |(n.centralBinom : ℝ) / (4 : ℝ) ^ n - (1 / Real.sqrt (Real.pi * n)) *
        (1 - 1 / (8 * (n : ℝ)) + 1 / (128 * (n : ℝ) ^ 2) + 5 / (1024 * (n : ℝ) ^ 3))| ≤
        C' * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at hCn
      exact hCn.trans ((mul_le_mul_of_nonneg_right (le_max_left C 0)
        (Real.rpow_nonneg hn_pos.le _)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ n) (by norm_num))
        (le_max_right C 0)))
    have htail_le : |errTail| ≤ 1 / (n : ℝ) := by
      rw [abs_le]
      have hne : (1024 * (n : ℝ) ^ 3) ≠ 0 := by positivity
      have hpos : 0 < 1024 * (n : ℝ) ^ 3 := by positivity
      constructor
      · rw [← sub_nonneg, show errTail - -(1 / (n : ℝ)) =
            (896 * (n : ℝ) ^ 2 + 8 * (n : ℝ) + 5) / (1024 * (n : ℝ) ^ 3) by
              dsimp only [errTail]; field_simp [hn_pos.ne']; ring]
        positivity
      · rw [← sub_nonneg, show 1 / (n : ℝ) - errTail =
            (1152 * (n : ℝ) ^ 2 - 8 * (n : ℝ) - 5) / (1024 * (n : ℝ) ^ 3) by
              dsimp only [errTail]; field_simp [hn_pos.ne']; ring]
        exact div_nonneg (by nlinarith) hpos.le
    have h2_le : |(1 / Real.sqrt (Real.pi * n)) * errTail| ≤
        (Real.sqrt Real.pi)⁻¹ * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [abs_mul, abs_of_pos (by rw [hsqrt_pin]; positivity), hsqrt_pin]
      have hrpow32 : (Real.sqrt n)⁻¹ * (n : ℝ)⁻¹ = (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le, ← Real.rpow_neg_one,
          ← Real.rpow_add hn_pos]; congr 1; norm_num
      exact (mul_le_mul_of_nonneg_left htail_le (by positivity)).trans_eq
        (by rw [← hrpow32]; field_simp [hsqrt_pi.ne', hsqrt_n.ne', hn_pos.ne'])
    rw [show r = ((n.centralBinom : ℝ) / (4 : ℝ) ^ n - (1 / Real.sqrt (Real.pi * n)) *
        (1 - 1 / (8 * (n : ℝ)) + 1 / (128 * (n : ℝ) ^ 2) + 5 / (1024 * (n : ℝ) ^ 3))) +
        (1 / Real.sqrt (Real.pi * n)) * errTail by dsimp only [r, errTail]; ring]
    exact (abs_add_le _ _).trans (by linarith)
  rw [hmain_id, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
    abs_div, abs_of_pos (by linarith : (0 : ℝ) < (n : ℝ) - 1)]
  have hterm1 : |2 * (n : ℝ) ^ 2 * r| ≤ 2 * (C' + (Real.sqrt Real.pi)⁻¹) * Real.sqrt n := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have hpow : (n : ℝ) ^ 2 * (n : ℝ) ^ (-(3 / 2 : ℝ)) = Real.sqrt n := by
      rw [Real.sqrt_eq_rpow, show (n : ℝ) ^ (2 : ℕ) = (n : ℝ) ^ (2 : ℝ) by norm_cast,
        ← Real.rpow_add hn_pos]; congr 1; norm_num
    exact (mul_le_mul_of_nonneg_left hr_bound (by positivity)).trans_eq (by rw [← hpow]; ring)
  have hnum_le : |2 * (n : ℝ) ^ 2 * r + 2 * Real.sqrt ((n : ℝ) / Real.pi) - 1| ≤
      (2 * (C' + (Real.sqrt Real.pi)⁻¹) + 2 / Real.sqrt Real.pi + 1) * Real.sqrt n := by
    have htri :=
      (abs_sub (2 * (n : ℝ) ^ 2 * r + 2 * Real.sqrt ((n : ℝ) / Real.pi)) 1).trans
        (add_le_add (abs_add_le (2 * (n : ℝ) ^ 2 * r) (2 * Real.sqrt ((n : ℝ) / Real.pi))) le_rfl)
    have h2 : |2 * Real.sqrt ((n : ℝ) / Real.pi)| = (2 / Real.sqrt Real.pi) * Real.sqrt n := by
      rw [abs_of_pos (by positivity), Real.sqrt_div hn_pos.le Real.pi]; ring
    have h3 : (1 : ℝ) ≤ Real.sqrt n := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    rw [abs_one, h2] at htri; linarith
  have hpow_half : Real.sqrt n / (n : ℝ) = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]
    congr 1; norm_num
  exact (div_le_div₀ (by positivity) hnum_le (by positivity)
    (by linarith : (n : ℝ) / 2 ≤ n - 1)).trans_eq (by rw [← hpow_half]; dsimp only [B]; ring)

/-- Asymptotic expansion of the symmetric Pólya limiting integral: for $N_1 = N_2 = r$, as
$r \to \infty$,
$\int_{-1}^1 |x| f_{\zeta,r}(x) \, dx = \frac{2}{\sqrt{\pi r}} + O(r^{-1})$. -/
theorem isBigO_polya_symm_expected_win_sub :
    (fun r : ℕ ↦
      (∫ x in (-1 : ℝ)..1, |x| * polyaLimitDensity r r x) - 2 / Real.sqrt (Real.pi * (r : ℝ)))
      =O[atTop] (fun r : ℕ ↦ (r : ℝ) ^ (-1 : ℝ)) := by
  rcases isBigO_polya_symm_closed_form_sub.bound with ⟨C, hC⟩
  let C' : ℝ := max C 0
  refine IsBigO.of_bound (C' + 1) ?_
  filter_upwards [hC, eventually_ge_atTop 2] with r hCr hr
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hsqrt_pi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsqrt_r : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
  have hfac_ne : (Nat.factorial (r - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  let E : ℝ := (1 / ((r : ℝ) - 1)) *
    ((Nat.factorial (2 * r) : ℝ) / ((Nat.factorial (r - 1) : ℝ) ^ 2 * 2 ^ (2 * r - 1)) - (r : ℝ))
  let L : ℝ := (2 / ((r : ℝ) - 1)) *
    ((Nat.factorial (2 * r - 1) : ℝ) / ((Nat.factorial (r - 1) : ℝ) ^ 2 * 2 ^ (2 * r - 1)) - 1 / 2)
  have hL_eq : ∫ x in (-1 : ℝ)..1, |x| * polyaLimitDensity r r x = L := by
    rw [integral_abs_mul_polyaLimitDensity_symm hr, factorial_ratio_mul_integral_eq hr]
  have hLE : L = E / (r : ℝ) := by
    dsimp only [L, E]
    rw [factorial_two_mul_eq (by omega)]
    field_simp [hr_pos.ne', (by linarith : (r : ℝ) - 1 ≠ 0), hfac_ne,
      (by positivity : (2 : ℝ) ^ (2 * r - 1) ≠ 0)]
  have hsqrt_id : 2 / Real.sqrt (Real.pi * (r : ℝ)) =
      (2 * Real.sqrt ((r : ℝ) / Real.pi) - 1) / (r : ℝ) + 1 / (r : ℝ) := by
    rw [Real.sqrt_div hr_pos.le Real.pi, Real.sqrt_mul Real.pi_pos.le r]
    have hsq : Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ) = (r : ℝ) := Real.mul_self_sqrt hr_pos.le
    field_simp [hsqrt_pi.ne', hsqrt_r.ne', hr_pos.ne']
    nlinarith [hsq]
  have hdiff_id : L - 2 / Real.sqrt (Real.pi * (r : ℝ)) =
      (E - (2 * Real.sqrt ((r : ℝ) / Real.pi) - 1)) / (r : ℝ) - 1 / (r : ℝ) := by
    rw [hLE, hsqrt_id]; ring
  rw [hL_eq, hdiff_id, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le _),
    Real.rpow_neg_one]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le _)] at hCr
  have hE_le : |E - (2 * Real.sqrt ((r : ℝ) / Real.pi) - 1)| ≤ C' * (r : ℝ) ^ (-(1 / 2 : ℝ)) :=
    hCr.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hr_pos.le _))
  have hrpow_le : (r : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hr1 (by norm_num)
  have hterm1 : |(E - (2 * Real.sqrt ((r : ℝ) / Real.pi) - 1)) / (r : ℝ)| ≤ C' * (r : ℝ)⁻¹ := by
    rw [abs_div, abs_of_pos hr_pos, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right
      (hE_le.trans (mul_le_of_le_one_right (le_max_right C 0) hrpow_le)) (inv_nonneg.mpr hr_pos.le)
  have hterm2 : |1 / (r : ℝ)| = (r : ℝ)⁻¹ := by
    rw [one_div, abs_inv, abs_of_pos hr_pos]
  exact (abs_sub _ _).trans (by linarith [hterm1, hterm2])

/-- $2 / \sqrt{\pi}$ scaling of the symmetric Pólya integral: for $N_1 = N_2 = r$,
$\sqrt{r} \int_{-1}^1 |x| f_{\zeta,r}(x) \, dx \to \frac{2}{\sqrt{\pi}}$ as $r \to \infty$. -/
theorem tendsto_integral_abs_mul_polyaLimitDensity_symm_mul_sqrt :
    Tendsto
      (fun r : ℕ ↦ Real.sqrt (r : ℝ) * ∫ x in (-1 : ℝ)..1, |x| * polyaLimitDensity r r x)
      atTop (𝓝 (2 / Real.sqrt Real.pi)) := by
  rcases isBigO_polya_symm_expected_win_sub.bound with ⟨C, hC⟩
  let C' : ℝ := max C 0
  have hinv_sqrt : Tendsto (fun r : ℕ ↦ C' / Real.sqrt (r : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hbound :
      ∀ᶠ r : ℕ in atTop,
        |Real.sqrt (r : ℝ) * (∫ x in (-1 : ℝ)..1, |x| * polyaLimitDensity r r x) -
          2 / Real.sqrt Real.pi| ≤ C' / Real.sqrt (r : ℝ) := by
    filter_upwards [hC, eventually_ge_atTop 1] with r hCr hr
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
    have hsqrt_r : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
    have hsqrt_pi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hmul_lead : Real.sqrt (r : ℝ) * (2 / Real.sqrt (Real.pi * (r : ℝ))) =
        2 / Real.sqrt Real.pi := by
      rw [Real.sqrt_mul Real.pi_pos.le r]
      field_simp [hsqrt_r.ne', hsqrt_pi.ne']
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le _),
      Real.rpow_neg_one] at hCr
    have hle := hCr.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (inv_nonneg.mpr hr_pos.le))
    have hfac : Real.sqrt (r : ℝ) * (∫ x in (-1 : ℝ)..1, |x| * polyaLimitDensity r r x) -
        2 / Real.sqrt Real.pi =
        Real.sqrt (r : ℝ) *
          ((∫ x in (-1 : ℝ)..1, |x| * polyaLimitDensity r r x) -
            2 / Real.sqrt (Real.pi * (r : ℝ))) := by
      rw [mul_sub, hmul_lead]
    rw [hfac, abs_mul, abs_of_pos hsqrt_r]
    have hsq : Real.sqrt (r : ℝ) * (C' * (r : ℝ)⁻¹) = C' / Real.sqrt (r : ℝ) := by
      have hsq_eq : Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ) = (r : ℝ) := Real.mul_self_sqrt hr_pos.le
      field_simp [hr_pos.ne', hsqrt_r.ne']
      rw [sq, hsq_eq, mul_comm]
    exact (mul_le_mul_of_nonneg_left hle hsqrt_r.le).trans_eq hsq
  have hlow : Tendsto (fun r : ℕ ↦ 2 / Real.sqrt Real.pi - C' / Real.sqrt (r : ℝ))
      atTop (𝓝 (2 / Real.sqrt Real.pi)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := 2 / Real.sqrt Real.pi)).sub hinv_sqrt
  have hhigh : Tendsto (fun r : ℕ ↦ 2 / Real.sqrt Real.pi + C' / Real.sqrt (r : ℝ))
      atTop (𝓝 (2 / Real.sqrt Real.pi)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := 2 / Real.sqrt Real.pi)).add hinv_sqrt
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
    (hbound.mono fun _ h ↦ by linarith [(abs_le.mp h).1])
    (hbound.mono fun _ h ↦ by linarith [(abs_le.mp h).2])

/-- Symmetric Pólya normalized expected profit limit: for fixed $r \ge 2$ and $N_1 = N_2 = r$, as
$n \to \infty$,
$\mathbb{E}|Z_n| / n \to \frac{2}{r - 1}\left(\frac{(2r - 1)!}{((r - 1)!)^2 \cdot 2^{2r - 1}} -
\frac{1}{2}\right)$. -/
theorem tendsto_polyaUrnMeasure_symm_expected_abs_netProfit_div_n {r : ℕ} (hr : 2 ≤ r) :
    Tendsto
      (fun n : ℕ ↦ ∫ ω, |(netProfit n ω : ℝ)| / (n : ℝ) ∂polyaUrnMeasure r r n)
      atTop
      (𝓝 ((2 / ((r : ℝ) - 1)) *
        ((Nat.factorial (2 * r - 1) : ℝ) / ((Nat.factorial (r - 1) : ℝ) ^ 2 * 2 ^ (2 * r - 1)) -
          1 / 2))) := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have h := tendsto_polyaUrnMeasure_expected_abs_netProfit_div_n hr1 hr1
  rwa [integral_abs_mul_polyaLimitDensity_symm hr, factorial_ratio_mul_integral_eq hr] at h

/-- Asymptotics of the $n \to \infty$ limiting normalized expected profit in the symmetric Pólya
urn model: $\lim_{n \to \infty} \mathbb{E}|Z_n| / n = \frac{2}{\sqrt{\pi r}} + O(r^{-1})$ as
$r \to \infty$. -/
theorem isBigO_limUnder_polyaUrnMeasure_symm_expected_abs_sub :
    (fun r : ℕ ↦
      Filter.limUnder atTop
          (fun n : ℕ ↦ ∫ ω, |(netProfit n ω : ℝ)| / (n : ℝ) ∂polyaUrnMeasure r r n) -
        2 / Real.sqrt (Real.pi * (r : ℝ)))
      =O[atTop] (fun r : ℕ ↦ (r : ℝ)⁻¹) := by
  refine isBigO_polya_symm_expected_win_sub.congr' ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with r hr
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    rw [(tendsto_polyaUrnMeasure_expected_abs_netProfit_div_n hr1 hr1).limUnder_eq]
  · filter_upwards with r
    rw [Real.rpow_neg_one]

/-- Unnormalized symmetric Pólya expected winning profit expansion: there exists $C > 0$ such that
for every fixed $r \ge 2$ and all sufficiently large $n$,
$\left|\mathbb{E}|Z_n| - \frac{2n}{\sqrt{\pi r}}\right| \le C \frac{n}{r}$. -/
theorem exists_bound_polyaUrnMeasure_symm_expected_abs_netProfit :
    ∃ C > (0 : ℝ), ∀ r : ℕ, 2 ≤ r → ∀ᶠ n : ℕ in atTop,
      |∫ ω, |(netProfit n ω : ℝ)| ∂polyaUrnMeasure r r n -
          2 * (n : ℝ) / Real.sqrt (Real.pi * (r : ℝ))| ≤
        C * ((n : ℝ) / (r : ℝ)) := by
  rcases isBigO_polya_symm_expected_win_sub.bound with ⟨C₀, hC₀⟩
  rcases eventually_atTop.mp hC₀ with ⟨R₀, hR₀⟩
  let L : ℕ → ℝ := fun r ↦ ∫ x in (-1 : ℝ)..1, |x| * polyaLimitDensity r r x
  let C₁ : ℝ := max C₀ 0 +
    ∑ k ∈ Finset.Ico 2 R₀, (k : ℝ) * |L k - 2 / Real.sqrt (Real.pi * (k : ℝ))|
  have hC₁_nonneg : 0 ≤ C₁ := by
    refine add_nonneg (le_max_right _ _) (Finset.sum_nonneg fun k _ ↦ ?_)
    exact mul_nonneg (Nat.cast_nonneg k) (abs_nonneg _)
  have hL_bound : ∀ r : ℕ, 2 ≤ r → |L r - 2 / Real.sqrt (Real.pi * (r : ℝ))| ≤ C₁ / (r : ℝ) := by
    intro r hr
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
    by_cases hR : R₀ ≤ r
    · have hCr := hR₀ r hR
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le _),
        Real.rpow_neg_one] at hCr
      have h1 : |L r - 2 / Real.sqrt (Real.pi * (r : ℝ))| ≤ max C₀ 0 / (r : ℝ) :=
        hCr.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _)
          (inv_nonneg.mpr hr_pos.le)).trans_eq (by rw [div_eq_mul_inv]))
      have hle_sum : 0 ≤ ∑ k ∈ Finset.Ico 2 R₀,
          (k : ℝ) * |L k - 2 / Real.sqrt (Real.pi * (k : ℝ))| :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg k) (abs_nonneg _)
      exact h1.trans (div_le_div_of_nonneg_right (by linarith) hr_pos.le)
    · have hr_mem : r ∈ Finset.Ico 2 R₀ := Finset.mem_Ico.mpr ⟨hr, Nat.lt_of_not_le hR⟩
      have hterm : (r : ℝ) * |L r - 2 / Real.sqrt (Real.pi * (r : ℝ))| ≤
          ∑ k ∈ Finset.Ico 2 R₀, (k : ℝ) * |L k - 2 / Real.sqrt (Real.pi * (k : ℝ))| :=
        Finset.single_le_sum
          (f := fun k : ℕ ↦ (k : ℝ) * |L k - 2 / Real.sqrt (Real.pi * (k : ℝ))|)
          (fun k _ ↦ mul_nonneg (Nat.cast_nonneg k) (abs_nonneg _)) hr_mem
      exact (le_div_iff₀ hr_pos).mpr (by
        rw [mul_comm]
        exact hterm.trans (le_add_of_nonneg_left (le_max_right C₀ 0)))
  refine ⟨C₁ + 1, by linarith, fun r hr ↦ ?_⟩
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have htend := Metric.tendsto_atTop.mp
    (tendsto_polyaUrnMeasure_expected_abs_netProfit_div_n hr1 hr1)
    (1 / (r : ℝ)) (by positivity)
  rcases htend with ⟨N, hN⟩
  refine eventually_atTop.mpr ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hdiv_close : |∫ ω, |(netProfit n ω : ℝ)| / (n : ℝ) ∂polyaUrnMeasure r r n - L r| ≤
      1 / (r : ℝ) := by
    simpa [Real.dist_eq, L] using (hN n (le_trans (le_max_left _ _) hn)).le
  have htri :
      |(∫ ω, |(netProfit n ω : ℝ)| ∂polyaUrnMeasure r r n) / (n : ℝ) -
          2 / Real.sqrt (Real.pi * (r : ℝ))| ≤ (C₁ + 1) / (r : ℝ) := by
    rw [← MeasureTheory.integral_div (n : ℝ) (fun ω : GamePath n ↦ |(netProfit n ω : ℝ)|)]
    have h1 := abs_sub_le
      (∫ ω, |(netProfit n ω : ℝ)| / (n : ℝ) ∂polyaUrnMeasure r r n)
      (L r) (2 / Real.sqrt (Real.pi * (r : ℝ)))
    have hLr := hL_bound r hr
    exact h1.trans ((add_le_add hdiv_close hLr).trans_eq (by ring))
  have hscale :
      |∫ ω, |(netProfit n ω : ℝ)| ∂polyaUrnMeasure r r n -
          2 * (n : ℝ) / Real.sqrt (Real.pi * (r : ℝ))| =
        (n : ℝ) * |(∫ ω, |(netProfit n ω : ℝ)| ∂polyaUrnMeasure r r n) / (n : ℝ) -
          2 / Real.sqrt (Real.pi * (r : ℝ))| := by
    have hsub : ∫ ω, |(netProfit n ω : ℝ)| ∂polyaUrnMeasure r r n -
        2 * (n : ℝ) / Real.sqrt (Real.pi * (r : ℝ)) =
        (n : ℝ) * ((∫ ω, |(netProfit n ω : ℝ)| ∂polyaUrnMeasure r r n) / (n : ℝ) -
          2 / Real.sqrt (Real.pi * (r : ℝ))) := by
      field_simp [hn_pos.ne']
    rw [hsub, abs_mul, abs_of_pos hn_pos]
  rw [hscale]
  exact (mul_le_mul_of_nonneg_left htri hn_pos.le).trans_eq (by ring)

/-- Non-vacuity witness for `polyaLimitMeasure` and `polyaLimitDensity`: at $N_1 = 2, N_2 = 1$,
`polyaLimitMeasure 2 1` is a genuine probability measure assigning mass $3 / 4 \in (0, 1)$ to
$(0, 1)$. -/
theorem exists_nondegenerate_polyaAsymptotics_witness :
    ∃ (N₁ N₂ : ℝ),
      1 ≤ N₁ ∧ 1 ≤ N₂ ∧
        IsProbabilityMeasure (polyaLimitMeasure N₁ N₂) ∧
        (polyaLimitMeasure N₁ N₂).real (Ioo 0 1) = 3 / 4 ∧
        0 < (polyaLimitMeasure N₁ N₂).real (Ioo 0 1) ∧
        (polyaLimitMeasure N₁ N₂).real (Ioo 0 1) < 1 := by
  have hmass : (polyaLimitMeasure 2 1).real (Ioo 0 1) = 3 / 4 := by
    rw [polyaLimitMeasure_real_Ioo_zero_one (by norm_num) le_rfl,
      integral_one_sub_rpow_div_two_sub_rpow_eq_integral_beta (by norm_num) le_rfl]
    have hg3 : Real.Gamma ((2 : ℝ) + 1) = 2 := by
      rw [show (2 : ℝ) + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    have hg2 : Real.Gamma (2 : ℝ) = 1 := by
      rw [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    have hint_id : ∫ θ in (1 / 2 : ℝ)..1, θ ^ ((2 : ℝ) - 1) * (1 - θ) ^ ((1 : ℝ) - 1) =
        3 / 8 := by
      have hcongr : ∫ θ in (1 / 2 : ℝ)..1, θ ^ ((2 : ℝ) - 1) * (1 - θ) ^ ((1 : ℝ) - 1) =
          ∫ θ in (1 / 2 : ℝ)..1, θ := by
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        norm_num
      rw [hcongr, integral_id]
      norm_num
    rw [hg3, hg2, Real.Gamma_one, hint_id]
    norm_num
  exact ⟨2, 1, by norm_num, le_rfl,
    isProbabilityMeasure_polyaLimitMeasure (by norm_num) le_rfl, hmass, by linarith, by linarith⟩

end SymmetricPolyaRemark

end Papers.arxiv_2506_08782
