module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter M. Koolen, Muriel Felipe
   Pérez-Ortiz, Tyron Lardy, "A Generalisation of Ville's Inequality to Monotonic Lower Bounds
   and Thresholds", arXiv:2502.16019, https://arxiv.org/abs/2502.16019. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2502_16019.ContinuousBound

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# 1-Exp-Concave Dampeners and Induced Monotonic Thresholds

This module formalizes Appendix A of Koolen,
Pérez-Ortiz, and Lardy, *A Generalisation of Ville's Inequality to Monotonic Lower Bounds and
Thresholds* (`arXiv:2502.16019v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_16019.IsOneExpConcaveOn`,
  `Papers.arxiv_2502_16019.isOneExpConcaveOn_Ici_iff_sq_deriv_le_deriv2`,
  `Papers.arxiv_2502_16019.IsOneExpConcaveOn.deriv_neg_of_pos`.
- `Papers.arxiv_2502_16019.expConcaveThreshold`,
  `Papers.arxiv_2502_16019.monotoneOn_expConcaveThreshold`,
  `Papers.arxiv_2502_16019.integral_Ioi_deriv_div_expConcaveThreshold`,
  `Papers.arxiv_2502_16019.ville_expConcave_upper_bound`,
  `Papers.arxiv_2502_16019.ville_expConcave_upper_bound_delta`.
- `Papers.arxiv_2502_16019.polyDampener`,
  `Papers.arxiv_2502_16019.isOneExpConcaveOn_polyDampener`,
  `Papers.arxiv_2502_16019.ville_polyDampener_upper_bound`.
- `Papers.arxiv_2502_16019.logDampener`,
  `Papers.arxiv_2502_16019.isOneExpConcaveOn_logDampener`,
  `Papers.arxiv_2502_16019.tendsto_expConcaveThreshold_logDampener_div`,
  `Papers.arxiv_2502_16019.ville_logDampener_upper_bound`.

## Source correspondence

From `main.tex` (`arXiv:2502.16019v1`, lines 611–658):
`\label{sec:expcon}`, `\label{ex:exp_concave}`.
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2502_16019

private lemma zero_mem_Ici' : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := le_rfl

private lemma deriv_nonneg_of_monotoneOn_Ici' {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Ici 0))
    {t : ℝ} (ht : 0 < t) : 0 ≤ deriv f t := by
  rw [← derivWithin_of_mem_nhds (Ici_mem_nhds ht)]
  exact hf.derivWithin_nonneg

private lemma differentiableAt_of_differentiableOn_Ici' {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Set.Ici 0)) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ f t :=
  (hf t ht.le).differentiableAt (Ici_mem_nhds ht)

/-! ### `1`-exp-concave dampeners and induced monotonic thresholds -/

private lemma hasDerivAt_exp_neg {h : ℝ → ℝ} {ξ : ℝ} (hd : DifferentiableAt ℝ h ξ) :
    HasDerivAt (fun y ↦ Real.exp (-h y)) (-deriv h ξ * Real.exp (-h ξ)) ξ :=
  (hd.hasDerivAt.neg.exp).congr_deriv (mul_comm _ _)

private lemma rpow_le_rpow_of_exponent_nonpos_aux {x y p : ℝ}
    (hx : 0 < x) (hxy : x ≤ y) (hp : p ≤ 0) : y ^ p ≤ x ^ p := by
  have hy : 0 < y := hx.trans_le hxy
  rw [← neg_neg p, Real.rpow_neg hy.le, Real.rpow_neg hx.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx _) (Real.rpow_le_rpow hx.le hxy (neg_nonneg.mpr hp))

/-- A function `h : ℝ → ℝ` is `1`-exp-concave on `s` if `ξ ↦ Real.exp (-h ξ)` is concave on `s`. -/
def IsOneExpConcaveOn (h : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ConcaveOn ℝ s (fun ξ ↦ Real.exp (-h ξ))

theorem isOneExpConcaveOn_def (h : ℝ → ℝ) (s : Set ℝ) :
    IsOneExpConcaveOn h s = ConcaveOn ℝ s (fun ξ ↦ Real.exp (-h ξ)) := rfl

@[simp, grind =]
theorem isOneExpConcaveOn_iff (h : ℝ → ℝ) (s : Set ℝ) :
    IsOneExpConcaveOn h s ↔ ConcaveOn ℝ s (fun ξ ↦ Real.exp (-h ξ)) := Iff.rfl

/-- Scaling a `1`-exp-concave dampener `h` by `d ∈ [0, 1]` preserves `1`-exp-concavity. -/
theorem IsOneExpConcaveOn.const_mul_of_mem_Icc {h : ℝ → ℝ} {s : Set ℝ}
    (hh : IsOneExpConcaveOn h s) {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    IsOneExpConcaveOn (fun ξ ↦ d * h ξ) s := by
  rw [isOneExpConcaveOn_iff] at hh ⊢
  refine ⟨hh.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h1 : a * Real.exp (-h x) + b * Real.exp (-h y) ≤ Real.exp (-h (a * x + b * y)) :=
    hh.2 hx hy ha hb hab
  have h2 : a * (Real.exp (-h x)) ^ d + b * (Real.exp (-h y)) ^ d ≤
      (a * Real.exp (-h x) + b * Real.exp (-h y)) ^ d :=
    (Real.concaveOn_rpow hd.1 hd.2).2 (Real.exp_nonneg _) (Real.exp_nonneg _) ha hb hab
  have h3 := Real.rpow_le_rpow (add_nonneg (mul_nonneg ha (Real.exp_nonneg _))
    (mul_nonneg hb (Real.exp_nonneg _))) h1 hd.1
  have hexp_pow (z : ℝ) : (Real.exp (-h z)) ^ d = Real.exp (-(d * h z)) := by
    rw [← Real.exp_mul]; congr 1; ring
  simpa only [smul_eq_mul, hexp_pow] using h2.trans h3

/-- Second-derivative necessary condition: `IsOneExpConcaveOn h (Set.Ici 0)` implies
`deriv h ξ ^ 2 ≤ deriv (deriv h) ξ` for all `ξ ≥ 0`. -/
theorem IsOneExpConcaveOn.sq_deriv_le_deriv2 {h : ℝ → ℝ}
    (hh : IsOneExpConcaveOn h (Set.Ici 0))
    (hh_diff : ∀ ξ ≥ 0, DifferentiableAt ℝ h ξ)
    (hh_diff2 : ∀ ξ ≥ 0, DifferentiableAt ℝ (deriv h) ξ)
    {ξ : ℝ} (hξ : 0 ≤ ξ) :
    deriv h ξ ^ 2 ≤ deriv (deriv h) ξ := by
  let ψ : ℝ → ℝ := fun y ↦ Real.exp (-h y)
  have hψ_conv : ConvexOn ℝ (Set.Ici 0) (-ψ) := hh.neg
  let Φ : ℝ → ℝ := fun y ↦ -deriv h y * Real.exp (-h y)
  have hΦ_anti : AntitoneOn Φ (Set.Ici 0) := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · have hdx : HasDerivAt (-ψ) (-Φ x) x := (hasDerivAt_exp_neg (hh_diff x hx)).neg
      have hdy : HasDerivAt (-ψ) (-Φ y) y := (hasDerivAt_exp_neg (hh_diff y hy)).neg
      linarith [hψ_conv.le_slope_of_hasDerivAt hx hy hlt hdx,
        hψ_conv.slope_le_of_hasDerivAt hx hy hlt hdy]
  have hΦ_hasDeriv : HasDerivAt Φ ((-deriv (deriv h) ξ + deriv h ξ ^ 2) * Real.exp (-h ξ)) ξ := by
    have hd1 : HasDerivAt (fun y ↦ -deriv h y) (-deriv (deriv h) ξ) ξ :=
      (hh_diff2 ξ hξ).hasDerivAt.neg
    have hd2 := hasDerivAt_exp_neg (hh_diff ξ hξ)
    exact (hd1.mul hd2).congr_deriv (by ring)
  have htend := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
    hΦ_hasDeriv.hasDerivWithinAt
  have hslope_le : ∀ᶠ y in 𝓝[>] ξ, slope Φ ξ y ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin] with y (hy : ξ < y)
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hΦ_anti hξ (hξ.trans hy.le) hy.le)) (sub_pos.mpr hy).le
  linarith [nonpos_of_mul_nonpos_left (le_of_tendsto htend hslope_le) (Real.exp_pos (-h ξ))]

/-- Second-derivative sufficient condition for `IsOneExpConcaveOn h (Set.Ici 0)`. -/
theorem isOneExpConcaveOn_Ici_of_sq_deriv_le_deriv2 {h : ℝ → ℝ}
    (hh_cont : ContinuousOn h (Set.Ici 0))
    (hh_diff : ∀ ξ > 0, DifferentiableAt ℝ h ξ)
    (hh_diff2 : ∀ ξ > 0, DifferentiableAt ℝ (deriv h) ξ)
    (hineq : ∀ ξ > 0, deriv h ξ ^ 2 ≤ deriv (deriv h) ξ) :
    IsOneExpConcaveOn h (Set.Ici 0) := by
  rw [isOneExpConcaveOn_iff]
  let f' : ℝ → ℝ := fun ξ ↦ -deriv h ξ * Real.exp (-h ξ)
  let f'' : ℝ → ℝ := fun ξ ↦ (deriv h ξ ^ 2 - deriv (deriv h) ξ) * Real.exp (-h ξ)
  refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := f') (f'' := f'') (convex_Ici 0)
    (Real.continuous_exp.comp_continuousOn hh_cont.neg) ?_ ?_ ?_
  · intro ξ hξ; rw [interior_Ici] at hξ
    exact (hasDerivAt_exp_neg (hh_diff ξ hξ)).hasDerivWithinAt
  · intro ξ hξ; rw [interior_Ici] at hξ
    have hd : HasDerivAt f' (f'' ξ) ξ :=
      ((hh_diff2 ξ hξ).hasDerivAt.neg.mul (hasDerivAt_exp_neg (hh_diff ξ hξ))).congr_deriv
        (by dsimp [f'']; ring)
    exact hd.hasDerivWithinAt
  · intro ξ hξ; rw [interior_Ici] at hξ
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hineq ξ hξ)) (Real.exp_nonneg _)

/-- Exact second-derivative equivalence for `IsOneExpConcaveOn h (Set.Ici 0)`. -/
theorem isOneExpConcaveOn_Ici_iff_sq_deriv_le_deriv2 {h : ℝ → ℝ}
    (hh_diff : ∀ ξ ≥ 0, DifferentiableAt ℝ h ξ)
    (hh_diff2 : ∀ ξ ≥ 0, DifferentiableAt ℝ (deriv h) ξ) :
    IsOneExpConcaveOn h (Set.Ici 0) ↔ ∀ ξ ≥ 0, deriv h ξ ^ 2 ≤ deriv (deriv h) ξ :=
  ⟨fun hh _ hξ ↦ hh.sq_deriv_le_deriv2 hh_diff hh_diff2 hξ,
    fun hineq ↦ isOneExpConcaveOn_Ici_of_sq_deriv_le_deriv2
      (fun ξ hξ ↦ (hh_diff ξ hξ).continuousAt.continuousWithinAt)
      (fun ξ hξ ↦ hh_diff ξ hξ.le) (fun ξ hξ ↦ hh_diff2 ξ hξ.le)
      (fun ξ hξ ↦ hineq ξ hξ.le)⟩

/-- Any `1`-exp-concave function `h` on `[0, ∞)` with `Tendsto h atTop (𝓝 0)` is automatically
non-increasing and non-negative on `[0, ∞)`. -/
theorem IsOneExpConcaveOn.antitoneOn_of_tendsto_zero {h : ℝ → ℝ}
    (hh : IsOneExpConcaveOn h (Set.Ici 0)) (hh_lim : Tendsto h atTop (𝓝 0)) :
    AntitoneOn h (Set.Ici 0) ∧ ∀ ξ ≥ 0, 0 ≤ h ξ := by
  let ψ : ℝ → ℝ := fun ξ ↦ Real.exp (-h ξ)
  have hψ_lim : Tendsto ψ atTop (𝓝 1) := by
    have ht : Tendsto (fun ξ ↦ Real.exp (-h ξ)) atTop (𝓝 (Real.exp (-0))) :=
      (Real.continuous_exp.tendsto (-0)).comp hh_lim.neg
    simpa only [neg_zero, Real.exp_zero] using ht
  have hψ_mono : MonotoneOn ψ (Set.Ici 0) := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · by_contra! hgt
      have hs_neg : slope ψ x y < 0 := by
        rw [slope_def_field]
        exact div_neg_of_neg_of_pos (sub_neg.mpr hgt) (sub_pos.mpr hlt)
      have hupper : ∀ z > y, ψ z ≤ ψ y + slope ψ x y * (z - y) := fun z hz ↦ by
        have hsec := hh.slope_anti hy ⟨hx, hlt.ne⟩ ⟨hx.trans (hlt.trans hz).le, hz.ne'⟩
          (hlt.trans hz).le
        rw [slope_comm ψ y x, slope_def_field] at hsec
        have hmul := (div_le_iff₀ (sub_pos.mpr hz)).mp hsec
        linarith
      have hlim_bot : Tendsto (fun z ↦ ψ y + slope ψ x y * (z - y)) atTop atBot :=
        tendsto_const_nhds.add_atBot
          (Tendsto.const_mul_atTop_of_neg hs_neg (tendsto_id.atTop_add tendsto_const_nhds))
      obtain ⟨z, h1, hzy⟩ := ((tendsto_atBot.mp hlim_bot (-1)).and (eventually_gt_atTop y)).exists
      linarith [hupper z hzy, Real.exp_pos (-h z)]
  refine ⟨fun x hx y hy hxy ↦ by linarith [Real.exp_le_exp.mp (hψ_mono hx hy hxy)], fun ξ hξ ↦ ?_⟩
  have hψ_le_one : ψ ξ ≤ 1 :=
    ge_of_tendsto hψ_lim ((eventually_ge_atTop ξ).mono fun z hz ↦ hψ_mono hξ (hξ.trans hz) hz)
  linarith [Real.exp_le_one_iff.mp hψ_le_one]

/-- Any positive `1`-exp-concave function `h` on `[0, ∞)` differentiable at every `ξ ≥ 0` with
`Tendsto h atTop (𝓝 0)` satisfies `deriv h ξ < 0` for all `ξ ≥ 0`. -/
theorem IsOneExpConcaveOn.deriv_neg_of_pos {h : ℝ → ℝ}
    (hh : IsOneExpConcaveOn h (Set.Ici 0))
    (hh_diff : ∀ ξ ≥ 0, DifferentiableAt ℝ h ξ)
    (hh_pos : ∀ ξ ≥ 0, 0 < h ξ) (hh_lim : Tendsto h atTop (𝓝 0))
    {ξ : ℝ} (hξ : 0 ≤ ξ) : deriv h ξ < 0 := by
  let ψ : ℝ → ℝ := fun y ↦ Real.exp (-h y)
  have hψ_conv : ConvexOn ℝ (Set.Ici 0) (-ψ) := hh.neg
  have hψ_lim : Tendsto ψ atTop (𝓝 1) := by
    have ht : Tendsto (fun y ↦ Real.exp (-h y)) atTop (𝓝 (Real.exp (-0))) :=
      (Real.continuous_exp.tendsto (-0)).comp hh_lim.neg
    simpa only [neg_zero, Real.exp_zero] using ht
  have hψ_deriv : HasDerivAt (-ψ) (deriv h ξ * Real.exp (-h ξ)) ξ := by
    simpa only [neg_mul, neg_neg] using (hasDerivAt_exp_neg (hh_diff ξ hξ)).neg
  by_contra! hge
  have hd_nn : 0 ≤ deriv h ξ * Real.exp (-h ξ) := mul_nonneg hge (Real.exp_nonneg _)
  have hle_ξ : ∀ y > ξ, ψ y ≤ ψ ξ := fun y hy ↦ by
    have hsl := hψ_conv.le_slope_of_hasDerivAt hξ (hξ.trans hy.le) hy hψ_deriv
    rw [slope_def_field] at hsl
    have h1 := mul_nonneg (hd_nn.trans hsl) (sub_pos.mpr hy).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hy).ne'] at h1
    simp only [Pi.neg_apply] at h1
    linarith
  have hone_le : 1 ≤ ψ ξ :=
    le_of_tendsto hψ_lim ((eventually_gt_atTop ξ).mono fun y hy ↦ hle_ξ y hy)
  linarith [Real.exp_lt_one_iff.mpr (neg_neg_of_pos (hh_pos ξ hξ))]

/-- Threshold curve `g(t) = -1 / deriv h (f t) - f t` induced by dampener `h` and floor `f`. -/
noncomputable def expConcaveThreshold (h f : ℝ → ℝ) (t : ℝ) : ℝ :=
  -1 / deriv h (f t) - f t

theorem expConcaveThreshold_def (h f : ℝ → ℝ) :
    expConcaveThreshold h f = fun t ↦ -1 / deriv h (f t) - f t := rfl

@[simp, grind =]
theorem expConcaveThreshold_apply (h f : ℝ → ℝ) (t : ℝ) :
    expConcaveThreshold h f t = -1 / deriv h (f t) - f t := rfl

/-- Derivative formula for `expConcaveThreshold h f` on `(0, ∞)`. -/
theorem deriv_expConcaveThreshold {h f : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Ici 0)) (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    (hf0 : 0 ≤ f 0) (hh_diff2 : ∀ ξ ≥ 0, DifferentiableAt ℝ (deriv h) ξ)
    (hh'_ne : ∀ ξ ≥ 0, deriv h ξ ≠ 0) {t : ℝ} (ht : 0 < t) :
    deriv (expConcaveThreshold h f) t =
      (deriv (deriv h) (f t) / deriv h (f t) ^ 2 - 1) * deriv f t := by
  have hft : 0 ≤ f t := hf0.trans (hf zero_mem_Ici' ht.le ht.le)
  have hdf := (differentiableAt_of_differentiableOn_Ici' hf_diff ht).hasDerivAt
  have hdh_comp : HasDerivAt (fun u ↦ deriv h (f u)) (deriv (deriv h) (f t) * deriv f t) t :=
    (hh_diff2 (f t) hft).hasDerivAt.comp t hdf
  have hinv : HasDerivAt (fun u ↦ -1 / deriv h (f u))
      (deriv (deriv h) (f t) * deriv f t / deriv h (f t) ^ 2) t := by
    refine (((hdh_comp.inv (hh'_ne (f t) hft)).neg).congr_of_eventuallyEq ?_).congr_deriv (by ring)
    exact Eventually.of_forall fun u ↦ by simp [neg_div, one_div]
  have hsub := (hinv.sub hdf).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ (expConcaveThreshold_apply h f u).symm)
  exact (hsub.congr_deriv (by ring)).deriv

/-- Monotonicity and positivity of `expConcaveThreshold h f` on `[0, ∞)`. -/
theorem monotoneOn_expConcaveThreshold {h f : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Ici 0)) (hf0 : f 0 = 0)
    (hh : IsOneExpConcaveOn h (Set.Ici 0))
    (hh_diff : ∀ ξ ≥ 0, DifferentiableAt ℝ h ξ)
    (hh_diff2 : ∀ ξ ≥ 0, DifferentiableAt ℝ (deriv h) ξ)
    (hh_pos : ∀ ξ ≥ 0, 0 < h ξ) (hh_lim : Tendsto h atTop (𝓝 0)) :
    MonotoneOn (expConcaveThreshold h f) (Set.Ici 0) ∧
      0 < expConcaveThreshold h f 0 ∧
      ∀ t ≥ 0, 0 < expConcaveThreshold h f t := by
  let U : ℝ → ℝ := fun ξ ↦ -1 / deriv h ξ - ξ
  have hdh_neg : ∀ ξ ≥ 0, deriv h ξ < 0 := fun _ hξ ↦
    hh.deriv_neg_of_pos hh_diff hh_pos hh_lim hξ
  have hU_hasDeriv : ∀ ξ ≥ 0, HasDerivAt U (deriv (deriv h) ξ / deriv h ξ ^ 2 - 1) ξ :=
    fun ξ hξ ↦ by
      have h2 : HasDerivAt (fun y ↦ -1 / deriv h y) (deriv (deriv h) ξ / deriv h ξ ^ 2) ξ := by
        refine ((((hh_diff2 ξ hξ).hasDerivAt.inv (hdh_neg ξ hξ).ne).neg).congr_of_eventuallyEq
          ?_).congr_deriv (by ring)
        exact Eventually.of_forall fun y ↦ by simp [neg_div, one_div]
      exact (h2.sub (hasDerivAt_id' ξ)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hU_cont : ContinuousOn U (Set.Ici 0) :=
    fun ξ hξ ↦ (hU_hasDeriv ξ hξ).continuousAt.continuousWithinAt
  have hU_diff : DifferentiableOn ℝ U (interior (Set.Ici 0)) := by
    rw [interior_Ici]
    exact fun ξ hξ ↦ (hU_hasDeriv ξ hξ.le).differentiableAt.differentiableWithinAt
  have hU'_nn : ∀ ξ ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ deriv U ξ := by
    rw [interior_Ici]; intro ξ hξ
    rw [(hU_hasDeriv ξ hξ.le).deriv]
    have hdiv : 1 ≤ deriv (deriv h) ξ / deriv h ξ ^ 2 :=
      (one_le_div (sq_pos_of_ne_zero (hdh_neg ξ hξ.le).ne)).mpr
        (hh.sq_deriv_le_deriv2 hh_diff hh_diff2 hξ.le)
    linarith
  have hU_mono := monotoneOn_of_deriv_nonneg (convex_Ici 0) hU_cont hU_diff hU'_nn
  have hf_maps : Set.MapsTo f (Set.Ici 0) (Set.Ici 0) := fun t ht ↦ by
    change 0 ≤ f t; rw [← hf0]; exact hf zero_mem_Ici' ht ht
  have hg_mono : MonotoneOn (expConcaveThreshold h f) (Set.Ici 0) := hU_mono.comp hf hf_maps
  have hg0_pos : 0 < expConcaveThreshold h f 0 := by
    simp only [expConcaveThreshold_apply, hf0, sub_zero, neg_div]
    exact neg_pos.mpr (div_neg_of_pos_of_neg zero_lt_one (hdh_neg 0 le_rfl))
  exact ⟨hg_mono, hg0_pos, fun t ht ↦ hg0_pos.trans_le (hg_mono zero_mem_Ici' ht ht)⟩

/-- Integrability and exact evaluation of the continuous Ville integral for
`expConcaveThreshold h f`: `∫ t in Set.Ioi 0, deriv f t / (expConcaveThreshold h f t + f t) = h 0`.
-/
theorem integral_Ioi_deriv_div_expConcaveThreshold {h f : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Ici 0)) (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    (hf0 : f 0 = 0) (hf_lim : Tendsto f atTop atTop)
    (hh : IsOneExpConcaveOn h (Set.Ici 0))
    (hh_diff : ∀ ξ ≥ 0, DifferentiableAt ℝ h ξ)
    (hh_pos : ∀ ξ ≥ 0, 0 < h ξ) (hh_lim : Tendsto h atTop (𝓝 0)) :
    IntegrableOn (fun t ↦ deriv f t / (expConcaveThreshold h f t + f t)) (Set.Ioi 0) ∧
      (∫ t in Set.Ioi (0 : ℝ), deriv f t / (expConcaveThreshold h f t + f t)) = h 0 ∧
      -(∫ t in Set.Ioi (0 : ℝ), deriv f t / (expConcaveThreshold h f t + f t)) = -h 0 := by
  have hdh_neg : ∀ ξ ≥ 0, deriv h ξ < 0 := fun _ hξ ↦
    hh.deriv_neg_of_pos hh_diff hh_pos hh_lim hξ
  let Φ : ℝ → ℝ := fun t ↦ -h (f t)
  have hcont : ContinuousWithinAt Φ (Set.Ici 0) 0 :=
    (((hh_diff (f 0) (by rw [hf0])).continuousAt).comp_continuousWithinAt
      (hf_diff.continuousOn 0 zero_mem_Ici')).neg
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt Φ (deriv f t / (expConcaveThreshold h f t + f t)) t := fun t ht ↦ by
    have hft : 0 ≤ f t := by rw [← hf0]; exact hf zero_mem_Ici' ht.le ht.le
    have hdf := (differentiableAt_of_differentiableOn_Ici' hf_diff ht).hasDerivAt
    have hcomp : HasDerivAt Φ (-(deriv h (f t) * deriv f t)) t :=
      (((hh_diff (f t) hft).hasDerivAt.comp t hdf).neg).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    refine hcomp.congr_deriv ?_
    simp only [expConcaveThreshold_apply, sub_add_cancel]
    have hne : deriv h (f t) ≠ 0 := (hdh_neg (f t) hft).ne
    field_simp
  have hnn : ∀ t ∈ Set.Ioi (0 : ℝ),
      0 ≤ deriv f t / (expConcaveThreshold h f t + f t) := fun t ht ↦ by
    have hft : 0 ≤ f t := by rw [← hf0]; exact hf zero_mem_Ici' ht.le ht.le
    simp only [expConcaveThreshold_apply, sub_add_cancel, neg_div]
    exact div_nonneg (deriv_nonneg_of_monotoneOn_Ici' hf ht)
      (neg_pos.mpr (div_neg_of_pos_of_neg zero_lt_one (hdh_neg (f t) hft))).le
  have hlim_Φ : Tendsto Φ atTop (𝓝 0) := by
    have hc : Tendsto (fun t ↦ h (f t)) atTop (𝓝 0) := hh_lim.comp hf_lim
    simpa only [Φ, neg_zero] using hc.neg
  have hint := integrableOn_Ioi_deriv_of_nonneg hcont hderiv hnn hlim_Φ
  have heval := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hlim_Φ
  simp only [Φ, hf0, zero_sub, neg_neg] at heval
  exact ⟨hint, heval, by rw [heval]⟩

/-- **Crossing-probability bound for `1`-exp-concave dampener thresholds**. -/
theorem ville_expConcave_upper_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {h f : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Ici 0)) (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    (hf0 : f 0 = 0) (hf_lim : Tendsto f atTop atTop)
    (hh : IsOneExpConcaveOn h (Set.Ici 0))
    (hh_diff : ∀ ξ ≥ 0, DifferentiableAt ℝ h ξ)
    (hh_diff2 : ∀ ξ ≥ 0, DifferentiableAt ℝ (deriv h) ξ)
    (hh_pos : ∀ ξ ≥ 0, 0 < h ξ) (hh_lim : Tendsto h atTop (𝓝 0))
    {M : ℕ → Ω → ℝ} (hM : Supermartingale M ℱ P)
    (hM_low : ∀ n : ℕ, ∀ ω, -f n ≤ M n ω) (hM0 : ∫ ω, M 0 ω ∂P ≤ 0) :
    P.real {ω | ∃ n : ℕ, expConcaveThreshold h f n ≤ M n ω} ≤ 1 - Real.exp (-h 0) := by
  obtain ⟨hg_mono, hg0_pos, _⟩ :=
    monotoneOn_expConcaveThreshold hf hf0 hh hh_diff hh_diff2 hh_pos hh_lim
  obtain ⟨hint, _, heval⟩ :=
    integral_Ioi_deriv_div_expConcaveThreshold hf hf_diff hf0 hf_lim hh hh_diff hh_pos hh_lim
  have hM0_ge : 0 ≤ ∫ ω, M 0 ω ∂P := by
    simpa [hf0] using integral_zero_ge_neg_floor (f := fun n : ℕ ↦ f n) (hM.integrable 0) (hM_low 0)
  have hM0_eq : ∫ ω, M 0 ω ∂P = 0 := le_antisymm hM0 hM0_ge
  have hb := ville_continuous_upper_bound hf hf_diff hg_mono (by linarith) hint hM hM_low
    (hM0.trans hg0_pos.le)
  rw [hM0_eq, hf0, sub_zero, add_zero, div_self hg0_pos.ne', one_mul, heval] at hb
  exact hb

/-- Calibrated `δ`-level exp-concave threshold bound (`h 0 = -Real.log (1 - δ)`). -/
theorem ville_expConcave_upper_bound_delta {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {h f : ℝ → ℝ} {δ : ℝ}
    (hf : MonotoneOn f (Set.Ici 0)) (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    (hf0 : f 0 = 0) (hf_lim : Tendsto f atTop atTop)
    (hh : IsOneExpConcaveOn h (Set.Ici 0))
    (hh_diff : ∀ ξ ≥ 0, DifferentiableAt ℝ h ξ)
    (hh_diff2 : ∀ ξ ≥ 0, DifferentiableAt ℝ (deriv h) ξ)
    (hh_pos : ∀ ξ ≥ 0, 0 < h ξ) (hh_lim : Tendsto h atTop (𝓝 0))
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hh0 : h 0 = -Real.log (1 - δ))
    {M : ℕ → Ω → ℝ} (hM : Supermartingale M ℱ P)
    (hM_low : ∀ n : ℕ, ∀ ω, -f n ≤ M n ω) (hM0 : ∫ ω, M 0 ω ∂P ≤ 0) :
    P.real {ω | ∃ n : ℕ, expConcaveThreshold h f n ≤ M n ω} ≤ δ := by
  refine (ville_expConcave_upper_bound hf hf_diff hf0 hf_lim hh hh_diff hh_diff2 hh_pos hh_lim
    hM hM_low hM0).trans_eq ?_
  rw [hh0, neg_neg, Real.exp_log (sub_pos.mpr hδ.2)]; ring

/-! ### Polynomial dampener family -/

private lemma hasDerivAt_affine (a b ξ : ℝ) : HasDerivAt (fun y ↦ a * y + b) a ξ :=
  (((hasDerivAt_id' ξ).const_mul a).add_const b).congr_deriv (mul_one a)

private lemma isOpen_affine_gt (a b c : ℝ) : IsOpen {y : ℝ | c < a * y + b} :=
  isOpen_lt continuous_const ((continuous_const.mul continuous_id).add continuous_const)

/-- Polynomial dampener `h(ξ) = (a ξ + b)^{1 - c} / (a (c - 1))` (`c > 1`, `a, b > 0`). -/
noncomputable def polyDampener (a b c : ℝ) (ξ : ℝ) : ℝ :=
  (a * ξ + b) ^ (1 - c) / (a * (c - 1))

theorem polyDampener_def (a b c : ℝ) :
    polyDampener a b c = fun ξ ↦ (a * ξ + b) ^ (1 - c) / (a * (c - 1)) := rfl

@[simp, grind =]
theorem polyDampener_apply (a b c : ℝ) (ξ : ℝ) :
    polyDampener a b c ξ = (a * ξ + b) ^ (1 - c) / (a * (c - 1)) := rfl

/-- At `c = 2` (`0 < a * ξ + b`), `polyDampener a b 2 ξ = 1 / (a * (a * ξ + b))`. -/
theorem polyDampener_two_eq {a b ξ : ℝ} (hpos : 0 < a * ξ + b) :
    polyDampener a b 2 ξ = 1 / (a * (a * ξ + b)) := by
  rw [polyDampener_apply, show (1 : ℝ) - 2 = -1 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num,
    mul_one, Real.rpow_neg hpos.le, Real.rpow_one, div_eq_mul_inv, ← mul_inv,
    mul_comm (a * ξ + b) a, one_div]

private lemma hasDerivAt_polyDampener_of_pos {a b c ξ : ℝ}
    (ha : 0 < a) (hc : 1 < c) (hpos : 0 < a * ξ + b) :
    HasDerivAt (polyDampener a b c) (-(a * ξ + b) ^ (-c)) ξ := by
  refine (((hasDerivAt_affine a b ξ).rpow_const (p := 1 - c) (Or.inl hpos.ne')).div_const
    (a * (c - 1))).congr_deriv ?_
  have ha_ne : a ≠ 0 := ha.ne'
  have hc_ne : c - 1 ≠ 0 := (sub_pos.mpr hc).ne'
  rw [show 1 - c - 1 = -c by ring]; field_simp; ring

/-- First and second derivatives of `polyDampener a b c` on `a * ξ + b > 0`. -/
theorem deriv_and_deriv2_polyDampener {a b c ξ : ℝ}
    (ha : 0 < a) (hc : 1 < c) (hpos : 0 < a * ξ + b) :
    DifferentiableAt ℝ (polyDampener a b c) ξ ∧
      deriv (polyDampener a b c) ξ = -(a * ξ + b) ^ (-c) ∧
      DifferentiableAt ℝ (deriv (polyDampener a b c)) ξ ∧
      deriv (deriv (polyDampener a b c)) ξ = a * c * (a * ξ + b) ^ (-c - 1) := by
  have hd1 := hasDerivAt_polyDampener_of_pos ha hc hpos
  have hev : deriv (polyDampener a b c) =ᶠ[𝓝 ξ] fun y ↦ -(a * y + b) ^ (-c) := by
    filter_upwards [(isOpen_affine_gt a b 0).mem_nhds hpos] with y hy
    exact (hasDerivAt_polyDampener_of_pos ha hc hy).deriv
  have hd2_fun : HasDerivAt (fun y ↦ -(a * y + b) ^ (-c)) (a * c * (a * ξ + b) ^ (-c - 1)) ξ := by
    convert (((hasDerivAt_affine a b ξ).rpow_const (p := -c)
      (Or.inl hpos.ne')).neg).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) using 1
    ring
  have hd2 := hd2_fun.congr_of_eventuallyEq hev
  exact ⟨hd1.differentiableAt, hd1.deriv, hd2.differentiableAt, hd2.deriv⟩

/-- Positivity, decay to `0`, and `1`-exp-concavity of `polyDampener a b c` on `[0, ∞)`. -/
theorem isOneExpConcaveOn_polyDampener {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 1 < c) (habc : b ^ (1 - c) ≤ a * c) :
    IsOneExpConcaveOn (polyDampener a b c) (Set.Ici 0) ∧
      (∀ ξ ≥ 0, 0 < polyDampener a b c ξ) ∧
      Tendsto (polyDampener a b c) atTop (𝓝 0) := by
  have hpos_on : ∀ ξ ≥ 0, 0 < a * ξ + b := fun ξ hξ ↦ by positivity
  have hexp_conc : IsOneExpConcaveOn (polyDampener a b c) (Set.Ici 0) := by
    rw [isOneExpConcaveOn_Ici_iff_sq_deriv_le_deriv2
      (fun ξ hξ ↦ (deriv_and_deriv2_polyDampener ha hc (hpos_on ξ hξ)).1)
      (fun ξ hξ ↦ (deriv_and_deriv2_polyDampener ha hc (hpos_on ξ hξ)).2.2.1)]
    intro ξ hξ
    have hp := hpos_on ξ hξ
    obtain ⟨_, hd1, _, hd2⟩ := deriv_and_deriv2_polyDampener ha hc hp
    rw [hd1, hd2, neg_sq, ← Real.rpow_natCast, Nat.cast_two, ← Real.rpow_mul hp.le,
      show -c * 2 = (1 - c) + (-c - 1) by ring, Real.rpow_add hp]
    exact mul_le_mul_of_nonneg_right
      ((rpow_le_rpow_of_exponent_nonpos_aux hb (by nlinarith) (by linarith)).trans habc)
      (Real.rpow_pos_of_pos hp _).le
  have hlim : Tendsto (polyDampener a b c) atTop (𝓝 0) := by
    have hrpow : Tendsto (fun ξ ↦ (a * ξ + b) ^ (1 - c)) atTop (𝓝 0) := by
      rw [show 1 - c = -(c - 1) by ring]
      exact (tendsto_rpow_neg_atTop (sub_pos.mpr hc)).comp
        ((tendsto_id.const_mul_atTop ha).atTop_add tendsto_const_nhds)
    simpa only [polyDampener_def, zero_div] using hrpow.div_const (a * (c - 1))
  exact ⟨hexp_conc,
    fun ξ hξ ↦ div_pos (Real.rpow_pos_of_pos (hpos_on ξ hξ) _) (mul_pos ha (sub_pos.mpr hc)),
    hlim⟩

/-- Closed-form expression `expConcaveThreshold (polyDampener a b c) f t = (a * f t + b) ^ c - f t`.
-/
theorem expConcaveThreshold_polyDampener {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 1 < c)
    {f : ℝ → ℝ} {t : ℝ} (hft : 0 ≤ f t) :
    expConcaveThreshold (polyDampener a b c) f t = (a * f t + b) ^ c - f t := by
  have hp : 0 < a * f t + b := by positivity
  rw [expConcaveThreshold_apply, (deriv_and_deriv2_polyDampener ha hc hp).2.1,
    neg_div_neg_eq, one_div, ← Real.rpow_neg hp.le, neg_neg]

/-- Concrete supermartingale crossing bound for `polyDampener a b c`. -/
theorem ville_polyDampener_upper_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {a b c : ℝ} {f : ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 1 < c) (habc : b ^ (1 - c) ≤ a * c)
    (hf : MonotoneOn f (Set.Ici 0)) (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    (hf0 : f 0 = 0) (hf_lim : Tendsto f atTop atTop)
    {M : ℕ → Ω → ℝ} (hM : Supermartingale M ℱ P)
    (hM_low : ∀ n : ℕ, ∀ ω, -f n ≤ M n ω) (hM0 : ∫ ω, M 0 ω ∂P ≤ 0) :
    P.real {ω | ∃ n : ℕ, (a * f n + b) ^ c - f n ≤ M n ω} ≤
      1 - Real.exp (-(b ^ (1 - c) / (a * (c - 1)))) := by
  obtain ⟨hexp, hpos, hlim⟩ := isOneExpConcaveOn_polyDampener ha hb hc habc
  have hpos_on : ∀ ξ ≥ 0, 0 < a * ξ + b := fun ξ hξ ↦ by positivity
  have hbound := ville_expConcave_upper_bound hf hf_diff hf0 hf_lim hexp
    (fun ξ hξ ↦ (deriv_and_deriv2_polyDampener ha hc (hpos_on ξ hξ)).1)
    (fun ξ hξ ↦ (deriv_and_deriv2_polyDampener ha hc (hpos_on ξ hξ)).2.2.1)
    hpos hlim hM hM_low hM0
  have hset : {ω | ∃ n : ℕ, (a * f n + b) ^ c - f n ≤ M n ω} =
      {ω | ∃ n : ℕ, expConcaveThreshold (polyDampener a b c) f n ≤ M n ω} := by
    ext ω; refine exists_congr fun n ↦ ?_
    have hfn : 0 ≤ f n := by
      rw [← hf0]; exact hf zero_mem_Ici' (Nat.cast_nonneg n) (Nat.cast_nonneg n)
    rw [expConcaveThreshold_polyDampener ha hb hc hfn]
  rw [hset]
  simpa only [polyDampener_apply, mul_zero, zero_add] using hbound

/-! ### Fat-tailed logarithmic dampener family and threshold asymptotics -/

/-- Fat-tailed logarithmic dampener `h(ξ) = 1 / Real.log (a * ξ + b) ^ (c - 1)`. -/
noncomputable def logDampener (a b c : ℝ) (ξ : ℝ) : ℝ :=
  1 / Real.log (a * ξ + b) ^ (c - 1)

theorem logDampener_def (a b c : ℝ) :
    logDampener a b c = fun ξ ↦ 1 / Real.log (a * ξ + b) ^ (c - 1) := rfl

@[simp, grind =]
theorem logDampener_apply (a b c : ℝ) (ξ : ℝ) :
    logDampener a b c ξ = 1 / Real.log (a * ξ + b) ^ (c - 1) := rfl

private lemma hasDerivAt_logDampener_of_one_lt {a b c ξ : ℝ}
    (_ha : 0 < a) (_hc : 1 < c) (hgt : 1 < a * ξ + b) :
    HasDerivAt (logDampener a b c)
      (-(c - 1) * a * Real.log (a * ξ + b) ^ (-c) / (a * ξ + b)) ξ := by
  have hev : logDampener a b c =ᶠ[𝓝 ξ] fun y ↦ Real.log (a * y + b) ^ (1 - c) := by
    filter_upwards [(isOpen_affine_gt a b 1).mem_nhds hgt] with y hy
    rw [logDampener_apply, one_div, ← Real.rpow_neg (Real.log_pos hy).le]; congr 1; ring
  have hrpow : HasDerivAt (fun y ↦ Real.log (a * y + b) ^ (1 - c))
      (-(c - 1) * a * Real.log (a * ξ + b) ^ (-c) / (a * ξ + b)) ξ := by
    convert ((hasDerivAt_affine a b ξ).log (zero_lt_one.trans hgt).ne').rpow_const
      (p := 1 - c) (Or.inl (Real.log_pos hgt).ne') using 1
    rw [show 1 - c - 1 = -c by ring]; ring
  exact hrpow.congr_of_eventuallyEq hev

/-- First and second derivatives of `logDampener a b c` on `1 < a * ξ + b`. -/
theorem deriv_and_deriv2_logDampener {a b c ξ : ℝ}
    (ha : 0 < a) (hc : 1 < c) (hgt : 1 < a * ξ + b) :
    DifferentiableAt ℝ (logDampener a b c) ξ ∧
      deriv (logDampener a b c) ξ =
        -(c - 1) * a * Real.log (a * ξ + b) ^ (-c) / (a * ξ + b) ∧
      DifferentiableAt ℝ (deriv (logDampener a b c)) ξ ∧
      deriv (deriv (logDampener a b c)) ξ =
        (c - 1) * a ^ 2 / (a * ξ + b) ^ 2 *
          (c * Real.log (a * ξ + b) ^ (-c - 1) + Real.log (a * ξ + b) ^ (-c)) := by
  have hd1 := hasDerivAt_logDampener_of_one_lt ha hc hgt
  have hpos : 0 < a * ξ + b := zero_lt_one.trans hgt
  have hev : deriv (logDampener a b c) =ᶠ[𝓝 ξ]
      fun y ↦ -(c - 1) * a * (Real.log (a * y + b) ^ (-c) * (a * y + b)⁻¹) := by
    filter_upwards [(isOpen_affine_gt a b 1).mem_nhds hgt] with y hy
    rw [(hasDerivAt_logDampener_of_one_lt ha hc hy).deriv]; ring
  have hlin := hasDerivAt_affine a b ξ
  have hp1 := (hlin.log hpos.ne').rpow_const (p := -c) (Or.inl (Real.log_pos hgt).ne')
  have hd2_fun : HasDerivAt
      (fun y ↦ -(c - 1) * a * (Real.log (a * y + b) ^ (-c) * (a * y + b)⁻¹))
      ((c - 1) * a ^ 2 / (a * ξ + b) ^ 2 *
        (c * Real.log (a * ξ + b) ^ (-c - 1) + Real.log (a * ξ + b) ^ (-c))) ξ := by
    have hmul := (hp1.mul (hlin.inv hpos.ne')).const_mul (-(c - 1) * a)
    refine hmul.congr_deriv ?_
    have hne : a * ξ + b ≠ 0 := hpos.ne'
    have hexp : -c - 1 = -1 - c := by ring
    rw [hexp]; dsimp only [Pi.inv_apply]; field_simp; ring
  have hd2 := hd2_fun.congr_of_eventuallyEq hev
  exact ⟨hd1.differentiableAt, hd1.deriv, hd2.differentiableAt, hd2.deriv⟩

/-- Positivity, decay to `0`, and `1`-exp-concavity of `logDampener a b c` on `[0, ∞)`. -/
theorem isOneExpConcaveOn_logDampener {a b c : ℝ}
    (ha : 0 < a) (hb : Real.exp 1 ≤ b) (hc : 1 < c) :
    IsOneExpConcaveOn (logDampener a b c) (Set.Ici 0) ∧
      (∀ ξ ≥ 0, 0 < logDampener a b c ξ) ∧
      Tendsto (logDampener a b c) atTop (𝓝 0) := by
  have he_gt_one : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hgt_on : ∀ ξ ≥ 0, 1 < a * ξ + b := fun ξ hξ ↦ by nlinarith
  have hexp_conc : IsOneExpConcaveOn (logDampener a b c) (Set.Ici 0) := by
    rw [isOneExpConcaveOn_Ici_iff_sq_deriv_le_deriv2
      (fun ξ hξ ↦ (deriv_and_deriv2_logDampener ha hc (hgt_on ξ hξ)).1)
      (fun ξ hξ ↦ (deriv_and_deriv2_logDampener ha hc (hgt_on ξ hξ)).2.2.1)]
    intro ξ hξ
    have hgt := hgt_on ξ hξ
    have hpos : 0 < a * ξ + b := zero_lt_one.trans hgt
    have hlog_ge_one : 1 ≤ Real.log (a * ξ + b) := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (by nlinarith)
    have hlog_pos : 0 < Real.log (a * ξ + b) := zero_lt_one.trans_le hlog_ge_one
    obtain ⟨_, hd1, _, hd2⟩ := deriv_and_deriv2_logDampener ha hc hgt
    rw [hd1, hd2]
    let L : ℝ := Real.log (a * ξ + b)
    have hsq_rew : (-(c - 1) * a * L ^ (-c) / (a * ξ + b)) ^ 2 =
        (c - 1) * a ^ 2 / (a * ξ + b) ^ 2 * ((c - 1) * L ^ (1 - c) * L ^ (-c - 1)) := by
      have hexp : L ^ (-c) * L ^ (-c) = L ^ (1 - c) * L ^ (-c - 1) := by
        rw [← Real.rpow_add hlog_pos, ← Real.rpow_add hlog_pos]; congr 1; ring
      have hne : a * ξ + b ≠ 0 := hpos.ne'
      calc (-(c - 1) * a * L ^ (-c) / (a * ξ + b)) ^ 2
          = (c - 1) ^ 2 * a ^ 2 / (a * ξ + b) ^ 2 * (L ^ (-c) * L ^ (-c)) := by field_simp
        _ = (c - 1) * a ^ 2 / (a * ξ + b) ^ 2 * ((c - 1) * L ^ (1 - c) * L ^ (-c - 1)) := by
            rw [hexp]; ring
    rw [hsq_rew]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hLrpow_le : L ^ (1 - c) ≤ 1 := by
      simpa only [Real.one_rpow] using
        rpow_le_rpow_of_exponent_nonpos_aux zero_lt_one hlog_ge_one (by linarith)
    exact (mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_pos_of_pos hlog_pos _).le).trans
      (le_add_of_nonneg_right (Real.rpow_pos_of_pos hlog_pos _).le)
  have hlim : Tendsto (logDampener a b c) atTop (𝓝 0) := by
    have hrpow_top : Tendsto (fun ξ ↦ Real.log (a * ξ + b) ^ (c - 1)) atTop atTop :=
      (tendsto_rpow_atTop (sub_pos.mpr hc)).comp
        (Real.tendsto_log_atTop.comp ((tendsto_id.const_mul_atTop ha).atTop_add tendsto_const_nhds))
    exact (tendsto_inv_atTop_zero.comp hrpow_top).congr fun ξ ↦ by
      simp [logDampener_apply, one_div]
  exact ⟨hexp_conc,
    fun ξ hξ ↦ div_pos zero_lt_one (Real.rpow_pos_of_pos (Real.log_pos (hgt_on ξ hξ)) _), hlim⟩

/-- Closed-form expression for `expConcaveThreshold (logDampener a b c) f t`. -/
theorem expConcaveThreshold_logDampener {a b c : ℝ}
    (ha : 0 < a) (hb : Real.exp 1 ≤ b) (hc : 1 < c) {f : ℝ → ℝ} {t : ℝ} (hft : 0 ≤ f t) :
    expConcaveThreshold (logDampener a b c) f t =
      (a * f t + b) * Real.log (a * f t + b) ^ c / (a * (c - 1)) - f t := by
  have he_gt_one : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hgt : 1 < a * f t + b := by nlinarith
  have hpos : 0 < a * f t + b := zero_lt_one.trans hgt
  have hlp : 0 < Real.log (a * f t + b) := Real.log_pos hgt
  rw [expConcaveThreshold_apply, (deriv_and_deriv2_logDampener ha hc hgt).2.1, Real.rpow_neg hlp.le]
  have ha_ne : a ≠ 0 := ha.ne'
  have hc_ne : c - 1 ≠ 0 := (sub_pos.mpr hc).ne'
  have hrc_ne : Real.log (a * f t + b) ^ c ≠ 0 := (Real.rpow_pos_of_pos hlp c).ne'
  have hp_ne : a * f t + b ≠ 0 := hpos.ne'
  field_simp

/-- Exact asymptotic growth of `expConcaveThreshold (logDampener a b c) f`: whenever
`Tendsto (fun n : ℕ ↦ f n) atTop atTop` (`0 < a`, `Real.exp 1 ≤ b`, `1 < c`),
`g(n) / (f(n) * (ln f(n))^c) → 1 / (c - 1)` and
`g(n) / (f(n) * (ln f(n))^c / (c - 1)) → 1`. -/
theorem tendsto_expConcaveThreshold_logDampener_div {a b c : ℝ}
    (ha : 0 < a) (hb : Real.exp 1 ≤ b) (hc : 1 < c) {f : ℝ → ℝ}
    (hf_lim : Tendsto (fun n : ℕ ↦ f n) atTop atTop) :
    Tendsto (fun n : ℕ ↦
        expConcaveThreshold (logDampener a b c) f n / (f n * Real.log (f n) ^ c))
      atTop (𝓝 (1 / (c - 1))) ∧
    Tendsto (fun n : ℕ ↦
        expConcaveThreshold (logDampener a b c) f n / (f n * Real.log (f n) ^ c / (c - 1)))
      atTop (𝓝 1) := by
  have hb_pos : 0 < b := (Real.exp_pos 1).trans_le hb
  have hc_pos : 0 < c - 1 := sub_pos.mpr hc
  have he_gt_one : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hratio_y : Tendsto
      (fun y : ℝ ↦ ((a * y + b) * Real.log (a * y + b) ^ c / (a * (c - 1)) - y) /
        (y * Real.log y ^ c))
      atTop (𝓝 (1 / (c - 1))) := by
    have h1 : Tendsto (fun y : ℝ ↦ 1 + b / (a * y)) atTop (𝓝 1) := by
      simpa only [add_zero, id_eq] using tendsto_const_nhds (x := (1 : ℝ)).add
        (tendsto_const_nhds (x := b).div_atTop (tendsto_id.const_mul_atTop ha))
    have h_ab : Tendsto (fun y : ℝ ↦ a + b / y) atTop (𝓝 a) := by
      simpa only [add_zero, id_eq] using
        tendsto_const_nhds (x := a).add (tendsto_const_nhds (x := b).div_atTop tendsto_id)
    have h_log_ab : Tendsto (fun y : ℝ ↦ Real.log (a + b / y)) atTop (𝓝 (Real.log a)) :=
      (Real.continuousAt_log ha.ne').tendsto.comp h_ab
    have h_log_quot : Tendsto (fun y : ℝ ↦ 1 + Real.log (a + b / y) / Real.log y) atTop (𝓝 1) := by
      simpa only [add_zero] using
        tendsto_const_nhds (x := (1 : ℝ)).add (h_log_ab.div_atTop Real.tendsto_log_atTop)
    have h2 : Tendsto (fun y : ℝ ↦ (1 + Real.log (a + b / y) / Real.log y) ^ c) atTop (𝓝 1) := by
      simpa only [Real.one_rpow] using h_log_quot.rpow_const (Or.inl one_ne_zero)
    have h3 : Tendsto (fun y : ℝ ↦ (Real.log y) ^ (-c)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (zero_lt_one.trans hc)).comp Real.tendsto_log_atTop
    have hcomb : Tendsto
        (fun y : ℝ ↦ (1 + b / (a * y)) * (1 + Real.log (a + b / y) / Real.log y) ^ c / (c - 1) -
          (Real.log y) ^ (-c))
        atTop (𝓝 (1 / (c - 1))) := by
      simpa only [one_mul, sub_zero] using ((h1.mul h2).div_const (c - 1)).sub h3
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with y hy
    have hy_pos : 0 < y := by linarith
    have hly_pos : 0 < Real.log y := Real.log_pos (by linarith)
    have hab_pos : 0 < a + b / y := by positivity
    have hmul_eq : a * y + b = y * (a + b / y) := by field_simp
    have hlog_eq : Real.log (a * y + b) / Real.log y = 1 + Real.log (a + b / y) / Real.log y := by
      rw [hmul_eq, Real.log_mul hy_pos.ne' hab_pos.ne']
      have hne : Real.log y ≠ 0 := hly_pos.ne'
      field_simp
    rw [← hlog_eq, Real.div_rpow (Real.log_pos (by nlinarith)).le hly_pos.le,
      Real.rpow_neg hly_pos.le]
    have ha_ne : a ≠ 0 := ha.ne'
    have hy_ne : y ≠ 0 := hy_pos.ne'
    have hc_ne : c - 1 ≠ 0 := hc_pos.ne'
    have hrc_ne : Real.log y ^ c ≠ 0 := (Real.rpow_pos_of_pos hly_pos c).ne'
    field_simp
  have ht1 : Tendsto (fun n : ℕ ↦
        expConcaveThreshold (logDampener a b c) f n / (f n * Real.log (f n) ^ c))
      atTop (𝓝 (1 / (c - 1))) := by
    refine (hratio_y.comp hf_lim).congr' ?_
    filter_upwards [tendsto_atTop.mp hf_lim 0] with n hfn
    dsimp only [Function.comp_apply]; rw [expConcaveThreshold_logDampener ha hb hc hfn]
  refine ⟨ht1, ?_⟩
  have ht2 := ht1.mul_const (c - 1)
  rw [one_div_mul_cancel hc_pos.ne'] at ht2
  exact ht2.congr fun n ↦ by
    rw [div_div_eq_mul_div, mul_comm (expConcaveThreshold (logDampener a b c) f n) (c - 1),
      div_mul_eq_mul_div, mul_comm (c - 1)]

/-- Concrete supermartingale crossing bound for the scaled logarithmic dampener
`d • logDampener a b c` (`0 < d ≤ 1`, `0 < a`, `Real.exp 1 ≤ b`, `1 < c`). -/
theorem ville_logDampener_upper_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {a b c d : ℝ} {f : ℝ → ℝ}
    (ha : 0 < a) (hb : Real.exp 1 ≤ b) (hc : 1 < c) (hd : d ∈ Set.Ioc (0 : ℝ) 1)
    (hf : MonotoneOn f (Set.Ici 0)) (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    (hf0 : f 0 = 0) (hf_lim : Tendsto f atTop atTop)
    {M : ℕ → Ω → ℝ} (hM : Supermartingale M ℱ P)
    (hM_low : ∀ n : ℕ, ∀ ω, -f n ≤ M n ω) (hM0 : ∫ ω, M 0 ω ∂P ≤ 0) :
    P.real {ω | ∃ n : ℕ,
        (a * f n + b) * Real.log (a * f n + b) ^ c / (d * a * (c - 1)) - f n ≤ M n ω} ≤
      1 - Real.exp (-(d / Real.log b ^ (c - 1))) := by
  obtain ⟨hexp0, hpos0, hlim0⟩ := isOneExpConcaveOn_logDampener ha hb hc
  let h : ℝ → ℝ := fun ξ ↦ d * logDampener a b c ξ
  have he_gt_one : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hgt_nonneg : ∀ ξ ≥ 0, 1 < a * ξ + b := fun ξ hξ ↦ by nlinarith
  have hderiv_on : ∀ {ξ : ℝ}, 1 < a * ξ + b → deriv h ξ = d * deriv (logDampener a b c) ξ :=
    fun hgt ↦ (((deriv_and_deriv2_logDampener ha hc hgt).1).hasDerivAt.const_mul d).deriv
  have hd2_all : ∀ ξ ≥ 0, DifferentiableAt ℝ (deriv h) ξ := fun ξ hξ ↦ by
    have hev : deriv h =ᶠ[𝓝 ξ] fun y ↦ d * deriv (logDampener a b c) y := by
      filter_upwards [(isOpen_affine_gt a b 1).mem_nhds (hgt_nonneg ξ hξ)] with y hy
      exact hderiv_on hy
    exact (((deriv_and_deriv2_logDampener ha hc (hgt_nonneg ξ hξ)).2.2.1).const_mul
      d).congr_of_eventuallyEq hev
  have hbound := ville_expConcave_upper_bound hf hf_diff hf0 hf_lim
    (hexp0.const_mul_of_mem_Icc ⟨hd.1.le, hd.2⟩)
    (fun ξ hξ ↦ ((deriv_and_deriv2_logDampener ha hc (hgt_nonneg ξ hξ)).1).const_mul d)
    hd2_all (fun ξ hξ ↦ mul_pos hd.1 (hpos0 ξ hξ))
    (by simpa only [h, mul_zero] using hlim0.const_mul d) hM hM_low hM0
  have hset : {ω | ∃ n : ℕ,
        (a * f n + b) * Real.log (a * f n + b) ^ c / (d * a * (c - 1)) - f n ≤ M n ω} =
      {ω | ∃ n : ℕ, expConcaveThreshold h f n ≤ M n ω} := by
    ext ω; refine exists_congr fun n ↦ ?_
    have hfn : 0 ≤ f n := by
      rw [← hf0]; exact hf zero_mem_Ici' (Nat.cast_nonneg n) (Nat.cast_nonneg n)
    have hgt := hgt_nonneg (f n) hfn
    have hthresh : expConcaveThreshold h f n =
        (a * f n + b) * Real.log (a * f n + b) ^ c / (d * a * (c - 1)) - f n := by
      have h1 := expConcaveThreshold_logDampener ha hb hc hfn
      rw [expConcaveThreshold_apply] at h1
      have hsub : -1 / deriv (logDampener a b c) (f n) =
          (a * f n + b) * Real.log (a * f n + b) ^ c / (a * (c - 1)) := by linarith
      rw [expConcaveThreshold_apply, hderiv_on hgt, neg_div, div_mul_eq_div_div_swap,
        ← neg_div, ← neg_div, hsub]; field_simp
    rw [hthresh]
  rw [hset]
  simpa only [h, logDampener_apply, mul_zero, zero_add, mul_one_div] using hbound

end Papers.arxiv_2502_16019
