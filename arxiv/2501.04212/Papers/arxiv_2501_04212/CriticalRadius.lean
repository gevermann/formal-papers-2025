module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junde Wu, Hao Xu, Yuehong Zhuang, "Analysis
   of a nonlinear free boundary problem modeling the radial growth of two-layer tumors",
   arXiv:2501.04212, https://arxiv.org/abs/2501.04212v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2501_04212.ShellZero

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Even `C²` Upgrade for `shellSolZero` and Critical Proliferating Radius `R_c`

This module upgrades `shellSolZero` to `C²(ℝ)` via its even reflection `evenShellSolZero`, proves
positivity of its first and second derivatives, strict monotonicity, strict convexity on `[0, +∞)`,
and blowup to `+∞` as `r → +∞`, and defines and analyzes the critical proliferating-ball radius
`criticalRadius` (`R_c(σ̄) > 0` solving `shellSolZero f σ₀ σ_Q R_c = σ̄`) for Junde Wu, Hao Xu, and
Yuehong Zhuang, *Analysis of a nonlinear free boundary problem modeling the radial growth of
two-layer tumors* (`arXiv:2501.04212`).

## Main declarations

- `Papers.arxiv_2501_04212.evenShellSolZero`: even reflection `r ↦ shellSolZero f σ₀ σHat |r|`
  achieving `C²(ℝ)` regularity.
- `Papers.arxiv_2501_04212.contDiffOn_shellSolZero_Ici`,
  `Papers.arxiv_2501_04212.strictMonoOn_shellSolZero`,
  `Papers.arxiv_2501_04212.strictConvexOn_shellSolZero`,
  `Papers.arxiv_2501_04212.tendsto_shellSolZero_atTop`: `C²([0, +∞))`, monotonicity, strict
  convexity, and blowup of `shellSolZero`.
- `Papers.arxiv_2501_04212.criticalRadius`: critical proliferating radius `R_c(f, σ₀, σ_Q, σ̄)`
  with positivity, shooting equation `shellSolZero_criticalRadius`, strict increase, continuity,
  and blowup to `+∞` as `σ̄ → +∞`.

## Source correspondence

- `main.tex`, Section 2, and Section 4.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Real Set Topology
open scoped ContDiff Interval

namespace Papers.arxiv_2501_04212

/-! ### 1. Even `C²` Upgrade for `shellSolZero` -/

/-- Even reflection `r ↦ shellSolZero f σ₀ σHat |r|` on `ℝ`. -/
noncomputable def evenShellSolZero (f : ℝ → ℝ) (σ₀ σHat r : ℝ) : ℝ :=
  shellSolZero f σ₀ σHat |r|

theorem evenShellSolZero_def (f : ℝ → ℝ) (σ₀ σHat r : ℝ) :
    evenShellSolZero f σ₀ σHat r = shellSolZero f σ₀ σHat |r| := rfl

@[simp]
theorem evenShellSolZero_neg (f : ℝ → ℝ) (σ₀ σHat r : ℝ) :
    evenShellSolZero f σ₀ σHat (-r) = evenShellSolZero f σ₀ σHat r := by
  simp [evenShellSolZero_def, abs_neg]

theorem evenShellSolZero_eq_of_nonneg (f : ℝ → ℝ) (σ₀ σHat : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    evenShellSolZero f σ₀ σHat r = shellSolZero f σ₀ σHat r := by
  rw [evenShellSolZero_def, abs_of_nonneg hr]

@[simp]
theorem evenShellSolZero_at_zero {f : ℝ → ℝ} {σ₀ : ℝ} (hf : IsConsumptionRate f σ₀)
    (σHat : ℝ) : evenShellSolZero f σ₀ σHat 0 = σHat := by
  rw [evenShellSolZero_eq_of_nonneg _ _ _ le_rfl, shellSolZero_at_zero hf]

theorem evenShellSolZero_eq_integral {f : ℝ → ℝ} {σ₀ : ℝ} (hf : IsConsumptionRate f σ₀)
    (σHat r : ℝ) :
    evenShellSolZero f σ₀ σHat r =
      σHat + ∫ α in (0 : ℝ)..r, zeroVolterraRHS f σ₀ (evenShellSolZero f σ₀ σHat) α := by
  have hcongr_pos : ∀ T : ℝ, 0 ≤ T →
      ∫ α in (0 : ℝ)..T, zeroVolterraRHS f σ₀ (shellSolZero f σ₀ σHat) α =
        ∫ α in (0 : ℝ)..T, zeroVolterraRHS f σ₀ (evenShellSolZero f σ₀ σHat) α := fun T hT ↦
    intervalIntegral.integral_congr fun α hα ↦ by
      rw [uIcc_of_le hT] at hα; simp only [zeroVolterraRHS_def]; congr 1
      exact intervalIntegral.integral_congr fun u hu ↦ by
        rw [uIcc_of_le zero_le_one] at hu
        rw [evenShellSolZero_eq_of_nonneg _ _ _ (mul_nonneg hα.1 hu.1)]
  rcases le_total 0 r with hr | hr
  · rw [evenShellSolZero_eq_of_nonneg _ _ _ hr, shellSolZero_eq_integral hf σHat hr,
      hcongr_pos r hr]
  · have hnn : evenShellSolZero f σ₀ σHat (-r) =
        σHat + ∫ α in (0 : ℝ)..(-r), zeroVolterraRHS f σ₀ (evenShellSolZero f σ₀ σHat) α := by
      rw [evenShellSolZero_eq_of_nonneg _ _ _ (neg_nonneg.mpr hr),
        shellSolZero_eq_integral hf σHat (neg_nonneg.mpr hr), hcongr_pos (-r) (neg_nonneg.mpr hr)]
    rw [evenShellSolZero_neg] at hnn; rw [hnn]; congr 1
    let g : ℝ → ℝ := zeroVolterraRHS f σ₀ (evenShellSolZero f σ₀ σHat)
    have hcomp := intervalIntegral.integral_comp_neg g (a := 0) (b := -r)
    simp only [neg_zero, neg_neg] at hcomp
    calc ∫ α in (0 : ℝ)..(-r), g α
        = ∫ α in (0 : ℝ)..(-r), -g (-α) := intervalIntegral.integral_congr fun α _ ↦ by
          simp only [g, zeroVolterraRHS_def]
          have hin : ∫ u in (0 : ℝ)..1, u ^ 2 *
              fExt f σ₀ (evenShellSolZero f σ₀ σHat (-α * u)) =
              ∫ u in (0 : ℝ)..1, u ^ 2 * fExt f σ₀ (evenShellSolZero f σ₀ σHat (α * u)) :=
            intervalIntegral.integral_congr fun u _ ↦ by rw [neg_mul, evenShellSolZero_neg]
          rw [hin]; ring
      _ = - ∫ α in (0 : ℝ)..(-r), g (-α) := intervalIntegral.integral_neg
      _ = ∫ α in (0 : ℝ)..r, g α := by rw [hcomp, ← intervalIntegral.integral_symm r 0]

theorem continuous_evenShellSolZero {f : ℝ → ℝ} {σ₀ : ℝ} (hf : IsConsumptionRate f σ₀)
    (σHat : ℝ) : Continuous (evenShellSolZero f σ₀ σHat) :=
  (continuousOn_shellSolZero hf σHat).comp_continuous continuous_abs fun r ↦ abs_nonneg r

theorem hasDerivAt_evenShellSolZero {f : ℝ → ℝ} {σ₀ : ℝ} (hf : IsConsumptionRate f σ₀)
    (σHat r : ℝ) :
    HasDerivAt (evenShellSolZero f σ₀ σHat)
      (zeroVolterraRHS f σ₀ (evenShellSolZero f σ₀ σHat) r) r :=
  (((continuous_zeroVolterraRHS hf (continuous_evenShellSolZero hf σHat)).integral_hasStrictDerivAt
    0 r).hasDerivAt.const_add σHat).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ evenShellSolZero_eq_integral hf σHat x)

theorem contDiff_evenShellSolZero {f : ℝ → ℝ} {σ₀ : ℝ} (hf : IsConsumptionRate f σ₀)
    (σHat : ℝ) : ContDiff ℝ 2 (evenShellSolZero f σ₀ σHat) := by
  have hc1 : ContDiff ℝ 1 (evenShellSolZero f σ₀ σHat) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun r ↦ (hasDerivAt_evenShellSolZero hf σHat r).differentiableAt, ?_⟩
    rw [show deriv (evenShellSolZero f σ₀ σHat) =
        zeroVolterraRHS f σ₀ (evenShellSolZero f σ₀ σHat) from
      funext fun r ↦ (hasDerivAt_evenShellSolZero hf σHat r).deriv]
    exact continuous_zeroVolterraRHS hf (continuous_evenShellSolZero hf σHat)
  have hder_eq : deriv (evenShellSolZero f σ₀ σHat) = fun r ↦
      r * ∫ u in (0 : ℝ)..1, u ^ 2 * fExt f σ₀ (evenShellSolZero f σ₀ σHat (r * u)) :=
    funext fun r ↦ (hasDerivAt_evenShellSolZero hf σHat r).deriv
  have h_int_c1 : ContDiff ℝ 1
      (fun r ↦ ∫ u in (0 : ℝ)..1,
        u ^ 2 * fExt f σ₀ (evenShellSolZero f σ₀ σHat (r * u))) :=
    ((contDiff_snd.pow 2).mul ((contDiff_fExt hf).comp
      (hc1.comp (contDiff_fst.mul contDiff_snd)))).parametric_intervalIntegral
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨hc1.differentiable one_ne_zero, fun h ↦ by simp at h,
    by rw [hder_eq]; exact contDiff_id.mul h_int_c1⟩

theorem contDiffOn_shellSolZero_Ici {f : ℝ → ℝ} {σ₀ : ℝ} (hf : IsConsumptionRate f σ₀)
    (σHat : ℝ) : ContDiffOn ℝ 2 (shellSolZero f σ₀ σHat) (Ici 0) :=
  (contDiff_evenShellSolZero hf σHat).contDiffOn.congr fun _ hr ↦
    (evenShellSolZero_eq_of_nonneg _ _ _ hr).symm

theorem hasDerivAt_shellSolZero_zero {f : ℝ → ℝ} {σ₀ : ℝ} (hf : IsConsumptionRate f σ₀)
    (σHat : ℝ) : HasDerivAt (shellSolZero f σ₀ σHat) 0 0 := by
  have hR : HasDerivWithinAt (shellSolZero f σ₀ σHat) 0 (Ici 0) 0 := by
    simpa [zeroVolterraRHS_def] using hasDerivWithinAt_shellSolZero hf σHat le_rfl
  have hL : HasDerivWithinAt (shellSolZero f σ₀ σHat) 0 (Iic 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Iic 0) σHat).congr (fun x hx ↦ by
      rcases eq_or_lt_of_le hx with rfl | hxlt
      · exact shellSolZero_at_zero hf σHat
      · rw [shellSolZero_def, dite_eq_right (fun h ↦ (not_le_of_gt hxlt) h.2)])
      (shellSolZero_at_zero hf σHat)
  have hU := hL.union hR; rw [Iic_union_Ici] at hU; exact hU.hasDerivAt univ_mem

theorem deriv_shellSolZero_zero {f : ℝ → ℝ} {σ₀ : ℝ} (hf : IsConsumptionRate f σ₀)
    (σHat : ℝ) : deriv (shellSolZero f σ₀ σHat) 0 = 0 :=
  (hasDerivAt_shellSolZero_zero hf σHat).deriv

theorem derivWithin_shellSolZero_eq_even {f : ℝ → ℝ} {σ₀ : ℝ} (hf : IsConsumptionRate f σ₀)
    (σHat : ℝ) :
    EqOn (derivWithin (shellSolZero f σ₀ σHat) (Ici 0))
      (deriv (evenShellSolZero f σ₀ σHat)) (Ici 0) := fun r hr ↦ by
  have hcongr := derivWithin_congr (s := Ici (0 : ℝ)) (x := r)
    (f := shellSolZero f σ₀ σHat) (f₁ := evenShellSolZero f σ₀ σHat)
    (fun x hx ↦ evenShellSolZero_eq_of_nonneg _ _ _ hx) (evenShellSolZero_eq_of_nonneg _ _ _ hr)
  rw [← hcongr]
  exact ((contDiff_evenShellSolZero hf σHat).differentiable two_ne_zero
    r).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 r hr)

theorem derivWithin_derivWithin_shellSolZero_zero {f : ℝ → ℝ} {σ₀ : ℝ}
    (hf : IsConsumptionRate f σ₀) (σHat : ℝ) :
    derivWithin (derivWithin (shellSolZero f σ₀ σHat) (Ici 0)) (Ici 0) 0 =
      fExt f σ₀ σHat / 3 := by
  have heq := derivWithin_shellSolZero_eq_even hf σHat
  have hcongr := derivWithin_congr heq (heq self_mem_Ici)
  let F : ℝ → ℝ := fun τ ↦
    ∫ u in (0 : ℝ)..1, u ^ 2 * fExt f σ₀ (evenShellSolZero f σ₀ σHat (τ * u))
  have hk : Continuous (uncurry fun τ u : ℝ ↦
      u ^ 2 * fExt f σ₀ (evenShellSolZero f σ₀ σHat (τ * u))) :=
    (continuous_snd.pow 2).mul ((contDiff_fExt hf).continuous.comp
      ((continuous_evenShellSolZero hf σHat).comp (continuous_fst.mul continuous_snd)))
  have hd0 : HasDerivAt (fun τ ↦ τ * F τ) (F 0) 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      hk 0 1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ ≠ 0)
    rw [slope_def_field]; dsimp [F]; field_simp [hτ]; simp [mul_comm]
  have hF_eq : (fun τ ↦ τ * F τ) = deriv (evenShellSolZero f σ₀ σHat) :=
    funext fun τ ↦ ((hasDerivAt_evenShellSolZero hf σHat τ).deriv).symm
  have hF0 : F 0 = fExt f σ₀ σHat / 3 := by
    simp only [F, zero_mul, evenShellSolZero_at_zero hf σHat,
      intervalIntegral.integral_mul_const, integral_pow]; ring
  rw [hF_eq, hF0] at hd0
  rw [hcongr, hd0.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici)]

theorem deriv_shellSolZero_pos {f : ℝ → ℝ} {σ₀ σHat r : ℝ}
    (hf : IsConsumptionRate f σ₀) (hHat : σ₀ < σHat) (hr : 0 < r) :
    0 < deriv (shellSolZero f σ₀ σHat) r := by
  rw [(hasDerivAt_shellSolZero_pos hf σHat hr).deriv, shellSolZero_deriv_eq_div_sq hf σHat hr]
  refine mul_pos (by positivity) ?_
  have hc : ContinuousOn (fun s ↦ s ^ 2 * fExt f σ₀ (shellSolZero f σ₀ σHat s)) (Icc 0 r) :=
    (continuousOn_pow 2).mul ((contDiff_fExt hf).continuous.comp_continuousOn
      ((continuousOn_shellSolZero hf σHat).mono Icc_subset_Ici_self))
  refine intervalIntegral.integral_pos hr hc (fun s hs ↦ ?_) ⟨r / 2, ⟨by linarith, by linarith⟩, ?_⟩
  · have hge : σ₀ < shellSolZero f σ₀ σHat s :=
      lt_of_lt_of_le hHat (shellSolZero_ge_sigmaHat hf hHat.le hs.1.le)
    rw [fExt_eq_of_ge hge.le]
    exact mul_nonneg (sq_nonneg s) (hf.nonneg hge.le)
  · have hge : σ₀ < shellSolZero f σ₀ σHat (r / 2) :=
      lt_of_lt_of_le hHat (shellSolZero_ge_sigmaHat hf hHat.le (by linarith))
    rw [fExt_eq_of_ge hge.le]
    exact mul_pos (sq_pos_of_pos (half_pos hr)) (hf.pos hge)

theorem strictMonoOn_shellSolZero {f : ℝ → ℝ} {σ₀ σHat : ℝ}
    (hf : IsConsumptionRate f σ₀) (hHat : σ₀ < σHat) :
    StrictMonoOn (shellSolZero f σ₀ σHat) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (continuousOn_shellSolZero hf σHat)
    fun r hr ↦ ?_
  rw [interior_Ici] at hr
  exact deriv_shellSolZero_pos hf hHat hr

theorem deriv2_shellSolZero_pos_of_pos {f : ℝ → ℝ} {σ₀ σHat r : ℝ}
    (hf : IsConsumptionRate f σ₀) (hHat : σ₀ < σHat) (hr : 0 < r) :
    0 < deriv (deriv (shellSolZero f σ₀ σHat)) r := by
  set v := shellSolZero f σ₀ σHat
  have hv_ge : σ₀ ≤ v r := hHat.le.trans (shellSolZero_ge_sigmaHat hf hHat.le hr.le)
  rw [(hasDerivAt_deriv_shellSolZero_pos hf σHat hr).deriv, fExt_eq_of_ge hv_ge,
    (hasDerivAt_shellSolZero_pos hf σHat hr).deriv, shellSolZero_deriv_eq_div_sq hf σHat hr]
  have hc1 : ContinuousOn (fun s ↦ s ^ 2 * fExt f σ₀ (v s)) (Icc 0 r) :=
    (continuousOn_pow 2).mul ((contDiff_fExt hf).continuous.comp_continuousOn
      ((continuousOn_shellSolZero hf σHat).mono Icc_subset_Ici_self))
  have hint_le : ∫ s in (0 : ℝ)..r, s ^ 2 * fExt f σ₀ (v s) ≤ r ^ 3 / 3 * f (v r) := by
    have hm := intervalIntegral.integral_mono_on hr.le
      (hc1.intervalIntegrable_of_Icc (μ := volume) hr.le)
      ((by fun_prop : ContinuousOn (fun s : ℝ ↦ s ^ 2 * f (v r)) (Icc 0 r)
        ).intervalIntegrable_of_Icc (μ := volume) hr.le)
      fun s hs ↦ by
        have hsv : σ₀ ≤ v s := hHat.le.trans (shellSolZero_ge_sigmaHat hf hHat.le hs.1)
        rw [fExt_eq_of_ge hsv]
        exact mul_le_mul_of_nonneg_left (hf.strictMonoOn.monotoneOn hsv hv_ge
          ((strictMonoOn_shellSolZero hf hHat).monotoneOn hs.1 hr.le hs.2)) (sq_nonneg s)
    refine hm.trans_eq ?_; rw [intervalIntegral.integral_mul_const, integral_pow]; ring
  have hf_pos : 0 < f (v r) :=
    hf.pos (lt_of_lt_of_le hHat (shellSolZero_ge_sigmaHat hf hHat.le hr.le))
  have hsub : 2 / r * ((1 / r ^ 2) * ∫ s in (0 : ℝ)..r, s ^ 2 * fExt f σ₀ (v s)) ≤
      2 / 3 * f (v r) := by
    calc 2 / r * ((1 / r ^ 2) * ∫ s in (0 : ℝ)..r, s ^ 2 * fExt f σ₀ (v s))
        ≤ 2 / r * ((1 / r ^ 2) * (r ^ 3 / 3 * f (v r))) := by gcongr
      _ = 2 / 3 * f (v r) := by field_simp [hr.ne']
  linarith

theorem deriv2_shellSolZero_pos {f : ℝ → ℝ} {σ₀ σHat r : ℝ}
    (hf : IsConsumptionRate f σ₀) (hHat : σ₀ < σHat) (hr : r ∈ Ici (0 : ℝ)) :
    0 < derivWithin (derivWithin (shellSolZero f σ₀ σHat) (Ici 0)) (Ici 0) r := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [derivWithin_derivWithin_shellSolZero_zero hf σHat, fExt_eq_of_ge hHat.le]
    exact div_pos (hf.pos hHat) (by norm_num)
  · have hcongr : derivWithin (shellSolZero f σ₀ σHat) (Ici 0) =ᶠ[𝓝 r]
        deriv (shellSolZero f σ₀ σHat) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hr_pos) fun x hx ↦
        derivWithin_of_mem_nhds (Ici_mem_nhds hx)
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds hr_pos), hcongr.deriv_eq]
    exact deriv2_shellSolZero_pos_of_pos hf hHat hr_pos

theorem strictConvexOn_shellSolZero {f : ℝ → ℝ} {σ₀ σHat : ℝ}
    (hf : IsConsumptionRate f σ₀) (hHat : σ₀ < σHat) :
    StrictConvexOn ℝ (Ici 0) (shellSolZero f σ₀ σHat) := by
  refine strictConvexOn_of_deriv2_pos (convex_Ici 0) (continuousOn_shellSolZero hf σHat)
    fun r hr ↦ ?_
  rw [interior_Ici] at hr
  simpa [Function.iterate_succ, Function.iterate_zero] using
    deriv2_shellSolZero_pos_of_pos hf hHat hr

theorem tendsto_shellSolZero_atTop {f : ℝ → ℝ} {σ₀ σHat : ℝ}
    (hf : IsConsumptionRate f σ₀) (hHat : σ₀ < σHat) :
    Tendsto (shellSolZero f σ₀ σHat) atTop atTop := by
  set c : ℝ := f σHat / 6
  refine tendsto_atTop_mono' atTop (f₁ := fun r ↦ σHat + c * r ^ 2) ?_
    (tendsto_const_nhds.add_atTop (tendsto_const_nhds.pos_mul_atTop
      (div_pos (hf.pos hHat) (by norm_num)) (tendsto_pow_atTop (by decide))))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  rw [shellSolZero_eq_integral hf σHat hr]
  have hm := intervalIntegral.integral_mono_on hr
    ((by fun_prop : ContinuousOn (fun α : ℝ ↦ (f σHat / 3) * α) (Icc 0 r)
      ).intervalIntegrable_of_Icc (μ := volume) hr)
    (((continuousOn_zeroVolterraRHS_shellSolZero hf σHat).mono
      Icc_subset_Ici_self).intervalIntegrable_of_Icc (μ := volume) hr) fun α hα ↦ by
      rw [zeroVolterraRHS_def]
      have hc_u : ContinuousOn
          (fun u : ℝ ↦ u ^ 2 * fExt f σ₀ (shellSolZero f σ₀ σHat (α * u))) (Icc 0 1) :=
        (continuousOn_pow 2).mul ((contDiff_fExt hf).continuous.comp_continuousOn
          ((continuousOn_shellSolZero hf σHat).comp
            (continuous_const.mul continuous_id).continuousOn fun u hu ↦ mul_nonneg hα.1 hu.1))
      have hin := intervalIntegral.integral_mono_on zero_le_one
        ((by fun_prop : ContinuousOn (fun u : ℝ ↦ u ^ 2 * f σHat) (Icc 0 1)
          ).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
        (hc_u.intervalIntegrable_of_Icc (μ := volume) zero_le_one) fun u hu ↦ by
          have hge := shellSolZero_ge_sigmaHat hf hHat.le (mul_nonneg hα.1 hu.1)
          rw [fExt_eq_of_ge (hHat.le.trans hge)]
          exact mul_le_mul_of_nonneg_left
            (hf.strictMonoOn.monotoneOn hHat.le (hHat.le.trans hge) hge) (sq_nonneg u)
      rw [intervalIntegral.integral_mul_const, integral_pow] at hin
      calc (f σHat / 3) * α = α * (f σHat / 3) := by ring
        _ ≤ α * _ := mul_le_mul_of_nonneg_left (le_trans (le_of_eq (by ring)) hin) hα.1
  have heval_α : ∫ α in (0 : ℝ)..r, (f σHat / 3) * α = c * r ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]; dsimp [c]; ring
  linarith

/-! ### 2. Critical Proliferating Radius `R_c` -/

/-- Critical proliferating-ball radius `R_c(f, σ₀, σ_Q, σ̄) > 0` where
`shellSolZero f σ₀ σ_Q R = σ̄`. -/
noncomputable def criticalRadius (f : ℝ → ℝ) (σ₀ σQ σBar : ℝ) : ℝ :=
  sInf {r ∈ Ici (0 : ℝ) | σBar ≤ shellSolZero f σ₀ σQ r}

theorem criticalRadius_def (f : ℝ → ℝ) (σ₀ σQ σBar : ℝ) :
    criticalRadius f σ₀ σQ σBar =
      sInf {r ∈ Ici (0 : ℝ) | σBar ≤ shellSolZero f σ₀ σQ r} := rfl

private lemma criticalRadius_mem {f : ℝ → ℝ} {σ₀ σQ σBar : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Q : σ₀ < σQ) (hQBar : σQ < σBar) :
    0 < criticalRadius f σ₀ σQ σBar ∧
      shellSolZero f σ₀ σQ (criticalRadius f σ₀ σQ σBar) = σBar := by
  set v := shellSolZero f σ₀ σQ
  obtain ⟨R₁, hR₁⟩ :=
    (tendsto_atTop.mp (tendsto_shellSolZero_atTop hf h0Q) σBar).exists_forall_of_atTop
  have hmem : σBar ∈ Icc (v 0) (v (max R₁ 0)) := by
    dsimp [v]; rw [shellSolZero_at_zero hf]; exact ⟨hQBar.le, hR₁ _ (le_max_left _ _)⟩
  obtain ⟨r, hr, hvr⟩ := intermediate_value_Icc (le_max_right R₁ 0)
    ((continuousOn_shellSolZero hf σQ).mono Icc_subset_Ici_self) hmem
  have hr_pos : 0 < r := lt_of_le_of_ne hr.1 fun h0 ↦ by
    have : σQ = σBar := by simpa [← h0, shellSolZero_at_zero hf] using hvr
    linarith
  have hs_eq : criticalRadius f σ₀ σQ σBar = r := by
    refine le_antisymm (csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ⟨hr.1, hvr.ge⟩) (le_csInf ⟨r, hr.1, hvr.ge⟩
      fun s hs ↦ ?_)
    by_contra hlt; push Not at hlt
    have := strictMonoOn_shellSolZero hf h0Q hs.1 hr.1 hlt; linarith [hs.2]
  exact ⟨hs_eq ▸ hr_pos, hs_eq ▸ hvr⟩

theorem criticalRadius_pos {f : ℝ → ℝ} {σ₀ σQ σBar : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Q : σ₀ < σQ) (hQBar : σQ < σBar) :
    0 < criticalRadius f σ₀ σQ σBar := (criticalRadius_mem hf h0Q hQBar).1

theorem shellSolZero_criticalRadius {f : ℝ → ℝ} {σ₀ σQ σBar : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Q : σ₀ < σQ) (hQBar : σQ < σBar) :
    shellSolZero f σ₀ σQ (criticalRadius f σ₀ σQ σBar) = σBar :=
  (criticalRadius_mem hf h0Q hQBar).2

theorem eq_criticalRadius_of_eq {f : ℝ → ℝ} {σ₀ σQ σBar R : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Q : σ₀ < σQ) (hQBar : σQ < σBar)
    (hR0 : 0 ≤ R) (hReq : shellSolZero f σ₀ σQ R = σBar) :
    R = criticalRadius f σ₀ σQ σBar :=
  (strictMonoOn_shellSolZero hf h0Q).injOn hR0 (criticalRadius_pos hf h0Q hQBar).le
    (hReq.trans (shellSolZero_criticalRadius hf h0Q hQBar).symm)

theorem strictMonoOn_criticalRadius {f : ℝ → ℝ} {σ₀ σQ : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Q : σ₀ < σQ) :
    StrictMonoOn (criticalRadius f σ₀ σQ) (Ioi σQ) := fun s₁ hs₁ s₂ hs₂ hs12 ↦ by
  by_contra hle; push Not at hle
  have := (strictMonoOn_shellSolZero hf h0Q).monotoneOn
    (criticalRadius_pos hf h0Q hs₂).le (criticalRadius_pos hf h0Q hs₁).le hle
  rw [shellSolZero_criticalRadius hf h0Q hs₁, shellSolZero_criticalRadius hf h0Q hs₂] at this
  linarith

theorem continuousOn_criticalRadius {f : ℝ → ℝ} {σ₀ σQ : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Q : σ₀ < σQ) :
    ContinuousOn (criticalRadius f σ₀ σQ) (Ioi σQ) := fun s hs ↦ by
  have him : criticalRadius f σ₀ σQ '' Ioi σQ = Ioi (0 : ℝ) := by
    ext r; refine ⟨?_, fun hr ↦ ?_⟩
    · rintro ⟨y, hy, rfl⟩; exact criticalRadius_pos hf h0Q hy
    · have hs_gt : σQ < shellSolZero f σ₀ σQ r := by
        simpa [shellSolZero_at_zero hf σQ] using
          strictMonoOn_shellSolZero hf h0Q self_mem_Ici hr.le hr
      exact ⟨shellSolZero f σ₀ σQ r, hs_gt, (eq_criticalRadius_of_eq hf h0Q hs_gt hr.le rfl).symm⟩
  exact ((strictMonoOn_criticalRadius hf h0Q).continuousAt_of_image_mem_nhds (Ioi_mem_nhds hs)
    (him ▸ Ioi_mem_nhds (criticalRadius_pos hf h0Q hs))).continuousWithinAt

theorem tendsto_criticalRadius_atTop {f : ℝ → ℝ} {σ₀ σQ : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Q : σ₀ < σQ) :
    Tendsto (criticalRadius f σ₀ σQ) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro M; set R₀ : ℝ := max M 1; have hR₀ : 0 < R₀ := by positivity
  refine ⟨max (σQ + 1) (shellSolZero f σ₀ σQ R₀), fun s hs ↦ ?_⟩
  have hsQ : σQ < s := lt_of_lt_of_le (lt_of_lt_of_le (by linarith) (le_max_left _ _)) hs
  have hR_le : R₀ ≤ criticalRadius f σ₀ σQ s := by
    by_contra hlt; push Not at hlt
    have := strictMonoOn_shellSolZero hf h0Q (criticalRadius_pos hf h0Q hsQ).le hR₀.le hlt
    rw [shellSolZero_criticalRadius hf h0Q hsQ] at this
    linarith [(le_max_right (σQ + 1) _).trans hs]
  exact (le_max_left M 1).trans hR_le

end Papers.arxiv_2501_04212
