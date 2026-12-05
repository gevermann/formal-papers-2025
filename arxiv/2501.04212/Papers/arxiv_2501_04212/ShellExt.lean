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

public import Papers.arxiv_2501_04212.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Consumption Rate Extension and `ρ = 0` Radial Volterra Solver

This module extracts the standalone consumption-rate predicate `IsConsumptionRate` from `(A1)`,
constructs the global `C¹` Lipschitz tangent extension `fExt` of `f` from `[σ₀, +∞)` to `ℝ`,
and establishes the Volterra contraction existence and uniqueness helper on `[0, T]` needed by the
`ρ = 0` proliferating-shell solver for Junde Wu, Hao Xu, and Yuehong Zhuang, *Analysis of a
nonlinear free boundary problem modeling the radial growth of two-layer tumors*
(`arXiv:2501.04212`).

## Main declarations

- `Papers.arxiv_2501_04212.IsConsumptionRate`: standalone consumption-rate hypothesis on `f`
  extracted from `(A1)` (so results on `f` alone do not carry unused `h` binders).
- `Papers.arxiv_2501_04212.fExt`: global `C¹` Lipschitz tangent extension of `f` from
  `[σ₀, +∞)` to `ℝ`, with `_def`, `_eq_of_ge`, `_eq_of_lt`, `contDiff_fExt`,
  `exists_lipschitz_fExt`, and `monotone_fExt`.
- `Papers.arxiv_2501_04212.zeroVolterraRHS`,
  `Papers.arxiv_2501_04212.exists_zero_volterra_sol_on_Icc`,
  `Papers.arxiv_2501_04212.eq_of_zero_volterra_on_Icc`: Bielecki Volterra contraction solver on
  `[0, T]` for `v'(α) = zeroVolterraRHS f σ₀ v α`.

## Source correspondence

- `main.tex`, Section 2 and
  Section 4.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff NNReal

namespace Papers.arxiv_2501_04212

/-! ### 1. Consumption-Rate Hypothesis and Global `C¹` Lipschitz Extension -/

/-- The standing `(A1)` hypothesis restricted to a single consumption-rate function `f`: `f` is
`C¹` and strictly increasing on `[σ₀, +∞)` with bounded derivative and `f(σ₀) = 0`. -/
structure IsConsumptionRate (f : ℝ → ℝ) (σ₀ : ℝ) : Prop where
  /-- `f` is `C¹` on `[σ₀, +∞)`. -/
  contDiffOn : ContDiffOn ℝ 1 f (Ici σ₀)
  /-- `f` is strictly increasing on `[σ₀, +∞)`. -/
  strictMonoOn : StrictMonoOn f (Ici σ₀)
  /-- Bounded derivative of `f` within `[σ₀, +∞)`. -/
  bdd_deriv : ∃ Mf : ℝ, 0 ≤ Mf ∧ ∀ s ∈ Ici σ₀, |derivWithin f (Ici σ₀) s| ≤ Mf
  /-- Balance `f(σ₀) = 0`. -/
  at_zero_level : f σ₀ = 0

/-- Extract `IsConsumptionRate f σ₀` from `ConditionA1 f h σ₀ σQ`. -/
theorem ConditionA1.isConsumptionRate_f {f h : ℝ → ℝ} {σ₀ σQ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) : IsConsumptionRate f σ₀ where
  contDiffOn := hA1.contDiffOn_f
  strictMonoOn := hA1.strictMonoOn_f
  bdd_deriv := hA1.bdd_deriv_f
  at_zero_level := hA1.f_at_zero_level

/-- Extract `IsConsumptionRate h σ₀` from `ConditionA1 f h σ₀ σQ`. -/
theorem ConditionA1.isConsumptionRate_h {f h : ℝ → ℝ} {σ₀ σQ : ℝ}
    (hA1 : ConditionA1 f h σ₀ σQ) : IsConsumptionRate h σ₀ where
  contDiffOn := hA1.contDiffOn_h
  strictMonoOn := hA1.strictMonoOn_h
  bdd_deriv := hA1.bdd_deriv_h
  at_zero_level := hA1.h_at_zero_level

theorem IsConsumptionRate.pos {f : ℝ → ℝ} {σ₀ s : ℝ}
    (hf : IsConsumptionRate f σ₀) (hs : σ₀ < s) : 0 < f s := by
  rw [← hf.at_zero_level]
  exact hf.strictMonoOn self_mem_Ici hs.le hs

theorem IsConsumptionRate.nonneg {f : ℝ → ℝ} {σ₀ s : ℝ}
    (hf : IsConsumptionRate f σ₀) (hs : σ₀ ≤ s) : 0 ≤ f s := by
  rw [← hf.at_zero_level]
  exact hf.strictMonoOn.monotoneOn self_mem_Ici hs hs

theorem IsConsumptionRate.linear {lam σ₀ : ℝ} (hlam : 0 < lam) :
    IsConsumptionRate (linearConsumption lam σ₀) σ₀ :=
  (conditionA1_linear hlam le_rfl le_rfl).isConsumptionRate_f

/-- Global `C¹` tangent-line extension of `f` from `[σ₀, +∞)` to `ℝ`, agreeing with `f` on
`[σ₀, +∞)` and equal to `f'(σ₀⁺) * (s - σ₀)` for `s < σ₀`. -/
noncomputable def fExt (f : ℝ → ℝ) (σ₀ s : ℝ) : ℝ :=
  if σ₀ ≤ s then f s else derivWithin f (Ici σ₀) σ₀ * (s - σ₀)

theorem fExt_def (f : ℝ → ℝ) (σ₀ s : ℝ) :
    fExt f σ₀ s = if σ₀ ≤ s then f s else derivWithin f (Ici σ₀) σ₀ * (s - σ₀) := rfl

@[simp, grind =]
theorem fExt_eq_of_ge {f : ℝ → ℝ} {σ₀ s : ℝ} (hs : σ₀ ≤ s) :
    fExt f σ₀ s = f s := ite_eq_left hs

@[simp, grind =]
theorem fExt_eq_of_lt {f : ℝ → ℝ} {σ₀ s : ℝ} (hs : s < σ₀) :
    fExt f σ₀ s = derivWithin f (Ici σ₀) σ₀ * (s - σ₀) := ite_eq_right (not_le.mpr hs)

theorem fExt_deriv_nonneg {f : ℝ → ℝ} {σ₀ : ℝ} (hf : IsConsumptionRate f σ₀)
    {s : ℝ} (hs : σ₀ ≤ s) : 0 ≤ derivWithin f (Ici σ₀) s := by
  have hd : HasDerivWithinAt f (derivWithin f (Ici σ₀) s) (Ici σ₀) s :=
    ((hf.contDiffOn.differentiableOn one_ne_zero) s hs).hasDerivWithinAt
  have hslope : Tendsto (slope f s) (𝓝[>] s) (𝓝 (derivWithin f (Ici σ₀) s)) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono _ (fun y hy ↦ ⟨hs.trans hy.le, hy.ne'⟩))
  refine ge_of_tendsto hslope (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ ?_)
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (hf.strictMonoOn.monotoneOn hs (hs.trans hy.le) hy.le))
    (sub_nonneg.mpr hy.le)

theorem hasDerivAt_fExt {f : ℝ → ℝ} {σ₀ : ℝ} (hf : IsConsumptionRate f σ₀) (s : ℝ) :
    HasDerivAt (fExt f σ₀)
      (if σ₀ ≤ s then derivWithin f (Ici σ₀) s else derivWithin f (Ici σ₀) σ₀) s := by
  set d₀ : ℝ := derivWithin f (Ici σ₀) σ₀
  have hdiff : DifferentiableOn ℝ f (Ici σ₀) := hf.contDiffOn.differentiableOn one_ne_zero
  rcases lt_trichotomy s σ₀ with hs | hEq | hs
  · rw [ite_eq_right (not_le.mpr hs)]
    have hlin : HasDerivAt (fun x : ℝ ↦ d₀ * (x - σ₀)) d₀ s := by
      simpa using ((hasDerivAt_id s).sub_const σ₀).const_mul d₀
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hs] with x hx
    exact fExt_eq_of_lt hx
  · rw [hEq, ite_eq_left le_rfl]
    have hR : HasDerivWithinAt (fExt f σ₀) d₀ (Ici σ₀) σ₀ := by
      have hfd : HasDerivWithinAt f d₀ (Ici σ₀) σ₀ := (hdiff σ₀ le_rfl).hasDerivWithinAt
      exact hfd.congr (fun x hx ↦ fExt_eq_of_ge hx) (fExt_eq_of_ge le_rfl)
    have hL : HasDerivWithinAt (fExt f σ₀) d₀ (Iic σ₀) σ₀ := by
      have hlin : HasDerivWithinAt (fun x : ℝ ↦ d₀ * (x - σ₀)) d₀ (Iic σ₀) σ₀ := by
        simpa using (((hasDerivAt_id σ₀).sub_const σ₀).const_mul d₀).hasDerivWithinAt
      refine hlin.congr (fun x hx ↦ ?_) (by simp [hf.at_zero_level])
      rcases eq_or_lt_of_le hx with rfl | hxlt
      · simp [hf.at_zero_level]
      · exact fExt_eq_of_lt hxlt
    have hU := hL.union hR
    rw [Iic_union_Ici] at hU
    exact hU.hasDerivAt univ_mem
  · rw [ite_eq_left hs.le]
    have hfd : HasDerivAt f (derivWithin f (Ici σ₀) s) s := by
      have hdw : HasDerivWithinAt f (derivWithin f (Ici σ₀) s) (Ici σ₀) s :=
        (hdiff s hs.le).hasDerivWithinAt
      exact hdw.hasDerivAt (Ici_mem_nhds hs)
    refine hfd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs] with x hx
    exact fExt_eq_of_ge hx.le

theorem contDiff_fExt {f : ℝ → ℝ} {σ₀ : ℝ} (hf : IsConsumptionRate f σ₀) :
    ContDiff ℝ 1 (fExt f σ₀) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_fExt hf s).differentiableAt, ?_⟩
  have hderiv_eq : deriv (fExt f σ₀) =
      fun s ↦ if σ₀ ≤ s then derivWithin f (Ici σ₀) s else derivWithin f (Ici σ₀) σ₀ := by
    ext s; exact (hasDerivAt_fExt hf s).deriv
  rw [hderiv_eq]
  have hcIci : ContinuousOn (derivWithin f (Ici σ₀)) (Ici σ₀) :=
    hf.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Ici σ₀) le_rfl
  rw [continuous_iff_continuousAt]
  intro s
  rcases lt_trichotomy s σ₀ with hs | hEq | hs
  · exact continuousAt_const.congr (Filter.eventually_of_mem (Iio_mem_nhds hs) fun x hx ↦
      (ite_eq_right (not_le.mpr hx)).symm)
  · rw [hEq]
    have hcR : ContinuousWithinAt
        (fun x ↦ if σ₀ ≤ x then derivWithin f (Ici σ₀) x else derivWithin f (Ici σ₀) σ₀)
        (Ici σ₀) σ₀ :=
      (hcIci σ₀ le_rfl).congr (fun x hx ↦ ite_eq_left hx) (ite_eq_left le_rfl)
    have hcL : ContinuousWithinAt
        (fun x ↦ if σ₀ ≤ x then derivWithin f (Ici σ₀) x else derivWithin f (Ici σ₀) σ₀)
        (Iic σ₀) σ₀ := by
      have hc0 : ContinuousWithinAt (fun _ : ℝ ↦ derivWithin f (Ici σ₀) σ₀) (Iic σ₀) σ₀ :=
        continuousWithinAt_const
      refine hc0.congr (fun x hx ↦ ?_) (by simp)
      rcases eq_or_lt_of_le hx with rfl | hxlt
      · simp
      · exact ite_eq_right (not_le.mpr hxlt)
    have hU := hcL.union hcR
    rw [Iic_union_Ici] at hU
    exact hU.continuousAt univ_mem
  · exact ((hcIci s hs.le).continuousAt (Ici_mem_nhds hs)).congr
      (Filter.eventually_of_mem (Ioi_mem_nhds hs) fun x hx ↦ (ite_eq_left hx.le).symm)

theorem exists_lipschitz_fExt {f : ℝ → ℝ} {σ₀ : ℝ} (hf : IsConsumptionRate f σ₀) :
    ∃ Mf : ℝ, 0 ≤ Mf ∧ LipschitzWith Mf.toNNReal (fExt f σ₀) ∧
      ∀ s : ℝ, ‖deriv (fExt f σ₀) s‖ ≤ Mf := by
  obtain ⟨Mf, hMf0, hMfb⟩ := hf.bdd_deriv
  refine ⟨Mf, hMf0, ?_, ?_⟩
  · refine lipschitzWith_of_nnNorm_deriv_le (fun s ↦ (hasDerivAt_fExt hf s).differentiableAt)
      fun s ↦ ?_
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hMf0, coe_nnNorm, (hasDerivAt_fExt hf s).deriv]
    split_ifs with hs
    · exact hMfb s hs
    · exact hMfb σ₀ le_rfl
  · intro s
    rw [Real.norm_eq_abs, (hasDerivAt_fExt hf s).deriv]
    split_ifs with hs
    · exact hMfb s hs
    · exact hMfb σ₀ le_rfl

theorem deriv_fExt_nonneg {f : ℝ → ℝ} {σ₀ : ℝ} (hf : IsConsumptionRate f σ₀) (s : ℝ) :
    0 ≤ deriv (fExt f σ₀) s := by
  rw [(hasDerivAt_fExt hf s).deriv]
  split_ifs with hs
  · exact fExt_deriv_nonneg hf hs
  · exact fExt_deriv_nonneg hf le_rfl

theorem monotone_fExt {f : ℝ → ℝ} {σ₀ : ℝ} (hf : IsConsumptionRate f σ₀) :
    Monotone (fExt f σ₀) :=
  monotone_of_deriv_nonneg (contDiff_fExt hf).differentiable_one (deriv_fExt_nonneg hf)

/-! ### 2. Volterra Contraction Solver on `[0, T]` -/

private noncomputable def bieleckiZeroCurve {T : ℝ} (hT : 0 ≤ T) (k σHat : ℝ)
    (u : C(Icc (0 : ℝ) T, ℝ)) (r : ℝ) : ℝ :=
  σHat + Real.exp (k * r) * u (projIcc 0 T hT r)

private lemma continuous_bieleckiZeroCurve {T : ℝ} (hT : 0 ≤ T) (k σHat : ℝ)
    (u : C(Icc (0 : ℝ) T, ℝ)) : Continuous (bieleckiZeroCurve hT k σHat u) := by
  have h1 : Continuous fun r : ℝ ↦ u (projIcc 0 T hT r) := u.continuous.comp continuous_projIcc
  unfold bieleckiZeroCurve
  fun_prop

/-- Non-singular Volterra integral operator right-hand side `α ∫₀¹ u² fExt(w(α u)) du`. -/
noncomputable def zeroVolterraRHS (f : ℝ → ℝ) (σ₀ : ℝ) (w : ℝ → ℝ) (α : ℝ) : ℝ :=
  α * ∫ u in (0 : ℝ)..1, u ^ 2 * fExt f σ₀ (w (α * u))

theorem zeroVolterraRHS_def (f : ℝ → ℝ) (σ₀ : ℝ) (w : ℝ → ℝ) (α : ℝ) :
    zeroVolterraRHS f σ₀ w α = α * ∫ u in (0 : ℝ)..1, u ^ 2 * fExt f σ₀ (w (α * u)) := rfl

theorem continuous_zeroVolterraRHS {f : ℝ → ℝ} {σ₀ : ℝ} (hf : IsConsumptionRate f σ₀)
    {w : ℝ → ℝ} (hw : Continuous w) : Continuous (zeroVolterraRHS f σ₀ w) := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦ p.2 ^ 2 * fExt f σ₀ (w (p.1 * p.2))) := by
    have hfcont := (contDiff_fExt hf).continuous
    fun_prop
  have hint : Continuous (fun α : ℝ ↦ ∫ u in (0 : ℝ)..1, u ^ 2 * fExt f σ₀ (w (α * u))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont 0 1
  unfold zeroVolterraRHS
  fun_prop

private noncomputable def bieleckiZeroOp (f : ℝ → ℝ) (σ₀ : ℝ) (hf : IsConsumptionRate f σ₀)
    {T : ℝ} (hT : 0 ≤ T) (k σHat : ℝ) (u : C(Icc (0 : ℝ) T, ℝ)) : C(Icc (0 : ℝ) T, ℝ) :=
  ⟨fun r ↦ Real.exp (-k * (r : ℝ)) *
      ∫ α in (0 : ℝ)..(r : ℝ), zeroVolterraRHS f σ₀ (bieleckiZeroCurve hT k σHat u) α, by
    have h0 : Continuous (zeroVolterraRHS f σ₀ (bieleckiZeroCurve hT k σHat u)) :=
      continuous_zeroVolterraRHS hf (continuous_bieleckiZeroCurve hT k σHat u)
    have hint : Continuous fun r : ℝ ↦
        ∫ α in (0 : ℝ)..r, zeroVolterraRHS f σ₀ (bieleckiZeroCurve hT k σHat u) α :=
      intervalIntegral.continuous_primitive (fun a b ↦ h0.intervalIntegrable a b) 0
    have hexp : Continuous fun r : ℝ ↦ Real.exp (-k * r) := by fun_prop
    exact (hexp.mul hint).comp continuous_subtype_val⟩

private lemma bieleckiZeroOp_apply (f : ℝ → ℝ) (σ₀ : ℝ) (hf : IsConsumptionRate f σ₀)
    {T : ℝ} (hT : 0 ≤ T) (k σHat : ℝ) (u : C(Icc (0 : ℝ) T, ℝ)) (r : Icc (0 : ℝ) T) :
    bieleckiZeroOp f σ₀ hf hT k σHat u r =
      Real.exp (-k * (r : ℝ)) *
        ∫ α in (0 : ℝ)..(r : ℝ), zeroVolterraRHS f σ₀ (bieleckiZeroCurve hT k σHat u) α := rfl

private lemma contractingWith_bieleckiZeroOp {f : ℝ → ℝ} {σ₀ : ℝ}
    (hf : IsConsumptionRate f σ₀) {T : ℝ} (hT : 0 ≤ T) (σHat : ℝ) :
    ∃ k : ℝ, 0 < k ∧
      ContractingWith (1 / 2 : ℝ≥0) (bieleckiZeroOp f σ₀ hf hT k σHat) := by
  obtain ⟨Mf, hMf0, hMf_lip, _⟩ := exists_lipschitz_fExt hf
  refine ⟨T * Mf + 1, by positivity, by norm_num, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
  set k : ℝ := T * Mf + 1
  have hk : 0 < k := by positivity
  rw [show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num, ContinuousMap.dist_le (by positivity)]
  intro r
  have hr0 : 0 ≤ (r : ℝ) := r.2.1
  have hrT : (r : ℝ) ≤ T := r.2.2
  rw [dist_eq_norm, Real.norm_eq_abs, bieleckiZeroOp_apply, bieleckiZeroOp_apply]
  have hc1 := continuous_zeroVolterraRHS hf (continuous_bieleckiZeroCurve hT k σHat u₁)
  have hc2 := continuous_zeroVolterraRHS hf (continuous_bieleckiZeroCurve hT k σHat u₂)
  rw [← mul_sub, abs_mul, abs_of_nonneg (Real.exp_pos _).le,
    ← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  have hint_bound : |∫ α in (0 : ℝ)..(r : ℝ),
      (zeroVolterraRHS f σ₀ (bieleckiZeroCurve hT k σHat u₁) α -
        zeroVolterraRHS f σ₀ (bieleckiZeroCurve hT k σHat u₂) α)| ≤
      ∫ α in (0 : ℝ)..(r : ℝ), (T * Mf / 3 * dist u₁ u₂) * Real.exp (k * α) := by
    have hcexp : Continuous fun α : ℝ ↦ (T * Mf / 3 * dist u₁ u₂) * Real.exp (k * α) := by
      fun_prop
    calc |∫ α in (0 : ℝ)..(r : ℝ),
            (zeroVolterraRHS f σ₀ (bieleckiZeroCurve hT k σHat u₁) α -
              zeroVolterraRHS f σ₀ (bieleckiZeroCurve hT k σHat u₂) α)|
        = ‖∫ α in (0 : ℝ)..(r : ℝ),
            (zeroVolterraRHS f σ₀ (bieleckiZeroCurve hT k σHat u₁) α -
              zeroVolterraRHS f σ₀ (bieleckiZeroCurve hT k σHat u₂) α)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ α in (0 : ℝ)..(r : ℝ), (T * Mf / 3 * dist u₁ u₂) * Real.exp (k * α) := by
          refine intervalIntegral.norm_integral_le_of_norm_le hr0 ?_ (hcexp.intervalIntegrable _ _)
          filter_upwards with α hα
          have hα0 : 0 ≤ α := hα.1.le
          have hαr : α ≤ (r : ℝ) := hα.2
          have hαT : α ≤ T := hαr.trans hrT
          have hf1 : Continuous fun u : ℝ ↦
              u ^ 2 * fExt f σ₀ (bieleckiZeroCurve hT k σHat u₁ (α * u)) := by
            have hfcont := (contDiff_fExt hf).continuous
            have hc := continuous_bieleckiZeroCurve hT k σHat u₁
            fun_prop
          have hf2 : Continuous fun u : ℝ ↦
              u ^ 2 * fExt f σ₀ (bieleckiZeroCurve hT k σHat u₂ (α * u)) := by
            have hfcont := (contDiff_fExt hf).continuous
            have hc := continuous_bieleckiZeroCurve hT k σHat u₂
            fun_prop
          have hsub : zeroVolterraRHS f σ₀ (bieleckiZeroCurve hT k σHat u₁) α -
              zeroVolterraRHS f σ₀ (bieleckiZeroCurve hT k σHat u₂) α =
              α * ∫ u in (0 : ℝ)..1,
                u ^ 2 * (fExt f σ₀ (bieleckiZeroCurve hT k σHat u₁ (α * u)) -
                  fExt f σ₀ (bieleckiZeroCurve hT k σHat u₂ (α * u))) := by
            unfold zeroVolterraRHS
            rw [← mul_sub, ← intervalIntegral.integral_sub (hf1.intervalIntegrable _ _)
              (hf2.intervalIntegrable _ _)]
            congr 1
            refine intervalIntegral.integral_congr fun u _ ↦ ?_
            ring
          rw [Real.norm_eq_abs, hsub, abs_mul, abs_of_nonneg hα0]
          have hin : |∫ u in (0 : ℝ)..1,
              u ^ 2 * (fExt f σ₀ (bieleckiZeroCurve hT k σHat u₁ (α * u)) -
                fExt f σ₀ (bieleckiZeroCurve hT k σHat u₂ (α * u)))| ≤
              ∫ u in (0 : ℝ)..1, u ^ 2 * (Mf * dist u₁ u₂ * Real.exp (k * α)) := by
            have hcu : Continuous fun u : ℝ ↦ u ^ 2 * (Mf * dist u₁ u₂ * Real.exp (k * α)) := by
              fun_prop
            calc |∫ u in (0 : ℝ)..1,
                    u ^ 2 * (fExt f σ₀ (bieleckiZeroCurve hT k σHat u₁ (α * u)) -
                      fExt f σ₀ (bieleckiZeroCurve hT k σHat u₂ (α * u)))|
                = ‖∫ u in (0 : ℝ)..1,
                    u ^ 2 * (fExt f σ₀ (bieleckiZeroCurve hT k σHat u₁ (α * u)) -
                      fExt f σ₀ (bieleckiZeroCurve hT k σHat u₂ (α * u)))‖ :=
                  (Real.norm_eq_abs _).symm
              _ ≤ ∫ u in (0 : ℝ)..1, u ^ 2 * (Mf * dist u₁ u₂ * Real.exp (k * α)) := by
                  refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
                    (hcu.intervalIntegrable _ _)
                  filter_upwards with u hu
                  have hu0 : 0 ≤ u := hu.1.le
                  have hu1 : u ≤ 1 := hu.2
                  have hαu_mem : α * u ∈ Icc (0 : ℝ) T :=
                    ⟨mul_nonneg hα0 hu0, (mul_le_mul hαT hu1 hu0 hT).trans_eq (mul_one T)⟩
                  have hlip : |fExt f σ₀ (bieleckiZeroCurve hT k σHat u₁ (α * u)) -
                      fExt f σ₀ (bieleckiZeroCurve hT k σHat u₂ (α * u))| ≤
                      Mf * |bieleckiZeroCurve hT k σHat u₁ (α * u) -
                        bieleckiZeroCurve hT k σHat u₂ (α * u)| := by
                    simpa [Real.dist_eq, Real.coe_toNNReal _ hMf0] using
                      hMf_lip.dist_le_mul (bieleckiZeroCurve hT k σHat u₁ (α * u))
                        (bieleckiZeroCurve hT k σHat u₂ (α * u))
                  have hcur : |bieleckiZeroCurve hT k σHat u₁ (α * u) -
                      bieleckiZeroCurve hT k σHat u₂ (α * u)| ≤ Real.exp (k * α) * dist u₁ u₂ := by
                    unfold bieleckiZeroCurve
                    rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
                      abs_of_nonneg (Real.exp_pos _).le, projIcc_of_mem hT hαu_mem]
                    have hexp_le : Real.exp (k * (α * u)) ≤ Real.exp (k * α) :=
                      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
                        ((mul_le_mul_of_nonneg_left hu1 hα0).trans_eq (mul_one α)) hk.le)
                    have hdist_pt : |u₁ ⟨α * u, hαu_mem⟩ - u₂ ⟨α * u, hαu_mem⟩| ≤ dist u₁ u₂ := by
                      have hd := ContinuousMap.dist_apply_le_dist (f := u₁) (g := u₂)
                        (⟨α * u, hαu_mem⟩ : Icc (0 : ℝ) T)
                      simpa [Real.dist_eq] using hd
                    exact mul_le_mul hexp_le hdist_pt (abs_nonneg _) (Real.exp_pos _).le
                  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg u)]
                  refine mul_le_mul_of_nonneg_left (hlip.trans ?_) (sq_nonneg u)
                  calc Mf * |bieleckiZeroCurve hT k σHat u₁ (α * u) -
                        bieleckiZeroCurve hT k σHat u₂ (α * u)|
                      ≤ Mf * (Real.exp (k * α) * dist u₁ u₂) :=
                        mul_le_mul_of_nonneg_left hcur hMf0
                    _ = Mf * dist u₁ u₂ * Real.exp (k * α) := by ring
          have heval_u : ∫ u in (0 : ℝ)..1, u ^ 2 * (Mf * dist u₁ u₂ * Real.exp (k * α)) =
              (Mf / 3 * dist u₁ u₂) * Real.exp (k * α) := by
            rw [intervalIntegral.integral_mul_const, integral_pow]
            norm_num
            ring
          rw [heval_u] at hin
          calc α * |∫ u in (0 : ℝ)..1,
                u ^ 2 * (fExt f σ₀ (bieleckiZeroCurve hT k σHat u₁ (α * u)) -
                  fExt f σ₀ (bieleckiZeroCurve hT k σHat u₂ (α * u)))|
              ≤ α * ((Mf / 3 * dist u₁ u₂) * Real.exp (k * α)) := mul_le_mul_of_nonneg_left hin hα0
            _ ≤ T * ((Mf / 3 * dist u₁ u₂) * Real.exp (k * α)) :=
                mul_le_mul_of_nonneg_right hαT (by positivity)
            _ = (T * Mf / 3 * dist u₁ u₂) * Real.exp (k * α) := by ring
  have heval_α : ∫ α in (0 : ℝ)..(r : ℝ),
      (T * Mf / 3 * dist u₁ u₂) * Real.exp (k * α) ≤
      (T * Mf / (3 * k) * dist u₁ u₂) * Real.exp (k * (r : ℝ)) := by
    rw [intervalIntegral.integral_const_mul]
    have hderiv_exp : ∀ x : ℝ,
        HasDerivAt (fun t ↦ Real.exp (k * t) / k) (Real.exp (k * x)) x := fun x ↦ by
      have h1 : HasDerivAt (fun t ↦ k * t) k x := by simpa using (hasDerivAt_id x).const_mul k
      convert (h1.exp).div_const k using 1
      field_simp [hk.ne']
    have hint_e := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hderiv_exp x) (Continuous.intervalIntegrable (by fun_prop) _ _)
      (a := 0) (b := (r : ℝ))
    rw [hint_e, mul_zero, Real.exp_zero]
    have hfrac : Real.exp (k * (r : ℝ)) / k - 1 / k ≤ Real.exp (k * (r : ℝ)) / k := by
      have h1 : 0 ≤ 1 / k := by positivity
      linarith
    calc (T * Mf / 3 * dist u₁ u₂) * (Real.exp (k * (r : ℝ)) / k - 1 / k)
        ≤ (T * Mf / 3 * dist u₁ u₂) * (Real.exp (k * (r : ℝ)) / k) :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = (T * Mf / (3 * k) * dist u₁ u₂) * Real.exp (k * (r : ℝ)) := by
          field_simp [hk.ne']
  have hexp_cancel : Real.exp (-k * (r : ℝ)) * Real.exp (k * (r : ℝ)) = 1 := by
    rw [← Real.exp_add, show -k * (r : ℝ) + k * (r : ℝ) = 0 by ring, Real.exp_zero]
  have hk_bound : T * Mf / (3 * k) ≤ 1 / 2 := by
    have hk_ge : T * Mf ≤ k := by dsimp [k]; linarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_nonneg hT hMf0]
  calc Real.exp (-k * (r : ℝ)) *
        |∫ α in (0 : ℝ)..(r : ℝ),
          (zeroVolterraRHS f σ₀ (bieleckiZeroCurve hT k σHat u₁) α -
            zeroVolterraRHS f σ₀ (bieleckiZeroCurve hT k σHat u₂) α)|
      ≤ Real.exp (-k * (r : ℝ)) *
          ((T * Mf / (3 * k) * dist u₁ u₂) * Real.exp (k * (r : ℝ))) :=
        mul_le_mul_of_nonneg_left (hint_bound.trans heval_α) (Real.exp_pos _).le
    _ = (T * Mf / (3 * k)) * dist u₁ u₂ := by
        calc Real.exp (-k * (r : ℝ)) *
              ((T * Mf / (3 * k) * dist u₁ u₂) * Real.exp (k * (r : ℝ)))
            = (Real.exp (-k * (r : ℝ)) * Real.exp (k * (r : ℝ))) *
                (T * Mf / (3 * k) * dist u₁ u₂) := by ring
          _ = (T * Mf / (3 * k)) * dist u₁ u₂ := by rw [hexp_cancel, one_mul]
    _ ≤ 1 / 2 * dist u₁ u₂ := mul_le_mul_of_nonneg_right hk_bound dist_nonneg

theorem exists_zero_volterra_sol_on_Icc {f : ℝ → ℝ} {σ₀ : ℝ} (hf : IsConsumptionRate f σ₀)
    {T : ℝ} (hT : 0 ≤ T) (σHat : ℝ) :
    ∃ v : ℝ → ℝ, ContinuousOn v (Icc 0 T) ∧
      ∀ r ∈ Icc 0 T, v r = σHat + ∫ α in (0 : ℝ)..r, zeroVolterraRHS f σ₀ v α := by
  obtain ⟨k, _, hC⟩ := contractingWith_bieleckiZeroOp hf hT σHat
  set u := hC.fixedPoint (bieleckiZeroOp f σ₀ hf hT k σHat)
  refine ⟨bieleckiZeroCurve hT k σHat u, (continuous_bieleckiZeroCurve hT k σHat u).continuousOn,
    fun r hr ↦ ?_⟩
  have hpt : Real.exp (-k * r) *
      ∫ α in (0 : ℝ)..r, zeroVolterraRHS f σ₀ (bieleckiZeroCurve hT k σHat u) α = u ⟨r, hr⟩ :=
    congrArg (fun w : C(Icc (0 : ℝ) T, ℝ) ↦ w ⟨r, hr⟩) hC.fixedPoint_isFixedPt
  have hcongr : ∫ α in (0 : ℝ)..r, zeroVolterraRHS f σ₀ (bieleckiZeroCurve hT k σHat u) α =
      Real.exp (k * r) * u ⟨r, hr⟩ := by
    have hexp_pos : Real.exp (k * r) * Real.exp (-k * r) = 1 := by
      rw [← Real.exp_add, show k * r + -k * r = 0 by ring, Real.exp_zero]
    calc ∫ α in (0 : ℝ)..r, zeroVolterraRHS f σ₀ (bieleckiZeroCurve hT k σHat u) α
        = (Real.exp (k * r) * Real.exp (-k * r)) *
            ∫ α in (0 : ℝ)..r, zeroVolterraRHS f σ₀ (bieleckiZeroCurve hT k σHat u) α := by
          rw [hexp_pos, one_mul]
      _ = Real.exp (k * r) * (Real.exp (-k * r) *
            ∫ α in (0 : ℝ)..r, zeroVolterraRHS f σ₀ (bieleckiZeroCurve hT k σHat u) α) := by ring
      _ = Real.exp (k * r) * u ⟨r, hr⟩ := by rw [hpt]
  rw [bieleckiZeroCurve, projIcc_of_mem hT hr, hcongr]

theorem eq_of_zero_volterra_on_Icc {f : ℝ → ℝ} {σ₀ : ℝ} (hf : IsConsumptionRate f σ₀)
    {T : ℝ} (hT : 0 ≤ T) {σHat : ℝ} {v₁ v₂ : ℝ → ℝ}
    (hv₁ : ContinuousOn v₁ (Icc 0 T)) (hv₂ : ContinuousOn v₂ (Icc 0 T))
    (heq₁ : ∀ r ∈ Icc 0 T, v₁ r = σHat + ∫ α in (0 : ℝ)..r, zeroVolterraRHS f σ₀ v₁ α)
    (heq₂ : ∀ r ∈ Icc 0 T, v₂ r = σHat + ∫ α in (0 : ℝ)..r, zeroVolterraRHS f σ₀ v₂ α) :
    EqOn v₁ v₂ (Icc 0 T) := by
  obtain ⟨Mf, hMf0, hMf_lip, _⟩ := exists_lipschitz_fExt hf
  set k : ℝ := T * Mf + 1
  have hk : 0 < k := by positivity
  set φ : ℝ → ℝ := fun r ↦ Real.exp (-k * r) * |v₁ r - v₂ r|
  have hφ_cont : ContinuousOn φ (Icc 0 T) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      (hv₁.sub hv₂).abs
  obtain ⟨r₀, hr₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT⟩ hφ_cont
  set D : ℝ := φ r₀
  have hD_nn : 0 ≤ D := mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  have hbound : ∀ s ∈ Icc 0 T, |v₁ s - v₂ s| ≤ D * Real.exp (k * s) := fun s hs ↦ by
    have h1 := hmax hs
    have hexp_pos : Real.exp (k * s) * Real.exp (-k * s) = 1 := by
      rw [← Real.exp_add, show k * s + -k * s = 0 by ring, Real.exp_zero]
    calc |v₁ s - v₂ s| = (Real.exp (k * s) * Real.exp (-k * s)) * |v₁ s - v₂ s| := by
          rw [hexp_pos, one_mul]
      _ = Real.exp (k * s) * φ s := by dsimp [φ]; ring
      _ ≤ Real.exp (k * s) * D := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = D * Real.exp (k * s) := by ring
  have hD_le : D ≤ 1 / 2 * D := by
    have hr₀0 : 0 ≤ r₀ := hr₀.1
    have hr₀T : r₀ ≤ T := hr₀.2
    let v₁ext : ℝ → ℝ := fun s ↦ v₁ (projIcc 0 T hT s)
    let v₂ext : ℝ → ℝ := fun s ↦ v₂ (projIcc 0 T hT s)
    have hv₁ext_cont : Continuous v₁ext :=
      hv₁.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun s ↦
        (projIcc 0 T hT s).2
    have hv₂ext_cont : Continuous v₂ext :=
      hv₂.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun s ↦
        (projIcc 0 T hT s).2
    have hc1 := continuous_zeroVolterraRHS hf hv₁ext_cont
    have hc2 := continuous_zeroVolterraRHS hf hv₂ext_cont
    have hint_eq : v₁ r₀ - v₂ r₀ =
        ∫ α in (0 : ℝ)..r₀, (zeroVolterraRHS f σ₀ v₁ext α - zeroVolterraRHS f σ₀ v₂ext α) := by
      have hsub := intervalIntegral.integral_sub (hc1.intervalIntegrable (μ := volume) 0 r₀)
        (hc2.intervalIntegrable (μ := volume) 0 r₀)
      have hcongr1 : ∫ α in (0 : ℝ)..r₀, zeroVolterraRHS f σ₀ v₁ α =
          ∫ α in (0 : ℝ)..r₀, zeroVolterraRHS f σ₀ v₁ext α := by
        refine intervalIntegral.integral_congr fun α hα ↦ ?_
        rw [uIcc_of_le hr₀0] at hα
        simp only [zeroVolterraRHS]
        congr 1
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [uIcc_of_le zero_le_one] at hu
        have hαu : α * u ∈ Icc 0 T :=
          ⟨mul_nonneg hα.1 hu.1, (mul_le_mul (hα.2.trans hr₀T) hu.2 hu.1 hT).trans_eq (mul_one T)⟩
        simp [v₁ext, projIcc_of_mem hT hαu]
      have hcongr2 : ∫ α in (0 : ℝ)..r₀, zeroVolterraRHS f σ₀ v₂ α =
          ∫ α in (0 : ℝ)..r₀, zeroVolterraRHS f σ₀ v₂ext α := by
        refine intervalIntegral.integral_congr fun α hα ↦ ?_
        rw [uIcc_of_le hr₀0] at hα
        simp only [zeroVolterraRHS]
        congr 1
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [uIcc_of_le zero_le_one] at hu
        have hαu : α * u ∈ Icc 0 T :=
          ⟨mul_nonneg hα.1 hu.1, (mul_le_mul (hα.2.trans hr₀T) hu.2 hu.1 hT).trans_eq (mul_one T)⟩
        simp [v₂ext, projIcc_of_mem hT hαu]
      rw [heq₁ r₀ hr₀, heq₂ r₀ hr₀, add_sub_add_left_eq_sub, hcongr1, hcongr2, hsub]
    have hint_abs : |v₁ r₀ - v₂ r₀| ≤
        ∫ α in (0 : ℝ)..r₀, (T * Mf / 3 * D) * Real.exp (k * α) := by
      rw [hint_eq]
      have hcexp : Continuous fun α : ℝ ↦ (T * Mf / 3 * D) * Real.exp (k * α) := by fun_prop
      calc |∫ α in (0 : ℝ)..r₀,
              (zeroVolterraRHS f σ₀ v₁ext α - zeroVolterraRHS f σ₀ v₂ext α)|
          = ‖∫ α in (0 : ℝ)..r₀,
              (zeroVolterraRHS f σ₀ v₁ext α - zeroVolterraRHS f σ₀ v₂ext α)‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ∫ α in (0 : ℝ)..r₀, (T * Mf / 3 * D) * Real.exp (k * α) := by
            refine intervalIntegral.norm_integral_le_of_norm_le hr₀0 ?_
              (hcexp.intervalIntegrable _ _)
            filter_upwards with α hα
            have hα0 : 0 ≤ α := hα.1.le
            have hαT : α ≤ T := hα.2.trans hr₀T
            have hf1 : Continuous fun u : ℝ ↦ u ^ 2 * fExt f σ₀ (v₁ext (α * u)) := by
              have hfcont := (contDiff_fExt hf).continuous; fun_prop
            have hf2 : Continuous fun u : ℝ ↦ u ^ 2 * fExt f σ₀ (v₂ext (α * u)) := by
              have hfcont := (contDiff_fExt hf).continuous; fun_prop
            have hsub : zeroVolterraRHS f σ₀ v₁ext α - zeroVolterraRHS f σ₀ v₂ext α =
                α * ∫ u in (0 : ℝ)..1,
                  u ^ 2 * (fExt f σ₀ (v₁ext (α * u)) - fExt f σ₀ (v₂ext (α * u))) := by
              unfold zeroVolterraRHS
              rw [← mul_sub, ← intervalIntegral.integral_sub (hf1.intervalIntegrable _ _)
                (hf2.intervalIntegrable _ _)]
              congr 1
              refine intervalIntegral.integral_congr fun u _ ↦ by ring
            rw [Real.norm_eq_abs, hsub, abs_mul, abs_of_nonneg hα0]
            have hin : |∫ u in (0 : ℝ)..1,
                u ^ 2 * (fExt f σ₀ (v₁ext (α * u)) - fExt f σ₀ (v₂ext (α * u)))| ≤
                ∫ u in (0 : ℝ)..1, u ^ 2 * (Mf * D * Real.exp (k * α)) := by
              have hcu : Continuous fun u : ℝ ↦ u ^ 2 * (Mf * D * Real.exp (k * α)) := by
                fun_prop
              calc |∫ u in (0 : ℝ)..1,
                      u ^ 2 * (fExt f σ₀ (v₁ext (α * u)) - fExt f σ₀ (v₂ext (α * u)))|
                  = ‖∫ u in (0 : ℝ)..1,
                      u ^ 2 * (fExt f σ₀ (v₁ext (α * u)) - fExt f σ₀ (v₂ext (α * u)))‖ :=
                    (Real.norm_eq_abs _).symm
                _ ≤ ∫ u in (0 : ℝ)..1, u ^ 2 * (Mf * D * Real.exp (k * α)) := by
                    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
                      (hcu.intervalIntegrable _ _)
                    filter_upwards with u hu
                    have hαu : α * u ∈ Icc 0 T :=
                      ⟨mul_nonneg hα0 hu.1.le,
                        (mul_le_mul hαT hu.2 hu.1.le hT).trans_eq (mul_one T)⟩
                    have hlip : |fExt f σ₀ (v₁ext (α * u)) - fExt f σ₀ (v₂ext (α * u))| ≤
                        Mf * |v₁ (α * u) - v₂ (α * u)| := by
                      simpa [v₁ext, v₂ext, projIcc_of_mem hT hαu, Real.dist_eq,
                        Real.coe_toNNReal _ hMf0] using
                        hMf_lip.dist_le_mul (v₁ext (α * u)) (v₂ext (α * u))
                    have hexp_le : Real.exp (k * (α * u)) ≤ Real.exp (k * α) :=
                      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
                        ((mul_le_mul_of_nonneg_left hu.2 hα0).trans_eq (mul_one α)) hk.le)
                    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg u)]
                    refine mul_le_mul_of_nonneg_left (hlip.trans ?_) (sq_nonneg u)
                    calc Mf * |v₁ (α * u) - v₂ (α * u)|
                        ≤ Mf * (D * Real.exp (k * (α * u))) :=
                          mul_le_mul_of_nonneg_left (hbound _ hαu) hMf0
                      _ ≤ Mf * (D * Real.exp (k * α)) :=
                          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le hD_nn) hMf0
                      _ = Mf * D * Real.exp (k * α) := by ring
            have heval_u : ∫ u in (0 : ℝ)..1, u ^ 2 * (Mf * D * Real.exp (k * α)) =
                (Mf / 3 * D) * Real.exp (k * α) := by
              rw [intervalIntegral.integral_mul_const, integral_pow]
              norm_num
              ring
            rw [heval_u] at hin
            calc α * |∫ u in (0 : ℝ)..1,
                  u ^ 2 * (fExt f σ₀ (v₁ext (α * u)) - fExt f σ₀ (v₂ext (α * u)))|
                ≤ α * ((Mf / 3 * D) * Real.exp (k * α)) := mul_le_mul_of_nonneg_left hin hα0
              _ ≤ T * ((Mf / 3 * D) * Real.exp (k * α)) :=
                  mul_le_mul_of_nonneg_right hαT (by positivity)
              _ = (T * Mf / 3 * D) * Real.exp (k * α) := by ring
    have heval_α : ∫ α in (0 : ℝ)..r₀, (T * Mf / 3 * D) * Real.exp (k * α) ≤
        (T * Mf / (3 * k) * D) * Real.exp (k * r₀) := by
      rw [intervalIntegral.integral_const_mul]
      have hderiv_exp : ∀ x : ℝ,
          HasDerivAt (fun t ↦ Real.exp (k * t) / k) (Real.exp (k * x)) x := fun x ↦ by
        have h1 : HasDerivAt (fun t ↦ k * t) k x := by simpa using (hasDerivAt_id x).const_mul k
        convert (h1.exp).div_const k using 1
        field_simp [hk.ne']
      have hint_e := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ hderiv_exp x) (Continuous.intervalIntegrable (by fun_prop) _ _)
        (a := 0) (b := r₀)
      rw [hint_e, mul_zero, Real.exp_zero]
      have hfrac : Real.exp (k * r₀) / k - 1 / k ≤ Real.exp (k * r₀) / k := by
        have h1 : 0 ≤ 1 / k := by positivity
        linarith
      calc (T * Mf / 3 * D) * (Real.exp (k * r₀) / k - 1 / k)
          ≤ (T * Mf / 3 * D) * (Real.exp (k * r₀) / k) :=
            mul_le_mul_of_nonneg_left hfrac (by positivity)
        _ = (T * Mf / (3 * k) * D) * Real.exp (k * r₀) := by
            field_simp [hk.ne']
    have hk_bound : T * Mf / (3 * k) ≤ 1 / 2 := by
      have hk_ge : T * Mf ≤ k := by dsimp [k]; linarith
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [mul_nonneg hT hMf0]
    have hexp_cancel : Real.exp (-k * r₀) * Real.exp (k * r₀) = 1 := by
      rw [← Real.exp_add, show -k * r₀ + k * r₀ = 0 by ring, Real.exp_zero]
    calc D = Real.exp (-k * r₀) * |v₁ r₀ - v₂ r₀| := rfl
      _ ≤ Real.exp (-k * r₀) * ((T * Mf / (3 * k) * D) * Real.exp (k * r₀)) :=
          mul_le_mul_of_nonneg_left (hint_abs.trans heval_α) (Real.exp_pos _).le
      _ = (T * Mf / (3 * k)) * D := by
          calc Real.exp (-k * r₀) * ((T * Mf / (3 * k) * D) * Real.exp (k * r₀))
              = (Real.exp (-k * r₀) * Real.exp (k * r₀)) * (T * Mf / (3 * k) * D) := by ring
            _ = (T * Mf / (3 * k)) * D := by rw [hexp_cancel, one_mul]
      _ ≤ 1 / 2 * D := mul_le_mul_of_nonneg_right hk_bound hD_nn
  have hD_zero : D = 0 := by linarith
  intro r hr
  have habs := hbound r hr
  rw [hD_zero, zero_mul] at habs
  exact sub_eq_zero.mp (abs_nonpos_iff.mp habs)

end Papers.arxiv_2501_04212
