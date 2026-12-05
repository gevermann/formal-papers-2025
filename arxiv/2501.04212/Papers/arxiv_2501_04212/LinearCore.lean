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

public import Papers.arxiv_2501_04212.NecroticLimit

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linear Hyperbolic Core/Shell Explicit Profiles (Remark 4.4)

Formalizes the hyperbolic auxiliary function `cothMul` (`x ↦ x coth x` continuously extended by
`1` at `0`), the explicit linear `ρ = 0` solution `linear_shellSolZero_eq`, the critical-radius
equation `sinh R_c / R_c = σ̄ / σ̂`, and the explicit core/shell profiles `(4.24)` and `(4.29)`
of Remark 4.4 (`main.tex` L1921–2020) for `arXiv:2501.04212v1`.

## Source correspondence

- `main.tex`, Section 4 (`\begin{rem}`, lines 1921–2020; equations
  `(fhg)`, `(4.24)`, `(4.29)`).
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff Interval

namespace Papers.arxiv_2501_04212

/-! ### 1. Hyperbolic Helper `cothMul` and Elementary Estimates -/

/-- The function `x ↦ x coth x` continuously extended by `1` at `x = 0`. -/
noncomputable def cothMul (x : ℝ) : ℝ :=
  if x = 0 then 1 else x * Real.cosh x / Real.sinh x

/-- Definitional unfolding of `cothMul`. -/
theorem cothMul_def (x : ℝ) :
    cothMul x = if x = 0 then 1 else x * Real.cosh x / Real.sinh x := by rfl

@[simp]
theorem cothMul_zero : cothMul 0 = 1 := by simp [cothMul_def]

theorem cothMul_eq_of_ne {x : ℝ} (hx : x ≠ 0) :
    cothMul x = x * Real.cosh x / Real.sinh x := by
  rw [cothMul_def, ite_eq_right hx]

/-- Explicit derivative formula for `cothMul` at `x ≠ 0`:
`(cothMul)'(x) = (sinh x * cosh x - x) / sinh² x`. -/
noncomputable def cothMulDeriv (x : ℝ) : ℝ :=
  (Real.sinh x * Real.cosh x - x) / Real.sinh x ^ 2

theorem cothMulDeriv_def (x : ℝ) :
    cothMulDeriv x = (Real.sinh x * Real.cosh x - x) / Real.sinh x ^ 2 := by rfl

private lemma sinh_ne_zero_of_ne {x : ℝ} (hx : x ≠ 0) : Real.sinh x ≠ 0 :=
  (lt_or_gt_of_ne hx).elim (fun h ↦ (Real.sinh_neg_iff.mpr h).ne)
    fun h ↦ (Real.sinh_pos_iff.mpr h).ne'

private lemma x_cosh_sub_sinh_pos {x : ℝ} (hx : 0 < x) : 0 < x * Real.cosh x - Real.sinh x := by
  have hm : StrictMonoOn (fun t : ℝ ↦ t * Real.cosh t - Real.sinh t) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hd : HasDerivAt (fun s : ℝ ↦ s * Real.cosh s - Real.sinh s) (t * Real.sinh t) t := by
      have h1 := ((hasDerivAt_id' t).fun_mul (Real.hasDerivAt_cosh t)).fun_sub
        (Real.hasDerivAt_sinh t)
      exact h1.congr_deriv (by ring)
    rw [hd.deriv]
    exact mul_pos ht (Real.sinh_pos_iff.mpr ht)
  have h0 := hm self_mem_Ici hx.le hx
  simp only [zero_mul, Real.sinh_zero, sub_self] at h0
  exact h0

private lemma sinh_cosh_sub_self_pos {x : ℝ} (hx : 0 < x) :
    0 < Real.sinh x * Real.cosh x - x := by
  have hm : StrictMonoOn (fun t : ℝ ↦ Real.sinh t * Real.cosh t - t) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hd : HasDerivAt (fun s : ℝ ↦ Real.sinh s * Real.cosh s - s)
        (2 * Real.sinh t ^ 2) t := by
      have h1 := ((Real.hasDerivAt_sinh t).fun_mul (Real.hasDerivAt_cosh t)).fun_sub
        (hasDerivAt_id' t)
      have hcs := Real.cosh_sq_sub_sinh_sq t
      exact h1.congr_deriv (by linarith)
    rw [hd.deriv]
    exact mul_pos two_pos (sq_pos_of_pos (Real.sinh_pos_iff.mpr ht))
  have h0 := hm self_mem_Ici hx.le hx
  simp only [Real.sinh_zero, zero_mul, sub_self] at h0
  exact h0

/-- For `x > 0`, `1 < cothMul x`. -/
theorem cothMul_gt_one {x : ℝ} (hx : 0 < x) : 1 < cothMul x := by
  rw [cothMul_eq_of_ne hx.ne', one_lt_div (Real.sinh_pos_iff.mpr hx)]
  linarith [x_cosh_sub_sinh_pos hx]

/-- For all `x : ℝ`, `1 ≤ cothMul x ≤ cosh x`. -/
theorem one_le_cothMul_le_cosh (x : ℝ) : 1 ≤ cothMul x ∧ cothMul x ≤ Real.cosh x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hx_pos : 0 < -x := neg_pos.mpr hx
    have heven : cothMul x = cothMul (-x) := by
      rw [cothMul_eq_of_ne hx.ne, cothMul_eq_of_ne hx_pos.ne', Real.cosh_neg, Real.sinh_neg]
      ring
    rw [heven, ← Real.cosh_neg x]
    have hgt := cothMul_gt_one hx_pos
    have hle : cothMul (-x) ≤ Real.cosh (-x) := by
      rw [cothMul_eq_of_ne hx_pos.ne', div_le_iff₀ (Real.sinh_pos_iff.mpr hx_pos)]
      have hs := Real.self_le_sinh_iff.mpr hx_pos.le
      nlinarith [Real.cosh_pos (-x)]
    exact ⟨hgt.le, hle⟩
  · simp
  · have hgt := cothMul_gt_one hx
    have hle : cothMul x ≤ Real.cosh x := by
      rw [cothMul_eq_of_ne hx.ne', div_le_iff₀ (Real.sinh_pos_iff.mpr hx)]
      have hs := Real.self_le_sinh_iff.mpr hx.le
      nlinarith [Real.cosh_pos x]
    exact ⟨hgt.le, hle⟩

/-- `cothMul` is continuous on all of `ℝ`. -/
theorem continuous_cothMul : Continuous cothMul := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · rw [ContinuousAt, cothMul_zero]
    have hcosh0 : Tendsto Real.cosh (𝓝 (0 : ℝ)) (𝓝 1) := by
      simpa using Real.continuous_cosh.tendsto 0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcosh0
      (Eventually.of_forall fun t ↦ (one_le_cothMul_le_cosh t).1)
      (Eventually.of_forall fun t ↦ (one_le_cothMul_le_cosh t).2)
  · have hc : ContinuousAt (fun t ↦ t * Real.cosh t / Real.sinh t) x :=
      ((continuousAt_id.mul Real.continuous_cosh.continuousAt).div
        Real.continuous_sinh.continuousAt (sinh_ne_zero_of_ne hx))
    have hev : (fun t ↦ t * Real.cosh t / Real.sinh t) =ᶠ[𝓝 x] cothMul :=
      Filter.eventually_of_mem (isOpen_ne.mem_nhds hx) fun t ht ↦ (cothMul_eq_of_ne ht).symm
    exact hc.congr hev

/-- Derivative of `cothMul` at `x ≠ 0`: `HasDerivAt cothMul (cothMulDeriv x) x`. -/
theorem hasDerivAt_cothMul {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt cothMul (cothMulDeriv x) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ t * Real.cosh t / Real.sinh t) (cothMulDeriv x) x := by
    have hnum : HasDerivAt (fun t : ℝ ↦ t * Real.cosh t) (Real.cosh x + x * Real.sinh x) x :=
      ((hasDerivAt_id' x).fun_mul (Real.hasDerivAt_cosh x)).congr_deriv (by ring)
    refine (hnum.fun_div (Real.hasDerivAt_sinh x) (sinh_ne_zero_of_ne hx)).congr_deriv ?_
    rw [cothMulDeriv_def]
    have hcs := Real.cosh_sq_sub_sinh_sq x
    congr 1
    calc (Real.cosh x + x * Real.sinh x) * Real.sinh x - x * Real.cosh x * Real.cosh x
        = Real.sinh x * Real.cosh x - x * (Real.cosh x ^ 2 - Real.sinh x ^ 2) := by ring
      _ = Real.sinh x * Real.cosh x - x := by rw [hcs]; ring
  have hev : cothMul =ᶠ[𝓝 x] fun t ↦ t * Real.cosh t / Real.sinh t :=
    Filter.eventually_of_mem (isOpen_ne.mem_nhds hx) fun t ht ↦ cothMul_eq_of_ne ht
  exact hd.congr_of_eventuallyEq hev

/-- Positivity and upper bound `0 < cothMulDeriv x < x` for `x > 0`. -/
theorem cothMulDeriv_pos_and_lt {x : ℝ} (hx : 0 < x) :
    0 < cothMulDeriv x ∧ cothMulDeriv x < x := by
  rw [cothMulDeriv_def]
  have hs_pos : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx
  have hs_sq_pos : 0 < Real.sinh x ^ 2 := sq_pos_of_pos hs_pos
  have h1 : 0 < (Real.sinh x * Real.cosh x - x) / Real.sinh x ^ 2 :=
    div_pos (sinh_cosh_sub_self_pos hx) hs_sq_pos
  have h2 : (Real.sinh x * Real.cosh x - x) / Real.sinh x ^ 2 < x := by
    rw [div_lt_iff₀ hs_sq_pos]
    have hcs := Real.cosh_sq_sub_sinh_sq x
    have hxc := mul_pos (Real.cosh_pos x) (x_cosh_sub_sinh_pos hx)
    nlinarith
  exact ⟨h1, h2⟩

private lemma cosh_sub_one_pos {t : ℝ} (ht : 0 < t) : 0 < Real.cosh t - 1 := by
  linarith [Real.one_lt_cosh.mpr ht.ne']

theorem self_lt_sinh {t : ℝ} (ht : 0 < t) : t < Real.sinh t := by
  have hm : StrictMonoOn (fun s : ℝ ↦ Real.sinh s - s) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun s hs ↦ ?_
    rw [interior_Ici] at hs
    have hd := ((Real.hasDerivAt_sinh s).fun_sub (hasDerivAt_id' s)).deriv
    rw [hd]
    exact cosh_sub_one_pos hs
  have h0 := hm self_mem_Ici ht.le ht
  simp only [Real.sinh_zero, sub_self] at h0
  linarith

/-! ### 2. Explicit `shellSolZero`, Critical Radius `R_c`, and Profiles `(4.24)`/`(4.29)` -/

private lemma sinh_pos_sub_bound {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ Real.sinh t - t ∧ Real.sinh t - t ≤ (Real.cosh 1 / 6) * t ^ 3 := by
  refine ⟨sub_nonneg.mpr (Real.self_le_sinh_iff.mpr ht.1), ?_⟩
  have hm1 : ∀ u ∈ Icc (0 : ℝ) 1, Real.sinh u ≤ Real.cosh 1 * u := fun u hu ↦ by
    have hm : MonotoneOn (fun s ↦ Real.cosh 1 * s - Real.sinh s) (Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop)
        (fun s _ ↦ ((contDiff_const.mul contDiff_id).sub
          Real.contDiff_sinh).differentiable_one s |>.differentiableWithinAt) fun s hs ↦ ?_
      rw [interior_Icc] at hs
      have hd := (((hasDerivAt_id' s).const_mul (Real.cosh 1)).fun_sub
        (Real.hasDerivAt_sinh s)).deriv
      simp only [mul_one] at hd; rw [hd]
      have hcosh : Real.cosh s ≤ Real.cosh 1 := by
        have hc := monotoneOn_of_deriv_nonneg (convex_Icc 0 1) Real.continuous_cosh.continuousOn
          (fun z _ ↦ (Real.hasDerivAt_cosh z).differentiableAt.differentiableWithinAt)
          fun z hz ↦ by
            rw [interior_Icc] at hz
            rw [(Real.hasDerivAt_cosh z).deriv]
            exact Real.sinh_nonneg_iff.mpr hz.1.le
        exact hc ⟨hs.1.le, hs.2.le⟩ (right_mem_Icc.mpr zero_le_one) hs.2.le
      linarith
    have h0 := hm (left_mem_Icc.mpr zero_le_one) hu hu.1
    simp only [mul_zero, Real.sinh_zero, sub_self] at h0; linarith
  have hm2 : ∀ u ∈ Icc (0 : ℝ) 1, Real.cosh u - 1 ≤ (Real.cosh 1 / 2) * u ^ 2 := fun u hu ↦ by
    have hm : MonotoneOn (fun s ↦ (Real.cosh 1 / 2) * s ^ 2 - (Real.cosh s - 1)) (Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop)
        (fun s _ ↦ (((contDiff_const.mul (contDiff_id.pow 2)).sub
          (Real.contDiff_cosh.sub contDiff_const)).differentiable_one s).differentiableWithinAt)
        fun s hs ↦ ?_
      rw [interior_Icc] at hs
      have hd : HasDerivAt (fun z ↦ (Real.cosh 1 / 2) * z ^ 2 - (Real.cosh z - 1))
          (Real.cosh 1 * s - Real.sinh s) s :=
        (((((hasDerivAt_id' s).pow 2).const_mul (Real.cosh 1 / 2)).fun_sub
          ((Real.hasDerivAt_cosh s).sub_const 1))).congr_deriv (by norm_num; ring)
      rw [hd.deriv]
      linarith [hm1 s (Ioo_subset_Icc_self hs)]
    have h0 := hm (left_mem_Icc.mpr zero_le_one) hu hu.1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.cosh_zero, sub_self] at h0
    linarith
  have hm3 : MonotoneOn (fun s ↦ (Real.cosh 1 / 6) * s ^ 3 - (Real.sinh s - s)) (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop)
      (fun s _ ↦ (((contDiff_const.mul (contDiff_id.pow 3)).sub
        (Real.contDiff_sinh.sub contDiff_id)).differentiable_one s).differentiableWithinAt)
      fun s hs ↦ ?_
    rw [interior_Icc] at hs
    have hd : HasDerivAt (fun z ↦ (Real.cosh 1 / 6) * z ^ 3 - (Real.sinh z - z))
        ((Real.cosh 1 / 2) * s ^ 2 - (Real.cosh s - 1)) s :=
      (((((hasDerivAt_id' s).pow 3).const_mul (Real.cosh 1 / 6)).fun_sub
        ((Real.hasDerivAt_sinh s).fun_sub (hasDerivAt_id' s)))).congr_deriv (by norm_num; ring)
    rw [hd.deriv]
    linarith [hm2 s (Ioo_subset_Icc_self hs)]
  have h0 := hm3 (left_mem_Icc.mpr zero_le_one) ht ht.1
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Real.sinh_zero, sub_self] at h0
  linarith

/-- Explicit formula for the `ρ = 0` linear solution (`f(σ) = σ`):
`shellSolZero (linearConsumption 1 0) 0 σ̂ r = σ̂ sinh r / r` for all `σ̂ > 0`, `r > 0`. -/
theorem linear_shellSolZero_eq {σHat r : ℝ} (hHat : 0 < σHat) (hr : 0 < r) :
    shellSolZero (linearConsumption 1 0) 0 σHat r = σHat * Real.sinh r / r := by
  set b := r + 1
  have hb : 0 < b := by linarith
  let w : ℝ → ℝ := fun x ↦ if x = 0 then σHat else σHat * Real.sinh x / x
  have hw_pos : ∀ x > 0, w x = σHat * Real.sinh x / x := fun x hx ↦ ite_eq_right hx.ne'
  have hw_zero : w 0 = σHat := ite_eq_left rfl
  have hw_near : ∀ x ∈ Ioc (0 : ℝ) 1,
      0 ≤ w x - σHat ∧ w x - σHat ≤ (σHat * Real.cosh 1 / 6) * x ^ 2 := fun x hx ↦ by
    rw [hw_pos x hx.1]
    obtain ⟨h1, h2⟩ := sinh_pos_sub_bound ⟨hx.1.le, hx.2⟩
    have hd1 : 0 ≤ (Real.sinh x - x) / x := div_nonneg h1 hx.1.le
    have hd2 : (Real.sinh x - x) / x ≤ (Real.cosh 1 / 6) * x ^ 2 := by
      rw [div_le_iff₀ hx.1]; nlinarith
    have heq : σHat * Real.sinh x / x - σHat = σHat * ((Real.sinh x - x) / x) := by
      field_simp [hx.1.ne']
    rw [heq]
    exact ⟨mul_nonneg hHat.le hd1, by nlinarith [mul_le_mul_of_nonneg_left hd2 hHat.le]⟩
  have h_tend0 : Tendsto w (𝓝[>] 0) (𝓝 σHat) := by
    have hlim : Tendsto (fun x : ℝ ↦ σHat + (σHat * Real.cosh 1 / 6) * x ^ 2)
        (𝓝[>] 0) (𝓝 σHat) := by
      simpa using ((by fun_prop :
        Continuous (fun x : ℝ ↦ σHat + (σHat * Real.cosh 1 / 6) * x ^ 2)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_ <;>
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx
      have h := hw_near x ⟨hx.1, hx.2.le⟩
      linarith
  have h_cont : ContinuousOn w (Ico 0 b) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · exact (continuousWithinAt_Ioi_iff_Ici.mp
        (by rw [ContinuousWithinAt, hw_zero]; exact h_tend0)).mono Ico_subset_Ici_self
    · have hc : ContinuousAt (fun t : ℝ ↦ σHat * Real.sinh t / t) x :=
        ((continuousAt_const.mul Real.continuous_sinh.continuousAt).div continuousAt_id hx_pos.ne')
      have hev : w =ᶠ[𝓝 x] fun t : ℝ ↦ σHat * Real.sinh t / t :=
        Filter.eventually_of_mem (Ioi_mem_nhds hx_pos) fun t ht ↦ hw_pos t ht
      exact (hc.congr hev.symm).continuousWithinAt
  have h_deriv0 : HasDerivWithinAt w 0 (Ico 0 b) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have h_sl : Tendsto (slope w 0) (𝓝[>] 0) (𝓝 0) := by
      have h_zero : Tendsto (fun x : ℝ ↦ (σHat * Real.cosh 1 / 6) * x) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((by fun_prop :
          Continuous (fun x : ℝ ↦ (σHat * Real.cosh 1 / 6) * x)).tendsto 0).mono_left
          nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_zero ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx
        rw [slope_def_field, sub_zero, hw_zero]
        exact div_nonneg (hw_near x ⟨hx.1, hx.2.le⟩).1 hx.1.le
      · filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx
        rw [slope_def_field, sub_zero, hw_zero]
        exact (div_le_iff₀ hx.1).mpr (by nlinarith [(hw_near x ⟨hx.1, hx.2.le⟩).2])
    exact h_sl.mono_left (nhdsWithin_mono 0 fun _ hy ↦ lt_of_le_of_ne hy.1.1 (Ne.symm hy.2))
  have h_c2 : ContDiffOn ℝ 2 w (Ioo 0 b) :=
    ((contDiff_const.mul Real.contDiff_sinh).contDiffOn.div contDiffOn_id
      fun _ (ht : _ ∈ Ioo 0 b) ↦ ht.1.ne').congr fun t ht ↦ hw_pos t ht.1
  have h_ge : ∀ t ∈ Ico 0 b, 0 ≤ w t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [hw_zero]; exact hHat.le
    · rw [hw_pos t ht_pos]
      exact div_nonneg (mul_nonneg hHat.le (Real.sinh_nonneg_iff.mpr ht_pos.le)) ht_pos.le
  have h_ode : ∀ t ∈ Ioo 0 b, radialLaplacian w t = linearConsumption 1 0 (w t) := fun t ht ↦ by
    have ht0 : 0 < t := ht.1
    have hd1 : ∀ x ∈ Ioi (0 : ℝ),
        HasDerivAt (fun s : ℝ ↦ σHat * Real.sinh s / s)
          (σHat * (x * Real.cosh x - Real.sinh x) / x ^ 2) x := fun x hx ↦
      (((Real.hasDerivAt_sinh x).const_mul σHat).fun_div (hasDerivAt_id' x) hx.ne').congr_deriv
        (by field_simp [hx.ne'])
    have hev_w : w =ᶠ[𝓝 t] fun s : ℝ ↦ σHat * Real.sinh s / s :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht0) fun x hx ↦ hw_pos x hx
    have hev_dw : deriv w =ᶠ[𝓝 t] fun x : ℝ ↦ σHat * (x * Real.cosh x - Real.sinh x) / x ^ 2 :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht0) fun x hx ↦
        ((hd1 x hx).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ hw_pos y hy)).deriv
    have hnum : HasDerivAt (fun x : ℝ ↦ σHat * (x * Real.cosh x - Real.sinh x))
        (σHat * (t * Real.sinh t)) t :=
      ((((hasDerivAt_id' t).fun_mul (Real.hasDerivAt_cosh t)).fun_sub
        (Real.hasDerivAt_sinh t)).const_mul σHat).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun x : ℝ ↦ σHat * (x * Real.cosh x - Real.sinh x) / x ^ 2)
        (σHat * ((t ^ 2 + 2) * Real.sinh t - 2 * t * Real.cosh t) / t ^ 3) t :=
      (hnum.fun_div ((hasDerivAt_id' t).pow 2) (pow_ne_zero 2 ht0.ne')).congr_deriv
        (by norm_num; field_simp [ht0.ne']; ring)
    rw [radialLaplacian_def, ((hd1 t ht0).congr_of_eventuallyEq hev_w).deriv,
      (hd2.congr_of_eventuallyEq hev_dw).deriv, linearConsumption_apply, hw_pos t ht0]
    field_simp [ht0.ne']; ring
  have hivp : IsProliferatingIVP (linearConsumption 1 0) 0 σHat 0 0 b w :=
    ⟨hb, h_cont, h_c2, h_ge, hw_zero, h_deriv0, h_ode⟩
  have heq := eq_shellSolZero_of_isProliferatingIVP (IsConsumptionRate.linear one_pos) hivp
    ⟨hr.le, lt_add_one r⟩
  rw [← heq, hw_pos r hr]

/-- Critical radius `R_c` in the linear case (`f(σ) = σ`): `R_c > 0` is the unique positive root
of `sinh R / R = σ̄ / σ̂` (`main.tex` L1935–1938). -/
theorem linear_criticalRadius_eq {σHat σBar : ℝ} (hHat : 0 < σHat) (hHatBar : σHat < σBar) :
    let Rc := criticalRadius (linearConsumption 1 0) 0 σHat σBar
    0 < Rc ∧ Real.sinh Rc / Rc = σBar / σHat ∧
      ∀ R > 0, Real.sinh R / R = σBar / σHat → R = Rc := by
  have hf := IsConsumptionRate.linear one_pos (σ₀ := 0)
  set Rc := criticalRadius (linearConsumption 1 0) 0 σHat σBar
  have hRc := criticalRadius_pos hf hHat hHatBar
  have hev : Real.sinh Rc / Rc = σBar / σHat := by
    have hv := shellSolZero_criticalRadius hf hHat hHatBar
    rw [linear_shellSolZero_eq hHat hRc] at hv
    have h1 : σHat * (Real.sinh Rc / Rc) = σBar := by
      linarith [show σHat * (Real.sinh Rc / Rc) = σHat * Real.sinh Rc / Rc by ring]
    exact (eq_div_iff hHat.ne').mpr (by linarith)
  refine ⟨hRc, hev, fun R hR hreq ↦ ?_⟩
  have hval : shellSolZero (linearConsumption 1 0) 0 σHat R = σBar := by
    rw [linear_shellSolZero_eq hHat hR]
    calc σHat * Real.sinh R / R = σHat * (Real.sinh R / R) := by ring
      _ = σHat * (σBar / σHat) := by rw [hreq]
      _ = σBar := mul_div_cancel₀ _ hHat.ne'
  exact eq_criticalRadius_of_eq hf hHat hHatBar hR.le hval

/-- Explicit linear quiescent-core profile from `(4.24)_1` (`0 < λ`) and `(4.29)_1` (`λ = 0`). -/
noncomputable def linearCoreExplicit (σHat ρ lam r : ℝ) : ℝ :=
  if lam ≤ 0 then σHat
  else if r = 0 then Real.sqrt lam * ρ * σHat / Real.sinh (Real.sqrt lam * ρ)
  else (ρ * σHat / Real.sinh (Real.sqrt lam * ρ)) * (Real.sinh (Real.sqrt lam * r) / r)

theorem linearCoreExplicit_def (σHat ρ lam r : ℝ) :
    linearCoreExplicit σHat ρ lam r =
      if lam ≤ 0 then σHat
      else if r = 0 then Real.sqrt lam * ρ * σHat / Real.sinh (Real.sqrt lam * ρ)
      else (ρ * σHat / Real.sinh (Real.sqrt lam * ρ)) * (Real.sinh (Real.sqrt lam * r) / r) := by
  rfl

/-- Explicit linear proliferating-shell profile from `(4.24)_2` (`0 < λ`) and `(4.29)_2`
(`λ = 0`). -/
noncomputable def linearShellExplicit (σHat ρ lam r : ℝ) : ℝ :=
  (σHat / r) * (cothMul (Real.sqrt lam * ρ) * Real.sinh (r - ρ) + ρ * Real.cosh (r - ρ))

theorem linearShellExplicit_def (σHat ρ lam r : ℝ) :
    linearShellExplicit σHat ρ lam r =
      (σHat / r) * (cothMul (Real.sqrt lam * ρ) * Real.sinh (r - ρ) + ρ * Real.cosh (r - ρ)) := by
  rfl

/-- Explicit composite nutrient profile `σ(r, ρ, λ)` for `(4.24)` and `(4.29)` on `[0, +∞)`. -/
noncomputable def linearLayerExplicit (σHat ρ lam r : ℝ) : ℝ :=
  if r ≤ ρ then linearCoreExplicit σHat ρ lam r else linearShellExplicit σHat ρ lam r

theorem linearLayerExplicit_def (σHat ρ lam r : ℝ) :
    linearLayerExplicit σHat ρ lam r =
      if r ≤ ρ then linearCoreExplicit σHat ρ lam r else linearShellExplicit σHat ρ lam r := by
  rfl

/-- Explicit quiescent-core profile `(4.24)_1` and quiescent flux `Φ_h(ρ)` for `h(σ) = λ σ`
(`0 < λ ≤ 1`). -/
theorem linear_quiescentProfile_and_flux {σHat ρ lam : ℝ} (hHat : 0 < σHat) (hρ : 0 < ρ)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    (∀ r ∈ Icc 0 ρ, quiescentProfile (linearConsumption lam 0) 0 σHat ρ r =
      linearCoreExplicit σHat ρ lam r) ∧
    quiescentFlux (linearConsumption lam 0) 0 σHat ρ =
      (σHat / ρ) * (cothMul (Real.sqrt lam * ρ) - 1) := by
  have hA1 := conditionA1_linear hlam0 hlam1 hHat.le
  set a := Real.sqrt lam
  have ha : 0 < a := Real.sqrt_pos.mpr hlam0
  have ha2 : a ^ 2 = lam := Real.sq_sqrt hlam0.le
  have har_pos : 0 < a * ρ := mul_pos ha hρ
  have hs_ne : Real.sinh (a * ρ) ≠ 0 := (Real.sinh_pos_iff.mpr har_pos).ne'
  set C := a * ρ * σHat / Real.sinh (a * ρ)
  have hC_pos : 0 < C := div_pos (mul_pos har_pos hHat) (Real.sinh_pos_iff.mpr har_pos)
  set w0 := shellSolZero (linearConsumption 1 0) 0 1
  have hf1 : IsConsumptionRate (linearConsumption 1 0) 0 := IsConsumptionRate.linear one_pos
  have hw0_c2 : ContDiffOn ℝ 2 w0 (Ici 0) := contDiffOn_shellSolZero_Ici hf1 1
  let u : ℝ → ℝ := fun r ↦ C * w0 (a * r)
  have hu_eq : ∀ r ≥ 0, u r = linearCoreExplicit σHat ρ lam r := fun r hr ↦ by
    dsimp [u]
    rw [linearCoreExplicit_def, ite_eq_right hlam0.not_ge]
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · rw [ite_eq_left rfl, mul_zero]
      have hwz : w0 0 = 1 := shellSolZero_at_zero hf1 1
      rw [hwz, mul_one]
    · rw [ite_eq_right hr_pos.ne']
      have hwpos : w0 (a * r) = 1 * Real.sinh (a * r) / (a * r) :=
        linear_shellSolZero_eq one_pos (mul_pos ha hr_pos)
      rw [hwpos]
      dsimp [C, a]
      field_simp [ha.ne', hr_pos.ne', hs_ne]
  have hu_cont : ContinuousOn u (Icc 0 ρ) :=
    continuousOn_const.mul ((continuousOn_shellSolZero hf1 1).comp
      (continuous_const.mul continuous_id).continuousOn fun r hr ↦ mul_nonneg ha.le hr.1)
  have hu_c2 : ContDiffOn ℝ 2 u (Ioc 0 ρ) :=
    contDiffOn_const.mul (hw0_c2.comp (contDiff_const.mul contDiff_id).contDiffOn
      fun r hr ↦ mul_nonneg ha.le hr.1.le)
  have hu_ge0 : ∀ r ∈ Icc 0 ρ, 0 ≤ u r := fun r hr ↦
    mul_nonneg hC_pos.le (zero_le_one.trans (shellSolZero_ge_sigmaHat hf1 zero_le_one
      (mul_nonneg ha.le hr.1)))
  have hu_d0 : HasDerivWithinAt u 0 (Icc 0 ρ) 0 := by
    have hd0 : HasDerivAt w0 0 0 := hasDerivAt_shellSolZero_zero hf1 1
    have hmul0 : HasDerivAt (fun r : ℝ ↦ a * r) a 0 :=
      ((hasDerivAt_id' (0 : ℝ)).const_mul a).congr_deriv (mul_one a)
    have hc0 : HasDerivAt (fun r : ℝ ↦ C * w0 (a * r)) (C * (0 * a)) 0 :=
      (hd0.comp_of_eq 0 hmul0 (mul_zero a).symm).const_mul C
    simpa [u] using hc0.hasDerivWithinAt
  have hu_rho : u ρ = σHat := by
    rw [hu_eq ρ hρ.le, linearCoreExplicit_def, ite_eq_right hlam0.not_ge, ite_eq_right hρ.ne']
    field_simp [hρ.ne', hs_ne]
  have hu_ode : ∀ r ∈ Ioo 0 ρ, radialLaplacian u r = linearConsumption lam 0 (u r) := fun r hr ↦ by
    have hr0 : 0 < r := hr.1
    have hraw_d1 : ∀ x ∈ Ioi (0 : ℝ),
        HasDerivAt (fun s : ℝ ↦ (ρ * σHat / Real.sinh (a * ρ)) * (Real.sinh (a * s) / s))
          ((ρ * σHat / Real.sinh (a * ρ)) *
            ((a * Real.cosh (a * x) * x - Real.sinh (a * x)) / x ^ 2)) x := fun x hx ↦ by
      have hmul : HasDerivAt (fun s : ℝ ↦ a * s) a x :=
        ((hasDerivAt_id' x).const_mul a).congr_deriv (mul_one a)
      have hs1 : HasDerivAt (fun s : ℝ ↦ Real.sinh (a * s)) (a * Real.cosh (a * x)) x :=
        ((Real.hasDerivAt_sinh (a * x)).comp x hmul).congr_deriv (by ring)
      exact ((hs1.fun_div (hasDerivAt_id' x) hx.ne').const_mul _).congr_deriv (by ring)
    have hraw_eq : ∀ s > 0, u s =
        (ρ * σHat / Real.sinh (a * ρ)) * (Real.sinh (a * s) / s) := fun s hs ↦ by
      rw [hu_eq s hs.le, linearCoreExplicit_def, ite_eq_right hlam0.not_ge, ite_eq_right hs.ne']
    have hev_u : u =ᶠ[𝓝 r]
        fun s : ℝ ↦ (ρ * σHat / Real.sinh (a * ρ)) * (Real.sinh (a * s) / s) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hr0) fun s hs ↦ hraw_eq s hs
    have hev_du : deriv u =ᶠ[𝓝 r] fun x : ℝ ↦ (ρ * σHat / Real.sinh (a * ρ)) *
        ((a * Real.cosh (a * x) * x - Real.sinh (a * x)) / x ^ 2) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hr0) fun x hx ↦
        ((hraw_d1 x hx).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ hraw_eq y hy)).deriv
    have hnum : HasDerivAt (fun x : ℝ ↦ a * Real.cosh (a * x) * x - Real.sinh (a * x))
        (a ^ 2 * r * Real.sinh (a * r)) r := by
      have hmul : HasDerivAt (fun t : ℝ ↦ a * t) a r :=
        ((hasDerivAt_id' r).const_mul a).congr_deriv (mul_one a)
      have h1 : HasDerivAt (fun x : ℝ ↦ Real.cosh (a * x)) (a * Real.sinh (a * r)) r :=
        ((Real.hasDerivAt_cosh (a * r)).comp r hmul).congr_deriv (by ring)
      have h2 : HasDerivAt (fun x : ℝ ↦ a * Real.cosh (a * x) * x)
          (a * (a * Real.sinh (a * r)) * r + a * Real.cosh (a * r) * 1) r :=
        (h1.const_mul a).fun_mul (hasDerivAt_id' r)
      have h3 : HasDerivAt (fun x : ℝ ↦ Real.sinh (a * x)) (a * Real.cosh (a * r)) r :=
        ((Real.hasDerivAt_sinh (a * r)).comp r hmul).congr_deriv (by ring)
      exact (h2.fun_sub h3).congr_deriv (by ring)
    have hp2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r :=
      (hasDerivAt_pow 2 r).congr_deriv (by simp)
    have hd2 : HasDerivAt (fun x : ℝ ↦ (ρ * σHat / Real.sinh (a * ρ)) *
          ((a * Real.cosh (a * x) * x - Real.sinh (a * x)) / x ^ 2))
        ((ρ * σHat / Real.sinh (a * ρ)) *
          ((a ^ 2 * r ^ 2 * Real.sinh (a * r) -
            2 * (a * Real.cosh (a * r) * r - Real.sinh (a * r))) / r ^ 3)) r :=
      ((hnum.fun_div hp2 (pow_ne_zero 2 hr0.ne')).const_mul _).congr_deriv
        (by field_simp [hr0.ne'])
    rw [radialLaplacian_def, ((hraw_d1 r hr0).congr_of_eventuallyEq hev_u).deriv,
      (hd2.congr_of_eventuallyEq hev_du).deriv, linearConsumption_apply, sub_zero, hraw_eq r hr0]
    have ha_sq : a ^ 2 = lam := ha2
    field_simp [hr0.ne']
    rw [← ha_sq]
    ring
  have hbvp : IsQuiescentBVP (linearConsumption lam 0) 0 σHat ρ u :=
    ⟨hu_cont, hu_c2, hu_ge0, hu_d0, hu_rho, hu_ode⟩
  have hprof : ∀ r ∈ Icc 0 ρ, quiescentProfile (linearConsumption lam 0) 0 σHat ρ r =
      linearCoreExplicit σHat ρ lam r := fun r hr ↦ by
    have heq := eqOn_quiescentProfile_of_isQuiescentBVP hA1 hHat hρ hbvp hr
    exact heq.symm.trans (hu_eq r hr.1)
  refine ⟨hprof, ?_⟩
  rw [quiescentFlux_eq_integral hA1 hHat hρ]
  have hcongr : ∫ s in (0 : ℝ)..ρ, s ^ 2 * linearConsumption lam 0
      (quiescentProfile (linearConsumption lam 0) 0 σHat ρ s) =
      ∫ s in (0 : ℝ)..ρ, (ρ * σHat / Real.sinh (a * ρ)) * (a ^ 2 * s * Real.sinh (a * s)) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hρ.le] at hs
    rw [hprof s hs, linearConsumption_apply, sub_zero]
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · simp
    · rw [linearCoreExplicit_def, ite_eq_right hlam0.not_ge, ite_eq_right hs_pos.ne']
      rw [show Real.sqrt lam = a from rfl]
      have ha_sq : a ^ 2 = lam := ha2
      field_simp [hs_pos.ne']
      rw [← ha_sq]
  have hanti : ∀ s ∈ uIcc (0 : ℝ) ρ,
      HasDerivAt (fun t : ℝ ↦ (ρ * σHat / Real.sinh (a * ρ)) *
        (a * t * Real.cosh (a * t) - Real.sinh (a * t)))
        ((ρ * σHat / Real.sinh (a * ρ)) * (a ^ 2 * s * Real.sinh (a * s))) s := fun s _ ↦ by
    have hmul : HasDerivAt (fun t : ℝ ↦ a * t) a s :=
      ((hasDerivAt_id' s).const_mul a).congr_deriv (mul_one a)
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.cosh (a * t)) (a * Real.sinh (a * s)) s :=
      ((Real.hasDerivAt_cosh (a * s)).comp s hmul).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ a * t * Real.cosh (a * t))
        (a * Real.cosh (a * s) + a * s * (a * Real.sinh (a * s))) s :=
      (((hasDerivAt_id' s).const_mul a).fun_mul h1).congr_deriv (by ring)
    have h3 : HasDerivAt (fun t : ℝ ↦ Real.sinh (a * t)) (a * Real.cosh (a * s)) s :=
      ((Real.hasDerivAt_sinh (a * s)).comp s hmul).congr_deriv (by ring)
    exact ((h2.fun_sub h3).const_mul _).congr_deriv (by ring)
  have hcont_int : Continuous (fun s : ℝ ↦
      (ρ * σHat / Real.sinh (a * ρ)) * (a ^ 2 * s * Real.sinh (a * s))) := by fun_prop
  rw [hcongr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hanti (hcont_int.intervalIntegrable 0 ρ)]
  simp only [mul_zero, zero_mul, Real.sinh_zero, sub_zero]
  rw [cothMul_eq_of_ne har_pos.ne']
  field_simp [hρ.ne', hs_ne]

/-- Explicit proliferating-shell profiles `(4.24)_2` (`0 < λ ≤ 1`) and `(4.29)_2` (`λ = 0`) on
`[ρ, +∞)`. -/
theorem linear_shellProfile_eq {σHat ρ lam r : ℝ} (hHat : 0 < σHat) (hρ : 0 < ρ)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hr : ρ ≤ r) :
    (0 < lam → proliferatingProfile (linearConsumption 1 0) (linearConsumption lam 0)
      0 σHat ρ r = linearShellExplicit σHat ρ lam r) ∧
    (lam = 0 → auxProfile (linearConsumption 1 0) 0 σHat ρ 0 r =
      linearShellExplicit σHat ρ 0 r) := by
  set A := cothMul (Real.sqrt lam * ρ)
  have hA1_ge : 1 ≤ A := (one_le_cothMul_le_cosh _).1
  set b := r + 1
  have hρb : ρ < b := by linarith
  have h_ivp : IsProliferatingIVP (linearConsumption 1 0) 0 σHat ρ
      ((σHat / ρ) * (A - 1)) b (linearShellExplicit σHat ρ lam) := by
    have h_fn : linearShellExplicit σHat ρ lam = fun t : ℝ ↦
        (σHat / t) * (A * Real.sinh (t - ρ) + ρ * Real.cosh (t - ρ)) := by
      ext t; rw [linearShellExplicit_def]
    have hcont : ContinuousOn (linearShellExplicit σHat ρ lam) (Ico ρ b) := by
      rw [h_fn]
      refine (continuousOn_const.div continuousOn_id
        fun t (ht : t ∈ Ico ρ b) ↦ (hρ.trans_le ht.1).ne').mul ?_
      exact (continuousOn_const.mul (Real.continuous_sinh.comp
        (continuous_id.sub continuous_const)).continuousOn).add
        (continuousOn_const.mul (Real.continuous_cosh.comp
          (continuous_id.sub continuous_const)).continuousOn)
    have hc2 : ContDiffOn ℝ 2 (linearShellExplicit σHat ρ lam) (Ioo ρ b) := by
      rw [h_fn]
      refine (contDiffOn_const.div contDiffOn_id
        fun t (ht : t ∈ Ioo ρ b) ↦ (hρ.trans ht.1).ne').mul ?_
      exact (contDiffOn_const.mul (Real.contDiff_sinh.comp
        (contDiff_id.sub contDiff_const)).contDiffOn).add
        (contDiffOn_const.mul (Real.contDiff_cosh.comp
          (contDiff_id.sub contDiff_const)).contDiffOn)
    have hge : ∀ t ∈ Ico ρ b, 0 ≤ linearShellExplicit σHat ρ lam t := fun t ht ↦ by
      rw [linearShellExplicit_def]
      have ht_pos : 0 < t := hρ.trans_le ht.1
      have h1 : 0 ≤ Real.sinh (t - ρ) := Real.sinh_nonneg_iff.mpr (sub_nonneg.mpr ht.1)
      have h2 : 0 ≤ Real.cosh (t - ρ) := (Real.cosh_pos _).le
      change 0 ≤ σHat / t * (A * Real.sinh (t - ρ) + ρ * Real.cosh (t - ρ))
      positivity
    have hat : linearShellExplicit σHat ρ lam ρ = σHat := by
      rw [linearShellExplicit_def, sub_self, Real.sinh_zero, Real.cosh_zero]
      field_simp [hρ.ne']; ring
    have hd_all : ∀ t > 0, HasDerivAt (linearShellExplicit σHat ρ lam)
        ((σHat / t ^ 2) * (t * (A * Real.cosh (t - ρ) + ρ * Real.sinh (t - ρ)) -
          (A * Real.sinh (t - ρ) + ρ * Real.cosh (t - ρ)))) t := fun t ht ↦ by
      have hM : HasDerivAt (fun x : ℝ ↦ A * Real.sinh (x - ρ) + ρ * Real.cosh (x - ρ))
          (A * Real.cosh (t - ρ) + ρ * Real.sinh (t - ρ)) t := by
        have hsub : HasDerivAt (fun x : ℝ ↦ x - ρ) 1 t := (hasDerivAt_id' t).sub_const ρ
        have h1 : HasDerivAt (fun x : ℝ ↦ Real.sinh (x - ρ)) (Real.cosh (t - ρ)) t :=
          hsub.sinh.congr_deriv (mul_one _)
        have h2 : HasDerivAt (fun x : ℝ ↦ Real.cosh (x - ρ)) (Real.sinh (t - ρ)) t :=
          hsub.cosh.congr_deriv (mul_one _)
        exact (h1.const_mul A).fun_add (h2.const_mul ρ)
      have h_eq : linearShellExplicit σHat ρ lam = fun x : ℝ ↦
          σHat * (A * Real.sinh (x - ρ) + ρ * Real.cosh (x - ρ)) / x := by
        ext x; rw [linearShellExplicit_def]; ring
      rw [h_eq]
      exact ((hM.const_mul σHat).fun_div (hasDerivAt_id' t) ht.ne').congr_deriv
        (by field_simp [ht.ne'])
    have hderiv_rho : HasDerivWithinAt (linearShellExplicit σHat ρ lam)
        ((σHat / ρ) * (A - 1)) (Ico ρ b) ρ := by
      refine (hd_all ρ hρ).hasDerivWithinAt.congr_deriv ?_
      rw [sub_self, Real.sinh_zero, Real.cosh_zero]
      field_simp [hρ.ne']; ring
    have hode : ∀ t ∈ Ioo ρ b, radialLaplacian (linearShellExplicit σHat ρ lam) t =
        linearConsumption 1 0 (linearShellExplicit σHat ρ lam t) := fun t ht ↦ by
      have ht_pos : 0 < t := hρ.trans ht.1
      have hev : deriv (linearShellExplicit σHat ρ lam) =ᶠ[𝓝 t] fun x : ℝ ↦
          (σHat / x ^ 2) * (x * (A * Real.cosh (x - ρ) + ρ * Real.sinh (x - ρ)) -
            (A * Real.sinh (x - ρ) + ρ * Real.cosh (x - ρ))) :=
        Filter.eventually_of_mem (Ioi_mem_nhds ht_pos) fun x hx ↦ (hd_all x hx).deriv
      have hsub : HasDerivAt (fun x : ℝ ↦ x - ρ) 1 t := (hasDerivAt_id' t).sub_const ρ
      have hcsh : HasDerivAt (fun x : ℝ ↦ Real.cosh (x - ρ)) (Real.sinh (t - ρ)) t :=
        hsub.cosh.congr_deriv (mul_one _)
      have hsnh : HasDerivAt (fun x : ℝ ↦ Real.sinh (x - ρ)) (Real.cosh (t - ρ)) t :=
        hsub.sinh.congr_deriv (mul_one _)
      have hM' : HasDerivAt (fun x : ℝ ↦ A * Real.cosh (x - ρ) + ρ * Real.sinh (x - ρ))
          (A * Real.sinh (t - ρ) + ρ * Real.cosh (t - ρ)) t :=
        (hcsh.const_mul A).fun_add (hsnh.const_mul ρ)
      have hM : HasDerivAt (fun x : ℝ ↦ A * Real.sinh (x - ρ) + ρ * Real.cosh (x - ρ))
          (A * Real.cosh (t - ρ) + ρ * Real.sinh (t - ρ)) t :=
        (hsnh.const_mul A).fun_add (hcsh.const_mul ρ)
      have hnum : HasDerivAt (fun x : ℝ ↦ x * (A * Real.cosh (x - ρ) + ρ * Real.sinh (x - ρ)) -
            (A * Real.sinh (x - ρ) + ρ * Real.cosh (x - ρ)))
          (t * (A * Real.sinh (t - ρ) + ρ * Real.cosh (t - ρ))) t :=
        (((hasDerivAt_id' t).fun_mul hM').fun_sub hM).congr_deriv (by ring)
      have hp2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t :=
        (hasDerivAt_pow 2 t).congr_deriv (by simp)
      have hd2 : HasDerivAt (fun x : ℝ ↦ (σHat / x ^ 2) *
            (x * (A * Real.cosh (x - ρ) + ρ * Real.sinh (x - ρ)) -
              (A * Real.sinh (x - ρ) + ρ * Real.cosh (x - ρ))))
          ((σHat * (t ^ 2 * (A * Real.sinh (t - ρ) + ρ * Real.cosh (t - ρ)) -
            2 * (t * (A * Real.cosh (t - ρ) + ρ * Real.sinh (t - ρ)) -
              (A * Real.sinh (t - ρ) + ρ * Real.cosh (t - ρ))))) / t ^ 3) t := by
        have h_eq' : (fun x : ℝ ↦ (σHat / x ^ 2) *
              (x * (A * Real.cosh (x - ρ) + ρ * Real.sinh (x - ρ)) -
                (A * Real.sinh (x - ρ) + ρ * Real.cosh (x - ρ)))) =
            fun x : ℝ ↦ σHat * (x * (A * Real.cosh (x - ρ) + ρ * Real.sinh (x - ρ)) -
              (A * Real.sinh (x - ρ) + ρ * Real.cosh (x - ρ))) / x ^ 2 := by
          ext x; ring
        rw [h_eq']
        exact ((hnum.const_mul σHat).fun_div hp2 (pow_ne_zero 2 ht_pos.ne')).congr_deriv
          (by field_simp [ht_pos.ne'])
      rw [radialLaplacian_def, (hd_all t ht_pos).deriv, (hd2.congr_of_eventuallyEq hev).deriv,
        linearConsumption_apply, linearShellExplicit_def]
      change _ = 1 * (σHat / t * (A * Real.sinh (t - ρ) + ρ * Real.cosh (t - ρ)) - 0)
      field_simp [ht_pos.ne']
      ring
    exact ⟨hρb, hcont, hc2, hge, hat, hderiv_rho, hode⟩
  have hf1 := IsConsumptionRate.linear one_pos (σ₀ := 0)
  refine ⟨fun hlam_pos ↦ ?_, fun hlam_eq0 ↦ ?_⟩
  · have hA1 := conditionA1_linear hlam_pos hlam1 hHat.le
    have hfl := (linear_quiescentProfile_and_flux hHat hρ hlam_pos hlam1).2
    rw [proliferatingProfile_def, hfl]
    exact (eqOn_shellIVP_of_isProliferatingIVP hf1 hρ.le (fun h0 ↦ absurd h0 hρ.ne') h_ivp
      ⟨hr, lt_add_one r⟩).symm
  · subst hlam_eq0
    have hA0 : (σHat / ρ) * (A - 1) = 0 := by simp [A]
    rw [hA0] at h_ivp
    rw [auxProfile_def, zero_mul]
    exact (eqOn_shellIVP_of_isProliferatingIVP hf1 hρ.le (fun h0 ↦ absurd h0 hρ.ne') h_ivp
      ⟨hr, lt_add_one r⟩).symm

/-- Explicit identification of the full piecewise nutrient profile `(4.24)` (`0 < λ ≤ 1`) and
`(4.29)` (`λ = 0`) on `[0, +∞)`. -/
theorem linear_layerProfile_eq {σHat ρ lam r : ℝ} (hHat : 0 < σHat) (hρ : 0 < ρ)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hr0 : 0 ≤ r) :
    (0 < lam → twoLayerProfile (linearConsumption 1 0) (linearConsumption lam 0)
      0 σHat ρ r = linearLayerExplicit σHat ρ lam r) ∧
    (lam = 0 → necroticLayerProfile (linearConsumption 1 0) 0 σHat ρ r =
      linearLayerExplicit σHat ρ 0 r) := by
  refine ⟨fun hlam_pos ↦ ?_, fun hlam_eq0 ↦ ?_⟩
  · rw [twoLayerProfile_def, linearLayerExplicit_def]
    split_ifs with hle
    · exact (linear_quiescentProfile_and_flux hHat hρ hlam_pos hlam1).1 r ⟨hr0, hle⟩
    · exact (linear_shellProfile_eq hHat hρ hlam0 hlam1 (not_le.mp hle).le).1 hlam_pos
  · subst hlam_eq0
    rw [necroticLayerProfile_def, linearLayerExplicit_def]
    split_ifs with hle
    · simp [linearCoreExplicit_def]
    · have h_aux := (linear_shellProfile_eq hHat hρ le_rfl hlam1 (not_le.mp hle).le).2 rfl
      rwa [auxProfile_def, zero_mul] at h_aux

/-- General implicit differentiation within a set `s` for `H (y x, x) = 0`:
if `H` has Fréchet derivative `D` at `(y₀, x₀)` with `a := D (1, 0) ≠ 0`, `y` is continuous
within `s` at `x₀` with `y x₀ = y₀`, and `H (y x, x) = 0` eventually on `𝓝[s] x₀`, then `y` has
Fréchet derivative `-(1 / a) • (D ∘ inr)` within `s` at `x₀`. -/
theorem hasFDerivWithinAt_implicit {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {H : ℝ × X → ℝ} {D : ℝ × X →L[ℝ] ℝ} {y : X → ℝ} {s : Set X} {y₀ : ℝ} {x₀ : X}
    (hH : HasFDerivAt H D (y₀, x₀)) (hH0 : H (y₀, x₀) = 0) (ha : D (1, 0) ≠ 0)
    (hy0 : y x₀ = y₀) (hy_cont : ContinuousWithinAt y s x₀)
    (hy_zero : ∀ᶠ x in 𝓝[s] x₀, H (y x, x) = 0) :
    HasFDerivWithinAt y ((-(1 / D (1, 0))) • (D.comp (ContinuousLinearMap.inr ℝ ℝ X))) s x₀ := by
  set a := D (1, 0)
  set Lx : X →L[ℝ] ℝ := D.comp (ContinuousLinearMap.inr ℝ ℝ X)
  have hD_decomp : ∀ (dy : ℝ) (dx : X), D (dy, dx) = a * dy + Lx dx := fun dy dx ↦ by
    have hsplit : (dy, dx) = dy • ((1 : ℝ), (0 : X)) + (0, dx) := by ext <;> simp
    rw [hsplit, map_add, map_smul, smul_eq_mul]
    simp [a, Lx, mul_comm]
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  have h_tend : Tendsto (fun x ↦ (y x, x)) (𝓝[s] x₀) (𝓝 (y₀, x₀)) := by
    rw [← hy0]; exact hy_cont.prodMk continuousWithinAt_id
  have h_lo : (fun x ↦ -(a * (y x - y₀) + Lx (x - x₀))) =o[𝓝[s] x₀]
      fun x ↦ (y x - y₀, x - x₀) := by
    have h1 := hH.isLittleO.comp_tendsto h_tend
    refine h1.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [hy_zero] with x hx
    simp only [Function.comp_apply, hx, hH0, sub_zero, Prod.mk_sub_mk, hD_decomp]
    ring
  have h_lo_norm : (fun x ↦ a * (y x - y₀) + Lx (x - x₀)) =o[𝓝[s] x₀]
      fun x ↦ |y x - y₀| + ‖x - x₀‖ := by
    rw [Asymptotics.isLittleO_iff] at h_lo ⊢
    intro c hc
    filter_upwards [h_lo hc] with x hx
    have hn : ‖(y x - y₀, x - x₀)‖ ≤ |y x - y₀| + ‖x - x₀‖ := by
      rw [Prod.norm_def, Real.norm_eq_abs]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
    have hnn : ‖|y x - y₀| + ‖x - x₀‖‖ = |y x - y₀| + ‖x - x₀‖ :=
      Real.norm_of_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _))
    calc ‖a * (y x - y₀) + Lx (x - x₀)‖
        = ‖-(a * (y x - y₀) + Lx (x - x₀))‖ := (norm_neg _).symm
      _ ≤ c * ‖(y x - y₀, x - x₀)‖ := hx
      _ ≤ c * (|y x - y₀| + ‖x - x₀‖) := mul_le_mul_of_nonneg_left hn hc.le
      _ = c * ‖|y x - y₀| + ‖x - x₀‖‖ := by rw [hnn]
  have h_bigO : (fun x ↦ |y x - y₀| + ‖x - x₀‖) =O[𝓝[s] x₀] fun x ↦ x - x₀ := by
    have hbd := Asymptotics.isLittleO_iff.mp h_lo_norm (by linarith : 0 < |a| / 2)
    refine Asymptotics.isBigO_iff.mpr ⟨((‖Lx‖ + |a| / 2) / (|a| / 2)) + 1, ?_⟩
    filter_upwards [hbd] with x hx
    have hLx : ‖Lx (x - x₀)‖ ≤ ‖Lx‖ * ‖x - x₀‖ := Lx.le_opNorm _
    have hnn : ‖|y x - y₀| + ‖x - x₀‖‖ = |y x - y₀| + ‖x - x₀‖ :=
      Real.norm_of_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _))
    rw [hnn, Real.norm_eq_abs] at hx
    have htri : |a| * |y x - y₀| ≤ |a * (y x - y₀) + Lx (x - x₀)| + ‖Lx (x - x₀)‖ := by
      calc |a| * |y x - y₀| = |a * (y x - y₀)| := (abs_mul a (y x - y₀)).symm
        _ = ‖a * (y x - y₀)‖ := (Real.norm_eq_abs _).symm
        _ = ‖(a * (y x - y₀) + Lx (x - x₀)) - Lx (x - x₀)‖ := by ring_nf
        _ ≤ ‖a * (y x - y₀) + Lx (x - x₀)‖ + ‖Lx (x - x₀)‖ := norm_sub_le _ _
        _ = |a * (y x - y₀) + Lx (x - x₀)| + ‖Lx (x - x₀)‖ := by rw [Real.norm_eq_abs]
    have hy_le : (|a| / 2) * |y x - y₀| ≤ (‖Lx‖ + |a| / 2) * ‖x - x₀‖ := by linarith
    have hy_div : |y x - y₀| ≤ ((‖Lx‖ + |a| / 2) / (|a| / 2)) * ‖x - x₀‖ := by
      rw [← le_div_iff₀' (by positivity : 0 < |a| / 2)] at hy_le
      calc |y x - y₀| ≤ (‖Lx‖ + |a| / 2) * ‖x - x₀‖ / (|a| / 2) := hy_le
        _ = ((‖Lx‖ + |a| / 2) / (|a| / 2)) * ‖x - x₀‖ := by ring
    rw [hnn]
    linarith [norm_nonneg (x - x₀)]
  have h_lo_x := h_lo_norm.trans_isBigO h_bigO
  rw [hasFDerivWithinAt_iff_isLittleO]
  rw [Asymptotics.isLittleO_iff] at h_lo_x ⊢
  intro c hc
  filter_upwards [h_lo_x (mul_pos hc ha_pos)] with x hx
  have hcalc : y x - y x₀ - (-(1 / a) • Lx) (x - x₀) =
      (1 / a) * (a * (y x - y₀) + Lx (x - x₀)) := by
    rw [hy0, smul_apply, smul_eq_mul]
    field_simp [ha]; ring
  rw [hcalc, norm_mul, Real.norm_eq_abs, abs_div, abs_one]
  calc (1 / |a|) * ‖a * (y x - y₀) + Lx (x - x₀)‖
      ≤ (1 / |a|) * (c * |a| * ‖x - x₀‖) := mul_le_mul_of_nonneg_left hx (by positivity)
    _ = c * ‖x - x₀‖ := by field_simp [ha_pos.ne']

end Papers.arxiv_2501_04212
