module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilian Scott, Dáire O'Kane, Andraž
   Jelinčič, James Foster, "Underdamped Langevin MCMC with third order convergence",
   arXiv:2508.16485 (v1), https://arxiv.org/abs/2508.16485. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16485.LocalError
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.ConditionalExpectation

/-!
# Third-Order Local Error Components: Conditional Zeroing, Position, and Centering Split

This module provides reusable conditional-expectation commutation and interval-integral zeroing
lemmas, order-3 Brownian differential bounds, the order-3 local position error bounds, and the
velocity centering residual decomposition needed for `LocalHigherError.lean`.

## Main declarations

* `Papers.«arxiv-2508.16485».condExp_comp_clm`: commutation of continuous linear maps with
  conditional expectation.
* `Papers.«arxiv-2508.16485».condExp_intervalIntegral_eq_zero`: conditional expectation zeroing
  for path-continuous `L_2` processes with zero `m₀`-conditional expectation.
* `Papers.«arxiv-2508.16485».filtered_pos_three`: filtered order-3 local position strong,
  conditional weak, and weak bounds.
* `Papers.«arxiv-2508.16485».filtered_vel_T3_res_three`: centering split `T₃ = T₃_ctr + T₃_res`
  and `O(d^{1.5} h^4)` bound for `T₃_res`.

## Source correspondence

* Supports `thm:local_error_bounds`, `thm:local_error_bounds_app`, and
  `thm:conditional_local_error_bounds_app` (lines 473–478, 1832–1928) in `arXiv:2508.16485v1`.

## Formalization notes

* Records the centering decomposition `v_{r_2} = v_{t_0} + (v_{r_2} - v_{t_0})` for lines 1860 &
  1923 and the repaired `γ^2 + u M_1` / `γ^2 + 2 u M_1` constants for lines 1879–1892.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_16485

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators Topology

/-! ### Conditional Expectation Helpers and Order-3 Brownian Bounds -/

section OrderThreeComponents

/-- Continuous linear maps commute with conditional expectation on `L¹` functions. -/
theorem condExp_comp_clm {Ω E F : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ mΩ)
    (L : E →L[ℝ] F) {X : Ω → E} (hX : Integrable X P) :
    P[fun ω ↦ L (X ω) | m] =ᵐ[P] fun ω ↦ L (P[X | m] ω) := by
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm (L.integrable_comp hX)
    (fun s _ _ ↦ (L.integrable_comp integrable_condExp).integrableOn) ?_ ?_
  · intro s (hs : @MeasurableSet Ω m s) _
    rw [L.integral_comp_comm integrable_condExp.integrableOn,
      L.integral_comp_comm hX.integrableOn, setIntegral_condExp hm hX hs]
  · exact (L.continuous.comp_stronglyMeasurable stronglyMeasurable_condExp).aestronglyMeasurable

/-- Conditional expectation commutes past an interval integral for path-continuous `L_2` processes
whose conditional expectation given `m₀ ≤ mΩ` vanishes pointwise on `[a, b]`. -/
theorem condExp_intervalIntegral_eq_zero {Ω E : Type*} (m₀ : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm₀ : m₀ ≤ mΩ) {a b : ℝ} (hab : a ≤ b)
    {F : ℝ → Ω → E}
    (hF_c : ∀ ω, ContinuousOn (fun r ↦ F r ω) (Icc a b))
    (hF_m : ∀ r ∈ Icc a b, Measurable (F r))
    (hF_mem : ∀ r ∈ Icc a b, MemLp (F r) 2 P)
    {C : ℝ} (hC : ∀ r ∈ Icc a b, lpNorm (F r) 2 P ≤ C)
    (hF_ce : ∀ r ∈ Icc a b, P[F r | m₀] =ᵐ[P] 0) :
    P[fun ω ↦ ∫ r in a..b, F r ω | m₀] =ᵐ[P] 0 := by
  have hC_int : IntegrableOn (fun _ : ℝ ↦ C) (Ioc a b) volume :=
    continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hF_lp := memLp_and_lpNorm_intervalIntegral_le hab one_le_two ENNReal.ofNat_ne_top hF_c hF_m
    hF_mem hC_int hC
  have hF_int : Integrable (fun ω ↦ ∫ r in a..b, F r ω) P := hF_lp.1.integrable one_le_two
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm₀ hF_int
    (fun s _ _ ↦ integrableOn_zero) ?_ ?_
  · intro s (hs : @MeasurableSet Ω m₀ s) _
    simp only [Pi.zero_apply, setIntegral_const, smul_zero]
    rw [← integral_indicator (hm₀ s hs)]
    have hswap : (fun ω ↦ s.indicator (fun ω ↦ ∫ r in a..b, F r ω) ω) =
        fun ω ↦ ∫ r in a..b, s.indicator (F r) ω := by
      funext ω
      by_cases hω : ω ∈ s <;> simp [hω]
    rw [hswap]
    have hs_c : ∀ ω, ContinuousOn (fun r ↦ s.indicator (F r) ω) (Icc a b) := fun ω ↦ by
      by_cases hω : ω ∈ s
      · simpa [hω] using hF_c ω
      · simpa [hω] using continuousOn_const
    have hs_m : ∀ r ∈ Icc a b, Measurable (fun ω ↦ s.indicator (F r) ω) := fun r hr ↦
      (hF_m r hr).indicator (hm₀ s hs)
    have hs_mem : ∀ r ∈ Icc a b, MemLp (fun ω ↦ s.indicator (F r) ω) 2 P := fun r hr ↦
      (hF_mem r hr).indicator (hm₀ s hs).nullMeasurableSet
    have hs_bd : ∀ r ∈ Icc a b, lpNorm (fun ω ↦ s.indicator (F r) ω) 2 P ≤ max C 0 := fun r hr ↦
      (lpNorm_mono_real (hF_mem r hr).norm fun ω ↦ by
        by_cases hω : ω ∈ s <;> simp [hω]).trans
          (((lpNorm_norm (hF_mem r hr).aestronglyMeasurable 2).le.trans (hC r hr)).trans
            (le_max_left C 0))
    rw [integral_intervalIntegral_swap_L2 hab hs_c hs_m hs_mem hs_bd]
    have hr0 : ∀ r ∈ uIcc a b, ∫ ω, s.indicator (F r) ω ∂P = 0 := fun r hr ↦ by
      rw [uIcc_of_le hab] at hr
      rw [integral_indicator (hm₀ s hs), ← setIntegral_condExp hm₀
        ((hF_mem r hr).integrable one_le_two) hs]
      rw [setIntegral_congr_ae (hm₀ s hs) ((hF_ce r hr).mono fun _ h _ ↦ h)]
      simp only [Pi.zero_apply, setIntegral_const, smul_zero]
    rw [intervalIntegral.integral_congr hr0, intervalIntegral.integral_zero]
  · exact stronglyMeasurable_zero.aestronglyMeasurable

/-- Algebraic identity `h ^ 3 * √h = h ^ (3.5 : ℝ)` for `0 ≤ h`. -/
theorem rpow_three_halves_real {h : ℝ} (hh : 0 ≤ h) :
    h ^ 3 * Real.sqrt h = h ^ (3.5 : ℝ) := by
  rcases eq_or_lt_of_le hh with rfl | hp
  · norm_num
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add hp]
    norm_num

/-- The post-`t₀` Brownian increment comap `σ`-algebra is dominated by `mΩ`. -/
theorem measurable_shift_bmInc_all {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (W : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (hW : IsStandardBrownianVec W P)
    (t₀ : ℝ≥0) :
    MeasurableSpace.comap (fun ω (s : ℝ≥0) ↦ W (t₀ + s : ℝ) ω - W t₀ ω) inferInstance ≤ mΩ :=
  (@measurable_pi_iff Ω ℝ≥0 (fun _ ↦ EuclideanSpace ℝ (Fin d)) mΩ (fun _ ↦ inferInstance)
    (fun ω (s : ℝ≥0) ↦ W (t₀ + s : ℝ) ω - W t₀ ω)).mpr
      (fun _ ↦ (hW.measurable_eval _).sub (hW.measurable_eval _))
    |>.comap_le

/-- Ambient measurability of `W r - W t₀` for `t₀ ≤ r`. -/
theorem measurable_bmInc {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P) (t₀ : ℝ≥0)
    {r : ℝ} (hr : (t₀ : ℝ) ≤ r) : Measurable (fun ω ↦ W r ω - W t₀ ω) :=
  (measurable_shift_bmInc W t₀ hr).mono (measurable_shift_bmInc_all W hW t₀) le_rfl

/-- `L_4` membership and bound for `W r - W t₀`. -/
theorem memLp_bmInc_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P) (t₀ : ℝ≥0)
    {r : ℝ} (hr : (t₀ : ℝ) ≤ r) :
    MemLp (fun ω ↦ W r ω - W t₀ ω) 4 P ∧
      lpNorm (fun ω ↦ W r ω - W t₀ ω) 4 P ≤
        (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt d * Real.sqrt (r - t₀) := by
  rcases eq_or_lt_of_le hr with rfl | hlt
  · simp only [sub_self]
    exact ⟨MemLp.zero, by simp⟩
  · have hm : (fun ω ↦ W r ω - W t₀ ω) = bmW W t₀ r := funext fun ω ↦ (bmW_eq W t₀ r ω).symm
    rw [hm]
    have h4 := lpNorm_bmW_le hW t₀ hlt (p := 2) (by omega)
    norm_num [show Nat.doubleFactorial (2 * 2 - 1) = 3 by decide] at h4
    exact ⟨memLp_bmW hW t₀ hlt 4, h4.trans_eq (by ring)⟩

/-- Zero expectation `∫ (W r - W t₀) = 0` for `t₀ ≤ r`. -/
theorem integral_bmInc_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P) (t₀ : ℝ≥0)
    {r : ℝ} (hr : (t₀ : ℝ) ≤ r) : ∫ ω, (W r ω - W t₀ ω) ∂P = 0 := by
  rcases eq_or_lt_of_le hr with rfl | hlt
  · simp
  · have hm : (fun ω ↦ W r ω - W t₀ ω) = bmW W t₀ r := funext fun ω ↦ (bmW_eq W t₀ r ω).symm
    have h0 : bmW W (t₀ : ℝ) r = bmVec 0 W (t₀ : ℝ) r :=
      funext fun ω ↦ (bmVec_zero W t₀ r ω).symm
    rw [hm, h0]
    exact integral_bmVec_eq_zero hW t₀ hlt 0

/-- Order-3 Brownian difference `Δ₃ = h^3 ((1/60) H - M)` in `L_2` bounded by `√d * h^{3.5}`. -/
theorem lpNorm_order3_bmDiff_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) :
    let h := t₁ - t₀
    let Δ₃ := fun ω ↦ h ^ 3 • ((1 / 60 : ℝ) • bmH W (t₀ : ℝ) t₁ ω - bmM W (t₀ : ℝ) t₁ ω)
    MemLp Δ₃ 2 P ∧ lpNorm Δ₃ 2 P ≤ Real.sqrt d * h ^ (3.5 : ℝ) := by
  intro h Δ₃
  have hh0 : 0 < h := sub_pos.mpr hlt
  have hH_mem := memLp_bmH hW t₀ hlt 2
  have hM_mem := memLp_bmM hW t₀ hlt 2
  have hH_bd := lpNorm_bmH_le hW t₀ hlt (p := 1) le_rfl
  have hM_bd := lpNorm_bmM_le hW t₀ hlt (p := 1) le_rfl
  norm_num [Nat.doubleFactorial] at hH_bd hM_bd
  have h1 := lpNorm_memLp_smul (1 / 60 : ℝ) hH_mem hH_bd
  have h2 := lpNorm_memLp_sub one_le_two h1.1 hM_mem h1.2 hM_bd
  have h3 := lpNorm_memLp_smul (h ^ 3) h2.1 h2.2
  refine ⟨h3.1, h3.2.trans ?_⟩
  rw [abs_of_pos (pow_pos hh0 3), abs_of_pos (by positivity : (0 : ℝ) < 1 / 60)]
  have hs12 : Real.sqrt (1 / 12 * d * h) ≤ (1 / 3 : ℝ) * (Real.sqrt d * Real.sqrt h) := by
    rw [mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_mul (Nat.cast_nonneg d)]
    have hsq : Real.sqrt (1 / 12) ≤ 1 / 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    exact mul_le_mul_of_nonneg_right hsq (by positivity)
  have hs100 : Real.sqrt (1 / 100800 * d * h) ≤ (1 / 300 : ℝ) * (Real.sqrt d * Real.sqrt h) := by
    rw [mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_mul (Nat.cast_nonneg d)]
    have hsq : Real.sqrt (1 / 100800) ≤ 1 / 300 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    exact mul_le_mul_of_nonneg_right hsq (by positivity)
  have hsum : (1 / 60 : ℝ) * Real.sqrt (1 / 12 * d * h) + Real.sqrt (1 / 100800 * d * h) ≤
      Real.sqrt d * Real.sqrt h := by
    have h1' : (1 / 60 : ℝ) * Real.sqrt (1 / 12 * d * h) ≤
        (1 / 180 : ℝ) * (Real.sqrt d * Real.sqrt h) := by
      calc (1 / 60 : ℝ) * Real.sqrt (1 / 12 * d * h)
          ≤ (1 / 60 : ℝ) * ((1 / 3 : ℝ) * (Real.sqrt d * Real.sqrt h)) := by gcongr
        _ = (1 / 180 : ℝ) * (Real.sqrt d * Real.sqrt h) := by ring
    nlinarith [show 0 ≤ Real.sqrt d * Real.sqrt h by positivity]
  have hr12 : (√12)⁻¹ * Real.sqrt d * Real.sqrt (t₁ - t₀) = Real.sqrt (1 / 12 * d * h) := by
    rw [one_div, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_inv]
  have hr100 :
      (√100800)⁻¹ * Real.sqrt d * Real.sqrt (t₁ - t₀) = Real.sqrt (1 / 100800 * d * h) := by
    rw [one_div, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_inv]
  rw [hr12, hr100]
  calc h ^ 3 * ((1 / 60 : ℝ) * Real.sqrt (1 / 12 * d * h) + Real.sqrt (1 / 100800 * d * h))
      ≤ h ^ 3 * (Real.sqrt d * Real.sqrt h) := mul_le_mul_of_nonneg_left hsum (pow_nonneg hh0.le 3)
    _ = Real.sqrt d * (h ^ 3 * Real.sqrt h) := by ring
    _ = Real.sqrt d * h ^ (3.5 : ℝ) := by rw [rpow_three_halves_real hh0.le]

/-- Order-3 QUICSORT stage noise `L₃` in `L_4` bounded by `3^{1/4} √d h^{3.5}`. -/
theorem lpNorm_order3_Lv_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) :
    let h := t₁ - t₀
    let Lv := fun ω ↦
      ((1 / 8 : ℝ) * h ^ 3) • bmW W (t₀ : ℝ) t₁ ω +
        ((1 / 3 : ℝ) * h ^ 3) • bmH W (t₀ : ℝ) t₁ ω +
        ((1 / 2 : ℝ) * h ^ 3) • bmK W (t₀ : ℝ) t₁ ω
    MemLp Lv 4 P ∧ lpNorm Lv 4 P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt d * h ^ (3.5 : ℝ) := by
  intro h Lv
  have hh0 : 0 < h := sub_pos.mpr hlt
  have hW_mem := memLp_bmW hW t₀ hlt 4
  have hH_mem := memLp_bmH hW t₀ hlt 4
  have hK_mem := memLp_bmK hW t₀ hlt 4
  have hW_bd := lpNorm_bmW_le hW t₀ hlt (p := 2) (by omega)
  have hH_bd := lpNorm_bmH_le hW t₀ hlt (p := 2) (by omega)
  have hK_bd := lpNorm_bmK_le hW t₀ hlt (p := 2) (by omega)
  norm_num [show Nat.doubleFactorial (2 * 2 - 1) = 3 by decide] at hW_bd hH_bd hK_bd
  have t1 := lpNorm_memLp_smul ((1 / 8 : ℝ) * h ^ 3) hW_mem hW_bd
  have t2 := lpNorm_memLp_smul ((1 / 3 : ℝ) * h ^ 3) hH_mem hH_bd
  have t3 := lpNorm_memLp_smul ((1 / 2 : ℝ) * h ^ 3) hK_mem hK_bd
  have h12 := lpNorm_memLp_add (by norm_num : (1 : ℝ≥0∞) ≤ 4) t1.1 t2.1 t1.2 t2.2
  have hcomb := lpNorm_memLp_add (by norm_num : (1 : ℝ≥0∞) ≤ 4) h12.1 t3.1 h12.2 t3.2
  refine ⟨hcomb.1, hcomb.2.trans ?_⟩
  rw [abs_of_pos (by positivity : 0 < (1 / 8 : ℝ) * h ^ 3),
    abs_of_pos (by positivity : 0 < (1 / 3 : ℝ) * h ^ 3),
    abs_of_pos (by positivity : 0 < (1 / 2 : ℝ) * h ^ 3)]
  have hr1 : Real.sqrt d * Real.sqrt (t₁ - t₀) = Real.sqrt (d * h) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg d)]
  have hr12 : (√12)⁻¹ * Real.sqrt d * Real.sqrt (t₁ - t₀) = Real.sqrt (1 / 12 * d * h) := by
    rw [one_div, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_inv]
  have hr720 : (√720)⁻¹ * Real.sqrt d * Real.sqrt (t₁ - t₀) = Real.sqrt (1 / 720 * d * h) := by
    rw [one_div, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_inv]
  rw [hr1, hr12, hr720]
  have hs1 : Real.sqrt (d * h) = Real.sqrt d * Real.sqrt h := Real.sqrt_mul (Nat.cast_nonneg d) h
  have hs12 : Real.sqrt (1 / 12 * d * h) ≤ (1 / 3 : ℝ) * (Real.sqrt d * Real.sqrt h) := by
    rw [mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_mul (Nat.cast_nonneg d)]
    have hsq : Real.sqrt (1 / 12) ≤ 1 / 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    exact mul_le_mul_of_nonneg_right hsq (by positivity)
  have hs720 : Real.sqrt (1 / 720 * d * h) ≤ (1 / 25 : ℝ) * (Real.sqrt d * Real.sqrt h) := by
    rw [mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_mul (Nat.cast_nonneg d)]
    have hsq : Real.sqrt (1 / 720) ≤ 1 / 25 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    exact mul_le_mul_of_nonneg_right hsq (by positivity)
  have hsum : (1 / 8 : ℝ) * ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (d * h)) +
      (1 / 3 : ℝ) * ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (1 / 12 * d * h)) +
      (1 / 2 : ℝ) * ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (1 / 720 * d * h)) ≤
      (3 : ℝ) ^ (1 / 4 : ℝ) * (Real.sqrt d * Real.sqrt h) := by
    rw [hs1]
    have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ (1 / 4 : ℝ) := by positivity
    have hd : 0 ≤ Real.sqrt d * Real.sqrt h := by positivity
    nlinarith [mul_nonneg h3 hd]
  calc (1 / 8 : ℝ) * h ^ 3 * ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (d * h)) +
        (1 / 3 : ℝ) * h ^ 3 * ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (1 / 12 * d * h)) +
        (1 / 2 : ℝ) * h ^ 3 * ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (1 / 720 * d * h))
      = h ^ 3 * ((1 / 8 : ℝ) * ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (d * h)) +
          (1 / 3 : ℝ) * ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (1 / 12 * d * h)) +
          (1 / 2 : ℝ) * ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (1 / 720 * d * h))) := by ring
    _ ≤ h ^ 3 * ((3 : ℝ) ^ (1 / 4 : ℝ) * (Real.sqrt d * Real.sqrt h)) :=
        mul_le_mul_of_nonneg_left hsum (pow_nonneg hh0.le 3)
    _ = (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt d * (h ^ 3 * Real.sqrt h) := by ring
    _ = (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt d * h ^ (3.5 : ℝ) := by
        rw [rpow_three_halves_real hh0.le]

/-- Zero conditional expectation of `a • (γ² Δ₃ - c u ∇²f(x_{t₀}) Δ₃)` given `ℱ t₀`. -/
theorem condExp_order3_hessDiff_eq_zero {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ M₂ : ℝ}
    (_ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f) (ha3 : HasPotentialA3 M₂ f)
    {γ u : ℝ} {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hW : IsFilteredStandardBrownianVec ℱ W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} (hx₀ : Measurable[ℱ 0] x₀) (hv₀ : Measurable[ℱ 0] v₀)
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (a c : ℝ) :
    let h := t₁ - t₀
    let x := uldPos f γ u W x₀ v₀
    let Δ₃ := fun ω ↦ h ^ 3 • ((1 / 60 : ℝ) • bmH W (t₀ : ℝ) t₁ ω - bmM W (t₀ : ℝ) t₁ ω)
    P[fun ω ↦ a • (γ ^ 2 • Δ₃ ω - (c * u) • hessian f (x t₀ ω) (Δ₃ ω)) | ℱ t₀] =ᵐ[P] 0 := by
  intro h x Δ₃
  have hm₁ := measurable_shift_bmInc_all W hW.toIsStandardBrownianVec t₀
  let L : Ω → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := fun ω ↦
    a • (γ ^ 2 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
      (c * u) • hessian f (x t₀ ω))
  have hx_f : Measurable[ℱ t₀] (x t₀) := by
    have hfl := measurable_uldFlow_filtration ℱ ha2 γ u hW.continuous_path hW.adapted hx₀ hv₀ t₀
    have heq : (x t₀ : Ω → EuclideanSpace ℝ (Fin d)) =
        phaseFst d ∘ uldFlow f γ u W x₀ v₀ t₀ :=
      funext fun ω ↦ uldPos_def f γ u W x₀ v₀ t₀ ω
    rw [heq]
    exact (phaseFst d).continuous.measurable.comp hfl
  have hL_meas : ∀ e, Measurable[ℱ t₀] (fun ω ↦ L ω e) := fun e ↦ by
    have hh : Measurable[ℱ t₀] (fun ω ↦ hessian f (x t₀ ω) e) :=
      ((ha3.continuous_hessian.clm_apply continuous_const).measurable).comp hx_f
    exact ((measurable_const.sub (hh.const_smul (c * u))).const_smul a)
  have hL_mem : ∀ e, MemLp (fun ω ↦ L ω e) 2 P := fun e ↦ by
    have hmeas : AEStronglyMeasurable (fun ω ↦ L ω e) P :=
      ((hL_meas e).mono (ℱ.le t₀) le_rfl).aestronglyMeasurable
    refine (memLp_const (|a| * ((γ ^ 2 + |c * u| * M₁) * ‖e‖))).mono' hmeas (.of_forall fun ω ↦ ?_)
    dsimp only [L]
    rw [smul_apply, sub_apply, smul_apply, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
      Real.norm_eq_abs]
    have hsub := norm_sub_le (γ ^ 2 • e) ((c * u) • hessian f (x t₀ ω) e)
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg γ), norm_smul, Real.norm_eq_abs] at hsub
    have hhe := (ContinuousLinearMap.le_opNorm (hessian f (x t₀ ω)) e).trans
      (mul_le_mul_of_nonneg_right (ha2.norm_hessian_le _) (norm_nonneg e))
    have h2 : γ ^ 2 * ‖e‖ + |c * u| * ‖hessian f (x t₀ ω) e‖ ≤
        (γ ^ 2 + |c * u| * M₁) * ‖e‖ := by
      have : |c * u| * ‖hessian f (x t₀ ω) e‖ ≤ |c * u| * (M₁ * ‖e‖) :=
        mul_le_mul_of_nonneg_left hhe (abs_nonneg _)
      linarith
    exact mul_le_mul_of_nonneg_left (hsub.trans h2) (abs_nonneg a)
  have hΔ_meas : Measurable[MeasurableSpace.comap
      (fun ω (s : ℝ≥0) ↦ W (t₀ + s : ℝ) ω - W t₀ ω) inferInstance] Δ₃ := by
    have hmH : Measurable[MeasurableSpace.comap
        (fun ω (s : ℝ≥0) ↦ W (t₀ + s : ℝ) ω - W t₀ ω) inferInstance] (bmH W (t₀ : ℝ) t₁) := by
      have hb : bmH W (t₀ : ℝ) t₁ = bmVec 1 W (t₀ : ℝ) t₁ :=
        funext fun ω ↦ (bmVec_one W t₀ t₁ ω).symm
      rw [hb]
      exact measurable_shift_bmVec hW.toIsStandardBrownianVec t₀ hlt 1
    have hmM : Measurable[MeasurableSpace.comap
        (fun ω (s : ℝ≥0) ↦ W (t₀ + s : ℝ) ω - W t₀ ω) inferInstance] (bmM W (t₀ : ℝ) t₁) := by
      have hb : bmM W (t₀ : ℝ) t₁ = bmVec 3 W (t₀ : ℝ) t₁ :=
        funext fun ω ↦ (bmVec_three W t₀ t₁ ω).symm
      rw [hb]
      exact measurable_shift_bmVec hW.toIsStandardBrownianVec t₀ hlt 3
    exact ((hmH.const_smul (1 / 60 : ℝ)).sub hmM).const_smul (h ^ 3)
  have hΔ_mem : MemLp Δ₃ 2 P := (lpNorm_order3_bmDiff_le hW.toIsStandardBrownianVec t₀ hlt).1
  have hΔ_int0 : ∫ ω, Δ₃ ω ∂P = 0 := by
    have hH_int : Integrable (fun ω ↦ (1 / 60 : ℝ) • bmH W (t₀ : ℝ) t₁ ω) P :=
      ((memLp_bmH hW.toIsStandardBrownianVec t₀ hlt 2).integrable one_le_two).smul (1 / 60 : ℝ)
    have hM_int := (memLp_bmM hW.toIsStandardBrownianVec t₀ hlt 2).integrable one_le_two
    have hbm1 : bmH W (t₀ : ℝ) t₁ = bmVec 1 W (t₀ : ℝ) t₁ :=
      funext fun ω ↦ (bmVec_one W t₀ t₁ ω).symm
    have hbm3 : bmM W (t₀ : ℝ) t₁ = bmVec 3 W (t₀ : ℝ) t₁ :=
      funext fun ω ↦ (bmVec_three W t₀ t₁ ω).symm
    dsimp only [Δ₃]
    rw [integral_smul, integral_sub hH_int hM_int, integral_smul, hbm1, hbm3,
      integral_bmVec_eq_zero hW.toIsStandardBrownianVec t₀ hlt 1,
      integral_bmVec_eq_zero hW.toIsStandardBrownianVec t₀ hlt 3]
    simp
  have hce := condExp_clm_indep_eq_zero hm₁ (ℱ.le t₀) hL_meas hL_mem hΔ_meas hΔ_mem
    (hW.indep_shift t₀) hΔ_int0
  have heq : (fun ω ↦ a • (γ ^ 2 • Δ₃ ω - (c * u) • hessian f (x t₀ ω) (Δ₃ ω))) =
      fun ω ↦ L ω (Δ₃ ω) := by
    funext ω; simp [L]
  rwa [heq]

/-- Zero conditional expectation of `∇³f(x_{t₀})(v_{t₀}, Z)` when `Z` is post-`t₀` measurable,
in `L_2(P)`, and centered (`∫ Z = 0`). -/
theorem condExp_thirdDeriv_indep_eq_zero {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ M₂ M₃ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    (ha3 : HasPotentialA3 M₂ f) (ha4 : HasPotentialA4 M₃ f)
    {γ u : ℝ} (hγ : 0 ≤ γ) (hu : 0 < u) {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hW : IsFilteredStandardBrownianVec ℱ W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} (hx₀ : Measurable[ℱ 0] x₀) (hv₀ : Measurable[ℱ 0] v₀)
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (t₀ : ℝ≥0) {Z : Ω → EuclideanSpace ℝ (Fin d)}
    (hZ_meas : Measurable[MeasurableSpace.comap
      (fun ω (s : ℝ≥0) ↦ W (t₀ + s : ℝ) ω - W t₀ ω) inferInstance] Z)
    (hZ_mem : MemLp Z 2 P) (hZ_int0 : ∫ ω, Z ω ∂P = 0) :
    P[fun ω ↦ thirdDeriv f (uldPos f γ u W x₀ v₀ t₀ ω)
      (uldVel f γ u W x₀ v₀ t₀ ω) (Z ω) | ℱ t₀] =ᵐ[P] 0 := by
  have hm₁ := measurable_shift_bmInc_all W hW.toIsStandardBrownianVec t₀
  let x := uldPos f γ u W x₀ v₀
  let v := uldVel f γ u W x₀ v₀
  have hfl := measurable_uldFlow_filtration ℱ ha2 γ u hW.continuous_path hW.adapted hx₀ hv₀ t₀
  have hx_f : Measurable[ℱ t₀] (x t₀) := by
    have heq : (x t₀ : Ω → EuclideanSpace ℝ (Fin d)) =
        phaseFst d ∘ uldFlow f γ u W x₀ v₀ t₀ :=
      funext fun ω ↦ uldPos_def f γ u W x₀ v₀ t₀ ω
    rw [heq]
    exact (phaseFst d).continuous.measurable.comp hfl
  have hv_f : Measurable[ℱ t₀] (v t₀) := by
    have heq : (v t₀ : Ω → EuclideanSpace ℝ (Fin d)) =
        phaseSnd d ∘ uldFlow f γ u W x₀ v₀ t₀ :=
      funext fun ω ↦ uldVel_def f γ u W x₀ v₀ t₀ ω
    rw [heq]
    exact (phaseSnd d).continuous.measurable.comp hfl
  let L : Ω → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ thirdDeriv f (x t₀ ω) (v t₀ ω)
  have hL_meas : ∀ e, Measurable[ℱ t₀] (fun ω ↦ L ω e) := fun e ↦ by
    have hc : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        thirdDeriv f p.1 p.2 e) :=
      (((ha4.continuous_thirdDeriv.comp continuous_fst).clm_apply
        continuous_snd).clm_apply continuous_const)
    exact hc.measurable.comp (hx_f.prodMk hv_f)
  have hind := indepFun_init_of_filtered hW hx₀ hv₀
  have hv2_mem : MemLp (v t₀) 2 P :=
    (uld_pos_grad_memLp ha1 ha2 hγ hu hW.toIsStandardBrownianVec hz₀ hind
      t₀.coe_nonneg (p := 1) le_rfl).1
  have hL_mem : ∀ e, MemLp (fun ω ↦ L ω e) 2 P := fun e ↦ by
    have hmeas : AEStronglyMeasurable (fun ω ↦ L ω e) P :=
      ((hL_meas e).mono (ℱ.le t₀) le_rfl).aestronglyMeasurable
    refine (hv2_mem.norm.const_mul (M₂ * ‖e‖)).mono' hmeas (.of_forall fun ω ↦ ?_)
    exact (ha3.norm_thirdDeriv_apply_le (x t₀ ω) (v t₀ ω) e).trans_eq (by ring)
  exact condExp_clm_indep_eq_zero hm₁ (ℱ.le t₀) hL_meas hL_mem hZ_meas hZ_mem
    (hW.indep_shift t₀) hZ_int0

end OrderThreeComponents

/-! ### Order-3 Filtered Position Bounds and Centering Split -/

section OrderThreePositionAndCentering

/-- Filtered order-3 local position strong, conditional weak, and weak error bounds. -/
theorem filtered_pos_three {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ M₂ M₃ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    (ha3 : HasPotentialA3 M₂ f) (ha4 : HasPotentialA4 M₃ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsFilteredStandardBrownianVec ℱ W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} (hx₀ : Measurable[ℱ 0] x₀) (hv₀ : Measurable[ℱ 0] v₀)
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (hh1 : t₁ - t₀ ≤ 1) :
    let h := t₁ - t₀
    let Xh := fun ω ↦ (quicsortNext f γ u h (uldPos f γ u W x₀ v₀ t₀ ω)
      (uldVel f γ u W x₀ v₀ t₀ ω) (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)).1
    (MemLp (fun ω ↦ Xh ω - uldPos f γ u W x₀ v₀ t₁ ω) 2 P ∧
      lpNorm (fun ω ↦ Xh ω - uldPos f γ u W x₀ v₀ t₁ ω) 2 P ≤
        localStrongCX3 γ u M₁ M₂ * d * h ^ (3.5 : ℝ)) ∧
    (MemLp P[fun ω ↦ Xh ω - uldPos f γ u W x₀ v₀ t₁ ω | ℱ t₀] 2 P ∧
      lpNorm P[fun ω ↦ Xh ω - uldPos f γ u W x₀ v₀ t₁ ω | ℱ t₀] 2 P ≤
        localWeakCX3 γ u M₁ M₂ * d * h ^ 4) ∧
    ‖∫ ω, (Xh ω - uldPos f γ u W x₀ v₀ t₁ ω) ∂P‖ ≤ localWeakCX3 γ u M₁ M₂ * d * h ^ 4 := by
  intro h Xh
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hW' := hW.toIsStandardBrownianVec
  have hind := indepFun_init_of_filtered hW hx₀ hv₀
  have hh0 : 0 < h := sub_pos.mpr hlt
  have hσ : 0 ≤ uldSigma γ u := uldSigma_nonneg
  have hM1 : 0 ≤ M₁ := ha2.nonneg
  have ht₀0 : (0 : ℝ) ≤ (t₀ : ℝ) := t₀.coe_nonneg
  have hx₀_g : Measurable x₀ := hx₀.mono (ℱ.le 0) le_rfl
  have hv₀_g : Measurable v₀ := hv₀.mono (ℱ.le 0) le_rfl
  let x := uldPos f γ u W x₀ v₀
  let v := uldVel f γ u W x₀ v₀
  let Δ₃ : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    h ^ 3 • ((1 / 60 : ℝ) • bmH W (t₀ : ℝ) t₁ ω - bmM W (t₀ : ℝ) t₁ ω)
  have hΔ₃_p := lpNorm_order3_bmDiff_le hW' t₀ hlt
  have hx0_m : Measurable (x (t₀ : ℝ)) :=
    measurable_uldPos ha2 γ u hW'.continuous_path (fun s ↦ hW'.measurable_eval s) hx₀_g hv₀_g ht₀0
  have hΔ₃_m : Measurable Δ₃ :=
    (((measurable_bmH hW' t₀ hlt).const_smul (1 / 60 : ℝ)).sub
      (measurable_bmM hW' t₀ hlt)).const_smul (h ^ 3)
  have hHΔ₃_m : Measurable (fun ω ↦ hessian f (x (t₀ : ℝ) ω) (Δ₃ ω)) :=
    meas_hessian_apply ha3.continuous_hessian hx0_m hΔ₃_m
  obtain ⟨hqX, _⟩ :=
    quicsort_remainder_strong_bounds_three ha1 ha2 ha3 ha4 hγ hu hW' hz₀ hind ht₀0 hlt hh1
  obtain ⟨huX, _⟩ :=
    uld_remainder_strong_bounds_three ha1 ha2 ha3 ha4 hγ hu hW' hz₀ hind ht₀0 hlt.le
  let R_X := fun ω ↦ quicsortRemX3 f γ u h (x (t₀ : ℝ) ω) (v (t₀ : ℝ) ω)
      (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω) -
    uldRemX3 f γ u (t₀ : ℝ) t₁ (fun r ↦ x r ω) (fun r ↦ v r ω)
  have hRX_p : MemLp R_X 2 P ∧ lpNorm R_X 2 P ≤ localWeakCX3 γ u M₁ M₂ * d * h ^ 4 := by
    have hsub := lpNorm_memLp_sub one_le_two hqX.1 huX.1 hqX.2 huX.2
    exact ⟨hsub.1, hsub.2.trans_eq (by rw [localWeakCX3_def]; ring)⟩
  let S_X := fun ω ↦ uldSigma γ u • (γ ^ 2 • Δ₃ ω - u • hessian f (x (t₀ : ℝ) ω) (Δ₃ ω))
  have hSX_p : MemLp S_X 2 P ∧
      lpNorm S_X 2 P ≤ uldSigma γ u * (γ ^ 2 + u * M₁) * d * h ^ (3.5 : ℝ) := by
    have hg := gamma_sq_sub_hessian_memLp ha1 ha2 ha3 (γ := γ) hu.le zero_le_one (c := 1)
      hHΔ₃_m.aestronglyMeasurable hΔ₃_p.1 hΔ₃_p.2
    rw [one_mul] at hg
    have hs := lpNorm_memLp_smul (uldSigma γ u) hg.1 hg.2
    rw [abs_of_nonneg hσ] at hs
    refine ⟨hs.1, hs.2.trans ?_⟩
    have hsd := sqrt_nat_le_cast d
    have h0 : 0 ≤ uldSigma γ u * (γ ^ 2 + u * M₁) := mul_nonneg hσ (by positivity)
    have h1 : 0 ≤ h ^ (3.5 : ℝ) := Real.rpow_nonneg hh0.le _
    calc uldSigma γ u * ((γ ^ 2 + u * M₁) * (Real.sqrt d * h ^ (3.5 : ℝ)))
        = (uldSigma γ u * (γ ^ 2 + u * M₁)) * Real.sqrt d * h ^ (3.5 : ℝ) := by ring
      _ ≤ (uldSigma γ u * (γ ^ 2 + u * M₁)) * d * h ^ (3.5 : ℝ) := by gcongr
      _ = uldSigma γ u * (γ ^ 2 + u * M₁) * d * h ^ (3.5 : ℝ) := by ring
  have hX_eq : (fun ω ↦ Xh ω - x t₁ ω) = fun ω ↦ S_X ω + R_X ω := by
    funext ω
    dsimp only [Xh, x, v, S_X, R_X, Δ₃, h]
    have hq := quicsortXNext_brownian_taylor_three ha3 γ u hW' hlt
      (uldPos f γ u W x₀ v₀ t₀ ω) (uldVel f γ u W x₀ v₀ t₀ ω) ω
    have hu_exp := uldPos_expansion_3 ha2 ha3 ha4 γ u hW'.continuous_path x₀ v₀ ht₀0 hlt.le ω
    have h3 := bm_levy_space_time_three hW' hlt ω
    rw [quicsortNext_fst, hq, hu_exp, h3, ← uldSigma_eq_langevinSigma]
    simp only [map_add, map_sub, map_smul, smul_add, smul_sub, smul_smul]
    module
  have hX_strong : MemLp (fun ω ↦ Xh ω - x t₁ ω) 2 P ∧
      lpNorm (fun ω ↦ Xh ω - x t₁ ω) 2 P ≤ localStrongCX3 γ u M₁ M₂ * d * h ^ (3.5 : ℝ) := by
    have hh35 := h3_half_le_of_le_one hh0.le hh1
    have hc : 0 ≤ localWeakCX3 γ u M₁ M₂ := (localWeakCX3_pos hγ hu hM1 ha3.nonneg).le
    have hRX_35 : lpNorm R_X 2 P ≤ localWeakCX3 γ u M₁ M₂ * d * h ^ (3.5 : ℝ) :=
      hRX_p.2.trans (mul_le_mul_of_nonneg_left hh35 (mul_nonneg hc (Nat.cast_nonneg d)))
    have hadd := lpNorm_memLp_add one_le_two hSX_p.1 hRX_p.1 hSX_p.2 hRX_35
    rw [← hX_eq] at hadd
    exact ⟨hadd.1, hadd.2.trans_eq (by rw [localStrongCX3_def, localWeakCX3_def]; ring)⟩
  have hSX_ce : P[S_X | ℱ t₀] =ᵐ[P] 0 := by
    simpa only [S_X, Δ₃, one_mul, h] using
      condExp_order3_hessDiff_eq_zero ha1 ha2 ha3 hW hx₀ hv₀ t₀ hlt (uldSigma γ u) 1
  have hX_ce_eq : P[fun ω ↦ Xh ω - x t₁ ω | ℱ t₀] =ᵐ[P] P[R_X | ℱ t₀] := by
    rw [hX_eq]
    refine (condExp_add (hSX_p.1.integrable one_le_two) (hRX_p.1.integrable one_le_two)
      (ℱ t₀)).trans ?_
    filter_upwards [hSX_ce] with ω hω
    simp [hω]
  have hX_cweak : MemLp P[fun ω ↦ Xh ω - x t₁ ω | ℱ t₀] 2 P ∧
      lpNorm P[fun ω ↦ Xh ω - x t₁ ω | ℱ t₀] 2 P ≤ localWeakCX3 γ u M₁ M₂ * d * h ^ 4 := by
    have hR := hRX_p.1.condExp one_le_two (m := ℱ t₀)
    have hR_bd := (hRX_p.1.lpNorm_condExp_le_lpNorm one_le_two (m := ℱ t₀)).trans hRX_p.2
    refine ⟨hR.ae_eq hX_ce_eq.symm, ?_⟩
    rwa [show lpNorm P[fun ω ↦ Xh ω - x t₁ ω | ℱ t₀] 2 P = lpNorm P[R_X | ℱ t₀] 2 P by
      simp only [lpNorm, eLpNorm_congr_ae hX_ce_eq]]
  have hX_weak : ‖∫ ω, (Xh ω - x t₁ ω) ∂P‖ ≤ localWeakCX3 γ u M₁ M₂ * d * h ^ 4 := by
    rw [← integral_condExp (ℱ.le t₀)]
    exact (norm_integral_le_lpNorm_two hX_cweak.1).trans hX_cweak.2
  exact ⟨hX_strong, hX_cweak, hX_weak⟩

private lemma filtered_vel_T3_res_step {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ M₂ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    (ha3 : HasPotentialA3 M₂ f) {M₃ : ℝ} (ha4 : HasPotentialA4 M₃ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hx₀_g : Measurable x₀) (hv₀_g : Measurable v₀)
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (hh1 : t₁ - t₀ ≤ 1)
    {r₂ : ℝ} (hr₂ : r₂ ∈ Icc (t₀ : ℝ) t₁) :
    let h := t₁ - t₀
    let x := uldPos f γ u W x₀ v₀
    let v := uldVel f γ u W x₀ v₀
    let F3 : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
      ∫ r₃ in (t₀ : ℝ)..r₂,
        thirdDeriv f (x (t₀ : ℝ) ω) (v r₂ ω - v (t₀ : ℝ) ω) (W r₃ ω - W (t₀ : ℝ) ω)
    MemLp F3 2 P ∧
      lpNorm F3 2 P ≤
        (Real.sqrt 3 * M₂ * (γ * Real.sqrt u + u * Real.sqrt M₁ + uldSigma γ u) * d * h) *
          (r₂ - t₀) := by
  intro h x v F3
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hh0 : 0 < h := sub_pos.mpr hlt
  have ht₀0 : (0 : ℝ) ≤ (t₀ : ℝ) := t₀.coe_nonneg
  have hsub : Icc (t₀ : ℝ) r₂ ⊆ Icc (t₀ : ℝ) t₁ := Icc_subset_Icc_right hr₂.2
  have hw_c : ∀ ω, ContinuousOn (fun r ↦ W r ω - W (t₀ : ℝ) ω) (Icc (t₀ : ℝ) r₂) := fun ω ↦
    ((hW.continuous_path ω).sub continuous_const).continuousOn
  have hx0_m : Measurable (x (t₀ : ℝ)) :=
    measurable_uldPos ha2 γ u hW.continuous_path (fun s ↦ hW.measurable_eval s) hx₀_g hv₀_g ht₀0
  have hv_m : ∀ r ∈ Icc (t₀ : ℝ) t₁, Measurable (v r) := fun r hr ↦
    measurable_uldVel ha2 γ u hW.continuous_path (fun s ↦ hW.measurable_eval s) hx₀_g hv₀_g
      (ht₀0.trans hr.1)
  have hv0_m : Measurable (v (t₀ : ℝ)) := hv_m _ (left_mem_Icc.mpr hlt.le)
  have hv_sub := lpNorm_uldVel_sub_L4_le ha1 ha2 hγ.le hu hW hz₀ hind ht₀0 hr₂.1
    ((sub_le_sub_right hr₂.2 _).trans hh1)
  have h_m : ∀ r₃ ∈ Icc (t₀ : ℝ) r₂, Measurable (fun ω ↦
      thirdDeriv f (x (t₀ : ℝ) ω) (v r₂ ω - v (t₀ : ℝ) ω) (W r₃ ω - W (t₀ : ℝ) ω)) :=
    fun r₃ hr₃ ↦ meas_thirdDeriv_apply ha4.continuous_thirdDeriv hx0_m
      ((hv_m r₂ hr₂).sub hv0_m) (measurable_bmInc hW t₀ hr₃.1)
  have hv_sub_bd : lpNorm (fun ω ↦ v r₂ ω - v (t₀ : ℝ) ω) 4 P ≤
      (3 : ℝ) ^ (1 / 4 : ℝ) * (γ * Real.sqrt u + u * Real.sqrt M₁ + uldSigma γ u) *
        Real.sqrt h * Real.sqrt d :=
    hv_sub.2.trans (by
      have : Real.sqrt (r₂ - t₀) ≤ Real.sqrt h :=
        Real.sqrt_le_sqrt (sub_le_sub_right hr₂.2 _)
      have hσ : 0 ≤ uldSigma γ u := uldSigma_nonneg
      have hnn : 0 ≤ (3 : ℝ) ^ (1 / 4 : ℝ) *
          (γ * Real.sqrt u + u * Real.sqrt M₁ + uldSigma γ u) := by positivity
      gcongr)
  let B₀ : ℝ :=
    Real.sqrt 3 * M₂ * (γ * Real.sqrt u + u * Real.sqrt M₁ + uldSigma γ u) * d * h
  have h_p : ∀ r₃ ∈ Icc (t₀ : ℝ) r₂,
      MemLp (fun ω ↦
        thirdDeriv f (x (t₀ : ℝ) ω) (v r₂ ω - v (t₀ : ℝ) ω) (W r₃ ω - W (t₀ : ℝ) ω)) 2 P ∧
      lpNorm (fun ω ↦
        thirdDeriv f (x (t₀ : ℝ) ω) (v r₂ ω - v (t₀ : ℝ) ω) (W r₃ ω - W (t₀ : ℝ) ω)) 2 P ≤ B₀ :=
    fun r₃ hr₃ ↦ by
      have hσ : 0 ≤ uldSigma γ u := uldSigma_nonneg
      have hM1 : 0 ≤ M₁ := ha2.nonneg
      have hM2 : 0 ≤ M₂ := ha3.nonneg
      have hw4 := memLp_bmInc_four hW t₀ hr₃.1
      have hw_bd : lpNorm (fun ω ↦ W r₃ ω - W (t₀ : ℝ) ω) 4 P ≤
          (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt d * Real.sqrt h :=
        hw4.2.trans (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (sub_le_sub_right (hsub hr₃).2 _)) (by positivity))
      have htd := lpNorm_thirdDeriv_L4_le ha3 ha4 hx0_m.aestronglyMeasurable
        hv_sub.1 hw4.1 hv_sub_bd hw_bd (by positivity)
      refine ⟨htd.1, htd.2.trans_eq ?_⟩
      calc M₂ * ((3 : ℝ) ^ (1 / 4 : ℝ) *
              (γ * Real.sqrt u + u * Real.sqrt M₁ + uldSigma γ u) * Real.sqrt h * Real.sqrt d) *
            ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt d * Real.sqrt h)
          = ((3 : ℝ) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ)) * M₂ *
              (γ * Real.sqrt u + u * Real.sqrt M₁ + uldSigma γ u) *
              (Real.sqrt d * Real.sqrt d) * (Real.sqrt h * Real.sqrt h) := by ring
        _ = B₀ := by
            rw [show (3 : ℝ) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt 3 by
                rw [← Real.rpow_add (by norm_num), Real.sqrt_eq_rpow]; norm_num,
              Real.mul_self_sqrt (Nat.cast_nonneg d), Real.mul_self_sqrt hh0.le]
  have hp := primitive_pow_bound hr₂.1 one_le_two ENNReal.ofNat_ne_top
    (fun ω ↦ (continuousOn_const.clm_apply continuousOn_const).clm_apply (hw_c ω))
    h_m (fun r₃ hr₃ ↦ (h_p r₃ hr₃).1) 0 B₀ fun r₃ hr₃ ↦ by simpa using (h_p r₃ hr₃).2
  have hrm := right_mem_Icc.mpr hr₂.1
  exact ⟨hp.2.2.1 r₂ hrm, (hp.2.2.2 r₂ hrm).trans_eq (by norm_cast; ring)⟩

/-- Centering decomposition `T₃ = T₃_ctr + T₃_res` and `O(d^{1.5} h^4)` bound for `T₃_res`. -/
theorem filtered_vel_T3_res_three {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ M₂ M₃ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    (ha3 : HasPotentialA3 M₂ f) (ha4 : HasPotentialA4 M₃ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsFilteredStandardBrownianVec ℱ W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} (hx₀ : Measurable[ℱ 0] x₀) (hv₀ : Measurable[ℱ 0] v₀)
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (hh1 : t₁ - t₀ ≤ 1) :
    let h := t₁ - t₀
    let x := uldPos f γ u W x₀ v₀
    let v := uldVel f γ u W x₀ v₀
    let T₃ := fun ω ↦ (uldSigma γ u * u) •
      ∫ r₁ in (t₀ : ℝ)..t₁, ∫ r₂ in (t₀ : ℝ)..r₁, ∫ r₃ in (t₀ : ℝ)..r₂,
        thirdDeriv f (x (t₀ : ℝ) ω) (v r₂ ω) (W r₃ ω - W (t₀ : ℝ) ω)
    let T₃_ctr := fun ω ↦ (uldSigma γ u * u) •
      ∫ r₁ in (t₀ : ℝ)..t₁, ∫ r₂ in (t₀ : ℝ)..r₁, ∫ r₃ in (t₀ : ℝ)..r₂,
        thirdDeriv f (x (t₀ : ℝ) ω) (v (t₀ : ℝ) ω) (W r₃ ω - W (t₀ : ℝ) ω)
    let T₃_res := fun ω ↦ (uldSigma γ u * u) •
      ∫ r₁ in (t₀ : ℝ)..t₁, ∫ r₂ in (t₀ : ℝ)..r₁, ∫ r₃ in (t₀ : ℝ)..r₂,
        thirdDeriv f (x (t₀ : ℝ) ω) (v r₂ ω - v (t₀ : ℝ) ω) (W r₃ ω - W (t₀ : ℝ) ω)
    (T₃ = fun ω ↦ T₃_ctr ω + T₃_res ω) ∧
    (MemLp T₃_res 2 P ∧ lpNorm T₃_res 2 P ≤
      uldSigma γ u * u * M₂ * (γ * Real.sqrt u + u * Real.sqrt M₁ + uldSigma γ u) *
        (d : ℝ) ^ (1.5 : ℝ) * h ^ 4) := by
  intro h x v T₃ T₃_ctr T₃_res
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hW' := hW.toIsStandardBrownianVec
  have hind := indepFun_init_of_filtered hW hx₀ hv₀
  have hσ : 0 ≤ uldSigma γ u := uldSigma_nonneg
  have ht₀0 : (0 : ℝ) ≤ (t₀ : ℝ) := t₀.coe_nonneg
  have hx₀_g : Measurable x₀ := hx₀.mono (ℱ.le 0) le_rfl
  have hv₀_g : Measurable v₀ := hv₀.mono (ℱ.le 0) le_rfl
  have hv_c : ∀ ω, ContinuousOn (fun r ↦ v r ω) (Icc (t₀ : ℝ) t₁) := fun ω ↦
    (continuous_uldVel f γ u hW'.continuous_path x₀ v₀ ω).continuousOn
  have hw_c : ∀ ω, ContinuousOn (fun r ↦ W r ω - W (t₀ : ℝ) ω) (Icc (t₀ : ℝ) t₁) := fun ω ↦
    ((hW'.continuous_path ω).sub continuous_const).continuousOn
  have hv_m : ∀ r ∈ Icc (t₀ : ℝ) t₁, Measurable (v r) := fun r hr ↦
    measurable_uldVel ha2 γ u hW'.continuous_path (fun s ↦ hW'.measurable_eval s) hx₀_g hv₀_g
      (ht₀0.trans hr.1)
  have hw_m : ∀ r ∈ Icc (t₀ : ℝ) t₁, Measurable (fun ω ↦ W r ω - W (t₀ : ℝ) ω) := fun r hr ↦
    measurable_bmInc hW' t₀ hr.1
  have hx0_m : Measurable (x (t₀ : ℝ)) :=
    measurable_uldPos ha2 γ u hW'.continuous_path (fun s ↦ hW'.measurable_eval s) hx₀_g hv₀_g ht₀0
  have hv0_m : Measurable (v (t₀ : ℝ)) := hv_m _ (left_mem_Icc.mpr hlt.le)
  have hT₃_split : T₃ = fun ω ↦ T₃_ctr ω + T₃_res ω := by
    funext ω
    dsimp only [T₃, T₃_ctr, T₃_res]
    rw [← smul_add]
    congr 1
    have hlin_int : ∀ r₁ ∈ Icc (t₀ : ℝ) t₁, ∀ r₂ ∈ Icc (t₀ : ℝ) r₁,
        (∫ r₃ in (t₀ : ℝ)..r₂, thirdDeriv f (x (t₀ : ℝ) ω) (v r₂ ω) (W r₃ ω - W (t₀ : ℝ) ω)) =
        (∫ r₃ in (t₀ : ℝ)..r₂, thirdDeriv f (x (t₀ : ℝ) ω) (v (t₀ : ℝ) ω)
          (W r₃ ω - W (t₀ : ℝ) ω)) +
        (∫ r₃ in (t₀ : ℝ)..r₂, thirdDeriv f (x (t₀ : ℝ) ω) (v r₂ ω - v (t₀ : ℝ) ω)
          (W r₃ ω - W (t₀ : ℝ) ω)) := fun r₁ hr₁ r₂ hr₂ ↦ by
      have hsub : Icc (t₀ : ℝ) r₂ ⊆ Icc (t₀ : ℝ) t₁ :=
        (Icc_subset_Icc_right hr₂.2).trans (Icc_subset_Icc_right hr₁.2)
      have hc1 : ContinuousOn (fun r₃ ↦
          thirdDeriv f (x (t₀ : ℝ) ω) (v (t₀ : ℝ) ω) (W r₃ ω - W (t₀ : ℝ) ω))
          (Icc (t₀ : ℝ) r₂) :=
        (continuousOn_const.clm_apply continuousOn_const).clm_apply ((hw_c ω).mono hsub)
      have hc2 : ContinuousOn (fun r₃ ↦
          thirdDeriv f (x (t₀ : ℝ) ω) (v r₂ ω - v (t₀ : ℝ) ω) (W r₃ ω - W (t₀ : ℝ) ω))
          (Icc (t₀ : ℝ) r₂) :=
        (continuousOn_const.clm_apply continuousOn_const).clm_apply ((hw_c ω).mono hsub)
      have heq_f : (fun r₃ ↦ thirdDeriv f (x (t₀ : ℝ) ω) (v r₂ ω) (W r₃ ω - W (t₀ : ℝ) ω)) =
          fun r₃ ↦ thirdDeriv f (x (t₀ : ℝ) ω) (v (t₀ : ℝ) ω) (W r₃ ω - W (t₀ : ℝ) ω) +
            thirdDeriv f (x (t₀ : ℝ) ω) (v r₂ ω - v (t₀ : ℝ) ω) (W r₃ ω - W (t₀ : ℝ) ω) := by
        funext r₃
        simp only [← add_apply, ← map_add, add_sub_cancel]
      rw [heq_f, intervalIntegral.integral_add (hc1.intervalIntegrable_of_Icc hr₂.1)
        (hc2.intervalIntegrable_of_Icc hr₂.1)]
    have hlin_r1 : ∀ r₁ ∈ Icc (t₀ : ℝ) t₁,
        (∫ r₂ in (t₀ : ℝ)..r₁, ∫ r₃ in (t₀ : ℝ)..r₂,
          thirdDeriv f (x (t₀ : ℝ) ω) (v r₂ ω) (W r₃ ω - W (t₀ : ℝ) ω)) =
        (∫ r₂ in (t₀ : ℝ)..r₁, ∫ r₃ in (t₀ : ℝ)..r₂,
          thirdDeriv f (x (t₀ : ℝ) ω) (v (t₀ : ℝ) ω) (W r₃ ω - W (t₀ : ℝ) ω)) +
        (∫ r₂ in (t₀ : ℝ)..r₁, ∫ r₃ in (t₀ : ℝ)..r₂,
          thirdDeriv f (x (t₀ : ℝ) ω) (v r₂ ω - v (t₀ : ℝ) ω) (W r₃ ω - W (t₀ : ℝ) ω)) := by
      intro r₁ hr₁
      have hsub : Icc (t₀ : ℝ) r₁ ⊆ Icc (t₀ : ℝ) t₁ := Icc_subset_Icc_right hr₁.2
      have hcon : (∫ r₂ in (t₀ : ℝ)..r₁, ∫ r₃ in (t₀ : ℝ)..r₂,
          thirdDeriv f (x (t₀ : ℝ) ω) (v r₂ ω) (W r₃ ω - W (t₀ : ℝ) ω)) =
          ∫ r₂ in (t₀ : ℝ)..r₁,
            (∫ r₃ in (t₀ : ℝ)..r₂, thirdDeriv f (x (t₀ : ℝ) ω) (v (t₀ : ℝ) ω)
              (W r₃ ω - W (t₀ : ℝ) ω)) +
            (∫ r₃ in (t₀ : ℝ)..r₂, thirdDeriv f (x (t₀ : ℝ) ω) (v r₂ ω - v (t₀ : ℝ) ω)
              (W r₃ ω - W (t₀ : ℝ) ω)) :=
        intervalIntegral.integral_congr fun r₂ hr₂ ↦ by
          rw [uIcc_of_le hr₁.1] at hr₂; exact hlin_int r₁ hr₁ r₂ hr₂
      have hc1 : ContinuousOn (fun r₂ ↦ ∫ r₃ in (t₀ : ℝ)..r₂,
          thirdDeriv f (x (t₀ : ℝ) ω) (v (t₀ : ℝ) ω) (W r₃ ω - W (t₀ : ℝ) ω))
          (Icc (t₀ : ℝ) r₁) :=
        continuousOn_intervalIntegral_Icc hr₁.1
          ((continuousOn_const.clm_apply continuousOn_const).clm_apply ((hw_c ω).mono hsub))
      have hc2 : ContinuousOn (fun r₂ ↦ ∫ r₃ in (t₀ : ℝ)..r₂,
          thirdDeriv f (x (t₀ : ℝ) ω) (v r₂ ω - v (t₀ : ℝ) ω) (W r₃ ω - W (t₀ : ℝ) ω))
          (Icc (t₀ : ℝ) r₁) :=
        continuousOn_parametric_intervalIntegral_Icc hr₁.1
          ((continuousOn_const.clm_apply (((hv_c ω).mono hsub).comp continuousOn_fst
            (fun _ (hp : _ ∈ Icc (t₀ : ℝ) r₁ ×ˢ Icc (t₀ : ℝ) r₁) ↦ hp.1) |>.sub
              continuousOn_const)).clm_apply
            (((hw_c ω).mono hsub).comp continuousOn_snd
              (fun _ (hp : _ ∈ Icc (t₀ : ℝ) r₁ ×ˢ Icc (t₀ : ℝ) r₁) ↦ hp.2)))
      rw [hcon, intervalIntegral.integral_add (hc1.intervalIntegrable_of_Icc hr₁.1)
        (hc2.intervalIntegrable_of_Icc hr₁.1)]
    have hcon_outer : (∫ r₁ in (t₀ : ℝ)..t₁, ∫ r₂ in (t₀ : ℝ)..r₁, ∫ r₃ in (t₀ : ℝ)..r₂,
          thirdDeriv f (x (t₀ : ℝ) ω) (v r₂ ω) (W r₃ ω - W (t₀ : ℝ) ω)) =
        ∫ r₁ in (t₀ : ℝ)..t₁,
          (∫ r₂ in (t₀ : ℝ)..r₁, ∫ r₃ in (t₀ : ℝ)..r₂,
            thirdDeriv f (x (t₀ : ℝ) ω) (v (t₀ : ℝ) ω) (W r₃ ω - W (t₀ : ℝ) ω)) +
          (∫ r₂ in (t₀ : ℝ)..r₁, ∫ r₃ in (t₀ : ℝ)..r₂,
            thirdDeriv f (x (t₀ : ℝ) ω) (v r₂ ω - v (t₀ : ℝ) ω) (W r₃ ω - W (t₀ : ℝ) ω)) :=
      intervalIntegral.integral_congr fun r₁ hr₁ ↦ by
        rw [uIcc_of_le hlt.le] at hr₁; exact hlin_r1 r₁ hr₁
    have hc1 : ContinuousOn (fun r₁ ↦ ∫ r₂ in (t₀ : ℝ)..r₁, ∫ r₃ in (t₀ : ℝ)..r₂,
        thirdDeriv f (x (t₀ : ℝ) ω) (v (t₀ : ℝ) ω) (W r₃ ω - W (t₀ : ℝ) ω))
        (Icc (t₀ : ℝ) t₁) :=
      continuousOn_intervalIntegral_Icc hlt.le
        (continuousOn_intervalIntegral_Icc hlt.le
          ((continuousOn_const.clm_apply continuousOn_const).clm_apply (hw_c ω)))
    have hc2 : ContinuousOn (fun r₁ ↦ ∫ r₂ in (t₀ : ℝ)..r₁, ∫ r₃ in (t₀ : ℝ)..r₂,
        thirdDeriv f (x (t₀ : ℝ) ω) (v r₂ ω - v (t₀ : ℝ) ω) (W r₃ ω - W (t₀ : ℝ) ω))
        (Icc (t₀ : ℝ) t₁) :=
      continuousOn_intervalIntegral_Icc hlt.le
        (continuousOn_parametric_intervalIntegral_Icc hlt.le
          ((continuousOn_const.clm_apply ((hv_c ω).comp continuousOn_fst
            (fun _ (hp : _ ∈ Icc (t₀ : ℝ) t₁ ×ˢ Icc (t₀ : ℝ) t₁) ↦ hp.1) |>.sub
              continuousOn_const)).clm_apply
            ((hw_c ω).comp continuousOn_snd
              (fun _ (hp : _ ∈ Icc (t₀ : ℝ) t₁ ×ˢ Icc (t₀ : ℝ) t₁) ↦ hp.2))))
    rw [hcon_outer, intervalIntegral.integral_add (hc1.intervalIntegrable_of_Icc hlt.le)
      (hc2.intervalIntegrable_of_Icc hlt.le)]
  have hT₃_res_p : MemLp T₃_res 2 P ∧
      lpNorm T₃_res 2 P ≤
        uldSigma γ u * u * M₂ * (γ * Real.sqrt u + u * Real.sqrt M₁ + uldSigma γ u) *
          (d : ℝ) ^ (1.5 : ℝ) * h ^ 4 := by
    let F3 : ℝ → Ω → EuclideanSpace ℝ (Fin d) := fun r₂ ω ↦
      ∫ r₃ in (t₀ : ℝ)..r₂,
        thirdDeriv f (x (t₀ : ℝ) ω) (v r₂ ω - v (t₀ : ℝ) ω) (W r₃ ω - W (t₀ : ℝ) ω)
    have hF3_c : ∀ ω, ContinuousOn (fun r₂ ↦ F3 r₂ ω) (Icc (t₀ : ℝ) t₁) := fun ω ↦
      continuousOn_parametric_intervalIntegral_Icc hlt.le
        ((continuousOn_const.clm_apply ((hv_c ω).comp continuousOn_fst
          (fun _ (hp : _ ∈ Icc (t₀ : ℝ) t₁ ×ˢ Icc (t₀ : ℝ) t₁) ↦ hp.1) |>.sub
            continuousOn_const)).clm_apply
          ((hw_c ω).comp continuousOn_snd
            (fun _ (hp : _ ∈ Icc (t₀ : ℝ) t₁ ×ˢ Icc (t₀ : ℝ) t₁) ↦ hp.2)))
    have hF3_m : ∀ r₂ ∈ Icc (t₀ : ℝ) t₁, Measurable (F3 r₂) := fun r₂ hr₂ ↦
      measurable_intervalIntegral_of_continuousOn_of_measurable hr₂.1
        (fun ω ↦ (continuousOn_const.clm_apply continuousOn_const).clm_apply
          ((hw_c ω).mono (Icc_subset_Icc_right hr₂.2)))
        fun r₃ hr₃ ↦ meas_thirdDeriv_apply ha4.continuous_thirdDeriv hx0_m
          ((hv_m r₂ hr₂).sub hv0_m) (hw_m r₃ (Icc_subset_Icc_right hr₂.2 hr₃))
    let B₀ : ℝ := Real.sqrt 3 * M₂ *
      (γ * Real.sqrt u + u * Real.sqrt M₁ + uldSigma γ u) * d * h
    have hF3_step :
        ∀ r₂ ∈ Icc (t₀ : ℝ) t₁, MemLp (F3 r₂) 2 P ∧ lpNorm (F3 r₂) 2 P ≤ B₀ * (r₂ - t₀) :=
      fun r₂ hr₂ ↦
        filtered_vel_T3_res_step ha1 ha2 ha3 ha4 hγ hu hW' hx₀_g hv₀_g hz₀ hind t₀ hlt hh1 hr₂
    have h2 := primitive_pow_bound hlt.le one_le_two ENNReal.ofNat_ne_top hF3_c hF3_m
      (fun r₂ hr₂ ↦ (hF3_step r₂ hr₂).1) 1 B₀ fun r₂ hr₂ ↦ by simpa using (hF3_step r₂ hr₂).2
    have h1 := primitive_pow_bound hlt.le one_le_two ENNReal.ofNat_ne_top h2.1 h2.2.1 h2.2.2.1
      2 (B₀ / 2) fun r₁ hr₁ ↦ (h2.2.2.2 r₁ hr₁).trans_eq (by ring)
    have hrm := right_mem_Icc.mpr hlt.le
    have hs := lpNorm_memLp_smul (uldSigma γ u * u) (h1.2.2.1 t₁ hrm) (h1.2.2.2 t₁ hrm)
    rw [abs_of_nonneg (mul_nonneg hσ hu.le)] at hs
    refine ⟨hs.1, hs.2.trans ?_⟩
    have hrt3 : Real.sqrt 3 / 6 ≤ 1 := by
      have : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith
    have hcd := cast_le_rpow_three_halves_nat d
    have hM2 := ha3.nonneg
    have hfac : 0 ≤ uldSigma γ u * u * M₂ * (γ * Real.sqrt u + u * Real.sqrt M₁ + uldSigma γ u) :=
      by positivity
    dsimp only [h]
    have h_eq : uldSigma γ u * u * (B₀ / 2 / ((2 : ℕ) + 1 : ℝ) * (t₁ - ↑t₀) ^ (2 + 1)) =
        (Real.sqrt 3 / 6) * (uldSigma γ u * u * M₂ *
          (γ * Real.sqrt u + u * Real.sqrt M₁ + uldSigma γ u)) * d * (t₁ - ↑t₀) ^ 4 := by
      dsimp only [B₀, h]; ring
    rw [h_eq]
    calc (Real.sqrt 3 / 6) * (uldSigma γ u * u * M₂ *
            (γ * Real.sqrt u + u * Real.sqrt M₁ + uldSigma γ u)) * d * (t₁ - ↑t₀) ^ 4
        ≤ 1 * (uldSigma γ u * u * M₂ *
            (γ * Real.sqrt u + u * Real.sqrt M₁ + uldSigma γ u)) *
            (d : ℝ) ^ (1.5 : ℝ) * (t₁ - ↑t₀) ^ 4 := by gcongr
      _ = uldSigma γ u * u * M₂ * (γ * Real.sqrt u + u * Real.sqrt M₁ + uldSigma γ u) *
            (d : ℝ) ^ (1.5 : ℝ) * (t₁ - ↑t₀) ^ 4 := by ring
  exact ⟨hT₃_split, hT₃_res_p⟩

end OrderThreePositionAndCentering

end Papers.arxiv_2508_16485

end
