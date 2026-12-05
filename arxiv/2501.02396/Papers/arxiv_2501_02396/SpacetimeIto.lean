module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Kabanov, Mikhail A. Sonin, "On the
   entropy minimal martingale measure in the exponential Ornstein-Uhlenbeck stochastic
   volatility model", arXiv:2501.02396, https://arxiv.org/abs/2501.02396. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
public import Mathlib.Analysis.Calculus.Deriv.Basic

import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import TauCeti.Probability.Process.StochasticInterval

/-!
# Time-Space $C^{1,2}$ Itô Formula

This module establishes the time-space $C^{1,2}$ Itô formula (`ito_formula_spacetime_ae_eq`)
used in Section 6 of Yuri Kabanov and Mikhail A. Sonin, *"On the entropy-minimal martingale
measure in the exponential Ornstein--Uhlenbeck stochastic volatility model"*
(`arXiv:2501.02396v1`): for $f \in C^2(\mathbb{R} \times \mathbb{R})$ and a continuous Brownian
Itô process $dY_t = \mu_t\,dt + \sigma_t\,dW_t$,
$$f(T, Y_T) - f(0, Y_0) = \int_0^T \bigl(\partial_t f(s, Y_s) + \partial_y f(s, Y_s)\mu_s +
  \tfrac{1}{2}\partial_{yy} f(s, Y_s)\sigma_s^2\bigr)\,ds +
  \int_0^T \partial_y f(s, Y_s)\sigma_s\,dW_s.$$

## Main declarations

* `Papers.«arxiv-2501.02396».ito_formula_spacetime_ae_eq`
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2501_02396

private noncomputable def uniformGrid (T : ℝ≥0) (m i : ℕ) : ℝ≥0 :=
  (i : ℝ≥0) * T / (m : ℝ≥0)

private lemma uniformGrid_zero (T : ℝ≥0) (m : ℕ) : uniformGrid T m 0 = 0 := by
  simp [uniformGrid]

private lemma uniformGrid_self (T : ℝ≥0) {m : ℕ} (hm : m ≠ 0) : uniformGrid T m m = T := by
  simp only [uniformGrid]; rw [mul_comm, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hm)]

private lemma uniformGrid_mono (T : ℝ≥0) (m : ℕ) : Monotone (uniformGrid T m) := fun _ _ hij ↦
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) zero_le) zero_le

private lemma uniformGrid_le_self (T : ℝ≥0) {m : ℕ} (hm : m ≠ 0) {i : ℕ} (hi : i ≤ m) :
    uniformGrid T m i ≤ T := by
  conv_rhs => rw [← uniformGrid_self T hm]
  exact uniformGrid_mono T m hi

private lemma existsUnique_uniformGrid_Ioc {T : ℝ≥0} {m : ℕ} (hm : m ≠ 0) {s : ℝ≥0}
    (hs : s ∈ Set.Ioc 0 T) :
    ∃ i < m, s ∈ Set.Ioc (uniformGrid T m i) (uniformGrid T m (i + 1)) ∧
      ∀ j < m, s ∈ Set.Ioc (uniformGrid T m j) (uniformGrid T m (j + 1)) → j = i := by
  have hex : ∃ i < m, s ∈ Set.Ioc (uniformGrid T m i) (uniformGrid T m (i + 1)) := by
    by_contra hnone; push Not at hnone
    have hlt (k : ℕ) (hk : k ≤ m) : uniformGrid T m k < s := by
      induction k with
      | zero => rw [uniformGrid_zero]; exact hs.1
      | succ r ih => exact lt_of_not_ge fun hge ↦ hnone r hk ⟨ih (Nat.le_of_succ_le hk), hge⟩
    exact not_lt_of_ge hs.2 (uniformGrid_self T hm ▸ hlt m le_rfl)
  obtain ⟨i, hi, hsi⟩ := hex
  refine ⟨i, hi, hsi, fun j hj hsj ↦ ?_⟩
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact not_lt_of_ge (hsj.2.trans (uniformGrid_mono T m (Nat.succ_le_of_lt hlt))) hsi.1
  · exact not_lt_of_ge (hsi.2.trans (uniformGrid_mono T m (Nat.succ_le_of_lt hgt))) hsj.1

private noncomputable def stepClock (T : ℝ≥0) (m off : ℕ) (s : ℝ≥0) : ℝ≥0 :=
  ∑ i ∈ Finset.range m,
    (Set.Ioc (uniformGrid T m i) (uniformGrid T m (i + 1))).indicator
      (fun _ ↦ uniformGrid T m (i + off)) s

private noncomputable abbrev leftStepClock (T : ℝ≥0) (m : ℕ) : ℝ≥0 → ℝ≥0 := stepClock T m 0

private noncomputable abbrev rightStepClock (T : ℝ≥0) (m : ℕ) : ℝ≥0 → ℝ≥0 := stepClock T m 1

private lemma stepClock_eq_of_mem {T : ℝ≥0} {m : ℕ} (hm : m ≠ 0) (off : ℕ) {i : ℕ} (hi : i < m)
    {s : ℝ≥0} (hs : s ∈ Set.Ioc (uniformGrid T m i) (uniformGrid T m (i + 1))) :
    stepClock T m off s = uniformGrid T m (i + off) := by
  have hsT : s ∈ Set.Ioc 0 T := ⟨(uniformGrid_zero T m ▸ uniformGrid_mono T m (Nat.zero_le i)
    ).trans_lt hs.1, hs.2.trans (uniformGrid_le_self T hm (Nat.succ_le_of_lt hi))⟩
  obtain ⟨w, _, _, huniq⟩ := existsUnique_uniformGrid_Ioc hm hsT
  have hiw : i = w := huniq i hi hs; subst hiw
  rw [stepClock, Finset.sum_eq_single i
    (fun j hj hne ↦ Set.indicator_of_notMem (fun hsj ↦
      hne (huniq j (Finset.mem_range.mp hj) hsj)) _)
    (fun hm' ↦ absurd (Finset.mem_range.mpr hi) hm'), Set.indicator_of_mem hs]

private lemma leftStepClock_eq_of_mem {T : ℝ≥0} {m : ℕ} (hm : m ≠ 0) {i : ℕ} (hi : i < m)
    {s : ℝ≥0} (hs : s ∈ Set.Ioc (uniformGrid T m i) (uniformGrid T m (i + 1))) :
    leftStepClock T m s = uniformGrid T m i := by simpa using stepClock_eq_of_mem hm 0 hi hs

private lemma rightStepClock_eq_of_mem {T : ℝ≥0} {m : ℕ} (hm : m ≠ 0) {i : ℕ} (hi : i < m)
    {s : ℝ≥0} (hs : s ∈ Set.Ioc (uniformGrid T m i) (uniformGrid T m (i + 1))) :
    rightStepClock T m s = uniformGrid T m (i + 1) := stepClock_eq_of_mem hm 1 hi hs

private lemma measurable_leftStepClock (T : ℝ≥0) (m : ℕ) : Measurable (leftStepClock T m) :=
  Finset.measurable_fun_sum _ fun _ _ ↦ measurable_const.indicator measurableSet_Ioc

private lemma leftStepClock_mem_Icc {T : ℝ≥0} {m : ℕ} (hm : m ≠ 0) {s : ℝ≥0}
    (hs : s ∈ Set.Ioc 0 T) : leftStepClock T m s ∈ Set.Icc 0 T := by
  obtain ⟨i, hi, hsi, _⟩ := existsUnique_uniformGrid_Ioc hm hs
  rw [leftStepClock_eq_of_mem hm hi hsi]
  exact ⟨zero_le, uniformGrid_le_self T hm (Nat.le_of_lt hi)⟩

private lemma rightStepClock_mem_Icc {T : ℝ≥0} {m : ℕ} (hm : m ≠ 0) {s : ℝ≥0}
    (hs : s ∈ Set.Ioc 0 T) : rightStepClock T m s ∈ Set.Icc 0 T := by
  obtain ⟨i, hi, hsi, _⟩ := existsUnique_uniformGrid_Ioc hm hs
  rw [rightStepClock_eq_of_mem hm hi hsi]
  exact ⟨zero_le, uniformGrid_le_self T hm (Nat.succ_le_of_lt hi)⟩

private lemma tendsto_stepClock {T : ℝ≥0} {s : ℝ≥0} (hs : s ∈ Set.Ioc 0 T) (off : ℕ)
    (hoff : off ≤ 1) :
    Tendsto (fun n : ℕ ↦ (stepClock T (n + 1) off s : ℝ)) atTop (𝓝 (s : ℝ)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ ?_) ((tendsto_const_nhds (x := (T : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))))
  obtain ⟨i, hi, hsi, _⟩ := existsUnique_uniformGrid_Ioc (Nat.succ_ne_zero n) hs
  rw [stepClock_eq_of_mem (Nat.succ_ne_zero n) off hi hsi, Real.norm_eq_abs]
  have hlo : (uniformGrid T (n + 1) i : ℝ) ≤ (uniformGrid T (n + 1) (i + off) : ℝ) :=
    NNReal.coe_le_coe.mpr (uniformGrid_mono T (n + 1) (Nat.le_add_right i off))
  have hhi : (uniformGrid T (n + 1) (i + off) : ℝ) ≤ (uniformGrid T (n + 1) (i + 1) : ℝ) :=
    NNReal.coe_le_coe.mpr (uniformGrid_mono T (n + 1) (Nat.add_le_add_left hoff i))
  have hs1 : (uniformGrid T (n + 1) i : ℝ) ≤ (s : ℝ) := NNReal.coe_le_coe.mpr hsi.1.le
  have hs2 : (s : ℝ) ≤ (uniformGrid T (n + 1) (i + 1) : ℝ) := NNReal.coe_le_coe.mpr hsi.2
  have hstep : (uniformGrid T (n + 1) (i + 1) : ℝ) - (uniformGrid T (n + 1) i : ℝ) =
      (T : ℝ) / ((n : ℝ) + 1) := by
    simp only [uniformGrid, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast]; push_cast; ring
  rw [abs_le]; constructor <;> linarith

private lemma tendsto_leftStepClock {T : ℝ≥0} {s : ℝ≥0} (hs : s ∈ Set.Ioc 0 T) :
    Tendsto (fun n : ℕ ↦ (leftStepClock T (n + 1) s : ℝ)) atTop (𝓝 (s : ℝ)) :=
  tendsto_stepClock hs 0 (Nat.zero_le 1)

private lemma tendsto_rightStepClock {T : ℝ≥0} {s : ℝ≥0} (hs : s ∈ Set.Ioc 0 T) :
    Tendsto (fun n : ℕ ↦ (rightStepClock T (n + 1) s : ℝ)) atTop (𝓝 (s : ℝ)) :=
  tendsto_stepClock hs 1 le_rfl

private lemma integral_Ioc_nnvolume_eq_intervalIntegral {u v : ℝ≥0} (huv : u ≤ v) (g : ℝ → ℝ) :
    ∫ s in Set.Ioc u v, g (s : ℝ) ∂nnvolume = ∫ x in (u : ℝ)..(v : ℝ), g x := by
  have hmap := NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map
    (μ := nnvolume.restrict (Set.Ioc u v)) (g := g)
  have hmap_meas : (nnvolume.restrict (Set.Ioc u v)).map (fun s : ℝ≥0 ↦ (s : ℝ)) =
      volume.restrict (Set.Ioc (u : ℝ) v) := by
    have h1 : nnvolume.restrict (Set.Ioc u v) = (timeMeasure v).restrict (Set.Ioc u v) := by
      rw [timeMeasure_def, ← nnvolume_def,
        Measure.restrict_restrict_of_subset (Set.Ioc_subset_Ioc_left zero_le)]
    have hpre : ((fun s : ℝ≥0 ↦ (s : ℝ)) ⁻¹' Set.Ioc (u : ℝ) v) = Set.Ioc u v := by
      ext s; simp only [mem_preimage, mem_Ioc, NNReal.coe_lt_coe, NNReal.coe_le_coe]
    rw [h1, ← hpre, ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioc,
      TauCeti.Probability.map_coe_timeMeasure v,
      Measure.restrict_restrict_of_subset (Set.Ioc_subset_Ioc_left u.coe_nonneg)]
  rw [hmap_meas] at hmap
  change ∫ s in Set.Ioc u v, g (s : ℝ) ∂nnvolume = _
  rw [← hmap, ← intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr huv)]

private lemma contDiff_fderiv_dir {f : ℝ × ℝ → ℝ} {m : ℕ} (hf : ContDiff ℝ (m + 1) f)
    (v : ℝ × ℝ) : ContDiff ℝ m (fun p ↦ fderiv ℝ f p v) :=
  (hf.fderiv_right (m := m) (by norm_cast)).clm_apply contDiff_const

private lemma contDiff_partial_time {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f)) :
    ContDiff ℝ 1 (Function.uncurry fun t y ↦ deriv (fun r ↦ f r y) t) := by
  have heq : (Function.uncurry fun t y ↦ deriv (fun r ↦ f r y) t) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (1, 0) := by
    ext ⟨t, y⟩
    have hcurve := (hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hasFDerivAt_const (𝕜 := ℝ) y t)
    exact ((((hf.differentiable (by simp)).differentiableAt (x := (t, y))).hasFDerivAt.comp
      t hcurve).hasDerivAt).deriv
  rw [heq]; exact contDiff_fderiv_dir (m := 1) hf (1, 0)

private lemma contDiff_partial_space {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f)) :
    ContDiff ℝ 1 (Function.uncurry fun t y ↦ deriv (f t) y) := by
  have heq : (Function.uncurry fun t y ↦ deriv (f t) y) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (0, 1) := by
    ext ⟨t, y⟩
    have hcurve := (hasFDerivAt_const (𝕜 := ℝ) t y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y)
    exact ((((hf.differentiable (by simp)).differentiableAt (x := (t, y))).hasFDerivAt.comp
      y hcurve).hasDerivAt).deriv
  rw [heq]; exact contDiff_fderiv_dir (m := 1) hf (0, 1)

private lemma continuous_partial_space2 {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 2 (Function.uncurry f)) :
    Continuous (Function.uncurry fun t y ↦ deriv (deriv (f t)) y) := by
  have h1 := contDiff_partial_space hf
  have heq : (Function.uncurry fun t y ↦ deriv (deriv (f t)) y) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry fun t y ↦ deriv (f t) y) p (0, 1) := by
    ext ⟨t, y⟩
    have hcurve := (hasFDerivAt_const (𝕜 := ℝ) t y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y)
    exact ((((h1.differentiable one_ne_zero).differentiableAt (x := (t, y))).hasFDerivAt.comp
      y hcurve).hasDerivAt).deriv
  rw [heq]; exact (contDiff_fderiv_dir (m := 0) h1 (0, 1)).continuous

private lemma isStronglyPredictable_ite_Ioc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (a b : ℝ≥0) {H : ℝ≥0 → Ω → ℝ}
    (hH : IsStronglyPredictable ℱ H) :
    IsStronglyPredictable ℱ (fun s ω ↦ if s ∈ Set.Ioc a b then H s ω else 0) := by
  have h1 : IsStronglyPredictable ℱ (1 : ℝ≥0 → Ω → ℝ) :=
    show StronglyMeasurable[ℱ.predictable] (Function.uncurry (1 : ℝ≥0 → Ω → ℝ)) from
      stronglyMeasurable_const
  have ha : IsStronglyPredictable ℱ (fun s (_ : Ω) ↦ if s ≤ a then (1 : ℝ) else 0) := by
    have hset : MeasurableSet[ℱ.predictable] {p : ℝ≥0 × Ω | p.1 ≤ a} := by
      simpa only [WithTop.coe_le_coe] using
        (isStoppingTime_const ℱ a).measurableSet_predictable_ge
    exact StronglyMeasurable.ite hset stronglyMeasurable_const stronglyMeasurable_const
  have hb : IsStronglyPredictable ℱ (fun s (_ : Ω) ↦ if s ≤ b then (1 : ℝ) else 0) := by
    have hset : MeasurableSet[ℱ.predictable] {p : ℝ≥0 × Ω | p.1 ≤ b} := by
      simpa only [WithTop.coe_le_coe] using
        (isStoppingTime_const ℱ b).measurableSet_predictable_ge
    exact StronglyMeasurable.ite hset stronglyMeasurable_const stronglyMeasurable_const
  have hsub : IsStronglyPredictable ℱ (fun s (_ : Ω) ↦ 1 - if s ≤ a then (1 : ℝ) else 0) :=
    h1.sub ha
  have hmul : IsStronglyPredictable ℱ (fun s ω ↦
      ((if s ≤ b then (1 : ℝ) else 0) * (1 - if s ≤ a then (1 : ℝ) else 0)) * H s ω) :=
    (IsStronglyPredictable.mul hb hsub).mul hH
  have heq : (fun s ω ↦ ((if s ≤ b then (1 : ℝ) else 0) * (1 - if s ≤ a then (1 : ℝ) else 0)) *
      H s ω) = fun s ω ↦ if s ∈ Set.Ioc a b then H s ω else 0 := by
    ext s ω; simp only [Set.mem_Ioc]
    by_cases h1 : a < s <;> by_cases h2 : s ≤ b <;>
      first | simp [h1, h2, not_le.mpr h1] | simp [h1, h2, le_of_not_gt h1]
  rwa [heq] at hmul

/-- **Time-space `C²` Itô formula** at horizon `T`: for `f ∈ C²(ℝ × ℝ)` and a continuous Brownian
Itô process `Y` with drift `μ` and diffusion `σ`,
$$f(T, Y_T) - f(0, Y_0) = \int_0^T \bigl(\partial_t f(s, Y_s) + \partial_y f(s, Y_s)\mu_s +
  \tfrac{1}{2}\partial_{yy} f(s, Y_s)\sigma_s^2\bigr)\,ds +
  \int_0^T \partial_y f(s, Y_s)\sigma_s\,dW_s$$
`P`-almost surely. -/
theorem ito_formula_spacetime_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {Y μ σ : ℝ≥0 → Ω → ℝ}
    (hY : IsItoProcess ℱ W P Y μ σ) {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f)) (T : ℝ≥0) :
    (fun ω ↦ f (T : ℝ) (Y T ω) - f 0 (Y 0 ω)) =ᵐ[P] fun ω ↦
      (∫ s in Set.Ioc 0 T, (deriv (fun r ↦ f r (Y s ω)) (s : ℝ) +
        deriv (f (s : ℝ)) (Y s ω) * μ s ω +
        (1 / 2) * deriv (deriv (f (s : ℝ))) (Y s ω) * (σ s ω) ^ 2) ∂nnvolume) +
      hY.isFilteredPreBrownian.localItoIntegral
        (fun s ω' ↦ deriv (f (s : ℝ)) (Y s ω') * σ s ω') T ω := by
  have hW := hY.isFilteredPreBrownian
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hft_cont : Continuous (Function.uncurry fun t y ↦ deriv (fun r ↦ f r y) t) :=
    (contDiff_partial_time hf).continuous
  have hfy_cont : Continuous (Function.uncurry fun t y ↦ deriv (f t) y) :=
    (contDiff_partial_space hf).continuous
  have hfyy_cont : Continuous (Function.uncurry fun t y ↦ deriv (deriv (f t)) y) :=
    continuous_partial_space2 hf
  have hf_time (y : ℝ) : ContDiff ℝ 2 (fun r ↦ f r y) := hf.comp (contDiff_id.prodMk contDiff_const)
  have hf_space (t : ℝ) : ContDiff ℝ 2 (f t) := hf.comp (contDiff_const.prodMk contDiff_id)
  have hloc_ite (a b t₀ : ℝ≥0) (ht₀ : t₀ ≤ T) :
      LocallyBrownianIntegrable ℱ P
        (fun s ω ↦ if s ∈ Set.Ioc a b then deriv (f (t₀ : ℝ)) (Y s ω) * σ s ω else 0) := by
    have ht₀_pred : IsStronglyPredictable ℱ (fun (_ : ℝ≥0) (_ : Ω) ↦ (t₀ : ℝ)) :=
      show StronglyMeasurable[ℱ.predictable] (Function.uncurry fun _ _ ↦ (t₀ : ℝ)) from
        stronglyMeasurable_const
    have hm_sp : IsStronglyPredictable ℱ (fun s ω ↦ deriv (f (t₀ : ℝ)) (Y s ω) * σ s ω) :=
      (hfy_cont.comp_stronglyMeasurable (ht₀_pred.prodMk hY.isStronglyPredictable_X)).mul
        hY.locallyBrownianIntegrable_diff.isStronglyPredictable
    have hp := isStronglyPredictable_ite_Ioc a b hm_sp
    refine ⟨hp, hY.ae_continuous_X.and hY.locallyBrownianIntegrable_diff.ae_memLp |>.mono
      fun ω ⟨hcY, hm⟩ S ↦ ?_⟩
    obtain ⟨C, hC⟩ :=
      isCompact_Icc.exists_bound_of_continuousOn (hcY.continuousOn (s := Set.Icc 0 (max b S)))
    obtain ⟨B, hB⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
      (isCompact_Icc (a := -max C 0) (b := max C 0))).exists_bound_of_continuousOn
      hfy_cont.continuousOn
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
    refine ((by simpa only [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] using hm S :
      MemLp (fun s ↦ σ s ω) 2 _).const_mul (max B 0)).mono
      (((hp.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hsS ↦ ?_)
    dsimp; split_ifs with hs
    · rw [abs_mul, abs_mul, abs_of_nonneg (le_max_right B 0)]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hYs : |Y s ω| ≤ max C 0 :=
        (by simpa [Real.norm_eq_abs] using hC s ⟨zero_le, hsS.2.trans (le_max_right b S)⟩ :
          |Y s ω| ≤ C).trans (le_max_left _ _)
      have hBpt := hB ((t₀ : ℝ), Y s ω)
        ⟨⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr ht₀⟩, abs_le.mp hYs⟩
      simp only [Function.uncurry_apply_pair, Real.norm_eq_abs] at hBpt
      exact hBpt.trans (le_max_left _ _)
    · rw [abs_zero]; exact abs_nonneg _
  -- Step 1: exact telescoping formula at each finite partition size `m = n + 1`
  have hdisc (n : ℕ) : (fun ω ↦ f (T : ℝ) (Y T ω) - f 0 (Y 0 ω)) =ᵐ[P] fun ω ↦
      (∫ s in Set.Ioc 0 T, (deriv (fun r ↦ f r (Y (rightStepClock T (n + 1) s) ω)) (s : ℝ) +
        deriv (f (leftStepClock T (n + 1) s : ℝ)) (Y s ω) * μ s ω +
        (1 / 2) * deriv (deriv (f (leftStepClock T (n + 1) s : ℝ))) (Y s ω) * (σ s ω) ^ 2)
        ∂nnvolume) +
      hW.localItoIntegral (fun s ω' ↦ if s ∈ Set.Ioc 0 T then
        deriv (f (leftStepClock T (n + 1) s : ℝ)) (Y s ω') * σ s ω' else 0) T ω := by
    let m := n + 1; have hm : m ≠ 0 := Nat.succ_ne_zero n
    let H_step (i : ℕ) : ℝ≥0 → Ω → ℝ := fun s ω ↦
      if s ∈ Set.Ioc (uniformGrid T m i) (uniformGrid T m (i + 1)) then
        deriv (f (uniformGrid T m i : ℝ)) (Y s ω) * σ s ω else 0
    have hH_step_loc (i : ℕ) (hi : i < m) : LocallyBrownianIntegrable ℱ P (H_step i) :=
      hloc_ite _ _ (uniformGrid T m i) (uniformGrid_le_self T hm (Nat.le_of_lt hi))
    have hcell (j : ℕ) (hj : j < m) : ∀ᵐ ω ∂P,
        IntegrableOn (fun s ↦ deriv (fun r' ↦ f r' (Y (rightStepClock T m s) ω)) (s : ℝ))
          (Set.Ioc (uniformGrid T m j) (uniformGrid T m (j + 1))) nnvolume ∧
        IntegrableOn (fun s ↦ deriv (f (leftStepClock T m s : ℝ)) (Y s ω) * μ s ω +
          (1 / 2) * deriv (deriv (f (leftStepClock T m s : ℝ))) (Y s ω) * (σ s ω) ^ 2)
          (Set.Ioc (uniformGrid T m j) (uniformGrid T m (j + 1))) nnvolume := by
      filter_upwards [(hY.comp_contDiff (hf_space (uniformGrid T m j : ℝ))).ae_integrableOn_drift]
        with ω hdω
      refine ⟨(((hf_time (Y (uniformGrid T m (j + 1)) ω)).continuous_deriv (by norm_num)).comp
          NNReal.continuous_coe).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self |>.congr_fun
          (fun s hs ↦ by simp only [Function.comp_apply, rightStepClock_eq_of_mem hm hj hs])
          measurableSet_Ioc,
        ((hdω (uniformGrid T m (j + 1))).mono_set (Set.Ioc_subset_Ioc_left zero_le)).congr_fun
          (fun s hs ↦ by rw [leftStepClock_eq_of_mem hm hj hs]) measurableSet_Ioc⟩
    have hstep (i : ℕ) (hi : i < m) :
        (fun ω ↦ f (uniformGrid T m (i + 1) : ℝ) (Y (uniformGrid T m (i + 1)) ω) -
          f (uniformGrid T m i : ℝ) (Y (uniformGrid T m i) ω)) =ᵐ[P] fun ω ↦
        (∫ s in Set.Ioc (uniformGrid T m i) (uniformGrid T m (i + 1)),
          (deriv (fun r ↦ f r (Y (rightStepClock T m s) ω)) (s : ℝ) +
            deriv (f (leftStepClock T m s : ℝ)) (Y s ω) * μ s ω +
            (1 / 2) * deriv (deriv (f (leftStepClock T m s : ℝ))) (Y s ω) * (σ s ω) ^ 2)
          ∂nnvolume) + hW.localItoIntegral (H_step i) T ω := by
      have hsp := (hY.comp_contDiff (hf_space (uniformGrid T m i : ℝ))).eq_indist
      have hsp_drift := (hY.comp_contDiff (hf_space (uniformGrid T m i : ℝ))).ae_integrableOn_drift
      have hG_all_loc :=
        (hY.comp_contDiff (hf_space (uniformGrid T m i : ℝ))).locallyBrownianIntegrable_diff
      have hsub_loc := (hW.localItoIntegral_sub_indist hY.ae_continuous_W
        (hG_all_loc.ite_le_const (uniformGrid T m (i + 1)))
        (hG_all_loc.ite_le_const (uniformGrid T m i))).ae_eq_eval T
      have hdiff_eq : ((fun s ω ↦ if s ≤ uniformGrid T m (i + 1) then
            deriv (f (uniformGrid T m i : ℝ)) (Y s ω) * σ s ω else 0) -
          (fun s ω ↦ if s ≤ uniformGrid T m i then
            deriv (f (uniformGrid T m i : ℝ)) (Y s ω) * σ s ω else 0)) = H_step i := by
        ext s ω; simp only [Pi.sub_apply, H_step, Set.mem_Ioc]
        by_cases h1 : uniformGrid T m i < s <;> by_cases h2 : s ≤ uniformGrid T m (i + 1)
        · simp [h1, h2, not_le.mpr h1]
        · simp [h1, h2, not_le.mpr h1]
        · simp [h1, h2, le_of_not_gt h1]
        · exact absurd ((le_of_not_gt h1).trans (uniformGrid_mono T m (Nat.le_succ i))) h2
      rw [hdiff_eq] at hsub_loc
      have hle_i : uniformGrid T m i ≤ uniformGrid T m (i + 1) :=
        uniformGrid_mono T m (Nat.le_succ i)
      have hle_T1 : uniformGrid T m (i + 1) ≤ T :=
        uniformGrid_le_self T hm (Nat.succ_le_of_lt hi)
      filter_upwards [hsp, hsp_drift,
        hW.stoppedProcess_localItoIntegral_indist hY.ae_continuous_W hG_all_loc
          (isStoppingTime_const ℱ (uniformGrid T m (i + 1))),
        hW.stoppedProcess_localItoIntegral_indist hY.ae_continuous_W hG_all_loc
          (isStoppingTime_const ℱ (uniformGrid T m i)),
        hsub_loc, hcell i hi] with ω hspω hdriftω hs1ω hs0ω hsubω ⟨htime_int, hsp_int⟩
      have h1 := hspω (uniformGrid T m (i + 1)); have h0 := hspω (uniformGrid T m i)
      have hs1T := hs1ω T; have hs0T := hs0ω T
      rw [stoppedProcess_eq_of_ge (τ := fun _ : Ω ↦ (uniformGrid T m (i + 1) : WithTop ℝ≥0))
        (WithTop.coe_le_coe.mpr hle_T1)] at hs1T
      simp only [WithTop.coe_le_coe] at hs1T
      change hW.localItoIntegral (fun t ω ↦ deriv (f (uniformGrid T m i : ℝ)) (Y t ω) * σ t ω)
        (uniformGrid T m (i + 1)) ω = _ at hs1T
      rw [stoppedProcess_eq_of_ge (τ := fun _ : Ω ↦ (uniformGrid T m i : WithTop ℝ≥0))
        (WithTop.coe_le_coe.mpr (hle_i.trans hle_T1))] at hs0T
      simp only [WithTop.coe_le_coe] at hs0T
      change hW.localItoIntegral (fun t ω ↦ deriv (f (uniformGrid T m i : ℝ)) (Y t ω) * σ t ω)
        (uniformGrid T m i) ω = _ at hs0T
      have hftc : f (uniformGrid T m (i + 1) : ℝ) (Y (uniformGrid T m (i + 1)) ω) -
          f (uniformGrid T m i : ℝ) (Y (uniformGrid T m (i + 1)) ω) =
          ∫ s in Set.Ioc (uniformGrid T m i) (uniformGrid T m (i + 1)),
            deriv (fun r ↦ f r (Y (rightStepClock T m s) ω)) (s : ℝ) ∂nnvolume := by
        rw [setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
              by rw [rightStepClock_eq_of_mem hm hi hs],
            integral_Ioc_nnvolume_eq_intervalIntegral hle_i]
        exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦
          (((hf_time _).differentiable (by norm_num)).differentiableAt (x := x)).hasDerivAt)
          (((hf_time _).continuous_deriv (by norm_num)).intervalIntegrable _ _)).symm
      have hint_split :
          (∫ s in Set.Ioc 0 (uniformGrid T m (i + 1)), (deriv (f (uniformGrid T m i : ℝ)) (Y s ω) *
            μ s ω + (1 / 2) * deriv (deriv (f (uniformGrid T m i : ℝ))) (Y s ω) * (σ s ω) ^ 2)
            ∂nnvolume) -
          (∫ s in Set.Ioc 0 (uniformGrid T m i), (deriv (f (uniformGrid T m i : ℝ)) (Y s ω) *
            μ s ω + (1 / 2) * deriv (deriv (f (uniformGrid T m i : ℝ))) (Y s ω) * (σ s ω) ^ 2)
            ∂nnvolume) =
          ∫ s in Set.Ioc (uniformGrid T m i) (uniformGrid T m (i + 1)),
            (deriv (f (leftStepClock T m s : ℝ)) (Y s ω) * μ s ω +
              (1 / 2) * deriv (deriv (f (leftStepClock T m s : ℝ))) (Y s ω) * (σ s ω) ^ 2)
            ∂nnvolume := by
        have hadd := setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hdriftω (uniformGrid T m i))
          ((hdriftω (uniformGrid T m (i + 1))).mono_set (Set.Ioc_subset_Ioc_left zero_le))
        rw [Set.Ioc_union_Ioc_eq_Ioc (zero_le (a := uniformGrid T m i)) hle_i] at hadd
        have hcongr := setIntegral_congr_fun measurableSet_Ioc (μ := nnvolume)
          (f := fun s ↦ deriv (f (uniformGrid T m i : ℝ)) (Y s ω) * μ s ω +
            (1 / 2) * deriv (deriv (f (uniformGrid T m i : ℝ))) (Y s ω) * (σ s ω) ^ 2)
          (g := fun s ↦ deriv (f (leftStepClock T m s : ℝ)) (Y s ω) * μ s ω +
            (1 / 2) * deriv (deriv (f (leftStepClock T m s : ℝ))) (Y s ω) * (σ s ω) ^ 2)
          fun s hs ↦ by dsimp only; rw [leftStepClock_eq_of_mem (T := T) hm hi hs]
        linarith
      simp only [add_assoc]
      simp only [Pi.sub_apply] at hsubω
      rw [integral_add htime_int hsp_int, ← hftc, ← hint_split]
      linarith [h1, h0, hs1T, hs0T, hsubω]
    have hsum_step : ∀ k ≤ m,
        (fun ω ↦ f (uniformGrid T m k : ℝ) (Y (uniformGrid T m k) ω) - f 0 (Y 0 ω)) =ᵐ[P]
        fun ω ↦
          (∫ s in Set.Ioc 0 (uniformGrid T m k),
            (deriv (fun r ↦ f r (Y (rightStepClock T m s) ω)) (s : ℝ) +
              deriv (f (leftStepClock T m s : ℝ)) (Y s ω) * μ s ω +
              (1 / 2) * deriv (deriv (f (leftStepClock T m s : ℝ))) (Y s ω) * (σ s ω) ^ 2)
            ∂nnvolume) + hW.localItoIntegral (∑ i ∈ Finset.range k, H_step i) T ω := by
      intro k hk; induction k with
      | zero =>
        filter_upwards [hW.localItoIntegral_zero_indist hY.ae_continuous_W] with ω h0
        have h0T : hW.localItoIntegral 0 T ω = 0 := h0 T; simp [uniformGrid_zero, h0T]
      | succ r ih =>
        have hr_lt : r < m := Nat.lt_of_succ_le hk
        have hsum_loc : LocallyBrownianIntegrable ℱ P (∑ i ∈ Finset.range r, H_step i) :=
          Finset.sum_induction (p := LocallyBrownianIntegrable ℱ P) _
            (fun _ _ ha hb ↦ ha.add hb) ⟨stronglyMeasurable_const, .of_forall fun _ _ ↦ MemLp.zero⟩
            fun l hl ↦ hH_step_loc l ((Finset.mem_range.mp hl).trans hr_lt)
        have hle_r := uniformGrid_mono T m (Nat.le_succ r)
        have hint_all : ∀ r < m, ∀ᵐ ω ∂P, IntegrableOn
            (fun s ↦ deriv (fun r' ↦ f r' (Y (rightStepClock T m s) ω)) (s : ℝ) +
              deriv (f (leftStepClock T m s : ℝ)) (Y s ω) * μ s ω +
              (1 / 2) * deriv (deriv (f (leftStepClock T m s : ℝ))) (Y s ω) * (σ s ω) ^ 2)
            (Set.Ioc 0 (uniformGrid T m (r + 1))) nnvolume := by
          intro l; induction l with
          | zero =>
            intro hl0; filter_upwards [hcell 0 hl0] with ω ⟨h1, h2⟩
            rw [uniformGrid_zero] at h1 h2
            exact (h1.add h2).congr_fun (fun _ _ ↦ (add_assoc _ _ _).symm) measurableSet_Ioc
          | succ l ihl =>
            intro hl1
            filter_upwards [ihl (Nat.lt_of_succ_lt hl1), hcell (l + 1) hl1] with ω h1 ⟨h2a, h2b⟩
            rw [← Set.Ioc_union_Ioc_eq_Ioc (zero_le (a := uniformGrid T m (l + 1)))
              (uniformGrid_mono T m (Nat.le_succ (l + 1)))]
            exact h1.union ((h2a.add h2b).congr_fun (fun _ _ ↦ (add_assoc _ _ _).symm)
              measurableSet_Ioc)
        filter_upwards [ih (Nat.le_of_succ_le hk), hstep r hr_lt,
          (hW.localItoIntegral_add_indist hY.ae_continuous_W hsum_loc
            (hH_step_loc r hr_lt)).ae_eq_eval T, hint_all r hr_lt] with ω hihω hstω hlocω hintω
        have hpart := setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hintω.mono_set (Set.Ioc_subset_Ioc_right hle_r))
          (hintω.mono_set (Set.Ioc_subset_Ioc_left zero_le))
        simp only [Pi.add_apply] at hlocω
        rw [Finset.sum_range_succ, hlocω,
          ← Set.Ioc_union_Ioc_eq_Ioc (zero_le (a := uniformGrid T m r)) hle_r, hpart]
        linarith [hihω, hstω]
    have hfull := hsum_step m le_rfl; rw [uniformGrid_self T hm] at hfull
    have hsum_H_eq : (∑ i ∈ Finset.range m, H_step i) =
        fun s ω ↦ if s ∈ Set.Ioc 0 T then
          deriv (f (leftStepClock T m s : ℝ)) (Y s ω) * σ s ω else 0 := by
      ext s ω; by_cases hs : s ∈ Set.Ioc 0 T
      · obtain ⟨i, hi, hsi, huniq⟩ := existsUnique_uniformGrid_Ioc hm hs
        simp only [hs, ↓reduceIte, leftStepClock_eq_of_mem hm hi hsi, Finset.sum_apply, H_step]
        rw [Finset.sum_eq_single i
          (fun j hj hne ↦ by
            have hnot : s ∉ Set.Ioc (uniformGrid T m j) (uniformGrid T m (j + 1)) :=
              fun hsj ↦ hne (huniq j (Finset.mem_range.mp hj) hsj)
            simp only [hnot, ↓reduceIte])
          (fun hm' ↦ absurd (Finset.mem_range.mpr hi) hm')]
        simp only [hsi, ↓reduceIte]
      · simp only [hs, ↓reduceIte, Finset.sum_apply, H_step]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hnot : s ∉ Set.Ioc (uniformGrid T m i) (uniformGrid T m (i + 1)) := fun hsi ↦ hs
          ⟨(uniformGrid_zero T m ▸ uniformGrid_mono T m (Nat.zero_le i)).trans_lt hsi.1,
            hsi.2.trans (uniformGrid_le_self T hm (Nat.succ_le_of_lt (Finset.mem_range.mp hi)))⟩
        simp only [hnot, ↓reduceIte]
    rwa [hsum_H_eq] at hfull
  -- Step 2: pass `n → ∞` via dominated convergence and Itô isometry on localized horizons
  obtain ⟨ν, hν_loc, -, -, hν_bi⟩ :=
    hY.locallyBrownianIntegrable_diff.exists_isLocalizingSequence_brownianIntegrable
  let clamp (M x : ℝ) : ℝ := max (-M) (min M x)
  have hclamp_abs {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |clamp M x| ≤ M :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hclamp_eq {M x : ℝ} (hx : |x| ≤ M) : clamp M x = x := by
    rw [abs_le] at hx; simp [clamp, min_eq_right hx.2, max_eq_right hx.1]
  have hMR (R : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ y ∈ Set.Icc (-(R : ℝ)) R,
      |deriv (fun r ↦ f r y) t| ≤ M ∧ |deriv (f t) y| ≤ M ∧ |deriv (deriv (f t)) y| ≤ M := by
    have hK := (isCompact_Icc (a := (0 : ℝ)) (b := T)).prod (isCompact_Icc (a := -(R : ℝ)) (b := R))
    obtain ⟨M1, hM1⟩ := hK.exists_bound_of_continuousOn hft_cont.continuousOn
    obtain ⟨M2, hM2⟩ := hK.exists_bound_of_continuousOn hfy_cont.continuousOn
    obtain ⟨M3, hM3⟩ := hK.exists_bound_of_continuousOn hfyy_cont.continuousOn
    refine ⟨max (max M1 M2) (max M3 0), le_trans (le_max_right M3 0) (le_max_right _ _),
      fun t ht y hy ↦ ⟨?_, ?_, ?_⟩⟩
    · exact (by simpa [Real.norm_eq_abs] using hM1 (t, y) ⟨ht, hy⟩ :
        |deriv (fun r ↦ f r y) t| ≤ M1).trans ((le_max_left M1 M2).trans (le_max_left _ _))
    · exact (by simpa [Real.norm_eq_abs] using hM2 (t, y) ⟨ht, hy⟩ :
        |deriv (f t) y| ≤ M2).trans ((le_max_right M1 M2).trans (le_max_left _ _))
    · exact (by simpa [Real.norm_eq_abs] using hM3 (t, y) ⟨ht, hy⟩ :
        |deriv (deriv (f t)) y| ≤ M3).trans ((le_max_left M3 0).trans (le_max_right _ _))
  choose MR hMR0 hMR_le using hMR
  let H_cut (R : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ :=
    if s ≤ T then clamp (MR R) (deriv (f (s : ℝ)) (Y s ω)) *
      (if (s : WithTop ℝ≥0) ≤ ν R ω then σ s ω else 0) else 0
  let H_step_cut (R n : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ :=
    if s ≤ T then clamp (MR R) (deriv (f (leftStepClock T (n + 1) s : ℝ)) (Y s ω)) *
      (if (s : WithTop ℝ≥0) ≤ ν R ω then σ s ω else 0) else 0
  have hclock_pred (n : ℕ) :
      IsStronglyPredictable ℱ (fun s (_ : Ω) ↦ (leftStepClock T (n + 1) s : ℝ)) := by
    have heq : (fun s (_ : Ω) ↦ (leftStepClock T (n + 1) s : ℝ)) =
        ∑ i ∈ Finset.range (n + 1), fun s (_ : Ω) ↦
          if s ∈ Set.Ioc (uniformGrid T (n + 1) i) (uniformGrid T (n + 1) (i + 1)) then
            (uniformGrid T (n + 1) i : ℝ) else 0 := by
      ext s ω; simp [stepClock, NNReal.coe_sum, Set.indicator_apply, apply_ite NNReal.toReal]
    rw [heq]; refine Finset.sum_induction _ (IsStronglyPredictable ℱ)
      (fun _ _ ha hb ↦ ha.add hb) stronglyMeasurable_const fun i _ ↦
      isStronglyPredictable_ite_Ioc _ _ stronglyMeasurable_const
  have hty_pred : IsStronglyPredictable ℱ (fun s ω ↦ ((s : ℝ), Y s ω)) :=
    (StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ stronglyMeasurable_const) fun _ ↦ NNReal.continuous_coe).prodMk
      hY.isStronglyPredictable_X
  have hclamp_cont (R : ℕ) : Continuous (clamp (MR R)) := by unfold clamp; fun_prop
  have hbi_of_clamp (R : ℕ) (g : ℝ≥0 → Ω → ℝ) (hg : IsStronglyPredictable ℱ g) :
      BrownianIntegrable ℱ P (fun s ω ↦ if s ≤ T then clamp (MR R) (g s ω) *
        (if (s : WithTop ℝ≥0) ≤ ν R ω then σ s ω else 0) else 0) := by
    have hm : IsStronglyPredictable ℱ (fun s ω ↦ clamp (MR R) (g s ω) *
        (if (s : WithTop ℝ≥0) ≤ ν R ω then σ s ω else 0)) :=
      ((hclamp_cont R).comp_stronglyMeasurable hg).mul (hν_bi R).isStronglyPredictable
    have hm_bi : BrownianIntegrable ℱ P (fun s ω ↦ clamp (MR R) (g s ω) *
        (if (s : WithTop ℝ≥0) ≤ ν R ω then σ s ω else 0)) := by
      refine ⟨hm, fun S ↦ (((hν_bi R).memLp S).const_mul (MR R)).mono
        (hm.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun p ↦ ?_)⟩
      simp only [Function.uncurry_def, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hMR0 R)]
      exact mul_le_mul_of_nonneg_right (hclamp_abs (hMR0 R) _) (abs_nonneg _)
    exact hm_bi.ite_le_const T
  have hH_cut_bi (R : ℕ) : BrownianIntegrable ℱ P (H_cut R) :=
    hbi_of_clamp R _ (hfy_cont.comp_stronglyMeasurable hty_pred)
  have hH_step_cut_bi (R n : ℕ) : BrownianIntegrable ℱ P (H_step_cut R n) :=
    hbi_of_clamp R _ (hfy_cont.comp_stronglyMeasurable
      ((hclock_pred n).prodMk hY.isStronglyPredictable_X))
  have hIto_L2 (R : ℕ) :
      Tendsto (fun n ↦ eLpNorm (hW.itoIntegral (H_step_cut R n) T - hW.itoIntegral (H_cut R) T) 2 P)
        atTop (𝓝 0) := by
    have hprod_lim : Tendsto (fun n ↦ ∫ p, (H_step_cut R n p.1 p.2 - H_cut R p.1 p.2) ^ 2
        ∂((timeMeasure T).prod P)) atTop (𝓝 0) := by
      rw [← integral_zero (μ := (timeMeasure T).prod P) (ℝ≥0 × Ω) ℝ]
      refine tendsto_integral_of_dominated_convergence
        (fun p : ℝ≥0 × Ω ↦
          4 * (MR R) ^ 2 * (if (p.1 : WithTop ℝ≥0) ≤ ν R p.2 then σ p.1 p.2 else 0) ^ 2)
        (fun n ↦ by
          rw [timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc]
          exact (((hH_step_cut_bi R n).memLp T).sub
            ((hH_cut_bi R).memLp T)).aestronglyMeasurable.pow 2)
        (by
          rw [timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc]
          exact ((hν_bi R).memLp T).integrable_sq.const_mul _)
        (fun n ↦ .of_forall fun ⟨s, ω⟩ ↦ ?_) ?_
      · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        dsimp only [H_step_cut, H_cut]; by_cases hsT : s ≤ T
        · simp only [hsT, ↓reduceIte, ← sub_mul, mul_pow]
          have h1 := hclamp_abs (hMR0 R) (deriv (f (leftStepClock T (n + 1) s : ℝ)) (Y s ω))
          have h2 := hclamp_abs (hMR0 R) (deriv (f (s : ℝ)) (Y s ω))
          have hd : |clamp (MR R) (deriv (f (leftStepClock T (n + 1) s : ℝ)) (Y s ω)) -
              clamp (MR R) (deriv (f (s : ℝ)) (Y s ω))| ≤ 2 * MR R :=
            (abs_sub _ _).trans (by linarith)
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          nlinarith [sq_abs (clamp (MR R) (deriv (f (leftStepClock T (n + 1) s : ℝ)) (Y s ω)) -
            clamp (MR R) (deriv (f (s : ℝ)) (Y s ω))), abs_nonneg (clamp (MR R)
            (deriv (f (leftStepClock T (n + 1) s : ℝ)) (Y s ω)) -
            clamp (MR R) (deriv (f (s : ℝ)) (Y s ω)))]
        · simp only [hsT, ↓reduceIte, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow]
          positivity
      · have hmem : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), p.1 ∈ Set.Ioc 0 T := by
          rw [timeMeasure_def, ← nnvolume_def]
          exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
        refine hmem.mono fun ⟨s, ω⟩ hs ↦ ?_
        dsimp only [H_step_cut, H_cut] at hs ⊢
        simp only [hs.2, ↓reduceIte, ← sub_mul]
        have hlim1 : Tendsto (fun n ↦ deriv (f (leftStepClock T (n + 1) s : ℝ)) (Y s ω))
            atTop (𝓝 (deriv (f (s : ℝ)) (Y s ω))) :=
          (hfy_cont.tendsto ((s : ℝ), Y s ω)).comp
            ((tendsto_leftStepClock hs).prodMk_nhds tendsto_const_nhds)
        have hlim2 := (((hclamp_cont R).tendsto (deriv (f (s : ℝ)) (Y s ω))).comp hlim1
          |>.sub_const (clamp (MR R) (deriv (f (s : ℝ)) (Y s ω)))
          |>.mul_const (if (s : WithTop ℝ≥0) ≤ ν R ω then σ s ω else 0)).pow 2
        simpa using hlim2
    refine (MeasureTheory.tendsto_eLpNorm_two_zero_of_tendsto_integral_sq
      (fun n ↦ (hW.memLp_itoIntegral hY.ae_continuous_W (hH_step_cut_bi R n) T).sub
        (hW.memLp_itoIntegral hY.ae_continuous_W (hH_cut_bi R) T)) ?_)
    refine hprod_lim.congr fun n ↦ ?_
    have hiso := hW.integral_sq_itoIntegral hY.ae_continuous_W
      ((hH_step_cut_bi R n).add ((hH_cut_bi R).const_mul (-1))) T
    simp only [neg_one_mul, ← sub_eq_add_neg] at hiso; rw [← hiso]
    refine integral_congr_ae <| (hW.itoIntegral_sub_indist hY.ae_continuous_W
      (hH_step_cut_bi R n) (hH_cut_bi R)).mono fun ω h ↦ ?_
    have h1 := h T; simp only [Pi.sub_apply] at h1 ⊢
    change hW.itoIntegral (H_step_cut R n - H_cut R) T ω ^ 2 = _; rw [h1]
  choose φ hφ hIto_ae using fun R : ℕ ↦ (tendstoInMeasure_of_tendsto_eLpNorm
    (OfNat.ofNat_ne_zero 2) (hIto_L2 R)).exists_seq_tendsto_ae
  have hH_all_loc :
      LocallyBrownianIntegrable ℱ P (fun s ω ↦ deriv (f (s : ℝ)) (Y s ω) * σ s ω) := by
    refine ⟨(hfy_cont.comp_stronglyMeasurable hty_pred).mul
      hY.locallyBrownianIntegrable_diff.isStronglyPredictable, ?_⟩
    filter_upwards [hY.ae_continuous_X, hY.locallyBrownianIntegrable_diff.ae_memLp] with ω hcY hm S
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hfy_cont.comp (NNReal.continuous_coe.prodMk hcY)).continuousOn (s := Set.Icc 0 S))
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
    have hm' : MemLp (fun s ↦ σ s ω) 2 (nnvolume.restrict (Set.Ioc 0 S)) := by
      simpa only [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] using hm S
    refine (hm'.const_mul (max B 0)).mono
      (((hfy_cont.comp (NNReal.continuous_coe.prodMk hcY)).measurable.aestronglyMeasurable).mul
        hm'.aestronglyMeasurable) ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
    have hb : |deriv (f (s : ℝ)) (Y s ω)| ≤ B := by
      simpa [Real.norm_eq_abs] using hB s ⟨zero_le, hs.2⟩
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right B 0)]
    exact mul_le_mul_of_nonneg_right (hb.trans (le_max_left _ _)) (abs_nonneg _)
  have hH_step_loc (n : ℕ) : LocallyBrownianIntegrable ℱ P (fun s ω ↦ if s ∈ Set.Ioc 0 T then
      deriv (f (leftStepClock T (n + 1) s : ℝ)) (Y s ω) * σ s ω else 0) := by
    let m := n + 1; have hm : m ≠ 0 := Nat.succ_ne_zero n
    have heq : (fun s ω ↦ if s ∈ Set.Ioc 0 T then
        deriv (f (leftStepClock T m s : ℝ)) (Y s ω) * σ s ω else 0) =
        ∑ i ∈ Finset.range m, fun s ω ↦
          if s ∈ Set.Ioc (uniformGrid T m i) (uniformGrid T m (i + 1)) then
            deriv (f (uniformGrid T m i : ℝ)) (Y s ω) * σ s ω else 0 := by
      ext s ω; by_cases hs : s ∈ Set.Ioc 0 T
      · obtain ⟨i, hi, hsi, huniq⟩ := existsUnique_uniformGrid_Ioc hm hs
        simp only [hs, ↓reduceIte, leftStepClock_eq_of_mem hm hi hsi, Finset.sum_apply]
        rw [Finset.sum_eq_single i
          (fun j hj hne ↦ by
            have hnot : s ∉ Set.Ioc (uniformGrid T m j) (uniformGrid T m (j + 1)) :=
              fun hsj ↦ hne (huniq j (Finset.mem_range.mp hj) hsj)
            simp only [hnot, ↓reduceIte])
          (fun hm' ↦ absurd (Finset.mem_range.mpr hi) hm')]
        simp only [hsi, ↓reduceIte]
      · simp only [hs, ↓reduceIte, Finset.sum_apply]
        refine (Finset.sum_eq_zero fun i hi ↦ ?_).symm
        have hnot : s ∉ Set.Ioc (uniformGrid T m i) (uniformGrid T m (i + 1)) := fun hsi ↦ hs
          ⟨(uniformGrid_zero T m ▸ uniformGrid_mono T m (Nat.zero_le i)).trans_lt hsi.1,
            hsi.2.trans (uniformGrid_le_self T hm (Nat.succ_le_of_lt (Finset.mem_range.mp hi)))⟩
        simp only [hnot, ↓reduceIte]
    rw [heq]; refine Finset.sum_induction (p := LocallyBrownianIntegrable ℱ P) _
      (fun _ _ ha hb ↦ ha.add hb) ⟨stronglyMeasurable_const, .of_forall fun _ _ ↦ MemLp.zero⟩
      fun i hi ↦ hloc_ite _ _ (uniformGrid T m i)
        (uniformGrid_le_self T hm (Nat.le_of_lt (Finset.mem_range.mp hi)))
  have hgood (R : ℕ) : ∀ᵐ ω ∂P,
      ((∀ s ∈ Set.Ioc 0 T, deriv (f (s : ℝ)) (Y s ω) * σ s ω = H_cut R s ω) →
        hW.localItoIntegral (fun s ω' ↦ deriv (f (s : ℝ)) (Y s ω') * σ s ω') T ω =
          hW.itoIntegral (H_cut R) T ω) ∧
      (∀ k : ℕ,
        ((∀ s ∈ Set.Ioc 0 T, (if s ∈ Set.Ioc 0 T then
            deriv (f (leftStepClock T (φ R k + 1) s : ℝ)) (Y s ω) * σ s ω else 0) =
            H_step_cut R (φ R k) s ω) →
          hW.localItoIntegral (fun s ω' ↦ if s ∈ Set.Ioc 0 T then
            deriv (f (leftStepClock T (φ R k + 1) s : ℝ)) (Y s ω') * σ s ω' else 0) T ω =
            hW.itoIntegral (H_step_cut R (φ R k)) T ω) ∧
        f (T : ℝ) (Y T ω) - f 0 (Y 0 ω) =
          (∫ s in Set.Ioc 0 T,
            (deriv (fun r ↦ f r (Y (rightStepClock T (φ R k + 1) s) ω)) (s : ℝ) +
              deriv (f (leftStepClock T (φ R k + 1) s : ℝ)) (Y s ω) * μ s ω +
              (1 / 2) * deriv (deriv (f (leftStepClock T (φ R k + 1) s : ℝ))) (Y s ω) * (σ s ω) ^ 2)
            ∂nnvolume) +
          hW.localItoIntegral (fun s ω' ↦ if s ∈ Set.Ioc 0 T then
            deriv (f (leftStepClock T (φ R k + 1) s : ℝ)) (Y s ω') * σ s ω' else 0) T ω) ∧
      Tendsto (fun k ↦ hW.itoIntegral (H_step_cut R (φ R k)) T ω) atTop
        (𝓝 (hW.itoIntegral (H_cut R) T ω)) := by
    filter_upwards [hW.localItoIntegral_eq_itoIntegral_on_event_ae hY.ae_continuous_W hH_all_loc
        (hH_cut_bi R) T,
      ae_all_iff.mpr fun k ↦ hW.localItoIntegral_eq_itoIntegral_on_event_ae hY.ae_continuous_W
        (hH_step_loc (φ R k)) (hH_step_cut_bi R (φ R k)) T,
      ae_all_iff.mpr fun k ↦ hdisc (φ R k), hIto_ae R] with ω h1 h2 h3 h4
    exact ⟨h1, fun k ↦ ⟨h2 k, h3 k⟩, h4⟩
  filter_upwards [ae_all_iff.mpr hgood, hν_loc.1.2, hY.ae_continuous_X,
    hY.ae_integrableOn_drift, hY.locallyBrownianIntegrable_diff.ae_integrableOn_sq] with
    ω hgoodω hνω hcYω hdriftω hsqω
  obtain ⟨R₁, hR₁⟩ :=
    Filter.eventually_atTop.mp (hνω.eventually (Ioi_mem_nhds (WithTop.coe_lt_top T)))
  obtain ⟨C, hC⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hcYω.continuousOn (s := Set.Icc 0 T))
  obtain ⟨R₂, hR₂⟩ := exists_nat_ge (max C 0)
  let R := max R₁ R₂
  have hT_le_ν : (T : WithTop ℝ≥0) ≤ ν R ω := (hR₁ R (le_max_left R₁ R₂)).le
  have hY_le_R : ∀ s ∈ Set.Icc (0 : ℝ≥0) T, |Y s ω| ≤ R := fun s hs ↦
    ((by simpa [Real.norm_eq_abs] using hC s hs : |Y s ω| ≤ C).trans (le_max_left _ _)).trans
      (hR₂.trans (Nat.cast_le.mpr (le_max_right R₁ R₂)))
  obtain ⟨hloc_all, hstep_all, hlim_ito⟩ := hgoodω R
  have heq_all : hW.localItoIntegral (fun s ω' ↦ deriv (f (s : ℝ)) (Y s ω') * σ s ω') T ω =
      hW.itoIntegral (H_cut R) T ω := hloc_all fun s hs ↦ by
    have hbd := (hMR_le R (s : ℝ) ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr hs.2⟩ (Y s ω)
      (abs_le.mp (hY_le_R s (Set.Ioc_subset_Icc_self hs)))).2.1
    have hνs : (s : WithTop ℝ≥0) ≤ ν R ω := (WithTop.coe_le_coe.mpr hs.2).trans hT_le_ν
    simp only [H_cut, hs.2, hclamp_eq hbd]; split_ifs <;> simp_all
  have heq_step (k : ℕ) :
      hW.localItoIntegral (fun s ω' ↦ if s ∈ Set.Ioc 0 T then
        deriv (f (leftStepClock T (φ R k + 1) s : ℝ)) (Y s ω') * σ s ω' else 0) T ω =
      hW.itoIntegral (H_step_cut R (φ R k)) T ω := (hstep_all k).1 fun s hs ↦ by
    have hclk := leftStepClock_mem_Icc (Nat.succ_ne_zero (φ R k)) hs
    have hbd := (hMR_le R (leftStepClock T (φ R k + 1) s : ℝ)
      ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr hclk.2⟩ (Y s ω)
      (abs_le.mp (hY_le_R s (Set.Ioc_subset_Icc_self hs)))).2.1
    have hνs : (s : WithTop ℝ≥0) ≤ ν R ω := (WithTop.coe_le_coe.mpr hs.2).trans hT_le_ν
    simp only [H_step_cut, hs, hs.2, hclamp_eq hbd]; split_ifs <;> simp_all
  have hlim_drift : Tendsto (fun k ↦ ∫ s in Set.Ioc 0 T,
        (deriv (fun r ↦ f r (Y (rightStepClock T (φ R k + 1) s) ω)) (s : ℝ) +
          deriv (f (leftStepClock T (φ R k + 1) s : ℝ)) (Y s ω) * μ s ω +
          (1 / 2) * deriv (deriv (f (leftStepClock T (φ R k + 1) s : ℝ))) (Y s ω) * (σ s ω) ^ 2)
        ∂nnvolume) atTop
      (𝓝 (∫ s in Set.Ioc 0 T, (deriv (fun r ↦ f r (Y s ω)) (s : ℝ) +
        deriv (f (s : ℝ)) (Y s ω) * μ s ω +
        (1 / 2) * deriv (deriv (f (s : ℝ))) (Y s ω) * (σ s ω) ^ 2) ∂nnvolume)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun s : ℝ≥0 ↦ MR R + MR R * |μ s ω| + (1 / 2) * MR R * (σ s ω) ^ 2) (fun k ↦ ?_)
      ((((integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := MR R)).add
        ((hdriftω T).norm.const_mul (MR R))).add
        ((hsqω T).const_mul ((1 / 2) * MR R))).congr_fun
        (fun s _ ↦ by simp [Real.norm_eq_abs]) measurableSet_Ioc)
      (fun k ↦ (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
    · have hmr : Measurable (rightStepClock T (φ R k + 1)) :=
        Finset.measurable_fun_sum _ fun _ _ ↦ measurable_const.indicator measurableSet_Ioc
      have hml := NNReal.continuous_coe.measurable.comp (measurable_leftStepClock T (φ R k + 1))
      exact (((hft_cont.measurable.comp (NNReal.continuous_coe.measurable.prodMk
        (hcYω.measurable.comp hmr))).aestronglyMeasurable).add
        (((hfy_cont.measurable.comp (hml.prodMk hcYω.measurable)).aestronglyMeasurable).mul
          (hdriftω T).aestronglyMeasurable)).add
        (((hfyy_cont.measurable.comp (hml.prodMk hcYω.measurable)).aestronglyMeasurable.const_mul
          (1 / 2)).mul (hsqω T).aestronglyMeasurable)
    · have hclk_l := leftStepClock_mem_Icc (Nat.succ_ne_zero (φ R k)) hs
      have hclk_r := rightStepClock_mem_Icc (Nat.succ_ne_zero (φ R k)) hs
      have hb1 := (hMR_le R (s : ℝ) ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr hs.2⟩
        (Y (rightStepClock T (φ R k + 1) s) ω) (abs_le.mp (hY_le_R _ hclk_r))).1
      have hb23 := hMR_le R (leftStepClock T (φ R k + 1) s : ℝ)
        ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr hclk_l.2⟩ (Y s ω)
        (abs_le.mp (hY_le_R s (Set.Ioc_subset_Icc_self hs)))
      rw [Real.norm_eq_abs]
      refine (abs_add_le
        (deriv (fun r ↦ f r (Y (rightStepClock T (φ R k + 1) s) ω)) (s : ℝ) +
          deriv (f (leftStepClock T (φ R k + 1) s : ℝ)) (Y s ω) * μ s ω)
        ((1 / 2) * deriv (deriv (f (leftStepClock T (φ R k + 1) s : ℝ))) (Y s ω) *
          (σ s ω) ^ 2)).trans ?_
      refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
        abs_of_nonneg (sq_nonneg (σ s ω))]
      nlinarith [abs_nonneg (μ s ω), sq_nonneg (σ s ω)]
    · have hl := (tendsto_leftStepClock hs).comp (hφ R).tendsto_atTop
      have hr := (tendsto_rightStepClock hs).comp (hφ R).tendsto_atTop
      have hyr := (hcYω.tendsto s).comp (NNReal.tendsto_coe.mp hr)
      exact (((hft_cont.tendsto ((s : ℝ), Y s ω)).comp (tendsto_const_nhds.prodMk_nhds hyr)).add
        (((hfy_cont.tendsto ((s : ℝ), Y s ω)).comp (hl.prodMk_nhds tendsto_const_nhds)).mul_const
          (μ s ω))).add ((((hfyy_cont.tendsto ((s : ℝ), Y s ω)).comp
        (hl.prodMk_nhds tendsto_const_nhds)).const_mul (1 / 2)).mul_const ((σ s ω) ^ 2))
  have hconst_seq : (fun _ : ℕ ↦ f (T : ℝ) (Y T ω) - f 0 (Y 0 ω)) =
      fun k ↦ (∫ s in Set.Ioc 0 T,
          (deriv (fun r ↦ f r (Y (rightStepClock T (φ R k + 1) s) ω)) (s : ℝ) +
            deriv (f (leftStepClock T (φ R k + 1) s : ℝ)) (Y s ω) * μ s ω +
            (1 / 2) * deriv (deriv (f (leftStepClock T (φ R k + 1) s : ℝ))) (Y s ω) * (σ s ω) ^ 2)
          ∂nnvolume) + hW.itoIntegral (H_step_cut R (φ R k)) T ω := by
    ext k; rw [← heq_step k]; exact (hstep_all k).2
  exact tendsto_nhds_unique (hconst_seq ▸ tendsto_const_nhds) (hlim_drift.add (heq_all ▸ hlim_ito))

end Papers.arxiv_2501_02396
end
