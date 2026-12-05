module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xin Chen, Jiameng Lyu, Shilin Yuan, Yuan Zhou, "Learning When to Restart: Nonstationary Newsvendor
from Uncensored to Censored Demand", arXiv:2509.18709 (v1), https://arxiv.org/abs/2509.18709.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Papers.arxiv_2509_18709.LowerBoundGeneral

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# MinSep Lower Bounds Base: Instance Classes, Helpers, and Smooth Sinusoidal Reduction

Instance classes `IsMinSepInstanceS`/`IsMinSepInstanceV`, `[0, 1]` measure/calculus helpers,
and the smooth sinusoidal family (`lbSinMeasure`, `sinBatchDist`) for the TV lower bound in
`\label{thm:lb-str}` (`arXiv:2509.18709v1`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_18709

/-! ### 1. Global Minimal Separation Instance Classes -/
section MinSepInstances

/-- Continuous-CDF `T`-period demand distribution class on `[0, xBar]` satisfying `α`-global
minimal separation in every period `t < T` and switch-number budget `S`. -/
def IsMinSepInstanceS (T : ℕ) (xBar α : ℝ) (S : ℕ) (G : ℕ → Measure ℝ) : Prop :=
  IsContinuousInstanceS T xBar S G ∧ ∀ t < T, IsGlobalMinSep α xBar (G t)

theorem isMinSepInstanceS_def (T : ℕ) (xBar α : ℝ) (S : ℕ) (G : ℕ → Measure ℝ) :
    IsMinSepInstanceS T xBar α S G =
      (IsContinuousInstanceS T xBar S G ∧ ∀ t < T, IsGlobalMinSep α xBar (G t)) := rfl

@[simp, grind =]
theorem isMinSepInstanceS_iff {T : ℕ} {xBar α : ℝ} {S : ℕ} {G : ℕ → Measure ℝ} :
    IsMinSepInstanceS T xBar α S G ↔
      IsContinuousInstanceS T xBar S G ∧ ∀ t < T, IsGlobalMinSep α xBar (G t) := Iff.rfl

/-- Continuous-CDF `T`-period demand distribution class on `[0, xBar]` satisfying `α`-global
minimal separation in every period `t < T` and total-variation budget `V`. -/
def IsMinSepInstanceV (T : ℕ) (xBar α : ℝ) (V : ℝ) (G : ℕ → Measure ℝ) : Prop :=
  IsContinuousInstanceV T xBar V G ∧ ∀ t < T, IsGlobalMinSep α xBar (G t)

theorem isMinSepInstanceV_def (T : ℕ) (xBar α : ℝ) (V : ℝ) (G : ℕ → Measure ℝ) :
    IsMinSepInstanceV T xBar α V G =
      (IsContinuousInstanceV T xBar V G ∧ ∀ t < T, IsGlobalMinSep α xBar (G t)) := rfl

@[simp, grind =]
theorem isMinSepInstanceV_iff {T : ℕ} {xBar α : ℝ} {V : ℝ} {G : ℕ → Measure ℝ} :
    IsMinSepInstanceV T xBar α V G ↔
      IsContinuousInstanceV T xBar V G ∧ ∀ t < T, IsGlobalMinSep α xBar (G t) := Iff.rfl

end MinSepInstances

/-! ### 2. Generic `[0, 1]` Density, Calculus, and Regret Helpers -/
section UnitIntervalHelpers

/-- Lebesgue measure restricted to `[0, 1]` is a probability measure. -/
theorem prob_unitIcc : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩

/-- Derivative of linear scalar multiplication `c * ·`. -/
private lemma hd_lin (c u : ℝ) : HasDerivAt (fun t : ℝ ↦ c * t) c u := by
  simpa only [mul_one] using (hasDerivAt_id' u).const_mul c

/-- Glued derivative across a threshold point. -/
theorem hd_ite {f g f' g' : ℝ → ℝ} {a : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hg : ∀ x, HasDerivAt g (g' x) x) (hv : f a = g a) (hd : f' a = g' a) (u : ℝ) :
    HasDerivAt (fun x ↦ if x ≤ a then f x else g x) (if u ≤ a then f' u else g' u) u := by
  rcases lt_trichotomy u a with hlt | rfl | hgt
  · rw [ite_eq_left hlt.le]
    exact (hf u).congr_of_eventuallyEq ((eventually_lt_nhds hlt).mono fun _ hx ↦ ite_eq_left hx.le)
  · rw [ite_eq_left le_rfl, ← hasDerivWithinAt_univ, ← @Set.Iic_union_Ici ℝ _ u]
    refine HasDerivWithinAt.union
      ((hf u).hasDerivWithinAt.congr (fun _ hx ↦ ite_eq_left hx) (ite_eq_left le_rfl))
      (((hg u).hasDerivWithinAt.congr_deriv hd.symm).congr (fun x hx ↦ by
        rcases eq_or_lt_of_le hx with rfl | hxa
        · rw [ite_eq_left le_rfl, hv]
        · rw [ite_eq_right (not_le.mpr hxa)]) ((ite_eq_left le_rfl).trans hv))
  · rw [ite_eq_right (not_le.mpr hgt)]
    exact (hg u).congr_of_eventuallyEq
      ((eventually_gt_nhds hgt).mono fun _ hx ↦ ite_eq_right (not_le.mpr hx))

/-- Five-piece glued derivative across four ordered knots. -/
theorem hd_five {f₁ f₂ f₃ f₄ f₅ f₁' f₂' f₃' f₄' f₅' : ℝ → ℝ} {a₁ a₂ a₃ a₄ : ℝ}
    (h12 : a₁ < a₂) (h23 : a₂ < a₃) (h34 : a₃ < a₄) (hf1 : ∀ x, HasDerivAt f₁ (f₁' x) x)
    (hf2 : ∀ x, HasDerivAt f₂ (f₂' x) x) (hf3 : ∀ x, HasDerivAt f₃ (f₃' x) x)
    (hf4 : ∀ x, HasDerivAt f₄ (f₄' x) x) (hf5 : ∀ x, HasDerivAt f₅ (f₅' x) x)
    (v1 : f₁ a₁ = f₂ a₁) (d1 : f₁' a₁ = f₂' a₁) (v2 : f₂ a₂ = f₃ a₂) (d2 : f₂' a₂ = f₃' a₂)
    (v3 : f₃ a₃ = f₄ a₃) (d3 : f₃' a₃ = f₄' a₃) (v4 : f₄ a₄ = f₅ a₄) (d4 : f₄' a₄ = f₅' a₄)
    (u : ℝ) : HasDerivAt (fun x ↦ if x ≤ a₁ then f₁ x else if x ≤ a₂ then f₂ x
        else if x ≤ a₃ then f₃ x else if x ≤ a₄ then f₄ x else f₅ x)
      (if u ≤ a₁ then f₁' u else if u ≤ a₂ then f₂' u
        else if u ≤ a₃ then f₃' u else if u ≤ a₄ then f₄' u else f₅' u) u :=
  hd_ite hf1 (hd_ite hf2 (hd_ite hf3 (hd_ite hf4 hf5 v4 d4) (by rw [ite_eq_left h34.le]; exact v3)
    (by rw [ite_eq_left h34.le]; exact d3)) (by rw [ite_eq_left h23.le]; exact v2)
    (by rw [ite_eq_left h23.le]; exact d2)) (by rw [ite_eq_left h12.le]; exact v1)
    (by rw [ite_eq_left h12.le]; exact d1) u

/-- Rewrites integral over `volume.restrict (Icc 0 1)` as `0..1` interval integral. -/
private lemma int_unitIcc {g : ℝ → ℝ} :
    ∫ x, g x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) = ∫ x in (0 : ℝ)..1, g x := by
  rw [intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc]

/-- Density-measure probability, support, continuous CDF, and `1/2`-min-sep properties. -/
theorem densityMeasure_props {f : ℝ → ℝ} (hfc : Continuous f)
    (hf_low : ∀ x ∈ Set.Icc (0 : ℝ) 1, (1 / 2 : ℝ) ≤ f x) (hf1 : ∫ x in (0 : ℝ)..1, f x = 1) :
    let μ := (volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity fun x ↦ ENNReal.ofReal (f x)
    IsProbabilityMeasure μ ∧ μ (Set.Icc 0 1)ᶜ = 0 ∧ Continuous (cdf μ) ∧
      IsGlobalMinSep (1 / 2) 1 μ ∧ ∀ y ∈ Set.Icc (0 : ℝ) 1, cdf μ y = ∫ x in (0 : ℝ)..y, f x := by
  intro μ; have _ := prob_unitIcc
  have hnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x := fun x hx ↦ by linarith [hf_low x hx]
  have hp : IsProbabilityMeasure μ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hfc.integrableOn_Icc
        ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ hnn x hx),
      int_unitIcc, hf1, ENNReal.ofReal_one]⟩
  have hs : μ (Set.Icc 0 1)ᶜ = 0 := by
    rw [withDensity_apply _ measurableSet_Icc.compl,
      Measure.restrict_restrict measurableSet_Icc.compl, Set.compl_inter_self,
      Measure.restrict_empty, lintegral_zero_measure]
  have hcIcc : ∀ y ∈ Set.Icc (0 : ℝ) 1, cdf μ y = ∫ x in (0 : ℝ)..y, f x := fun y hy ↦ by
    have hr : (volume.restrict (Set.Icc (0 : ℝ) 1)).restrict (Set.Iic y) =
        volume.restrict (Set.Icc 0 y) := by
      rw [Measure.restrict_restrict measurableSet_Iic]; congr 1; ext u
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      exact ⟨fun ⟨a, b, _⟩ ↦ ⟨b, a⟩, fun ⟨a, b⟩ ↦ ⟨b, a, b.trans hy.2⟩⟩
    rw [cdf_eq_real, measureReal_def, withDensity_apply _ measurableSet_Iic, hr,
      ← ofReal_integral_eq_lintegral_ofReal hfc.integrableOn_Icc
        ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ hnn x ⟨hx.1, hx.2.trans hy.2⟩),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun x hx ↦
        hnn x ⟨hx.1, hx.2.trans hy.2⟩),
      ← restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le hy.1]
  have hceq : ∀ y : ℝ, cdf μ y = ∫ x in (0 : ℝ)..max 0 (min 1 y), f x := fun y ↦ by
    rcases lt_or_ge y 0 with hy0 | hy0
    · have hz : μ (Set.Iic y) = 0 := measure_mono_null (fun u hu ↦ by
        simp only [Set.mem_Iic, Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hu ⊢
        exact Or.inl (lt_of_le_of_lt hu hy0)) hs
      rw [cdf_eq_real, measureReal_def, hz, ENNReal.toReal_zero,
        min_eq_right (hy0.le.trans zero_le_one), max_eq_left hy0.le, intervalIntegral.integral_same]
    · rcases le_or_gt y 1 with hy1 | hy1
      · rw [min_eq_right hy1, max_eq_right hy0]; exact hcIcc y ⟨hy0, hy1⟩
      · have hc : μ (Set.Iic y)ᶜ = 0 := measure_mono_null (fun u hu ↦ by
          simp only [Set.mem_compl_iff, Set.mem_Iic, not_le, Set.mem_Icc, not_and_or] at hu ⊢
          exact Or.inr (hy1.trans hu)) hs
        rw [cdf_eq_real, measureReal_def, (prob_compl_eq_zero_iff measurableSet_Iic).mp hc,
          ENNReal.toReal_one, min_eq_left hy1.le, max_eq_right zero_le_one, hf1]
  have hFd : ∀ y : ℝ, HasDerivAt (fun z ↦ ∫ x in (0 : ℝ)..z, f x) (f y) y := fun y ↦
    intervalIntegral.integral_hasDerivAt_right (hfc.intervalIntegrable 0 y)
      hfc.stronglyMeasurable.stronglyMeasurableAtFilter hfc.continuousAt
  have hcc : Continuous (cdf μ) := by
    have hFc : Continuous (fun z : ℝ ↦ ∫ x in (0 : ℝ)..z, f x) :=
      continuous_iff_continuousAt.mpr fun y ↦ (hFd y).continuousAt
    rw [show (cdf μ : ℝ → ℝ) = fun y ↦ ∫ x in (0 : ℝ)..max 0 (min 1 y), f x from funext hceq]
    fun_prop
  refine ⟨hp, hs, hcc, ⟨by norm_num, zero_lt_one, hs, hcc, fun y hy ↦ ?_⟩, hcIcc⟩
  have hd' := (hFd y).hasDerivWithinAt.congr (fun z hz ↦ hcIcc z hz) (hcIcc y hy)
  exact ⟨hd'.differentiableWithinAt,
    (hf_low y hy).trans_eq (hd'.derivWithin (uniqueDiffOn_Icc zero_lt_one y hy)).symm⟩

/-- Product of `withDensity` measures as `withDensity` of product density. -/
theorem pi_withDensity_ofReal {ι : Type*} [Fintype ι] {X : Type*} [MeasurableSpace X]
    (μ₀ : Measure X) [IsFiniteMeasure μ₀] (f : ι → X → ℝ) (hm : ∀ i, Measurable (f i))
    (hnn : ∀ i x, 0 ≤ f i x) (hbd : ∀ i x, f i x ≤ 2) :
    Measure.pi (fun i ↦ μ₀.withDensity fun x ↦ ENNReal.ofReal (f i x)) =
      (Measure.pi fun _ : ι ↦ μ₀).withDensity fun x ↦ ENNReal.ofReal (∏ i, f i (x i)) := by
  have hi : ∀ i, Integrable (f i) μ₀ := fun i ↦ Integrable.of_bound (hm i).aestronglyMeasurable 2
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hnn i x)]; exact hbd i x)
  have hf : ∀ i, IsFiniteMeasure (μ₀.withDensity fun x ↦ ENNReal.ofReal (f i x)) := fun i ↦ ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hbd i x)).trans_lt
      (by simp [ENNReal.mul_lt_top])⟩
  refine Measure.pi_eq fun s hs ↦ ?_; rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hfac : ∀ i, (μ₀.withDensity fun x ↦ ENNReal.ofReal (f i x)) (s i) =
      ENNReal.ofReal (∫ x, (s i).indicator (f i) x ∂μ₀) := fun i ↦ by
    have hind : (fun x ↦ ENNReal.ofReal ((s i).indicator (f i) x)) =
        (s i).indicator (fun x ↦ ENNReal.ofReal (f i x)) := by
      ext x; by_cases hx : x ∈ s i <;> simp [hx]
    rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i), ← hind,
      ← ofReal_integral_eq_lintegral_ofReal ((hi i).indicator (hs i))
        (ae_of_all _ fun x ↦ Set.indicator_nonneg (fun y _ ↦ hnn i y) x)]
  have hpi : (fun x : ι → X ↦ ENNReal.ofReal ((Set.univ.pi s).indicator
      (fun y ↦ ∏ i, f i (y i)) x)) =
      (Set.univ.pi s).indicator (fun x ↦ ENNReal.ofReal (∏ i, f i (x i))) := by
    ext x; by_cases hx : x ∈ Set.univ.pi s <;> simp [hx]
  simp_rw [hfac]
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ integral_nonneg fun x ↦
      Set.indicator_nonneg (fun y _ ↦ hnn i y) x, ← integral_fintype_prod_eq_prod,
    ← lintegral_indicator (MeasurableSet.univ_pi hs), ← hpi,
    ← ofReal_integral_eq_lintegral_ofReal ((Integrable.fintype_prod hi).indicator
      (MeasurableSet.univ_pi hs)) (ae_of_all _ fun x ↦
        Set.indicator_nonneg (fun y _ ↦ Finset.prod_nonneg fun i _ ↦ hnn i (y i)) x)]
  congr 1; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ Set.univ.pi s
  · rw [Set.indicator_of_mem hx]
    exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hx i trivial) _).symm
  · rw [Set.indicator_of_notMem hx]
    obtain ⟨i₀, hi₀⟩ := by simpa only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall]
      using hx
    exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm

/-- Continuity of unit-interval newsvendor cost `newsvendorCost 1 1 μ`. -/
theorem cont_cost_unit {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc 0 1)ᶜ = 0) : Continuous (newsvendorCost 1 1 μ) := by
  rw [Metric.continuous_iff]; intro x ε hε; refine ⟨ε / 3, by positivity, fun y hy ↦ ?_⟩
  rw [Real.dist_eq, newsvendorCost_def, newsvendorCost_def,
    ← integral_sub (integrable_newsvendorLoss hsupp y) (integrable_newsvendorLoss hsupp x),
    ← Real.norm_eq_abs]
  have hbd : ‖∫ d, newsvendorLoss 1 1 y d - newsvendorLoss 1 1 x d ∂μ‖ ≤ 2 * |y - x| :=
    (norm_integral_le_integral_norm _).trans <| (integral_mono
      ((integrable_newsvendorLoss hsupp y).sub (integrable_newsvendorLoss hsupp x)).norm
      (integrable_const (2 * |y - x|)) fun d ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_newsvendorLoss_sub_le zero_le_one zero_le_one y x d).trans_eq
          (by norm_num)).trans_eq (by simp [integral_const, probReal_univ])
  rw [Real.dist_eq] at hy; linarith

/-- Pointwise upper bound `newsvendorCost 1 1 μ x ≤ 2` on `[0, 1]`. -/
theorem cost_le_two {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc 0 1)ᶜ = 0) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    newsvendorCost 1 1 μ x ≤ 2 :=
  (integral_mono_ae (integrable_newsvendorLoss hsupp x) (integrable_const 2)
    ((ae_iff.mpr hsupp).mono fun _ hd ↦ (newsvendorLoss_le_of_mem_Icc zero_le_one zero_le_one hx
      hd).trans_eq (by norm_num))).trans_eq (by simp [integral_const, probReal_univ])

/-- Integrability of clamped per-step newsvendor regret on `[0, 1]`. -/
theorem integrable_clamped_unit {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc 0 1)ᶜ = 0) {f : α → ℝ} (hf : Measurable f) :
    Integrable (fun a ↦
      newsvendorCost 1 1 μ (clampOrder 1 (f a)) - optNewsvendorCost 1 1 1 μ) P := by
  refine Integrable.of_bound (((cont_cost_unit hsupp).measurable.comp
    ((measurable_clampOrder 1).comp hf)).sub measurable_const).aestronglyMeasurable 2
    (ae_of_all _ fun a ↦ ?_)
  have h1 := optNewsvendorCost_le zero_le_one zero_le_one μ (clampOrder_mem_Icc zero_le_one (f a))
  have h2 := optNewsvendorCost_nonneg zero_le_one zero_le_one zero_le_one μ
  have h3 := cost_le_two hsupp (clampOrder_mem_Icc zero_le_one (f a))
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h1)]; linarith

/-- Uniform regret bound `expectedDynamicRegret 1 1 1 T π G ≤ 2 * T`. -/
theorem regret_le_bound_unit {T : ℕ} (π : CausalPolicy T) {G : ℕ → Measure ℝ}
    (hp : ∀ t < T, IsProbabilityMeasure (G t)) (hs : ∀ t < T, G t (Set.Icc 0 1)ᶜ = 0) :
    expectedDynamicRegret 1 1 1 T π G ≤ (T : ℝ) * 2 := by
  have _ : ∀ i : Fin T, IsProbabilityMeasure (G i.val) := fun i ↦ hp i.val i.isLt
  rw [expectedDynamicRegret_def]
  refine (Finset.sum_le_sum (g := fun _ ↦ (2 : ℝ)) fun t _ ↦ ?_).trans_eq (by simp)
  refine (integral_mono (integrable_clamped_unit (hs t.val t.isLt)
      ((π.measurable_decide t).comp (measurable_historyPrefix t)))
    (integrable_const 2) fun ω ↦ ?_).trans_eq (by simp [integral_const, probReal_univ])
  have h2 := optNewsvendorCost_nonneg zero_le_one zero_le_one zero_le_one (G t.val)
  have h3 := cost_le_two (hs t.val t.isLt)
    (clampOrder_mem_Icc zero_le_one (π.decide t (historyPrefix t ω)))
  dsimp only [Function.comp_apply]; linarith

/-- Nonnegativity of `expectedDynamicRegret 1 1 1 T π G`. -/
theorem regret_nonneg_unit {T : ℕ} (π : CausalPolicy T) (G : ℕ → Measure ℝ) :
    0 ≤ expectedDynamicRegret 1 1 1 T π G := by
  rw [expectedDynamicRegret_def]; exact Finset.sum_nonneg fun t _ ↦ integral_nonneg fun ω ↦
    sub_nonneg.mpr
      (optNewsvendorCost_le zero_le_one zero_le_one _ (clampOrder_mem_Icc zero_le_one _))

/-- Upper boundedness of deterministic policy regret over `[0, 1]` instances. -/
theorem bddAbove_regret_unit {T : ℕ} (P : (ℕ → Measure ℝ) → Prop)
    (hP : ∀ G, P G → ∀ t < T, IsProbabilityMeasure (G t) ∧ G t (Set.Icc 0 1)ᶜ = 0)
    (π : CausalPolicy T) :
    BddAbove (Set.range fun G : {G // P G} ↦ expectedDynamicRegret 1 1 1 T π G.1) :=
  ⟨(T : ℝ) * 2, fun _ ⟨G, hG⟩ ↦ hG ▸ regret_le_bound_unit π
    (fun t ht ↦ (hP G.1 G.2 t ht).1) (fun t ht ↦ (hP G.1 G.2 t ht).2)⟩

/-- Upper boundedness of randomized policy regret over `[0, 1]` instances. -/
theorem bddAbove_regretRand_unit {T : ℕ} (P : (ℕ → Measure ℝ) → Prop)
    (hP : ∀ G, P G → ∀ t < T, IsProbabilityMeasure (G t) ∧ G t (Set.Icc 0 1)ᶜ = 0)
    {Ω : Type*} [MeasurableSpace Ω] (ρ : RandCausalPolicy Ω T) :
    BddAbove (Set.range fun G : {G // P G} ↦ expectedDynamicRegretRand 1 1 1 T ρ G.1) := by
  have _ := ρ.isProb_seed; refine ⟨(T : ℝ) * 2, ?_⟩; rintro _ ⟨G, rfl⟩; dsimp only
  rw [expectedDynamicRegret_randCausal_eq zero_le_one zero_le_one zero_le_one ρ
    (fun t ht ↦ (hP G.1 G.2 t ht).1) (fun t ht ↦ (hP G.1 G.2 t ht).2)]
  exact (integral_mono_of_nonneg (ae_of_all _ fun u ↦ regret_nonneg_unit _ _)
    (integrable_const _) (ae_of_all _ fun u ↦ regret_le_bound_unit (ρ.fixSeed u)
      (fun t ht ↦ (hP G.1 G.2 t ht).1) (fun t ht ↦ (hP G.1 G.2 t ht).2))).trans_eq
    (by simp [integral_const, probReal_univ])

/-- Hypercube average over `{0, 1}^K` is bounded above by the supremum over `P`. -/
theorem avg_le_ciSup_unit {K : ℕ} {α : Type*} (P : α → Prop) (f : α → ℝ)
    (hbdd : BddAbove (Set.range fun g : {x // P x} ↦ f g.1))
    (g : (Fin K → Bool) → α) (hg : ∀ σ, P (g σ)) :
    ((2 ^ K : ℕ) : ℝ)⁻¹ * ∑ σ : Fin K → Bool, f (g σ) ≤ ⨆ x : {x // P x}, f x.1 :=
  (inv_mul_le_iff₀ (by positivity : (0 : ℝ) < ((2 ^ K : ℕ) : ℝ))).mpr <|
    (Finset.sum_le_sum fun σ _ ↦ le_ciSup hbdd ⟨g σ, hg σ⟩).trans_eq
      (by simp [Finset.sum_const, Fintype.card_bool, Fintype.card_fin])

/-- Restricts unconstrained causal policies to `[0, 1]`-valued causal policies. -/
theorem mem_Icc_minimax_ge {T : ℕ} (P : (ℕ → Measure ℝ) → Prop) {L : ℝ}
    (hP : ∀ G, P G → ∀ t < T, IsProbabilityMeasure (G t) ∧ G t (Set.Icc 0 1)ᶜ = 0)
    (hG₀ : ∃ G, P G)
    (hLB : L ≤ ⨅ π : CausalPolicy T, ⨆ G : {G // P G}, expectedDynamicRegret 1 1 1 T π G.1) :
    L ≤ ⨅ π : {π : CausalPolicy T // ∀ t hist, π.decide t hist ∈ Set.Icc (0 : ℝ) 1},
      ⨆ G : {G // P G}, ∑ t : Fin T, ∫ ω,
        (newsvendorCost 1 1 (G.1 t.val) (π.1.decide t (historyPrefix t ω)) -
          optNewsvendorCost 1 1 1 (G.1 t.val)) ∂(Measure.pi fun i : Fin T ↦ G.1 i.val) := by
  have _ : Nonempty {π : CausalPolicy T // ∀ t hist, π.decide t hist ∈ Set.Icc (0 : ℝ) 1} :=
    ⟨⟨{ decide := fun _ _ ↦ 0, measurable_decide := fun _ ↦ measurable_const },
      fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩⟩
  obtain ⟨G₀, hG₀⟩ := hG₀; refine le_ciInf fun π ↦ ?_
  rw [show (fun G : {G // P G} ↦ ∑ t : Fin T, ∫ ω,
      (newsvendorCost 1 1 (G.1 t.val) (π.1.decide t (historyPrefix t ω)) -
        optNewsvendorCost 1 1 1 (G.1 t.val)) ∂(Measure.pi fun i : Fin T ↦ G.1 i.val)) =
      fun G : {G // P G} ↦ expectedDynamicRegret 1 1 1 T π.1 G.1 from
    funext fun G ↦ (expectedDynamicRegret_eq_of_mem_Icc π.2 G.1).symm]
  exact hLB.trans (ciInf_le ⟨0, fun _ ⟨π', h⟩ ↦ h ▸ le_ciSup_of_le
    (bddAbove_regret_unit P hP π') ⟨G₀, hG₀⟩ (regret_nonneg_unit π' G₀)⟩ π.1)

/-- Counts batch index transitions in `[1, T - 1]` for batch length `Δ`. -/
theorem filter_min_div_ne_card_le {T M Δ : ℕ} (hΔ : 1 ≤ Δ) :
    ((Finset.Ioc 0 (T - 1)).filter (fun t ↦ min (t / Δ) M ≠ min ((t - 1) / Δ) M)).card ≤ M := by
  have hsub : (Finset.Ioc 0 (T - 1)).filter (fun t ↦ min (t / Δ) M ≠ min ((t - 1) / Δ) M) ⊆
      (Finset.Icc 1 M).image (· * Δ) := by
    intro t ht; rw [Finset.mem_filter] at ht
    have hne : t / Δ ≠ (t - 1) / Δ := fun h ↦ ht.2 (by rw [h])
    have hmod : t % Δ = 0 := by
      by_contra h0
      have h1 := (Nat.div_add_mod t Δ).symm; have hr := Nat.mod_lt t hΔ
      have hsub' : t - 1 = Δ * (t / Δ) + (t % Δ - 1) := by omega
      have hdiv' : (t - 1) / Δ = t / Δ := by
        rw [hsub', Nat.mul_add_div hΔ, Nat.div_eq_of_lt (by omega : t % Δ - 1 < Δ), add_zero]
      exact hne hdiv'.symm
    have hteq : (t / Δ) * Δ = t := by
      have h := Nat.div_add_mod t Δ; rw [hmod, add_zero, mul_comm] at h; exact h
    have ht0 : 0 < t := (Finset.mem_Ioc.mp ht.1).1
    have hq1 : 1 ≤ t / Δ := Nat.div_pos (by
      by_contra hlt; rw [Nat.div_eq_of_lt (not_le.mp hlt), zero_mul] at hteq; omega) hΔ
    have hqM : t / Δ ≤ M := by
      by_contra hlt
      have h1 : (M + 1) * Δ ≤ (t / Δ) * Δ := Nat.mul_le_mul_right Δ (not_le.mp hlt)
      have h2 : M * Δ + 1 ≤ (M + 1) * Δ := by nlinarith
      exact ht.2 (by rw [min_eq_right (by omega : M ≤ t / Δ),
        min_eq_right ((Nat.le_div_iff_mul_le hΔ).mpr (by omega))])
    exact Finset.mem_image.mpr ⟨t / Δ, Finset.mem_Icc.mpr ⟨hq1, hqM⟩, hteq⟩
  exact (Finset.card_le_card hsub).trans <| Finset.card_image_le.trans (by rw [Nat.card_Icc]; omega)

/-- Coordinate flip involution on `Fin K → Bool`. -/
theorem flipAt_involutive_minSep {K : ℕ} (j : Fin K) :
    Function.Involutive (fun (σ : Fin K → Bool) (k : Fin K) ↦ if k = j then !σ k else σ k) := by
  intro σ; funext k; by_cases hk : k = j <;> simp [hk]

/-- Counts earlier indices sharing the batch `t / Δ`. -/
theorem card_filter_div_eq_le_mod_minSep (t Δ : ℕ) :
    (Finset.univ.filter (fun k : Fin t ↦ k.val / Δ = t / Δ)).card ≤ t % Δ := by
  have hinj : Set.InjOn (fun k : Fin t ↦ k.val - (t / Δ) * Δ)
      ↑(Finset.univ.filter (fun k : Fin t ↦ k.val / Δ = t / Δ)) := fun a ha b hb hab ↦ by
    rw [Finset.mem_coe, Finset.mem_filter] at ha hb
    have ha0 := ha.2 ▸ Nat.div_mul_le_self a.val Δ
    have hb0 := hb.2 ▸ Nat.div_mul_le_self b.val Δ
    dsimp only at hab; exact Fin.ext (by omega)
  have hmaps : Set.MapsTo (fun k : Fin t ↦ k.val - (t / Δ) * Δ)
      ↑(Finset.univ.filter (fun k : Fin t ↦ k.val / Δ = t / Δ)) ↑(Finset.range (t % Δ)) := by
    intro k hk; rw [Finset.mem_coe, Finset.mem_filter] at hk
    have hk0 := hk.2 ▸ Nat.div_mul_le_self k.val Δ
    have hdivt : (t / Δ) * Δ + t % Δ = t := by linarith [Nat.div_add_mod t Δ]
    rw [Finset.mem_coe, Finset.mem_range]; have _ := k.isLt; dsimp only; omega
  simpa using Finset.card_le_card_of_injOn _ hmaps hinj

/-- Quadratic lower bound under `1/2`-density lower bound on `[0, 1]`. -/
theorem strong_convex_quad_unit {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc 0 1)ᶜ = 0) (hcdf_cont : Continuous (cdf μ))
    (hslope : ∀ {a b : ℝ}, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → a ≤ b →
      (1 / 2 : ℝ) * (b - a) ≤ cdf μ b - cdf μ a) {xStar : ℝ} (hxStar : xStar ∈ Set.Icc (0 : ℝ) 1)
    (hg_star : newsvendorGrad 1 1 μ xStar = 0) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1 / 2 : ℝ) * (x - xStar) ^ 2 ≤ newsvendorCost 1 1 μ x - newsvendorCost 1 1 μ xStar := by
  rw [newsvendorCost_sub_eq_integral_grad hsupp x xStar]
  have hg_cont : Continuous (newsvendorGrad 1 1 μ) :=
    (continuous_const.mul hcdf_cont).sub continuous_const
  have hsq : ∀ (a b c : ℝ),
      ∫ u in a..b, c * (u - xStar) = (c / 2) * (b - xStar) ^ 2 - (c / 2) * (a - xStar) ^ 2 :=
    fun a b c ↦ intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ (c / 2) * (t - xStar) ^ 2) (fun u _ ↦ by
        simpa using (((hasDerivAt_id' u).sub_const xStar).fun_pow 2).const_mul (c / 2)
          |>.congr_deriv (by ring))
      ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable a b)
  rcases le_total xStar x with hle | hge
  · have hlin : ∫ u in xStar..x, (u - xStar) = (1 / 2 : ℝ) * (x - xStar) ^ 2 := by
      simpa using hsq xStar x 1
    rw [← hlin]; refine intervalIntegral.integral_mono_on hle
      ((continuous_id.sub continuous_const).intervalIntegrable _ _)
      (hg_cont.intervalIntegrable _ _) fun u hu ↦ ?_
    have hsl := hslope hxStar ⟨hxStar.1.trans hu.1, hu.2.trans hx.2⟩ hu.1
    rw [newsvendorGrad_def] at hg_star ⊢; linarith
  · have hlin : ∫ u in x..xStar, (xStar - u) = (1 / 2 : ℝ) * (x - xStar) ^ 2 := by
      simpa only [show ∀ u : ℝ, (-1 : ℝ) * (u - xStar) = xStar - u from fun _ ↦ by ring,
        sub_self, zero_pow two_ne_zero, mul_zero, zero_sub,
        show -((-1 : ℝ) / 2 * (x - xStar) ^ 2) = (1 / 2 : ℝ) * (x - xStar) ^ 2 by ring] using
        hsq x xStar (-1)
    rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg, ← hlin]
    refine intervalIntegral.integral_mono_on hge
      ((continuous_const.sub continuous_id).intervalIntegrable _ _)
      (hg_cont.neg.intervalIntegrable _ _) fun u hu ↦ ?_
    have hsl := hslope ⟨hx.1.trans hu.1, hu.2.trans hxStar.2⟩ hxStar hu.2
    rw [newsvendorGrad_def] at hg_star ⊢; linarith

end UnitIntervalHelpers

/-! ### 4. Smooth Sinusoidal Family and TV Minimax Reduction (`\label{thm:lb-str}`, Part 2) -/
section SmoothSinusoidal

/-- Clamping `ε : ℝ` to `[-1/4, 1/4]`. -/
def clampEps (ε : ℝ) : ℝ := max (-1 / 4) (min (1 / 4) ε)
private lemma clampEps_mem (ε : ℝ) : clampEps ε ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4) :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
private lemma abs_clampEps_le (ε : ℝ) : |clampEps ε| ≤ 1 / 4 :=
  abs_le.mpr ⟨by linarith [(clampEps_mem ε).1], by linarith [(clampEps_mem ε).2]⟩
private lemma clampEps_self {ε : ℝ} (hε : |ε| ≤ 1 / 4) : clampEps ε = ε := by
  obtain ⟨_, _⟩ := abs_le.mp hε; rw [clampEps, min_eq_right (by linarith), max_eq_right (by
    linarith)]
private lemma clampEps_neg (ε : ℝ) : clampEps (-ε) = -clampEps ε := by
  unfold clampEps; simp only [min_def, max_def]; split_ifs <;> linarith

/-- Smooth sinusoidal density `1 + 2 * clampEps ε * sin(2πx)` on `[0, 1]`. -/
def lbSinDensity (ε x : ℝ) : ℝ := 1 + 2 * clampEps ε * Real.sin (2 * Real.pi * x)

private lemma half_le_lbSin (ε x : ℝ) : 1 / 2 ≤ lbSinDensity ε x := by
  have ha := abs_le.mp (abs_clampEps_le ε)
  have hs := abs_le.mp (Real.abs_sin_le_one (2 * Real.pi * x))
  dsimp only [lbSinDensity]; nlinarith
private lemma lbSin_le_32 (ε x : ℝ) : lbSinDensity ε x ≤ 3 / 2 := by
  have ha := abs_le.mp (abs_clampEps_le ε)
  have hs := abs_le.mp (Real.abs_sin_le_one (2 * Real.pi * x))
  dsimp only [lbSinDensity]; nlinarith
private lemma lbSin_nn (ε x : ℝ) : 0 ≤ lbSinDensity ε x := by linarith [half_le_lbSin ε x]
private lemma lbSin_pos (ε x : ℝ) : 0 < lbSinDensity ε x := by linarith [half_le_lbSin ε x]
private lemma cont_lbSin (ε : ℝ) : Continuous (lbSinDensity ε) := by unfold lbSinDensity; fun_prop

private lemma ii_lbSin (ε a b : ℝ) :
    ∫ x in a..b, lbSinDensity ε x =
      (b + (clampEps ε / Real.pi) * (1 - Real.cos (2 * Real.pi * b))) -
      (a + (clampEps ε / Real.pi) * (1 - Real.cos (2 * Real.pi * a))) := by
  let F : ℝ → ℝ := fun t ↦ t + (clampEps ε / Real.pi) * (1 - Real.cos (2 * Real.pi * t))
  have hd : ∀ x ∈ uIcc a b, HasDerivAt F (lbSinDensity ε x) x := fun x _ ↦ by
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.cos (2 * Real.pi * t))
        (-Real.sin (2 * Real.pi * x) * (2 * Real.pi)) x := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_cos (2 * Real.pi * x)).comp x (hd_lin (2 * Real.pi) x)
    refine ((hasDerivAt_id' x).add (((hasDerivAt_const x (1 : ℝ)).sub hsin).const_mul
      (clampEps ε / Real.pi))).congr_deriv ?_
    dsimp only [lbSinDensity]; field_simp [Real.pi_ne_zero]; ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((cont_lbSin ε).intervalIntegrable a b)

private lemma int_lbSin_one (ε : ℝ) : ∫ x in (0 : ℝ)..1, lbSinDensity ε x = 1 := by
  rw [ii_lbSin, mul_one, mul_zero, Real.cos_two_pi, Real.cos_zero]; ring

/-- Smooth sinusoidal probability measure `lbSinMeasure ε` on `[0, 1]`. -/
def lbSinMeasure (ε : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity fun x ↦ ENNReal.ofReal (lbSinDensity ε x)

private lemma lbSinMeasure_props (ε : ℝ) :
    IsProbabilityMeasure (lbSinMeasure ε) ∧ lbSinMeasure ε (Set.Icc 0 1)ᶜ = 0 ∧
      Continuous (cdf (lbSinMeasure ε)) ∧ IsGlobalMinSep (1 / 2) 1 (lbSinMeasure ε) ∧
      ∀ y ∈ Set.Icc (0 : ℝ) 1,
        cdf (lbSinMeasure ε) y = y + (clampEps ε / Real.pi) * (1 - Real.cos (2 * Real.pi * y)) := by
  obtain ⟨hp, hs, hc, hsep, hcdf⟩ := densityMeasure_props (cont_lbSin ε)
    (fun x _ ↦ half_le_lbSin ε x) (int_lbSin_one ε)
  exact ⟨hp, hs, hc, hsep, fun y hy ↦ (hcdf y hy).trans
    (by rw [ii_lbSin, mul_zero, Real.cos_zero]; ring)⟩

private lemma tv_lbSin_le (ε : ℝ) : probTvDist (lbSinMeasure ε) (lbSinMeasure (-ε)) ≤ 4 * |ε| := by
  have _ := (lbSinMeasure_props ε).1; have _ := (lbSinMeasure_props (-ε)).1; have _ := prob_unitIcc
  by_cases hε : |ε| ≤ 1 / 4
  · rw [probTvDist_eq_iSup_abs_measureReal_sub]; refine ciSup_le fun B ↦ ?_
    by_cases hB : MeasurableSet B
    · rw [ciSup_pos hB]
      have hint : ∀ e, IntegrableOn (lbSinDensity e) B (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
        fun e ↦ ((Integrable.of_bound (cont_lbSin e).aestronglyMeasurable (3 / 2)
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_of_nonneg (lbSin_nn e x)]; exact lbSin_le_32 e x)).integrableOn)
      have hev : ∀ e, (lbSinMeasure e).real B =
          ∫ x in B, lbSinDensity e x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) := fun e ↦ by
        rw [measureReal_def, lbSinMeasure, withDensity_apply _ hB,
          ← ofReal_integral_eq_lintegral_ofReal (hint e) (ae_of_all _ fun x ↦ lbSin_nn e x),
          ENNReal.toReal_ofReal (setIntegral_nonneg hB fun x _ ↦ lbSin_nn e x)]
      rw [hev ε, hev (-ε), ← integral_sub (hint ε) (hint (-ε)), ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hbd : ∫ x in B, ‖lbSinDensity ε x - lbSinDensity (-ε) x‖
            ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) ≤
          ∫ _ in B, (4 * |ε|) ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) := by
        refine setIntegral_mono_on (((hint ε).sub (hint (-ε))).norm)
          (integrable_const _).integrableOn hB fun x _ ↦ ?_
        rw [Real.norm_eq_abs, lbSinDensity, lbSinDensity, clampEps_neg, clampEps_self hε,
          show 1 + 2 * ε * Real.sin (2 * Real.pi * x) - (1 + 2 * (-ε) * Real.sin (2 * Real.pi * x))
            = 4 * ε * Real.sin (2 * Real.pi * x) by ring, abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by
          positivity)).trans_eq (mul_one _)
      refine hbd.trans ?_; simp only [setIntegral_const, smul_eq_mul]
      exact mul_le_of_le_one_left (by positivity)
        ((measureReal_mono (Set.subset_univ B)).trans_eq probReal_univ)
    · simp [hB, abs_nonneg]
  · push Not at hε; exact (probTvDist_le_one _ _).trans (by linarith)

private lemma kl_lbSin_le (ε : ℝ) :
    klDiv (lbSinMeasure ε) (lbSinMeasure (-ε)) ≠ ∞ ∧
      (klDiv (lbSinMeasure ε) (lbSinMeasure (-ε))).toReal ≤ 16 * ε ^ 2 := by
  have _ := (lbSinMeasure_props ε).1; have _ := (lbSinMeasure_props (-ε)).1; have _ := prob_unitIcc
  let u0 : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hf_m : Measurable (fun x ↦ ENNReal.ofReal (lbSinDensity ε x)) :=
    (cont_lbSin ε).measurable.ennreal_ofReal
  have hg_m : Measurable (fun x ↦ ENNReal.ofReal (lbSinDensity (-ε) x)) :=
    (cont_lbSin (-ε)).measurable.ennreal_ofReal
  have hg0 : ∀ᵐ x ∂u0, ENNReal.ofReal (lbSinDensity (-ε) x) ≠ 0 :=
    ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (lbSin_pos (-ε) x)).ne'
  have hg_top : ∀ᵐ x ∂u0, ENNReal.ofReal (lbSinDensity (-ε) x) ≠ ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top
  have hac : lbSinMeasure ε ≪ lbSinMeasure (-ε) :=
    (withDensity_absolutelyContinuous _ _).trans
      (withDensity_absolutelyContinuous' hg_m.aemeasurable hg0)
  have hrn1 : (lbSinMeasure ε).rnDeriv (lbSinMeasure (-ε)) =ᵐ[u0]
      fun x ↦ ENNReal.ofReal (lbSinDensity ε x) * (ENNReal.ofReal (lbSinDensity (-ε) x))⁻¹ := by
    filter_upwards
      [Measure.rnDeriv_withDensity_right (lbSinMeasure ε) u0 hg_m.aemeasurable hg0 hg_top,
        Measure.rnDeriv_withDensity u0 hf_m] with x hx1 hx2
    change (u0.withDensity fun y ↦ ENNReal.ofReal (lbSinDensity ε y)).rnDeriv
        (u0.withDensity fun y ↦ ENNReal.ofReal (lbSinDensity (-ε) y)) x = _
    rw [show (u0.withDensity fun y ↦ ENNReal.ofReal (lbSinDensity ε y)) = lbSinMeasure ε from rfl,
      hx1, show lbSinMeasure ε = u0.withDensity fun y ↦ ENNReal.ofReal (lbSinDensity ε y) from rfl,
      hx2, mul_comm]
  have hrn2 : (lbSinMeasure ε).rnDeriv (lbSinMeasure (-ε)) =ᵐ[lbSinMeasure (-ε)]
      fun x ↦ ENNReal.ofReal (lbSinDensity ε x / lbSinDensity (-ε) x) :=
    (withDensity_absolutelyContinuous u0 _).ae_eq <| hrn1.mono fun x hx ↦ by
      dsimp only at hx ⊢
      rw [hx, div_eq_mul_inv, ENNReal.ofReal_mul (lbSin_nn ε x),
        ENNReal.ofReal_inv_of_pos (lbSin_pos (-ε) x)]
  have hchi : chiSqDiv (lbSinMeasure ε) (lbSinMeasure (-ε)) ≤ ENNReal.ofReal (16 * ε ^ 2) := by
    rw [chiSqDiv_of_ac hac]
    have hl_eq : ∫⁻ x, ENNReal.ofReal
          ((((lbSinMeasure ε).rnDeriv (lbSinMeasure (-ε)) x).toReal - 1) ^ 2) ∂lbSinMeasure (-ε) =
        ∫⁻ x, ENNReal.ofReal (lbSinDensity (-ε) x *
          (lbSinDensity ε x / lbSinDensity (-ε) x - 1) ^ 2) ∂u0 := by
      have hae : (fun x ↦ ENNReal.ofReal
          ((((lbSinMeasure ε).rnDeriv (lbSinMeasure (-ε)) x).toReal - 1) ^ 2)) =ᵐ[lbSinMeasure (-ε)]
          fun x ↦ ENNReal.ofReal ((lbSinDensity ε x / lbSinDensity (-ε) x - 1) ^ 2) :=
        hrn2.mono fun x hx ↦ by
          dsimp only; rw [hx, ENNReal.toReal_ofReal (div_nonneg (lbSin_nn ε x) (lbSin_nn (-ε) x))]
      have hqm : Measurable (fun x : ℝ ↦
          ENNReal.ofReal ((lbSinDensity ε x / lbSinDensity (-ε) x - 1) ^ 2)) :=
        (((cont_lbSin ε).measurable.div (cont_lbSin (-ε)).measurable).sub
          measurable_const |>.pow_const 2).ennreal_ofReal
      rw [lintegral_congr_ae hae, show lbSinMeasure (-ε) = u0.withDensity
          fun y ↦ ENNReal.ofReal (lbSinDensity (-ε) y) from rfl,
        lintegral_withDensity_eq_lintegral_mul _ hg_m hqm]
      exact lintegral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only [Pi.mul_apply]; rw [← ENNReal.ofReal_mul (lbSin_nn (-ε) x)])
    rw [hl_eq]
    have hbd : ∀ x, lbSinDensity (-ε) x * (lbSinDensity ε x / lbSinDensity (-ε) x - 1) ^ 2 ≤
        32 * ε ^ 2 * Real.sin (2 * Real.pi * x) ^ 2 := fun x ↦ by
      have hce : clampEps ε ^ 2 ≤ ε ^ 2 := by
        rw [← sq_abs (clampEps ε), ← sq_abs ε]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        rcases le_total |ε| (1 / 4) with h | h
        · rw [clampEps_self h]
        · exact (abs_clampEps_le ε).trans h
      have hfg : lbSinDensity ε x / lbSinDensity (-ε) x - 1 =
          4 * clampEps ε * Real.sin (2 * Real.pi * x) / lbSinDensity (-ε) x := by
        rw [div_sub_one (lbSin_pos (-ε) x).ne', lbSinDensity, lbSinDensity, clampEps_neg]; ring
      have hg_low := half_le_lbSin (-ε) x
      calc lbSinDensity (-ε) x * (lbSinDensity ε x / lbSinDensity (-ε) x - 1) ^ 2
        _ = (4 * clampEps ε * Real.sin (2 * Real.pi * x)) ^ 2 / lbSinDensity (-ε) x := by
            rw [hfg]; field_simp [(lbSin_pos (-ε) x).ne']
        _ ≤ (4 * clampEps ε * Real.sin (2 * Real.pi * x)) ^ 2 / (1 / 2 : ℝ) := by gcongr
        _ = 32 * clampEps ε ^ 2 * Real.sin (2 * Real.pi * x) ^ 2 := by ring
        _ ≤ 32 * ε ^ 2 * Real.sin (2 * Real.pi * x) ^ 2 := by gcongr
    have hsin : ∫ x in (0 : ℝ)..1, Real.sin (2 * Real.pi * x) ^ 2 = 1 / 2 := by
      have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt
          (fun t : ℝ ↦ t / 2 - Real.sin (4 * Real.pi * t) / (8 * Real.pi))
          (Real.sin (2 * Real.pi * x) ^ 2) x := fun x _ ↦ by
        refine (((hasDerivAt_id' x).div_const 2).sub (((Real.hasDerivAt_sin (4 * Real.pi * x)).comp
          x (hd_lin (4 * Real.pi) x)).div_const (8 * Real.pi))).congr_deriv ?_
        have hcos := Real.cos_two_mul_eq_one_sub (2 * Real.pi * x)
        rw [show 4 * Real.pi * x = 2 * (2 * Real.pi * x) by ring, hcos]
        field_simp [Real.pi_ne_zero]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun x : ℝ ↦ Real.sin (2 * Real.pi * x) ^ 2).intervalIntegrable
          0 1), mul_one, mul_zero, Real.sin_zero,
        show 4 * Real.pi = 2 * (2 * Real.pi) by ring, Real.sin_two_mul, Real.sin_two_pi]; ring
    have hci : ∫ x, (32 * ε ^ 2 * Real.sin (2 * Real.pi * x) ^ 2) ∂u0 = 16 * ε ^ 2 := by
      rw [int_unitIcc, intervalIntegral.integral_const_mul, hsin]; ring
    calc ∫⁻ x, ENNReal.ofReal (lbSinDensity (-ε) x *
          (lbSinDensity ε x / lbSinDensity (-ε) x - 1) ^ 2) ∂u0
      _ ≤ ∫⁻ x, ENNReal.ofReal (32 * ε ^ 2 * Real.sin (2 * Real.pi * x) ^ 2) ∂u0 :=
          lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hbd x)
      _ = ENNReal.ofReal (∫ x, 32 * ε ^ 2 * Real.sin (2 * Real.pi * x) ^ 2 ∂u0) :=
          (ofReal_integral_eq_lintegral_ofReal (by fun_prop : Continuous fun x : ℝ ↦
            32 * ε ^ 2 * Real.sin (2 * Real.pi * x) ^ 2).integrableOn_Icc
            (ae_of_all _ fun _ ↦ by positivity)).symm
      _ = ENNReal.ofReal (16 * ε ^ 2) := by rw [hci]
  have hkl := (klDiv_le_chiSqDiv (lbSinMeasure ε) (lbSinMeasure (-ε))).trans hchi
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl, ?_⟩
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl
  rwa [ENNReal.toReal_ofReal (by positivity)] at hr

private lemma cdf_lbSin_upper (ε : ℝ) {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hab : a ≤ b) :
    cdf (lbSinMeasure ε) b - cdf (lbSinMeasure ε) a ≤ (3 / 2 : ℝ) * (b - a) := by
  have hc := (lbSinMeasure_props ε).2.2.2.2
  rw [hc b hb, hc a ha, ← ii_lbSin]
  exact (intervalIntegral.integral_mono_on hab ((cont_lbSin ε).intervalIntegrable a b)
    intervalIntegrable_const fun t _ ↦ lbSin_le_32 ε t).trans_eq (by simp [smul_eq_mul]; ring)

private lemma integral_lin_sub_sq (a c δ : ℝ) :
    (∫ u in a..(a + δ), (c - 3 * (u - a))) = c * δ - (3 / 2 : ℝ) * δ ^ 2 ∧
      (∫ u in (a - δ)..a, (c - 3 * (a - u))) = c * δ - (3 / 2 : ℝ) * δ ^ 2 := by
  have hc1 : Continuous (fun u : ℝ ↦ c - 3 * (u - a)) := by fun_prop
  have hc2 : Continuous (fun u : ℝ ↦ c - 3 * (a - u)) := by fun_prop
  refine ⟨?_, ?_⟩
  · refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ c * t - (3 / 2) * (t - a) ^ 2) (fun u _ ↦ ?_)
      (hc1.intervalIntegrable _ _)).trans (by ring)
    have h1 : HasDerivAt (fun t : ℝ ↦ (3 / 2 : ℝ) * (t - a) ^ 2) (3 * (u - a)) u :=
      ((((hasDerivAt_id' u).sub_const a).fun_pow 2).const_mul (3 / 2 : ℝ)).congr_deriv (by ring)
    exact ((hd_lin c u).fun_sub h1).congr_deriv (by ring)
  · refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ c * t + (3 / 2) * (a - t) ^ 2) (fun u _ ↦ ?_)
      (hc2.intervalIntegrable _ _)).trans (by ring)
    have h1 : HasDerivAt (fun t : ℝ ↦ (3 / 2 : ℝ) * (a - t) ^ 2) (-3 * (a - u)) u :=
      ((((hasDerivAt_id' u).const_sub a).fun_pow 2).const_mul (3 / 2 : ℝ)).congr_deriv (by ring)
    exact ((hd_lin c u).fun_add h1).congr_deriv (by ring)

private lemma lbSin_sub_opt_ge (s : Bool) {ε x : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4)
    (hx : if s then 1 / 2 ≤ x else x ≤ 1 / 2) :
    let e := if s then ε else -ε
    ε ^ 2 / 4 ≤ newsvendorCost 1 1 (lbSinMeasure e) x -
      optNewsvendorCost 1 1 1 (lbSinMeasure e) := by
  intro e
  have hce : clampEps e = e := clampEps_self <| by
    cases s <;> exact abs_le.mpr ⟨by dsimp [e]; linarith, by dsimp [e]; linarith⟩
  obtain ⟨hp, hsupp, hcc, hsep, hcdf⟩ := lbSinMeasure_props e
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_sq : Real.pi ^ 2 < 10 := by have h := Real.pi_lt_d2; nlinarith [Real.pi_pos]
  let δ : ℝ := 4 * ε / (3 * Real.pi)
  have hδ0 : 0 ≤ δ := by positivity
  have hδhalf : δ ≤ 1 / 2 := by
    have : 4 * ε ≤ 1 := by linarith
    have : (2 : ℝ) ≤ 3 * Real.pi := by linarith
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have hc_half : cdf (lbSinMeasure e) (1 / 2) = 1 / 2 + 2 * e / Real.pi := by
    rw [hcdf (1 / 2) hhalf_mem, hce, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
    ring
  have hcoeff : (1 / 4 : ℝ) ≤ 8 / (3 * Real.pi ^ 2) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  have hmargin : ε ^ 2 / 4 ≤ 4 * ε / Real.pi * δ - (3 / 2 : ℝ) * δ ^ 2 := by
    rw [show 4 * ε / Real.pi * δ - (3 / 2 : ℝ) * δ ^ 2 = (8 / (3 * Real.pi ^ 2)) * ε ^ 2 by
      dsimp [δ]; field_simp [Real.pi_ne_zero]; ring]
    linarith [mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ε)]
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte] at hx
    have he : e = -ε := rfl
    have hneg2 : 2 * (-ε) / Real.pi = -(2 * ε / Real.pi) := by ring
    have hz : 1 / 2 + δ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hm : newsvendorCost 1 1 (lbSinMeasure e) (1 / 2) ≤
        newsvendorCost 1 1 (lbSinMeasure e) x := by
      rw [← sub_nonneg, newsvendorCost_sub_eq_integral_grad hsupp x (1 / 2),
        intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_nonneg hx fun u hu ↦ ?_
      have hc_m := monotone_cdf (lbSinMeasure e) hu.2
      rw [newsvendorGrad_def, hc_half, he, hneg2] at *
      linarith [show 0 ≤ 2 * ε / Real.pi by positivity]
    have hopt := optNewsvendorCost_le zero_le_one zero_le_one (lbSinMeasure e) hz
    have hsub : 4 * ε / Real.pi * δ - (3 / 2 : ℝ) * δ ^ 2 ≤
        newsvendorCost 1 1 (lbSinMeasure e) (1 / 2) -
          newsvendorCost 1 1 (lbSinMeasure e) (1 / 2 + δ) := by
      rw [newsvendorCost_sub_eq_integral_grad hsupp (1 / 2) (1 / 2 + δ),
        intervalIntegral.integral_symm, ← intervalIntegral.integral_neg,
        ← (integral_lin_sub_sq (1 / 2) (4 * ε / Real.pi) δ).1]
      refine intervalIntegral.integral_mono_on (by linarith)
        ((by fun_prop : Continuous fun u : ℝ ↦ 4 * ε / Real.pi - 3 * (u - 1 / 2)).intervalIntegrable
          _ _)
        (((continuous_const.mul hcc).sub continuous_const).neg.intervalIntegrable _ _) fun u hu ↦ ?_
      have hu_up := cdf_lbSin_upper e hhalf_mem ⟨by linarith [hu.1], by linarith [hu.2, hz.2]⟩ hu.1
      rw [newsvendorGrad_def, hc_half, he, hneg2] at *
      linarith [show 4 * ε / Real.pi = 2 * (2 * ε / Real.pi) by ring]
    linarith
  · simp only [↓reduceIte] at hx
    have he : e = ε := rfl
    have hz : 1 / 2 - δ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hm : newsvendorCost 1 1 (lbSinMeasure e) (1 / 2) ≤
        newsvendorCost 1 1 (lbSinMeasure e) x := by
      rw [← sub_nonneg, newsvendorCost_sub_eq_integral_grad hsupp x (1 / 2)]
      refine intervalIntegral.integral_nonneg hx fun u hu ↦ ?_
      have hc_m := monotone_cdf (lbSinMeasure e) hu.1
      rw [newsvendorGrad_def, hc_half, he] at *; linarith [show 0 ≤ 2 * ε / Real.pi by positivity]
    have hopt := optNewsvendorCost_le zero_le_one zero_le_one (lbSinMeasure e) hz
    have hsub : 4 * ε / Real.pi * δ - (3 / 2 : ℝ) * δ ^ 2 ≤
        newsvendorCost 1 1 (lbSinMeasure e) (1 / 2) -
          newsvendorCost 1 1 (lbSinMeasure e) (1 / 2 - δ) := by
      rw [newsvendorCost_sub_eq_integral_grad hsupp (1 / 2) (1 / 2 - δ),
        ← (integral_lin_sub_sq (1 / 2) (4 * ε / Real.pi) δ).2]
      refine intervalIntegral.integral_mono_on (by linarith)
        ((by fun_prop : Continuous fun u : ℝ ↦ 4 * ε / Real.pi - 3 * (1 / 2 - u)).intervalIntegrable
          _ _)
        (((continuous_const.mul hcc).sub continuous_const).intervalIntegrable _ _) fun u hu ↦ ?_
      have hu_up := cdf_lbSin_upper e ⟨by linarith [hz.1, hu.1], by linarith [hu.2]⟩ hhalf_mem hu.2
      rw [newsvendorGrad_def, hc_half, he] at *
      linarith [show 4 * ε / Real.pi = 2 * (2 * ε / Real.pi) by ring]
    linarith

/-- Disjoint-batch demand distribution sequence over `K` batches of length `Δ` drawn from the
smooth sinusoidal family `lbSinMeasure (±ε)`. -/
def sinBatchDist {K : ℕ} (Δ : ℕ) (ε : ℝ) (σ : Fin K → Bool) (t : ℕ) : Measure ℝ :=
  if h : t / Δ < K then if σ ⟨t / Δ, h⟩ then lbSinMeasure ε else lbSinMeasure (-ε)
  else lbSinMeasure ε

/-- Membership of `sinBatchDist Δ ε σ` in `IsMinSepInstanceV T 1 (1/2) V`. -/
theorem sinBatchDist_mem_V {T K Δ : ℕ} (hΔ : 1 ≤ Δ) (hTK : T ≤ K * Δ)
    {V ε : ℝ} (hε0 : 0 ≤ ε) (htv : ((K - 1 : ℕ) : ℝ) * (4 * ε) ≤ V) (σ : Fin K → Bool) :
    IsMinSepInstanceV T 1 (1 / 2) V (sinBatchDist Δ ε σ) := by
  refine ⟨⟨fun t _ ↦ by
      rw [sinBatchDist]; split_ifs <;>
        exact ⟨(lbSinMeasure_props _).1, (lbSinMeasure_props _).2.1, (lbSinMeasure_props _).2.2.1⟩,
      ?_⟩,
    fun t _ ↦ by rw [sinBatchDist]; split_ifs <;> exact (lbSinMeasure_props _).2.2.2.1⟩
  rw [tvVariation_def]
  have hstep : ∀ t, probTvDist (sinBatchDist Δ ε σ t) (sinBatchDist Δ ε σ (t - 1)) ≤ 4 * ε := by
    intro t
    have hc : ∀ s, sinBatchDist Δ ε σ s = lbSinMeasure ε ∨
        sinBatchDist Δ ε σ s = lbSinMeasure (-ε) := fun s ↦ by
      rw [sinBatchDist]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl; exact Or.inl rfl]
    rcases hc t with ht | ht <;> rcases hc (t - 1) with ht' | ht' <;> rw [ht, ht']
    · rw [probTvDist_self]; positivity
    · exact (tv_lbSin_le ε).trans_eq (by rw [abs_of_nonneg hε0])
    · rw [probTvDist_comm]; exact (tv_lbSin_le ε).trans_eq (by rw [abs_of_nonneg hε0])
    · rw [probTvDist_self]; positivity
  have hcard : ((Finset.Ioc 0 (T - 1)).filter
      (fun t ↦ min (t / Δ) (K - 1) ≠ min ((t - 1) / Δ) (K - 1))).card ≤ K - 1 :=
    filter_min_div_ne_card_le hΔ
  calc ∑ t ∈ Finset.Ioc 0 (T - 1), probTvDist (sinBatchDist Δ ε σ t) (sinBatchDist Δ ε σ (t - 1))
    _ ≤ ∑ _t ∈ (Finset.Ioc 0 (T - 1)).filter
          (fun t ↦ min (t / Δ) (K - 1) ≠ min ((t - 1) / Δ) (K - 1)), (4 * ε) := by
        rw [Finset.sum_filter]; refine Finset.sum_le_sum fun t ht ↦ ?_
        rw [Finset.mem_Ioc] at ht
        have htT : t < T := Nat.lt_of_le_of_lt ht.2 (Nat.sub_lt (by omega) zero_lt_one)
        have hlt : t / Δ ≤ K - 1 :=
          Nat.le_sub_one_of_lt (Nat.div_lt_of_lt_mul (by nlinarith [htT, hTK] : t < Δ * K))
        have hlt' : (t - 1) / Δ ≤ K - 1 := (Nat.div_le_div_right (Nat.sub_le t 1)).trans hlt
        by_cases hdiv : min (t / Δ) (K - 1) = min ((t - 1) / Δ) (K - 1)
        · have heq' : t / Δ = (t - 1) / Δ := by rwa [min_eq_left hlt, min_eq_left hlt'] at hdiv
          have heq : sinBatchDist Δ ε σ t = sinBatchDist Δ ε σ (t - 1) := by
            simp only [sinBatchDist, heq']
          rw [heq, probTvDist_self, ite_eq_right (not_not.mpr hdiv)]
        · rw [ite_eq_left hdiv]; exact hstep t
    _ = (((Finset.Ioc 0 (T - 1)).filter
          (fun t ↦ min (t / Δ) (K - 1) ≠ min ((t - 1) / Δ) (K - 1))).card : ℝ) * (4 * ε) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((K - 1 : ℕ) : ℝ) * (4 * ε) := by gcongr
    _ ≤ V := htv

private lemma one_period_sin_lb {T K Δ : ℕ} (hΔ : 1 ≤ Δ) (hTK : T ≤ K * Δ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (π : CausalPolicy T) (t : Fin T) :
    (ε ^ 2 / 16 : ℝ) * Real.exp (-(((Δ - 1 : ℕ) : ℝ) * 16 * ε ^ 2)) ≤
      ((2 ^ K : ℕ) : ℝ)⁻¹ * ∑ σ : Fin K → Bool,
        ∫ ω, (newsvendorCost 1 1 (sinBatchDist Δ ε σ t.val)
          (clampOrder 1 (π.decide t (historyPrefix t ω))) -
          optNewsvendorCost 1 1 1 (sinBatchDist Δ ε σ t.val))
          ∂(Measure.pi fun i : Fin T ↦ sinBatchDist Δ ε σ i.val) := by
  let G (σ : Fin K → Bool) := sinBatchDist Δ ε σ
  let P (σ : Fin K → Bool) : Measure (Fin T → ℝ) := Measure.pi fun i : Fin T ↦ G σ i.val
  let Q (σ : Fin K → Bool) : Measure (Fin t.val → ℝ) := Measure.pi fun k : Fin t.val ↦ G σ k.val
  have _ : ∀ σ i, IsProbabilityMeasure (G σ i) := fun σ i ↦ by
    dsimp [G, sinBatchDist]; split_ifs <;> exact (lbSinMeasure_props _).1
  let B : Set (Fin t.val → ℝ) := {h | (1 / 2 : ℝ) < clampOrder 1 (π.decide t h)}
  have hB : MeasurableSet B :=
    measurableSet_lt measurable_const ((measurable_clampOrder 1).comp (π.measurable_decide t))
  let A : Set (Fin T → ℝ) := historyPrefix t ⁻¹' B
  have hA : MeasurableSet A := measurable_historyPrefix t hB
  let j : Fin K := ⟨t.val / Δ, Nat.div_lt_of_lt_mul (by nlinarith [t.isLt, hTK] : t.val < Δ * K)⟩
  have hterm : ∀ σ (b : Bool), σ j = b →
      (ε ^ 2 / 4 : ℝ) * (if b then (Q σ).real B else (Q σ).real Bᶜ) ≤
        ∫ ω, (newsvendorCost 1 1 (G σ t.val) (clampOrder 1 (π.decide t (historyPrefix t ω))) -
          optNewsvendorCost 1 1 1 (G σ t.val)) ∂(P σ) := fun σ b hσj ↦ by
    have hsupp : G σ t.val (Set.Icc 0 1)ᶜ = 0 := by
      dsimp [G, sinBatchDist]; split_ifs <;> exact (lbSinMeasure_props _).2.1
    have hint := integrable_clamped_unit (P := P σ) hsupp
      ((π.measurable_decide t).comp (measurable_historyPrefix t))
    have hQ : Q σ = (P σ).map (historyPrefix t) := (map_historyPrefix (fun i ↦ G σ i.val) t).symm
    cases b
    · have hGt : G σ t.val = lbSinMeasure (-ε) := by
        dsimp only [G]; rw [sinBatchDist, dite_eq_left j.isLt,
          ite_eq_right (show σ ⟨t.val / Δ, j.isLt⟩ ≠ true from by simpa [j] using hσj)]
      have hmap : (P σ).real Aᶜ = (Q σ).real Bᶜ := by
        rw [hQ, show Aᶜ = historyPrefix t ⁻¹' Bᶜ by rfl,
          map_measureReal_apply (measurable_historyPrefix t) hB.compl]
      rw [ite_eq_right (by simp), ← hmap, mul_comm (ε ^ 2 / 4), ← smul_eq_mul, ← setIntegral_const,
        ← integral_indicator hA.compl]
      refine integral_mono ((integrable_const _).indicator hA.compl) hint fun ω ↦ ?_
      by_cases hω : ω ∈ Aᶜ
      · rw [Set.indicator_of_mem hω, hGt]; exact lbSin_sub_opt_ge false hε0.le hε1 (not_lt.mp hω)
      · rw [Set.indicator_of_notMem hω]; exact sub_nonneg.mpr (optNewsvendorCost_le zero_le_one
          zero_le_one _ (clampOrder_mem_Icc zero_le_one _))
    · have hGt : G σ t.val = lbSinMeasure ε := by
        dsimp only [G]; rw [sinBatchDist, dite_eq_left j.isLt, ite_eq_left hσj]
      have hmap : (P σ).real A = (Q σ).real B := by
        rw [hQ, map_measureReal_apply (measurable_historyPrefix t) hB]
      rw [ite_eq_left rfl, ← hmap, mul_comm (ε ^ 2 / 4), ← smul_eq_mul, ← setIntegral_const,
        ← integral_indicator hA]
      refine integral_mono ((integrable_const _).indicator hA) hint fun ω ↦ ?_
      by_cases hω : ω ∈ A
      · rw [Set.indicator_of_mem hω, hGt]; exact lbSin_sub_opt_ge true hε0.le hε1 (le_of_lt hω)
      · rw [Set.indicator_of_notMem hω]; exact sub_nonneg.mpr (optNewsvendorCost_le zero_le_one
          zero_le_one _ (clampOrder_mem_Icc zero_le_one _))
  let flip : (Fin K → Bool) ≃ (Fin K → Bool) := (flipAt_involutive_minSep j).toPerm
  let term (σ : Fin K → Bool) : ℝ :=
    ∫ ω, (newsvendorCost 1 1 (G σ t.val) (clampOrder 1 (π.decide t (historyPrefix t ω))) -
      optNewsvendorCost 1 1 1 (G σ t.val)) ∂(P σ)
  have hpair : ∀ σ : Fin K → Bool,
      (ε ^ 2 / 8 : ℝ) * Real.exp (-(((Δ - 1 : ℕ) : ℝ) * 16 * ε ^ 2)) ≤ term σ + term (flip σ) := by
    intro σ; let σT := Function.update σ j true; let σF := Function.update σ j false
    have hpeq : term σ + term (flip σ) = term σT + term σF := by
      have hfd : ∀ k, flip σ k = if k = j then !σ k else σ k := fun _ ↦ rfl
      cases hσj : σ j
      · have h1 : σ = σF := by funext k; by_cases hk : k = j <;> simp [σF, hk, hσj]
        have h2 : flip σ = σT := by funext k; by_cases hk : k = j <;> simp [σT, hfd, hk, hσj]
        rw [h2, h1, add_comm]
      · have h1 : σ = σT := by funext k; by_cases hk : k = j <;> simp [σT, hk, hσj]
        have h2 : flip σ = σF := by funext k; by_cases hk : k = j <;> simp [σF, hfd, hk, hσj]
        rw [h2, h1]
    rw [hpeq]
    have hT : (ε ^ 2 / 4 : ℝ) * (Q σT).real B ≤ term σT := by simpa using hterm σT true (by
      simp [σT])
    have hF : (ε ^ 2 / 4 : ℝ) * (Q σF).real Bᶜ ≤ term σF := by simpa using hterm σF false (by
      simp [σF])
    have hklc : ∀ k : Fin t.val, klDiv (G σF k.val) (G σT k.val) ≠ ∞ ∧
        (klDiv (G σF k.val) (G σT k.val)).toReal ≤
          if k.val / Δ = t.val / Δ then 16 * ε ^ 2 else 0 := fun k ↦ by
      have hklt : k.val / Δ < K :=
        Nat.div_lt_of_lt_mul (by nlinarith [k.isLt, t.isLt, hTK] : k.val < Δ * K)
      by_cases hdiv : k.val / Δ = t.val / Δ
      · have heqj : (⟨k.val / Δ, hklt⟩ : Fin K) = j := Fin.ext hdiv
        have hGF : G σF k.val = lbSinMeasure (-ε) := by
          dsimp only [G]; rw [sinBatchDist, dite_eq_left hklt, heqj]; simp [σF]
        have hGT : G σT k.val = lbSinMeasure ε := by
          dsimp only [G]; rw [sinBatchDist, dite_eq_left hklt, heqj]; simp [σT]
        have hkl := kl_lbSin_le (-ε); simp only [neg_neg, neg_sq] at hkl
        rw [hGF, hGT, ite_eq_left hdiv]; exact hkl
      · have hne : (⟨k.val / Δ, hklt⟩ : Fin K) ≠ j := fun hc ↦ hdiv (congrArg Fin.val hc)
        have heq : G σF k.val = G σT k.val := by
          dsimp only [G]; rw [sinBatchDist, sinBatchDist, dite_eq_left hklt, dite_eq_left hklt]
          simp [σF, σT, Function.update_of_ne hne]
        rw [heq, klDiv_self, ite_eq_right hdiv]; simp
    have hklf : klDiv (Q σF) (Q σT) ≠ ∞ := (klDiv_pi_ne_top_iff _ _).mpr fun k ↦ (hklc k).1
    have hklle : (klDiv (Q σF) (Q σT)).toReal ≤ ((Δ - 1 : ℕ) : ℝ) * 16 * ε ^ 2 := by
      rw [toReal_klDiv_pi_eq_sum fun k ↦ (hklc k).1]
      have h1 : ((Finset.univ.filter (fun k : Fin t.val ↦ k.val / Δ = t.val / Δ)).card : ℝ) ≤
          ((t.val % Δ : ℕ) : ℝ) := by exact_mod_cast card_filter_div_eq_le_mod_minSep t.val Δ
      have h2 : ((t.val % Δ : ℕ) : ℝ) ≤ ((Δ - 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_sub_one_of_lt (Nat.mod_lt t.val hΔ)
      calc ∑ k : Fin t.val, (klDiv (G σF k.val) (G σT k.val)).toReal
        _ ≤ ∑ k : Fin t.val, if k.val / Δ = t.val / Δ then 16 * ε ^ 2 else 0 :=
            Finset.sum_le_sum fun k _ ↦ (hklc k).2
        _ = ((Finset.univ.filter (fun k : Fin t.val ↦ k.val / Δ = t.val / Δ)).card : ℝ) *
              (16 * ε ^ 2) := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((t.val % Δ : ℕ) : ℝ) * (16 * ε ^ 2) := by gcongr
        _ ≤ ((Δ - 1 : ℕ) : ℝ) * (16 * ε ^ 2) := by gcongr
        _ = ((Δ - 1 : ℕ) : ℝ) * 16 * ε ^ 2 := by ring
    have hbh := half_mul_exp_neg_toReal_klDiv_le_measureReal_compl_add (μ := Q σF) (ν :=
      Q σT) hklf hB
    have hexp := Real.exp_le_exp.mpr (neg_le_neg hklle)
    nlinarith [mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ ε ^ 2 / 4)]
  have hsf : ∑ σ : Fin K → Bool, term (flip σ) = ∑ σ : Fin K → Bool, term σ :=
    Fintype.sum_equiv flip _ _ fun _ ↦ rfl
  have hs2 : ((2 ^ K : ℕ) : ℝ) * ((ε ^ 2 / 8) * Real.exp (-(((Δ - 1 : ℕ) : ℝ) * 16 * ε ^ 2))) ≤
      2 * ∑ σ : Fin K → Bool, term σ :=
    (show ((2 ^ K : ℕ) : ℝ) * ((ε ^ 2 / 8) * Real.exp (-(((Δ - 1 : ℕ) : ℝ) * 16 * ε ^ 2))) =
        ∑ _σ : Fin K → Bool, (ε ^ 2 / 8) * Real.exp (-(((Δ - 1 : ℕ) : ℝ) * 16 * ε ^ 2)) by
      simp [Finset.sum_const, Fintype.card_bool, Fintype.card_fin]).trans_le <|
      (Finset.sum_le_sum fun σ _ ↦ hpair σ).trans_eq (by rw [Finset.sum_add_distrib, hsf]; ring)
  exact (le_inv_mul_iff₀ (by positivity : (0 : ℝ) < ((2 ^ K : ℕ) : ℝ))).mpr <| by
    have hh : (2 : ℝ) * (((2 ^ K : ℕ) : ℝ) *
        ((ε ^ 2 / 16) * Real.exp (-(((Δ - 1 : ℕ) : ℝ) * 16 * ε ^ 2)))) =
        ((2 ^ K : ℕ) : ℝ) * ((ε ^ 2 / 8) * Real.exp (-(((Δ - 1 : ℕ) : ℝ) * 16 * ε ^ 2))) := by
      ring
    linarith

/-- Batch minimax reduction under `lbSinMeasure` for deterministic causal policies. -/
theorem sin_batch_minimax_avg_lower_bound {T K Δ : ℕ} (hΔ : 1 ≤ Δ) (hTK : T ≤ K * Δ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (π : CausalPolicy T) :
    (1 / 16 : ℝ) * (T : ℝ) * ε ^ 2 * Real.exp (-(((Δ - 1 : ℕ) : ℝ) * 16 * ε ^ 2)) ≤
      ((2 ^ K : ℕ) : ℝ)⁻¹ * ∑ σ : Fin K → Bool,
        expectedDynamicRegret 1 1 1 T π (sinBatchDist Δ ε σ) := by
  simp_rw [expectedDynamicRegret_def]; rw [Finset.sum_comm, Finset.mul_sum]
  exact (show (1 / 16 : ℝ) * (T : ℝ) * ε ^ 2 * Real.exp (-(((Δ - 1 : ℕ) : ℝ) * 16 * ε ^ 2)) =
      ∑ _t : Fin T, (ε ^ 2 / 16) * Real.exp (-(((Δ - 1 : ℕ) : ℝ) * 16 * ε ^ 2)) by
    simp [Finset.sum_const]; ring).trans_le
    (Finset.sum_le_sum fun t _ ↦ one_period_sin_lb hΔ hTK hε0 hε1 π t)

/-- Batch minimax reduction under `lbSinMeasure` for randomized causal policies. -/
theorem sin_batch_minimax_avg_lower_bound_rand {T K Δ : ℕ} (hΔ : 1 ≤ Δ) (hTK : T ≤ K * Δ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    {Ω : Type*} [MeasurableSpace Ω] (ρ : RandCausalPolicy Ω T) :
    (1 / 16 : ℝ) * (T : ℝ) * ε ^ 2 * Real.exp (-(((Δ - 1 : ℕ) : ℝ) * 16 * ε ^ 2)) ≤
      ((2 ^ K : ℕ) : ℝ)⁻¹ * ∑ σ : Fin K → Bool,
        expectedDynamicRegretRand 1 1 1 T ρ (sinBatchDist Δ ε σ) := by
  have _ := ρ.isProb_seed
  have hp : ∀ (σ : Fin K → Bool) (t : ℕ), IsProbabilityMeasure (sinBatchDist Δ ε σ t) :=
    fun σ t ↦ by rw [sinBatchDist]; split_ifs <;> exact (lbSinMeasure_props _).1
  have hs : ∀ (σ : Fin K → Bool) (t : ℕ), sinBatchDist Δ ε σ t (Set.Icc 0 1)ᶜ = 0 :=
    fun σ t ↦ by rw [sinBatchDist]; split_ifs <;> exact (lbSinMeasure_props _).2.1
  have hrew : ∀ σ : Fin K → Bool,
      expectedDynamicRegretRand 1 1 1 T ρ (sinBatchDist Δ ε σ) =
        ∫ u, expectedDynamicRegret 1 1 1 T (ρ.fixSeed u) (sinBatchDist Δ ε σ) ∂ρ.seed := fun σ ↦
    expectedDynamicRegret_randCausal_eq zero_le_one zero_le_one zero_le_one ρ
      (fun t _ ↦ hp σ t) (fun t _ ↦ hs σ t)
  simp_rw [hrew]
  have hint : ∀ σ : Fin K → Bool,
      Integrable (fun u ↦ expectedDynamicRegret 1 1 1 T (ρ.fixSeed u) (sinBatchDist Δ ε σ))
        ρ.seed := fun σ ↦ Integrable.of_bound (by
      have hm_t : ∀ t : Fin T, Measurable (fun u : Ω ↦ ∫ ω,
          (newsvendorCost 1 1 (sinBatchDist Δ ε σ t.val)
            (clampOrder 1 (ρ.decide t u (historyPrefix t ω))) -
            optNewsvendorCost 1 1 1 (sinBatchDist Δ ε σ t.val))
            ∂(Measure.pi fun i : Fin T ↦ sinBatchDist Δ ε σ i.val)) := fun t ↦ by
        have _ : ∀ i : Fin T, IsProbabilityMeasure (sinBatchDist Δ ε σ i.val) := fun i ↦ hp σ i.val
        have hcomp : Measurable (fun p : Ω × (Fin T → ℝ) ↦
            newsvendorCost 1 1 (sinBatchDist Δ ε σ t.val)
              (clampOrder 1 (ρ.decide t p.1 (historyPrefix t p.2))) -
              optNewsvendorCost 1 1 1 (sinBatchDist Δ ε σ t.val)) :=
          ((cont_cost_unit (hs σ t.val)).measurable.comp
            ((measurable_clampOrder 1).comp ((ρ.measurable_decide t).comp (measurable_fst.prodMk
              ((measurable_historyPrefix t).comp measurable_snd))))).sub measurable_const
        exact hcomp.stronglyMeasurable.integral_prod_right'.measurable
      exact (Finset.measurable_sum Finset.univ fun t _ ↦ hm_t t).aestronglyMeasurable) ((T : ℝ) * 2)
      (ae_of_all _ fun u ↦ by
        rw [Real.norm_of_nonneg (regret_nonneg_unit _ _)]
        exact regret_le_bound_unit (ρ.fixSeed u) (fun t _ ↦ hp σ t) (fun t _ ↦ hs σ t))
  rw [← integral_finsetSum Finset.univ fun σ _ ↦ hint σ, ← integral_const_mul]
  exact (show (1 / 16 : ℝ) * (T : ℝ) * ε ^ 2 * Real.exp (-(((Δ - 1 : ℕ) : ℝ) * 16 * ε ^ 2)) =
      ∫ _, ((1 / 16 : ℝ) * (T : ℝ) * ε ^ 2 *
        Real.exp (-(((Δ - 1 : ℕ) : ℝ) * 16 * ε ^ 2))) ∂ρ.seed by
      simp [integral_const, probReal_univ]).trans_le
    (integral_mono (integrable_const _) ((integrable_finsetSum _ fun σ _ ↦ hint σ).const_mul _)
      fun u ↦ sin_batch_minimax_avg_lower_bound hΔ hTK hε0 hε1 (ρ.fixSeed u))

end SmoothSinusoidal

end Papers.arxiv_2509_18709

end
