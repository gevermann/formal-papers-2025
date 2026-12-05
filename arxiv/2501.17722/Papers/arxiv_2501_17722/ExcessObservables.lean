module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadezhda Gribkova, Mengqi Wang, Ričardas
   Zitikis, "Fundamentals of non-parametric statistical inference for integrated quantiles",
   arXiv:2501.17722, https://arxiv.org/abs/2501.17722, DOI:
   https://doi.org/10.1016/j.risk.2025.100026. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17722.MomentClasses
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Layer Quantile Integrals, Excess Observables, and Fubini Moment and Variance Formulas

Upper, lower, and middle layer quantile integrals together with their boundary reductions,
`1`-Lipschitz excess observables, indicator integral representations, and Fubini expectation and
double-integral variance formulas.

## Main declarations

* `Papers.«arxiv-2501.17722».upperLayerInt`, `Papers.«arxiv-2501.17722».lowerLayerInt`,
  `Papers.«arxiv-2501.17722».middleLayerInt`, `Papers.«arxiv-2501.17722».upperExcessRV`,
  `Papers.«arxiv-2501.17722».lowerExcessRV`, `Papers.«arxiv-2501.17722».middleExcessRV`.
* Expectation and double-integral variance identities for `upperExcessRV`, `lowerExcessRV`, and
  `middleExcessRV`.

## Source correspondence

Formalizes Nadezhda Gribkova, Mengqi Wang, and Ričardas Zitikis, *Fundamentals of non-parametric
statistical inference for integrated quantiles*, `arXiv:2501.17722v3`
(`IntegratedQ-21.tex`):
* `\label{int-upper}`, `\label{note-1a}`, `\label{int-lower}`, `\label{note-1ab}`,
  `\label{int-middle}`, `\label{note-1b}`, `\label{quantile-middle-3}`, `\label{rv-upper}`,
  `\label{lemma-1upper}`, `\label{lemma-upper-eq1}`, `\label{lemma-upper-eq2}`,
  `\label{equation-0upper}`, `\label{normality-upper-var2}`, `\label{normality-upper-var2b}`,
  `\label{rv-lower}`, `\label{lemma-1lower}`, `\label{lemma-lower-eq1}`, `\label{lemma-lower-eq2}`,
  `\label{equation-0lower}`, `\label{normality-lower-var2}`, `\label{rv-middle}`, `\label{note-5}`,
  `\label{equation-0middle}`, `\label{normality-middle-var2}`.
-/

public section

namespace Papers.arxiv_2501_17722

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

private lemma ioo_ae_eq_union_excess {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    Set.Ioo a c =ᵐ[volume] Set.Ioo a b ∪ Set.Ioo b c := by
  rw [(Set.Ioc_union_Ioo_eq_Ioo hab.le hbc).symm]
  exact (Ioo_ae_eq_Ioc.symm).union .rfl
private lemma setIntegral_ioo_split {f : ℝ → ℝ} {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (hf : IntegrableOn f (Set.Ioo a c)) :
    ∫ u in Set.Ioo a c, f u = (∫ u in Set.Ioo a b, f u) + ∫ u in Set.Ioo b c, f u :=
  (setIntegral_congr_set (ioo_ae_eq_union_excess hab hbc)).trans <|
    setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2.1) measurableSet_Ioo
      (hf.mono_set (Set.Ioo_subset_Ioo le_rfl hbc.le))
      (hf.mono_set (Set.Ioo_subset_Ioo hab.le le_rfl))

/-! ### Layer quantile integrals, boundary identities, and excess observables -/

section CoreObservables

/-- Upper-layer quantile integral $\int_p^1 F^{-1}(u)\,\mathrm{d}u$ over `Set.Ioo p 1`. -/
noncomputable def upperLayerInt (F : ℝ → ℝ) (p : ℝ) : ℝ := ∫ u in Set.Ioo p 1, genInvCdf F u
theorem upperLayerInt_def (F : ℝ → ℝ) :
    upperLayerInt F = fun p ↦ ∫ u in Set.Ioo p 1, genInvCdf F u := (rfl)
@[simp, grind =] theorem upperLayerInt_apply (F : ℝ → ℝ) (p : ℝ) :
    upperLayerInt F p = ∫ u in Set.Ioo p 1, genInvCdf F u := (rfl)
/-- Lower-layer quantile integral $\int_0^p F^{-1}(u)\,\mathrm{d}u$ over `Set.Ioo 0 p`. -/
noncomputable def lowerLayerInt (F : ℝ → ℝ) (p : ℝ) : ℝ := ∫ u in Set.Ioo 0 p, genInvCdf F u
theorem lowerLayerInt_def (F : ℝ → ℝ) :
    lowerLayerInt F = fun p ↦ ∫ u in Set.Ioo 0 p, genInvCdf F u := (rfl)
@[simp, grind =] theorem lowerLayerInt_apply (F : ℝ → ℝ) (p : ℝ) :
    lowerLayerInt F p = ∫ u in Set.Ioo 0 p, genInvCdf F u := (rfl)
/-- Middle-layer quantile integral $\int_{p_1}^{p_2} F^{-1}(u)\,\mathrm{d}u$ over `Ioo p₁ p₂`. -/
noncomputable def middleLayerInt (F : ℝ → ℝ) (p₁ p₂ : ℝ) : ℝ := ∫ u in Set.Ioo p₁ p₂, genInvCdf F u
theorem middleLayerInt_def (F : ℝ → ℝ) :
    middleLayerInt F = fun p₁ p₂ ↦ ∫ u in Set.Ioo p₁ p₂, genInvCdf F u := (rfl)
@[simp, grind =] theorem middleLayerInt_apply (F : ℝ → ℝ) (p₁ p₂ : ℝ) :
    middleLayerInt F p₁ p₂ = ∫ u in Set.Ioo p₁ p₂, genInvCdf F u := (rfl)
/-- At `p = 0`, the upper-layer quantile integral coincides with `cdfMean F`. -/
theorem upperLayerInt_zero (F : ℝ → ℝ) : upperLayerInt F 0 = cdfMean F := by
  rw [upperLayerInt_apply, cdfMean_apply]
/-- At `p = 1`, the upper-layer quantile integral vanishes. -/
theorem upperLayerInt_one (F : ℝ → ℝ) : upperLayerInt F 1 = 0 := by
  rw [upperLayerInt_apply, Set.Ioo_self, setIntegral_empty]
/-- At `p = 0`, the lower-layer quantile integral vanishes. -/
theorem lowerLayerInt_zero (F : ℝ → ℝ) : lowerLayerInt F 0 = 0 := by
  rw [lowerLayerInt_apply, Set.Ioo_self, setIntegral_empty]
/-- At `p = 1`, the lower-layer quantile integral coincides with `cdfMean F`. -/
theorem lowerLayerInt_one (F : ℝ → ℝ) : lowerLayerInt F 1 = cdfMean F := by
  rw [lowerLayerInt_apply, cdfMean_apply]
/-- For `(p₁, p₂) = (0, 1)`, the middle-layer quantile integral coincides with `cdfMean F`. -/
theorem middleLayerInt_zero_one (F : ℝ → ℝ) : middleLayerInt F 0 1 = cdfMean F := by
  rw [middleLayerInt_apply, cdfMean_apply]
/-- When the lower endpoint is `0`, `middleLayerInt F 0 p` reduces to `lowerLayerInt F p`. -/
theorem middleLayerInt_zero_left (F : ℝ → ℝ) (p : ℝ) :
    middleLayerInt F 0 p = lowerLayerInt F p := (rfl)
/-- When the upper endpoint is `1`, `middleLayerInt F p 1` reduces to `upperLayerInt F p`. -/
theorem middleLayerInt_one_right (F : ℝ → ℝ) (p : ℝ) :
    middleLayerInt F p 1 = upperLayerInt F p := (rfl)

/-- Partition of `cdfMean F` into lower- and upper-layer quantile integrals at `p ∈ (0, 1)` when
`IsMomentCdf 1 F`. -/
theorem lowerLayerInt_add_upperLayerInt_eq_cdfMean {F : ℝ → ℝ} (hF : IsMomentCdf 1 F) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 1) :
    lowerLayerInt F p + upperLayerInt F p = cdfMean F := by
  rw [lowerLayerInt_apply, upperLayerInt_apply, cdfMean_apply]
  exact (setIntegral_ioo_split hp.1 hp.2
    ((isMomentCdf_one_iff_integrableOn_Ioo hF.isCdf).mp hF)).symm

/-- Decomposition of `middleLayerInt F p₁ p₂` as `lowerLayerInt F p₂ - lowerLayerInt F p₁` for
`IsLowerMomentCdf 1 F` and `0 < p₁ ≤ p₂ < 1`. -/
theorem middleLayerInt_eq_lowerLayerInt_sub {F : ℝ → ℝ} (hF : IsLowerMomentCdf 1 F) {p₁ p₂ : ℝ}
    (hp₁ : 0 < p₁) (hp₁₂ : p₁ ≤ p₂) (hp₂ : p₂ < 1) :
    middleLayerInt F p₁ p₂ = lowerLayerInt F p₂ - lowerLayerInt F p₁ := by
  rcases eq_or_lt_of_le hp₁₂ with rfl | hlt
  · rw [middleLayerInt_apply, Set.Ioo_self, setIntegral_empty, sub_self]
  · have hsplit := setIntegral_ioo_split hp₁ hlt
      ((isLowerMomentCdf_one_iff_integrableOn_Ioo hF.isCdf ⟨hp₁.trans hlt, hp₂⟩).mp hF)
    rw [middleLayerInt_apply, lowerLayerInt_apply, lowerLayerInt_apply]; linarith
/-- Upper excess observable `x ↦ max (x - genInvCdf F p) 0`. -/
noncomputable def upperExcessRV (F : ℝ → ℝ) (p x : ℝ) : ℝ := max (x - genInvCdf F p) 0
theorem upperExcessRV_def (F : ℝ → ℝ) (p : ℝ) :
    upperExcessRV F p = fun x ↦ max (x - genInvCdf F p) 0 := (rfl)
@[simp, grind =] theorem upperExcessRV_apply (F : ℝ → ℝ) (p x : ℝ) :
    upperExcessRV F p x = max (x - genInvCdf F p) 0 := (rfl)
/-- Lower excess observable `x ↦ max (genInvCdf F p - x) 0`. -/
noncomputable def lowerExcessRV (F : ℝ → ℝ) (p x : ℝ) : ℝ := max (genInvCdf F p - x) 0
theorem lowerExcessRV_def (F : ℝ → ℝ) (p : ℝ) :
    lowerExcessRV F p = fun x ↦ max (genInvCdf F p - x) 0 := (rfl)
@[simp, grind =] theorem lowerExcessRV_apply (F : ℝ → ℝ) (p x : ℝ) :
    lowerExcessRV F p x = max (genInvCdf F p - x) 0 := (rfl)
/-- Middle excess observable `x ↦ max (genInvCdf F p₂ - x) 0 - max (genInvCdf F p₁ - x) 0`. -/
noncomputable def middleExcessRV (F : ℝ → ℝ) (p₁ p₂ x : ℝ) : ℝ :=
  max (genInvCdf F p₂ - x) 0 - max (genInvCdf F p₁ - x) 0
theorem middleExcessRV_def (F : ℝ → ℝ) (p₁ p₂ : ℝ) :
    middleExcessRV F p₁ p₂ = fun x ↦ max (genInvCdf F p₂ - x) 0 - max (genInvCdf F p₁ - x) 0 :=
  (rfl)
@[simp, grind =] theorem middleExcessRV_apply (F : ℝ → ℝ) (p₁ p₂ x : ℝ) :
    middleExcessRV F p₁ p₂ x = max (genInvCdf F p₂ - x) 0 - max (genInvCdf F p₁ - x) 0 := (rfl)

private lemma abs_max_zero_sub_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb <;>
    simp only [max_eq_right, max_eq_left, ha, hb, sub_self, abs_zero]
  · exact abs_nonneg _
  · rw [zero_sub, abs_neg, abs_of_nonneg hb]; exact le_trans (by linarith) (neg_le_abs _)
  · rw [sub_zero, abs_of_nonneg ha]; exact le_trans (by linarith) (le_abs_self _)
  · rfl
/-- `upperExcessRV F p` is `1`-Lipschitz on `ℝ`. -/
theorem abs_upperExcessRV_sub_le (F : ℝ → ℝ) (p x y : ℝ) :
    |upperExcessRV F p x - upperExcessRV F p y| ≤ |x - y| := by
  simpa only [upperExcessRV_apply, sub_sub_sub_cancel_right] using
    abs_max_zero_sub_le (x - genInvCdf F p) (y - genInvCdf F p)
/-- `lowerExcessRV F p` is `1`-Lipschitz on `ℝ`. -/
theorem abs_lowerExcessRV_sub_le (F : ℝ → ℝ) (p x y : ℝ) :
    |lowerExcessRV F p x - lowerExcessRV F p y| ≤ |x - y| := by
  simpa only [lowerExcessRV_apply, sub_sub_sub_cancel_left, abs_sub_comm] using
    abs_max_zero_sub_le (genInvCdf F p - x) (genInvCdf F p - y)
/-- `middleExcessRV F p₁ p₂` is `1`-Lipschitz when `genInvCdf F p₁ ≤ genInvCdf F p₂`. -/
theorem abs_middleExcessRV_sub_le (F : ℝ → ℝ) {p₁ p₂ : ℝ}
    (hq : genInvCdf F p₁ ≤ genInvCdf F p₂) (x y : ℝ) :
    |middleExcessRV F p₁ p₂ x - middleExcessRV F p₁ p₂ y| ≤ |x - y| := by
  set a := genInvCdf F p₁; set b := genInvCdf F p₂
  have hcl (z : ℝ) : middleExcessRV F p₁ p₂ z = b - min (max z a) b := by
    rw [middleExcessRV_apply]
    rcases le_total z a with h1 | h1
    · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_right h1, min_eq_left hq]
      ring
    · rcases le_total z b with h2 | h2
      · rw [max_eq_left (by linarith), max_eq_right (by linarith), max_eq_left h1, min_eq_left h2]
        ring
      · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_left h1,
          min_eq_right h2]; ring
  have hstep (u v : ℝ) : min (max u a) b - min (max v a) b ≤ |u - v| := by
    have hm1 : max u a ≤ max v a + |u - v| :=
      max_le (by linarith [le_abs_self (u - v), le_max_left v a])
        (by linarith [le_max_right v a, abs_nonneg (u - v)])
    have hm2 : min (max u a) b - |u - v| ≤ min (max v a) b :=
      le_min (by linarith [min_le_left (max u a) b])
        (by linarith [min_le_right (max u a) b, abs_nonneg (u - v)])
    linarith
  rw [hcl x, hcl y, sub_sub_sub_cancel_left, abs_le]
  exact ⟨by linarith [hstep x y], by linarith [hstep y x, abs_sub_comm y x]⟩
/-- `upperExcessRV F p` is measurable on `ℝ`. -/
@[fun_prop] theorem measurable_upperExcessRV (F : ℝ → ℝ) (p : ℝ) :
    Measurable (upperExcessRV F p) := by rw [upperExcessRV_def]; fun_prop
/-- `lowerExcessRV F p` is measurable on `ℝ`. -/
@[fun_prop] theorem measurable_lowerExcessRV (F : ℝ → ℝ) (p : ℝ) :
    Measurable (lowerExcessRV F p) := by rw [lowerExcessRV_def]; fun_prop
/-- `middleExcessRV F p₁ p₂` is measurable on `ℝ`. -/
@[fun_prop] theorem measurable_middleExcessRV (F : ℝ → ℝ) (p₁ p₂ : ℝ) :
    Measurable (middleExcessRV F p₁ p₂) := by rw [middleExcessRV_def]; fun_prop
/-- For `IsCdf F` and `0 < p₁ ≤ p₂ < 1`, `middleExcessRV F p₁ p₂` takes values in
`Set.Icc 0 (genInvCdf F p₂ - genInvCdf F p₁)`. -/
theorem middleExcessRV_mem_Icc {F : ℝ → ℝ} (hF : IsCdf F) {p₁ p₂ : ℝ} (hp₁ : 0 < p₁)
    (hp₁₂ : p₁ ≤ p₂) (hp₂ : p₂ < 1) (x : ℝ) :
    middleExcessRV F p₁ p₂ x ∈ Set.Icc 0 (genInvCdf F p₂ - genInvCdf F p₁) := by
  have hq := hF.genInvCdf_mono hp₁ hp₁₂ hp₂
  refine ⟨sub_nonneg.mpr (max_le_max_right 0 (sub_le_sub_right hq x)), ?_⟩
  rw [middleExcessRV_apply]
  rcases le_total (genInvCdf F p₁ - x) 0 with h1 | h1 <;>
  rcases le_total (genInvCdf F p₂ - x) 0 with h2 | h2 <;>
  simp only [max_eq_right, max_eq_left, h1, h2] <;> linarith
/-- Indicator-integral representation of `upperExcessRV`. -/
theorem upperExcessRV_eq_setIntegral_indicator (F : ℝ → ℝ) (p x : ℝ) :
    upperExcessRV F p x =
      ∫ y in Set.Ioi (genInvCdf F p), (Set.Ioi y).indicator (1 : ℝ → ℝ) x := by
  have hfun : (fun y : ℝ ↦ (Set.Ioi y).indicator (1 : ℝ → ℝ) x) =
      (Set.Iio x).indicator (fun _ ↦ (1 : ℝ)) := by ext y; simp [Set.indicator_apply]
  rw [upperExcessRV_apply, hfun, setIntegral_indicator measurableSet_Iio,
    setIntegral_const, smul_eq_mul, mul_one, Set.Ioi_inter_Iio, Measure.real, Real.volume_Ioo]
  rcases le_total (x - genInvCdf F p) 0 with h | h
  · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.toReal_zero]
  · rw [max_eq_left h, ENNReal.toReal_ofReal h]
/-- Indicator-integral representation of `lowerExcessRV`. -/
theorem lowerExcessRV_eq_setIntegral_indicator (F : ℝ → ℝ) (p x : ℝ) :
    lowerExcessRV F p x =
      ∫ y in Set.Iic (genInvCdf F p), (Set.Iic y).indicator (1 : ℝ → ℝ) x := by
  have hfun : (fun y : ℝ ↦ (Set.Iic y).indicator (1 : ℝ → ℝ) x) =
      (Set.Ici x).indicator (fun _ ↦ (1 : ℝ)) := by ext y; simp [Set.indicator_apply]
  rw [lowerExcessRV_apply, hfun, setIntegral_indicator measurableSet_Ici,
    setIntegral_const, smul_eq_mul, mul_one, Set.Iic_inter_Ici, Measure.real, Real.volume_Icc]
  rcases le_total (genInvCdf F p - x) 0 with h | h
  · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.toReal_zero]
  · rw [max_eq_left h, ENNReal.toReal_ofReal h]
/-- Indicator-integral representation of `middleExcessRV` when `genInvCdf F p₁ ≤ genInvCdf F p₂`. -/
theorem middleExcessRV_eq_intervalIntegral_indicator (F : ℝ → ℝ) {p₁ p₂ : ℝ}
    (hq : genInvCdf F p₁ ≤ genInvCdf F p₂) (x : ℝ) :
    middleExcessRV F p₁ p₂ x =
      ∫ y in genInvCdf F p₁..genInvCdf F p₂, (Set.Iic y).indicator (1 : ℝ → ℝ) x := by
  have hfun : (fun y : ℝ ↦ (Set.Iic y).indicator (1 : ℝ → ℝ) x) =
      (Set.Ici x).indicator (fun _ ↦ (1 : ℝ)) := by ext y; simp [Set.indicator_apply]
  rw [intervalIntegral.integral_of_le hq, hfun, setIntegral_indicator measurableSet_Ici,
    setIntegral_const, smul_eq_mul, mul_one, Measure.real, middleExcessRV_apply]
  by_cases h1 : x ≤ genInvCdf F p₁
  · have hi : Set.Ioc (genInvCdf F p₁) (genInvCdf F p₂) ∩ Set.Ici x =
        Set.Ioc (genInvCdf F p₁) (genInvCdf F p₂) :=
      Set.inter_eq_left.mpr fun _ hy ↦ h1.trans hy.1.le
    rw [hi, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hq),
      max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  · push Not at h1
    have hi : Set.Ioc (genInvCdf F p₁) (genInvCdf F p₂) ∩ Set.Ici x =
        Set.Icc x (genInvCdf F p₂) := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_Icc]
      exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨h1.trans_le h.1, h.2⟩, h.1⟩⟩
    rw [hi, Real.volume_Icc]
    rcases le_total x (genInvCdf F p₂) with h2 | h2
    · rw [ENNReal.toReal_ofReal (sub_nonneg.mpr h2), max_eq_left (by linarith),
        max_eq_right (by linarith), sub_zero]
    · rw [ENNReal.ofReal_of_nonpos (by linarith), ENNReal.toReal_zero,
        max_eq_right (by linarith), max_eq_right (by linarith), sub_self]
end CoreObservables

/-! ### Fubini moment and variance identities for excess random variables -/

section ExcessMoments

private lemma measurable_indicator_Ioi_pair :
    Measurable fun r : ℝ × ℝ ↦ (Set.Ioi r.2).indicator (1 : ℝ → ℝ) r.1 :=
  (show (fun r : ℝ × ℝ ↦ (Set.Ioi r.2).indicator (1 : ℝ → ℝ) r.1) =
    {r : ℝ × ℝ | r.2 < r.1}.indicator 1 by ext ⟨z, y⟩; simp [Set.indicator_apply]) ▸
    measurable_const.indicator (measurableSet_lt measurable_snd measurable_fst)
private lemma measurable_indicator_Iic_pair :
    Measurable fun r : ℝ × ℝ ↦ (Set.Iic r.2).indicator (1 : ℝ → ℝ) r.1 :=
  (show (fun r : ℝ × ℝ ↦ (Set.Iic r.2).indicator (1 : ℝ → ℝ) r.1) =
    {r : ℝ × ℝ | r.1 ≤ r.2}.indicator 1 by ext ⟨z, y⟩; simp [Set.indicator_apply]) ▸
    measurable_const.indicator (measurableSet_le measurable_fst measurable_snd)
private lemma integrableOn_indicator_Ioi (q z : ℝ) :
    IntegrableOn (fun y ↦ (Set.Ioi y).indicator (1 : ℝ → ℝ) z) (Set.Ioi q) := by
  have hfun : (fun y : ℝ ↦ (Set.Ioi y).indicator (1 : ℝ → ℝ) z) =
      (Set.Iio z).indicator (fun _ ↦ (1 : ℝ)) := by ext y; simp [Set.indicator_apply]
  rw [hfun, IntegrableOn, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
    Measure.restrict_restrict measurableSet_Iio, Set.Iio_inter_Ioi]
  exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
private lemma integrableOn_indicator_Iic_Iic (q z : ℝ) :
    IntegrableOn (fun y ↦ (Set.Iic y).indicator (1 : ℝ → ℝ) z) (Set.Iic q) := by
  have hfun : (fun y : ℝ ↦ (Set.Iic y).indicator (1 : ℝ → ℝ) z) =
      (Set.Ici z).indicator (fun _ ↦ (1 : ℝ)) := by ext y; simp [Set.indicator_apply]
  rw [hfun, IntegrableOn, integrable_indicator_iff measurableSet_Ici, IntegrableOn,
    Measure.restrict_restrict measurableSet_Ici, Set.Ici_inter_Iic]
  exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
private lemma integral_indicator_Ioi_eq {F : ℝ → ℝ} (hF : IsCdf F) (y : ℝ) :
    ∫ x, (Set.Ioi y).indicator (1 : ℝ → ℝ) x ∂hF.toStieltjesFunction.measure = 1 - F y := by
  have : IsProbabilityMeasure hF.toStieltjesFunction.measure := hF.isProbabilityMeasure_measure
  rw [integral_indicator_one measurableSet_Ioi, Measure.measureReal_Ioi_eq_one_sub_cdf,
    hF.cdf_measure]
private lemma integral_indicator_Iic_eq {F : ℝ → ℝ} (hF : IsCdf F) (y : ℝ) :
    ∫ x, (Set.Iic y).indicator (1 : ℝ → ℝ) x ∂hF.toStieltjesFunction.measure = F y := by
  have : IsProbabilityMeasure hF.toStieltjesFunction.measure := hF.isProbabilityMeasure_measure
  rw [integral_indicator_one measurableSet_Iic, ← cdf_eq_real, hF.cdf_measure]

private lemma integral_centered_Iic_mul {F : ℝ → ℝ} (hF : IsCdf F) (x y : ℝ) :
    ∫ z, ((Set.Iic x).indicator (1 : ℝ → ℝ) z - F x) *
        ((Set.Iic y).indicator (1 : ℝ → ℝ) z - F y) ∂hF.toStieltjesFunction.measure =
      F (min x y) - F x * F y := by
  have : IsProbabilityMeasure hF.toStieltjesFunction.measure := hF.isProbabilityMeasure_measure
  set μ := hF.toStieltjesFunction.measure
  have hmul (z : ℝ) :
      ((Set.Iic x).indicator (1 : ℝ → ℝ) z - F x) * ((Set.Iic y).indicator (1 : ℝ → ℝ) z - F y) =
      ((Set.Iic (min x y)).indicator (1 : ℝ → ℝ) z - F y * (Set.Iic x).indicator (1 : ℝ → ℝ) z) -
        F x * (Set.Iic y).indicator (1 : ℝ → ℝ) z + F x * F y := by
    have hinter : (Set.Iic x).indicator (1 : ℝ → ℝ) z * (Set.Iic y).indicator (1 : ℝ → ℝ) z =
        (Set.Iic (min x y)).indicator (1 : ℝ → ℝ) z := by
      by_cases hx : z ≤ x <;> by_cases hy : z ≤ y <;> simp [hx, hy, le_min_iff]
    linarith [hinter]
  simp_rw [hmul]
  have hi (t : ℝ) : Integrable (fun z ↦ (Set.Iic t).indicator (1 : ℝ → ℝ) z) μ :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  have h1 : Integrable (fun z ↦ (Set.Iic (min x y)).indicator (1 : ℝ → ℝ) z -
      F y * (Set.Iic x).indicator (1 : ℝ → ℝ) z) μ := (hi (min x y)).sub ((hi x).const_mul (F y))
  have h2 : Integrable (fun z ↦
      ((Set.Iic (min x y)).indicator (1 : ℝ → ℝ) z - F y * (Set.Iic x).indicator (1 : ℝ → ℝ) z) -
      F x * (Set.Iic y).indicator (1 : ℝ → ℝ) z) μ := h1.sub ((hi y).const_mul (F x))
  rw [integral_add h2 (integrable_const _), integral_sub h1 ((hi y).const_mul (F x)),
    integral_sub (hi (min x y)) ((hi x).const_mul (F y)),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
    integral_indicator_Iic_eq hF, integral_indicator_Iic_eq hF, integral_indicator_Iic_eq hF]
  ring

private lemma variance_comp_eq_variance_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) {f : ℝ → ℝ} (hf : Measurable f) :
    Var[fun ω ↦ f (X ω); P] = Var[f; P.map X] := by
  have hcomp : AEMeasurable (fun ω ↦ f (X ω)) P := hf.comp_aemeasurable hX
  rw [variance_eq_integral hcomp, variance_eq_integral hf.aemeasurable,
    integral_map hX hf.aestronglyMeasurable,
    integral_map hX ((hf.sub_const _).pow_const 2).aestronglyMeasurable]
private lemma variance_comp_eq_variance_genInvCdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ℝ → ℝ} (hF : IsCdf F) {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hFX : ∀ x, P.real {ω | X ω ≤ x} = F x) {f : ℝ → ℝ} (hf : Measurable f) :
    Var[fun ω ↦ f (X ω); P] = Var[fun u ↦ f (genInvCdf F u); volume.restrict (Set.Ioo 0 1)] := by
  rw [variance_comp_eq_variance_map hX hf, map_eq_stieltjesMeasure_of_cdf_eq hF hX hFX,
    ← (measurePreserving_genInvCdf hF).map_eq,
    ← variance_comp_eq_variance_map (measurable_genInvCdf hF).aemeasurable hf]

private lemma fubini_nonneg_kernel {μ : Measure ℝ} [IsProbabilityMeasure μ] {s : Set ℝ}
    {h : ℝ → ℝ} (hh_int : Integrable h μ) {a : ℝ → ℝ → ℝ}
    (ha_meas : Measurable fun r : ℝ × ℝ ↦ a r.1 r.2) (ha_nn : ∀ z y, 0 ≤ a z y)
    (ha_int : ∀ z, IntegrableOn (a z) s) (ha_eq : ∀ z, h z = ∫ y in s, a z y)
    {b : ℝ → ℝ} (hb_eq : ∀ y, ∫ z, a z y ∂μ = b y) :
    IntegrableOn b s ∧ ∫ z, h z ∂μ = ∫ y in s, b y := by
  have hprod : Integrable (fun r : ℝ × ℝ ↦ a r.1 r.2) (μ.prod (volume.restrict s)) :=
    (integrable_prod_iff ha_meas.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall ha_int, hh_int.congr (Eventually.of_forall fun z ↦
        (ha_eq z).trans (integral_congr_ae (Eventually.of_forall fun y ↦
          (Real.norm_of_nonneg (ha_nn z y)).symm)))⟩
  exact ⟨(funext hb_eq) ▸ hprod.integral_prod_right, by
    simp_rw [ha_eq, ← hb_eq]; exact integral_integral_swap (f := a) hprod⟩

private lemma variance_eq_double_integral_of_kernel {F : ℝ → ℝ} (hF : IsCdf F) {s : Set ℝ}
    (hs : MeasurableSet s) {h : ℝ → ℝ} (hh_meas : Measurable h)
    (hh_lp : MemLp h 2 hF.toStieltjesFunction.measure)
    {a : ℝ → ℝ → ℝ} (ha_meas : Measurable fun r : ℝ × ℝ ↦ a r.1 r.2) (ha_nn : ∀ z y, 0 ≤ a z y)
    (ha_int : ∀ z, IntegrableOn (a z) s) (ha_eq : ∀ z, h z = ∫ y in s, a z y)
    {b : ℝ → ℝ} (hb_meas : Measurable b) (hb_nn : ∀ y, 0 ≤ b y)
    (hb_eq : ∀ y, ∫ z, a z y ∂hF.toStieltjesFunction.measure = b y)
    (hinner : ∀ x y, ∫ z, (a z x - b x) * (a z y - b y) ∂hF.toStieltjesFunction.measure =
      F (min x y) - F x * F y) :
    Var[h; hF.toStieltjesFunction.measure] =
      ∫ x in s, ∫ y in s, (F (min x y) - F x * F y) := by
  have : IsProbabilityMeasure hF.toStieltjesFunction.measure := hF.isProbabilityMeasure_measure
  set μ := hF.toStieltjesFunction.measure; set ν := volume.restrict s
  obtain ⟨hb_int, hh_mean⟩ :=
    fubini_nonneg_kernel (hh_lp.integrable one_le_two) ha_meas ha_nn ha_int ha_eq hb_eq
  let g : ℝ → ℝ → ℝ := fun z y ↦ a z y - b y
  have hg_meas : Measurable fun r : ℝ × ℝ ↦ g r.1 r.2 :=
    ha_meas.sub (hb_meas.comp measurable_snd)
  have hg_int (z : ℝ) : Integrable (g z) ν := (ha_int z).sub hb_int
  have hsq (z : ℝ) : (h z - ∫ w, h w ∂μ) ^ 2 = ∫ xy, g z xy.1 * g z xy.2 ∂(ν.prod ν) := by
    rw [ha_eq z, hh_mean, ← integral_sub (ha_int z) hb_int, pow_two,
      ← integral_prod_mul (f := g z) (g := g z)]
  have hmeas_p : AEStronglyMeasurable (fun p : ℝ × (ℝ × ℝ) ↦ g p.1 p.2.1 * g p.1 p.2.2)
      (μ.prod (ν.prod ν)) :=
    ((hg_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (hg_meas.comp (measurable_fst.prodMk
        (measurable_snd.comp measurable_snd)))).aestronglyMeasurable
  have hdom : Integrable (fun z ↦ (h z + ∫ y in s, b y) ^ 2) μ :=
    (hh_lp.add (memLp_const (∫ y in s, b y))).integrable_sq
  have h_prod_int : Integrable (fun p : ℝ × (ℝ × ℝ) ↦ g p.1 p.2.1 * g p.1 p.2.2)
      (μ.prod (ν.prod ν)) := by
    rw [integrable_prod_iff hmeas_p]
    refine ⟨Eventually.of_forall fun z ↦ (hg_int z).mul_prod (hg_int z),
      hdom.mono' hmeas_p.norm.integral_prod_right' (Eventually.of_forall fun z ↦ ?_)⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have heq : (fun xy : ℝ × ℝ ↦ ‖g z xy.1 * g z xy.2‖) =
        fun xy : ℝ × ℝ ↦ |g z xy.1| * |g z xy.2| := by ext xy; simp [Real.norm_eq_abs]
    rw [heq, integral_prod_mul (f := fun y ↦ |g z y|) (g := fun y ↦ |g z y|), ← pow_two]
    have hsum : Integrable (fun y ↦ a z y + b y) ν := (ha_int z).add hb_int
    have hle : ∫ y in s, |g z y| ≤ h z + ∫ y in s, b y :=
      (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _) hsum
        (Eventually.of_forall fun y ↦ (abs_sub _ _).trans_eq
          (by rw [abs_of_nonneg (ha_nn z y), abs_of_nonneg (hb_nn y)]))).trans_eq
        (by rw [integral_add (ha_int z) hb_int, ← ha_eq z])
    exact pow_le_pow_left₀ (integral_nonneg fun _ ↦ abs_nonneg _) hle 2
  rw [variance_eq_integral hh_meas.aemeasurable]; simp_rw [hsq]
  rw [integral_integral_swap h_prod_int, integral_prod _ h_prod_int.integral_prod_right]
  exact setIntegral_congr_fun hs fun x _ ↦ setIntegral_congr_fun hs fun y _ ↦ hinner x y

section WithProbSpace
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma integrable_comp_of_cdf {F : ℝ → ℝ} (hF : IsCdf F) {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hFX : ∀ x, P.real {ω | X ω ≤ x} = F x) {f : ℝ → ℝ}
    (hf : Integrable f hF.toStieltjesFunction.measure) : Integrable (fun ω ↦ f (X ω)) P := by
  rw [← map_eq_stieltjesMeasure_of_cdf_eq hF hX hFX] at hf
  exact (integrable_map_measure hf.aestronglyMeasurable hX).mp hf
private lemma memLp_comp_of_cdf {F : ℝ → ℝ} (hF : IsCdf F) {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hFX : ∀ x, P.real {ω | X ω ≤ x} = F x) {f : ℝ → ℝ} {r : ℝ≥0∞}
    (hf : MemLp f r hF.toStieltjesFunction.measure) : MemLp (fun ω ↦ f (X ω)) r P := by
  rw [← map_eq_stieltjesMeasure_of_cdf_eq hF hX hFX] at hf
  exact (memLp_map_measure_iff hf.aestronglyMeasurable hX).mp hf
private lemma integral_comp_of_cdf {F : ℝ → ℝ} (hF : IsCdf F) {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hFX : ∀ x, P.real {ω | X ω ≤ x} = F x) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ ω, f (X ω) ∂P = ∫ x, f x ∂hF.toStieltjesFunction.measure := by
  rw [← integral_map hX hf.aestronglyMeasurable, map_eq_stieltjesMeasure_of_cdf_eq hF hX hFX]

private lemma IsUpperMomentCdf.integral_upperExcessRV_stieltjes {F : ℝ → ℝ}
    (hF : IsUpperMomentCdf 1 F) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    Integrable (upperExcessRV F p) hF.isCdf.toStieltjesFunction.measure ∧
      IntegrableOn (fun x ↦ 1 - F x) (Set.Ioi (genInvCdf F p)) ∧
      ∫ x, upperExcessRV F p x ∂hF.isCdf.toStieltjesFunction.measure =
        ∫ x in Set.Ioi (genInvCdf F p), (1 - F x) ∧
      ∫ x, upperExcessRV F p x ∂hF.isCdf.toStieltjesFunction.measure =
        upperLayerInt F p - (1 - p) * genInvCdf F p := by
  have hFc : IsCdf F := hF.isCdf
  have : IsProbabilityMeasure hFc.toStieltjesFunction.measure := hFc.isProbabilityMeasure_measure
  set μ := hFc.toStieltjesFunction.measure; set q := genInvCdf F p
  have hU_int : Integrable (upperExcessRV F p) μ := by
    refine (((isUpperMomentCdf_one_iff_integrable hFc).mp hF).add (integrable_const |q|)).mono'
      (measurable_upperExcessRV F p).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, upperExcessRV_apply, abs_of_nonneg (le_max_right _ _), Pi.add_apply]
    rcases le_total (x - q) 0 with h | h
    · rw [max_eq_right h]; linarith [le_max_right x 0, abs_nonneg q]
    · rw [max_eq_left h]; linarith [le_max_left x 0, neg_abs_le q]
  obtain ⟨htail_int, hlayer⟩ := fubini_nonneg_kernel hU_int measurable_indicator_Ioi_pair
    (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (integrableOn_indicator_Ioi q)
    (upperExcessRV_eq_setIntegral_indicator F p) (integral_indicator_Ioi_eq hFc)
  have hquant : ∫ x, upperExcessRV F p x ∂μ = upperLayerInt F p - (1 - p) * q := by
    rw [← setIntegral_comp_genInvCdf hFc (measurable_upperExcessRV F p),
      setIntegral_ioo_split hp.1 hp.2
        ((integrableOn_comp_genInvCdf_iff hFc (measurable_upperExcessRV F p)).mpr hU_int),
      setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
        rw [upperExcessRV_apply,
          max_eq_right (sub_nonpos.mpr (hFc.genInvCdf_mono hu.1 hu.2.le hp.2))],
      zero_add, setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
        rw [upperExcessRV_apply,
          max_eq_left (sub_nonneg.mpr (hFc.genInvCdf_mono hp.1 hu.1.le hu.2))],
      integral_sub ((isUpperMomentCdf_one_iff_integrableOn_Ioo hFc hp).mp hF)
        (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)),
      setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2.le), upperLayerInt_apply]
  exact ⟨hU_int, htail_int, hlayer, hquant⟩

/-- `upperExcessRV F p (X ω)` is `P`-integrable when `IsUpperMomentCdf 1 F` and `p ∈ (0, 1)`. -/
theorem IsUpperMomentCdf.integrable_upperExcessRV {F : ℝ → ℝ} (hF : IsUpperMomentCdf 1 F)
    {X : Ω → ℝ} (hX : AEMeasurable X P) (hFX : ∀ x, P.real {ω | X ω ≤ x} = F x) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 1) : Integrable (fun ω ↦ upperExcessRV F p (X ω)) P :=
  integrable_comp_of_cdf hF.isCdf hX hFX (hF.integral_upperExcessRV_stieltjes hp).1
/-- `x ↦ 1 - F x` is integrable on `Ioi (genInvCdf F p)` when `IsUpperMomentCdf 1 F`. -/
theorem IsUpperMomentCdf.integrableOn_one_sub_Ioi {F : ℝ → ℝ} (hF : IsUpperMomentCdf 1 F)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) : IntegrableOn (fun x ↦ 1 - F x) (Set.Ioi (genInvCdf F p)) :=
  (hF.integral_upperExcessRV_stieltjes hp).2.1
/-- Expectation of `upperExcessRV F p (X ω)` as survival integral over `Ioi (genInvCdf F p)`. -/
theorem IsUpperMomentCdf.integral_upperExcessRV_eq_setIntegral_one_sub {F : ℝ → ℝ}
    (hF : IsUpperMomentCdf 1 F) {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hFX : ∀ x, P.real {ω | X ω ≤ x} = F x) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ∫ ω, upperExcessRV F p (X ω) ∂P = ∫ x in Set.Ioi (genInvCdf F p), (1 - F x) :=
  (integral_comp_of_cdf hF.isCdf hX hFX (measurable_upperExcessRV F p)).trans
    (hF.integral_upperExcessRV_stieltjes hp).2.2.1
/-- Expectation of `upperExcessRV F p (X ω)` in terms of `upperLayerInt F p`. -/
theorem IsUpperMomentCdf.integral_upperExcessRV_eq_upperLayerInt {F : ℝ → ℝ}
    (hF : IsUpperMomentCdf 1 F) {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hFX : ∀ x, P.real {ω | X ω ≤ x} = F x) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ∫ ω, upperExcessRV F p (X ω) ∂P = upperLayerInt F p - (1 - p) * genInvCdf F p :=
  (integral_comp_of_cdf hF.isCdf hX hFX (measurable_upperExcessRV F p)).trans
    (hF.integral_upperExcessRV_stieltjes hp).2.2.2
/-- Upper-layer tail identity expressing `upperLayerInt F p` via `Set.Ioi (genInvCdf F p)`. -/
theorem IsUpperMomentCdf.upperLayerInt_eq_add_setIntegral {F : ℝ → ℝ} (hF : IsUpperMomentCdf 1 F)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    upperLayerInt F p = (1 - p) * genInvCdf F p + ∫ x in Set.Ioi (genInvCdf F p), (1 - F x) := by
  have ⟨_, _, h1, h2⟩ := hF.integral_upperExcessRV_stieltjes hp; linarith

private lemma IsUpperMomentCdf.memLp_two_upperExcessRV_stieltjes {F : ℝ → ℝ}
    (hF : IsUpperMomentCdf 2 F) {p : ℝ} :
    MemLp (upperExcessRV F p) 2 hF.isCdf.toStieltjesFunction.measure := by
  have : IsProbabilityMeasure hF.isCdf.toStieltjesFunction.measure :=
    hF.isCdf.isProbabilityMeasure_measure
  rw [memLp_two_iff_integrable_sq (measurable_upperExcessRV F p).aestronglyMeasurable]
  refine ((((isUpperMomentCdf_two_iff_integrable hF.isCdf).mp hF).const_mul 2).add
      (integrable_const (2 * genInvCdf F p ^ 2))).mono'
    ((measurable_upperExcessRV F p).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), upperExcessRV_apply, Pi.add_apply]
  rcases le_total (x - genInvCdf F p) 0 with h | h
  · rw [max_eq_right h, zero_pow two_ne_zero]; positivity
  · rw [max_eq_left h]
    nlinarith [sub_le_sub_right (le_max_left x 0) (genInvCdf F p),
      sq_nonneg (max x 0 + genInvCdf F p)]
/-- `upperExcessRV F p (X ω)` belongs to `L²(P)` when `IsUpperMomentCdf 2 F`. -/
theorem IsUpperMomentCdf.memLp_two_upperExcessRV {F : ℝ → ℝ} (hF : IsUpperMomentCdf 2 F)
    {X : Ω → ℝ} (hX : AEMeasurable X P) (hFX : ∀ x, P.real {ω | X ω ≤ x} = F x) {p : ℝ} :
    MemLp (fun ω ↦ upperExcessRV F p (X ω)) 2 P :=
  memLp_comp_of_cdf hF.isCdf hX hFX hF.memLp_two_upperExcessRV_stieltjes
/-- Double-integral covariance-kernel formula for the variance of `upperExcessRV F p (X ω)`. -/
theorem IsUpperMomentCdf.variance_upperExcessRV_eq_double_integral {F : ℝ → ℝ}
    (hF : IsUpperMomentCdf 2 F) {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hFX : ∀ x, P.real {ω | X ω ≤ x} = F x) {p : ℝ} :
    Var[fun ω ↦ upperExcessRV F p (X ω); P] =
      ∫ x in Set.Ioi (genInvCdf F p), ∫ y in Set.Ioi (genInvCdf F p),
        (F (min x y) - F x * F y) := by
  have hFc : IsCdf F := hF.isCdf
  rw [variance_comp_eq_variance_map hX (measurable_upperExcessRV F p),
    map_eq_stieltjesMeasure_of_cdf_eq hFc hX hFX]
  refine variance_eq_double_integral_of_kernel hFc measurableSet_Ioi
    (measurable_upperExcessRV F p) hF.memLp_two_upperExcessRV_stieltjes
    (a := fun z y ↦ (Set.Ioi y).indicator (1 : ℝ → ℝ) z)
    measurable_indicator_Ioi_pair (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    (integrableOn_indicator_Ioi _) (upperExcessRV_eq_setIntegral_indicator F p)
    (b := fun y ↦ 1 - F y) (measurable_const.sub hFc.monotone.measurable)
    (fun y ↦ sub_nonneg.mpr (hFc.le_one y)) (integral_indicator_Ioi_eq hFc) fun x y ↦ ?_
  have hsub (z t : ℝ) : (Set.Ioi t).indicator (1 : ℝ → ℝ) z - (1 - F t) =
      -((Set.Iic t).indicator (1 : ℝ → ℝ) z - F t) := by
    by_cases hzt : z ≤ t
    · rw [Set.indicator_of_notMem (not_lt.mpr hzt), Set.indicator_of_mem hzt, Pi.one_apply]; ring
    · rw [Set.indicator_of_mem (not_le.mp hzt), Set.indicator_of_notMem hzt, Pi.one_apply]; ring
  exact (integral_congr_ae (Eventually.of_forall fun z ↦ by rw [hsub z x, hsub z y, neg_mul_neg])
    ).trans (integral_centered_Iic_mul hFc x y)
/-- Quantile pushforward variance formula for `upperExcessRV F p (X ω)`. -/
theorem IsUpperMomentCdf.variance_upperExcessRV_eq_variance_genInvCdf {F : ℝ → ℝ}
    (hF : IsUpperMomentCdf 2 F) {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hFX : ∀ x, P.real {ω | X ω ≤ x} = F x) {p : ℝ} :
    Var[fun ω ↦ upperExcessRV F p (X ω); P] =
      Var[fun u ↦ max (genInvCdf F u - genInvCdf F p) 0; volume.restrict (Set.Ioo 0 1)] :=
  variance_comp_eq_variance_genInvCdf hF.isCdf hX hFX (measurable_upperExcessRV F p)

private lemma IsLowerMomentCdf.integral_lowerExcessRV_stieltjes {F : ℝ → ℝ}
    (hF : IsLowerMomentCdf 1 F) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    Integrable (lowerExcessRV F p) hF.isCdf.toStieltjesFunction.measure ∧
      IntegrableOn F (Set.Iic (genInvCdf F p)) ∧
      ∫ x, lowerExcessRV F p x ∂hF.isCdf.toStieltjesFunction.measure =
        ∫ x in Set.Iic (genInvCdf F p), F x ∧
      ∫ x, lowerExcessRV F p x ∂hF.isCdf.toStieltjesFunction.measure =
        p * genInvCdf F p - lowerLayerInt F p := by
  have hFc : IsCdf F := hF.isCdf
  have : IsProbabilityMeasure hFc.toStieltjesFunction.measure := hFc.isProbabilityMeasure_measure
  set μ := hFc.toStieltjesFunction.measure; set q := genInvCdf F p
  have hL_int : Integrable (lowerExcessRV F p) μ := by
    refine (((isLowerMomentCdf_one_iff_integrable hFc).mp hF).add (integrable_const |q|)).mono'
      (measurable_lowerExcessRV F p).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, lowerExcessRV_apply, abs_of_nonneg (le_max_right _ _), Pi.add_apply]
    rcases le_total (q - x) 0 with h | h
    · rw [max_eq_right h]; linarith [le_max_right (-x) 0, abs_nonneg q]
    · rw [max_eq_left h]; linarith [le_max_left (-x) 0, le_abs_self q]
  obtain ⟨htail_int, hlayer⟩ := fubini_nonneg_kernel hL_int measurable_indicator_Iic_pair
    (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (integrableOn_indicator_Iic_Iic q)
    (lowerExcessRV_eq_setIntegral_indicator F p) (integral_indicator_Iic_eq hFc)
  have hquant : ∫ x, lowerExcessRV F p x ∂μ = p * q - lowerLayerInt F p := by
    have hp1 : ∫ u in Set.Ioo p 1, lowerExcessRV F p (genInvCdf F u) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
        rw [lowerExcessRV_apply,
          max_eq_right (sub_nonpos.mpr (hFc.genInvCdf_mono hp.1 hu.1.le hu.2))]
    rw [← setIntegral_comp_genInvCdf hFc (measurable_lowerExcessRV F p),
      setIntegral_ioo_split hp.1 hp.2
        ((integrableOn_comp_genInvCdf_iff hFc (measurable_lowerExcessRV F p)).mpr hL_int),
      hp1, add_zero, setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
        rw [lowerExcessRV_apply,
          max_eq_left (sub_nonneg.mpr (hFc.genInvCdf_mono hu.1 hu.2.le hp.2))],
      integral_sub (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
        ((isLowerMomentCdf_one_iff_integrableOn_Ioo hFc hp).mp hF),
      setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hp.1.le, lowerLayerInt_apply]
  exact ⟨hL_int, htail_int, hlayer, hquant⟩
/-- `lowerExcessRV F p (X ω)` is `P`-integrable when `IsLowerMomentCdf 1 F` and `p ∈ (0, 1)`. -/
theorem IsLowerMomentCdf.integrable_lowerExcessRV {F : ℝ → ℝ} (hF : IsLowerMomentCdf 1 F)
    {X : Ω → ℝ} (hX : AEMeasurable X P) (hFX : ∀ x, P.real {ω | X ω ≤ x} = F x) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 1) : Integrable (fun ω ↦ lowerExcessRV F p (X ω)) P :=
  integrable_comp_of_cdf hF.isCdf hX hFX (hF.integral_lowerExcessRV_stieltjes hp).1
/-- `F` is integrable on `Set.Iic (genInvCdf F p)` when `IsLowerMomentCdf 1 F` and `p ∈ (0, 1)`. -/
theorem IsLowerMomentCdf.integrableOn_Iic {F : ℝ → ℝ} (hF : IsLowerMomentCdf 1 F)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) : IntegrableOn F (Set.Iic (genInvCdf F p)) :=
  (hF.integral_lowerExcessRV_stieltjes hp).2.1
/-- Expectation of `lowerExcessRV F p (X ω)` as lower-tail integral over `Iic (genInvCdf F p)`. -/
theorem IsLowerMomentCdf.integral_lowerExcessRV_eq_setIntegral {F : ℝ → ℝ}
    (hF : IsLowerMomentCdf 1 F) {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hFX : ∀ x, P.real {ω | X ω ≤ x} = F x) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ∫ ω, lowerExcessRV F p (X ω) ∂P = ∫ x in Set.Iic (genInvCdf F p), F x :=
  (integral_comp_of_cdf hF.isCdf hX hFX (measurable_lowerExcessRV F p)).trans
    (hF.integral_lowerExcessRV_stieltjes hp).2.2.1
/-- Expectation of `lowerExcessRV F p (X ω)` in terms of `lowerLayerInt F p`. -/
theorem IsLowerMomentCdf.integral_lowerExcessRV_eq_lowerLayerInt {F : ℝ → ℝ}
    (hF : IsLowerMomentCdf 1 F) {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hFX : ∀ x, P.real {ω | X ω ≤ x} = F x) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ∫ ω, lowerExcessRV F p (X ω) ∂P = p * genInvCdf F p - lowerLayerInt F p :=
  (integral_comp_of_cdf hF.isCdf hX hFX (measurable_lowerExcessRV F p)).trans
    (hF.integral_lowerExcessRV_stieltjes hp).2.2.2
/-- Lower-layer tail identity expressing `lowerLayerInt F p` via `Set.Iic (genInvCdf F p)`. -/
theorem IsLowerMomentCdf.lowerLayerInt_eq_sub_setIntegral {F : ℝ → ℝ} (hF : IsLowerMomentCdf 1 F)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    lowerLayerInt F p = p * genInvCdf F p - ∫ x in Set.Iic (genInvCdf F p), F x := by
  have ⟨_, _, h1, h2⟩ := hF.integral_lowerExcessRV_stieltjes hp; linarith
private lemma IsLowerMomentCdf.memLp_two_lowerExcessRV_stieltjes {F : ℝ → ℝ}
    (hF : IsLowerMomentCdf 2 F) {p : ℝ} :
    MemLp (lowerExcessRV F p) 2 hF.isCdf.toStieltjesFunction.measure := by
  have : IsProbabilityMeasure hF.isCdf.toStieltjesFunction.measure :=
    hF.isCdf.isProbabilityMeasure_measure
  rw [memLp_two_iff_integrable_sq (measurable_lowerExcessRV F p).aestronglyMeasurable]
  refine ((((isLowerMomentCdf_two_iff_integrable hF.isCdf).mp hF).const_mul 2).add
      (integrable_const (2 * genInvCdf F p ^ 2))).mono'
    ((measurable_lowerExcessRV F p).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), lowerExcessRV_apply, Pi.add_apply]
  rcases le_total (genInvCdf F p - x) 0 with h | h
  · rw [max_eq_right h, zero_pow two_ne_zero]; positivity
  · rw [max_eq_left h]; nlinarith [le_max_left (-x) 0, sq_nonneg (genInvCdf F p - max (-x) 0)]
/-- `lowerExcessRV F p (X ω)` belongs to `L²(P)` when `IsLowerMomentCdf 2 F`. -/
theorem IsLowerMomentCdf.memLp_two_lowerExcessRV {F : ℝ → ℝ} (hF : IsLowerMomentCdf 2 F)
    {X : Ω → ℝ} (hX : AEMeasurable X P) (hFX : ∀ x, P.real {ω | X ω ≤ x} = F x) {p : ℝ} :
    MemLp (fun ω ↦ lowerExcessRV F p (X ω)) 2 P :=
  memLp_comp_of_cdf hF.isCdf hX hFX hF.memLp_two_lowerExcessRV_stieltjes
/-- Double-integral covariance-kernel formula for the variance of `lowerExcessRV F p (X ω)`. -/
theorem IsLowerMomentCdf.variance_lowerExcessRV_eq_double_integral {F : ℝ → ℝ}
    (hF : IsLowerMomentCdf 2 F) {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hFX : ∀ x, P.real {ω | X ω ≤ x} = F x) {p : ℝ} :
    Var[fun ω ↦ lowerExcessRV F p (X ω); P] =
      ∫ x in Set.Iic (genInvCdf F p), ∫ y in Set.Iic (genInvCdf F p),
        (F (min x y) - F x * F y) := by
  have hFc : IsCdf F := hF.isCdf
  rw [variance_comp_eq_variance_map hX (measurable_lowerExcessRV F p),
    map_eq_stieltjesMeasure_of_cdf_eq hFc hX hFX]
  exact variance_eq_double_integral_of_kernel hFc measurableSet_Iic
    (measurable_lowerExcessRV F p) hF.memLp_two_lowerExcessRV_stieltjes
    measurable_indicator_Iic_pair (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    (integrableOn_indicator_Iic_Iic _) (lowerExcessRV_eq_setIntegral_indicator F p)
    hFc.monotone.measurable hFc.nonneg (integral_indicator_Iic_eq hFc)
    (integral_centered_Iic_mul hFc)
/-- Quantile pushforward variance formula for `lowerExcessRV F p (X ω)`. -/
theorem IsLowerMomentCdf.variance_lowerExcessRV_eq_variance_genInvCdf {F : ℝ → ℝ}
    (hF : IsLowerMomentCdf 2 F) {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hFX : ∀ x, P.real {ω | X ω ≤ x} = F x) {p : ℝ} :
    Var[fun ω ↦ lowerExcessRV F p (X ω); P] =
      Var[fun u ↦ max (genInvCdf F p - genInvCdf F u) 0; volume.restrict (Set.Ioo 0 1)] :=
  variance_comp_eq_variance_genInvCdf hF.isCdf hX hFX (measurable_lowerExcessRV F p)
/-- For `IsCdf F` and `0 < p₁ < p₂ < 1`, `middleExcessRV F p₁ p₂ (X ω)` belongs to `Lʳ(P)`. -/
theorem memLp_middleExcessRV {F : ℝ → ℝ} (hF : IsCdf F) {X : Ω → ℝ} (hX : AEMeasurable X P)
    {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < 1) (r : ℝ≥0∞) :
    MemLp (fun ω ↦ middleExcessRV F p₁ p₂ (X ω)) r P := by
  refine MemLp.of_bound
    ((measurable_middleExcessRV F p₁ p₂).comp_aemeasurable hX).aestronglyMeasurable
    (genInvCdf F p₂ - genInvCdf F p₁) (Eventually.of_forall fun ω ↦ ?_)
  have hmem := middleExcessRV_mem_Icc hF hp₁ hp₁₂.le hp₂ (X ω)
  rw [Real.norm_eq_abs, abs_of_nonneg hmem.1]; exact hmem.2
private lemma integrableOn_indicator_Iic_Ioc (q₁ q₂ z : ℝ) :
    IntegrableOn (fun y ↦ (Set.Iic y).indicator (1 : ℝ → ℝ) z) (Set.Ioc q₁ q₂) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioc q₁ q₂)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hfun : (fun y : ℝ ↦ (Set.Iic y).indicator (1 : ℝ → ℝ) z) =
      (Set.Ici z).indicator (fun _ ↦ (1 : ℝ)) := by ext y; simp [Set.indicator_apply]
  rw [hfun]; exact (integrable_const (1 : ℝ)).indicator measurableSet_Ici
private lemma middleLayer_stieltjes {F : ℝ → ℝ} (hF : IsCdf F) {p₁ p₂ : ℝ} (hp₁ : 0 < p₁)
    (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < 1) :
    ∫ x, middleExcessRV F p₁ p₂ x ∂hF.toStieltjesFunction.measure =
        ∫ x in genInvCdf F p₁..genInvCdf F p₂, F x ∧
      ∫ x, middleExcessRV F p₁ p₂ x ∂hF.toStieltjesFunction.measure =
        p₂ * genInvCdf F p₂ - p₁ * genInvCdf F p₁ - middleLayerInt F p₁ p₂ := by
  have : IsProbabilityMeasure hF.toStieltjesFunction.measure := hF.isProbabilityMeasure_measure
  set μ := hF.toStieltjesFunction.measure; set q₁ := genInvCdf F p₁; set q₂ := genInvCdf F p₂
  have hq : q₁ ≤ q₂ := hF.genInvCdf_mono hp₁ hp₁₂.le hp₂
  have hM_int : Integrable (middleExcessRV F p₁ p₂) μ :=
    (memLp_middleExcessRV hF aemeasurable_id hp₁ hp₁₂ hp₂ 1).integrable le_rfl
  obtain ⟨_, h_eq1⟩ := fubini_nonneg_kernel hM_int measurable_indicator_Iic_pair
    (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    (integrableOn_indicator_Iic_Ioc q₁ q₂)
    (fun z ↦ by
      rw [middleExcessRV_eq_intervalIntegral_indicator F hq, intervalIntegral.integral_of_le hq]
      rfl) (integral_indicator_Iic_eq hF)
  rw [← intervalIntegral.integral_of_le hq] at h_eq1
  have h_eq2 : ∫ x, middleExcessRV F p₁ p₂ x ∂μ = p₂ * q₂ - p₁ * q₁ - middleLayerInt F p₁ p₂ := by
    rw [← setIntegral_comp_genInvCdf hF (measurable_middleExcessRV F p₁ p₂)]
    have hcomp := (integrableOn_comp_genInvCdf_iff hF (measurable_middleExcessRV F p₁ p₂)).mpr
      hM_int
    have h0p1 : ∫ u in Set.Ioo 0 p₁, middleExcessRV F p₁ p₂ (genInvCdf F u) = p₁ * (q₂ - q₁) := by
      have hc : ∫ u in Set.Ioo 0 p₁, middleExcessRV F p₁ p₂ (genInvCdf F u) =
          ∫ _ in Set.Ioo 0 p₁, (q₂ - q₁) :=
        setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
          have hu1 := hF.genInvCdf_mono hu.1 hu.2.le (hp₁₂.trans hp₂)
          rw [middleExcessRV_apply, max_eq_left (sub_nonneg.mpr (hu1.trans hq)),
            max_eq_left (sub_nonneg.mpr hu1)]; ring
      rw [hc, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal hp₁.le]
    have hp1p2 : ∫ u in Set.Ioo p₁ p₂, middleExcessRV F p₁ p₂ (genInvCdf F u) =
        (p₂ - p₁) * q₂ - middleLayerInt F p₁ p₂ := by
      rw [setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
          rw [middleExcessRV_apply,
            max_eq_left (sub_nonneg.mpr (hF.genInvCdf_mono (hp₁.trans hu.1) hu.2.le hp₂)),
            max_eq_right (sub_nonpos.mpr (hF.genInvCdf_mono hp₁ hu.1.le (hu.2.trans hp₂))),
            sub_zero],
        integral_sub (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
          (integrableOn_genInvCdf_Ioo hF hp₁ hp₂), setIntegral_const, smul_eq_mul, Measure.real,
        Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hp₁₂.le), middleLayerInt_apply]
    have hp21 : ∫ u in Set.Ioo p₂ 1, middleExcessRV F p₁ p₂ (genInvCdf F u) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
        have hu2 := hF.genInvCdf_mono (hp₁.trans hp₁₂) hu.1.le hu.2
        rw [middleExcessRV_apply, max_eq_right (sub_nonpos.mpr hu2),
          max_eq_right (sub_nonpos.mpr (hq.trans hu2)), sub_self]
    rw [setIntegral_ioo_split hp₁ (hp₁₂.trans hp₂) hcomp,
      setIntegral_ioo_split hp₁₂ hp₂ (hcomp.mono_set (Set.Ioo_subset_Ioo hp₁.le le_rfl)),
      h0p1, hp1p2, hp21]; ring
  exact ⟨h_eq1, h_eq2⟩

/-- Expectation of `middleExcessRV F p₁ p₂ (X ω)` as the interval integral of `F`. -/
theorem integral_middleExcessRV_eq_intervalIntegral {F : ℝ → ℝ} (hF : IsCdf F) {X : Ω → ℝ}
    (hX : AEMeasurable X P) (hFX : ∀ x, P.real {ω | X ω ≤ x} = F x) {p₁ p₂ : ℝ} (hp₁ : 0 < p₁)
    (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < 1) :
    ∫ ω, middleExcessRV F p₁ p₂ (X ω) ∂P = ∫ x in genInvCdf F p₁..genInvCdf F p₂, F x :=
  (integral_comp_of_cdf hF hX hFX (measurable_middleExcessRV F p₁ p₂)).trans
    (middleLayer_stieltjes hF hp₁ hp₁₂ hp₂).1
/-- Expectation of `middleExcessRV F p₁ p₂ (X ω)` in terms of `middleLayerInt F p₁ p₂`. -/
theorem integral_middleExcessRV_eq_middleLayerInt {F : ℝ → ℝ} (hF : IsCdf F) {X : Ω → ℝ}
    (hX : AEMeasurable X P) (hFX : ∀ x, P.real {ω | X ω ≤ x} = F x) {p₁ p₂ : ℝ} (hp₁ : 0 < p₁)
    (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < 1) :
    ∫ ω, middleExcessRV F p₁ p₂ (X ω) ∂P =
      p₂ * genInvCdf F p₂ - p₁ * genInvCdf F p₁ - middleLayerInt F p₁ p₂ :=
  (integral_comp_of_cdf hF hX hFX (measurable_middleExcessRV F p₁ p₂)).trans
    (middleLayer_stieltjes hF hp₁ hp₁₂ hp₂).2
/-- Middle-layer quantile-CDF identity expressing `middleLayerInt F p₁ p₂`. -/
theorem middleLayerInt_eq_sub_intervalIntegral {F : ℝ → ℝ} (hF : IsCdf F) {p₁ p₂ : ℝ}
    (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < 1) :
    middleLayerInt F p₁ p₂ =
      p₂ * genInvCdf F p₂ - p₁ * genInvCdf F p₁ - ∫ x in genInvCdf F p₁..genInvCdf F p₂, F x := by
  have ⟨h1, h2⟩ := middleLayer_stieltjes hF hp₁ hp₁₂ hp₂; linarith
/-- Double-integral covariance-kernel formula for the variance of `middleExcessRV F p₁ p₂ (X ω)`. -/
theorem variance_middleExcessRV_eq_double_integral {F : ℝ → ℝ} (hF : IsCdf F) {X : Ω → ℝ}
    (hX : AEMeasurable X P) (hFX : ∀ x, P.real {ω | X ω ≤ x} = F x) {p₁ p₂ : ℝ} (hp₁ : 0 < p₁)
    (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < 1) :
    Var[fun ω ↦ middleExcessRV F p₁ p₂ (X ω); P] =
      ∫ x in genInvCdf F p₁..genInvCdf F p₂, ∫ y in genInvCdf F p₁..genInvCdf F p₂,
        (F (min x y) - F x * F y) := by
  have : IsProbabilityMeasure hF.toStieltjesFunction.measure := hF.isProbabilityMeasure_measure
  have hq : genInvCdf F p₁ ≤ genInvCdf F p₂ := hF.genInvCdf_mono hp₁ hp₁₂.le hp₂
  rw [variance_comp_eq_variance_map hX (measurable_middleExcessRV F p₁ p₂),
    map_eq_stieltjesMeasure_of_cdf_eq hF hX hFX]
  simp_rw [intervalIntegral.integral_of_le hq]
  exact variance_eq_double_integral_of_kernel hF measurableSet_Ioc
    (measurable_middleExcessRV F p₁ p₂) (memLp_middleExcessRV hF aemeasurable_id hp₁ hp₁₂ hp₂ 2)
    measurable_indicator_Iic_pair (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    (integrableOn_indicator_Iic_Ioc _ _)
    (fun z ↦ by
      rw [middleExcessRV_eq_intervalIntegral_indicator F hq, intervalIntegral.integral_of_le hq]
      rfl)
    hF.monotone.measurable hF.nonneg (integral_indicator_Iic_eq hF)
    (integral_centered_Iic_mul hF)
/-- Quantile pushforward variance formula for `middleExcessRV F p₁ p₂ (X ω)`. -/
theorem variance_middleExcessRV_eq_variance_genInvCdf {F : ℝ → ℝ} (hF : IsCdf F) {X : Ω → ℝ}
    (hX : AEMeasurable X P) (hFX : ∀ x, P.real {ω | X ω ≤ x} = F x) {p₁ p₂ : ℝ} :
    Var[fun ω ↦ middleExcessRV F p₁ p₂ (X ω); P] =
      Var[fun u ↦ middleExcessRV F p₁ p₂ (genInvCdf F u); volume.restrict (Set.Ioo 0 1)] :=
  variance_comp_eq_variance_genInvCdf hF hX hFX (measurable_middleExcessRV F p₁ p₂)
end WithProbSpace
end ExcessMoments

end Papers.arxiv_2501_17722
