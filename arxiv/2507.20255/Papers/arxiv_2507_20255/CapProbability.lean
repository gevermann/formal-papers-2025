module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brendon McBain, Yi Hong, Emanuele Viterbo,
   "Stochastic Channel Models for Satellite Mega-Constellations", arXiv:2507.20255 (v1),
   https://arxiv.org/abs/2507.20255, DOI: https://doi.org/10.1109/TCOMM.2025.3591171. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_20255.PointProcess
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Distributions.Binomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Binomial.Basic

/-! # NBPP Probability Measures, Visible Cap Probability, and Cosine-Derivative Formula
Proves NBPP probability measures, the repaired visible cap probability formula, binomial
visibility laws, the cosine-derivative formula for `capProb`, and Discrepancy 1 counterexamples
under standard Lean axioms (`main.tex` lines 313–403, 697–719). -/

public section
namespace Papers.arxiv_2507_20255
open MeasureTheory ProbabilityTheory Real Set
open scoped Interval ENNReal Topology
/-! ### Shared trigonometric and integral helpers -/
private lemma sin_pos_Ioc {x : ℝ} (hx : x ∈ Ioc 0 (π / 2)) : 0 < sin x :=
  sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, pi_pos])
private lemma sin_mono_Icc {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ π / 2) :
    sin x ≤ sin y :=
  strictMonoOn_sin.monotoneOn ⟨by linarith [pi_pos], hy.trans' hxy⟩ ⟨by linarith [pi_pos], hy⟩ hxy
private lemma cos_le_cos_Icc {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ π) : cos y ≤ cos x :=
  cos_le_cos_of_nonneg_of_le_pi hx hy hxy
private lemma arccos_cos_0pi {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ π / 2) : arccos (cos x) = x :=
  arccos_cos hx0 (by linarith [pi_pos])
private lemma cos_mem_Ioo_01 {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) : cos x ∈ Ioo (0 : ℝ) 1 :=
  ⟨cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], hx.2⟩,
    cos_zero ▸ strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩ ⟨hx.1.le, by linarith [hx.2, pi_pos]⟩ hx.1⟩
private lemma intervalIntegral_eq_Ioo {f : ℝ → ℝ} {a b : ℝ} (h : a ≤ b) :
    ∫ x in a..b, f x = ∫ x in Ioo a b, f x :=
  (intervalIntegral.integral_of_le h).trans integral_Ioc_eq_integral_Ioo
private lemma intervalIntegral_eq_zero_of_eq_zero_Ioo {f : ℝ → ℝ} {a b : ℝ} (h : a ≤ b)
    (hf : ∀ x ∈ Ioo a b, f x = 0) : ∫ x in a..b, f x = 0 :=
  (intervalIntegral_eq_Ioo h).trans (setIntegral_eq_zero_of_forall_eq_zero hf)
private lemma ae_eq_Ioo_of_subset_Icc {S : Set ℝ} {lo hi : ℝ} (hle : lo ≤ hi)
    (h1 : Ioo lo hi ⊆ S) (h2 : S ⊆ Icc lo hi) : S =ᵐ[volume] Ioo lo hi :=
  ae_eq_set.mpr ⟨measure_mono_null (Set.sdiff_subset_sdiff_left h2)
    (by rw [Set.Icc_sdiff_Ioo_same hle]; exact (Set.toFinite _).measure_zero _),
    by rw [Set.sdiff_eq_empty.mpr h1, measure_empty]⟩
private lemma setIntegral_Iic_eq_Ioo {f : ℝ → ℝ} {a b : ℝ} (hf : ∀ x ≤ a, f x = 0) :
    ∫ x in Iic b, f x = ∫ x in Ioo a b, f x := by
  rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae ?_; filter_upwards [Measure.ae_ne volume b] with x (hx : x ≠ b)
  simp only [Set.indicator_apply, Set.mem_Iic, Set.mem_Ioo]; split_ifs with h1 h2 h2
  · rfl
  · refine hf x ?_; by_contra hn; push Not at hn; exact h2 ⟨hn, lt_of_le_of_ne h1 hx⟩
  · exact absurd h2.2.le h1
  · rfl
private lemma polIncl_bd {b : ℝ} (hb₀ : 0 < b) (hb₁ : b ≤ π / 2) :
    0 ≤ polarInclination b ∧ polarInclination b < π / 2 ∧
      π / 2 < π - polarInclination b ∧ π - polarInclination b ≤ π := by
  simp only [polarInclination_apply]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
private lemma mem_Ioo_0pi {b ϕ : ℝ} (hb₁ : b ≤ π / 2)
    (hϕ : ϕ ∈ Ioo (polarInclination b) (π - polarInclination b)) : ϕ ∈ Ioo 0 π := by
  rw [polarInclination_apply] at hϕ; exact ⟨by linarith [hϕ.1], by linarith [hϕ.2]⟩
private lemma abs_cos_lt_sin {b ϕ : ℝ} (hb₀ : 0 < b) (hb₁ : b ≤ π / 2)
    (hϕ : ϕ ∈ Ioo (polarInclination b) (π - polarInclination b)) : |cos ϕ| < sin b := by
  have hm := mem_Ioo_0pi hb₁ hϕ; have hpb := polIncl_bd hb₀ hb₁
  have hlo := strictAntiOn_cos ⟨hm.1.le, hm.2.le⟩ ⟨by linarith [hpb.2.2.1], hpb.2.2.2⟩ hϕ.2
  have hhi := strictAntiOn_cos ⟨hpb.1, by linarith [hpb.2.1]⟩ ⟨hm.1.le, hm.2.le⟩ hϕ.1
  simp only [polarInclination_apply, cos_pi_sub, cos_pi_div_two_sub] at hlo hhi
  exact abs_lt.mpr ⟨hlo, hhi⟩
private lemma sin_sq_sub_cos_sq_pos {b ϕ : ℝ} (hb₀ : 0 < b) (hb₁ : b ≤ π / 2)
    (hϕ : ϕ ∈ Ioo (polarInclination b) (π - polarInclination b)) : 0 < sin ϕ ^ 2 - cos b ^ 2 := by
  have := abs_cos_lt_sin hb₀ hb₁ hϕ
  nlinarith [sin_sq_add_cos_sq ϕ, sin_sq_add_cos_sq b, sq_abs (cos ϕ), abs_nonneg (cos ϕ)]
private lemma pdf_eq_zero_off {b ϕ : ℝ} (hb₁ : b ≤ π / 2) (hϕ : ϕ ∉ Ioo 0 π) :
    polarAnglePDF b ϕ = 0 := by
  rw [polarAnglePDF_apply, ite_eq_right_iff]; exact fun hm ↦ absurd (mem_Ioo_0pi hb₁ hm) hϕ
private lemma pdf_pos_of_mem {b ϕ : ℝ} (hb₀ : 0 < b) (hb₁ : b ≤ π / 2)
    (hϕ : ϕ ∈ Ioo (polarInclination b) (π - polarInclination b)) : 0 < polarAnglePDF b ϕ := by
  have hm := mem_Ioo_0pi hb₁ hϕ; rw [polarAnglePDF_apply, ite_eq_left_iff.mpr fun h ↦ absurd hϕ h]
  exact div_pos (sin_pos_of_pos_of_lt_pi hm.1 hm.2)
    (mul_pos pi_pos (sqrt_pos.mpr (sin_sq_sub_cos_sq_pos hb₀ hb₁ hϕ)))
private lemma itel {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn
private lemma iter {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h
private lemma sin_le_sin_iff {α θ : ℝ} (hα : α ∈ Icc (-(π / 2)) (π / 2))
    (hθ : θ ∈ Ioo (-(π / 2)) (3 * π / 2)) : sin α ≤ sin θ ↔ θ ∈ Icc α (π - α) := by
  by_cases hm : θ ≤ π / 2
  · have h := strictMonoOn_sin.le_iff_le hα ⟨hθ.1.le, hm⟩
    exact ⟨fun hs ↦ ⟨h.mp hs, by linarith [hα.2]⟩, fun hs ↦ h.mpr hs.1⟩
  · push Not at hm; rw [← sin_pi_sub θ]
    have h := strictMonoOn_sin.le_iff_le hα (⟨by linarith [hθ.2], by linarith⟩ :
      π - θ ∈ Icc (-(π / 2)) (π / 2))
    exact ⟨fun hs ↦ ⟨by linarith [hα.2], by linarith [h.mp hs]⟩,
      fun hs ↦ h.mpr (by linarith [hs.2])⟩
private lemma sin_eq_sin_iff {α θ : ℝ} (hα : α ∈ Icc (-(π / 2)) (π / 2))
    (hθ : θ ∈ Ioo (-(π / 2)) (3 * π / 2)) : sin θ = sin α ↔ θ = α ∨ θ = π - α := by
  by_cases hm : θ ≤ π / 2
  · have h := strictMonoOn_sin.eq_iff_eq ⟨hθ.1.le, hm⟩ hα
    exact ⟨fun hs ↦ Or.inl (h.mp hs), fun hs ↦ by rcases hs with rfl | rfl <;> simp⟩
  · push Not at hm; rw [← sin_pi_sub θ]
    have h := strictMonoOn_sin.eq_iff_eq (⟨by linarith [hθ.2], by linarith⟩ :
      π - θ ∈ Icc (-(π / 2)) (π / 2)) hα
    exact ⟨fun hs ↦ Or.inr (by linarith [h.mp hs]),
      fun hs ↦ by rcases hs with rfl | rfl <;> [exact absurd hα.2 (not_le.mpr hm); simp]⟩
private lemma arcsin_arg_pm {ϕu σ ϕ : ℝ} (hsu : sin ϕu ≠ 0) (hsϕ : sin ϕ ≠ 0) :
    (1 + (sin ϕ)⁻¹ * ((cos ϕu / sin ϕu) * cos ϕ - cos σ * (sin ϕu)⁻¹) =
      (cos (ϕ - ϕu) - cos σ) / (sin ϕu * sin ϕ)) ∧
    (1 - (sin ϕ)⁻¹ * ((cos ϕu / sin ϕu) * cos ϕ - cos σ * (sin ϕu)⁻¹) =
      (cos σ - cos (ϕ + ϕu)) / (sin ϕu * sin ϕ)) := by
  rw [cos_sub, cos_add]; constructor <;> · field_simp [hsu, hsϕ]; ring
private lemma arcsin_arg_le_neg_one {ϕu σ ϕ : ℝ} (hsu : 0 < sin ϕu) (hsϕ : 0 < sin ϕ)
    (h : cos (ϕ - ϕu) ≤ cos σ) :
    (sin ϕ)⁻¹ * ((cos ϕu / sin ϕu) * cos ϕ - cos σ * (sin ϕu)⁻¹) ≤ -1 := by
  linarith [(arcsin_arg_pm (σ := σ) hsu.ne' hsϕ.ne').1,
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (mul_pos hsu hsϕ).le]
private lemma one_le_arcsin_arg {ϕu σ ϕ : ℝ} (hsu : 0 < sin ϕu) (hsϕ : 0 < sin ϕ)
    (h : cos σ ≤ cos (ϕ + ϕu)) :
    1 ≤ (sin ϕ)⁻¹ * ((cos ϕu / sin ϕu) * cos ϕ - cos σ * (sin ϕu)⁻¹) := by
  linarith [(arcsin_arg_pm (σ := σ) hsu.ne' hsϕ.ne').2,
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (mul_pos hsu hsϕ).le]
private lemma abs_dot_le_one (ϕu θ ϕ : ℝ) : |cos ϕu * cos ϕ + sin ϕu * sin ϕ * sin θ| ≤ 1 := by
  have := neg_one_le_cos (ϕ + ϕu); have := cos_le_one (ϕ + ϕu)
  have := neg_one_le_cos (ϕ - ϕu); have := cos_le_one (ϕ - ϕu)
  rw [cos_add, cos_sub] at *; rw [abs_le]; rcases le_or_gt 0 (sin ϕu * sin ϕ) with _ | _ <;>
    constructor <;> nlinarith [neg_one_le_sin θ, sin_le_one θ]
/-! ### Definition 1: NBPP probability measures and orbital pushforward -/
/-- The polar-angle density `polarAnglePDF b ϕ` is nonnegative for `b ≤ π / 2`. -/
theorem polarAnglePDF_nonneg {b : ℝ} (hb₁ : b ≤ π / 2) (ϕ : ℝ) : 0 ≤ polarAnglePDF b ϕ := by
  rw [polarAnglePDF_apply]; split_ifs with h
  · exact div_nonneg (sin_pos_of_pos_of_lt_pi (mem_Ioo_0pi hb₁ h).1
      (mem_Ioo_0pi hb₁ h).2).le (mul_nonneg pi_pos.le (sqrt_nonneg _))
  · exact le_rfl
/-- The polar-angle density `polarAnglePDF b` is measurable. -/
theorem measurable_polarAnglePDF (b : ℝ) : Measurable (polarAnglePDF b) := by
  rw [polarAnglePDF_def]; exact Measurable.ite measurableSet_Ioo (by fun_prop) measurable_const
private lemma hasDerivAt_polarAntideriv {b ϕ : ℝ} (hb₀ : 0 < b) (hb₁ : b ≤ π / 2)
    (hϕ : ϕ ∈ Ioo (polarInclination b) (π - polarInclination b)) :
    HasDerivAt (fun t ↦ -arcsin (cos t / sin b) / π) (polarAnglePDF b ϕ) ϕ := by
  have hsb := sin_pos_Ioc ⟨hb₀, hb₁⟩; have hdiv : |cos ϕ / sin b| < 1 := by
    rw [abs_div, abs_of_pos hsb]; exact (div_lt_one hsb).mpr (abs_cos_lt_sin hb₀ hb₁ hϕ)
  refine ((((hasDerivAt_arcsin (abs_lt.mp hdiv).1.ne' (abs_lt.mp hdiv).2.ne).comp ϕ
    ((hasDerivAt_cos ϕ).div_const (sin b))).neg).div_const π).congr_deriv ?_
  rw [polarAnglePDF_apply, itel hϕ]; have hpos := sin_sq_sub_cos_sq_pos hb₀ hb₁ hϕ
  rw [show 1 - (cos ϕ / sin b) ^ 2 = (sin ϕ ^ 2 - cos b ^ 2) / sin b ^ 2 by
      field_simp [hsb.ne']; linarith [sin_sq_add_cos_sq ϕ, sin_sq_add_cos_sq b],
    sqrt_div hpos.le, sqrt_sq hsb.le]
  field_simp [hsb.ne', pi_pos.ne', (sqrt_pos.mpr hpos).ne']
private lemma indicator_Ioo_pdf (b : ℝ) : (Ioo (polarInclination b) (π - polarInclination b)
    ).indicator (polarAnglePDF b) = polarAnglePDF b :=
  funext fun ϕ ↦ by rw [Set.indicator_apply, polarAnglePDF_apply]; split_ifs <;> rfl
/-- The polar-angle density `polarAnglePDF b` integrates to `1` over `ℝ`. -/
theorem integral_polarAnglePDF_eq_one {b : ℝ} (hb₀ : 0 < b) (hb₁ : b ≤ π / 2) :
    ∫ ϕ, polarAnglePDF b ϕ = 1 := by
  have hsb := sin_pos_Ioc ⟨hb₀, hb₁⟩; have hle : polarInclination b ≤ π - polarInclination b := by
    rw [polarInclination_apply]; linarith
  rw [← indicator_Ioo_pdf b, integral_indicator measurableSet_Ioo, ← intervalIntegral_eq_Ioo hle,
    TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg hle (by fun_prop)
      (fun ϕ hϕ ↦ hasDerivAt_polarAntideriv hb₀ hb₁ hϕ) fun ϕ _ ↦ polarAnglePDF_nonneg hb₁ ϕ]
  simp only [polarInclination_apply, cos_pi_sub, cos_pi_div_two_sub, neg_div]
  rw [div_self hsb.ne', arcsin_neg, arcsin_one]; field_simp [pi_pos.ne']; ring
/-- The polar-angle density `polarAnglePDF b` is Lebesgue integrable on `ℝ`. -/
theorem integrable_polarAnglePDF {b : ℝ} (hb₀ : 0 < b) (hb₁ : b ≤ π / 2) :
    Integrable (polarAnglePDF b) := by
  rw [← indicator_Ioo_pdf b]; exact ((intervalIntegral.integrableOn_deriv_of_nonneg (by fun_prop)
    (fun ϕ hϕ ↦ hasDerivAt_polarAntideriv hb₀ hb₁ hϕ) (fun ϕ _ ↦ polarAnglePDF_nonneg hb₁ ϕ)
    ).mono_set Set.Ioo_subset_Ioc_self).integrable_indicator measurableSet_Ioo
/-- `polarAngleMeasure b` is a probability measure for `0 < b ≤ π / 2`. -/
theorem isProbabilityMeasure_polarAngleMeasure {b : ℝ} (hb₀ : 0 < b) (hb₁ : b ≤ π / 2) :
    IsProbabilityMeasure (polarAngleMeasure b) := ⟨by
  rw [polarAngleMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_polarAnglePDF hb₀ hb₁)
      (Filter.Eventually.of_forall (polarAnglePDF_nonneg hb₁)),
    integral_polarAnglePDF_eq_one hb₀ hb₁, ENNReal.ofReal_one]⟩
private lemma polarAngleMeasure_Iic_eq {b : ℝ} (hb₀ : 0 < b) (hb₁ : b ≤ π / 2) (t : ℝ) :
    polarAngleMeasure b (Iic t) = ENNReal.ofReal (if t ≤ polarInclination b then 0
      else if t < π - polarInclination b then 1 / 2 - arcsin (cos t / sin b) / π else 1) := by
  have hsb := sin_pos_Ioc ⟨hb₀, hb₁⟩
  rw [polarAngleMeasure_def, withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_polarAnglePDF hb₀ hb₁).integrableOn
      (Filter.Eventually.of_forall (polarAnglePDF_nonneg hb₁))]
  congr 1; split_ifs with ht1 ht2
  · exact setIntegral_eq_zero_of_forall_eq_zero fun ϕ hϕ ↦ by
      rw [polarAnglePDF_apply, ite_eq_right_iff]; intro hm; linarith [hm.1, Set.mem_Iic.mp hϕ]
  · push Not at ht1
    rw [setIntegral_Iic_eq_Ioo (fun ϕ hϕ ↦ by rw [polarAnglePDF_apply, iter fun h ↦
        not_lt_of_ge hϕ h.1]), ← intervalIntegral_eq_Ioo ht1.le,
      TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg ht1.le (by fun_prop)
        (fun ϕ hϕ ↦ hasDerivAt_polarAntideriv hb₀ hb₁ ⟨hϕ.1, hϕ.2.trans ht2⟩)
        fun ϕ _ ↦ polarAnglePDF_nonneg hb₁ ϕ]
    simp only [polarInclination_apply, cos_pi_div_two_sub, div_self hsb.ne', arcsin_one]
    field_simp [pi_pos.ne']; ring
  · push Not at ht2
    rw [← integral_polarAnglePDF_eq_one hb₀ hb₁, ← integral_indicator measurableSet_Iic]
    refine congrArg _ (funext fun ϕ ↦ ?_); rw [Set.indicator_apply, polarAnglePDF_apply]
    split_ifs with h1 h2 h2 <;> first | rfl | exact absurd (h2.2.le.trans ht2) h1
/-- `azimuthMeasure` is a probability measure. -/
theorem isProbabilityMeasure_azimuthMeasure : IsProbabilityMeasure azimuthMeasure := by
  rw [azimuthMeasure_def]; exact ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    (by rw [Real.volume_Icc, sub_zero]; exact (ENNReal.ofReal_pos.mpr two_pi_pos).ne')
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
private lemma volume_Icc_inter_sin_ge {α : ℝ} (hα : α ∈ Icc (-(π / 2)) (π / 2)) :
    volume (Icc 0 (2 * π) ∩ {ω | sin α ≤ sin ω}) = ENNReal.ofReal (π - 2 * α) := by
  set S : Set ℝ := {ω | sin α ≤ sin ω}
  have hSm : MeasurableSet S := measurableSet_le measurable_const continuous_sin.measurable
  rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono Set.inter_subset_left))]
  congr 1; change volume.real (Icc 0 (2 * π) ∩ S) = π - 2 * α
  have hper : Function.Periodic (S.indicator fun _ : ℝ ↦ (1 : ℝ)) (2 * π) := fun ω ↦ by
    simp only [Set.indicator_apply, S, Set.mem_ofPred_eq, sin_add_two_pi]
  have hae : (Ioo (-(π / 2)) (3 * π / 2) ∩ Icc α (π - α) : Set ℝ) =ᵐ[volume] Ioo α (π - α) :=
    ae_eq_Ioo_of_subset_Icc (by linarith [hα.2]) (fun x hx ↦ ⟨⟨by linarith [hx.1, hα.1],
      by linarith [hx.2, hα.1]⟩, hx.1.le, hx.2.le⟩) Set.inter_subset_right
  rw [← mul_one (volume.real _), ← smul_eq_mul, ← setIntegral_const, ← setIntegral_indicator hSm,
    integral_Icc_eq_integral_Ioo, ← intervalIntegral_eq_Ioo two_pi_pos.le,
    show (2 * π : ℝ) = 0 + 2 * π by ring, hper.intervalIntegral_add_eq 0 (-(π / 2)),
    show -(π / 2) + 2 * π = 3 * π / 2 by ring, intervalIntegral_eq_Ioo (by linarith [pi_pos]),
    setIntegral_congr_fun measurableSet_Ioo (fun ω hω ↦ show S.indicator (fun _ ↦ (1 : ℝ)) ω =
      (Icc α (π - α)).indicator (fun _ ↦ (1 : ℝ)) ω by
        simp only [Set.indicator_apply, S, Set.mem_ofPred_eq, sin_le_sin_iff hα hω]),
    setIntegral_indicator measurableSet_Icc, setIntegral_congr_set hae, setIntegral_const,
    smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith [hα.2])]; ring
/-- Uniform argument of latitude pushed through `arccos (sin b * sin ω)` yields
`polarAngleMeasure b` (Definition 1). -/
theorem map_arccos_sin_azimuthMeasure_eq_polarAngleMeasure
    {b : ℝ} (hb₀ : 0 < b) (hb₁ : b ≤ π / 2) :
    azimuthMeasure.map (fun ω ↦ arccos (sin b * sin ω)) = polarAngleMeasure b := by
  have hsb := sin_pos_Ioc ⟨hb₀, hb₁⟩; have hpb := polIncl_bd hb₀ hb₁
  have := isProbabilityMeasure_azimuthMeasure
  have := isProbabilityMeasure_polarAngleMeasure hb₀ hb₁; refine Measure.ext_of_Iic _ _ fun t ↦ ?_
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic, polarAngleMeasure_Iic_eq hb₀ hb₁ t,
    azimuthMeasure_def, ProbabilityTheory.cond_apply measurableSet_Icc, Real.volume_Icc, sub_zero]
  split_ifs with ht1 ht2
  · have hsub : Icc 0 (2 * π) ∩ (fun ω ↦ arccos (sin b * sin ω)) ⁻¹' Iic t ⊆
        Icc 0 (2 * π) ∩ {ω | sin (π / 2) ≤ sin ω} := fun ω ⟨hω, hle⟩ ↦ ⟨hω, by
      have h1 := cos_le_cos_Icc (arccos_nonneg _) hle (by linarith [ht1, hpb.2.1])
      have h2 := cos_le_cos_Icc ((arccos_nonneg _).trans hle) ht1 (by linarith [hpb.2.1])
      rw [cos_arccos (by nlinarith [neg_one_le_sin ω, sin_le_one b])
        (by nlinarith [sin_le_one ω, sin_le_one b])] at h1
      rw [polarInclination_apply, cos_pi_div_two_sub] at h2
      simpa [sin_pi_div_two] using show (1 : ℝ) ≤ sin ω by nlinarith⟩
    rw [measure_mono_null hsub (by rw [volume_Icc_inter_sin_ge ⟨by linarith [pi_pos], le_rfl⟩,
      show π - 2 * (π / 2) = 0 by ring, ENNReal.ofReal_zero]), mul_zero, ENNReal.ofReal_zero]
  · push Not at ht1; set α := arcsin (cos t / sin b)
    have hdiv : |cos t / sin b| < 1 := by
      rw [abs_div, abs_of_pos hsb]; exact (div_lt_one hsb).mpr (abs_cos_lt_sin hb₀ hb₁ ⟨ht1, ht2⟩)
    have heq : (fun ω ↦ arccos (sin b * sin ω)) ⁻¹' Iic t = {ω | sin α ≤ sin ω} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
      rw [sin_arcsin (abs_lt.mp hdiv).1.le (abs_lt.mp hdiv).2.le, div_le_iff₀ hsb, mul_comm]
      exact ⟨fun h ↦ by
          have := cos_le_cos_Icc (arccos_nonneg _) h (by linarith [ht2, hpb.2.2.2])
          rwa [cos_arccos (by nlinarith [neg_one_le_sin ω, sin_le_one b])
            (by nlinarith [sin_le_one ω, sin_le_one b])] at this,
        fun h ↦ (arccos_le_arccos h).trans_eq
          (arccos_cos (by linarith [ht1, hpb.1]) (by linarith [ht2, hpb.2.2.2]))⟩
    rw [heq, volume_Icc_inter_sin_ge ⟨neg_pi_div_two_le_arcsin _, arcsin_le_pi_div_two _⟩,
      ← ENNReal.ofReal_inv_of_pos two_pi_pos, ← ENNReal.ofReal_mul (inv_nonneg.mpr two_pi_pos.le)]
    congr 1; field_simp [pi_pos.ne']; ring
  · push Not at ht2
    have hsub : Icc 0 (2 * π) ⊆ (fun ω ↦ arccos (sin b * sin ω)) ⁻¹' Iic t := fun ω _ ↦ by
      have h3 : arccos (-sin b) = π - polarInclination b := by rw [polarInclination_apply,
        ← cos_pi_div_two_sub, ← cos_pi_sub, arccos_cos (by linarith) (by linarith)]
      exact (arccos_le_arccos (by nlinarith [neg_one_le_sin ω])).trans (h3.le.trans ht2)
    rw [Set.inter_eq_left.mpr hsub, Real.volume_Icc, sub_zero, ENNReal.inv_mul_cancel
      (ENNReal.ofReal_pos.mpr two_pi_pos).ne' ENNReal.ofReal_ne_top, ENNReal.ofReal_one]
/-- `directionMarkMeasure` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_directionMarkMeasure : IsProbabilityMeasure directionMarkMeasure :=
  directionMarkMeasure_def ▸
    ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.toFinite _) (Set.insert_nonempty _ _)
/-- The direction mark `A` equals `+1` with probability `1 / 2`. -/
theorem directionMarkMeasure_singleton_one : directionMarkMeasure {1} = 1 / 2 := by
  rw [directionMarkMeasure_def, show ({1, -1} : Set ℝ) = (({1, -1} : Finset ℝ) : Set ℝ) by simp,
    show ({1} : Set ℝ) = (({1} : Finset ℝ) : Set ℝ) by simp, uniformOn_apply_finset]; norm_num
/-- The direction mark `A` equals `-1` with probability `1 / 2`. -/
theorem directionMarkMeasure_singleton_neg_one : directionMarkMeasure {-1} = 1 / 2 := by
  rw [directionMarkMeasure_def, show ({1, -1} : Set ℝ) = (({1, -1} : Finset ℝ) : Set ℝ) by simp,
    show ({-1} : Set ℝ) = (({-1} : Finset ℝ) : Set ℝ) by simp, uniformOn_apply_finset]; norm_num
/-- The joint position measure `satellitePosMeasure b` is a probability measure. -/
theorem isProbabilityMeasure_satellitePosMeasure {b : ℝ} (hb₀ : 0 < b) (hb₁ : b ≤ π / 2) :
    IsProbabilityMeasure (satellitePosMeasure b) := satellitePosMeasure_def b ▸
  @Measure.prod.instIsProbabilityMeasure _ _ _ _ _ _ isProbabilityMeasure_azimuthMeasure
    (isProbabilityMeasure_polarAngleMeasure hb₀ hb₁)
/-- The marked satellite measure `markedSatelliteMeasure b` is a probability measure. -/
theorem isProbabilityMeasure_markedSatelliteMeasure {b : ℝ} (hb₀ : 0 < b) (hb₁ : b ≤ π / 2) :
    IsProbabilityMeasure (markedSatelliteMeasure b) := markedSatelliteMeasure_def b ▸
  @Measure.prod.instIsProbabilityMeasure _ _ _ _ _ _
    (isProbabilityMeasure_satellitePosMeasure hb₀ hb₁) isProbabilityMeasure_directionMarkMeasure
/-- The `N`-satellite NBPP measure `nbppMeasure N b` is a probability measure. -/
theorem isProbabilityMeasure_nbppMeasure (N : ℕ) {b : ℝ} (hb₀ : 0 < b) (hb₁ : b ≤ π / 2) :
    IsProbabilityMeasure (nbppMeasure N b) := nbppMeasure_def N b ▸
  @Measure.pi.instIsProbabilityMeasure _ _ _ _ _
    (fun _ ↦ isProbabilityMeasure_markedSatelliteMeasure hb₀ hb₁)

/-! ### Azimuthal cap slice, Theorem 2 (`\label{thm:p_cap}`), and Appendix B -/

private lemma cos_lt_cos_iff_Ioo {ϕu σ ϕ : ℝ}
    (hϕu : ϕu ∈ Ioc 0 (π / 2)) (hσ : σ ∈ Icc 0 (π / 2)) (hϕ : ϕ ∈ Ioo 0 π) :
    cos (ϕ + ϕu) < cos σ ∧ cos σ < cos (ϕ - ϕu) ↔ ϕ ∈ Ioo |ϕu - σ| (ϕu + σ) := by
  have h1 : cos σ < cos (ϕ - ϕu) ↔ ϕu - σ < ϕ ∧ ϕ < ϕu + σ := by
    rw [← cos_abs (ϕ - ϕu), strictAntiOn_cos.lt_iff_gt ⟨hσ.1, by linarith [hσ.2, pi_pos]⟩
      ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [hϕ.1, hϕu.2, pi_pos], by linarith [hϕ.2, hϕu.1]⟩⟩,
      abs_lt]
    exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have h2 : cos (ϕ + ϕu) < cos σ ↔ σ - ϕu < ϕ := by
    by_cases hpi : ϕ + ϕu ≤ π
    · rw [strictAntiOn_cos.lt_iff_gt ⟨by linarith [hϕ.1, hϕu.1], hpi⟩
        ⟨hσ.1, by linarith [hσ.2, pi_pos]⟩]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    · push Not at hpi; have hcn := cos_neg_of_pi_div_two_lt_of_lt
        (by linarith [pi_pos, hpi] : π / 2 < ϕ + ϕu) (by linarith [hϕ.2, hϕu.2])
      exact ⟨fun _ ↦ by linarith [hσ.2, hϕu.2, pi_pos],
        fun _ ↦ hcn.trans_le (cos_nonneg_of_mem_Icc ⟨by linarith [hσ.1, pi_pos], hσ.2⟩)⟩
  rw [h1, h2]; simp only [Set.mem_Ioo, abs_lt]
  exact ⟨fun ⟨a, b, c⟩ ↦ ⟨⟨by linarith, by linarith⟩, c⟩,
    fun ⟨⟨a, b⟩, c⟩ ↦ ⟨by linarith, by linarith, c⟩⟩
/-- On `(|ϕu - σ|, ϕu + σ)`, the `arcsin` argument in `capArcLengthInner` lies in `(-1, 1)`. -/
theorem arcsin_arg_mem_Ioo {ϕu σ ϕ : ℝ}
    (hϕu : ϕu ∈ Ioc 0 (π / 2)) (hσ : σ ∈ Ioc 0 (π / 2)) (hϕ : ϕ ∈ Ioo |ϕu - σ| (ϕu + σ)) :
    (sin ϕ)⁻¹ * ((cos ϕu / sin ϕu) * cos ϕ - cos σ * (sin ϕu)⁻¹) ∈ Ioo (-1 : ℝ) 1 := by
  have hm : ϕ ∈ Ioo 0 π :=
    ⟨lt_of_le_of_lt (abs_nonneg _) hϕ.1, lt_of_lt_of_le hϕ.2 (by linarith [hϕu.2, hσ.2])⟩
  have hsu := sin_pos_Ioc hϕu; have hsϕ := sin_pos_of_pos_of_lt_pi hm.1 hm.2
  have hc := (cos_lt_cos_iff_Ioo hϕu ⟨hσ.1.le, hσ.2⟩ hm).mpr hϕ
  have hpm := arcsin_arg_pm (σ := σ) hsu.ne' hsϕ.ne'
  exact ⟨by linarith [hpm.1, div_pos (sub_pos.mpr hc.2) (mul_pos hsu hsϕ)],
    by linarith [hpm.2, div_pos (sub_pos.mpr hc.1) (mul_pos hsu hsϕ)]⟩
/-- For `ϕu ∈ (0, π / 2]`, `σ ∈ [0, π / 2]`, and `ϕ ∈ (0, π)`, `capArcLength` equals
`capArcLengthInner`. -/
theorem capArcLength_eq_capArcLengthInner {ϕu σ ϕ : ℝ}
    (hϕu : ϕu ∈ Ioc 0 (π / 2)) (hσ : σ ∈ Icc 0 (π / 2)) (hϕ : ϕ ∈ Ioo 0 π) :
    capArcLength ϕu σ ϕ = capArcLengthInner ϕu σ ϕ := by
  have hsu := sin_pos_Ioc hϕu; have hsϕ := sin_pos_of_pos_of_lt_pi hϕ.1 hϕ.2
  rw [capArcLength_apply, capArcLengthInner_apply]; split_ifs with hA hB
  · have hsum : ϕ + ϕu ≤ σ := by
      rcases max_cases (0 : ℝ) (σ - ϕu) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith [hA.2, hϕ.1, hm]
    rw [arcsin_of_one_le (one_le_arcsin_arg hsu hsϕ (cos_le_cos_Icc
      (by linarith [hϕ.1, hϕu.1]) hsum (by linarith [hσ.2, pi_pos])))]; ring
  · rfl
  · have hcos_le : cos (ϕ - ϕu) ≤ cos σ := by
      have hgt : σ - ϕu < ϕ := by
        by_contra hle; push Not at hle; exact hA ⟨hϕ.1.le, le_trans hle (le_max_right _ _)⟩
      have hsum_lt : cos (ϕ + ϕu) < cos σ := by
        by_cases hpi : ϕ + ϕu ≤ π
        · exact strictAntiOn_cos ⟨hσ.1, by linarith [hσ.2, pi_pos]⟩
            ⟨by linarith [hϕ.1, hϕu.1], hpi⟩ (by linarith)
        · push Not at hpi; exact (cos_neg_of_pi_div_two_lt_of_lt
            (by linarith [pi_pos, hpi] : π / 2 < ϕ + ϕu) (by linarith [hϕ.2, hϕu.2])).trans_le
            (cos_nonneg_of_mem_Icc ⟨by linarith [hσ.1, pi_pos], hσ.2⟩)
      by_contra hlt; push Not at hlt; exact hB ((cos_lt_cos_iff_Ioo hϕu hσ hϕ).mp ⟨hsum_lt, hlt⟩)
    rw [arcsin_of_le_neg_one (arcsin_arg_le_neg_one hsu hsϕ hcos_le)]; ring
private lemma centralAngle_le_iff_negX_le_sin {ϕu σ ϕ θ : ℝ}
    (hϕu : ϕu ∈ Ioc 0 (π / 2)) (hσ : σ ∈ Icc 0 (π / 2)) (hϕ : ϕ ∈ Ioo 0 π) :
    centralAngle ϕu θ ϕ ≤ σ ↔
      -((sin ϕ)⁻¹ * ((cos ϕu / sin ϕu) * cos ϕ - cos σ * (sin ϕu)⁻¹)) ≤ sin θ := by
  have hsu := sin_pos_Ioc hϕu; have hsϕ := sin_pos_of_pos_of_lt_pi hϕ.1 hϕ.2
  have hbd := abs_le.mp (abs_dot_le_one ϕu θ ϕ)
  have hcos : centralAngle ϕu θ ϕ ≤ σ ↔ cos σ ≤ cos ϕu * cos ϕ + sin ϕu * sin ϕ * sin θ := by
    rw [centralAngle_apply]; exact ⟨fun h ↦ by
        have := cos_le_cos_Icc (arccos_nonneg _) h (by linarith [hσ.2, pi_pos])
        rwa [cos_arccos hbd.1 hbd.2] at this,
      fun h ↦ by have := arccos_le_arccos h; rwa [arccos_cos_0pi hσ.1 hσ.2] at this⟩
  have hXeq : -((sin ϕ)⁻¹ * ((cos ϕu / sin ϕu) * cos ϕ - cos σ * (sin ϕu)⁻¹)) =
      (cos σ - cos ϕu * cos ϕ) / (sin ϕu * sin ϕ) := by field_simp [hsu.ne', hsϕ.ne']; ring
  rw [hcos, hXeq, div_le_iff₀ (mul_pos hsu hsϕ)]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- Inside `(π/2 - L/2, π/2 + L/2)`, the central angle is at most `σ`. -/
theorem centralAngle_le_of_mem_Ioo_capArcLength {ϕu σ ϕ θ : ℝ}
    (hϕu : ϕu ∈ Ioc 0 (π / 2)) (hσ : σ ∈ Icc 0 (π / 2)) (hϕ : ϕ ∈ Ioo 0 π)
    (hθ : θ ∈ Ioo (π / 2 - capArcLength ϕu σ ϕ / 2) (π / 2 + capArcLength ϕu σ ϕ / 2)) :
    centralAngle ϕu θ ϕ ≤ σ := by
  rw [capArcLength_eq_capArcLengthInner hϕu hσ hϕ, capArcLengthInner_apply] at hθ
  set X := (sin ϕ)⁻¹ * ((cos ϕu / sin ϕu) * cos ϕ - cos σ * (sin ϕu)⁻¹); have h1 : -1 ≤ X := by
    by_contra hlt; push Not at hlt; linarith [arcsin_of_le_neg_one hlt.le, hθ.1, hθ.2]
  have hα : -arcsin X ∈ Icc (-(π / 2)) (π / 2) :=
    ⟨by linarith [arcsin_le_pi_div_two X], by linarith [neg_pi_div_two_le_arcsin X]⟩
  have hθ' : θ ∈ Ioo (-(π / 2)) (3 * π / 2) :=
    ⟨by linarith [hθ.1, arcsin_le_pi_div_two X], by linarith [hθ.2, arcsin_le_pi_div_two X]⟩
  have hsin_ge := (sin_le_sin_iff hα hθ').mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  refine (centralAngle_le_iff_negX_le_sin hϕu hσ hϕ).mpr (le_trans ?_ hsin_ge)
  rw [sin_neg]; by_cases h2 : X ≤ 1 <;> [rw [sin_arcsin h1 h2];
    (push Not at h2; rw [arcsin_of_one_le h2.le, sin_pi_div_two]; linarith)]
/-- For `θ ∈ (-π/2, 3π/2)`, `centralAngle ϕu θ ϕ ≤ σ` forces `θ` into `[π/2 - L/2, π/2 + L/2]`. -/
theorem mem_Icc_capArcLength_of_centralAngle_le {ϕu σ ϕ θ : ℝ}
    (hϕu : ϕu ∈ Ioc 0 (π / 2)) (hσ : σ ∈ Icc 0 (π / 2))
    (hϕ : ϕ ∈ Ioo 0 π) (hθ : θ ∈ Ioo (-(π / 2)) (3 * π / 2))
    (hle : centralAngle ϕu θ ϕ ≤ σ) :
    θ ∈ Icc (π / 2 - capArcLength ϕu σ ϕ / 2) (π / 2 + capArcLength ϕu σ ϕ / 2) := by
  rw [capArcLength_eq_capArcLengthInner hϕu hσ hϕ, capArcLengthInner_apply]
  set X := (sin ϕ)⁻¹ * ((cos ϕu / sin ϕu) * cos ϕ - cos σ * (sin ϕu)⁻¹)
  have hsin_ge : sin (-arcsin X) ≤ sin θ := by
    have := (centralAngle_le_iff_negX_le_sin hϕu hσ hϕ).mp hle; rw [sin_neg]; by_cases h1 : -1 ≤ X
    · by_cases h2 : X ≤ 1
      · rwa [sin_arcsin h1 h2]
      · push Not at h2; rw [arcsin_of_one_le h2.le, sin_pi_div_two]; exact neg_one_le_sin θ
    · push Not at h1; rw [arcsin_of_le_neg_one h1.le, sin_neg, sin_pi_div_two, neg_neg]; linarith
  have hmem := (sin_le_sin_iff ⟨by linarith [arcsin_le_pi_div_two X],
    by linarith [neg_pi_div_two_le_arcsin X]⟩ hθ).mp hsin_ge
  exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
/-- Integrating a `2π`-periodic function `g` over `{θ ∈ [0, 2π] | centralAngle ϕu θ ϕ ≤ σ}`
equals integrating `g` over `[π/2 - L/2, π/2 + L/2]`. -/
theorem integral_Icc_indicator_centralAngle_le {ϕu σ ϕ : ℝ}
    (hϕu : ϕu ∈ Ioc 0 (π / 2)) (hσ : σ ∈ Icc 0 (π / 2)) (hϕ : ϕ ∈ Ioo 0 π)
    {g : ℝ → ℝ} (hg : Function.Periodic g (2 * π)) :
    ∫ θ in Icc 0 (2 * π), ({θ | centralAngle ϕu θ ϕ ≤ σ}.indicator g θ) =
      ∫ θ in (π / 2 - capArcLength ϕu σ ϕ / 2)..(π / 2 + capArcLength ϕu σ ϕ / 2), g θ := by
  classical
  set L := capArcLength ϕu σ ϕ
  set X := (sin ϕ)⁻¹ * ((cos ϕu / sin ϕu) * cos ϕ - cos σ * (sin ϕu)⁻¹)
  have hL : 0 ≤ L ∧ L ≤ 2 * π := by
    rw [show L = capArcLengthInner ϕu σ ϕ from capArcLength_eq_capArcLengthInner hϕu hσ hϕ,
      capArcLengthInner_apply]; exact ⟨by linarith [neg_pi_div_two_le_arcsin X],
      by linarith [arcsin_le_pi_div_two X]⟩
  set h : ℝ → ℝ := {θ | centralAngle ϕu θ ϕ ≤ σ}.indicator g
  have hper : Function.Periodic h (2 * π) := fun θ ↦ by
    simp only [h, Set.indicator_apply, Set.mem_ofPred_eq, centralAngle_apply, sin_add_two_pi,
      hg θ]
  rw [integral_Icc_eq_integral_Ioo, ← intervalIntegral_eq_Ioo two_pi_pos.le,
    show (2 * π : ℝ) = 0 + 2 * π by ring, hper.intervalIntegral_add_eq 0 (-(π / 2)),
    show -(π / 2) + 2 * π = 3 * π / 2 by ring, intervalIntegral_eq_Ioo (by linarith [pi_pos])]
  have hae : ∀ᵐ θ ∂(volume.restrict (Ioo (-(π / 2)) (3 * π / 2))),
      h θ = (Ioo (π / 2 - L / 2) (π / 2 + L / 2)).indicator g θ := by
    filter_upwards [ae_restrict_of_ae ((Measure.ae_ne volume (π / 2 - L / 2)).and
      (Measure.ae_ne volume (π / 2 + L / 2))), ae_restrict_mem measurableSet_Ioo] with θ hne hθ
    simp only [h, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Ioo]
    by_cases hm : π / 2 - L / 2 < θ ∧ θ < π / 2 + L / 2
    · rw [itel (centralAngle_le_of_mem_Ioo_capArcLength hϕu hσ hϕ hm), itel hm]
    · rw [iter fun hle ↦ hm (by
        have hc := mem_Icc_capArcLength_of_centralAngle_le hϕu hσ hϕ hθ hle
        exact ⟨lt_of_le_of_ne hc.1 hne.1.symm, lt_of_le_of_ne hc.2 hne.2⟩), iter hm]
  rw [integral_congr_ae hae, setIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_right.mpr (show Ioo (π / 2 - L / 2) (π / 2 + L / 2) ⊆ Ioo (-(π / 2)) (3 * π / 2)
      from fun x hx ↦ ⟨by linarith [hx.1, hL.2], by linarith [hx.2, hL.2]⟩),
    ← intervalIntegral_eq_Ioo (by linarith [hL.1])]
private lemma measurableSet_visibleCap (b ϕu σ : ℝ) : MeasurableSet (visibleCap b ϕu σ) := by
  rw [visibleCap_def]
  have hc : Measurable (fun p : ℝ × ℝ ↦ centralAngle ϕu p.1 p.2) := by
    simp only [centralAngle_def]; fun_prop
  exact (measurableSet_le measurable_const measurable_fst).inter ((measurableSet_le measurable_fst
    measurable_const).inter ((measurableSet_le measurable_const measurable_snd).inter
      ((measurableSet_le measurable_snd measurable_const).inter (measurableSet_le hc
        measurable_const))))
private lemma capArcLength_bounds {ϕu σ ϕ : ℝ}
    (hϕu : ϕu ∈ Icc 0 (π / 2)) (hσ : σ ∈ Icc 0 (π / 2)) (hϕ : ϕ ∈ Ioo 0 π) :
    0 ≤ capArcLength ϕu σ ϕ ∧ capArcLength ϕu σ ϕ ≤ 2 * π := by
  rcases eq_or_lt_of_le hϕu.1 with rfl | hpos
  · rw [capArcLength_apply, sub_zero, max_eq_right hσ.1, zero_sub, abs_neg, abs_of_nonneg hσ.1,
      zero_add]; split_ifs with h1 h2 <;> [exact ⟨by linarith [pi_pos], le_rfl⟩;
      exact False.elim (by linarith [h2.1, h2.2]); exact ⟨le_rfl, by linarith [pi_pos]⟩]
  · set X := (sin ϕ)⁻¹ * ((cos ϕu / sin ϕu) * cos ϕ - cos σ * (sin ϕu)⁻¹)
    rw [capArcLength_eq_capArcLengthInner ⟨hpos, hϕu.2⟩ hσ hϕ, capArcLengthInner_apply]
    exact ⟨by linarith [neg_pi_div_two_le_arcsin X], by linarith [arcsin_le_pi_div_two X]⟩
private lemma measurable_capArcLength (ϕu σ : ℝ) : Measurable (capArcLength ϕu σ) := by
  rw [capArcLength_def]; exact Measurable.ite measurableSet_Icc measurable_const
    (Measurable.ite measurableSet_Ioo (by simp only [capArcLengthInner_def]; fun_prop)
      measurable_const)
private lemma integrableOn_pdf_mul_capArcLength {b ϕu σ : ℝ} {s : Set ℝ}
    (hb₀ : 0 < b) (hb₁ : b ≤ π / 2) (hϕu : ϕu ∈ Icc 0 (π / 2)) (hσ : σ ∈ Icc 0 (π / 2)) :
    IntegrableOn (fun ϕ ↦ polarAnglePDF b ϕ * capArcLength ϕu σ ϕ) s := by
  refine ((integrable_polarAnglePDF hb₀ hb₁).const_mul (2 * π)).integrableOn.mono'
    ((measurable_polarAnglePDF b).mul (measurable_capArcLength ϕu σ)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ϕ ↦ ?_)
  by_cases hϕ : ϕ ∈ Ioo 0 π
  · have hbd := capArcLength_bounds hϕu hσ hϕ
    rw [norm_eq_abs, abs_mul, abs_of_nonneg (polarAnglePDF_nonneg hb₁ ϕ), abs_of_nonneg hbd.1]
    nlinarith [polarAnglePDF_nonneg hb₁ ϕ]
  · rw [pdf_eq_zero_off hb₁ hϕ, zero_mul, norm_zero, mul_zero]
private lemma ae_polarAngleMeasure_mem_Ioo {b : ℝ} :
    ∀ᵐ ϕ ∂(polarAngleMeasure b), ϕ ∈ Ioo (polarInclination b) (π - polarInclination b) := by
  rw [ae_iff, show {a : ℝ | a ∉ Ioo (polarInclination b) (π - polarInclination b)} =
      (Ioo (polarInclination b) (π - polarInclination b))ᶜ from rfl,
    polarAngleMeasure_def, withDensity_apply _ measurableSet_Ioo.compl]
  apply (lintegral_eq_zero_iff (measurable_polarAnglePDF b).ennreal_ofReal).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioo.compl] with ϕ hϕ
  rw [polarAnglePDF_apply, iter hϕ, ENNReal.ofReal_zero]; rfl
private lemma azimuthMeasure_centralAngle_le {ϕu σ ϕ : ℝ}
    (hϕu : ϕu ∈ Icc 0 (π / 2)) (hσ : σ ∈ Icc 0 (π / 2)) (hϕ : ϕ ∈ Ioo 0 π) :
    azimuthMeasure {θ | centralAngle ϕu θ ϕ ≤ σ} =
      ENNReal.ofReal (capArcLength ϕu σ ϕ / (2 * π)) := by
  have hm : MeasurableSet {θ | centralAngle ϕu θ ϕ ≤ σ} :=
    measurableSet_le (by simp only [centralAngle_def]; fun_prop) measurable_const
  have hfin : volume (Icc 0 (2 * π) ∩ {θ | centralAngle ϕu θ ϕ ≤ σ}) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono Set.inter_subset_left)
  rw [azimuthMeasure_def, ProbabilityTheory.cond_apply measurableSet_Icc, Real.volume_Icc,
    sub_zero, ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_inv_of_pos two_pi_pos,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr two_pi_pos.le)]
  congr 1; rw [inv_mul_eq_div]; congr 1
  change volume.real (Icc 0 (2 * π) ∩ {θ | centralAngle ϕu θ ϕ ≤ σ}) = capArcLength ϕu σ ϕ
  rw [← mul_one (volume.real _), ← smul_eq_mul, ← setIntegral_const, ← setIntegral_indicator hm]
  rcases eq_or_lt_of_le hϕu.1 with rfl | hϕu_pos
  · rw [capArcLength_apply]
    have hca : ∀ θ, centralAngle 0 θ ϕ = ϕ := fun θ ↦ by
      simp only [centralAngle_apply, cos_zero, sin_zero, one_mul, zero_mul, add_zero]
      exact arccos_cos hϕ.1.le hϕ.2.le
    simp only [hca, sub_zero, max_eq_right hσ.1, zero_sub, abs_neg, abs_of_nonneg hσ.1, zero_add]
    by_cases hle : ϕ ≤ σ
    · rw [itel ⟨hϕ.1.le, hle⟩,
        show {θ : ℝ | ϕ ≤ σ} = Set.univ from Set.eq_univ_of_forall fun _ ↦ hle,
        Set.indicator_univ, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
        Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal two_pi_pos.le]
    · rw [iter (fun h ↦ absurd h.2 hle), iter (fun h ↦ absurd h.2 (not_lt_of_ge h.1.le)),
        show {θ : ℝ | ϕ ≤ σ} = ∅ from Set.eq_empty_of_forall_notMem (fun _ ↦ hle),
        Set.indicator_empty, integral_zero]
  · rw [integral_Icc_indicator_centralAngle_le ⟨hϕu_pos, hϕu.2⟩ hσ hϕ (fun _ ↦ rfl),
      intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
/-- Appendix B integral formula (`main.tex:715`): `capProb b ϕu σ` in terms of `capArcLength`. -/
theorem capProb_eq_integral_capArcLength {b ϕu σ : ℝ} (hb₀ : 0 < b) (hb₁ : b ≤ π / 2)
    (hϕu₀ : 0 ≤ ϕu) (hϕu₁ : ϕu ≤ π / 2) (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ π / 2) :
    capProb b ϕu σ =
      (1 / (2 * π)) * ∫ ϕ in (0 : ℝ)..π, polarAnglePDF b ϕ * capArcLength ϕu σ ϕ := by
  have := isProbabilityMeasure_azimuthMeasure
  have := isProbabilityMeasure_polarAngleMeasure hb₀ hb₁
  have hcongr : ∀ᵐ ϕ ∂(polarAngleMeasure b),
      azimuthMeasure ((fun θ ↦ (θ, ϕ)) ⁻¹' visibleCap b ϕu σ) =
        ENNReal.ofReal (capArcLength ϕu σ ϕ / (2 * π)) :=
    ae_polarAngleMeasure_mem_Ioo.mono fun ϕ hϕ ↦ by
      have hpre : (fun θ ↦ (θ, ϕ)) ⁻¹' visibleCap b ϕu σ =
          Icc 0 (2 * π) ∩ {θ | centralAngle ϕu θ ϕ ≤ σ} := by
        ext θ; simp only [Set.mem_preimage, mem_visibleCap_iff, Set.mem_inter_iff, Set.mem_Icc,
          Set.mem_ofPred_eq]
        exact ⟨fun h ↦ ⟨⟨h.1, h.2.1⟩, h.2.2.2.2⟩, fun h ↦ ⟨h.1.1, h.1.2, hϕ.1.le, hϕ.2.le, h.2⟩⟩
      rw [hpre, azimuthMeasure_def, ProbabilityTheory.cond_apply measurableSet_Icc,
        ← Set.inter_assoc, Set.inter_self, ← ProbabilityTheory.cond_apply measurableSet_Icc,
        ← azimuthMeasure_def]
      exact azimuthMeasure_centralAngle_le ⟨hϕu₀, hϕu₁⟩ ⟨hσ₀, hσ₁⟩ (mem_Ioo_0pi hb₁ hϕ)
  rw [capProb_apply, Measure.real_def, satellitePosMeasure_def,
    Measure.prod_apply_symm (measurableSet_visibleCap b ϕu σ), lintegral_congr_ae hcongr,
    polarAngleMeasure_def, lintegral_withDensity_eq_lintegral_mul _ (measurable_polarAnglePDF b
      ).ennreal_ofReal (((measurable_capArcLength ϕu σ).div_const _).ennreal_ofReal)]
  set g : ℝ → ℝ := (Ioo 0 π).indicator fun x ↦ polarAnglePDF b x * (capArcLength ϕu σ x / (2 * π))
  have hprod_eq : (fun ϕ ↦ ENNReal.ofReal (polarAnglePDF b ϕ) * ENNReal.ofReal
      (capArcLength ϕu σ ϕ / (2 * π))) = fun ϕ ↦ ENNReal.ofReal (g ϕ) := funext fun ϕ ↦ by
    dsimp [g]
    by_cases hϕ : ϕ ∈ Ioo 0 π
    · rw [Set.indicator_of_mem hϕ, ENNReal.ofReal_mul (polarAnglePDF_nonneg hb₁ ϕ)]
    · rw [Set.indicator_of_notMem hϕ, pdf_eq_zero_off hb₁ hϕ, ENNReal.ofReal_zero, zero_mul]
  have hnn : ∀ ϕ, 0 ≤ g ϕ := fun ϕ ↦ by
    dsimp [g]; rw [Set.indicator_apply]; split_ifs with hϕ <;>
      [exact mul_nonneg (polarAnglePDF_nonneg hb₁ ϕ) (div_nonneg
        (capArcLength_bounds ⟨hϕu₀, hϕu₁⟩ ⟨hσ₀, hσ₁⟩ hϕ).1 two_pi_pos.le); exact le_rfl]
  have hint : Integrable g := (IntegrableOn.congr_fun ((integrableOn_pdf_mul_capArcLength hb₀ hb₁
    ⟨hϕu₀, hϕu₁⟩ ⟨hσ₀, hσ₁⟩).div_const (2 * π)) (fun _ _ ↦ by ring)
    measurableSet_Ioo).integrable_indicator measurableSet_Ioo
  rw [Pi.mul_def, hprod_eq, ← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall hnn), ENNReal.toReal_ofReal (integral_nonneg hnn),
    integral_indicator measurableSet_Ioo, ← intervalIntegral_eq_Ioo pi_pos.le,
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun ϕ _ ↦ by ring
/-- Theorem 2 (repaired `\label{thm:p_cap}`): visible cap probability. -/
theorem capProb_eq {b ϕu σ : ℝ} (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Icc 0 (π / 2))
    (hσ : σ ∈ Icc 0 (π / 2)) :
    capProb b ϕu σ = polarAngleCDF b (max 0 (σ - ϕu)) + (1 / (2 * π)) * ∫ ϕ in |ϕu - σ|..(ϕu + σ),
        polarAnglePDF b ϕ * capArcLengthInner ϕu σ ϕ := by
  have := isProbabilityMeasure_polarAngleMeasure hb.1 hb.2
  rw [capProb_eq_integral_capArcLength hb.1 hb.2 hϕu.1 hϕu.2 hσ.1 hσ.2]
  have h3 : ϕu + σ ≤ π := by linarith [hϕu.2, hσ.2]
  have h2 : |ϕu - σ| ≤ ϕu + σ := abs_le.mpr ⟨by linarith [hϕu.1, hσ.1], by linarith [hϕu.1, hσ.1]⟩
  have hii : ∀ x y, x ≤ y → IntervalIntegrable (fun ϕ ↦ polarAnglePDF b ϕ * capArcLength ϕu σ ϕ)
      volume x y := fun x y hxy ↦ (intervalIntegrable_iff_integrableOn_Icc_of_le hxy).mpr
    (integrableOn_pdf_mul_capArcLength hb.1 hb.2 hϕu hσ)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hii 0 |ϕu - σ| (abs_nonneg _))
      ((hii |ϕu - σ| (ϕu + σ) h2).trans (hii (ϕu + σ) π h3)),
    ← intervalIntegral.integral_add_adjacent_intervals (hii |ϕu - σ| (ϕu + σ) h2)
      (hii (ϕu + σ) π h3), intervalIntegral_eq_zero_of_eq_zero_Ioo h3 fun ϕ hϕ ↦ by
      have hm : max 0 (σ - ϕu) ≤ ϕu + σ :=
        max_le (by linarith [hϕu.1, hσ.1]) (by linarith [hϕu.1])
      rw [capArcLength_apply, iter fun h ↦ by linarith [h.2, hϕ.1, hm],
        iter fun h ↦ by linarith [h.2, hϕ.1], mul_zero], add_zero, mul_add]
  congr 1
  · rw [polarAngleCDF_apply, cdf_eq_real, polarAngleMeasure_def,
      TauCeti.Probability.measureReal_withDensity_ofReal (Filter.Eventually.of_forall
        (polarAnglePDF_nonneg hb.2)) measurableSet_Iic (measurable_polarAnglePDF b).aemeasurable]
    have hpdf0 : ∀ ϕ ≤ 0, polarAnglePDF b ϕ = 0 :=
      fun ϕ hϕ ↦ pdf_eq_zero_off hb.2 fun h ↦ by linarith [h.1]
    by_cases hcmp : ϕu ≤ σ
    · have hmax : max 0 (σ - ϕu) = σ - ϕu := max_eq_right (by linarith)
      rw [hmax, show |ϕu - σ| = σ - ϕu by rw [abs_of_nonpos (by linarith)]; ring,
        intervalIntegral_eq_Ioo (by linarith), setIntegral_congr_fun measurableSet_Ioo fun ϕ hϕ ↦
          by rw [capArcLength_apply, hmax, itel ⟨hϕ.1.le, hϕ.2.le⟩], integral_mul_const,
        show (1 / (2 * π)) * ((∫ ϕ in Ioo 0 (σ - ϕu), polarAnglePDF b ϕ) * (2 * π)) =
          ∫ ϕ in Ioo 0 (σ - ϕu), polarAnglePDF b ϕ by field_simp [pi_pos.ne'],
        setIntegral_Iic_eq_Ioo hpdf0]
    · push Not at hcmp; have hmax : max 0 (σ - ϕu) = 0 := max_eq_left (by linarith)
      rw [hmax, intervalIntegral_eq_zero_of_eq_zero_Ioo (abs_nonneg _) fun ϕ hϕ ↦ by
          rw [capArcLength_apply, hmax, iter fun h ↦ by linarith [h.2, hϕ.1],
            iter fun h ↦ by linarith [h.1, hϕ.2], mul_zero],
        mul_zero, setIntegral_eq_zero_of_forall_eq_zero hpdf0]
  · rw [intervalIntegral_eq_Ioo h2, intervalIntegral_eq_Ioo h2]
    refine congrArg _ (setIntegral_congr_fun measurableSet_Ioo fun ϕ hϕ ↦ ?_)
    have hm : max 0 (σ - ϕu) ≤ |ϕu - σ| :=
      max_le (abs_nonneg _) (by rw [abs_sub_comm]; exact le_abs_self _)
    rw [capArcLength_apply, iter fun h ↦ by linarith [h.2, hϕ.1, hm], itel (Set.mem_Ioo.mp hϕ)]
/-- `capProb b ϕu σ` is always nonnegative. -/
theorem capProb_nonneg (b ϕu σ : ℝ) : 0 ≤ capProb b ϕu σ :=
  capProb_apply b ϕu σ ▸ ENNReal.toReal_nonneg
/-- `capProb b ϕu σ` is at most `1` for `0 < b ≤ π / 2`. -/
theorem capProb_le_one {b : ℝ} (hb₀ : 0 < b) (hb₁ : b ≤ π / 2) (ϕu σ : ℝ) :
    capProb b ϕu σ ≤ 1 := by
  have := isProbabilityMeasure_satellitePosMeasure hb₀ hb₁; rw [capProb_apply]
  exact measureReal_le_one
/-- `satSuccessProb b ϕu σ₁` is always nonnegative. -/
theorem satSuccessProb_nonneg (b ϕu σ₁ : ℝ) : 0 ≤ satSuccessProb b ϕu σ₁ :=
  satSuccessProb_apply b ϕu σ₁ ▸ capProb_nonneg b ϕu σ₁
/-- `satSuccessProb b ϕu σ₁` is at most `1` for `0 < b ≤ π / 2`. -/
theorem satSuccessProb_le_one {b : ℝ} (hb₀ : 0 < b) (hb₁ : b ≤ π / 2) (ϕu σ₁ : ℝ) :
    satSuccessProb b ϕu σ₁ ≤ 1 := satSuccessProb_apply b ϕu σ₁ ▸ capProb_le_one hb₀ hb₁ ϕu σ₁
/-- `capProb b ϕu` is monotone in the central angle radius `σ`. -/
theorem monotone_capProb {b : ℝ} (hb₀ : 0 < b) (hb₁ : b ≤ π / 2) (ϕu : ℝ) :
    Monotone (capProb b ϕu) := fun _ _ hle ↦ by
  have := isProbabilityMeasure_satellitePosMeasure hb₀ hb₁; rw [capProb_apply, capProb_apply]
  exact measureReal_mono fun p hp ↦ by
    simp only [mem_visibleCap_iff] at hp ⊢
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.trans hle⟩
/-- When `σ ≤ minCentralAngle b ϕu`, the visible cap probability is `0`. -/
theorem capProb_of_le_minCentralAngle {b ϕu σ : ℝ} (hb₀ : 0 < b) (hb₁ : b ≤ π / 2)
    (hϕu₀ : 0 ≤ ϕu) (hϕu₁ : ϕu ≤ π / 2) (hσ : σ ≤ minCentralAngle b ϕu) : capProb b ϕu σ = 0 := by
  by_cases hσ0 : σ < 0
  · rw [capProb_apply, show visibleCap b ϕu σ = ∅ from Set.eq_empty_of_forall_notMem fun p hp ↦ by
      simp only [mem_visibleCap_iff, centralAngle_apply] at hp
      linarith [arccos_nonneg (cos ϕu * cos p.2 + sin ϕu * sin p.2 * sin p.1)], measureReal_empty]
  · push Not at hσ0; have hσ_le : σ ≤ π / 2 := by
      rw [minCentralAngle_apply, polarInclination_apply] at hσ
      exact hσ.trans (max_le (by linarith [pi_pos]) (by linarith))
    rw [capProb_eq_integral_capArcLength hb₀ hb₁ hϕu₀ hϕu₁ hσ0 hσ_le,
      intervalIntegral_eq_zero_of_eq_zero_Ioo pi_pos.le fun ϕ hϕ ↦ ?_, mul_zero]
    by_cases hpol : ϕ ∈ Ioo (polarInclination b) (π - polarInclination b)
    · rw [minCentralAngle_apply] at hσ
      rcases le_or_gt (polarInclination b - ϕu) 0 with hcase | hcase
      · have hσz : σ = 0 := le_antisymm (by rwa [max_eq_left hcase] at hσ) hσ0; subst hσz
        rw [capArcLength_apply, iter (fun h ↦ by
            rw [zero_sub, max_eq_left (by linarith)] at h; linarith [hϕ.1, h.2]),
          iter (fun h ↦ by
            rw [sub_zero, abs_of_nonneg hϕu₀, add_zero] at h; linarith [h.1, h.2]), mul_zero]
      · rw [max_eq_right hcase.le] at hσ; rw [capArcLength_apply, iter (fun h ↦ by
            rcases max_cases (0 : ℝ) (σ - ϕu) with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
              linarith [h.2, hm, hϕ.1, hpol.1, hϕu₀]),
          iter (fun h ↦ by linarith [h.2, hpol.1]), mul_zero]
    · rw [polarAnglePDF_apply, iter hpol, zero_mul]
/-- For `minCentralAngle b ϕu < σ ≤ π / 2`, the visible cap probability is strictly positive. -/
theorem capProb_pos {b ϕu σ : ℝ} (hb₀ : 0 < b) (hb₁ : b ≤ π / 2)
    (hϕu₀ : 0 ≤ ϕu) (hϕu₁ : ϕu ≤ π / 2) (hσ₁ : σ ≤ π / 2) (hpos : minCentralAngle b ϕu < σ) :
    0 < capProb b ϕu σ := by
  rw [minCentralAngle_apply] at hpos; have hσ₀ : 0 < σ := lt_of_le_of_lt (le_max_left _ _) hpos
  have hvis : polarInclination b < ϕu + σ := by linarith [lt_of_le_of_lt (le_max_right _ _) hpos]
  have hpb := polIncl_bd hb₀ hb₁
  rw [capProb_eq_integral_capArcLength hb₀ hb₁ hϕu₀ hϕu₁ hσ₀.le hσ₁, intervalIntegral_eq_Ioo
    pi_pos.le, mul_pos_iff_of_pos_left (div_pos one_pos two_pi_pos),
    setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_mem measurableSet_Ioo).mono fun ϕ hϕ ↦
      mul_nonneg (polarAnglePDF_nonneg hb₁ ϕ)
        (capArcLength_bounds ⟨hϕu₀, hϕu₁⟩ ⟨hσ₀.le, hσ₁⟩ hϕ).1)
    (integrableOn_pdf_mul_capArcLength hb₀ hb₁ ⟨hϕu₀, hϕu₁⟩ ⟨hσ₀.le, hσ₁⟩)]
  set a := max (polarInclination b) (ϕu - σ); set c := min (ϕu + σ) (π - polarInclination b)
  have hac : a < c := by
    simp only [a, c, max_lt_iff, lt_min_iff]
    exact ⟨⟨hvis, by linarith [hpb.2.1, hpb.2.2.1]⟩, ⟨by linarith, by linarith [hϕu₁, hpb.2.2.1]⟩⟩
  refine (by rw [measure_sdiff_null Real.volume_singleton, Real.volume_Ioo]
             exact ENNReal.ofReal_pos.mpr (by linarith) :
    0 < volume (Ioo a c \ {σ - ϕu})).trans_le (measure_mono fun ϕ ⟨hϕ, hne⟩ ↦ ?_)
  have hpol : ϕ ∈ Ioo (polarInclination b) (π - polarInclination b) :=
    ⟨(le_max_left _ _).trans_lt hϕ.1, hϕ.2.trans_le (min_le_right _ _)⟩
  have h0pi := mem_Ioo_0pi hb₁ hpol
  refine ⟨mul_ne_zero (pdf_pos_of_mem hb₀ hb₁ hpol).ne' ?_, h0pi⟩
  rw [capArcLength_apply]; split_ifs with hA hB
  · exact two_pi_pos.ne'
  · rcases eq_or_lt_of_le hϕu₀ with rfl | hϕu_pos
    · rw [zero_sub, abs_neg, abs_of_nonneg hσ₀.le, zero_add] at hB; linarith [hB.1, hB.2]
    · rw [capArcLengthInner_apply]; have hm := arcsin_arg_mem_Ioo ⟨hϕu_pos, hϕu₁⟩ ⟨hσ₀, hσ₁⟩ hB
      linarith [arcsin_lt_arcsin (by norm_num) hm.1 hm.2.le, arcsin_neg (1 : ℝ), arcsin_one]
  · exfalso; have hle0 : σ - ϕu ≤ ϕ := by
      by_contra hle; push Not at hle; exact hA ⟨h0pi.1.le, hle.le.trans (le_max_right _ _)⟩
    have hgt : σ - ϕu < ϕ := lt_of_le_of_ne hle0 (Ne.symm (Set.mem_singleton_iff.mp.mt hne))
    exact hB ⟨abs_lt.mpr ⟨by linarith, (le_max_right _ _).trans_lt hϕ.1⟩,
      hϕ.2.trans_le (min_le_left _ _)⟩
/-- `satSuccessProb b ϕu σ₁ > 0` for `0 < σ₁ ≤ π / 2` and `polarInclination b - ϕu < σ₁`. -/
theorem satSuccessProb_pos {b ϕu σ₁ : ℝ} (hb₀ : 0 < b) (hb₁ : b ≤ π / 2)
    (hϕu₀ : 0 ≤ ϕu) (hϕu₁ : ϕu ≤ π / 2) (hσ₀ : 0 < σ₁) (hσ₁ : σ₁ ≤ π / 2)
    (hvis : polarInclination b - ϕu < σ₁) : 0 < satSuccessProb b ϕu σ₁ :=
  satSuccessProb_apply b ϕu σ₁ ▸ capProb_pos hb₀ hb₁ hϕu₀ hϕu₁ hσ₁
    (by rw [minCentralAngle_apply]; exact max_lt hσ₀ hvis)
/-- `{p | centralAngle ϕu p.1 p.2 = σ}` has `satellitePosMeasure` zero. -/
theorem satellitePosMeasure_centralAngle_eq_zero {b : ℝ} (hb₀ : 0 < b) (hb₁ : b ≤ π / 2)
    (ϕu σ : ℝ) : satellitePosMeasure b {p : ℝ × ℝ | centralAngle ϕu p.1 p.2 = σ} = 0 := by
  have := isProbabilityMeasure_azimuthMeasure
  have := isProbabilityMeasure_polarAngleMeasure hb₀ hb₁
  have hm : MeasurableSet {p : ℝ × ℝ | centralAngle ϕu p.1 p.2 = σ} :=
    measurableSet_eq_fun (by simp only [centralAngle_def]; fun_prop) measurable_const
  rw [satellitePosMeasure_def, Measure.prod_apply_symm hm]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hm)).mpr ?_
  by_cases hsu : sin ϕu = 0
  · have hcsq : cos ϕu ^ 2 = 1 := by nlinarith [sin_sq_add_cos_sq ϕu]
    have hnull : polarAngleMeasure b {arccos (cos ϕu * cos σ)} = 0 := by
      rw [polarAngleMeasure_def, withDensity_apply _ (measurableSet_singleton _),
        Measure.restrict_singleton, Real.volume_singleton, zero_smul, lintegral_zero_measure]
    filter_upwards [ae_polarAngleMeasure_mem_Ioo (b := b), (ae_iff.mpr (by simpa using hnull) :
      ∀ᵐ ϕ ∂(polarAngleMeasure b), ϕ ≠ arccos (cos ϕu * cos σ))] with ϕ hϕ hne
    have h0pi := mem_Ioo_0pi hb₁ hϕ
    rw [show (fun θ ↦ (θ, ϕ)) ⁻¹' {p : ℝ × ℝ | centralAngle ϕu p.1 p.2 = σ} = ∅ from
      Set.eq_empty_of_forall_notMem fun θ hθ ↦ hne (by
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, centralAngle_apply, hsu, zero_mul,
          add_zero] at hθ
        have hca : |cos ϕu| = 1 := by nlinarith [sq_abs (cos ϕu), abs_nonneg (cos ϕu)]
        have hbd := abs_le.mp (show |cos ϕu * cos ϕ| ≤ 1 by
          rw [abs_mul, hca, one_mul]; exact abs_cos_le_one ϕ)
        have hcos : cos ϕu * cos ϕ = cos σ := by rw [← hθ, cos_arccos hbd.1 hbd.2]
        rw [← arccos_cos h0pi.1.le h0pi.2.le, ← hcos, ← mul_assoc, ← sq, hcsq, one_mul]),
      measure_empty]; rfl
  · filter_upwards [ae_polarAngleMeasure_mem_Ioo (b := b)] with ϕ hϕ
    have h0pi := mem_Ioo_0pi hb₁ hϕ; have hsϕ := (sin_pos_of_pos_of_lt_pi h0pi.1 h0pi.2).ne'
    set y := (cos σ - cos ϕu * cos ϕ) / (sin ϕu * sin ϕ); refine measure_mono_null (fun θ hθ ↦ by
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, centralAngle_apply] at hθ ⊢
      have hbd := abs_le.mp (abs_dot_le_one ϕu θ ϕ)
      have hcos : cos ϕu * cos ϕ + sin ϕu * sin ϕ * sin θ = cos σ := by
        rw [← hθ, cos_arccos hbd.1 hbd.2]
      exact (eq_div_iff (mul_ne_zero hsu hsϕ)).mpr (by linarith) :
      (fun θ ↦ (θ, ϕ)) ⁻¹' {p : ℝ × ℝ | centralAngle ϕu p.1 p.2 = σ} ⊆ {θ | sin θ = y}) ?_
    rw [azimuthMeasure_def, ProbabilityTheory.cond_apply measurableSet_Icc]
    suffices h0 : volume (Icc 0 (2 * π) ∩ {θ | sin θ = y}) = 0 by rw [h0, mul_zero]
    by_cases hy : y ∈ Icc (-1 : ℝ) 1
    · set α := arcsin y; have hsinα : sin α = y := sin_arcsin hy.1 hy.2
      have hα : α ∈ Icc (-(π / 2)) (π / 2) := ⟨neg_pi_div_two_le_arcsin y, arcsin_le_pi_div_two y⟩
      refine measure_mono_null (fun θ ⟨hθ, hsin⟩ ↦ by
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        rcases lt_trichotomy θ (3 * π / 2) with hlt | rfl | hgt
        · rcases (sin_eq_sin_iff hα ⟨by linarith [hθ.1, pi_pos], hlt⟩).mp
            (hsin.trans hsinα.symm) with rfl | rfl <;> simp
        · exact Or.inl rfl
        · rcases (sin_eq_sin_iff hα ⟨by linarith [hgt, pi_pos],
            (by linarith [hθ.2, pi_pos] : θ - 2 * π < 3 * π / 2)⟩).mp
            (by rw [sin_sub_two_pi, hsin, hsinα]) with h1 | h2 <;>
            [exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))));
             exact Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))] :
        Icc 0 (2 * π) ∩ {θ | sin θ = y} ⊆
          ({3 * π / 2, α, π - α, α + 2 * π, 3 * π - α} : Finset ℝ))
        (Set.Finite.measure_zero (Finset.finite_toSet _) _)
    · rw [show {θ : ℝ | sin θ = y} = ∅ from Set.eq_empty_of_forall_notMem fun θ hθ ↦
        hy ⟨hθ ▸ neg_one_le_sin θ, hθ ▸ sin_le_one θ⟩, Set.inter_empty, measure_empty]

/-! ### Binomial visibility count and availability probability -/

/-- The visible satellite count equals the cardinality of visible satellite indices. -/
theorem visibleCount_eq_card_filter (b ϕu σ₁ : ℝ) {N : ℕ} (ω : Fin N → (ℝ × ℝ) × ℝ)
    [DecidablePred fun i : Fin N ↦ (ω i).1 ∈ visibleCap b ϕu σ₁] :
    visibleCount b ϕu σ₁ ω =
      (Finset.univ.filter fun i : Fin N ↦ (ω i).1 ∈ visibleCap b ϕu σ₁).card := by
  rw [visibleCount_apply, Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Set.indicator_apply]; split_ifs <;> rfl
/-- Under `nbppMeasure N b`, `visibleCount b ϕu σ₁` has law `Bin(N, satSuccessProb b ϕu σ₁)`. -/
theorem hasLaw_visibleCount (N : ℕ) {b : ℝ} (hb₀ : 0 < b) (hb₁ : b ≤ π / 2) (ϕu σ₁ : ℝ) :
    HasLaw (visibleCount b ϕu σ₁)
      (binomial N ⟨satSuccessProb b ϕu σ₁, satSuccessProb_nonneg b ϕu σ₁,
        satSuccessProb_le_one hb₀ hb₁ ϕu σ₁⟩) (nbppMeasure N b) := by classical
  set p : unitInterval :=
    ⟨satSuccessProb b ϕu σ₁, satSuccessProb_nonneg b ϕu σ₁, satSuccessProb_le_one hb₀ hb₁ ϕu σ₁⟩
  have := isProbabilityMeasure_satellitePosMeasure hb₀ hb₁
  have := isProbabilityMeasure_directionMarkMeasure
  have := isProbabilityMeasure_markedSatelliteMeasure hb₀ hb₁
  have := isProbabilityMeasure_nbppMeasure N hb₀ hb₁
  set ind : ℝ × ℝ → ℕ := (visibleCap b ϕu σ₁).indicator (1 : ℝ × ℝ → ℕ)
  have hindq : ∀ q, ind q = if q ∈ visibleCap b ϕu σ₁ then 1 else 0 := fun q ↦ by
    by_cases hq : q ∈ visibleCap b ϕu σ₁ <;>
      [exact (Set.indicator_of_mem hq _).trans (itel hq).symm;
       exact (Set.indicator_of_notMem hq _).trans (iter hq).symm]
  have hindm : Measurable ind := measurable_one.indicator (measurableSet_visibleCap b ϕu σ₁)
  set f : (ℝ × ℝ) × ℝ → ℕ := ind ∘ Prod.fst; have hfm : Measurable f := hindm.comp measurable_fst
  have hindep : iIndepFun (fun (i : Fin N) (ω : Fin N → (ℝ × ℝ) × ℝ) ↦ f (ω i))
      (nbppMeasure N b) := by rw [nbppMeasure_def]; exact iIndepFun_pi fun _ ↦ hfm.aemeasurable
  have hlaw_i : ∀ i : Fin N, HasLaw (fun ω : Fin N → (ℝ × ℝ) × ℝ ↦ f (ω i))
      (bernoulliMeasure (1 : ℕ) 0 p) (nbppMeasure N b) := fun i ↦ by
    refine ⟨(hfm.comp (measurable_pi_apply i)).aemeasurable, ?_⟩
    rw [nbppMeasure_def, show (fun ω : Fin N → (ℝ × ℝ) × ℝ ↦ f (ω i)) = f ∘ Function.eval i
        from rfl, ← Measure.map_map hfm (measurable_pi_apply i),
      (measurePreserving_eval (fun _ : Fin N ↦ markedSatelliteMeasure b) i).map_eq,
      markedSatelliteMeasure_def, ← Measure.map_map hindm measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul]
    refine Measure.ext_of_singleton fun k ↦ ?_
    rw [Measure.map_apply hindm (measurableSet_singleton k)]
    have hcap : satellitePosMeasure b (visibleCap b ϕu σ₁) = ENNReal.ofReal (p : ℝ) := by
      rw [show (p : ℝ) = (satellitePosMeasure b).real (visibleCap b ϕu σ₁) by
          simp [p, satSuccessProb_apply, capProb_apply],
        Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    match k with
    | 0 =>
      rw [show ind ⁻¹' {0} = (visibleCap b ϕu σ₁)ᶜ from Set.ext fun q ↦ by
          by_cases hq : q ∈ visibleCap b ϕu σ₁ <;> simp [hindq, hq],
        measure_compl (measurableSet_visibleCap b ϕu σ₁) (measure_ne_top _ _), measure_univ, hcap,
        bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton 0) (by simp) (by simp),
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ p.2.1,
        ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr p.2.2)]; rfl
    | 1 =>
      rw [show ind ⁻¹' {1} = visibleCap b ϕu σ₁ from Set.ext fun q ↦ by
          by_cases hq : q ∈ visibleCap b ϕu σ₁ <;> simp [hindq, hq],
        hcap, bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton 1)
          (by simp) (by simp), ENNReal.ofReal_eq_coe_nnreal p.2.1]; rfl
    | k + 2 =>
      rw [show ind ⁻¹' {k + 2} = ∅ from Set.ext fun q ↦ by
          by_cases hq : q ∈ visibleCap b ϕu σ₁ <;> simp [hindq, hq],
        measure_empty, bernoulliMeasure_apply p (measurableSet_singleton (k + 2))]; simp
  rw [show visibleCount b ϕu σ₁ = fun ω : Fin N → (ℝ × ℝ) × ℝ ↦ ∑ i : Fin N, f (ω i) from
      funext fun ω ↦ by rw [visibleCount_apply]; rfl]
  simpa [Fintype.card_fin] using TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindep hlaw_i
/-- Probability mass function of the number of visible satellites (`main.tex:348`). -/
theorem prob_visibleCount_eq (N n : ℕ) {b : ℝ} (hb₀ : 0 < b) (hb₁ : b ≤ π / 2) (ϕu σ₁ : ℝ) :
    (nbppMeasure N b).real {ω | visibleCount b ϕu σ₁ ω = n} =
      N.choose n * satSuccessProb b ϕu σ₁ ^ n * (1 - satSuccessProb b ϕu σ₁) ^ (N - n) := by
  have hlaw := hasLaw_visibleCount N hb₀ hb₁ ϕu σ₁
  rw [show (nbppMeasure N b).real {ω | visibleCount b ϕu σ₁ ω = n} =
      (binomial N ⟨satSuccessProb b ϕu σ₁, satSuccessProb_nonneg b ϕu σ₁,
        satSuccessProb_le_one hb₀ hb₁ ϕu σ₁⟩).real {n} by
      rw [← hlaw.map_eq, Measure.real_def, Measure.real_def,
        Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton n)]; rfl,
    binomial_real_singleton]
/-- Availability probability `P(1 ≤ visibleCount) = availabilityProb N b ϕu σ₁`
(`main.tex:351`). -/
theorem prob_visibleCount_pos_eq_availabilityProb (N : ℕ)
    {b : ℝ} (hb₀ : 0 < b) (hb₁ : b ≤ π / 2) (ϕu σ₁ : ℝ) :
    (nbppMeasure N b).real {ω | 1 ≤ visibleCount b ϕu σ₁ ω} = availabilityProb N b ϕu σ₁ := by
  have := isProbabilityMeasure_nbppMeasure N hb₀ hb₁
  have hm : Measurable (fun ω : Fin N → (ℝ × ℝ) × ℝ ↦ visibleCount b ϕu σ₁ ω) := by
    simp only [visibleCount_def]; exact Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_one.indicator (measurableSet_visibleCap b ϕu σ₁)).comp
        (measurable_fst.comp (measurable_pi_apply i))
  have hmeas0 : MeasurableSet {ω : Fin N → (ℝ × ℝ) × ℝ | visibleCount b ϕu σ₁ ω = 0} :=
    hm (measurableSet_singleton 0)
  rw [show {ω : Fin N → (ℝ × ℝ) × ℝ | 1 ≤ visibleCount b ϕu σ₁ ω} =
      {ω : Fin N → (ℝ × ℝ) × ℝ | visibleCount b ϕu σ₁ ω = 0}ᶜ by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]; omega,
    probReal_compl_eq_one_sub hmeas0, prob_visibleCount_eq N 0 hb₀ hb₁ ϕu σ₁,
    availabilityProb_apply]; simp
/-- Expected number of visible satellites equals `N * satSuccessProb b ϕu σ₁` (`main.tex:352`). -/
theorem integral_visibleCount_eq (N : ℕ) {b : ℝ} (hb₀ : 0 < b) (hb₁ : b ≤ π / 2) (ϕu σ₁ : ℝ) :
    ∫ ω, (visibleCount b ϕu σ₁ ω : ℝ) ∂(nbppMeasure N b) = N * satSuccessProb b ϕu σ₁ := by
  have hlawR : HasLaw (fun ω ↦ (visibleCount b ϕu σ₁ ω : ℝ))
      ((binomial N ⟨satSuccessProb b ϕu σ₁, satSuccessProb_nonneg b ϕu σ₁,
        satSuccessProb_le_one hb₀ hb₁ ϕu σ₁⟩).map (Nat.cast : ℕ → ℝ)) (nbppMeasure N b) :=
    (HasLaw.mk measurable_from_top.aemeasurable rfl).comp (hasLaw_visibleCount N hb₀ hb₁ ϕu σ₁)
  rw [integral_of_hasLaw_binomial hlawR, mul_comm]

/-! ### Lemma 1: cosine-derivative of cap probability and Discrepancy 1 counterexamples -/

private lemma cos_bounds_iff_Ioo {ϕu u ϕ : ℝ}
    (hϕu : ϕu ∈ Ioc 0 (π / 2)) (hu : u ∈ Icc (0 : ℝ) 1) (hϕ : ϕ ∈ Ioo 0 π) :
    cos (ϕ + ϕu) < u ∧ u < cos (ϕ - ϕu) ↔ ϕ ∈ Ioo |ϕu - arccos u| (ϕu + arccos u) := by
  simpa [cos_arccos (by linarith [hu.1]) hu.2] using
    cos_lt_cos_iff_Ioo hϕu ⟨arccos_nonneg u, arccos_le_pi_div_two.mpr hu.1⟩ hϕ
private lemma capArcLengthCosDeriv_eq_sqrt {ϕu u ϕ : ℝ} (hϕu : ϕu ∈ Ioc 0 (π / 2))
    (hϕ : ϕ ∈ Ioo 0 π) (hu : u ∈ Ioo (cos (ϕ + ϕu)) (cos (ϕ - ϕu))) :
    capArcLengthCosDeriv ϕu u ϕ = -2 / √((u - cos (ϕ + ϕu)) * (cos (ϕ - ϕu) - u)) := by
  have hsu := sin_pos_Ioc hϕu; have hsϕ := sin_pos_of_pos_of_lt_pi hϕ.1 hϕ.2
  have hnum := mul_pos (sub_pos.mpr hu.1) (sub_pos.mpr hu.2)
  have h1 : 1 - ((cos ϕu / sin ϕu) * (cos ϕ / sin ϕ) - u * (sin ϕu)⁻¹ * (sin ϕ)⁻¹) ^ 2 =
      (u - cos (ϕ + ϕu)) * (cos (ϕ - ϕu) - u) / (sin ϕu ^ 2 * sin ϕ ^ 2) := by
    rw [cos_add, cos_sub]; have := sin_sq_add_cos_sq ϕu; have := sin_sq_add_cos_sq ϕ
    field_simp [hsu.ne', hsϕ.ne']; nlinarith
  rw [capArcLengthCosDeriv_apply, h1, show sin ϕu ^ 2 * sin ϕ ^ 2 = (sin ϕu * sin ϕ) ^ 2 by ring,
    sqrt_div hnum.le, sqrt_sq (mul_pos hsu hsϕ).le]
  field_simp [hsu.ne', hsϕ.ne', (sqrt_pos.mpr hnum).ne']
private lemma neg_capArcLengthCosDeriv_nonneg {ϕu u ϕ : ℝ}
    (hϕu : ϕu ∈ Ioc 0 (π / 2)) (hϕ : ϕ ∈ Ioo 0 π) : 0 ≤ -capArcLengthCosDeriv ϕu u ϕ := by
  have := sin_pos_Ioc hϕu; have := sin_pos_of_pos_of_lt_pi hϕ.1 hϕ.2
  rw [capArcLengthCosDeriv_apply, neg_div, neg_neg]; positivity
/-- Pointwise derivative of `v ↦ capArcLengthInner ϕu (arccos v) ϕ` (`main.tex:397-398`). -/
theorem hasDerivAt_capArcLengthInner_cos {ϕu u ϕ : ℝ}
    (hϕu : ϕu ∈ Ioc 0 (π / 2)) (hϕ : ϕ ∈ Ioo 0 π) (hu : u ∈ Ioo (cos (ϕ + ϕu)) (cos (ϕ - ϕu))) :
    HasDerivAt (fun v ↦ capArcLengthInner ϕu (arccos v) ϕ) (capArcLengthCosDeriv ϕu u ϕ) u := by
  have hsu := sin_pos_Ioc hϕu; have hsϕ := sin_pos_of_pos_of_lt_pi hϕ.1 hϕ.2
  set g : ℝ → ℝ := fun v ↦ (sin ϕ)⁻¹ * ((cos ϕu / sin ϕu) * cos ϕ - v * (sin ϕu)⁻¹)
  have hpm := arcsin_arg_pm (σ := arccos u) hsu.ne' hsϕ.ne'
  rw [cos_arccos (le_trans (neg_one_le_cos _) hu.1.le) (hu.2.le.trans (cos_le_one _))] at hpm
  have hg : g u ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [hpm.1, div_pos (sub_pos.mpr hu.2) (mul_pos hsu hsϕ)],
     by linarith [hpm.2, div_pos (sub_pos.mpr hu.1) (mul_pos hsu hsϕ)]⟩
  have hdg : HasDerivAt g (-(sin ϕ)⁻¹ * (sin ϕu)⁻¹) u := by
    simpa [g, mul_comm, mul_left_comm, mul_assoc] using
      (((hasDerivAt_id u).mul_const (sin ϕu)⁻¹).const_sub _).const_mul (sin ϕ)⁻¹
  have heq : (fun v ↦ capArcLengthInner ϕu (arccos v) ϕ) =ᶠ[nhds u]
      fun v ↦ π + 2 * arcsin (g v) := by
    filter_upwards [Ioo_mem_nhds (lt_of_le_of_lt (neg_one_le_cos _) hu.1)
      (lt_of_lt_of_le hu.2 (cos_le_one _))] with v hv
    simp [capArcLengthInner_apply, g, cos_arccos hv.1.le hv.2.le]
  refine (((((hasDerivAt_arcsin hg.1.ne' hg.2.ne).comp u hdg).const_mul 2).const_add
    _).congr_of_eventuallyEq heq).congr_deriv ?_
  have hgsq : g u = (cos ϕu / sin ϕu) * (cos ϕ / sin ϕ) - u * (sin ϕu)⁻¹ * (sin ϕ)⁻¹ := by
    simp only [g]; field_simp [hsu.ne', hsϕ.ne']
  have hs : √(1 - g u ^ 2) ≠ 0 := sqrt_ne_zero'.mpr (by nlinarith [hg.1, hg.2])
  rw [capArcLengthCosDeriv_apply, ← hgsq]; field_simp [hs]
private lemma integral_cosDeriv_eq_sub_capArcLength {ϕu σa σb ϕ : ℝ} (hϕu : ϕu ∈ Ioc 0 (π / 2))
    (hϕ : ϕ ∈ Ioo 0 π) (hσa : 0 ≤ σa) (hab : σa ≤ σb) (hσb : σb ≤ π / 2) :
    (∫ u in Icc (cos σb) (cos σa), (Ioo (cos (ϕ + ϕu)) (cos (ϕ - ϕu))).indicator
        (fun v ↦ -capArcLengthCosDeriv ϕu v ϕ) u) = capArcLength ϕu σb ϕ - capArcLength ϕu σa ϕ ∧
    IntegrableOn (fun u ↦ (Ioo (cos (ϕ + ϕu)) (cos (ϕ - ϕu))).indicator
      (fun v ↦ -capArcLengthCosDeriv ϕu v ϕ) u) (Icc (cos σb) (cos σa)) := by
  have hu_le := cos_le_cos_Icc hσa hab (by linarith [hσb, pi_pos])
  set lo := max (cos σb) (cos (ϕ + ϕu)); set hi := min (cos σa) (cos (ϕ - ϕu))
  have hsu := sin_pos_Ioc hϕu; have hsϕ := sin_pos_of_pos_of_lt_pi hϕ.1 hϕ.2
  have hnn : ∀ v, 0 ≤ -capArcLengthCosDeriv ϕu v ϕ :=
    fun _ ↦ neg_capArcLengthCosDeriv_nonneg hϕu hϕ
  have hI_on : ∀ S : Set ℝ, (Icc (cos σb) (cos σa) ∩ Ioo (cos (ϕ + ϕu)) (cos (ϕ - ϕu))) =ᵐ[volume]
      S → IntegrableOn (fun v ↦ -capArcLengthCosDeriv ϕu v ϕ) S → IntegrableOn (fun u ↦
        (Ioo (cos (ϕ + ϕu)) (cos (ϕ - ϕu))).indicator (fun v ↦ -capArcLengthCosDeriv ϕu v ϕ) u)
          (Icc (cos σb) (cos σa)) := fun S hae hS ↦ by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo]
    change Integrable (fun v ↦ -capArcLengthCosDeriv ϕu v ϕ)
      ((volume.restrict (Icc (cos σb) (cos σa))).restrict (Ioo (cos (ϕ + ϕu)) (cos (ϕ - ϕu))))
    rw [Measure.restrict_restrict measurableSet_Ioo, Set.inter_comm]; exact hS.congr_set_ae hae
  by_cases hlt : lo < hi
  · have hsub : Ioo lo hi ⊆ Ioo (cos (ϕ + ϕu)) (cos (ϕ - ϕu)) := fun u hu ↦
      ⟨(le_max_right _ _).trans_lt hu.1, hu.2.trans_le (min_le_right _ _)⟩
    have hcont : ContinuousOn (fun v ↦ -capArcLengthInner ϕu (arccos v) ϕ) (Icc lo hi) := by
      simp only [capArcLengthInner_def]; fun_prop
    have hd : ∀ u ∈ Ioo lo hi, HasDerivAt (fun v ↦ -capArcLengthInner ϕu (arccos v) ϕ)
        (-capArcLengthCosDeriv ϕu u ϕ) u :=
      fun u hu ↦ (hasDerivAt_capArcLengthInner_cos hϕu hϕ (hsub hu)).neg
    have hae : (Icc (cos σb) (cos σa) ∩ Ioo (cos (ϕ + ϕu)) (cos (ϕ - ϕu)) : Set ℝ) =ᵐ[volume]
        Ioo lo hi := ae_eq_Ioo_of_subset_Icc hlt.le
      (fun u hu ↦ ⟨⟨(le_max_left _ _).trans hu.1.le, hu.2.le.trans (min_le_left _ _)⟩, hsub hu⟩)
      (fun u ⟨h1, h2⟩ ↦ ⟨max_le h1.1 h2.1.le, le_min h1.2 h2.2.le⟩)
    refine ⟨?_, hI_on (Ioo lo hi) hae ((intervalIntegral.integrableOn_deriv_of_nonneg hcont hd
      fun u _ ↦ hnn u).mono_set Set.Ioo_subset_Ioc_self)⟩
    have hhi : capArcLengthInner ϕu (arccos hi) ϕ = capArcLengthInner ϕu σa ϕ := by
      rcases min_cases (cos σa) (cos (ϕ - ϕu)) with ⟨hm, _⟩ | ⟨hm, hle⟩
      · rw [show hi = cos σa from hm, arccos_cos_0pi hσa (hab.trans hσb)]
      · rw [show hi = cos (ϕ - ϕu) from hm, capArcLengthInner_apply, capArcLengthInner_apply,
          cos_arccos (neg_one_le_cos _) (cos_le_one _), arcsin_of_le_neg_one
          (arcsin_arg_le_neg_one hsu hsϕ le_rfl), arcsin_of_le_neg_one (arcsin_arg_le_neg_one hsu
          hsϕ hle.le)]
    have hlo : capArcLengthInner ϕu (arccos lo) ϕ = capArcLengthInner ϕu σb ϕ := by
      rcases max_cases (cos σb) (cos (ϕ + ϕu)) with ⟨hm, _⟩ | ⟨hm, hle⟩
      · rw [show lo = cos σb from hm, arccos_cos_0pi (hσa.trans hab) hσb]
      · rw [show lo = cos (ϕ + ϕu) from hm, capArcLengthInner_apply, capArcLengthInner_apply,
          cos_arccos (neg_one_le_cos _) (cos_le_one _), arcsin_of_one_le (one_le_arcsin_arg hsu
          hsϕ le_rfl), arcsin_of_one_le (one_le_arcsin_arg hsu hsϕ hle.le)]
    rw [setIntegral_indicator measurableSet_Ioo, setIntegral_congr_set hae,
      ← intervalIntegral_eq_Ioo hlt.le,
      TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg hlt.le hcont hd
        (fun u _ ↦ hnn u), capArcLength_eq_capArcLengthInner hϕu ⟨hσa, hσb.trans' hab⟩ hϕ,
      capArcLength_eq_capArcLengthInner hϕu ⟨hσa.trans hab, hσb⟩ hϕ, hhi, hlo]; ring
  · push Not at hlt
    have hae_emp : (Icc (cos σb) (cos σa) ∩ Ioo (cos (ϕ + ϕu)) (cos (ϕ - ϕu)) : Set ℝ) =ᵐ[volume]
        (∅ : Set ℝ) := ae_eq_empty.mpr (measure_mono_null (fun u ⟨h1, h2⟩ ↦
      Set.mem_singleton_iff.mpr (le_antisymm ((le_min h1.2 h2.2.le).trans hlt)
        (max_le h1.1 h2.1.le))) Real.volume_singleton)
    refine ⟨?_, hI_on ∅ hae_emp integrableOn_empty⟩
    rw [setIntegral_indicator measurableSet_Ioo, setIntegral_congr_set hae_emp, setIntegral_empty]
    symm; rw [sub_eq_zero, capArcLength_eq_capArcLengthInner hϕu ⟨hσa.trans hab, hσb⟩ hϕ,
      capArcLength_eq_capArcLengthInner hϕu ⟨hσa, hσb.trans' hab⟩ hϕ, capArcLengthInner_apply,
      capArcLengthInner_apply]
    rcases eq_or_lt_of_le hu_le with heq | hlt_u
    · rw [heq]
    · rcases le_or_gt (cos σa) (cos (ϕ + ϕu)) with hc1 | hc1
      · rw [arcsin_of_one_le (one_le_arcsin_arg hsu hsϕ (hu_le.trans hc1)),
          arcsin_of_one_le (one_le_arcsin_arg hsu hsϕ hc1)]
      · have hc2 : cos (ϕ - ϕu) ≤ cos σb := by
          by_contra hgt; push Not at hgt; exact not_lt_of_ge hlt (max_lt (lt_min hlt_u hgt)
            (lt_min hc1 (by rw [cos_add, cos_sub]; nlinarith [mul_pos hsu hsϕ])))
        rw [arcsin_of_le_neg_one (arcsin_arg_le_neg_one hsu hsϕ hc2),
          arcsin_of_le_neg_one (arcsin_arg_le_neg_one hsu hsϕ (hc2.trans hu_le))]
private lemma capProbCosDeriv_arccos_eq {b ϕu u : ℝ} (hb₁ : b ≤ π / 2)
    (hϕu : ϕu ∈ Ioc 0 (π / 2)) (hu : u ∈ Icc (0 : ℝ) 1) :
    -capProbCosDeriv b ϕu (arccos u) = (1 / (2 * π)) * ∫ ϕ in Ioo 0 π, polarAnglePDF b ϕ *
      (Ioo (cos (ϕ + ϕu)) (cos (ϕ - ϕu))).indicator (fun v ↦ -capArcLengthCosDeriv ϕu v ϕ) u := by
  have hle : |ϕu - arccos u| ≤ ϕu + arccos u :=
    abs_le.mpr ⟨by linarith [hϕu.1, arccos_nonneg u], by linarith [hϕu.1, arccos_nonneg u]⟩
  rw [capProbCosDeriv_apply, cos_arccos (by linarith [hu.1]) hu.2, intervalIntegral_eq_Ioo hle,
    ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo,
    ← mul_neg, ← integral_neg]; congr 1; congr 1; funext ϕ
  by_cases hϕ : ϕ ∈ Ioo 0 π
  · have hiff := cos_bounds_iff_Ioo hϕu hu hϕ
    rw [Set.indicator_of_mem hϕ, Set.indicator_apply, Set.indicator_apply]
    by_cases hm : ϕ ∈ Ioo |ϕu - arccos u| (ϕu + arccos u)
    · rw [itel hm, itel (Set.mem_Ioo.mpr (hiff.mpr hm)), mul_neg]
    · rw [iter hm, iter (fun h ↦ hm (hiff.mp (Set.mem_Ioo.mp h))), mul_zero, neg_zero]
  · have h0 := pdf_eq_zero_off hb₁ hϕ; rw [Set.indicator_of_notMem hϕ, Set.indicator_apply]
    split_ifs <;> simp only [h0, zero_mul, neg_zero]
/-- Fubini-FTC identity for Lemma 1: `capProbCosDeriv b ϕu ∘ arccos` integrates to
`capProb b ϕu σb - capProb b ϕu σa`. -/
theorem capProb_sub_eq_integral_capProbCosDeriv {b ϕu σa σb : ℝ}
    (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Ioc 0 (π / 2)) (hσa : 0 ≤ σa) (hab : σa ≤ σb)
    (hσb : σb ≤ π / 2) :
    IntegrableOn (fun u ↦ capProbCosDeriv b ϕu (arccos u)) (Icc (cos σb) (cos σa)) ∧
      capProb b ϕu σb - capProb b ϕu σa =
        ∫ u in cos σb..cos σa, -capProbCosDeriv b ϕu (arccos u) := by
  have hu_le := cos_le_cos_Icc hσa hab (by linarith [hσb, pi_pos])
  have hu_sub : Icc (cos σb) (cos σa) ⊆ Icc 0 1 := fun u hu ↦
    ⟨(cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hσb⟩).trans hu.1, hu.2.trans (cos_le_one σa)⟩
  set μu := volume.restrict (Icc (cos σb) (cos σa)); set μϕ := volume.restrict (Ioo (0 : ℝ) π)
  set K : ℝ × ℝ → ℝ := fun p ↦ (1 / (2 * π)) * (polarAnglePDF b p.2 * (Ioo (cos (p.2 + ϕu))
    (cos (p.2 - ϕu))).indicator (fun v ↦ -capArcLengthCosDeriv ϕu v p.2) p.1)
  have hKm : Measurable K := by
    have heq : (fun p : ℝ × ℝ ↦ (Ioo (cos (p.2 + ϕu)) (cos (p.2 - ϕu))).indicator (fun v ↦
        -capArcLengthCosDeriv ϕu v p.2) p.1) = {p : ℝ × ℝ | cos (p.2 + ϕu) < p.1 ∧ p.1 <
        cos (p.2 - ϕu)}.indicator (fun p ↦ -capArcLengthCosDeriv ϕu p.1 p.2) :=
      funext fun p ↦ by simp [Set.indicator_apply, Set.mem_Ioo]
    exact measurable_const.mul (((measurable_polarAnglePDF b).comp measurable_snd).mul (heq ▸
      Measurable.indicator (by simp only [capArcLengthCosDeriv_def]; fun_prop) ((measurableSet_lt
        (by fun_prop) measurable_fst).inter (measurableSet_lt measurable_fst (by fun_prop)))))
  have hint_prod : Integrable K (μu.prod μϕ) := by
    rw [integrable_prod_iff' hKm.aestronglyMeasurable]
    refine ⟨(ae_restrict_mem measurableSet_Ioo).mono fun ϕ hϕ ↦
        ((integral_cosDeriv_eq_sub_capArcLength hϕu hϕ hσa hab hσb).2.const_mul
          (polarAnglePDF b ϕ)).const_mul (1 / (2 * π)),
      ((integrable_polarAnglePDF hb.1 hb.2).integrableOn).mono'
        hKm.norm.stronglyMeasurable.integral_prod_left.aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioo).mono fun ϕ hϕ ↦ ?_)⟩
    have hslice := integral_cosDeriv_eq_sub_capArcLength hϕu hϕ hσa hab hσb
    have hInd_nn : ∀ u, 0 ≤ (Ioo (cos (ϕ + ϕu)) (cos (ϕ - ϕu))).indicator
        (fun v ↦ -capArcLengthCosDeriv ϕu v ϕ) u :=
      Set.indicator_nonneg fun _ _ ↦ neg_capArcLengthCosDeriv_nonneg hϕu hϕ
    have hbd1 := capArcLength_bounds ⟨hϕu.1.le, hϕu.2⟩ ⟨hσa.trans hab, hσb⟩ hϕ
    have hbd2 := capArcLength_bounds ⟨hϕu.1.le, hϕu.2⟩ ⟨hσa, hσb.trans' hab⟩ hϕ
    have hsub_nn : 0 ≤ capArcLength ϕu σb ϕ - capArcLength ϕu σa ϕ :=
      hslice.1 ▸ integral_nonneg hInd_nn
    rw [norm_eq_abs, show ∫ u, ‖K (u, ϕ)‖ ∂μu = (1 / (2 * π)) *
          (polarAnglePDF b ϕ * (capArcLength ϕu σb ϕ - capArcLength ϕu σa ϕ)) by
        rw [show (fun u ↦ ‖K (u, ϕ)‖) = fun u ↦ K (u, ϕ) from funext fun u ↦ norm_of_nonneg
          (mul_nonneg (by positivity) (mul_nonneg (polarAnglePDF_nonneg hb.2 ϕ) (hInd_nn u)))]
        simp only [K, integral_const_mul, μu, hslice.1],
      abs_of_nonneg (mul_nonneg (by positivity) (mul_nonneg (polarAnglePDF_nonneg hb.2 ϕ)
        hsub_nn))]
    have hle1 : (1 / (2 * π)) * (capArcLength ϕu σb ϕ - capArcLength ϕu σa ϕ) ≤ 1 := by
      rw [one_div_mul_eq_div, div_le_one two_pi_pos]; linarith [hbd1.2, hbd2.1]
    have := polarAnglePDF_nonneg hb.2 ϕ; nlinarith
  have hu_eq : ∀ u ∈ Icc (cos σb) (cos σa),
      ∫ ϕ, K (u, ϕ) ∂μϕ = -capProbCosDeriv b ϕu (arccos u) := fun u hu ↦ by
    rw [capProbCosDeriv_arccos_eq hb.2 hϕu (hu_sub hu)]; simp only [K, μϕ, integral_const_mul]
  have hint_u : IntegrableOn (fun u ↦ -capProbCosDeriv b ϕu (arccos u)) (Icc (cos σb) (cos σa)) :=
    hint_prod.integral_prod_left.congr ((ae_restrict_mem measurableSet_Icc).mono hu_eq)
  refine ⟨hint_u.neg.congr_fun (fun u _ ↦ by rw [Pi.neg_apply, neg_neg]) measurableSet_Icc, ?_⟩
  have hfub := (integral_prod K hint_prod).symm.trans (integral_prod_symm K hint_prod)
  have hlhs : ∫ u, (∫ ϕ, K (u, ϕ) ∂μϕ) ∂μu = ∫ u in cos σb..cos σa, -capProbCosDeriv b ϕu
      (arccos u) := by
    rw [intervalIntegral.integral_of_le hu_le, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Icc hu_eq
  have hrhs : ∫ ϕ, (∫ u, K (u, ϕ) ∂μu) ∂μϕ = capProb b ϕu σb - capProb b ϕu σa := by
    rw [capProb_eq_integral_capArcLength hb.1 hb.2 hϕu.1.le hϕu.2 (hσa.trans hab) hσb,
      capProb_eq_integral_capArcLength hb.1 hb.2 hϕu.1.le hϕu.2 hσa (hab.trans hσb),
      intervalIntegral_eq_Ioo pi_pos.le, intervalIntegral_eq_Ioo pi_pos.le, ← mul_sub,
      ← integral_sub (integrableOn_pdf_mul_capArcLength hb.1 hb.2 ⟨hϕu.1.le, hϕu.2⟩
        ⟨hσa.trans hab, hσb⟩) (integrableOn_pdf_mul_capArcLength hb.1 hb.2 ⟨hϕu.1.le, hϕu.2⟩
        ⟨hσa, hab.trans hσb⟩), ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun ϕ hϕ ↦ by
      simp only [K, integral_const_mul, μu,
        (integral_cosDeriv_eq_sub_capArcLength hϕu hϕ hσa hab hσb).1]; ring
  linarith
private noncomputable def wLo (sb su cu u : ℝ) : ℝ := max (-sb) (u * cu - √(1 - u ^ 2) * su)
private noncomputable def wHi (sb su cu u : ℝ) : ℝ := min sb (u * cu + √(1 - u ^ 2) * su)
private noncomputable def wKer (sb su cu u w : ℝ) : ℝ :=
  1 / √((sb ^ 2 - w ^ 2) * ((1 - u ^ 2) * su ^ 2 - (w - u * cu) ^ 2))
private lemma w_sq_prod_eq {ϕu u ϕ : ℝ} : (u - cos (ϕ + ϕu)) * (cos (ϕ - ϕu) - u) =
    (1 - u ^ 2) * sin ϕu ^ 2 - (cos ϕ - u * cos ϕu) ^ 2 := by
  rw [cos_add, cos_sub]; have := sin_sq_add_cos_sq ϕu; have := sin_sq_add_cos_sq ϕ; nlinarith
private lemma capProbCosDeriv_w_eq {b ϕu u : ℝ} (hb : b ∈ Ioc 0 (π / 2))
    (hϕu : ϕu ∈ Ioc 0 (π / 2)) (hu : u ∈ Ioo (0 : ℝ) 1) :
    capProbCosDeriv b ϕu (arccos u) =
      if wLo (sin b) (sin ϕu) (cos ϕu) u < wHi (sin b) (sin ϕu) (cos ϕu) u then
        -(1 / π ^ 2) * ∫ w in wLo (sin b) (sin ϕu) (cos ϕu) u..wHi (sin b) (sin ϕu) (cos ϕu) u,
          wKer (sin b) (sin ϕu) (cos ϕu) u w else 0 := by
  have hpb := polIncl_bd hb.1 hb.2; let s := arccos u
  have hσ : s ∈ Ioo 0 (π / 2) := ⟨arccos_pos.mpr hu.2, arccos_lt_pi_div_two.mpr hu.1⟩
  have hcos := cos_arccos (by linarith [hu.1] : -1 ≤ u) hu.2.le; have hsin := sin_arccos u
  let lo := max (polarInclination b) |ϕu - s|; let hi := min (π - polarInclination b) (ϕu + s)
  let L := wLo (sin b) (sin ϕu) (cos ϕu) u; let R := wHi (sin b) (sin ϕu) (cos ϕu) u
  have hle : |ϕu - s| ≤ ϕu + s :=
    abs_le.mpr ⟨by linarith [hϕu.1, hσ.1], by linarith [hϕu.1, hσ.1]⟩
  have habs_bd : |ϕu - s| ∈ Icc 0 π :=
    ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [hϕu.1, hσ.2, pi_pos], by linarith [hϕu.2, hσ.1]⟩⟩
  have hhi_bd : ϕu + s ∈ Icc 0 π := ⟨by linarith [hϕu.1, hσ.1], by linarith [hϕu.2, hσ.2]⟩
  have hlo_bd : lo ∈ Icc 0 π := ⟨hpb.1.trans (le_max_left _ _),
    max_le (by linarith [hpb.2.1, pi_pos]) habs_bd.2⟩
  have hhi_bd' : hi ∈ Icc 0 π := ⟨le_min (by linarith [hpb.2.2.1, pi_pos]) hhi_bd.1,
    (min_le_left _ _).trans hpb.2.2.2⟩
  have hcos_pol : cos (polarInclination b) = sin b ∧ cos (π - polarInclination b) = -sin b := by
    rw [polarInclination_apply, cos_pi_sub, cos_pi_div_two_sub]; exact ⟨rfl, rfl⟩
  have hcos_lo : cos lo = R := by
    dsimp [lo, R, wHi]; rw [← hcos_pol.1, ← show cos |ϕu - s| = u * cos ϕu + √(1 - u ^ 2) *
      sin ϕu from by rw [cos_abs, cos_sub, hcos, hsin]; ring]
    exact strictAntiOn_cos.antitoneOn.map_max ⟨hpb.1, by linarith [hpb.2.1, pi_pos]⟩ habs_bd
  have hcos_hi : cos hi = L := by
    dsimp [hi, L, wLo]; rw [← hcos_pol.2, ← show cos (ϕu + s) = u * cos ϕu - √(1 - u ^ 2) *
      sin ϕu from by rw [cos_add, hcos, hsin]; ring]
    exact strictAntiOn_cos.antitoneOn.map_min ⟨by linarith [hpb.2.2.1, pi_pos], hpb.2.2.2⟩ hhi_bd
  have hiff_lt : L < R ↔ lo < hi := by
    rw [← hcos_hi, ← hcos_lo]; exact strictAntiOn_cos.lt_iff_gt hhi_bd' hlo_bd
  rw [capProbCosDeriv_apply, hcos]; change (1 / (2 * π)) * ∫ ϕ in |ϕu - s|..(ϕu + s),
    polarAnglePDF b ϕ * capArcLengthCosDeriv ϕu u ϕ = _
  split_ifs with hLR
  · have hlh := hiff_lt.mp hLR
    have hsub : Ioo lo hi ⊆ Ioo (polarInclination b) (π - polarInclination b) ∩
        Ioo |ϕu - s| (ϕu + s) := fun ϕ hϕ ↦ ⟨⟨(le_max_left _ _).trans_lt hϕ.1,
      hϕ.2.trans_le (min_le_left _ _)⟩, ⟨(le_max_right _ _).trans_lt hϕ.1,
      hϕ.2.trans_le (min_le_right _ _)⟩⟩
    let g : ℝ → ℝ := fun w ↦ (2 / π) * wKer (sin b) (sin ϕu) (cos ϕu) u w
    have hcongr : ∫ ϕ in lo..hi, polarAnglePDF b ϕ * capArcLengthCosDeriv ϕu u ϕ =
        ∫ ϕ in lo..hi, (g ∘ cos) ϕ * (-sin ϕ) :=
      intervalIntegral.integral_congr_Ioo_of_le hlh.le fun ϕ hϕ ↦ by
        have hpol := (hsub hϕ).1; have h0pi := mem_Ioo_0pi hb.2 hpol
        have hcos_mem := (cos_bounds_iff_Ioo hϕu ⟨hu.1.le, hu.2.le⟩ h0pi).mpr (hsub hϕ).2
        have hsq1 : 0 < sin b ^ 2 - cos ϕ ^ 2 := by
          have := sin_sq_sub_cos_sq_pos hb.1 hb.2 hpol
          linarith [sin_sq_add_cos_sq ϕ, sin_sq_add_cos_sq b]
        have hsq2 : 0 < (1 - u ^ 2) * sin ϕu ^ 2 - (cos ϕ - u * cos ϕu) ^ 2 := by
          rw [← w_sq_prod_eq]; exact mul_pos (sub_pos.mpr hcos_mem.1) (sub_pos.mpr hcos_mem.2)
        rw [polarAnglePDF_apply, itel hpol, capArcLengthCosDeriv_eq_sqrt hϕu h0pi hcos_mem,
          w_sq_prod_eq, show sin ϕ ^ 2 - cos b ^ 2 = sin b ^ 2 - cos ϕ ^ 2 by
            linarith [sin_sq_add_cos_sq ϕ, sin_sq_add_cos_sq b], Function.comp_apply]
        dsimp [g, wKer]; rw [sqrt_mul hsq1.le]
        field_simp [pi_pos.ne', (sqrt_pos.mpr hsq1).ne', (sqrt_pos.mpr hsq2).ne']
    rw [show ∫ ϕ in |ϕu - s|..(ϕu + s), polarAnglePDF b ϕ * capArcLengthCosDeriv ϕu u ϕ =
        ∫ ϕ in lo..hi, polarAnglePDF b ϕ * capArcLengthCosDeriv ϕu u ϕ by
      rw [intervalIntegral_eq_Ioo hle, intervalIntegral_eq_Ioo hlh.le, ← integral_indicator
        measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
      refine congrArg _ (funext fun ϕ ↦ ?_); rw [Set.indicator_apply, Set.indicator_apply]
      by_cases hm : ϕ ∈ Ioo lo hi
      · rw [itel (hsub hm).2, itel hm]
      · rw [iter hm]; split_ifs with h'
        · by_cases hp : ϕ ∈ Ioo (polarInclination b) (π - polarInclination b)
          · exact False.elim (hm ⟨max_lt hp.1 h'.1, lt_min hp.2 h'.2⟩)
          · rw [polarAnglePDF_apply, iter hp, zero_mul]
        · rfl, hcongr, intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
      continuous_cos.continuousOn (fun ϕ _ ↦ hasDerivAt_cos ϕ) (fun ϕ hϕ ↦ by
        rw [min_eq_left hlh.le, max_eq_right hlh.le] at hϕ; exact neg_nonpos.mpr
          (sin_nonneg_of_nonneg_of_le_pi (hlo_bd.1.trans hϕ.1.le) (hϕ.2.le.trans hhi_bd'.2)))
      (g := g), hcos_lo, hcos_hi, intervalIntegral.integral_symm]
    dsimp [g]; rw [intervalIntegral.integral_const_mul]; ring
  · rw [intervalIntegral_eq_zero_of_eq_zero_Ioo hle fun ϕ hϕ ↦ by
      have hnp : ϕ ∉ Ioo (polarInclination b) (π - polarInclination b) := fun hp ↦ by
        have := not_lt.mp (mt hiff_lt.mpr hLR)
        have := max_lt hp.1 hϕ.1; have := lt_min hp.2 hϕ.2; linarith
      rw [polarAnglePDF_apply, iter hnp, zero_mul], mul_zero]
private lemma wKer_dom_bound {sb B_sq A B L R ML MR t : ℝ} (hL_le : L < R)
    (hL_sb : -sb ≤ L) (hL_AB : A - B ≤ L) (hR_sb : R ≤ sb) (hR_AB : R ≤ A + B)
    (hB_sq : B_sq = B ^ 2) (hML : 0 < ML) (hMR : 0 < MR) (hgL : ML / 3 ≤ |-sb - (A - B)|)
    (hgR : MR / 3 ≤ |sb - (A + B)|) (ht : t ∈ Ioo (0 : ℝ) 1) :
    ‖(R - L) / √((sb ^ 2 - ((1 - t) * L + t * R) ^ 2) *
        (B_sq - (((1 - t) * L + t * R) - A) ^ 2))‖ ≤
      (3 / √(ML * MR)) * (t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ))) := by
  set Δ := R - L; have hΔ : 0 < Δ := sub_pos.mpr hL_le; set w := (1 - t) * L + t * R
  have hwL : w - L = t * Δ := by dsimp [w, Δ]; ring
  have hwR : R - w = (1 - t) * Δ := by dsimp [w, Δ]; ring
  have hprod : ∀ (c : ℝ) {s : ℝ} (x y : ℝ), 0 < s → s ≤ x → s ≤ y → c ≤ |x - y| → c * s ≤ x * y :=
    fun c s x y hs hx hy _ ↦ by
      rcases abs_cases (x - y) with ⟨_, _⟩ | ⟨_, _⟩ <;> nlinarith [hs.le.trans hx, hs.le.trans hy]
  have h_L := hprod (ML / 3) (sb + w) (w - (A - B)) (mul_pos ht.1 hΔ) (by linarith) (by linarith)
    (by rwa [show (sb + w) - (w - (A - B)) = -(-sb - (A - B)) by ring, abs_neg])
  have h_R := hprod (MR / 3) (sb - w) (A + B - w) (mul_pos (sub_pos.mpr ht.2) hΔ) (by linarith)
    (by linarith) (by rwa [show (sb - w) - (A + B - w) = sb - (A + B) by ring])
  have ht1 : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.mpr ht.2)
  have hrad : ((ML / 3) * (MR / 3) * Δ ^ 2) * (t * (1 - t)) ≤
      (sb ^ 2 - w ^ 2) * (B_sq - (w - A) ^ 2) := by
    rw [show (sb ^ 2 - w ^ 2) * (B_sq - (w - A) ^ 2) =
      ((sb + w) * (w - (A - B))) * ((sb - w) * (A + B - w)) by rw [hB_sq]; ring]
    exact (mul_le_mul h_L h_R (mul_nonneg (div_nonneg hMR.le (by norm_num))
      (mul_pos (sub_pos.mpr ht.2) hΔ).le) (mul_nonneg (by linarith [hwL, hL_sb, mul_pos ht.1 hΔ])
        (by linarith [hwL, hL_AB, mul_pos ht.1 hΔ]))).trans_eq' (by ring)
  have hsqrt : (√(ML * MR) / 3 * Δ) * √(t * (1 - t)) ≤
      √((sb ^ 2 - w ^ 2) * (B_sq - (w - A) ^ 2)) := by
    rw [← sqrt_sq (mul_nonneg (div_nonneg (sqrt_nonneg _) (by norm_num)) hΔ.le), ← sqrt_mul
      (sq_nonneg _), show (√(ML * MR) / 3 * Δ) ^ 2 * (t * (1 - t)) = ((ML / 3) * (MR / 3) * Δ ^ 2)
        * (t * (1 - t)) by rw [mul_pow, div_pow, sq_sqrt (mul_nonneg hML.le hMR.le)]; ring]
    exact sqrt_le_sqrt hrad
  have hinv : 1 / √(t * (1 - t)) = t ^ (-(1 / 2 : ℝ)) * (1 - t) ^ (-(1 / 2 : ℝ)) := by
    rw [← mul_rpow ht.1.le (sub_nonneg.mpr ht.2.le), rpow_neg ht1.le, ← sqrt_eq_rpow, one_div]
  have hc3 : 0 < √(ML * MR) / 3 * Δ * √(t * (1 - t)) := mul_pos (mul_pos (div_pos
    (sqrt_pos.mpr (mul_pos hML hMR)) (by norm_num)) hΔ) (sqrt_pos.mpr ht1)
  rw [norm_eq_abs, abs_of_nonneg (div_nonneg hΔ.le (sqrt_nonneg _)), ← hinv]
  exact (div_le_div_of_nonneg_left hΔ.le hc3 hsqrt).trans_eq (by field_simp [hΔ.ne'])
private lemma continuousAt_w_integral {sb su cu u₀ : ℝ} (hsb : 0 < sb) (hsu : 0 < su)
    (hu₀ : u₀ ∈ Ioo (0 : ℝ) 1) (h1 : u₀ * cu + √(1 - u₀ ^ 2) * su ≠ sb)
    (h2 : u₀ * cu - √(1 - u₀ ^ 2) * su ≠ -sb) (h3 : u₀ * cu - √(1 - u₀ ^ 2) * su ≠ sb)
    (h4 : u₀ * cu + √(1 - u₀ ^ 2) * su ≠ -sb) :
    ContinuousAt (fun u ↦ if wLo sb su cu u < wHi sb su cu u then
      -(1 / π ^ 2) * ∫ w in wLo sb su cu u..wHi sb su cu u, wKer sb su cu u w else 0) u₀ := by
  let A : ℝ → ℝ := fun u ↦ u * cu; let B : ℝ → ℝ := fun u ↦ √(1 - u ^ 2) * su
  let L := wLo sb su cu; let R := wHi sb su cu
  have hAc : ContinuousAt A u₀ := by dsimp [A]; fun_prop
  have hBc : ContinuousAt B u₀ := by dsimp [B]; fun_prop
  have hLc : ContinuousAt L u₀ := (continuousAt_const (y := -sb)).max (hAc.sub hBc)
  have hRc : ContinuousAt R u₀ := (continuousAt_const (y := sb)).min (hAc.add hBc)
  have hB0 : 0 < B u₀ := mul_pos (sqrt_pos.mpr (by nlinarith [hu₀.1, hu₀.2])) hsu
  have hLR_ne : L u₀ ≠ R u₀ := by
    dsimp [L, R, wLo, wHi]
    rcases max_cases (-sb) (u₀ * cu - √(1 - u₀ ^ 2) * su) with ⟨hL, _⟩ | ⟨hL, _⟩ <;>
      rcases min_cases sb (u₀ * cu + √(1 - u₀ ^ 2) * su) with ⟨hR, _⟩ | ⟨hR, _⟩ <;> rw [hL, hR]
    exacts [by linarith, h4.symm, h3, by dsimp [B] at hB0; linarith]
  rcases lt_or_gt_of_ne hLR_ne with hLR0 | hRL0
  · have h_ev_lt : ∀ᶠ u in 𝓝 u₀, L u < R u := hLc.eventually_lt hRc hLR0
    have h_ev_eq : ∀ᶠ u in 𝓝 u₀, (if L u < R u then -(1 / π ^ 2) * ∫ w in L u..R u,
        wKer sb su cu u w else 0) = -(1 / π ^ 2) * ∫ t in Ioo (0 : ℝ) 1,
          (R u - L u) * wKer sb su cu u ((1 - t) * L u + t * R u) := by
      filter_upwards [h_ev_lt] with u huLR; rw [itel huLR]
      have hsc := intervalIntegral.mul_integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
        (R u - L u) (L u) (f := wKer sb su cu u)
      rw [mul_one, mul_zero, zero_add, sub_add_cancel] at hsc
      rw [← hsc, ← intervalIntegral.integral_const_mul, intervalIntegral_eq_Ioo zero_le_one]
      exact congrArg _ (setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
        rw [show (R u - L u) * t + L u = (1 - t) * L u + t * R u by ring])
    rw [continuousAt_congr h_ev_eq]; refine ContinuousAt.const_mul ?_ _
    set ML := |-sb - (A u₀ - B u₀)|; set MR := |sb - (A u₀ + B u₀)|
    have hML : 0 < ML := abs_pos.mpr (sub_ne_zero.mpr h2.symm)
    have hMR : 0 < MR := abs_pos.mpr (sub_ne_zero.mpr h1.symm)
    have h_nb : ∀ᶠ u in 𝓝 u₀, u ∈ Ioo 0 1 ∧ L u < R u ∧
        |(A u - B u) - (A u₀ - B u₀)| < ML / 3 ∧ |(A u + B u) - (A u₀ + B u₀)| < MR / 3 :=
      (continuous_id.continuousAt.eventually (Ioo_mem_nhds hu₀.1 hu₀.2)).and (h_ev_lt.and
        ((((hAc.sub hBc).eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ML / 3))).mono
          fun _ h ↦ by simpa only [Real.dist_eq, Pi.sub_apply] using h).and
        (((hAc.add hBc).eventually (Metric.ball_mem_nhds _ (by positivity : 0 < MR / 3))).mono
          fun _ h ↦ by simpa only [Real.dist_eq, Pi.add_apply] using h)))
    refine continuousAt_of_dominated (h_nb.mono fun _ _ ↦ (Measurable.mul measurable_const
        (Measurable.div measurable_const (Measurable.sqrt (by fun_prop)))).aestronglyMeasurable)
      (h_nb.mono fun u ⟨hu_oo, huLR, _, _⟩ ↦ (ae_restrict_mem measurableSet_Ioo).mono
        fun t ht ↦ by
        have hgL : ML / 3 ≤ |-sb - (A u - B u)| := by
          have := abs_sub_abs_le_abs_sub (-sb - (A u₀ - B u₀)) (-sb - (A u - B u))
          rw [show (-sb - (A u₀ - B u₀)) - (-sb - (A u - B u)) =
            (A u - B u) - (A u₀ - B u₀) by ring] at this; linarith
        have hgR : MR / 3 ≤ |sb - (A u + B u)| := by
          have := abs_sub_abs_le_abs_sub (sb - (A u₀ + B u₀)) (sb - (A u + B u))
          rw [show (sb - (A u₀ + B u₀)) - (sb - (A u + B u)) =
            (A u + B u) - (A u₀ + B u₀) by ring] at this; linarith
        simpa only [wKer, mul_one_div] using wKer_dom_bound huLR (le_max_left _ _)
          (le_max_right _ _) (min_le_left _ _) (min_le_right _ _)
          (by rw [mul_pow, sq_sqrt (by nlinarith [hu_oo.1, hu_oo.2])]) hML hMR hgL hgR ht)
      (by have hi := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (a := 1 / 2) (b := 1 / 2)
            (by norm_num) (by norm_num) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
          rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num] at hi
          exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le
            zero_le_one).mp hi).const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    set w₀ := (1 - t) * L u₀ + t * R u₀; have hw_bd : L u₀ < w₀ ∧ w₀ < R u₀ := ⟨by
        linarith [mul_pos ht.1 (sub_pos.mpr hLR0),
          show w₀ - L u₀ = t * (R u₀ - L u₀) by dsimp [w₀]; ring],
      by linarith [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr hLR0),
        show R u₀ - w₀ = (1 - t) * (R u₀ - L u₀) by dsimp [w₀]; ring]⟩
    have hf1 : 0 < sb ^ 2 - w₀ ^ 2 := by
      have := (le_max_left _ _).trans_lt hw_bd.1; have := hw_bd.2.trans_le (min_le_left _ _)
      nlinarith
    have hf2 : 0 < (1 - u₀ ^ 2) * su ^ 2 - (w₀ - A u₀) ^ 2 := by
      have ha : A u₀ - B u₀ < w₀ := (le_max_right _ _).trans_lt hw_bd.1
      have hb' : w₀ < A u₀ + B u₀ := hw_bd.2.trans_le (min_le_right _ _)
      have hBsq : (1 - u₀ ^ 2) * su ^ 2 = B u₀ ^ 2 := by
        dsimp [B]; rw [mul_pow, sq_sqrt (by nlinarith [hu₀.1, hu₀.2])]
      rw [hBsq]; nlinarith [hB0]
    have hw_c : ContinuousAt (fun x ↦ (1 - t) * L x + t * R x) u₀ :=
      (continuousAt_const.mul hLc).add (continuousAt_const.mul hRc)
    have hrad_c : ContinuousAt (fun x ↦ (sb ^ 2 - ((1 - t) * L x + t * R x) ^ 2) * ((1 - x ^ 2) *
        su ^ 2 - (((1 - t) * L x + t * R x) - A x) ^ 2)) u₀ := (continuousAt_const.sub
      (hw_c.pow 2)).mul (((continuousAt_const.sub (continuousAt_id.pow 2)).mul continuousAt_const
        ).sub ((hw_c.sub hAc).pow 2))
    have hdiv : ContinuousAt (fun x ↦ (R x - L x) / √((sb ^ 2 - ((1 - t) * L x + t * R x) ^ 2) *
        ((1 - x ^ 2) * su ^ 2 - (((1 - t) * L x + t * R x) - A x) ^ 2))) u₀ :=
      (hRc.sub hLc).div hrad_c.sqrt (sqrt_pos.mpr (mul_pos hf1 hf2)).ne'
    simpa only [wKer, mul_one_div, A] using hdiv
  · exact (continuousAt_congr ((hRc.eventually_lt hLc hRL0).mono fun _ hu ↦
      iter (not_lt.mpr hu.le))).mpr continuousAt_const
private lemma continuousAt_capProbCosDeriv_arccos {b ϕu σ' : ℝ} (hb : b ∈ Ioc 0 (π / 2))
    (hϕu : ϕu ∈ Ioc 0 (π / 2)) (hσ' : σ' ∈ Ioo 0 (π / 2)) (hc1 : |ϕu - σ'| ≠ polarInclination b)
    (hc2 : ϕu + σ' ≠ polarInclination b) (hc3 : ϕu + σ' ≠ π - polarInclination b) :
    ContinuousAt (fun u ↦ capProbCosDeriv b ϕu (arccos u)) (cos σ') := by
  have hsu := sin_pos_Ioc hϕu; have hsb := sin_pos_Ioc hb; have hpb := polIncl_bd hb.1 hb.2
  set u' := cos σ'; have hu' := cos_mem_Ioo_01 hσ'
  have hs0 : √(1 - u' ^ 2) = sin σ' := by rw [← sin_arccos u', arccos_cos_0pi hσ'.1.le hσ'.2.le]
  have hcos_hi : cos (ϕu + σ') = u' * cos ϕu - √(1 - u' ^ 2) * sin ϕu := by
    rw [cos_add, hs0]; ring
  have hcos_lo : cos |ϕu - σ'| = u' * cos ϕu + √(1 - u' ^ 2) * sin ϕu := by
    rw [cos_abs, cos_sub, hs0]; ring
  have habs_bd : |ϕu - σ'| ∈ Icc 0 π :=
    ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [hϕu.1, hσ'.2, pi_pos], by linarith [hϕu.2, hσ'.1]⟩⟩
  have hhi_bd : ϕu + σ' ∈ Icc 0 π := ⟨by linarith [hϕu.1, hσ'.1], by linarith [hϕu.2, hσ'.2]⟩
  have hinj1 : ∀ {x : ℝ}, x ∈ Icc 0 π → cos x = sin b → x = polarInclination b := fun hx heq ↦
    strictAntiOn_cos.injOn hx ⟨hpb.1, by linarith [hpb.2.1, pi_pos]⟩
      (by rw [heq, polarInclination_apply, cos_pi_div_two_sub])
  have hinj2 : ∀ {x : ℝ}, x ∈ Icc 0 π → cos x = -sin b → x = π - polarInclination b :=
    fun hx heq ↦ strictAntiOn_cos.injOn hx ⟨by linarith [hpb.2.2.1, pi_pos], hpb.2.2.2⟩
      (by rw [heq, polarInclination_apply, cos_pi_sub, cos_pi_div_two_sub])
  have hne4 : u' * cos ϕu + √(1 - u' ^ 2) * sin ϕu ≠ -sin b := fun h ↦ by
    have h1 := hinj2 habs_bd (hcos_lo ▸ h); have h2 : |ϕu - σ'| < π / 2 :=
      abs_lt.mpr ⟨by linarith [hϕu.1, hσ'.2], by linarith [hϕu.2, hσ'.1]⟩
    linarith [hpb.2.2.1]
  rw [continuousAt_congr (show ∀ᶠ u in 𝓝 u', capProbCosDeriv b ϕu (arccos u) =
      if wLo (sin b) (sin ϕu) (cos ϕu) u < wHi (sin b) (sin ϕu) (cos ϕu) u then -(1 / π ^ 2) *
        ∫ w in wLo (sin b) (sin ϕu) (cos ϕu) u..wHi (sin b) (sin ϕu) (cos ϕu) u,
          wKer (sin b) (sin ϕu) (cos ϕu) u w else 0 by
    filter_upwards [Ioo_mem_nhds hu'.1 hu'.2] with u hu using capProbCosDeriv_w_eq hb hϕu hu)]
  exact continuousAt_w_integral hsb hsu hu' (fun h ↦ hc1 (hinj1 habs_bd (hcos_lo ▸ h)))
    (fun h ↦ hc3 (hinj2 hhi_bd (hcos_hi ▸ h))) (fun h ↦ hc2 (hinj1 hhi_bd (hcos_hi ▸ h))) hne4
/-- Pointwise Lemma 1 (`main.tex:388-403`): derivative of `u ↦ capProb b ϕu (arccos u)`. -/
theorem hasDerivAt_capProb_cos {b ϕu σ : ℝ}
    (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Ioc 0 (π / 2)) (hσ : σ ∈ Ioo 0 (π / 2))
    (hc1 : |ϕu - σ| ≠ polarInclination b) (hc2 : ϕu + σ ≠ polarInclination b)
    (hc3 : ϕu + σ ≠ π - polarInclination b) :
    HasDerivAt (fun u ↦ capProb b ϕu (arccos u)) (capProbCosDeriv b ϕu σ) (cos σ) := by
  set u₀ := cos σ; have h_arccos0 : arccos u₀ = σ := arccos_cos_0pi hσ.1.le hσ.2.le
  have hu₀ := cos_mem_Ioo_01 hσ; let g : ℝ → ℝ := fun u ↦ capProbCosDeriv b ϕu (arccos u)
  have hint_full : IntervalIntegrable g volume 0 u₀ := by
    have hf := (capProb_sub_eq_integral_capProbCosDeriv hb hϕu hσ.1.le hσ.2.le le_rfl).1
    rw [cos_pi_div_two] at hf
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hu₀.1.le).mpr hf
  have hc_nhds : ∀ᶠ u in 𝓝 u₀, ContinuousAt g u := by
    have ha := continuous_arccos.continuousAt (x := u₀)
    have h_open : ∀ᶠ u in 𝓝 u₀, u ∈ Ioo 0 1 ∧ |ϕu - arccos u| ≠ polarInclination b ∧
        ϕu + arccos u ≠ polarInclination b ∧ ϕu + arccos u ≠ π - polarInclination b :=
      (continuousAt_id.eventually (Ioo_mem_nhds hu₀.1 hu₀.2)).and <|
        ((continuousAt_const.sub ha).abs.eventually_ne
          (by change |ϕu - arccos u₀| ≠ _; rw [h_arccos0]; exact hc1)).and <|
          ((continuousAt_const.add ha).eventually_ne
            (by change ϕu + arccos u₀ ≠ _; rw [h_arccos0]; exact hc2)).and
            ((continuousAt_const.add ha).eventually_ne
              (by change ϕu + arccos u₀ ≠ _; rw [h_arccos0]; exact hc3))
    filter_upwards [h_open] with u ⟨hu_oo, hc1', hc2', hc3'⟩
    simpa only [g, cos_arccos (by linarith [hu_oo.1]) hu_oo.2.le] using
      continuousAt_capProbCosDeriv_arccos hb hϕu ⟨arccos_pos.mpr hu_oo.2,
        arccos_lt_pi_div_two.mpr hu_oo.1⟩ hc1' hc2' hc3'
  obtain ⟨r, hr0, hr⟩ := Metric.eventually_nhds_iff.mp hc_nhds
  have hftc := (intervalIntegral.integral_hasStrictDerivAt_right hint_full
    (ContinuousAt.stronglyMeasurableAtFilter Metric.isOpen_ball (fun u hu ↦ hr hu) u₀
      (Metric.mem_ball_self hr0)) (hr (Metric.mem_ball_self hr0))).hasDerivAt
  have hrel : (fun u ↦ ∫ x in (0 : ℝ)..u, g x) =ᶠ[𝓝 u₀]
      fun u ↦ capProb b ϕu (arccos u) - capProb b ϕu (π / 2) := by
    filter_upwards [Ioo_mem_nhds hu₀.1 hu₀.2] with u hu_oo
    have hs : arccos u ∈ Ioo 0 (π / 2) :=
      ⟨arccos_pos.mpr hu_oo.2, arccos_lt_pi_div_two.mpr hu_oo.1⟩
    have hf := (capProb_sub_eq_integral_capProbCosDeriv hb hϕu hs.1.le hs.2.le le_rfl).2
    rw [cos_pi_div_two, cos_arccos (by linarith [hu_oo.1]) hu_oo.2.le] at hf
    dsimp only [g]; rw [intervalIntegral.integral_neg] at hf; linarith
  exact (((hftc.congr_of_eventuallyEq hrel.symm).add_const (capProb b ϕu (π / 2))).congr_deriv
    (by dsimp [g]; rw [h_arccos0])).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by ring)
/-- Discrepancy 1 genuine-carrier counterexample for Theorem 2 (`main.tex:335-336`). -/
theorem capProb_ne_unedited_paper_formula :
    let b := 85 * π / 180; let ϕu := 10 * π / 180; let σ₁ := 20 * π / 180
    (0 < b ∧ b ≤ π / 2) ∧ (0 ≤ ϕu ∧ ϕu ≤ π / 2) ∧ (0 < σ₁ ∧ σ₁ ≤ π / 2) ∧ ((0 : ℝ) ∈ Icc 0 σ₁) ∧
      capProb b ϕu 0 ≠ polarAngleCDF b (max 0 (σ₁ - ϕu)) +
        (1 / (2 * π)) * ∫ ϕ in max 0 (σ₁ - ϕu)..(σ₁ + ϕu),
          polarAnglePDF b ϕ * capArcLengthInner ϕu 0 ϕ := by
  intro b ϕu σ₁; have hb : b ∈ Ioc 0 (π / 2) := ⟨by positivity, by dsimp [b]; linarith [pi_pos]⟩
  have hϕu : ϕu ∈ Ioc 0 (π / 2) := ⟨by positivity, by dsimp [ϕu]; linarith [pi_pos]⟩
  refine ⟨hb, ⟨hϕu.1.le, hϕu.2⟩, ⟨by positivity, by dsimp [σ₁]; linarith [pi_pos]⟩, ⟨le_rfl,
    by positivity⟩, ?_⟩
  rw [capProb_of_le_minCentralAngle hb.1 hb.2 hϕu.1.le hϕu.2
    (by rw [minCentralAngle_apply]; exact le_max_left _ _)]
  have hmax : max 0 (σ₁ - ϕu) = 10 * π / 180 := by
    dsimp [σ₁, ϕu]; rw [max_eq_right (by linarith [pi_pos])]; ring
  have hint0 : ∫ ϕ in max 0 (σ₁ - ϕu)..(σ₁ + ϕu), polarAnglePDF b ϕ * capArcLengthInner ϕu 0 ϕ
      = 0 := by
    rw [hmax, show σ₁ + ϕu = 30 * π / 180 by dsimp [σ₁, ϕu]; ring]
    refine intervalIntegral_eq_zero_of_eq_zero_Ioo (by linarith [pi_pos]) fun ϕ hϕ ↦ by
      have hsϕ := sin_pos_of_pos_of_lt_pi (x := ϕ) (by linarith [hϕ.1, pi_pos])
        (by linarith [hϕ.2, pi_pos])
      rw [capArcLengthInner_apply, arcsin_of_le_neg_one (arcsin_arg_le_neg_one (sin_pos_Ioc hϕu)
        hsϕ (by rw [cos_zero]; exact cos_le_one _))]; ring_nf
  have hcdf_pos : 0 < polarAngleCDF b (max 0 (σ₁ - ϕu)) := by
    have := isProbabilityMeasure_polarAngleMeasure hb.1 hb.2; have hsb := sin_pos_Ioc hb
    rw [polarAngleCDF_apply, cdf_eq_real, Measure.real_def,
      polarAngleMeasure_Iic_eq hb.1 hb.2 (max 0 (σ₁ - ϕu)), hmax]
    have hp : 10 * π / 180 ∈ Ioo (polarInclination b) (π - polarInclination b) := by
      rw [polarInclination_apply]; dsimp [b]; exact ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    have habs : |cos (10 * π / 180) / sin b| < 1 := by
      rw [abs_div, abs_of_pos hsb]; exact (div_lt_one hsb).mpr (abs_cos_lt_sin hb.1 hb.2 hp)
    have harc := (strictMonoOn_arcsin ⟨(abs_lt.mp habs).1.le, (abs_lt.mp habs).2.le⟩
      ⟨by norm_num, le_rfl⟩ (abs_lt.mp habs).2).trans_eq arcsin_one
    rw [iter (not_le.mpr hp.1), itel hp.2, ENNReal.toReal_ofReal (by
      rw [sub_nonneg, div_le_div_iff₀ pi_pos two_pos]; linarith), sub_pos,
      div_lt_div_iff₀ pi_pos two_pos]; linarith
  rw [hint0, mul_zero, add_zero]; exact hcdf_pos.ne
/-- Discrepancy 1 genuine-carrier counterexample for Lemma 1 (`main.tex:391-392`). -/
theorem capProbCosDeriv_ne_unedited_paper_formula :
    let b := 85 * π / 180; let ϕu := 10 * π / 180; let σ₁ := 20 * π / 180; let σ := 18 * π / 180
    (0 < b ∧ b ≤ π / 2) ∧ (0 ≤ ϕu ∧ ϕu ≤ π / 2) ∧ (0 < σ₁ ∧ σ₁ ≤ π / 2) ∧ (σ ∈ Ioo 0 σ₁) ∧
      capProbCosDeriv b ϕu σ ≠ (1 / (2 * π)) * ∫ ϕ in max 0 (σ₁ - ϕu)..(σ₁ + ϕu),
          polarAnglePDF b ϕ * capArcLengthCosDeriv ϕu (cos σ) ϕ := by
  intro b ϕu σ₁ σ; let p0 : ℝ := 8 * π / 180; let p1 : ℝ := 28 * π / 180
  have hb : b ∈ Ioc 0 (π / 2) := ⟨by positivity, by dsimp [b]; linarith [pi_pos]⟩
  have hϕu : ϕu ∈ Ioc 0 (π / 2) := ⟨by positivity, by dsimp [ϕu]; linarith [pi_pos]⟩
  have hσ₁ : σ₁ ∈ Ioc 0 (π / 2) := ⟨by positivity, by dsimp [σ₁]; linarith [pi_pos]⟩
  have hσ : σ ∈ Ioo 0 σ₁ := ⟨by positivity, by dsimp [σ, σ₁]; linarith [pi_pos]⟩
  refine ⟨⟨hb.1, hb.2⟩, ⟨hϕu.1.le, hϕu.2⟩, hσ₁, hσ, ?_⟩
  have hσ_sub : σ - ϕu = p0 := by dsimp [σ, ϕu, p0]; ring
  have hsum : ϕu + σ = p1 := by dsimp [ϕu, σ, p1]; ring
  have habs : |ϕu - σ| = p0 := by rw [abs_sub_comm, hσ_sub, abs_of_nonneg (by positivity)]
  have hbd : p0 ≤ 10 * π / 180 ∧ 10 * π / 180 ≤ p1 ∧ p1 ≤ 30 * π / 180 ∧ p1 ≤ π / 2 := by
    dsimp [p0, p1]; exact ⟨by linarith [pi_pos], by linarith [pi_pos], by linarith [pi_pos],
      by linarith [pi_pos]⟩
  have hle := hbd.1.trans hbd.2.1; have hsu := sin_pos_Ioc hϕu; have hu : cos σ ∈ Icc (0 : ℝ) 1 :=
    ⟨cos_nonneg_of_mem_Icc ⟨by linarith [hσ.1, pi_pos], hσ.2.le.trans hσ₁.2⟩, cos_le_one _⟩
  let g : ℝ → ℝ := fun ϕ ↦ polarAnglePDF b ϕ * capArcLengthCosDeriv ϕu (cos σ) ϕ
  have h_zero : ∀ ϕ ∈ Icc p1 (30 * π / 180), g ϕ = 0 := fun ϕ hϕ ↦ by
    have hsϕ := sin_pos_of_pos_of_lt_pi (x := ϕ) (by linarith [hϕ.1, hbd.2.1, pi_pos])
      (by linarith [hϕ.2, pi_pos])
    have hX := arcsin_arg_le_neg_one hsu hsϕ (cos_le_cos_Icc hσ.1.le (by linarith [hϕ.1, hsum])
      (by dsimp [ϕu]; linarith [hϕ.2, pi_pos]))
    have heq : cos ϕu / sin ϕu * (cos ϕ / sin ϕ) - cos σ * (sin ϕu)⁻¹ * (sin ϕ)⁻¹ =
        (sin ϕ)⁻¹ * (cos ϕu / sin ϕu * cos ϕ - cos σ * (sin ϕu)⁻¹) := by field_simp
    dsimp [g]; rw [capArcLengthCosDeriv_apply, sqrt_eq_zero_of_nonpos (by nlinarith [heq ▸ hX]),
      div_zero, mul_zero]
  have hpol_of : ∀ {ϕ}, ϕ ∈ Icc p0 p1 →
      ϕ ∈ Ioo (polarInclination b) (π - polarInclination b) := fun {ϕ} hϕ ↦ by
    rw [polarInclination_apply]; exact ⟨by dsimp [b, p0] at *; linarith [hϕ.1, pi_pos],
      by dsimp [b, p1] at *; linarith [hϕ.2, pi_pos]⟩
  have h0pi0 := mem_Ioo_0pi hb.2 (hpol_of ⟨le_rfl, hle⟩); have harcσ := arccos_cos_0pi hσ.1.le
    (hσ.2.le.trans hσ₁.2)
  let c : ℝ := 2 * sin p0 / π; have hc : 0 < c := div_pos (mul_pos two_pos
    (sin_pos_of_pos_of_lt_pi h0pi0.1 h0pi0.2)) pi_pos
  have cos_sub_ge : ∀ {x y : ℝ}, p0 ≤ x → x ≤ y → y ≤ π / 2 → c * (y - x) ≤ cos x - cos y :=
    fun {x y} hx _ hy ↦ by
      have hs := sin_mono_Icc h0pi0.1.le (by linarith : p0 ≤ (x + y) / 2) (by linarith)
      have hd := mul_le_sin (by linarith : (0 : ℝ) ≤ (y - x) / 2) (by linarith [h0pi0.1])
      exact ((mul_le_mul_of_nonneg_left (mul_le_mul hs hd (by positivity)
        ((sin_pos_of_pos_of_lt_pi h0pi0.1 h0pi0.2).le.trans hs)) zero_le_two).trans_eq'
        (by dsimp [c]; ring)).trans_eq
        (by rw [cos_sub_cos, show (x - y) / 2 = -((y - x) / 2) by ring, sin_neg]; ring)
  have hbase : IntervalIntegrable (fun ϕ ↦ |ϕ - p0| ^ (-(1 / 2 : ℝ)) * |ϕ - p1| ^ (-(1 / 2 : ℝ)))
      volume p0 p1 := TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow (by norm_num)
    (by norm_num)
  have hii : IntervalIntegrable g volume p0 p1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le
    hle).mpr <| ((intervalIntegrable_iff_integrableOn_Ioo_of_le hle).mp (hbase.const_mul
      (2 / (π * √(sin p0 ^ 2 - cos b ^ 2) * c)))).mono' ((measurable_polarAnglePDF b).mul
      (by simp only [capArcLengthCosDeriv_def]; fun_prop)).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioo).mono fun ϕ hϕ ↦ by
        have hpm := hpol_of ⟨hϕ.1.le, hϕ.2.le⟩; have h0pi := mem_Ioo_0pi hb.2 hpm
        have hcos := (cos_bounds_iff_Ioo hϕu hu h0pi).mpr (by rw [harcσ, habs, hsum]; exact hϕ)
        have hpdf : polarAnglePDF b ϕ ≤ 1 / (π * √(sin p0 ^ 2 - cos b ^ 2)) := by
          have hs := sin_mono_Icc h0pi0.1.le hϕ.1.le (hϕ.2.le.trans hbd.2.2.2)
          have hsp := sin_pos_of_pos_of_lt_pi h0pi0.1 h0pi0.2
          rw [polarAnglePDF_apply, itel hpm]; exact div_le_div₀ zero_le_one (sin_le_one ϕ)
            (mul_pos pi_pos (sqrt_pos.mpr (sin_sq_sub_cos_sq_pos hb.1 hb.2
              (hpol_of ⟨le_rfl, hle⟩)))) (mul_le_mul_of_nonneg_left (sqrt_le_sqrt
                (by nlinarith [hsp.le])) pi_pos.le)
        have hp01 : 0 < (ϕ - p0) * (p1 - ϕ) := mul_pos (sub_pos.mpr hϕ.1) (sub_pos.mpr hϕ.2)
        have hgap : c ^ 2 * ((ϕ - p0) * (p1 - ϕ)) ≤
            (cos σ - cos (ϕ + ϕu)) * (cos (ϕ - ϕu) - cos σ) := by
          rw [show (cos σ - cos (ϕ + ϕu)) * (cos (ϕ - ϕu) - cos σ) = (cos p0 - cos ϕ) *
              (cos ϕ - cos p1) by rw [w_sq_prod_eq, show 1 - cos σ ^ 2 = sin σ ^ 2 by
                linarith [sin_sq_add_cos_sq σ], ← hσ_sub, ← hsum, cos_sub, cos_add]; ring]
          exact (mul_le_mul (cos_sub_ge le_rfl hϕ.1.le (hϕ.2.le.trans hbd.2.2.2))
            (cos_sub_ge hϕ.1.le hϕ.2.le hbd.2.2.2) (mul_nonneg hc.le (sub_nonneg.mpr hϕ.2.le))
            (sub_nonneg.mpr (cos_le_cos_Icc h0pi0.1.le hϕ.1.le
              (by linarith [hϕ.2, hbd.2.2.2, pi_pos])))).trans_eq' (by ring)
        have h2div : 2 / √((cos σ - cos (ϕ + ϕu)) * (cos (ϕ - ϕu) - cos σ)) ≤
            (2 / c) * (|ϕ - p0| ^ (-(1 / 2 : ℝ)) * |ϕ - p1| ^ (-(1 / 2 : ℝ))) := by
          rw [abs_of_pos (sub_pos.mpr hϕ.1), abs_of_neg (sub_neg.mpr hϕ.2), neg_sub, ← mul_rpow
            (sub_pos.mpr hϕ.1).le (sub_pos.mpr hϕ.2).le, rpow_neg hp01.le, ← sqrt_eq_rpow]
          exact (div_le_div_of_nonneg_left (by norm_num) (mul_pos hc (sqrt_pos.mpr hp01)) (by
            rw [← sqrt_sq hc.le, ← sqrt_mul (sq_nonneg _)]; exact sqrt_le_sqrt hgap)).trans_eq
            (by field_simp [hc.ne', (sqrt_pos.mpr hp01).ne'])
        dsimp [g]; rw [abs_mul, abs_of_nonneg (polarAnglePDF_nonneg hb.2 ϕ),
          capArcLengthCosDeriv_eq_sqrt hϕu h0pi hcos, abs_div, abs_neg, abs_of_pos (by norm_num),
          abs_of_nonneg (sqrt_nonneg _)]
        exact (mul_le_mul hpdf h2div (by positivity) (by positivity)).trans_eq (by ring))
  have hii1 := hii.mono_set (uIcc_of_le hbd.1 ▸ uIcc_of_le hle ▸ Icc_subset_Icc le_rfl hbd.2.1)
  have hii2 := hii.mono_set (uIcc_of_le hbd.2.1 ▸ uIcc_of_le hle ▸ Icc_subset_Icc hbd.1 le_rfl)
  have hneg : ∫ ϕ in p0..(10 * π / 180), g ϕ < 0 := by
    rw [← neg_pos, ← intervalIntegral.integral_neg]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on hii1.neg (fun ϕ hϕ ↦ ?_)
      (by dsimp [p0]; linarith [pi_pos])
    have hpol := hpol_of ⟨hϕ.1.le, hϕ.2.le.trans hbd.2.1⟩; have h0pi := mem_Ioo_0pi hb.2 hpol
    have hcos := (cos_bounds_iff_Ioo hϕu hu h0pi).mpr (by rw [harcσ, habs, hsum]; exact ⟨hϕ.1,
      hϕ.2.trans_le hbd.2.1⟩); dsimp [g]; rw [capArcLengthCosDeriv_eq_sqrt hϕu h0pi hcos]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (pdf_pos_of_mem hb.1 hb.2 hpol)
      (div_neg_of_neg_of_pos (by norm_num) (sqrt_pos.mpr (mul_pos (sub_pos.mpr hcos.1)
        (sub_pos.mpr hcos.2)))))
  intro heq; have hii3 : IntervalIntegrable g volume p1 (30 * π / 180) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hbd.2.2.1).mpr ((integrableOn_zero
      (μ := volume)).congr_fun (fun ϕ hϕ ↦ (h_zero ϕ hϕ).symm) measurableSet_Icc)
  change capProbCosDeriv b ϕu σ = (1 / (2 * π)) * ∫ ϕ in max 0 (σ₁ - ϕu)..(σ₁ + ϕu), g ϕ at heq
  rw [capProbCosDeriv_apply, habs, hsum, show max 0 (σ₁ - ϕu) = 10 * π / 180 by
      dsimp [σ₁, ϕu]; rw [max_eq_right (by linarith [pi_pos])]; ring,
    show σ₁ + ϕu = 30 * π / 180 by dsimp [σ₁, ϕu]; ring,
    ← intervalIntegral.integral_add_adjacent_intervals hii1 hii2,
    ← intervalIntegral.integral_add_adjacent_intervals hii2 hii3,
    intervalIntegral_eq_zero_of_eq_zero_Ioo hbd.2.2.1 fun ϕ hϕ ↦ h_zero ϕ ⟨hϕ.1.le, hϕ.2.le⟩,
    add_zero, mul_add] at heq
  linarith [mul_neg_of_pos_of_neg (by positivity : (0 : ℝ) < 1 / (2 * π)) hneg]
end Papers.arxiv_2507_20255
