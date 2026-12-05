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

public import PaperLib.Probability.Cdf.QuantileConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Probability.Moments.Variance
import Papers.arxiv_2501_17722.MomentClasses

/-!
# L-Functionals and Integrated-Quantile Representations

$L$-functionals, cumulative weight integrals, generalized weight inverses, standard statistical
weights, smooth-weight difference identities, and integrated-quantile representations on `(a, b)`
and `[a, b]`.

## Main declarations

* `Papers.«arxiv-2501.17722».lFunctional`, `Papers.«arxiv-2501.17722».lFunctionalOn`,
  `Papers.«arxiv-2501.17722».weightIntegral`, `Papers.«arxiv-2501.17722».genInvWeightOn`,
  `Papers.«arxiv-2501.17722».normalScaleWeight`, `Papers.«arxiv-2501.17722».logisticLocWeight`,
  `Papers.«arxiv-2501.17722».giniMeanDiffWeight`, `Papers.«arxiv-2501.17722».tailGiniWeight`,
  `Papers.«arxiv-2501.17722».giniShortfallWeight`.
* `Papers.«arxiv-2501.17722».setIntegral_genInvCdf_sub_mul_eq_integral_weightIntegral_sub`,
  `Papers.«arxiv-2501.17722».lFunctional_sub_eq_integral_weightIntegral_sub`,
  `Papers.«arxiv-2501.17722».lFunctionalOn_eq_of_monotoneOn_Ioo`,
  `Papers.«arxiv-2501.17722».lFunctionalOn_eq_neg_setIntegral_Iio_add_Ioi`,
  `Papers.«arxiv-2501.17722».lFunctionalOn_sub_eq_neg_setIntegral_Iio_add_Ioi`,
  `Papers.«arxiv-2501.17722».lFunctional_sub_weight_eq_setIntegral_Ioi_sub`,
  `Papers.«arxiv-2501.17722».lFunctionalOn_normalScaleWeight_gaussianReal`,
  `Papers.«arxiv-2501.17722».fund_lemma_abc_open_interval_counterexample`.

## Source correspondence

Formalizes Nadezhda Gribkova, Mengqi Wang, and Ričardas Zitikis, *Fundamentals of non-parametric
statistical inference for integrated quantiles*, `arXiv:2501.17722v3` (Section 9, Appendices A.4,
A.6.4, A.6.5): `\label{sect-L-functional}`, `\label{example-loc}`, `\label{example-sca}`,
`\label{example-gmd}`, `\label{example-tg}`, `\label{example-gs}`, `\eqref{eq-kw}`,
`\label{proof-eq-kw}`, `\label{ex-concept}`, `\eqref{eq-L-integral}`, `\label{proof-L-integral}`,
`\label{fund-lemma-abc}`, `\eqref{fund-lemma-eq1abcabc}`, `\label{L-theorem}`.
-/

public section

namespace Papers.arxiv_2501_17722

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

/-! ### L-functionals, weight integrals, and standard examples -/

section DefinitionsAndExamples
/-- The $L$-functional $L_w(F) = \int_0^1 F^{-1}(u) w(u)\,\mathrm{d}u$ on `(0, 1)`. -/
noncomputable def lFunctional (w F : ℝ → ℝ) : ℝ := ∫ u in Set.Ioo 0 1, genInvCdf F u * w u
theorem lFunctional_def (w F : ℝ → ℝ) :
    lFunctional w F = ∫ u in Set.Ioo 0 1, genInvCdf F u * w u := (rfl)
/-- Localized $L$-functional $L_{w,a,b}(F) = \int_a^b F^{-1}(u) w(u)\,\mathrm{d}u$ on `(a, b)`. -/
noncomputable def lFunctionalOn (w : ℝ → ℝ) (a b : ℝ) (F : ℝ → ℝ) : ℝ :=
  ∫ u in Set.Ioo a b, genInvCdf F u * w u
theorem lFunctionalOn_def (w : ℝ → ℝ) (a b : ℝ) (F : ℝ → ℝ) :
    lFunctionalOn w a b F = ∫ u in Set.Ioo a b, genInvCdf F u * w u := (rfl)
/-- On `(0, 1)`, `lFunctionalOn w 0 1 F` coincides with `lFunctional w F`. -/
@[simp, grind =] theorem lFunctionalOn_zero_one (w F : ℝ → ℝ) :
    lFunctionalOn w 0 1 F = lFunctional w F := (rfl)
/-- Cumulative weight integral $K_w(t) = \int_0^t w(u)\,\mathrm{d}u$. -/
noncomputable def weightIntegral (w : ℝ → ℝ) (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, w u
theorem weightIntegral_def (w : ℝ → ℝ) (t : ℝ) :
    weightIntegral w t = ∫ u in (0 : ℝ)..t, w u := (rfl)
/-- Generalized left-continuous inverse of `w : ℝ → ℝ` on `[a, b]`. -/
noncomputable def genInvWeightOn (a b : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  sInf ({u : ℝ | u ∈ Set.Icc a b ∧ x ≤ w u} ∪ {b})
theorem genInvWeightOn_def (a b : ℝ) (w : ℝ → ℝ) :
    genInvWeightOn a b w = fun x ↦ sInf ({u : ℝ | u ∈ Set.Icc a b ∧ x ≤ w u} ∪ {b}) := (rfl)
@[simp, grind =] theorem genInvWeightOn_apply (a b : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    genInvWeightOn a b w x = sInf ({u : ℝ | u ∈ Set.Icc a b ∧ x ≤ w u} ∪ {b}) := (rfl)
/-- Standard normal scale weight $w(u) = \Phi^{-1}(u)$. -/
noncomputable def normalScaleWeight : ℝ → ℝ := stdNormalQuantile
theorem normalScaleWeight_def : normalScaleWeight = stdNormalQuantile := (rfl)
@[simp, grind =] theorem normalScaleWeight_apply (u : ℝ) :
    normalScaleWeight u = stdNormalQuantile u := (rfl)
/-- Logistic location weight $w(u) = 6 u (1 - u)$. -/
def logisticLocWeight (u : ℝ) : ℝ := 6 * u * (1 - u)
theorem logisticLocWeight_def : logisticLocWeight = fun u ↦ 6 * u * (1 - u) := (rfl)
@[simp, grind =] theorem logisticLocWeight_apply (u : ℝ) : logisticLocWeight u = 6 * u * (1 - u) :=
  (rfl)
/-- Gini Mean Difference weight $w(u) = 4 u - 2$. -/
def giniMeanDiffWeight (u : ℝ) : ℝ := 4 * u - 2
theorem giniMeanDiffWeight_def : giniMeanDiffWeight = fun u ↦ 4 * u - 2 := (rfl)
@[simp, grind =] theorem giniMeanDiffWeight_apply (u : ℝ) : giniMeanDiffWeight u = 4 * u - 2 :=
  (rfl)
/-- Tail Gini weight $w(u) = \frac{\mathbf{1}\{p \le u < 1\}}{(1-p)^2}(4u - 2(1+p))$. -/
noncomputable def tailGiniWeight (p u : ℝ) : ℝ :=
  (Set.Ico p 1).indicator (fun t ↦ (4 * t - 2 * (1 + p)) / (1 - p) ^ 2) u
theorem tailGiniWeight_def (p : ℝ) :
    tailGiniWeight p = (Set.Ico p 1).indicator (fun t ↦ (4 * t - 2 * (1 + p)) / (1 - p) ^ 2) :=
  (rfl)
@[simp, grind =] theorem tailGiniWeight_apply (p u : ℝ) : tailGiniWeight p u =
    (Set.Ico p 1).indicator (fun t ↦ (4 * t - 2 * (1 + p)) / (1 - p) ^ 2) u := (rfl)
/-- Gini Shortfall weight
$w(u) = \frac{\mathbf{1}\{p \le u < 1\}}{(1-p)^2}(1 - p + 4\lambda(u - (1+p)/2))$. -/
noncomputable def giniShortfallWeight (p lam u : ℝ) : ℝ :=
  (Set.Ico p 1).indicator (fun t ↦ (1 - p + 4 * lam * (t - (1 + p) / 2)) / (1 - p) ^ 2) u
theorem giniShortfallWeight_def (p lam : ℝ) : giniShortfallWeight p lam =
    (Set.Ico p 1).indicator (fun t ↦ (1 - p + 4 * lam * (t - (1 + p) / 2)) / (1 - p) ^ 2) := (rfl)
@[simp, grind =] theorem giniShortfallWeight_apply (p lam u : ℝ) : giniShortfallWeight p lam u =
    (Set.Ico p 1).indicator (fun t ↦ (1 - p + 4 * lam * (t - (1 + p) / 2)) / (1 - p) ^ 2) u := (rfl)
end DefinitionsAndExamples

/-! ### Smooth-weight $L$-functional difference formula -/

section SmoothWeightRepresentation

private lemma integrableOn_indicator_Ico_genInvCdf_mul {F G : ℝ → ℝ} (hF : IsCdf F) (hG : IsCdf G)
    {w : ℝ → ℝ} (hw : IntegrableOn w (Set.Ioo 0 1))
    (hFG : IntegrableOn (fun u ↦ |genInvCdf G u - genInvCdf F u| * |w u|) (Set.Ioo 0 1)) :
    Integrable (fun p : ℝ × ℝ ↦
        (if genInvCdf F p.2 ≤ p.1 then (1 : ℝ) else 0) * w p.2 -
          (if genInvCdf G p.2 ≤ p.1 then (1 : ℝ) else 0) * w p.2)
      (volume.prod (volume.restrict (Set.Ioo 0 1))) := by
  let μI : Measure ℝ := volume.restrict (Set.Ioo 0 1)
  let fw := hw.aestronglyMeasurable.mk w
  have hfw_m : Measurable fw := hw.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let g : ℝ × ℝ → ℝ := fun p ↦ (if genInvCdf F p.2 ≤ p.1 then (1 : ℝ) else 0) * fw p.2 -
    (if genInvCdf G p.2 ≤ p.1 then (1 : ℝ) else 0) * fw p.2
  have hg_meas : Measurable g :=
    ((Measurable.ite (measurableSet_le ((measurable_genInvCdf hF).comp measurable_snd)
      measurable_fst) measurable_const measurable_const).mul (hfw_m.comp measurable_snd)).sub
      ((Measurable.ite (measurableSet_le ((measurable_genInvCdf hG).comp measurable_snd)
        measurable_fst) measurable_const measurable_const).mul (hfw_m.comp measurable_snd))
  have hw_ae := hw.aestronglyMeasurable.ae_eq_mk
  have hae : (fun p : ℝ × ℝ ↦ (if genInvCdf F p.2 ≤ p.1 then (1 : ℝ) else 0) * w p.2 -
      (if genInvCdf G p.2 ≤ p.1 then (1 : ℝ) else 0) * w p.2) =ᵐ[volume.prod μI] g := by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := volume) (ν := μI)).ae hw_ae]
      with p hp; dsimp [g]; rw [hp]
  have h_slice (u : ℝ) : (fun x : ℝ ↦ ‖g (x, u)‖) =
      (Set.Ico (min (genInvCdf F u) (genInvCdf G u))
        (max (genInvCdf F u) (genInvCdf G u))).indicator (fun _ ↦ |fw u|) := by
    let S := Set.Ico (min (genInvCdf F u) (genInvCdf G u)) (max (genInvCdf F u) (genInvCdf G u))
    ext x; dsimp [g]; rw [Set.indicator_apply]
    by_cases h1 : genInvCdf F u ≤ x <;> by_cases h2 : genInvCdf G u ≤ x
    · simp [h1, h2, S, show x ∉ S from fun hx ↦ hx.2.not_ge (max_le h1 h2)]
    · simp [h1, h2, (min_le_left _ _).trans h1, lt_max_of_lt_right (not_le.mp h2)]
    · simp [h1, h2, (min_le_right _ _).trans h2, lt_max_of_lt_left (not_le.mp h1)]
    · simp [h1, h2, S, show x ∉ S from fun hx ↦ (min_le_iff.mp hx.1).elim h1 h2]
  refine ((integrable_prod_iff' hg_meas.aestronglyMeasurable).mpr ⟨?_, ?_⟩).congr hae.symm
  · filter_upwards with u
    exact ((integrableOn_const (C := |fw u|) (hs := measure_Ico_lt_top.ne)).integrable_indicator
      measurableSet_Ico).mono' (hg_meas.comp measurable_prodMk_right).aestronglyMeasurable
      (ae_of_all _ fun x ↦ (congr_fun (h_slice u) x).le)
  · refine Integrable.congr hFG ?_
    filter_upwards [hw_ae] with u h3
    rw [h_slice u, integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul,
      Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr min_le_max),
      max_sub_min_eq_abs, h3, abs_sub_comm]
private lemma weightIntegral_cdf_eq {F : ℝ → ℝ} (hF : IsCdf F) (w : ℝ → ℝ) (x : ℝ) :
    weightIntegral w (F x) =
      ∫ u in Set.Ioo 0 1, (if genInvCdf F u ≤ x then (1 : ℝ) else 0) * w u := by
  have hFx : F x ∈ Set.Icc (0 : ℝ) 1 := hF.mem_Icc x
  rw [weightIntegral_def, intervalIntegral.integral_of_le hFx.1, integral_Ioc_eq_integral_Ioo]
  have h_eq : Set.Ioo 0 (F x) = (Set.Ioo 0 1 ∩ Set.Iic (F x)) \ {F x} := by
    ext u; simp only [Set.mem_Ioo, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_Iic,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨h0, h1⟩ ↦ ⟨⟨⟨h0, h1.trans_le hFx.2⟩, h1.le⟩, h1.ne⟩,
      fun ⟨⟨⟨h0, _⟩, h1⟩, hne⟩ ↦ ⟨h0, lt_of_le_of_ne h1 hne⟩⟩
  rw [h_eq, setIntegral_congr_set (sdiff_ae_eq_self.mpr
    (measure_mono_null Set.inter_subset_right (measure_singleton (F x)))),
    ← setIntegral_indicator measurableSet_Iic]
  refine setIntegral_congr_ae measurableSet_Ioo (ae_of_all _ fun u hu ↦ ?_)
  rw [Set.indicator_apply]; by_cases hle : genInvCdf F u ≤ x
  · simp [(hF.genInvCdf_le_iff hu.1 hu.2).mp hle, hle]
  · simp [Set.mem_Iic, mt (hF.genInvCdf_le_iff hu.1 hu.2).mpr hle, hle]

/-- Fubini representation of `∫ u in Set.Ioo 0 1, (genInvCdf G u - genInvCdf F u) * w u` as
`∫ x, (weightIntegral w (F x) - weightIntegral w (G x))` when `w` and
`u ↦ |genInvCdf G u - genInvCdf F u| * |w u|` are integrable on `(0, 1)`. -/
theorem setIntegral_genInvCdf_sub_mul_eq_integral_weightIntegral_sub {F G : ℝ → ℝ}
    (hF : IsCdf F) (hG : IsCdf G) {w : ℝ → ℝ} (hw : IntegrableOn w (Set.Ioo 0 1))
    (hFG : IntegrableOn (fun u ↦ |genInvCdf G u - genInvCdf F u| * |w u|) (Set.Ioo 0 1)) :
    ∫ u in Set.Ioo 0 1, (genInvCdf G u - genInvCdf F u) * w u =
      ∫ x : ℝ, (weightIntegral w (F x) - weightIntegral w (G x)) := by
  have h_inner_x (x : ℝ) : weightIntegral w (F x) - weightIntegral w (G x) =
      ∫ u in Set.Ioo 0 1, ((if genInvCdf F u ≤ x then (1 : ℝ) else 0) * w u -
        (if genInvCdf G u ≤ x then (1 : ℝ) else 0) * w u) := by
    rw [weightIntegral_cdf_eq hF w x, weightIntegral_cdf_eq hG w x]
    have h_int (H : ℝ → ℝ) (hH : IsCdf H) :
        IntegrableOn (fun u ↦ (if genInvCdf H u ≤ x then (1 : ℝ) else 0) * w u) (Set.Ioo 0 1) := by
      refine Integrable.congr (hw.indicator (measurableSet_Iic (a := H x))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [Set.indicator_apply]; by_cases hle : genInvCdf H u ≤ x
      · simp [(hH.genInvCdf_le_iff hu.1 hu.2).mp hle, hle]
      · simp [Set.mem_Iic, mt (hH.genInvCdf_le_iff hu.1 hu.2).mpr hle, hle]
    exact (integral_sub (h_int F hF) (h_int G hG)).symm
  have h_ico (a b c : ℝ) (hab : a ≤ b) :
      ∫ x : ℝ, ((if a ≤ x then (1 : ℝ) else 0) * c - (if b ≤ x then (1 : ℝ) else 0) * c) =
        (b - a) * c := by
    rw [show (fun x : ℝ ↦ (if a ≤ x then (1 : ℝ) else 0) * c - (if b ≤ x then (1 : ℝ) else 0) * c) =
        (Set.Ico a b).indicator (fun _ ↦ c) by
          ext x; rw [Set.indicator_apply]; by_cases hax : a ≤ x <;> by_cases hbx : b ≤ x
          · simp [hax, hbx, show x ∉ Set.Ico a b from fun hx ↦ hx.2.not_ge hbx]
          · simp [hax, hbx, show x ∈ Set.Ico a b from ⟨hax, not_le.mp hbx⟩]
          · exact absurd (hab.trans hbx) hax
          · simp [hax, hbx, show x ∉ Set.Ico a b from fun hx ↦ hax hx.1],
      integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, Measure.real,
      Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  have h_inner_u : ∀ u ∈ Set.Ioo 0 1, (genInvCdf G u - genInvCdf F u) * w u =
      ∫ x : ℝ, ((if genInvCdf F u ≤ x then (1 : ℝ) else 0) * w u -
        (if genInvCdf G u ≤ x then (1 : ℝ) else 0) * w u) := fun u _ ↦ by
    rcases le_total (genInvCdf F u) (genInvCdf G u) with hab | hba
    · exact (h_ico _ _ _ hab).symm
    · rw [show (fun x : ℝ ↦ (if genInvCdf F u ≤ x then (1 : ℝ) else 0) * w u -
          (if genInvCdf G u ≤ x then (1 : ℝ) else 0) * w u) =
        fun x ↦ -((if genInvCdf G u ≤ x then (1 : ℝ) else 0) * w u -
          (if genInvCdf F u ≤ x then (1 : ℝ) else 0) * w u) by ext x; ring,
        integral_neg, h_ico _ _ _ hba]; ring
  exact (setIntegral_congr_fun measurableSet_Ioo h_inner_u).trans <|
    (integral_integral_swap (integrableOn_indicator_Ico_genInvCdf_mul hF hG hw hFG)).symm.trans <|
      integral_congr_ae (ae_of_all _ fun x ↦ (h_inner_x x).symm)

/-- Smooth-weight $L$-functional difference formula: when `w`, `u ↦ F⁻¹(u) w(u)`, and
`u ↦ G⁻¹(u) w(u)` are integrable on `(0, 1)`, `lFunctional w G - lFunctional w F =
∫ x, (weightIntegral w (F x) - weightIntegral w (G x))`. -/
theorem lFunctional_sub_eq_integral_weightIntegral_sub {F G : ℝ → ℝ} (hF : IsCdf F) (hG : IsCdf G)
    {w : ℝ → ℝ} (hw : IntegrableOn w (Set.Ioo 0 1))
    (hFw : IntegrableOn (fun u ↦ genInvCdf F u * w u) (Set.Ioo 0 1))
    (hGw : IntegrableOn (fun u ↦ genInvCdf G u * w u) (Set.Ioo 0 1)) :
    lFunctional w G - lFunctional w F =
      ∫ x : ℝ, (weightIntegral w (F x) - weightIntegral w (G x)) := by
  have hFG : IntegrableOn (fun u ↦ |genInvCdf G u - genInvCdf F u| * |w u|) (Set.Ioo 0 1) :=
    Integrable.congr (hGw.sub hFw).norm (ae_of_all _ fun u ↦ by
      change |(genInvCdf G u * w u - genInvCdf F u * w u)| = |genInvCdf G u - genInvCdf F u| * |w u|
      rw [← sub_mul, abs_mul])
  rw [lFunctional_def, lFunctional_def, ← integral_sub hGw hFw]
  simpa only [sub_mul] using
    setIntegral_genInvCdf_sub_mul_eq_integral_weightIntegral_sub hF hG hw hFG
end SmoothWeightRepresentation

/-! ### Integrated-quantile representation of monotone $L$-integrals -/

section MonotoneWeightRepresentation
/-- `genInvWeightOn a b w` is monotone non-decreasing on `ℝ` whenever `a ≤ b`. -/
theorem monotone_genInvWeightOn {a b : ℝ} (hab : a ≤ b) (w : ℝ → ℝ) :
    Monotone (genInvWeightOn a b w) := fun _ _ hxy ↦ by
  rw [genInvWeightOn_apply, genInvWeightOn_apply]
  exact csInf_le_csInf ⟨a, fun u hu ↦ hu.elim (·.1.1) (· ▸ hab)⟩ ⟨b, Set.mem_union_right _ rfl⟩
    fun u hu ↦ hu.elim (fun h ↦ Set.mem_union_left _ ⟨h.1, hxy.trans h.2⟩) (Set.mem_union_right _)
/-- `genInvWeightOn a b w x` lies in `Set.Icc a b` whenever `a ≤ b`. -/
theorem genInvWeightOn_mem_Icc {a b : ℝ} (hab : a ≤ b) (w : ℝ → ℝ) (x : ℝ) :
    genInvWeightOn a b w x ∈ Set.Icc a b := by
  rw [genInvWeightOn_apply]
  exact ⟨le_csInf ⟨b, Set.mem_union_right _ rfl⟩ fun u hu ↦ hu.elim (·.1.1) (· ▸ hab),
    csInf_le ⟨a, fun u hu ↦ hu.elim (·.1.1) (· ▸ hab)⟩ (Set.mem_union_right _ rfl)⟩

/-- If `w` is monotone on `Set.Icc a b` and right-continuous on `Set.Ico a b`, then for any
`u ∈ Set.Ioo a b` and `x : ℝ`, `genInvWeightOn a b w x ≤ u ↔ x ≤ w u`. -/
theorem genInvWeightOn_le_iff_of_Icc {a b : ℝ} {w : ℝ → ℝ} (hw_mono : MonotoneOn w (Set.Icc a b))
    (hw_rc : ∀ t ∈ Set.Ico a b, ContinuousWithinAt w (Set.Ici t) t) {u : ℝ} (hu : u ∈ Set.Ioo a b)
    (x : ℝ) : genInvWeightOn a b w x ≤ u ↔ x ≤ w u := by
  have hab : a ≤ b := (hu.1.trans hu.2).le
  rw [genInvWeightOn_apply]
  refine ⟨fun h_le ↦ ?_, fun hwu ↦ csInf_le ⟨a, fun v hv ↦ hv.elim (·.1.1) (· ▸ hab)⟩
    (Set.mem_union_left _ ⟨⟨hu.1.le, hu.2.le⟩, hwu⟩)⟩
  by_contra! hwx
  obtain ⟨t, ht_lt, htu, htb⟩ :=
    (((continuousWithinAt_Ioi_iff_Ici.mpr (hw_rc u ⟨hu.1.le, hu.2⟩)).eventually
      (gt_mem_nhds hwx)).and (Ioo_mem_nhdsGT hu.2)).exists
  exact (h_le.trans_lt htu).not_ge <|
    le_csInf ⟨b, Set.mem_union_right _ rfl⟩ fun v hv ↦ hv.elim (fun hv ↦ by
      by_contra! hvt
      exact ht_lt.not_ge (hv.2.trans (hw_mono hv.1 ⟨hu.1.le.trans htu.le, htb.le⟩ hvt.le)))
      (fun hvb ↦ (Set.mem_singleton_iff.mp hvb).symm ▸ htb.le)

/-- Left-endpoint Galois equivalence `a < genInvWeightOn a b w x ↔ w a < x` when `w` is monotone
on `Set.Icc a b` and right-continuous at `a`. -/
theorem lt_genInvWeightOn_iff_of_Icc {a b : ℝ} (hab : a < b) {w : ℝ → ℝ}
    (hw_mono : MonotoneOn w (Set.Icc a b)) (hw_rc_a : ContinuousWithinAt w (Set.Ici a) a)
    (x : ℝ) : a < genInvWeightOn a b w x ↔ w a < x := by
  rw [genInvWeightOn_apply]
  refine ⟨fun ha_lt ↦ ?_, fun hwa ↦ ?_⟩
  · by_contra! hxw
    exact ha_lt.not_ge (csInf_le ⟨a, fun v hv ↦ hv.elim (·.1.1) (· ▸ hab.le)⟩
      (Set.mem_union_left _ ⟨⟨le_rfl, hab.le⟩, hxw⟩))
  · obtain ⟨t, ht_lt, hta, htb⟩ :=
      (((continuousWithinAt_Ioi_iff_Ici.mpr hw_rc_a).eventually (gt_mem_nhds hwa)).and
        (Ioo_mem_nhdsGT hab)).exists
    exact hta.trans_le (le_csInf ⟨b, Set.mem_union_right _ rfl⟩ fun v hv ↦ hv.elim
      (fun hv ↦ by
        by_contra! hvt; exact ht_lt.not_ge (hv.2.trans (hw_mono hv.1 ⟨hta.le, htb.le⟩ hvt.le)))
      (fun hvb ↦ (Set.mem_singleton_iff.mp hvb).symm ▸ htb.le))

private lemma integrable_Fubini_part {a b : ℝ} {q w : ℝ → ℝ}
    (hq : AEMeasurable q (volume.restrict (Set.Ioo a b)))
    (hw_mono : MonotoneOn w (Set.Ioo a b))
    (hqw : IntegrableOn (fun u ↦ q u * w u) (Set.Ioo a b))
    {S : Set ℝ} {P : ℝ → ℝ → Prop} [∀ y x, Decidable (P y x)] {A : ℝ → Set ℝ}
    (hP_meas : ∀ {fw : ℝ → ℝ}, Measurable fw → MeasurableSet {p : ℝ × ℝ | P (fw p.2) p.1})
    (hA_meas : ∀ y : ℝ, MeasurableSet (A y))
    (hPA_iff : ∀ y x : ℝ, (P y x ↔ x ∈ A y) ∨ ¬(∃ z, P y z))
    (hA_fin : ∀ y : ℝ, volume (A y ∩ S) < ⊤)
    (hA_vol : ∀ y : ℝ, (∃ z, P y z) → (volume (A y ∩ S)).toReal = |y|)
    (sgn : ℝ) (hsgn : |sgn| = 1) :
    Integrable (fun p : ℝ × ℝ ↦
        if p.2 ∈ Set.Ioo a b ∧ P (w p.2) p.1 then sgn * q p.2 else 0)
      ((volume.restrict S).prod (volume.restrict (Set.Ioo a b))) := by
  let μX : Measure ℝ := volume.restrict S
  let μU : Measure ℝ := volume.restrict (Set.Ioo a b)
  let fq := hq.mk q
  have hq_ae : q =ᵐ[μU] fq := hq.ae_eq_mk
  have hw_ae_meas : AEMeasurable w μU :=
    aemeasurable_restrict_of_monotoneOn measurableSet_Ioo hw_mono
  let fw := hw_ae_meas.mk w
  have hw_ae : w =ᵐ[μU] fw := hw_ae_meas.ae_eq_mk
  let g : ℝ × ℝ → ℝ := fun p ↦ if P (fw p.2) p.1 then sgn * fq p.2 else 0
  have hg_meas : Measurable g :=
    Measurable.ite (hP_meas hw_ae_meas.measurable_mk)
      (measurable_const.mul (hq.measurable_mk.comp measurable_snd)) measurable_const
  have hae : (fun p : ℝ × ℝ ↦
      if p.2 ∈ Set.Ioo a b ∧ P (w p.2) p.1 then sgn * q p.2 else 0) =ᵐ[μX.prod μU] g := by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := μX) (ν := μU)).ae
      ((ae_restrict_mem measurableSet_Ioo).and (hq_ae.and hw_ae))] with p hp
    dsimp [g]; rw [hp.2.1, hp.2.2]; by_cases hP : P (fw p.2) p.1 <;> simp [hp.1, hP]
  refine Integrable.congr ((integrable_prod_iff' hg_meas.aestronglyMeasurable).mpr ⟨?_, ?_⟩)
    hae.symm
  · filter_upwards with u
    by_cases hu : ∃ z, P (fw u) z
    · have h_eq : (fun x : ℝ ↦ g (x, u)) = (A (fw u)).indicator (fun _ ↦ sgn * fq u) := by
        ext x; dsimp [g]; have hiff := (hPA_iff (fw u) x).resolve_right (not_not.mpr hu)
        by_cases hx : P (fw u) x
        · simp [hx, Set.indicator_of_mem (hiff.mp hx)]
        · simp [hx, Set.indicator_of_notMem (mt hiff.mpr hx)]
      have h_set : μX (A (fw u)) < ⊤ := by
        rw [Measure.restrict_apply (hA_meas (fw u))]; exact hA_fin (fw u)
      exact h_eq ▸ (integrableOn_const (C := sgn * fq u)
        (hs := h_set.ne)).integrable_indicator (hA_meas (fw u))
    · exact (show (fun x : ℝ ↦ g (x, u)) = 0 by
        ext x; dsimp [g]; simp [show ¬P (fw u) x from fun h ↦ hu ⟨x, h⟩]) ▸ integrable_zero _ _ _
  · have hqw' : Integrable (fun u ↦ ‖q u * w u‖) μU := Integrable.norm hqw
    refine hqw'.mono' hg_meas.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable ?_
    filter_upwards [hq_ae, hw_ae] with u hqu hwu
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    by_cases hu : ∃ z, P (fw u) z
    · have h_eq : (fun x : ℝ ↦ ‖g (x, u)‖) = (A (fw u)).indicator (fun _ ↦ |fq u|) := by
        ext x; dsimp [g]; have hiff := (hPA_iff (fw u) x).resolve_right (not_not.mpr hu)
        by_cases hx : P (fw u) x
        · simp [hx, Set.indicator_of_mem (hiff.mp hx), abs_mul, hsgn]
        · simp [hx, Set.indicator_of_notMem (mt hiff.mpr hx)]
      rw [h_eq, integral_indicator (hA_meas (fw u)), setIntegral_const, smul_eq_mul,
        Measure.real, Measure.restrict_apply (hA_meas (fw u)), hA_vol (fw u) hu, mul_comm,
        ← abs_mul, ← hqu, ← hwu, Real.norm_eq_abs]
    · rw [show (fun x : ℝ ↦ ‖g (x, u)‖) = fun _ ↦ 0 by
        ext x; dsimp [g]; simp [show ¬P (fw u) x from fun h ↦ hu ⟨x, h⟩], integral_zero]
      exact norm_nonneg _

private lemma integrable_Fubini_neg_part {a b : ℝ} {q w : ℝ → ℝ}
    (hq : AEMeasurable q (volume.restrict (Set.Ioo a b)))
    (hw_mono : MonotoneOn w (Set.Ioo a b))
    (hqw : IntegrableOn (fun u ↦ q u * w u) (Set.Ioo a b)) :
    Integrable (fun p : ℝ × ℝ ↦
        if p.2 ∈ Set.Ioo a b ∧ w p.2 < 0 ∧ w p.2 < p.1 then -q p.2 else 0)
      ((volume.restrict (Set.Iio (0 : ℝ))).prod (volume.restrict (Set.Ioo a b))) := by
  simpa only [neg_one_mul] using integrable_Fubini_part hq hw_mono hqw
    (S := Set.Iio (0 : ℝ)) (P := fun y x ↦ y < 0 ∧ y < x) (A := fun y ↦ Set.Ioi y)
    (fun hfw ↦ (measurableSet_lt (hfw.comp measurable_snd) measurable_const).inter
      (measurableSet_lt (hfw.comp measurable_snd) measurable_fst)) (fun _ ↦ measurableSet_Ioi)
    (fun y _ ↦ (lt_or_ge y 0).imp (fun hy ↦ ⟨And.right, (⟨hy, ·⟩)⟩) fun hy ⟨_, h⟩ ↦ hy.not_gt h.1)
    (fun y ↦ by rw [Set.Ioi_inter_Iio]; exact measure_Ioo_lt_top)
    (fun y ⟨_, hy, _⟩ ↦ by
      rw [Set.Ioi_inter_Iio, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hy.le),
        zero_sub, abs_of_neg hy]) (-1) (by simp)

private lemma integrable_Fubini_nonneg_part {a b : ℝ} {q w : ℝ → ℝ}
    (hq : AEMeasurable q (volume.restrict (Set.Ioo a b)))
    (hw_mono : MonotoneOn w (Set.Ioo a b))
    (hqw : IntegrableOn (fun u ↦ q u * w u) (Set.Ioo a b)) :
    Integrable (fun p : ℝ × ℝ ↦
        if p.2 ∈ Set.Ioo a b ∧ 0 ≤ w p.2 ∧ p.1 ≤ w p.2 then q p.2 else 0)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioo a b))) := by
  simpa only [one_mul] using integrable_Fubini_part hq hw_mono hqw
    (S := Set.Ioi (0 : ℝ)) (P := fun y x ↦ 0 ≤ y ∧ x ≤ y) (A := fun y ↦ Set.Iic y)
    (fun hfw ↦ (measurableSet_le measurable_const (hfw.comp measurable_snd)).inter
      (measurableSet_le measurable_fst (hfw.comp measurable_snd))) (fun _ ↦ measurableSet_Iic)
    (fun y _ ↦ (le_or_gt 0 y).imp (fun hy ↦ ⟨And.right, (⟨hy, ·⟩)⟩) fun hy ⟨_, h⟩ ↦ hy.not_ge h.1)
    (fun y ↦ by rw [Set.inter_comm, Set.Ioi_inter_Iic]; exact measure_Ioc_lt_top)
    (fun y ⟨_, hy, _⟩ ↦ by
      rw [Set.inter_comm, Set.Ioi_inter_Iic, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hy), sub_zero, abs_of_nonneg hy]) 1 (by simp)

private lemma setIntegral_mul_split_neg_nonneg {a b : ℝ} {q w : ℝ → ℝ}
    (hw_mono : MonotoneOn w (Set.Ioo a b))
    (hqw : IntegrableOn (fun u ↦ q u * w u) (Set.Ioo a b)) :
    (∫ u in Set.Ioo a b, q u * w u) =
      (∫ u in Set.Ioo a b, if w u < 0 then q u * w u else 0) +
        (∫ u in Set.Ioo a b, if 0 ≤ w u then q u * w u else 0) := by
  have hs_meas : NullMeasurableSet {u : ℝ | w u < 0} (volume.restrict (Set.Ioo a b)) :=
    (aemeasurable_restrict_of_monotoneOn measurableSet_Ioo hw_mono).nullMeasurable
      measurableSet_Iio
  have h1 : IntegrableOn (fun u ↦ if w u < 0 then q u * w u else 0) (Set.Ioo a b) := by
    rw [show (fun u ↦ if w u < 0 then q u * w u else 0) =
      {u : ℝ | w u < 0}.indicator (fun u ↦ q u * w u) by ext u; simp [Set.indicator_apply]]
    exact Integrable.indicator₀ hqw hs_meas
  have h2 : IntegrableOn (fun u ↦ if 0 ≤ w u then q u * w u else 0) (Set.Ioo a b) := by
    rw [show (fun u ↦ if 0 ≤ w u then q u * w u else 0) =
      {u : ℝ | w u < 0}ᶜ.indicator (fun u ↦ q u * w u) by ext u; simp [Set.indicator_apply]]
    exact Integrable.indicator₀ hqw hs_meas.compl
  rw [← integral_add h1 h2]
  refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
  by_cases hu : w u < 0
  · simp [hu, hu.not_ge]
  · simp [hu, not_lt.mp hu]

private lemma wInv_Ioo_lt_iff {a b : ℝ} (hab : a < b) {w : ℝ → ℝ}
    (hw_mono : MonotoneOn w (Set.Ioo a b))
    (hw_rc : ∀ t ∈ Set.Ioo a b, ContinuousWithinAt w (Set.Ici t) t)
    {u : ℝ} (hu : u ∈ Set.Ioo a b) (x : ℝ) :
    u < sInf ({v : ℝ | v ∈ Set.Ioo a b ∧ x ≤ w v} ∪ {b}) ↔ w u < x := by
  rw [← not_le, ← not_le]; refine not_congr ⟨fun hle ↦ ?_, fun hwu ↦
    csInf_le ⟨a, fun v hv ↦ hv.elim (·.1.1.le) (· ▸ hab.le)⟩ (Set.mem_union_left _ ⟨hu, hwu⟩)⟩
  by_contra! hwx
  obtain ⟨t, ht_lt, htu, htb⟩ :=
    (((continuousWithinAt_Ioi_iff_Ici.mpr (hw_rc u hu)).eventually (gt_mem_nhds hwx)).and
      (Ioo_mem_nhdsGT hu.2)).exists
  exact (hle.trans_lt htu).not_ge <| le_csInf ⟨b, Set.mem_union_right _ rfl⟩ fun v hv ↦ hv.elim
    (fun hv ↦ by
      by_contra! hvt; exact ht_lt.not_ge (hv.2.trans (hw_mono hv.1 ⟨hu.1.trans htu, htb⟩ hvt.le)))
    (fun hvb ↦ (Set.mem_singleton_iff.mp hvb).symm ▸ htb.le)

private lemma ioo_max_ae_eq (a b c : ℝ) :
    Set.Ioo (max a c) b =ᵐ[volume] {u : ℝ | u ∈ Set.Ioo a b ∧ c ≤ u} := by
  have heq : Set.Ioo (max a c) b = {u : ℝ | u ∈ Set.Ioo a b ∧ c ≤ u} \ {c} := by
    ext u; simp only [Set.mem_Ioo, max_lt_iff, Set.mem_sdiff, Set.mem_singleton_iff,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨hau, hcu⟩, hub⟩ ↦ ⟨⟨⟨hau, hub⟩, hcu.le⟩, hcu.ne'⟩,
      fun ⟨⟨⟨hau, hub⟩, hcu⟩, hne⟩ ↦ ⟨⟨hau, lt_of_le_of_ne hcu (Ne.symm hne)⟩, hub⟩⟩
  rw [heq]
  exact sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right (measure_singleton c))

private lemma setIntegral_Ioo_neg_part_eq {a b : ℝ} (hab : a < b) {q w : ℝ → ℝ}
    (hw_mono : MonotoneOn w (Set.Ioo a b))
    (hw_rc : ∀ t ∈ Set.Ioo a b, ContinuousWithinAt w (Set.Ici t) t) {x : ℝ} (hx : x < 0) :
    (∫ u in Set.Ioo a b, if u ∈ Set.Ioo a b ∧ w u < 0 ∧ w u < x then -q u else 0) =
      -(∫ u in Set.Ioo a (min b (sInf ({v : ℝ | v ∈ Set.Ioo a b ∧ x ≤ w v} ∪ {b}))), q u) := by
  let wInv := fun y : ℝ ↦ sInf ({v : ℝ | v ∈ Set.Ioo a b ∧ y ≤ w v} ∪ {b})
  have h_set_eq : Set.Ioo a (min b (wInv x)) =
      {u : ℝ | u ∈ Set.Ioo a b ∧ w u < 0 ∧ w u < x} := by
    ext u; simp only [Set.mem_Ioo, lt_min_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hua, hub, huw⟩ ↦
      let hwx := (wInv_Ioo_lt_iff hab hw_mono hw_rc ⟨hua, hub⟩ x).mp huw
      ⟨⟨hua, hub⟩, hwx.trans hx, hwx⟩,
      fun ⟨hu, _, hwx⟩ ↦ ⟨hu.1, hu.2, (wInv_Ioo_lt_iff hab hw_mono hw_rc hu x).mpr hwx⟩⟩
  have h_ind : (fun u : ℝ ↦ if u ∈ Set.Ioo a b ∧ w u < 0 ∧ w u < x then -q u else 0) =
      (Set.Ioo a (min b (wInv x))).indicator (fun u ↦ -q u) := by
    ext u; by_cases hmem : u ∈ Set.Ioo a b ∧ w u < 0 ∧ w u < x
    · rw [ite_eq_left hmem, Set.indicator_of_mem (h_set_eq ▸ hmem)]
    · rw [ite_eq_right hmem, Set.indicator_of_notMem (h_set_eq ▸ hmem)]
  rw [h_ind, setIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo_right (min_le_left _ _)), integral_neg]

private lemma setIntegral_Ioo_nonneg_part_eq {a b : ℝ} (hab : a < b) {q w : ℝ → ℝ}
    (hw_mono : MonotoneOn w (Set.Ioo a b))
    (hw_rc : ∀ t ∈ Set.Ioo a b, ContinuousWithinAt w (Set.Ici t) t) {x : ℝ} (hx : 0 < x) :
    (∫ u in Set.Ioo a b, if u ∈ Set.Ioo a b ∧ 0 ≤ w u ∧ x ≤ w u then q u else 0) =
      ∫ u in Set.Ioo (max a (sInf ({v : ℝ | v ∈ Set.Ioo a b ∧ x ≤ w v} ∪ {b}))) b, q u := by
  let wInv := fun y : ℝ ↦ sInf ({v : ℝ | v ∈ Set.Ioo a b ∧ y ≤ w v} ∪ {b})
  have h_set_eq : {u : ℝ | u ∈ Set.Ioo a b ∧ wInv x ≤ u} =
      {u : ℝ | u ∈ Set.Ioo a b ∧ 0 ≤ w u ∧ x ≤ w u} := by
    ext u; simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨hu, hle⟩ ↦ ?_, fun ⟨hu, _, hxu⟩ ↦ ⟨hu, ?_⟩⟩
    · have hxu : x ≤ w u := not_lt.mp ((wInv_Ioo_lt_iff hab hw_mono hw_rc hu x).not.mp hle.not_gt)
      exact ⟨hu, hx.le.trans hxu, hxu⟩
    · exact not_lt.mp ((wInv_Ioo_lt_iff hab hw_mono hw_rc hu x).not.mpr hxu.not_gt)
  have h_ae : Set.Ioo (max a (wInv x)) b =ᵐ[volume]
      {u : ℝ | u ∈ Set.Ioo a b ∧ 0 ≤ w u ∧ x ≤ w u} := h_set_eq ▸ ioo_max_ae_eq a b (wInv x)
  have h_ind_ae : (fun u : ℝ ↦ if u ∈ Set.Ioo a b ∧ 0 ≤ w u ∧ x ≤ w u then q u else 0) =ᵐ[
      volume.restrict (Set.Ioo a b)] (Set.Ioo (max a (wInv x)) b).indicator q := by
    rw [show (fun u : ℝ ↦ if u ∈ Set.Ioo a b ∧ 0 ≤ w u ∧ x ≤ w u then q u else 0) =
      {u | u ∈ Set.Ioo a b ∧ 0 ≤ w u ∧ x ≤ w u}.indicator q by ext u; simp [Set.indicator_apply]]
    exact ae_restrict_of_ae (indicator_ae_eq_of_ae_eq_set h_ae).symm
  rw [integral_congr_ae h_ind_ae, setIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo_left (le_max_left _ _))]
private lemma setIntegral_mul_eq_of_monotoneOn_Ioo {a b : ℝ} (hab : a < b) {q w : ℝ → ℝ}
    (hq : AEMeasurable q (volume.restrict (Set.Ioo a b)))
    (hw_mono : MonotoneOn w (Set.Ioo a b))
    (hw_rc : ∀ t ∈ Set.Ioo a b, ContinuousWithinAt w (Set.Ici t) t)
    (hqw : IntegrableOn (fun u ↦ q u * w u) (Set.Ioo a b)) :
    (∫ u in Set.Ioo a b, q u * w u) =
      -(∫ x in Set.Iio (0 : ℝ),
          ∫ u in Set.Ioo a (min b (sInf ({v : ℝ | v ∈ Set.Ioo a b ∧ x ≤ w v} ∪ {b}))), q u) +
        ∫ x in Set.Ioi (0 : ℝ),
          ∫ u in Set.Ioo (max a (sInf ({v : ℝ | v ∈ Set.Ioo a b ∧ x ≤ w v} ∪ {b}))) b, q u := by
  let wInv : ℝ → ℝ := fun x ↦ sInf ({v : ℝ | v ∈ Set.Ioo a b ∧ x ≤ w v} ∪ {b})
  have h_neg : (∫ u in Set.Ioo a b, if w u < 0 then q u * w u else 0) =
      -(∫ x in Set.Iio (0 : ℝ), ∫ u in Set.Ioo a (min b (wInv x)), q u) := by
    have h_lhs : (∫ u in Set.Ioo a b, if w u < 0 then q u * w u else 0) =
        ∫ u in Set.Ioo a b, ∫ x in Set.Iio (0 : ℝ),
          if u ∈ Set.Ioo a b ∧ w u < 0 ∧ w u < x then -q u else 0 :=
      setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
        by_cases hwu : w u < 0
        · simp only [hwu, ↓reduceIte, hu, true_and]
          rw [show (fun x : ℝ ↦ if w u < x then -q u else 0) =
              (Set.Ioi (w u)).indicator (fun _ ↦ -q u) by ext x; simp [Set.indicator_apply],
            integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, Measure.real,
            Measure.restrict_apply measurableSet_Ioi,
            show Set.Ioi (w u) ∩ Set.Iio (0 : ℝ) = Set.Ioo (w u) 0 from rfl,
            Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hwu.le), zero_sub]; ring
        · simp [hwu]
    rw [h_lhs, ← integral_integral_swap (integrable_Fubini_neg_part hq hw_mono hqw), ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Iio fun _ hx ↦
      setIntegral_Ioo_neg_part_eq hab hw_mono hw_rc hx
  have h_pos : (∫ u in Set.Ioo a b, if 0 ≤ w u then q u * w u else 0) =
      ∫ x in Set.Ioi (0 : ℝ), ∫ u in Set.Ioo (max a (wInv x)) b, q u := by
    have h_lhs : (∫ u in Set.Ioo a b, if 0 ≤ w u then q u * w u else 0) =
        ∫ u in Set.Ioo a b, ∫ x in Set.Ioi (0 : ℝ),
          if u ∈ Set.Ioo a b ∧ 0 ≤ w u ∧ x ≤ w u then q u else 0 :=
      setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
        by_cases hwu : 0 ≤ w u
        · simp only [hwu, ↓reduceIte, hu, true_and]
          rw [show (fun x : ℝ ↦ if x ≤ w u then q u else 0) =
              (Set.Iic (w u)).indicator (fun _ ↦ q u) by ext x; simp [Set.indicator_apply],
            integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, Measure.real,
            Measure.restrict_apply measurableSet_Iic, Set.inter_comm,
            show Set.Ioi (0 : ℝ) ∩ Set.Iic (w u) = Set.Ioc 0 (w u) from rfl,
            Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hwu), sub_zero]; ring
        · simp [hwu]
    rw [h_lhs, ← integral_integral_swap (integrable_Fubini_nonneg_part hq hw_mono hqw)]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ hx ↦
      setIntegral_Ioo_nonneg_part_eq hab hw_mono hw_rc hx
  rw [setIntegral_mul_split_neg_nonneg hw_mono hqw, h_neg, h_pos]

/-- Open-interval integrated-quantile representation of `lFunctionalOn w a b F` when `w` is
non-decreasing and right-continuous on `(a, b)` and `u ↦ F⁻¹(u) w(u)` is integrable on `(a, b)`. -/
theorem lFunctionalOn_eq_of_monotoneOn_Ioo {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b)
    {w : ℝ → ℝ} (hw_mono : MonotoneOn w (Set.Ioo a b))
    (hw_rc : ∀ t ∈ Set.Ioo a b, ContinuousWithinAt w (Set.Ici t) t) {F : ℝ → ℝ} (hF : IsCdf F)
    (hFw : IntegrableOn (fun u ↦ genInvCdf F u * w u) (Set.Ioo a b)) :
    let wInv : ℝ → ℝ := fun x ↦ sInf ({v : ℝ | v ∈ Set.Ioo a b ∧ x ≤ w v} ∪ {b})
    lFunctionalOn w a b F =
      -(∫ x in Set.Iio (0 : ℝ), ∫ u in Set.Ioo a (min b (wInv x)), genInvCdf F u) +
        ∫ x in Set.Ioi (0 : ℝ), ∫ u in Set.Ioo (max a (wInv x)) b, genInvCdf F u :=
  setIntegral_mul_eq_of_monotoneOn_Ioo hab
    (aemeasurable_restrict_of_monotoneOn measurableSet_Ioo fun _ hu _ hv huv ↦
      hF.genInvCdf_mono (ha.trans_lt hu.1) huv (hv.2.trans_le hb)) hw_mono hw_rc hFw
private lemma setIntegral_min_sInf_Ioo_eq {a b : ℝ} (hab : a < b) {q w : ℝ → ℝ}
    (hw_mono : MonotoneOn w (Set.Icc a b))
    (hw_rc : ∀ t ∈ Set.Ico a b, ContinuousWithinAt w (Set.Ici t) t) (x : ℝ) :
    ∫ u in Set.Ioo a (min b (sInf ({v : ℝ | v ∈ Set.Ioo a b ∧ x ≤ w v} ∪ {b}))), q u =
      if w a < x then ∫ u in Set.Ioo a (min b (genInvWeightOn a b w x)), q u else 0 := by
  have hlt (u : ℝ) (hu : u ∈ Set.Ioo a b) :
      u < sInf ({v : ℝ | v ∈ Set.Ioo a b ∧ x ≤ w v} ∪ {b}) ↔ w u < x :=
    wInv_Ioo_lt_iff hab (hw_mono.mono Set.Ioo_subset_Icc_self)
      (fun t ht ↦ hw_rc t ⟨ht.1.le, ht.2⟩) hu x
  split_ifs with hax
  · have hset : Set.Ioo a (min b (sInf ({v : ℝ | v ∈ Set.Ioo a b ∧ x ≤ w v} ∪ {b}))) =
        Set.Ioo a (min b (genInvWeightOn a b w x)) := by
      ext u; simp only [Set.mem_Ioo, lt_min_iff]
      exact ⟨fun ⟨ha, hb, hw⟩ ↦ ⟨ha, hb, not_le.mp ((genInvWeightOn_le_iff_of_Icc hw_mono hw_rc
          ⟨ha, hb⟩ x).not.mpr ((hlt u ⟨ha, hb⟩).mp hw).not_ge)⟩,
        fun ⟨ha, hb, hg⟩ ↦ ⟨ha, hb, (hlt u ⟨ha, hb⟩).mpr (not_le.mp
          ((genInvWeightOn_le_iff_of_Icc hw_mono hw_rc ⟨ha, hb⟩ x).not.mp hg.not_ge))⟩⟩
    rw [hset]
  · have hemp : Set.Ioo a (min b (sInf ({v : ℝ | v ∈ Set.Ioo a b ∧ x ≤ w v} ∪ {b}))) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun u hu ↦ by
        simp only [Set.mem_Ioo, lt_min_iff] at hu
        exact ((hlt u ⟨hu.1, hu.2.1⟩).mp hu.2.2).not_ge
          ((not_lt.mp hax).trans (hw_mono ⟨le_rfl, hab.le⟩ ⟨hu.1.le, hu.2.1.le⟩ hu.1.le))
    rw [hemp, setIntegral_empty]
private lemma setIntegral_max_sInf_Ioo_eq {a b : ℝ} (hab : a < b) {q w : ℝ → ℝ}
    (hw_mono : MonotoneOn w (Set.Icc a b))
    (hw_rc : ∀ t ∈ Set.Ico a b, ContinuousWithinAt w (Set.Ici t) t) (x : ℝ) :
    ∫ u in Set.Ioo (max a (sInf ({v : ℝ | v ∈ Set.Ioo a b ∧ x ≤ w v} ∪ {b}))) b, q u =
      if x ≤ w b then ∫ u in Set.Ioo (max a (genInvWeightOn a b w x)) b, q u else 0 := by
  let wInv := sInf ({v : ℝ | v ∈ Set.Ioo a b ∧ x ≤ w v} ∪ {b})
  have hle (u : ℝ) (hu : u ∈ Set.Ioo a b) : wInv ≤ u ↔ x ≤ w u :=
    not_lt.symm.trans ((not_congr (wInv_Ioo_lt_iff hab (hw_mono.mono Set.Ioo_subset_Icc_self)
      (fun t ht ↦ hw_rc t ⟨ht.1.le, ht.2⟩) hu x)).trans not_lt)
  have hs1 : {u : ℝ | u ∈ Set.Ioo a b ∧ wInv ≤ u} = {u : ℝ | u ∈ Set.Ioo a b ∧ x ≤ w u} :=
    Set.ext fun u ↦ and_congr_right (hle u)
  have h1 : Set.Ioo (max a wInv) b =ᵐ[volume] {u : ℝ | u ∈ Set.Ioo a b ∧ x ≤ w u} :=
    hs1 ▸ ioo_max_ae_eq a b wInv
  split_ifs with hxb
  · have hs2 : {u : ℝ | u ∈ Set.Ioo a b ∧ genInvWeightOn a b w x ≤ u} =
        {u : ℝ | u ∈ Set.Ioo a b ∧ x ≤ w u} :=
      Set.ext fun u ↦ and_congr_right fun hu ↦ genInvWeightOn_le_iff_of_Icc hw_mono hw_rc hu x
    exact setIntegral_congr_set (h1.trans (hs2 ▸ ioo_max_ae_eq a b (genInvWeightOn a b w x)).symm)
  · have hemp : {u : ℝ | u ∈ Set.Ioo a b ∧ x ≤ w u} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun u ⟨hu, hxu⟩ ↦
        hxb (hxu.trans (hw_mono ⟨hu.1.le, hu.2.le⟩ ⟨hab.le, le_rfl⟩ hu.2.le))
    rw [setIntegral_congr_set h1, hemp, setIntegral_empty]

private lemma setIntegral_mul_eq_neg_setIntegral_Iio_add_Ioi {a b : ℝ} (hab : a < b)
    {q w : ℝ → ℝ} (hq : AEMeasurable q (volume.restrict (Set.Ioo a b)))
    (hw_mono : MonotoneOn w (Set.Icc a b))
    (hw_rc : ∀ t ∈ Set.Ico a b, ContinuousWithinAt w (Set.Ici t) t)
    (hqw : IntegrableOn (fun u ↦ q u * w u) (Set.Ioo a b)) :
    (∫ u in Set.Ioo a b, q u * w u) =
      -(∫ x in Set.Iio (0 : ℝ),
          if w a < x then ∫ u in Set.Ioo a (min b (genInvWeightOn a b w x)), q u else 0) +
        ∫ x in Set.Ioi (0 : ℝ),
          if x ≤ w b then ∫ u in Set.Ioo (max a (genInvWeightOn a b w x)) b, q u else 0 := by
  rw [setIntegral_mul_eq_of_monotoneOn_Ioo hab hq (hw_mono.mono Set.Ioo_subset_Icc_self)
    (fun t ht ↦ hw_rc t ⟨ht.1.le, ht.2⟩) hqw]
  congr 1
  · congr 1; exact setIntegral_congr_fun measurableSet_Iio fun x _ ↦
      setIntegral_min_sInf_Ioo_eq hab hw_mono hw_rc x
  · exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦
      setIntegral_max_sInf_Ioo_eq hab hw_mono hw_rc x

/-- Closed-interval integrated-quantile representation of `lFunctionalOn w a b F`: when
`0 ≤ a < b ≤ 1`, `w` is non-decreasing on `Set.Icc a b` and right-continuous on `Set.Ico a b`,
and `u ↦ F⁻¹(u) w(u)` is integrable on `(a, b)`, `lFunctionalOn w a b F` equals the iterated
integrated-quantile representation with endpoint indicators `w a < x` and `x ≤ w b`. -/
theorem lFunctionalOn_eq_neg_setIntegral_Iio_add_Ioi {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hab : a < b) {w : ℝ → ℝ} (hw_mono : MonotoneOn w (Set.Icc a b))
    (hw_rc : ∀ t ∈ Set.Ico a b, ContinuousWithinAt w (Set.Ici t) t) {F : ℝ → ℝ} (hF : IsCdf F)
    (hFw : IntegrableOn (fun u ↦ genInvCdf F u * w u) (Set.Ioo a b)) :
    lFunctionalOn w a b F =
      -(∫ x in Set.Iio (0 : ℝ),
          if w a < x then ∫ u in Set.Ioo a (min b (genInvWeightOn a b w x)), genInvCdf F u
          else 0) +
        ∫ x in Set.Ioi (0 : ℝ),
          if x ≤ w b then ∫ u in Set.Ioo (max a (genInvWeightOn a b w x)) b, genInvCdf F u
          else 0 :=
  setIntegral_mul_eq_neg_setIntegral_Iio_add_Ioi hab
    (aemeasurable_restrict_of_monotoneOn measurableSet_Ioo fun _ hu _ hv huv ↦
      hF.genInvCdf_mono (ha.trans_lt hu.1) huv (hv.2.trans_le hb)) hw_mono hw_rc hFw

/-- Difference representation for localized $L$-functionals when `w` is non-decreasing on
`Set.Icc a b` and right-continuous on `Set.Ico a b`. -/
theorem lFunctionalOn_sub_eq_neg_setIntegral_Iio_add_Ioi {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hab : a < b) {w : ℝ → ℝ} (hw_mono : MonotoneOn w (Set.Icc a b))
    (hw_rc : ∀ t ∈ Set.Ico a b, ContinuousWithinAt w (Set.Ici t) t) {F G : ℝ → ℝ}
    (hF : IsCdf F) (hG : IsCdf G)
    (hFw : IntegrableOn (fun u ↦ genInvCdf F u * w u) (Set.Ioo a b))
    (hGw : IntegrableOn (fun u ↦ genInvCdf G u * w u) (Set.Ioo a b)) :
    lFunctionalOn w a b G - lFunctionalOn w a b F =
      -(∫ x in Set.Iio (0 : ℝ),
          if w a < x then
            ∫ u in Set.Ioo a (min b (genInvWeightOn a b w x)), (genInvCdf G u - genInvCdf F u)
          else 0) +
        ∫ x in Set.Ioi (0 : ℝ),
          if x ≤ w b then
            ∫ u in Set.Ioo (max a (genInvWeightOn a b w x)) b, (genInvCdf G u - genInvCdf F u)
          else 0 := by
  have hq : AEMeasurable (fun u ↦ genInvCdf G u - genInvCdf F u)
      (volume.restrict (Set.Ioo a b)) :=
    (aemeasurable_restrict_of_monotoneOn measurableSet_Ioo fun _ hu _ hv huv ↦
      hG.genInvCdf_mono (ha.trans_lt hu.1) huv (hv.2.trans_le hb)).sub
      (aemeasurable_restrict_of_monotoneOn measurableSet_Ioo fun _ hu _ hv huv ↦
        hF.genInvCdf_mono (ha.trans_lt hu.1) huv (hv.2.trans_le hb))
  have h_lhs : lFunctionalOn w a b G - lFunctionalOn w a b F =
      ∫ u in Set.Ioo a b, (genInvCdf G u - genInvCdf F u) * w u := by
    rw [lFunctionalOn_def, lFunctionalOn_def, ← integral_sub hGw hFw]
    exact setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ (sub_mul _ _ _).symm
  rw [h_lhs]
  exact setIntegral_mul_eq_neg_setIntegral_Iio_add_Ioi hab hq hw_mono hw_rc
    (Integrable.congr (hGw.sub hFw) (ae_of_all _ fun u ↦ (sub_mul _ _ _).symm))

/-- Difference-of-nonnegative-monotone-weights representation over `(0, ∞)`. -/
theorem lFunctional_sub_weight_eq_setIntegral_Ioi_sub {w₁ w₂ F : ℝ → ℝ} (hF : IsCdf F)
    (hw₁_mono : MonotoneOn w₁ (Set.Icc 0 1)) (hw₂_mono : MonotoneOn w₂ (Set.Icc 0 1))
    (hw₁_rc : ∀ t ∈ Set.Ico (0 : ℝ) 1, ContinuousWithinAt w₁ (Set.Ici t) t)
    (hw₂_rc : ∀ t ∈ Set.Ico (0 : ℝ) 1, ContinuousWithinAt w₂ (Set.Ici t) t)
    (hw₁_nn : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w₁ u)
    (hw₂_nn : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w₂ u)
    (hFw₁ : IntegrableOn (fun u ↦ genInvCdf F u * w₁ u) (Set.Ioo 0 1))
    (hFw₂ : IntegrableOn (fun u ↦ genInvCdf F u * w₂ u) (Set.Ioo 0 1)) :
    lFunctional (fun u ↦ w₁ u - w₂ u) F =
      (∫ x in Set.Ioi (0 : ℝ),
          if x ≤ w₁ 1 then ∫ u in Set.Ioo (genInvWeightOn 0 1 w₁ x) 1, genInvCdf F u else 0) -
        (∫ x in Set.Ioi (0 : ℝ),
          if x ≤ w₂ 1 then ∫ u in Set.Ioo (genInvWeightOn 0 1 w₂ x) 1, genInvCdf F u else 0) := by
  have h_diff : lFunctional (fun u ↦ w₁ u - w₂ u) F = lFunctional w₁ F - lFunctional w₂ F := by
    rw [lFunctional_def, lFunctional_def, lFunctional_def, ← integral_sub hFw₁ hFw₂]
    exact setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by ring
  have h_one (w : ℝ → ℝ) (hw_m : MonotoneOn w (Set.Icc 0 1))
      (hw_r : ∀ t ∈ Set.Ico (0 : ℝ) 1, ContinuousWithinAt w (Set.Ici t) t)
      (hw_n : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w u)
      (hFw : IntegrableOn (fun u ↦ genInvCdf F u * w u) (Set.Ioo 0 1)) :
      lFunctional w F = ∫ x in Set.Ioi (0 : ℝ),
        if x ≤ w 1 then ∫ u in Set.Ioo (genInvWeightOn 0 1 w x) 1, genInvCdf F u else 0 := by
    rw [← lFunctionalOn_zero_one, lFunctionalOn_eq_neg_setIntegral_Iio_add_Ioi le_rfl le_rfl
        zero_lt_one hw_m hw_r hF hFw,
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        simp [not_lt.mpr ((Set.mem_Iio.mp hx).le.trans (hw_n 0 ⟨le_rfl, zero_le_one⟩))],
      neg_zero, zero_add]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    split_ifs
    · rw [max_eq_right (genInvWeightOn_mem_Icc zero_le_one w x).1]
    · rfl
  rw [h_diff, h_one w₁ hw₁_mono hw₁_rc hw₁_nn hFw₁, h_one w₂ hw₂_mono hw₂_rc hw₂_nn hFw₂]

/-- Continuity of `normalScaleWeight` at every interior level `t ∈ Set.Ioo 0 1`. -/
theorem continuousAt_normalScaleWeight {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    ContinuousAt normalScaleWeight t := by
  have hF : IsCdf (cdf (gaussianReal 0 1)) := isCdf_cdf _
  have hFs : StrictMono (cdf (gaussianReal 0 1)) :=
    TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
  rw [normalScaleWeight_def, Metric.continuousAt_iff]; intro ε hε
  set q := stdNormalQuantile t
  have hu₁_mem : cdf (gaussianReal 0 1) (q - ε / 2) ∈ Set.Ioo 0 1 :=
    ⟨hF.pos_of_strictMono hFs _, hF.lt_one_of_strictMono hFs _⟩
  have hu₂_mem : cdf (gaussianReal 0 1) (q + ε / 2) ∈ Set.Ioo 0 1 :=
    ⟨hF.pos_of_strictMono hFs _, hF.lt_one_of_strictMono hFs _⟩
  have ht_mem : t ∈ Set.Ioo (cdf (gaussianReal 0 1) (q - ε / 2))
      (cdf (gaussianReal 0 1) (q + ε / 2)) := by
    rw [← cdf_gaussianReal_stdNormalQuantile ht.1 ht.2]
    exact ⟨hFs (by linarith), hFs (by linarith)⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_Ioo t ht_mem
  refine ⟨δ, hδ, fun u hu ↦ ?_⟩
  have hu_oo := hball hu
  have hu_01 : u ∈ Set.Ioo 0 1 := ⟨hu₁_mem.1.trans hu_oo.1, hu_oo.2.trans hu₂_mem.2⟩
  have h1 := strictMonoOn_stdNormalQuantile hu₁_mem hu_01 hu_oo.1
  have h2 := strictMonoOn_stdNormalQuantile hu_01 hu₂_mem hu_oo.2
  rw [stdNormalQuantile_cdf_gaussianReal] at h1 h2
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- For the standard normal cumulative distribution function `cdf (gaussianReal 0 1)` and
normal scale weight `normalScaleWeight`,
`lFunctionalOn normalScaleWeight 0 1 (cdf (gaussianReal 0 1)) = 1`. -/
theorem lFunctionalOn_normalScaleWeight_gaussianReal :
    lFunctionalOn normalScaleWeight 0 1 (cdf (gaussianReal 0 1)) = 1 := by
  have hF : IsCdf (cdf (gaussianReal 0 1)) := isCdf_cdf _
  have hmp : MeasurePreserving (gaussianReal 0 1).quantile
      (volume.restrict (Set.Ioo 0 1)) (gaussianReal 0 1) :=
    Measure.measurePreserving_quantile (gaussianReal 0 1)
  have hfun_eq (u : ℝ) : genInvCdf (cdf (gaussianReal 0 1)) u * normalScaleWeight u =
      ((gaussianReal 0 1).quantile u) ^ 2 := by
    simp [normalScaleWeight_apply, stdNormalQuantile_eq_quantile, genInvCdf_cdf, sq]
  have hvar : Var[id; gaussianReal 0 1] = 1 := by simp
  have hmean : ∫ x : ℝ, id x ∂(gaussianReal 0 1) = 0 := by simp
  rw [variance_eq_integral aemeasurable_id, hmean] at hvar
  have hqm : Measurable (gaussianReal 0 1).quantile := by
    rw [← funext stdNormalQuantile_eq_quantile, funext stdNormalQuantile_def]
    exact measurable_genInvCdf hF
  rw [lFunctionalOn_def]; simp_rw [hfun_eq]
  rw [← integral_map hqm.aemeasurable (continuous_pow 2).measurable.aestronglyMeasurable,
    hmp.map_eq]
  simpa only [id_eq, sub_zero] using hvar

/-- Open-interval hypothesis counterexample on `(a, b) = (1 / 4, 3 / 4)` with uniform cumulative
distribution function `F = cdf (volume.restrict (Set.Icc 0 1))` and bounded `[0, 1]`-valued weight
`w = (Set.Ioo (1 / 4) (3 / 4)).indicator 1`: `w` is constant (hence non-decreasing and
right-continuous) on `Set.Ioo (1 / 4) (3 / 4)` and `lFunctionalOn w (1 / 4) (3 / 4) F = 1 / 4`,
whereas evaluating endpoint indicators at `w (1 / 4) = 0` and `w (3 / 4) = 0` yields `0 ≠ 1 / 4`. -/
theorem fund_lemma_abc_open_interval_counterexample :
    let a : ℝ := 1 / 4
    let b : ℝ := 3 / 4
    let F : ℝ → ℝ := cdf (volume.restrict (Set.Icc (0 : ℝ) 1))
    let w : ℝ → ℝ := (Set.Ioo a b).indicator (1 : ℝ → ℝ)
    let rhs : ℝ :=
      -(∫ x in Set.Iio (0 : ℝ),
          if w a < x then ∫ u in Set.Ioo a (min b (genInvWeightOn a b w x)), genInvCdf F u else 0) +
        ∫ x in Set.Ioi (0 : ℝ),
          if x ≤ w b then ∫ u in Set.Ioo (max a (genInvWeightOn a b w x)) b, genInvCdf F u else 0
    Set.Ioo a b ⊆ Set.Ioo (0 : ℝ) 1 ∧
      IsCdf F ∧
      MonotoneOn w (Set.Ioo a b) ∧
      (∀ t ∈ Set.Ioo a b, ContinuousWithinAt w (Set.Ici t) t) ∧
      IntegrableOn (fun u ↦ genInvCdf F u * w u) (Set.Ioo a b) ∧
      lFunctionalOn w a b F = 1 / 4 ∧
      w a = 0 ∧ w b = 0 ∧ rhs = 0 ∧ rhs ≠ lFunctionalOn w a b F := by
  intro a b F w rhs
  have hsub : Set.Ioo a b ⊆ Set.Ioo (0 : ℝ) 1 := fun u hu ↦ by
    dsimp only [a, b] at hu; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hF_val : ∀ x : ℝ, F x = if x < 0 then 0 else if x ≤ 1 then x else 1 := fun x ↦ by
    have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      ⟨by simp [Real.volume_Icc]⟩
    dsimp only [F]
    rw [cdf_eq_real, Measure.real, Measure.restrict_apply measurableSet_Iic]
    split_ifs with h0 h1
    · have hemp : Set.Iic x ∩ Set.Icc (0 : ℝ) 1 = ∅ :=
        Set.eq_empty_of_forall_notMem fun y hy ↦ (hy.2.1.trans hy.1).not_gt h0
      simp [hemp]
    · push Not at h0
      have hinter : Set.Iic x ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 x := by
        ext y; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans h1⟩⟩
      rw [hinter, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal h0]
    · push Not at h1
      have hinter : Set.Iic x ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 1 := by
        ext y; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2.trans h1.le, h⟩⟩
      rw [hinter, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one]
  have hF : IsCdf F := isCdf_cdf _
  have hq_id : ∀ u ∈ Set.Ioo (0 : ℝ) 1, genInvCdf F u = u := fun u hu ↦ by
    refine eq_of_forall_ge_iff fun x ↦ ?_
    rw [hF.genInvCdf_le_iff hu.1 hu.2, hF_val x]
    split_ifs with h0 h1
    · exact ⟨fun h ↦ absurd h (not_le.mpr hu.1), fun h ↦ absurd h (not_le.mpr (h0.trans hu.1))⟩
    · rfl
    · push Not at h1; exact ⟨fun _ ↦ hu.2.le.trans h1.le, fun _ ↦ hu.2.le⟩
  have hw_on : ∀ u ∈ Set.Ioo a b, w u = 1 := fun u hu ↦ Set.indicator_of_mem hu _
  have hw_mono : MonotoneOn w (Set.Ioo a b) := fun u hu v hv _ ↦ by
    rw [hw_on u hu, hw_on v hv]
  have hw_rc : ∀ t ∈ Set.Ioo a b, ContinuousWithinAt w (Set.Ici t) t := fun t ht ↦ by
    have hc : ContinuousAt w t :=
      continuousAt_const.congr (Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun u hu ↦
        (hw_on u hu).symm)
    exact hc.continuousWithinAt
  have hprod_on : ∀ u ∈ Set.Ioo a b, genInvCdf F u * w u = u := fun u hu ↦ by
    rw [hw_on u hu, mul_one, hq_id u (hsub hu)]
  have hFw : IntegrableOn (fun u ↦ genInvCdf F u * w u) (Set.Ioo a b) :=
    ((continuous_id.intervalIntegrable a b).1.mono_set Set.Ioo_subset_Ioc_self).congr_fun
      (fun u hu ↦ (hprod_on u hu).symm) measurableSet_Ioo
  have hL : lFunctionalOn w a b F = 1 / 4 := by
    rw [lFunctionalOn_def, setIntegral_congr_fun measurableSet_Ioo hprod_on,
      ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : a ≤ b), integral_id]
    norm_num [a, b]
  have hwa : w a = 0 := Set.indicator_of_notMem (fun (h : a ∈ Set.Ioo a b) ↦ lt_irrefl a h.1) _
  have hwb : w b = 0 := Set.indicator_of_notMem (fun (h : b ∈ Set.Ioo a b) ↦ lt_irrefl b h.2) _
  have hrhs : rhs = 0 := by
    dsimp only [rhs]
    rw [hwa, hwb, setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
        ite_eq_right (not_lt.mpr (Set.mem_Iio.mp hx).le),
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
        ite_eq_right (not_le.mpr (Set.mem_Ioi.mp hx)), neg_zero, zero_add]
  exact ⟨hsub, hF, hw_mono, hw_rc, hFw, hL, hwa, hwb, hrhs, by rw [hrhs, hL]; norm_num⟩
end MonotoneWeightRepresentation

end Papers.arxiv_2501_17722
