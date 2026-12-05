module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Engels, Ivo Adan, Onno Boxma, Jacques
   Resing, "Polling on a circle with non-uniform batch arrivals", arXiv:2503.04448v1,
   https://arxiv.org/abs/2503.04448v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2503_04448.CircleCalculus

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Cdf
import TauCeti.Probability.Quantile

/-!
# Circular Change of Variables and 2D Kernel Fubini Identities

Probability-integral change of variables on the unit circle, measurability and product
integrability of circular integral operators, and 2D circular kernel Fubini identities
supporting Tim Engels, Ivo Adan, Onno Boxma, and Jacques Resing, *Polling on a circle with
non-uniform batch arrivals* (`arXiv:2503.04448`).

## Main declarations

* `Papers.«arxiv-2503.04448».integral_pi_mul_comp_circleIntegral_eq`
* `Papers.«arxiv-2503.04448».measurable_indicator_circleIntegral`
* `Papers.«arxiv-2503.04448».integrable_circleIntegral_prod_of_bdd`
* `Papers.«arxiv-2503.04448».integral_circleIntegral_kernel_eq`
* `Papers.«arxiv-2503.04448».integral_pi_mul_circleIntegral_eq_half`

## Source correspondence

* Supports the server-location expectation `E[T] = \alpha/2`
  (`main.tex`, Lemma `lemma:ncust`), FPE integral operator
  conservation (`lemma:unique`), and circular substitutions in `cor:GGSB`, `thm:batchsojourn`,
  `thm:del`, and `sec:limit`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2503_04448

section CircleTransforms

private lemma intervalIntegrable_of_mem_Icc {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1) :
    IntervalIntegrable g volume a b :=
  hg.mono_set (Set.uIcc_subset_uIcc (by simpa using ha) (by simpa using hb))

private lemma integrable_Icc_of_intervalIntegrable {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) : Integrable g (volume.restrict (Set.Icc a b)) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hg
  rwa [IntegrableOn, Measure.restrict_congr_set Ioc_ae_eq_Icc] at hg

private lemma intervalIntegrable_of_integrable_Icc {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : Integrable g (volume.restrict (Set.Icc a b))) : IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  rwa [IntegrableOn, Measure.restrict_congr_set Ioc_ae_eq_Icc]

private lemma setIntegral_Iic_eq_interval {a b u : ℝ} (hau : a ≤ u) (hub : u ≤ b) (h : ℝ → ℝ) :
    (∫ z in Set.Icc a b, if z ≤ u then h z else 0) = ∫ z in a..u, h z := by
  have hset : Set.Icc a b ∩ Set.Iic u = Set.Icc a u := by
    ext z
    exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hub⟩, h2⟩⟩
  have heq : (fun z ↦ if z ≤ u then h z else 0) = (Set.Iic u).indicator h := by
    ext z; by_cases hzu : z ≤ u <;> simp [hzu]
  rw [heq, setIntegral_indicator measurableSet_Iic, hset,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hau]

/-- Probability-integral change of variables on the circle: for any probability density $\pi \ge 0$
on $[0, 1]$ and continuous $F$ on $[0, 1]$,
$\int_0^1 \pi(x) F(\int_u^{x*} \pi(\xi)\,\mathrm{d}\xi)\,\mathrm{d}x =
\int_0^1 F(w)\,\mathrm{d}w$. -/
theorem integral_pi_mul_comp_circleIntegral_eq {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    {π F : ℝ → ℝ} (hpi_intbl : IntervalIntegrable π volume 0 1)
    (hpi_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ π x)
    (hpi_int : ∫ x in (0 : ℝ)..1, π x = 1)
    (hF : ContinuousOn F (Set.Icc (0 : ℝ) 1)) :
    ∫ x in (0 : ℝ)..1, π x * F (circleIntegral u x π) = ∫ w in (0 : ℝ)..1, F w := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hpi_Icc : Integrable π μ₀ := integrable_Icc_of_intervalIntegrable zero_le_one hpi_intbl
  let f_nn : ℝ → ℝ≥0 := fun x ↦ Real.toNNReal (π x)
  have hf_meas : AEMeasurable f_nn μ₀ := hpi_Icc.aestronglyMeasurable.aemeasurable.real_toNNReal
  let ν : Measure ℝ := μ₀.withDensity (fun x ↦ (f_nn x : ℝ≥0∞))
  have hν_set : ∀ s : Set ℝ, MeasurableSet s →
      ν s = ENNReal.ofReal (∫ x in s ∩ Set.Icc (0 : ℝ) 1, π x) := fun s hs ↦ by
    rw [withDensity_apply _ hs]
    have hrestrict : μ₀.restrict s = volume.restrict (s ∩ Set.Icc (0 : ℝ) 1) :=
      Measure.restrict_restrict hs
    have hcongr : (fun x ↦ (f_nn x : ℝ≥0∞)) =ᵐ[μ₀.restrict s]
        fun x ↦ ENNReal.ofReal (π x) := by
      rw [hrestrict]
      filter_upwards [ae_restrict_mem (hs.inter measurableSet_Icc)] with x hx
      dsimp only [f_nn]
      rw [ENNReal.ofReal_eq_coe_nnreal (hpi_nonneg x hx.2)]
      congr 1; ext; exact Real.coe_toNNReal (π x) (hpi_nonneg x hx.2)
    rw [lintegral_congr_ae hcongr, hrestrict]
    exact (ofReal_integral_eq_lintegral_ofReal
      (IntegrableOn.mono_set hpi_Icc Set.inter_subset_right)
      ((ae_restrict_mem (hs.inter measurableSet_Icc)).mono fun x hx ↦
        hpi_nonneg x hx.2)).symm
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    rw [hν_set Set.univ MeasurableSet.univ, Set.univ_inter, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1), hpi_int, ENNReal.ofReal_one]⟩
  have hν_null : NullSingletonClass ν := ⟨fun x ↦ by
    rw [hν_set {x} (measurableSet_singleton x),
      Measure.restrict_eq_zero.mpr (measure_mono_null Set.inter_subset_left (measure_singleton x)),
      integral_zero_measure, ENNReal.ofReal_zero]⟩
  have hcdf_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ProbabilityTheory.cdf ν x = ∫ t in (0 : ℝ)..x, π t := fun x hx ↦ by
    rw [ProbabilityTheory.cdf_eq_real, measureReal_def, hν_set (Set.Iic x) measurableSet_Iic]
    have hset : Set.Iic x ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 x := by
      ext t
      exact ⟨fun ⟨h1', h2', _⟩ ↦ ⟨h2', h1'⟩, fun ⟨h1', h2'⟩ ↦ ⟨h2', h1', h2'.trans hx.2⟩⟩
    rw [hset, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx.1]
    exact ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg hx.1 fun t ht ↦
      hpi_nonneg t ⟨ht.1, ht.2.trans hx.2⟩)
  let c : ℝ := ProbabilityTheory.cdf ν u
  have hc_mem : c ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨ProbabilityTheory.cdf_nonneg ν u, ProbabilityTheory.cdf_le_one ν u⟩
  have hc_eq : c = ∫ t in (0 : ℝ)..u, π t := hcdf_eq u hu
  let Φ : ℝ → ℝ := fun w ↦ if c ≤ w then w - c else 1 - c + w
  have hmap : Measure.map (ProbabilityTheory.cdf ν) ν = μ₀ :=
    @Measure.cdf_map_eq_volume_restrict ν hν_prob hν_null
  have hν_ne_c : ∀ᵐ x ∂ν, ProbabilityTheory.cdf ν x ≠ c := ae_iff.mpr <| by
    have hzero : ν (ProbabilityTheory.cdf ν ⁻¹' {c}) = 0 := by
      rw [← Measure.map_apply (ProbabilityTheory.cdf ν).mono.measurable
        (measurableSet_singleton c), hmap, Measure.restrict_apply (measurableSet_singleton c)]
      exact measure_mono_null Set.inter_subset_left (measure_singleton c)
    simpa [Set.preimage] using hzero
  have hν_Icc : ∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 1 := ae_iff.mpr <| by
    rw [show {a | a ∉ Set.Icc (0 : ℝ) 1} = (Set.Icc (0 : ℝ) 1)ᶜ from rfl,
      withDensity_apply _ measurableSet_Icc.compl,
      Measure.restrict_restrict measurableSet_Icc.compl,
      Set.compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]
  have hcomp_ae : (fun x ↦ F (circleIntegral u x π)) =ᵐ[ν]
      fun x ↦ F (Φ (ProbabilityTheory.cdf ν x)) := by
    filter_upwards [hν_Icc, hν_ne_c] with x hx hne
    congr 1
    by_cases hux : u ≤ x
    · have hle : c ≤ ProbabilityTheory.cdf ν x := ProbabilityTheory.monotone_cdf ν hux
      rw [circleIntegral_of_le hux, show Φ (ProbabilityTheory.cdf ν x) =
          ProbabilityTheory.cdf ν x - c by simp [Φ, hle], hcdf_eq x hx, hc_eq]
      linarith [intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_mem_Icc h0 hu hpi_intbl)
        (intervalIntegrable_of_mem_Icc hu hx hpi_intbl)]
    · have hxu : x < u := lt_of_not_ge hux
      have hnle : ¬ c ≤ ProbabilityTheory.cdf ν x :=
        not_le.mpr (lt_of_le_of_ne (ProbabilityTheory.monotone_cdf ν hxu.le) hne)
      rw [circleIntegral_of_lt hxu, show Φ (ProbabilityTheory.cdf ν x) =
          1 - c + ProbabilityTheory.cdf ν x by simp [Φ, hnle], hcdf_eq x hx, hc_eq]
      linarith [intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_mem_Icc h0 hu hpi_intbl)
        (intervalIntegrable_of_mem_Icc hu h1 hpi_intbl)]
  have hΦ_mem : ∀ w ∈ Set.Icc (0 : ℝ) 1, Φ w ∈ Set.Icc (0 : ℝ) 1 := fun w hw ↦ by
    dsimp only [Φ]; split_ifs <;> constructor <;> linarith [hw.1, hw.2, hc_mem.1, hc_mem.2]
  have hF_asm : AEStronglyMeasurable (F ∘ Φ) μ₀ := by
    have hp1 : AEStronglyMeasurable (F ∘ Φ) (μ₀.restrict (Set.Iio c)) := by
      have hcont : ContinuousOn (fun w ↦ F (1 - c + w)) (Set.Iio c ∩ Set.Icc (0 : ℝ) 1) :=
        hF.comp (continuous_const.add continuous_id).continuousOn fun w hw ↦
          ⟨by linarith [hw.2.1, hc_mem.2], by linarith [Set.mem_Iio.mp hw.1]⟩
      rw [Measure.restrict_restrict measurableSet_Iio]
      exact (hcont.aestronglyMeasurable (measurableSet_Iio.inter measurableSet_Icc)).congr
        (ae_restrict_of_forall_mem (measurableSet_Iio.inter measurableSet_Icc) fun w hw ↦ by
          simp [Φ, not_le.mpr (Set.mem_Iio.mp hw.1)])
    have hp2 : AEStronglyMeasurable (F ∘ Φ) (μ₀.restrict (Set.Ici c)) := by
      have hcont : ContinuousOn (fun w ↦ F (w - c)) (Set.Ici c ∩ Set.Icc (0 : ℝ) 1) :=
        hF.comp (continuous_id.sub continuous_const).continuousOn fun w hw ↦
          ⟨by linarith [Set.mem_Ici.mp hw.1], by linarith [hw.2.2, hc_mem.1]⟩
      rw [Measure.restrict_restrict measurableSet_Ici]
      exact (hcont.aestronglyMeasurable (measurableSet_Ici.inter measurableSet_Icc)).congr
        (ae_restrict_of_forall_mem (measurableSet_Ici.inter measurableSet_Icc) fun w hw ↦ by
          simp [Φ, Set.mem_Ici.mp hw.1])
    rw [← Measure.restrict_univ (μ := μ₀), ← Set.Iio_union_Ici (a := c),
      aestronglyMeasurable_union_iff]
    exact ⟨hp1, hp2⟩
  have hF_int_μ₀ : Integrable (F ∘ Φ) μ₀ := by
    obtain ⟨w₀, _, hw₀⟩ := isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), h0⟩ hF.norm
    have _ : IsFiniteMeasure μ₀ := ⟨by simp [μ₀, Real.volume_Icc]⟩
    exact ⟨hF_asm, HasFiniteIntegral.of_bounded (C := ‖F w₀‖)
      (ae_restrict_of_forall_mem measurableSet_Icc fun w hw ↦ hw₀ (hΦ_mem w hw))⟩
  have hpi_lhs : ∫ x in (0 : ℝ)..1, π x * F (circleIntegral u x π) =
      ∫ x, F (circleIntegral u x π) ∂ν := by
    rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      ← integral_Icc_eq_integral_Ioc, integral_withDensity_eq_integral_smul₀ hf_meas]
    exact setIntegral_congr_fun measurableSet_Icc fun x hx ↦ by
      simp [f_nn, NNReal.smul_def, Real.coe_toNNReal _ (hpi_nonneg x hx)]
  have hmap_int : ∫ x, (F ∘ Φ) (ProbabilityTheory.cdf ν x) ∂ν =
      ∫ w in Set.Icc (0 : ℝ) 1, (F ∘ Φ) w := by
    change ∫ x, (F ∘ Φ) (ProbabilityTheory.cdf ν x) ∂ν = ∫ w, (F ∘ Φ) w ∂μ₀
    rw [← hmap, integral_map (ProbabilityTheory.cdf ν).mono.measurable.aemeasurable
      (by rw [hmap]; exact hF_asm)]
  rw [hpi_lhs, integral_congr_ae hcomp_ae]
  change ∫ x, (F ∘ Φ) (ProbabilityTheory.cdf ν x) ∂ν = _
  rw [hmap_int, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  have hF_Ioc : IntervalIntegrable (F ∘ Φ) volume 0 1 :=
    intervalIntegrable_of_integrable_Icc zero_le_one hF_int_μ₀
  have hleft : ∫ w in (0 : ℝ)..c, (F ∘ Φ) w = ∫ y in (1 - c)..1, F y := by
    have hcongr : ∫ w in (0 : ℝ)..c, (F ∘ Φ) w = ∫ w in (0 : ℝ)..c, F (1 - c + w) := by
      rw [intervalIntegral.integral_of_le hc_mem.1, intervalIntegral.integral_of_le hc_mem.1]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton c)] with w hne hw
      simp [Φ, not_le.mpr (lt_of_le_of_ne hw.2 hne)]
    rw [hcongr, intervalIntegral.integral_comp_add_left F (1 - c)]; simp
  have hright : ∫ w in c..1, (F ∘ Φ) w = ∫ y in (0 : ℝ)..(1 - c), F y := by
    have hcongr : ∫ w in c..1, (F ∘ Φ) w = ∫ w in c..1, F (w - c) := by
      rw [intervalIntegral.integral_of_le hc_mem.2, intervalIntegral.integral_of_le hc_mem.2]
      exact setIntegral_congr_fun measurableSet_Ioc fun w hw ↦ by simp [Φ, hw.1.le]
    rw [hcongr, intervalIntegral.integral_comp_sub_right F c]; simp
  have h1c_mem : 1 - c ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hc_mem.2, by linarith [hc_mem.1]⟩
  have hF_01 : IntervalIntegrable F volume 0 1 :=
    (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hF).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_mem_Icc h0 hc_mem hF_Ioc)
      (intervalIntegrable_of_mem_Icc hc_mem h1 hF_Ioc),
    hleft, hright, add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_mem_Icc h0 h1c_mem hF_01)
    (intervalIntegrable_of_mem_Icc h1c_mem h1 hF_01)

private lemma integral_mul_circleIntegral_left {π k : ℝ → ℝ}
    (hpi : IntervalIntegrable π volume 0 1) (hk : IntervalIntegrable k volume 0 1)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ y in (0 : ℝ)..1, π y * circleIntegral x y k =
      ∫ u in (0 : ℝ)..1, k u * circleIntegral u x π := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hpi0x := intervalIntegrable_of_mem_Icc h0 hx hpi
  have hk0x := intervalIntegrable_of_mem_Icc h0 hx hk
  have hpix1 := intervalIntegrable_of_mem_Icc hx h1 hpi
  have hkx1 := intervalIntegrable_of_mem_Icc hx h1 hk
  have hi_l := intervalIntegrable_mul_circleIntegral hx hpi hk
  have hi_r := intervalIntegrable_mul_circleIntegral_right hx hk hpi
  have hL0x : ∫ y in (0 : ℝ)..x, π y * circleIntegral x y k =
      (∫ u in x..1, k u) * (∫ y in (0 : ℝ)..x, π y) +
        ∫ u in (0 : ℝ)..x, k u * ∫ y in u..x, π y := by
    have hc : ∫ y in (0 : ℝ)..x, π y * circleIntegral x y k =
        ∫ y in (0 : ℝ)..x, ((π y * ∫ u in x..1, k u) + (π y * ∫ u in (0 : ℝ)..y, k u)) := by
      rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1]
      exact setIntegral_congr_ae measurableSet_Ioc
        (Filter.Eventually.mono (compl_mem_ae_iff.mpr (measure_singleton x)) fun y hyx hy ↦ by
          rw [circleIntegral_of_lt (lt_of_le_of_ne hy.2 hyx), mul_add])
    rw [hc, intervalIntegral.integral_add (hpi0x.mul_const _)
        (intervalIntegrable_mul_integral_left hx.1 hpi0x hk0x),
      intervalIntegral.integral_mul_const, intervalIntegral_fubini_triangle hx.1 hpi0x hk0x]; ring
  have hLx1 : ∫ y in x..1, π y * circleIntegral x y k =
      ∫ u in x..1, k u * ∫ y in u..1, π y := by
    have hc : ∫ y in x..1, π y * circleIntegral x y k =
        ∫ y in x..1, π y * ∫ u in x..y, k u :=
      intervalIntegral.integral_congr fun y hy ↦ by
        rw [Set.uIcc_of_le hx.2] at hy; rw [circleIntegral_of_le hy.1]
    rw [hc, intervalIntegral_fubini_triangle hx.2 hpix1 hkx1]
  have hR0x : ∫ u in (0 : ℝ)..x, k u * circleIntegral u x π =
      ∫ u in (0 : ℝ)..x, k u * ∫ y in u..x, π y :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [Set.uIcc_of_le hx.1] at hu; rw [circleIntegral_of_le hu.2]
  have hRx1 : ∫ u in x..1, k u * circleIntegral u x π =
      (∫ u in x..1, k u * ∫ y in u..1, π y) + (∫ u in x..1, k u) * ∫ y in (0 : ℝ)..x, π y := by
    have hc : ∫ u in x..1, k u * circleIntegral u x π =
        ∫ u in x..1, ((k u * ∫ y in u..1, π y) + (k u * ∫ y in (0 : ℝ)..x, π y)) := by
      rw [intervalIntegral.integral_of_le hx.2, intervalIntegral.integral_of_le hx.2]
      exact setIntegral_congr_ae measurableSet_Ioc
        (Filter.Eventually.mono (compl_mem_ae_iff.mpr (measure_singleton x)) fun u hux hu ↦ by
          have hux' : x ≠ u := fun h ↦ hux h.symm
          rw [circleIntegral_of_lt (lt_of_le_of_ne hu.1.le hux'), mul_add])
    rw [hc, intervalIntegral.integral_add (intervalIntegrable_mul_integral_right hx.2 hpix1 hkx1)
      (hkx1.mul_const _), intervalIntegral.integral_mul_const]
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_mem_Icc h0 hx hi_l) (intervalIntegrable_of_mem_Icc hx h1 hi_l),
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_mem_Icc h0 hx hi_r) (intervalIntegrable_of_mem_Icc hx h1 hi_r),
    hL0x, hLx1, hR0x, hRx1]; ring

private lemma integral_mul_circleIntegral_right {π k : ℝ → ℝ}
    (hpi : IntervalIntegrable π volume 0 1) (hk : IntervalIntegrable k volume 0 1)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x in (0 : ℝ)..1, π x * circleIntegral x y k =
      ∫ u in (0 : ℝ)..1, k u * circleIntegral y u π := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hpi0y := intervalIntegrable_of_mem_Icc h0 hy hpi
  have hk0y := intervalIntegrable_of_mem_Icc h0 hy hk
  have hpiy1 := intervalIntegrable_of_mem_Icc hy h1 hpi
  have hky1 := intervalIntegrable_of_mem_Icc hy h1 hk
  have hi_l := intervalIntegrable_mul_circleIntegral_right hy hpi hk
  have hi_r := intervalIntegrable_mul_circleIntegral hy hk hpi
  have hL0y : ∫ x in (0 : ℝ)..y, π x * circleIntegral x y k =
      ∫ u in (0 : ℝ)..y, k u * ∫ x in (0 : ℝ)..u, π x := by
    have hc : ∫ x in (0 : ℝ)..y, π x * circleIntegral x y k =
        ∫ x in (0 : ℝ)..y, π x * ∫ u in x..y, k u :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le hy.1] at hx; rw [circleIntegral_of_le hx.2]
    rw [hc, ← intervalIntegral_fubini_triangle hy.1 hk0y hpi0y]
  have hLy1 : ∫ x in y..1, π x * circleIntegral x y k =
      (∫ u in y..1, k u * ∫ x in y..u, π x) + (∫ u in (0 : ℝ)..y, k u) * ∫ x in y..1, π x := by
    have hc : ∫ x in y..1, π x * circleIntegral x y k =
        ∫ x in y..1, ((π x * ∫ u in x..1, k u) + (π x * ∫ u in (0 : ℝ)..y, k u)) := by
      rw [intervalIntegral.integral_of_le hy.2, intervalIntegral.integral_of_le hy.2]
      exact setIntegral_congr_ae measurableSet_Ioc
        (Filter.Eventually.mono (compl_mem_ae_iff.mpr (measure_singleton y)) fun x hxy hx ↦ by
          have hxy' : y ≠ x := fun h ↦ hxy h.symm
          rw [circleIntegral_of_lt (lt_of_le_of_ne hx.1.le hxy'), mul_add])
    rw [hc, intervalIntegral.integral_add (intervalIntegrable_mul_integral_right hy.2 hky1 hpiy1)
        (hpiy1.mul_const _), ← intervalIntegral_fubini_triangle hy.2 hky1 hpiy1,
      intervalIntegral.integral_mul_const]; ring
  have hR0y : ∫ u in (0 : ℝ)..y, k u * circleIntegral y u π =
      (∫ u in (0 : ℝ)..y, k u) * (∫ x in y..1, π x) +
        ∫ u in (0 : ℝ)..y, k u * ∫ x in (0 : ℝ)..u, π x := by
    have hc : ∫ u in (0 : ℝ)..y, k u * circleIntegral y u π =
        ∫ u in (0 : ℝ)..y, ((k u * ∫ x in y..1, π x) + (k u * ∫ x in (0 : ℝ)..u, π x)) := by
      rw [intervalIntegral.integral_of_le hy.1, intervalIntegral.integral_of_le hy.1]
      exact setIntegral_congr_ae measurableSet_Ioc
        (Filter.Eventually.mono (compl_mem_ae_iff.mpr (measure_singleton y)) fun u huy hu ↦ by
          rw [circleIntegral_of_lt (lt_of_le_of_ne hu.2 huy), mul_add])
    rw [hc, intervalIntegral.integral_add (hk0y.mul_const _)
        (intervalIntegrable_mul_integral_left hy.1 hk0y hpi0y),
      intervalIntegral.integral_mul_const]
  have hRy1 : ∫ u in y..1, k u * circleIntegral y u π = ∫ u in y..1, k u * ∫ x in y..u, π x :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [Set.uIcc_of_le hy.2] at hu; rw [circleIntegral_of_le hu.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_mem_Icc h0 hy hi_l) (intervalIntegrable_of_mem_Icc hy h1 hi_l),
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_mem_Icc h0 hy hi_r) (intervalIntegrable_of_mem_Icc hy h1 hi_r),
    hL0y, hLy1, hR0y, hRy1]; ring

/-- Measurability of the indicator on `[0, 1]^2` of `p ↦ circleIntegral p.1 p.2 g`. -/
lemma measurable_indicator_circleIntegral {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 1) :
    Measurable ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).indicator
      (fun p : ℝ × ℝ ↦ circleIntegral p.1 p.2 g)) := by
  let G : ℝ → ℝ := fun z ↦ ∫ t in (0 : ℝ)..(max 0 (min 1 z)), g t
  have hG_cont : Continuous G := by
    have hg_u : IntegrableOn g (Set.uIcc 0 1) volume := by
      rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      exact integrable_Icc_of_intervalIntegrable zero_le_one hg
    have hc := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := 1) hg_u
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hc
    exact hc.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      fun z ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let H : ℝ × ℝ → ℝ := fun p ↦ if p.1 ≤ p.2 then G p.2 - G p.1 else (G 1 - G p.1) + G p.2
  have hH_meas : Measurable H :=
    ((hG_cont.measurable.comp measurable_snd).sub (hG_cont.measurable.comp measurable_fst)).ite
      (measurableSet_le measurable_fst measurable_snd)
      ((measurable_const.sub (hG_cont.measurable.comp measurable_fst)).add
        (hG_cont.measurable.comp measurable_snd))
  have heq : (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).indicator
      (fun p : ℝ × ℝ ↦ circleIntegral p.1 p.2 g) =
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).indicator H := by
    ext p; by_cases hp : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
      have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      dsimp only [H, G]
      rw [show max 0 (min 1 p.1) = p.1 by simp [hp.1.1, hp.1.2],
        show max 0 (min 1 p.2) = p.2 by simp [hp.2.1, hp.2.2],
        show max 0 (min 1 (1 : ℝ)) = 1 by norm_num, circleIntegral_def]
      split_ifs
      · linarith [intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_of_mem_Icc h0 hp.1 hg) (intervalIntegrable_of_mem_Icc hp.1 hp.2 hg)]
      · linarith [intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_of_mem_Icc h0 hp.1 hg) (intervalIntegrable_of_mem_Icc hp.1 h1 hg)]
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp]
  rw [heq]; exact hH_meas.indicator (measurableSet_Icc.prod measurableSet_Icc)

/-- Product integrability on `[0, 1]^2` of a circular integral with bounded measurable kernel. -/
lemma integrable_circleIntegral_prod_of_bdd {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ)
    (hψ_bdd : ∃ M : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, |ψ t| ≤ M) {k : ℝ → ℝ → ℝ}
    (hk_meas : Measurable ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).indicator
      (Function.uncurry k)))
    (hk_bdd : ∃ C : ℝ, ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, |k a b| ≤ C)
    (sw : Bool) :
    let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    Integrable (Function.uncurry fun x y : ℝ ↦
      circleIntegral x y (fun u ↦ (if sw then ψ x else ψ y) * k (if sw then y else x) u))
      (μ₀.prod μ₀) := by
  classical
  intro μ₀
  obtain ⟨M, hM⟩ := hψ_bdd
  obtain ⟨C, hC⟩ := hk_bdd
  have _ : IsFiniteMeasure μ₀ := ⟨by simp [μ₀, Real.volume_Icc]⟩
  let k_ind := (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).indicator (Function.uncurry k)
  let I_u (hi : ℝ × ℝ → ℝ) (hhi : Measurable hi) : ℝ × ℝ → ℝ := fun q ↦
    ∫ u, (if u ≤ hi q then (if sw then ψ q.1 else ψ q.2) * k_ind (if sw then q.2 else q.1, u)
      else 0) ∂μ₀
  have hm_I (hi : ℝ × ℝ → ℝ) (hhi : Measurable hi) : Measurable (I_u hi hhi) := by
    have hv : Measurable fun r : (ℝ × ℝ) × ℝ ↦
        (if sw then ψ r.1.1 else ψ r.1.2) * k_ind (if sw then r.1.2 else r.1.1, r.2) := by
      cases sw
      · exact (hψ_meas.comp (measurable_snd.comp measurable_fst)).mul
          (hk_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      · exact (hψ_meas.comp (measurable_fst.comp measurable_fst)).mul
          (hk_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact (hv.ite (measurableSet_le measurable_snd (hhi.comp measurable_fst))
      measurable_const).stronglyMeasurable.integral_prod_right.measurable
  let F_meas : ℝ × ℝ → ℝ := fun q ↦
    if q.1 ≤ q.2 then I_u Prod.snd measurable_snd q - I_u Prod.fst measurable_fst q
    else (I_u (fun _ ↦ 1) measurable_const q - I_u Prod.fst measurable_fst q) +
      I_u Prod.snd measurable_snd q
  have hF_meas : Measurable F_meas :=
    ((hm_I _ measurable_snd).sub (hm_I _ measurable_fst)).ite
      (measurableSet_le measurable_fst measurable_snd)
      (((hm_I _ measurable_const).sub (hm_I _ measurable_fst)).add (hm_I _ measurable_snd))
  have hint_fn : ∀ q ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      IntervalIntegrable
        (fun u ↦ (if sw then ψ q.1 else ψ q.2) * k (if sw then q.2 else q.1) u)
        volume 0 1 := fun q hq ↦ by
    have hq1 : (if sw then q.2 else q.1) ∈ Set.Icc (0 : ℝ) 1 := by
      cases sw <;> simp [hq.1, hq.2]
    have hm_slice : Measurable fun u : ℝ ↦
        (if sw then ψ q.1 else ψ q.2) * k_ind (if sw then q.2 else q.1, u) :=
      measurable_const.mul (hk_meas.comp (measurable_const.prodMk measurable_id))
    have hslice : Integrable
        (fun u ↦ (if sw then ψ q.1 else ψ q.2) * k (if sw then q.2 else q.1) u) μ₀ :=
      ⟨hm_slice.aestronglyMeasurable.congr ((ae_restrict_mem measurableSet_Icc).mono fun u hu ↦ by
          dsimp only [k_ind]; rw [Set.indicator_of_mem (Set.mk_mem_prod hq1 hu)]; rfl),
        HasFiniteIntegral.of_bounded (C := |if sw then ψ q.1 else ψ q.2| * max 0 C)
          ((ae_restrict_mem measurableSet_Icc).mono fun u hu ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul le_rfl (le_trans (hC _ hq1 u hu) (le_max_right _ _))
              (abs_nonneg _) (abs_nonneg _))⟩
    exact intervalIntegrable_of_integrable_Icc zero_le_one hslice
  have hprod_eq : μ₀.prod μ₀ = (volume.prod volume).restrict
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    Measure.prod_restrict (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)
  have hF_eq : (Function.uncurry fun x y : ℝ ↦
      circleIntegral x y (fun u ↦ (if sw then ψ x else ψ y) * k (if sw then y else x) u)) =ᵐ[
        μ₀.prod μ₀]
      F_meas := by
    rw [hprod_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with q hq
    have hq1 : (if sw then q.2 else q.1) ∈ Set.Icc (0 : ℝ) 1 := by
      cases sw <;> simp [hq.1, hq.2]
    have hi_z : ∀ z ∈ Set.Icc (0 : ℝ) 1, ∀ (hi : ℝ × ℝ → ℝ) (hhi : Measurable hi), hi q = z →
        I_u hi hhi q =
          ∫ u in (0 : ℝ)..z, (if sw then ψ q.1 else ψ q.2) * k (if sw then q.2 else q.1) u := by
      intro z hz hi hhi hq_eq
      dsimp only [I_u]; rw [hq_eq, setIntegral_Iic_eq_interval hz.1 hz.2]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le hz.1] at hu
      have huIcc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans hz.2⟩
      dsimp only [k_ind]; rw [Set.indicator_of_mem (Set.mk_mem_prod hq1 huIcc)]; rfl
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    dsimp only [Function.uncurry, F_meas]
    rw [hi_z q.2 hq.2 _ measurable_snd rfl, hi_z q.1 hq.1 _ measurable_fst rfl,
      hi_z 1 h1 _ measurable_const rfl, circleIntegral_def]
    by_cases h12 : q.1 ≤ q.2
    · simp only [h12, ↓reduceIte]
      linarith [intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_mem_Icc h0 hq.1 (hint_fn q hq))
        (intervalIntegrable_of_mem_Icc hq.1 hq.2 (hint_fn q hq))]
    · simp only [h12, ↓reduceIte]
      linarith [intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_mem_Icc h0 hq.1 (hint_fn q hq))
        (intervalIntegrable_of_mem_Icc hq.1 h1 (hint_fn q hq))]
  have hF_int : Integrable F_meas (μ₀.prod μ₀) := by
    refine ⟨hF_meas.aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (C := max 0 M * max 0 C) ?_⟩
    rw [hprod_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc),
      hprod_eq ▸ hF_eq] with q hq hq_eq
    rw [Real.norm_eq_abs, ← hq_eq]
    refine abs_circleIntegral_le_of_bound hq.1 hq.2
      (mul_nonneg (le_max_left 0 M) (le_max_left 0 C)) (hint_fn q hq) fun u hu ↦ ?_
    have hq1 : (if sw then q.2 else q.1) ∈ Set.Icc (0 : ℝ) 1 := by cases sw <;> simp [hq.1, hq.2]
    have hM_sw : |if sw then ψ q.1 else ψ q.2| ≤ M := by
      cases sw
      · simpa using hM q.2 hq.2
      · simpa using hM q.1 hq.1
    rw [abs_mul]
    exact mul_le_mul (le_trans hM_sw (le_max_right _ _))
      (le_trans (hC _ hq1 u hu) (le_max_right _ _)) (abs_nonneg _) (le_max_left _ _)
  exact hF_int.congr hF_eq.symm

/-- Kernel integration identity on `[0, 1]^2` for the continuous polling integral operator. -/
theorem integral_circleIntegral_kernel_eq {π : ℝ → ℝ} (hpi_meas : Measurable π)
    (hpi_bdd : ∃ M : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, |π t| ≤ M)
    (hpi_int : ∫ x in (0 : ℝ)..1, π x = 1) (hpi_intbl : IntervalIntegrable π volume 0 1)
    {s : ℝ → ℝ} (hs_meas : Measurable s)
    (hs_bdd : ∃ Ms : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, |s t| ≤ Ms) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).indicator
      (Function.uncurry f)))
    (hf_bdd : ∃ C : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |f x y| ≤ C) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        circleIntegral x y (fun u ↦ s u * (π y * f x u + π x * f y u))) =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, s y * f x y := by
  classical
  let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have _ : IsFiniteMeasure μ₀ := ⟨by simp [μ₀, Real.volume_Icc]⟩
  obtain ⟨M, hM⟩ := hpi_bdd
  obtain ⟨Ms, hMs⟩ := hs_bdd
  obtain ⟨C, hC⟩ := hf_bdd
  let k : ℝ → ℝ → ℝ := fun a u ↦ s u * f a u
  have hk_meas : Measurable ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).indicator
      (Function.uncurry k)) := by
    have heq : (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).indicator (Function.uncurry k) =
        fun p : ℝ × ℝ ↦ s p.2 *
          ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).indicator (Function.uncurry f) p) := by
      ext p; by_cases hp : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]; rfl
      · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, mul_zero]
    rw [heq]; exact (hs_meas.comp measurable_snd).mul hf_meas
  have hk_bdd : ∃ Ck : ℝ, ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1, |k a u| ≤ Ck :=
    ⟨max 0 Ms * max 0 C, fun a ha u hu ↦ by
      rw [show |k a u| = |s u| * |f a u| by simp [k, abs_mul]]
      exact mul_le_mul (le_trans (hMs u hu) (le_max_right _ _))
        (le_trans (hC a ha u hu) (le_max_right _ _)) (abs_nonneg _) (le_max_left _ _)⟩
  obtain ⟨Ck, hCk⟩ := hk_bdd
  have hk_slice_intbl : ∀ a ∈ Set.Icc (0 : ℝ) 1, IntervalIntegrable (k a) volume 0 1 :=
    fun a ha ↦ by
    have hm_a : Measurable fun u : ℝ ↦ s u *
        ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).indicator (Function.uncurry f) (a, u)) :=
      (hs_meas.comp measurable_id).mul (hf_meas.comp (measurable_const.prodMk measurable_id))
    have hint_a : Integrable (k a) μ₀ :=
      ⟨hm_a.aestronglyMeasurable.congr ((ae_restrict_mem measurableSet_Icc).mono fun u hu ↦ by
          dsimp only [k]; rw [Set.indicator_of_mem (Set.mk_mem_prod ha hu)]; rfl),
        HasFiniteIntegral.of_bounded (C := Ck)
          ((ae_restrict_mem measurableSet_Icc).mono fun u hu ↦ hCk a ha u hu)⟩
    exact intervalIntegrable_of_integrable_Icc zero_le_one hint_a
  have hint_L : Integrable (Function.uncurry fun x y : ℝ ↦
      circleIntegral x y (fun u ↦ π y * k x u)) (μ₀.prod μ₀) := by
    simpa only [Bool.false_eq_true, ite_false] using
      integrable_circleIntegral_prod_of_bdd hpi_meas ⟨M, hM⟩ hk_meas ⟨Ck, hCk⟩ false
  have hint_R : Integrable (Function.uncurry fun x y : ℝ ↦
      circleIntegral x y (fun u ↦ π x * k y u)) (μ₀.prod μ₀) := by
    simpa only [ite_true] using
      integrable_circleIntegral_prod_of_bdd hpi_meas ⟨M, hM⟩ hk_meas ⟨Ck, hCk⟩ true
  have hsplit : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      circleIntegral x y (fun u ↦ s u * (π y * f x u + π x * f y u))) =
      (∫ x, ∫ y, circleIntegral x y (fun u ↦ π y * k x u) ∂μ₀ ∂μ₀) +
      (∫ x, ∫ y, circleIntegral x y (fun u ↦ π x * k y u) ∂μ₀ ∂μ₀) := by
    have hcongr : ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        circleIntegral x y (fun u ↦ s u * (π y * f x u + π x * f y u)) =
        ∫ x, ∫ y, (circleIntegral x y (fun u ↦ π y * k x u) +
          circleIntegral x y (fun u ↦ π x * k y u)) ∂μ₀ ∂μ₀ := by
      rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
        ← integral_Icc_eq_integral_Ioc]
      refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
      rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
        ← integral_Icc_eq_integral_Ioc]
      refine setIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
      have heq : (fun u ↦ s u * (π y * f x u + π x * f y u)) =
          fun u ↦ π y * k x u + π x * k y u := by ext u; simp only [k]; ring
      rw [heq, circleIntegral_add hx hy ((hk_slice_intbl x hx).const_mul _)
        ((hk_slice_intbl y hy).const_mul _)]
    have hadd1 := integral_add hint_L.integral_prod_left hint_R.integral_prod_left
    dsimp only [Function.uncurry] at hadd1
    rw [hcongr, ← hadd1]
    exact integral_congr_ae (hint_L.prod_right_ae.mp
      (hint_R.prod_right_ae.mono fun x hRx hLx ↦ integral_add hLx hRx))
  have hadd2 := integral_add hint_L.integral_prod_left hint_R.integral_prod_right
  dsimp only [Function.uncurry] at hadd2
  rw [hsplit, MeasureTheory.integral_integral_swap hint_R, ← hadd2]
  have hrhs : ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, s y * f x y = ∫ x, ∫ u, k x u ∂μ₀ ∂μ₀ := by
    rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by
      rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
        ← integral_Icc_eq_integral_Ioc]
  rw [hrhs]
  refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
  have h1 := integral_mul_circleIntegral_left hpi_intbl (hk_slice_intbl x hx) hx
  have h2 := integral_mul_circleIntegral_right hpi_intbl (hk_slice_intbl x hx) hx
  simp_rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    ← integral_Icc_eq_integral_Ioc] at h1 h2
  change (∫ y, circleIntegral x y (fun u ↦ π y * k x u) ∂μ₀) +
      (∫ y, circleIntegral y x (fun u ↦ π y * k x u) ∂μ₀) = _
  simp_rw [circleIntegral_smul]
  rw [h1, h2]
  have hi1 := integrable_Icc_of_intervalIntegrable zero_le_one
    (intervalIntegrable_mul_circleIntegral_right hx (hk_slice_intbl x hx) hpi_intbl)
  have hi2 := integrable_Icc_of_intervalIntegrable zero_le_one
    (intervalIntegrable_mul_circleIntegral hx (hk_slice_intbl x hx) hpi_intbl)
  rw [← integral_add hi1 hi2]
  refine setIntegral_congr_ae measurableSet_Icc ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x)] with u hux hu
  rw [← mul_add, circleIntegral_add_symm hu hx hux hpi_intbl, hpi_int, mul_one]

private lemma integral_circleDist_eq_half {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ y in (0 : ℝ)..1, circleDist x y = 1 / 2 := by
  have h1 : IntervalIntegrable (circleDist x) volume 0 x := by
    refine ((continuous_id.const_add (1 - x)).intervalIntegrable 0 x).congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    exact Filter.Eventually.mono (compl_mem_ae_iff.mpr (measure_singleton x)) fun y hyx hy ↦ by
      rw [Set.uIoc_of_le hx.1] at hy
      rw [circleDist_of_lt (lt_of_le_of_ne hy.2 hyx)]; rfl
  have h2 : IntervalIntegrable (circleDist x) volume x 1 := by
    refine ((continuous_id.sub continuous_const : Continuous fun y : ℝ ↦ y - x).intervalIntegrable
      x 1).congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    exact ae_of_all _ fun y hy ↦ by
      rw [Set.uIoc_of_le hx.2] at hy; rw [circleDist_of_le hy.1.le]; rfl
  have hint1 : ∫ y in (0 : ℝ)..x, circleDist x y = (1 - x) * x + x ^ 2 / 2 := by
    have hc : ∫ y in (0 : ℝ)..x, circleDist x y = ∫ y in (0 : ℝ)..x, (1 - x + y) := by
      rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1]
      exact setIntegral_congr_ae measurableSet_Ioc
        (Filter.Eventually.mono (compl_mem_ae_iff.mpr (measure_singleton x)) fun y hyx hy ↦ by
          rw [circleDist_of_lt (lt_of_le_of_ne hy.2 hyx)])
    have hid : IntervalIntegrable (fun y : ℝ ↦ y) volume 0 x :=
      continuous_id.intervalIntegrable 0 x
    rw [hc, intervalIntegral.integral_add intervalIntegrable_const hid,
      intervalIntegral.integral_const, integral_id]; simp; ring
  have hint2 : ∫ y in x..1, circleDist x y = (1 - x ^ 2) / 2 - x * (1 - x) := by
    have hc : ∫ y in x..1, circleDist x y = ∫ y in x..1, (y - x) := by
      rw [intervalIntegral.integral_of_le hx.2, intervalIntegral.integral_of_le hx.2]
      exact setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ by rw [circleDist_of_le hy.1.le]
    have hid : IntervalIntegrable (fun y : ℝ ↦ y) volume x 1 :=
      continuous_id.intervalIntegrable x 1
    rw [hc, intervalIntegral.integral_sub hid intervalIntegrable_const,
      integral_id, intervalIntegral.integral_const]; simp; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, hint1, hint2]; ring

/-- Average weighted clockwise integral of the server density against arrival density equals
`1 / 2`. -/
theorem integral_pi_mul_circleIntegral_eq_half {π : ℝ → ℝ} (hpi_meas : Measurable π)
    (hpi_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ π x)
    (hpi_bdd : ∃ M : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, |π t| ≤ M)
    (hpi_int : ∫ x in (0 : ℝ)..1, π x = 1) (hpi_intbl : IntervalIntegrable π volume 0 1)
    (ρ : ℝ) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      π x * circleIntegral x y (fun u ↦ ρ * π u + (1 - ρ)) = 1 / 2 := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have _ : IsFiniteMeasure μ₀ := ⟨by simp [μ₀, Real.volume_Icc]⟩
  obtain ⟨M, hM⟩ := hpi_bdd
  have hprod_pi : Integrable (Function.uncurry fun x y : ℝ ↦
      π x * circleIntegral x y π) (μ₀.prod μ₀) := by
    have hraw := integrable_circleIntegral_prod_of_bdd hpi_meas ⟨M, hM⟩
      ((hpi_meas.comp measurable_snd).indicator (measurableSet_Icc.prod measurableSet_Icc))
      ⟨M, fun _ _ u hu ↦ hM u hu⟩ true
    refine hraw.congr ?_
    rw [show μ₀.prod μ₀ = (volume.prod volume).restrict
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) from
      Measure.prod_restrict (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)]
    exact (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono fun q _ ↦ by
      simp only [Function.uncurry, ite_true, circleIntegral_smul]
  have hpi_part : ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, π x * circleIntegral x y π = 1 / 2 := by
    have hint_ux : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        ∫ x in (0 : ℝ)..1, π x * circleIntegral u x π = 1 / 2 := fun u hu ↦ by
      rw [integral_pi_mul_comp_circleIntegral_eq (F := fun w ↦ w) hu hpi_intbl hpi_nonneg hpi_int
        continuousOn_id, integral_id]; norm_num
    simp_rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      ← integral_Icc_eq_integral_Ioc]
    change (∫ x, ∫ y, π x * circleIntegral x y π ∂μ₀ ∂μ₀) = 1 / 2
    rw [MeasureTheory.integral_integral_swap hprod_pi]
    have hsub : ∀ y ∈ Set.Icc (0 : ℝ) 1, (∫ x, π x * circleIntegral x y π ∂μ₀) = 1 / 2 := by
      intro y hy
      have hy_i : Integrable (fun x ↦ π x * circleIntegral y x π) μ₀ :=
        integrable_Icc_of_intervalIntegrable zero_le_one
          (intervalIntegrable_mul_circleIntegral hy hpi_intbl hpi_intbl)
      have heq : (∫ x, π x * circleIntegral x y π ∂μ₀) =
          (∫ x in (0 : ℝ)..1, π x) - ∫ x in (0 : ℝ)..1, π x * circleIntegral y x π := by
        rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
          ← integral_Icc_eq_integral_Ioc,
          intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
          ← integral_Icc_eq_integral_Ioc,
          ← integral_sub (integrable_Icc_of_intervalIntegrable zero_le_one hpi_intbl) hy_i]
        refine setIntegral_congr_ae measurableSet_Icc ?_
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton y)] with x hxy hx
        have hsym := circleIntegral_add_symm hx hy hxy hpi_intbl; rw [hpi_int] at hsym
        calc π x * circleIntegral x y π
            = π x * (1 - circleIntegral y x π) := by rw [← hsym]; ring
          _ = π x - π x * circleIntegral y x π := by ring
      rw [heq, hpi_int, hint_ux y hy]; norm_num
    change (∫ y in Set.Icc (0 : ℝ) 1, ∫ x, π x * circleIntegral x y π ∂μ₀) = 1 / 2
    rw [setIntegral_congr_fun measurableSet_Icc hsub, integral_const]; simp
  have hdist_part : ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, π x * circleDist x y = 1 / 2 := by
    rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      ← integral_Icc_eq_integral_Ioc]
    have hc : ∫ x in Set.Icc (0 : ℝ) 1, ∫ y in (0 : ℝ)..1, π x * circleDist x y =
        ∫ x in Set.Icc (0 : ℝ) 1, π x * (1 / 2) :=
      setIntegral_congr_fun measurableSet_Icc fun x hx ↦ by
        rw [intervalIntegral.integral_const_mul, integral_circleDist_eq_half hx]
    rw [hc, integral_mul_const, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1), hpi_int]; norm_num
  have hint1 : Integrable (fun x ↦ ∫ y in (0 : ℝ)..1, π x * circleIntegral x y π) μ₀ := by
    refine hprod_pi.integral_prod_left.congr ((ae_restrict_mem measurableSet_Icc).mono fun x _ ↦ ?_)
    dsimp only [Function.uncurry]
    rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      ← integral_Icc_eq_integral_Ioc]
  have hint2 : Integrable (fun x ↦ ∫ y in (0 : ℝ)..1, π x * circleDist x y) μ₀ := by
    refine ((integrable_Icc_of_intervalIntegrable zero_le_one hpi_intbl).mul_const (1 / 2)).congr
      ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ ?_)
    dsimp only
    rw [intervalIntegral.integral_const_mul, integral_circleDist_eq_half hx]
  have hpt : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (∫ y in (0 : ℝ)..1, π x * circleIntegral x y (fun u ↦ ρ * π u + (1 - ρ))) =
      ρ * (∫ y in (0 : ℝ)..1, π x * circleIntegral x y π) +
      (1 - ρ) * (∫ y in (0 : ℝ)..1, π x * circleDist x y) := fun x hx ↦ by
    have hi1 : IntervalIntegrable (fun y ↦ ρ * (π x * circleIntegral x y π)) volume 0 1 := by
      have hb := (intervalIntegrable_mul_circleIntegral hx
        (intervalIntegrable_const (c := (1 : ℝ))) hpi_intbl).const_mul (ρ * π x)
      exact (show (fun y ↦ (ρ * π x) * (1 * circleIntegral x y π)) =
        fun y ↦ ρ * (π x * circleIntegral x y π) by ext y; ring) ▸ hb
    have hi2 : IntervalIntegrable (fun y ↦ (1 - ρ) * (π x * circleDist x y)) volume 0 1 := by
      have hm2 : Measurable (fun y ↦ (1 - ρ) * (π x * circleDist x y)) :=
        measurable_const.mul (measurable_const.mul (measurable_circleDist x))
      refine intervalIntegrable_of_integrable_Icc zero_le_one
        ⟨hm2.aestronglyMeasurable,
          HasFiniteIntegral.of_bounded (C := |(1 - ρ) * π x|)
            ((ae_restrict_mem measurableSet_Icc).mono fun y hy ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (circleDist_nonneg hx hy),
                ← mul_assoc]
              calc |1 - ρ| * |π x| * circleDist x y ≤ |1 - ρ| * |π x| * 1 :=
                  mul_le_mul_of_nonneg_left (circleDist_le_one hx hy)
                    (mul_nonneg (abs_nonneg _) (abs_nonneg _))
                _ = |(1 - ρ) * π x| := by rw [mul_one, abs_mul])⟩
    have hcongr_y : ∀ y ∈ Set.Icc (0 : ℝ) 1,
        π x * circleIntegral x y (fun u ↦ ρ * π u + (1 - ρ)) =
          ρ * (π x * circleIntegral x y π) + (1 - ρ) * (π x * circleDist x y) := fun y hy ↦ by
      rw [circleIntegral_add hx hy (hpi_intbl.const_mul ρ) intervalIntegrable_const,
        circleIntegral_smul,
        show (fun _ : ℝ ↦ 1 - ρ) = fun _ ↦ (1 - ρ) * (1 : ℝ) by ext; ring,
        circleIntegral_smul, circleIntegral_const_one]; ring
    rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      ← integral_Icc_eq_integral_Ioc, setIntegral_congr_fun measurableSet_Icc hcongr_y,
      integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul ρ, intervalIntegral.integral_const_mul (1 - ρ)]
  rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    ← integral_Icc_eq_integral_Ioc, setIntegral_congr_fun measurableSet_Icc hpt,
    integral_add (hint1.const_mul ρ) (hint2.const_mul (1 - ρ)),
    integral_const_mul, integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    hpi_part, hdist_part]; ring

end CircleTransforms

end Papers.arxiv_2503_04448
