module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gian Marco Marin, Emeric Roulley,
   "Filamentation near monotone zonal vortex caps", arXiv:2505.12197,
   https://arxiv.org/abs/2505.12197. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_12197/README.md.
-/

public import Papers.arxiv_2505_12197.StreamAndZonal

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spherical Potential Bounds and Differentiation Under the Integral Sign

Proofs of atomlessness of the spherical surface measure, exact spherical-cap Newtonian kernel
integrals, the `L^∞` potential-theoretic convolution bound (`Lemma \ref{lem convol}`(i)), and
differentiation under the integral sign for `s ↦ G[ω](γ(s))` along `C¹` curves on `UnitSphere2`.

## Main declarations

* `Papers.arxiv_2505_12197.sphereSurfaceMeasure_singleton`: every singleton on `UnitSphere2` has
  `sphereSurfaceMeasure` zero.
* `Papers.arxiv_2505_12197.integral_inv_norm_ball`,
  `Papers.arxiv_2505_12197.integrable_inv_norm`:
  exact cap integral `∫_{‖x - y‖ < s} ‖x - y‖⁻¹ dσ(y) = 2π s` and integrability of `‖x - ·‖⁻¹`.
* `Papers.arxiv_2505_12197.chordalInvConv_norm_le`: `L^∞` bound
  `|∫ y, f y / ‖x - y‖ dσ(y)| ≤ 2 √(2π) √(‖f‖_{L^∞} ‖f‖_{L^1})` (`Lemma \ref{lem convol}`(i)).
* `Papers.arxiv_2505_12197.hasDerivAt_streamFunction_curve`: differentiation under the integral
  sign for `s ↦ G[ω](γ(s))` along `C¹` curves on `UnitSphere2`.

## Source correspondence

* `main.tex` (`arXiv:2505.12197`):
  - Section 2.2: Lemma 2.3(i) and the kernel differentiation identity in
    the proof of Lemma 2.3(ii).

## Formalization Notes

See `Papers/arxiv_2505_12197/README.md` (`## Formalization Notes`) for the `μ ≠ 0` domain
restriction in Theorem 1.1, Lemma 3.1, and Proposition 3.3.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2505_12197

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology InnerProductSpace

/-! ### 1. Surface Measure Null Singletons and Spherical Cap Integrals -/

private def rotSphereEquiv (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    UnitSphere2 ≃ᵐ UnitSphere2 where
  toEquiv :=
    { toFun := Subtype.map R fun y hy ↦ by
        rw [Metric.mem_sphere, dist_zero_right] at hy ⊢
        simpa using hy
      invFun := Subtype.map R.symm fun y hy ↦ by
        rw [Metric.mem_sphere, dist_zero_right] at hy ⊢
        simpa using hy
      left_inv := fun y ↦ Subtype.ext (R.symm_apply_apply y)
      right_inv := fun y ↦ Subtype.ext (R.apply_symm_apply y) }
  measurable_toFun :=
    (R.continuous.subtype_map fun y hy ↦ by
      rw [Metric.mem_sphere, dist_zero_right] at hy ⊢
      simpa using hy).measurable
  measurable_invFun :=
    (R.symm.continuous.subtype_map fun y hy ↦ by
      rw [Metric.mem_sphere, dist_zero_right] at hy ⊢
      simpa using hy).measurable

private lemma rotSphereEquiv_measurePreserving
    (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    MeasurePreserving (rotSphereEquiv R) sphereSurfaceMeasure sphereSurfaceMeasure :=
  linearIsometryEquiv_measurePreserving R

/-- Every singleton on `UnitSphere2` has `sphereSurfaceMeasure` zero. -/
theorem sphereSurfaceMeasure_singleton (x : UnitSphere2) :
    sphereSurfaceMeasure ({x} : Set UnitSphere2) = 0 := by
  let R := rotNorthTo x
  let eR := rotSphereEquiv R
  have hmp : MeasurePreserving eR sphereSurfaceMeasure sphereSurfaceMeasure :=
    rotSphereEquiv_measurePreserving R
  have heR_np : eR northPole = x := Subtype.ext (rotNorthTo_northPole x)
  have hpre : eR ⁻¹' ({x} : Set UnitSphere2) = ({northPole} : Set UnitSphere2) := by
    ext y
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · intro hy; apply eR.injective; rw [hy, heR_np]
    · intro hy; rw [hy, heR_np]
  rw [← hmp.measure_preimage (MeasurableSet.singleton x).nullMeasurableSet, hpre]
  have hsub :
      ({northPole} : Set UnitSphere2) ⊆
        (fun y : UnitSphere2 ↦ (y : EuclideanSpace ℝ (Fin 3)) 2) ⁻¹' ({1} : Set ℝ) := by
    intro y hy
    rw [mem_singleton_iff] at hy
    rw [mem_preimage, mem_singleton_iff, hy]
    rfl
  refine measure_mono_null hsub ?_
  have hmeas : Measurable (fun y : UnitSphere2 ↦ (y : EuclideanSpace ℝ (Fin 3)) 2) := by fun_prop
  rw [← Measure.map_apply hmeas (MeasurableSet.singleton (1 : ℝ)),
    map_coordThree_sphereSurfaceMeasure, smul_apply, smul_eq_mul,
    Measure.restrict_apply (MeasurableSet.singleton (1 : ℝ))]
  have hinter : ({(1 : ℝ)} ∩ Ioo (-1 : ℝ) 1) = ∅ := by ext z; simp
  rw [hinter, measure_empty, mul_zero]

lemma chordal_norm_le_two (x y : UnitSphere2) :
    ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ≤ 2 := by
  have hx : ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  have hy : ‖(y : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  calc
    ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖
      ≤ ‖(x : EuclideanSpace ℝ (Fin 3))‖ + ‖(y : EuclideanSpace ℝ (Fin 3))‖ := norm_sub_le _ _
    _ = 2 := by rw [hx, hy]; norm_num

private lemma hasDerivAt_negSqrtTwoSub {z : ℝ} (hz : z < 1) :
    HasDerivAt (fun t : ℝ ↦ -Real.sqrt (2 * (1 - t))) (1 / Real.sqrt (2 * (1 - z))) z := by
  have hpos : 0 < 2 * (1 - z) := by linarith
  have hinner : HasDerivAt (fun t : ℝ ↦ 2 * (1 - t)) (-2) z := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) z := by
      simpa using (hasDerivAt_id z).const_sub 1
    simpa using h1.const_mul 2
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (2 * (1 - t)))
      ((-2) / (2 * Real.sqrt (2 * (1 - z)))) z :=
    hinner.sqrt hpos.ne'
  refine hsqrt.neg.congr_deriv ?_
  have hsq_ne : Real.sqrt (2 * (1 - z)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hsq_ne]

private lemma intervalIntegrable_invSqrtTwoSub {a : ℝ} (ha : -1 ≤ a) (ha1 : a ≤ 1) :
    IntervalIntegrable (fun z : ℝ ↦ 1 / Real.sqrt (2 * (1 - z))) volume a 1 := by
  have h1 : IntervalIntegrable (fun z : ℝ ↦ 1 / Real.sqrt (2 * (1 - z))) volume (-1) 1 := by
    have hbase :
        IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) volume (1 - (-1)) (1 - 1) :=
      intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ)) (by norm_num)
    have hsub :
        IntervalIntegrable (fun z : ℝ ↦ (1 / Real.sqrt 2) * (1 - z) ^ (-(1 / 2 : ℝ)))
          volume (-1) 1 := by
      simpa using (hbase.comp_sub_left (c := (1 : ℝ))).const_mul (1 / Real.sqrt 2)
    refine hsub.congr fun z hz ↦ ?_
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1), mem_Ioc] at hz
    by_cases hzne : z = 1
    · subst hzne; simp
    · have hzlt : z < 1 := lt_of_le_of_ne hz.2 hzne
      have hpos : 0 < 1 - z := sub_pos.mpr hzlt
      rw [Real.sqrt_mul zero_le_two, Real.sqrt_eq_rpow, Real.rpow_neg hpos.le,
        Real.sqrt_eq_rpow]
      ring
  exact h1.mono_set (uIcc_subset_uIcc_right (mem_uIcc_of_le ha ha1))

/-- Exact integral of `1 / ‖N - y‖` over a polar cap `{y | ‖N - y‖ < s}` (`0 < s ≤ 2`) is `2π s`. -/
theorem integral_inv_norm_northPole_cap {s : ℝ} (hs0 : 0 < s) (hs2 : s ≤ 2) :
    ∫ y : UnitSphere2,
      Set.indicator
        {y : UnitSphere2 |
          ‖(northPole : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ < s}
        (fun y ↦
          1 / ‖(northPole : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖) y
      ∂sphereSurfaceMeasure =
    2 * Real.pi * s := by
  let a : ℝ := 1 - s ^ 2 / 2
  have ha_ge : -1 ≤ a := by dsimp only [a]; nlinarith
  have ha_lt : a < 1 := by dsimp only [a]; nlinarith
  let g : ℝ → ℝ := Set.indicator (Ioo a 1) (fun z : ℝ ↦ 1 / Real.sqrt (2 * (1 - z)))
  have hg_meas : Measurable g := Measurable.indicator (by fun_prop) measurableSet_Ioo
  have hcongr :
      ∀ᵐ y ∂sphereSurfaceMeasure,
        Set.indicator
          {y : UnitSphere2 |
            ‖(northPole : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ < s}
          (fun y ↦
            1 / ‖(northPole : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖) y =
        g ((y : EuclideanSpace ℝ (Fin 3)) 2) := by
    filter_upwards [compl_mem_ae_iff.mpr (sphereSurfaceMeasure_singleton northPole)] with y hy
    rw [mem_compl_iff, mem_singleton_iff] at hy
    have hdiff_ne :
        ‖(northPole : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ≠ 0 := by
      rw [norm_ne_zero_iff, sub_ne_zero]
      exact fun h ↦ hy (Subtype.ext h.symm)
    have hdiff_pos :
        0 < ‖(northPole : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hdiff_ne)
    have hsq := norm_northPole_sub_sq y
    have hy2_lt : (y : EuclideanSpace ℝ (Fin 3)) 2 < 1 := by
      have : 0 < ‖(northPole : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 :=
        sq_pos_of_pos hdiff_pos
      linarith
    have hnorm_eq :
        ‖(northPole : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ =
        Real.sqrt (2 * (1 - (y : EuclideanSpace ℝ (Fin 3)) 2)) := by
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hmem_iff :
        ‖(northPole : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ < s ↔
        (y : EuclideanSpace ℝ (Fin 3)) 2 ∈ Ioo a 1 := by
      simp only [mem_Ioo, a]
      constructor
      · intro hlt
        refine ⟨?_, hy2_lt⟩
        have hlt2 :
            ‖(northPole : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 < s ^ 2 :=
          sq_lt_sq.mpr (by rwa [abs_of_pos hdiff_pos, abs_of_pos hs0])
        linarith
      · intro ⟨hgt, _⟩
        have hlt2 :
            ‖(northPole : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 <
              s ^ 2 := by
          linarith
        nlinarith [sq_nonneg
          (‖(northPole : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ - s)]
    by_cases hmem : (y : EuclideanSpace ℝ (Fin 3)) 2 ∈ Ioo a 1
    · have hy_in :
          y ∈ {y : UnitSphere2 |
            ‖(northPole : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ < s} :=
        hmem_iff.mpr hmem
      dsimp only [g]
      rw [Set.indicator_of_mem hy_in, Set.indicator_of_mem hmem, hnorm_eq]
    · have hy_out :
          y ∉ {y : UnitSphere2 |
            ‖(northPole : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ < s} :=
        mt hmem_iff.mp hmem
      dsimp only [g]
      rw [Set.indicator_of_notMem hy_out, Set.indicator_of_notMem hmem]
  rw [integral_congr_ae hcongr, integral_zonal_coordThree hg_meas]
  congr 1
  have hint_full : IntervalIntegrable g volume (-1) 1 := by
    have h0 : IntervalIntegrable (fun z : ℝ ↦ 1 / Real.sqrt (2 * (1 - z))) volume (-1) 1 :=
      intervalIntegrable_invSqrtTwoSub (le_refl (-1)) (by norm_num)
    exact ⟨h0.1.indicator measurableSet_Ioo, by simp⟩
  have hmem_a : a ∈ uIcc (-1 : ℝ) 1 := mem_uIcc_of_le ha_ge ha_lt.le
  have hsplit :
      (∫ z in (-1 : ℝ)..1, g z) =
      (∫ z in (-1 : ℝ)..a, g z) + (∫ z in a..1, g z) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_full.mono_set (uIcc_subset_uIcc_left hmem_a))
      (hint_full.mono_set (uIcc_subset_uIcc_right hmem_a))).symm
  have hleft : (∫ z in (-1 : ℝ)..a, g z) = 0 := by
    rw [intervalIntegral.integral_of_le ha_ge]
    refine setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_
    simp only [mem_Ioc] at hz
    exact Set.indicator_of_notMem (fun h ↦ not_lt_of_ge hz.2 (mem_Ioo.mp h).1) _
  have hright :
      (∫ z in a..1, g z) = ∫ z in a..1, 1 / Real.sqrt (2 * (1 - z)) := by
    rw [intervalIntegral.integral_of_le ha_lt.le, intervalIntegral.integral_of_le ha_lt.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ Set.indicator_of_mem hz _
  rw [hsplit, hleft, zero_add, hright]
  have hcont : ContinuousOn (fun z : ℝ ↦ -Real.sqrt (2 * (1 - z))) (Icc a 1) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha_lt.le hcont
    (fun z hz ↦ hasDerivAt_negSqrtTwoSub hz.2)
    (intervalIntegrable_invSqrtTwoSub ha_ge ha_lt.le)
  rw [hftc]
  have hsub_val : 2 * (1 - a) = s ^ 2 := by dsimp only [a]; ring
  simp only [sub_self, mul_zero, Real.sqrt_zero, neg_zero, zero_sub, neg_neg, hsub_val,
    Real.sqrt_sq hs0.le]

/-- Exact integral of `1 / ‖x - y‖` over a spherical ball `{y | ‖x - y‖ < s}` (`0 < s ≤ 2`) is
`2π s`. -/
theorem integral_inv_norm_ball (x : UnitSphere2) {s : ℝ} (hs0 : 0 < s) (hs2 : s ≤ 2) :
    ∫ y : UnitSphere2,
      Set.indicator
        {y : UnitSphere2 |
          ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ < s}
        (fun y ↦
          1 / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖) y
      ∂sphereSurfaceMeasure =
    2 * Real.pi * s := by
  let R := rotNorthTo x
  let eR := rotSphereEquiv R
  have hmp : MeasurePreserving eR sphereSurfaceMeasure sphereSurfaceMeasure :=
    rotSphereEquiv_measurePreserving R
  rw [← hmp.integral_comp', ← integral_inv_norm_northPole_cap hs0 hs2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  have hnp : (R (northPole : EuclideanSpace ℝ (Fin 3))) = x := rotNorthTo_northPole x
  have hdist :
      ‖(x : EuclideanSpace ℝ (Fin 3)) - ((eR y : UnitSphere2) : EuclideanSpace ℝ (Fin 3))‖ =
      ‖(northPole : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ := by
    change ‖(x : EuclideanSpace ℝ (Fin 3)) - R (y : EuclideanSpace ℝ (Fin 3))‖ = _
    rw [← hnp, ← map_sub, R.norm_map]
  dsimp only
  by_cases hy : ‖(northPole : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ < s
  · have hy' :
        eR y ∈ {y : UnitSphere2 |
          ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ < s} := by
      change
        ‖(x : EuclideanSpace ℝ (Fin 3)) - ((eR y : UnitSphere2) : EuclideanSpace ℝ (Fin 3))‖ < s
      rwa [hdist]
    have hy0 :
        y ∈ {y : UnitSphere2 |
          ‖(northPole : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ < s} := hy
    rw [Set.indicator_of_mem hy', Set.indicator_of_mem hy0, hdist]
  · have hy' :
        eR y ∉ {y : UnitSphere2 |
          ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ < s} := by
      change
        ¬ ‖(x : EuclideanSpace ℝ (Fin 3)) - ((eR y : UnitSphere2) : EuclideanSpace ℝ (Fin 3))‖ < s
      rwa [hdist]
    have hy0 :
        y ∉ {y : UnitSphere2 |
          ‖(northPole : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ < s} := hy
    rw [Set.indicator_of_notMem hy', Set.indicator_of_notMem hy0]

/-- Integrability of `y ↦ 1 / ‖x - y‖` on `UnitSphere2`. -/
theorem integrable_inv_norm (x : UnitSphere2) :
    Integrable
      (fun y : UnitSphere2 ↦
        1 / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖)
      sphereSurfaceMeasure := by
  let R := rotNorthTo x
  let eR := rotSphereEquiv R
  have hmp : MeasurePreserving eR sphereSurfaceMeasure sphereSurfaceMeasure :=
    rotSphereEquiv_measurePreserving R
  rw [← hmp.integrable_comp_emb eR.measurableEmbedding]
  have hint_np :
      Integrable (fun y : UnitSphere2 ↦ 1 / Real.sqrt (2 * (1 - (y : EuclideanSpace ℝ (Fin 3)) 2)))
        sphereSurfaceMeasure :=
    integrable_zonal_coordThree (by fun_prop)
      (intervalIntegrable_invSqrtTwoSub (le_refl (-1)) (by norm_num))
  refine hint_np.congr ?_
  filter_upwards [compl_mem_ae_iff.mpr (sphereSurfaceMeasure_singleton northPole)] with y hy
  rw [mem_compl_iff, mem_singleton_iff] at hy
  have hnp : (R (northPole : EuclideanSpace ℝ (Fin 3))) = x := rotNorthTo_northPole x
  have hdist :
      ‖(x : EuclideanSpace ℝ (Fin 3)) - ((eR y : UnitSphere2) : EuclideanSpace ℝ (Fin 3))‖ =
      ‖(northPole : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ := by
    change ‖(x : EuclideanSpace ℝ (Fin 3)) - R (y : EuclideanSpace ℝ (Fin 3))‖ = _
    rw [← hnp, ← map_sub, R.norm_map]
  dsimp only [Function.comp_apply]
  rw [hdist, ← norm_northPole_sub_sq y, Real.sqrt_sq (norm_nonneg _)]

/-! ### 2. `L^∞` and `L¹` Norm Helpers and Chordal Potential Bound (`Lemma \ref{lem convol}`(i)) -/

lemma ae_abs_le_eLpNorm_top_toReal {f : UnitSphere2 → ℝ} (hf : Measurable f)
    (hf_top : eLpNorm f ∞ sphereSurfaceMeasure ≠ ⊤) :
    ∀ᵐ y ∂sphereSurfaceMeasure, |f y| ≤ (eLpNorm f ∞ sphereSurfaceMeasure).toReal := by
  have h1 : ∀ᵐ y ∂sphereSurfaceMeasure, ‖f y‖ₑ ≤ eLpNorm f ∞ sphereSurfaceMeasure := by
    rw [eLpNorm_exponent_top]
    · exact ae_le_eLpNormEssSup
    · exact hf.aestronglyMeasurable
  filter_upwards [h1] with y hy
  rw [Real.eNorm_eq_ofReal_abs] at hy
  exact (ENNReal.ofReal_le_iff_le_toReal hf_top).mp hy

lemma eLpNorm_one_toReal_eq {f : UnitSphere2 → ℝ} (hf : Measurable f) :
    (eLpNorm f 1 sphereSurfaceMeasure).toReal =
      ∫ y : UnitSphere2, |f y| ∂sphereSurfaceMeasure := by
  rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (continuous_abs.measurable.comp hf).aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun y ↦ ?_
  simp [Real.eNorm_eq_ofReal_abs]

/-- Potential-theoretic convolution bound on `UnitSphere2` (`Lemma \ref{lem convol}`(i)):
`|(‖·‖⁻¹ * f)(x)| ≤ 2 √(2π) √(‖f‖_{L^∞} ‖f‖_{L^1})`. -/
theorem chordalInvConv_norm_le {f : UnitSphere2 → ℝ} (hf : Measurable f)
    (hf_top : eLpNorm f ∞ sphereSurfaceMeasure ≠ ⊤) (x : UnitSphere2) :
    |∫ y : UnitSphere2,
        f y / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖
        ∂sphereSurfaceMeasure| ≤
      2 * Real.sqrt (2 * Real.pi) *
        Real.sqrt
          ((eLpNorm f ∞ sphereSurfaceMeasure).toReal *
            (eLpNorm f 1 sphereSurfaceMeasure).toReal) := by
  let L_inf : ℝ := (eLpNorm f ∞ sphereSurfaceMeasure).toReal
  let L_1 : ℝ := (eLpNorm f 1 sphereSurfaceMeasure).toReal
  have hae_bdd : ∀ᵐ y ∂sphereSurfaceMeasure, |f y| ≤ L_inf :=
    ae_abs_le_eLpNorm_top_toReal hf hf_top
  have hf_int : Integrable f sphereSurfaceMeasure :=
    Integrable.of_bound hf.aestronglyMeasurable L_inf
      (by filter_upwards [hae_bdd] with y hy; simpa [Real.norm_eq_abs] using hy)
  have hL1_eq : L_1 = ∫ y : UnitSphere2, |f y| ∂sphereSurfaceMeasure :=
    eLpNorm_one_toReal_eq hf
  have hL1_le : L_1 ≤ 4 * Real.pi * L_inf := by
    rw [hL1_eq]
    calc
      ∫ y : UnitSphere2, |f y| ∂sphereSurfaceMeasure
        ≤ ∫ _ : UnitSphere2, L_inf ∂sphereSurfaceMeasure :=
          integral_mono_ae hf_int.abs (integrable_const L_inf) hae_bdd
      _ = 4 * Real.pi * L_inf := by
          rw [integral_const, Measure.real_def, sphereSurfaceMeasure_univ,
            ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  by_cases hL1_zero : L_1 = 0
  · have hae_zero : f =ᵐ[sphereSurfaceMeasure] 0 := by
      have h0 : ∫ y : UnitSphere2, |f y| ∂sphereSurfaceMeasure = 0 := by linarith [hL1_eq]
      rw [integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
        hf_int.abs] at h0
      filter_upwards [h0] with y hy
      exact abs_eq_zero.mp hy
    have hzero_int :
        (∫ y : UnitSphere2,
          f y / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖
          ∂sphereSurfaceMeasure) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae_zero] with y hy
      simp [hy]
    change |∫ y : UnitSphere2,
        f y / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖
        ∂sphereSurfaceMeasure| ≤ 2 * Real.sqrt (2 * Real.pi) * Real.sqrt (L_inf * L_1)
    rw [hzero_int, abs_zero, hL1_zero, mul_zero, Real.sqrt_zero, mul_zero]
  · have hL1_pos : 0 < L_1 := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hL1_zero)
    have hLinf_pos : 0 < L_inf := by nlinarith [Real.pi_pos]
    let s : ℝ := Real.sqrt (L_1 / (2 * Real.pi * L_inf))
    have hs0 : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have hs2 : s ≤ 2 := by
      have hle : L_1 / (2 * Real.pi * L_inf) ≤ 4 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [Real.pi_pos]
      calc
        s ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by linarith)
        _ = 2 := Real.sqrt_sq (by norm_num)
    let B : Set UnitSphere2 :=
      {y : UnitSphere2 |
        ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ < s}
    have hB_meas : MeasurableSet B :=
      isOpen_lt (by fun_prop) continuous_const |>.measurableSet
    have hint_inv :
        Integrable
          (fun y : UnitSphere2 ↦
            1 / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖)
          sphereSurfaceMeasure :=
      integrable_inv_norm x
    have hint_abs :
        Integrable
          (fun y : UnitSphere2 ↦
            |f y| / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖)
          sphereSurfaceMeasure := by
      refine Integrable.mono' (hint_inv.const_mul L_inf)
        ((continuous_abs.measurable.comp hf).div (by fun_prop)).aestronglyMeasurable ?_
      filter_upwards [hae_bdd] with y hy
      rw [Real.norm_eq_abs, abs_div, abs_abs, abs_norm, div_eq_mul_inv, one_div]
      exact mul_le_mul_of_nonneg_right hy (inv_nonneg.mpr (norm_nonneg _))
    have hsplit :
        (∫ y : UnitSphere2,
          |f y| / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖
          ∂sphereSurfaceMeasure) =
        (∫ y in B,
          |f y| / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖
          ∂sphereSurfaceMeasure) +
        (∫ y in Bᶜ,
          |f y| / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖
          ∂sphereSurfaceMeasure) :=
      (integral_add_compl hB_meas hint_abs).symm
    have hcap_est :
        (∫ y in B,
          |f y| / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖
          ∂sphereSurfaceMeasure) ≤
        2 * Real.pi * s * L_inf := by
      rw [← integral_indicator hB_meas]
      calc
        ∫ y : UnitSphere2,
            B.indicator
              (fun y ↦ |f y| / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖) y
            ∂sphereSurfaceMeasure
          ≤ ∫ y : UnitSphere2,
              L_inf *
                B.indicator
                  (fun y ↦ 1 / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖) y
              ∂sphereSurfaceMeasure := by
            refine integral_mono_ae (hint_abs.indicator hB_meas)
              ((hint_inv.indicator hB_meas).const_mul L_inf) ?_
            filter_upwards [hae_bdd] with y hy
            by_cases hyB : y ∈ B
            · rw [Set.indicator_of_mem hyB, Set.indicator_of_mem hyB, div_eq_mul_inv, one_div]
              nlinarith [inv_nonneg.mpr (norm_nonneg ((x : EuclideanSpace ℝ (Fin 3)) - y))]
            · simp [hyB]
        _ = L_inf * (2 * Real.pi * s) := by
            rw [integral_const_mul, integral_inv_norm_ball x hs0 hs2]
        _ = 2 * Real.pi * s * L_inf := by ring
    have hout_est :
        (∫ y in Bᶜ,
          |f y| / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖
          ∂sphereSurfaceMeasure) ≤
        L_1 / s := by
      rw [← integral_indicator hB_meas.compl]
      calc
        ∫ y : UnitSphere2,
            Bᶜ.indicator
              (fun y ↦ |f y| / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖) y
            ∂sphereSurfaceMeasure
          ≤ ∫ y : UnitSphere2, |f y| / s ∂sphereSurfaceMeasure := by
            refine integral_mono_ae (hint_abs.indicator hB_meas.compl)
              (hf_int.abs.div_const s) ?_
            filter_upwards with y
            by_cases hyBc : y ∈ Bᶜ
            · rw [Set.indicator_of_mem hyBc]
              have hge : s ≤ ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ :=
                not_lt.mp hyBc
              exact div_le_div_of_nonneg_left (abs_nonneg _) hs0 hge
            · rw [Set.indicator_of_notMem hyBc]
              exact div_nonneg (abs_nonneg _) hs0.le
        _ = L_1 / s := by
            rw [integral_div, hL1_eq]
    have hopt : 2 * Real.pi * s * L_inf + L_1 / s =
        2 * Real.sqrt (2 * Real.pi) * Real.sqrt (L_inf * L_1) := by
      have hsq : s ^ 2 = L_1 / (2 * Real.pi * L_inf) := Real.sq_sqrt (by positivity)
      have hs_ne : s ≠ 0 := hs0.ne'
      have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hLinf_ne : L_inf ≠ 0 := hLinf_pos.ne'
      have hsq_mul : 2 * Real.pi * L_inf * s ^ 2 = L_1 := by
        rw [hsq]; field_simp [hpi_ne, hLinf_ne]
      have h1 : 2 * Real.pi * s * L_inf + L_1 / s = 4 * Real.pi * L_inf * s := by
        field_simp [hs_ne]
        linarith
      rw [h1]
      have hsqrt_prod :
          Real.sqrt (2 * Real.pi) * Real.sqrt (L_inf * L_1) = 2 * Real.pi * L_inf * s := by
        have hsq_eq :
            (Real.sqrt (2 * Real.pi) * Real.sqrt (L_inf * L_1)) ^ 2 =
            (2 * Real.pi * L_inf * s) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          calc
            2 * Real.pi * (L_inf * L_1)
              = 2 * Real.pi * (L_inf * (2 * Real.pi * L_inf * s ^ 2)) := by rw [hsq_mul]
            _ = (2 * Real.pi * L_inf * s) ^ 2 := by ring
        have hnonneg1 : 0 ≤ Real.sqrt (2 * Real.pi) * Real.sqrt (L_inf * L_1) := by positivity
        have hnonneg2 : 0 ≤ 2 * Real.pi * L_inf * s := by positivity
        nlinarith [sq_nonneg (Real.sqrt (2 * Real.pi) * Real.sqrt (L_inf * L_1) -
          2 * Real.pi * L_inf * s)]
      linarith
    have hnorm_le :
        |∫ y : UnitSphere2,
          f y / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖
          ∂sphereSurfaceMeasure| ≤
        ∫ y : UnitSphere2,
          ‖f y / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖‖
          ∂sphereSurfaceMeasure := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun y : UnitSphere2 ↦
          f y / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖)
        (μ := sphereSurfaceMeasure)
    change |∫ y : UnitSphere2,
        f y / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖
        ∂sphereSurfaceMeasure| ≤ 2 * Real.sqrt (2 * Real.pi) * Real.sqrt (L_inf * L_1)
    calc
      |∫ y : UnitSphere2,
          f y / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖
          ∂sphereSurfaceMeasure|
        ≤ ∫ y : UnitSphere2,
            ‖f y / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖‖
            ∂sphereSurfaceMeasure := hnorm_le
      _ = ∫ y : UnitSphere2,
            |f y| / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖
            ∂sphereSurfaceMeasure := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
          dsimp only
          rw [Real.norm_eq_abs, abs_div, abs_norm]
      _ ≤ 2 * Real.pi * s * L_inf + L_1 / s := by linarith [hsplit, hcap_est, hout_est]
      _ = 2 * Real.sqrt (2 * Real.pi) * Real.sqrt (L_inf * L_1) := hopt

lemma integral_inv_norm_le (x : UnitSphere2) :
    (∫ y : UnitSphere2,
      1 / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖
      ∂sphereSurfaceMeasure) ≤ 4 * Real.pi * Real.sqrt 2 := by
  have hmu_ne : sphereSurfaceMeasure ≠ 0 := by
    intro h
    have hu := sphereSurfaceMeasure_univ
    rw [h] at hu
    simp only [FunLike.coe_zero, Pi.zero_apply] at hu
    have h4pi : (0 : ℝ) < 4 * Real.pi := by positivity
    have hpos_enn : (0 : ENNReal) < ENNReal.ofReal (4 * Real.pi) := ENNReal.ofReal_pos.mpr h4pi
    rw [← hu] at hpos_enn
    exact lt_irrefl 0 hpos_enn
  have htop : (eLpNorm (fun _ : UnitSphere2 ↦ (1 : ℝ)) ∞ sphereSurfaceMeasure).toReal = 1 := by
    rw [eLpNorm_const (c := (1 : ℝ)) (p := ∞) ENNReal.top_ne_zero hmu_ne]
    simp
  have hone :
      (eLpNorm (fun _ : UnitSphere2 ↦ (1 : ℝ)) 1 sphereSurfaceMeasure).toReal = 4 * Real.pi := by
    rw [eLpNorm_const (c := (1 : ℝ)) (p := 1) one_ne_zero hmu_ne, sphereSurfaceMeasure_univ]
    simp [Real.pi_pos.le]
  have htop_ne : eLpNorm (fun _ : UnitSphere2 ↦ (1 : ℝ)) ∞ sphereSurfaceMeasure ≠ ⊤ := by
    rw [eLpNorm_const (c := (1 : ℝ)) (p := ∞) ENNReal.top_ne_zero hmu_ne]
    simp
  have h1 := chordalInvConv_norm_le (f := fun _ : UnitSphere2 ↦ (1 : ℝ)) measurable_const
    htop_ne x
  have hnonneg :
      0 ≤ ∫ y : UnitSphere2,
        (1 : ℝ) / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖
        ∂sphereSurfaceMeasure :=
    integral_nonneg fun _ ↦ by positivity
  rw [abs_of_nonneg hnonneg, htop, hone] at h1
  calc
    (∫ y : UnitSphere2,
        1 / ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖
        ∂sphereSurfaceMeasure)
      ≤ 2 * Real.sqrt (2 * Real.pi) * Real.sqrt (1 * (4 * Real.pi)) := h1
    _ = 4 * Real.pi * Real.sqrt 2 := by
        rw [one_mul]
        have hsq_eq :
            (2 * Real.sqrt (2 * Real.pi) * Real.sqrt (4 * Real.pi)) ^ 2 =
            (4 * Real.pi * Real.sqrt 2) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
            Real.sq_sqrt (by positivity)]
          ring
        have hnonneg1 : 0 ≤ 2 * Real.sqrt (2 * Real.pi) * Real.sqrt (4 * Real.pi) := by positivity
        have hnonneg2 : 0 ≤ 4 * Real.pi * Real.sqrt 2 := by positivity
        nlinarith [sq_nonneg (2 * Real.sqrt (2 * Real.pi) * Real.sqrt (4 * Real.pi) -
          4 * Real.pi * Real.sqrt 2)]

/-! ### 3. Differentiation of `G[ω]` Along `C¹` Curves -/

private lemma hasDerivAt_regGreen {γ : ℝ → UnitSphere2} {γ' : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ s, HasDerivAt (fun t ↦ (γ t : EuclideanSpace ℝ (Fin 3))) (γ' s) s)
    {ε : ℝ} (hε : ε ≠ 0) (s : ℝ) (y : UnitSphere2) :
    HasDerivAt
      (fun t : ℝ ↦
        (1 / (4 * Real.pi)) *
            Real.log
              (‖(γ t : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 + ε ^ 2) -
          Real.log 2 / (2 * Real.pi) - Real.log 2 / (4 * Real.pi))
      ((1 / (2 * Real.pi)) *
        (⟪(γ s : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)), γ' s⟫_ℝ /
          (‖(γ s : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 + ε ^ 2)))
      s := by
  have hdiff :
      HasDerivAt (fun t ↦ (γ t : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)))
        (γ' s) s := (hγ s).sub_const _
  have hnsq :
      HasDerivAt (fun t ↦ ‖(γ t : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2)
        (2 * ⟪(γ s : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)), γ' s⟫_ℝ) s := by
    have hinner := hdiff.inner ℝ hdiff
    have heq : (fun t ↦ ⟪(γ t : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)),
        (γ t : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))⟫_ℝ) =
        fun t ↦ ‖(γ t : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 := by
      ext t; exact real_inner_self_eq_norm_sq _
    rw [heq] at hinner
    refine hinner.congr_deriv ?_
    rw [real_inner_comm]
    ring
  have hden_pos :
      0 < ‖(γ s : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 + ε ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hε)
  have hlog :
      HasDerivAt
        (fun t ↦
          Real.log
            (‖(γ t : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 + ε ^ 2))
        ((2 * ⟪(γ s : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)), γ' s⟫_ℝ) /
          (‖(γ s : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 + ε ^ 2)) s :=
    (hnsq.add_const (ε ^ 2)).log hden_pos.ne'
  refine (((hlog.const_mul (1 / (4 * Real.pi))).sub_const _).sub_const _).congr_deriv ?_
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi_ne, hden_pos.ne']
  ring

private lemma kernel_deriv_pointwise_le {w v : EuclideanSpace ℝ (Fin 3)} {ε c M : ℝ}
    (hv : ‖v‖ ≤ 1) (hc : |c| ≤ M) (hw : 0 < ‖w‖) :
    |(1 / (2 * Real.pi)) * (⟪w, v⟫_ℝ / (‖w‖ ^ 2 + ε ^ 2)) * c| ≤
      (M / (2 * Real.pi)) * (1 / ‖w‖) := by
  rw [abs_mul, abs_mul, abs_div, abs_div, abs_one,
    abs_of_pos (by positivity : 0 < 2 * Real.pi),
    abs_of_pos (add_pos_of_pos_of_nonneg (sq_pos_of_pos hw) (sq_nonneg ε))]
  have hcs : |⟪w, v⟫_ℝ| ≤ ‖w‖ := by
    calc
      |⟪w, v⟫_ℝ| ≤ ‖w‖ * ‖v‖ := abs_real_inner_le_norm w v
      _ ≤ ‖w‖ * 1 := mul_le_mul_of_nonneg_left hv hw.le
      _ = ‖w‖ := mul_one _
  have hden_ge : ‖w‖ ^ 2 ≤ ‖w‖ ^ 2 + ε ^ 2 := by linarith [sq_nonneg ε]
  have hfrac : ‖w‖ / (‖w‖ ^ 2 + ε ^ 2) ≤ 1 / ‖w‖ := by
    calc
      ‖w‖ / (‖w‖ ^ 2 + ε ^ 2) ≤ ‖w‖ / ‖w‖ ^ 2 :=
        div_le_div_of_nonneg_left hw.le (sq_pos_of_pos hw) hden_ge
      _ = 1 / ‖w‖ := by field_simp [hw.ne']
  calc
    1 / (2 * Real.pi) * (|⟪w, v⟫_ℝ| / (‖w‖ ^ 2 + ε ^ 2)) * |c|
      ≤ 1 / (2 * Real.pi) * (1 / ‖w‖) * M :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left
            (le_trans (div_le_div_of_nonneg_right hcs
              (add_pos_of_pos_of_nonneg (sq_pos_of_pos hw) (sq_nonneg ε)).le) hfrac)
            (by positivity))
          hc (abs_nonneg _) (by positivity)
    _ = (M / (2 * Real.pi)) * (1 / ‖w‖) := by ring

/-- Differentiation under the integral sign for `s ↦ streamFunction ω (γ s)` along any `C¹` curve
`γ : ℝ → UnitSphere2` with unit-bounded speed `‖γ' s‖ ≤ 1`. -/
theorem hasDerivAt_streamFunction_curve {ω : UnitSphere2 → ℝ} (hω : Measurable ω)
    (hω_top : eLpNorm ω ∞ sphereSurfaceMeasure ≠ ⊤)
    {γ : ℝ → UnitSphere2} {γ' : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ s, HasDerivAt (fun t ↦ (γ t : EuclideanSpace ℝ (Fin 3))) (γ' s) s)
    (hγ'_cont : Continuous γ') (hγ'_bdd : ∀ s, ‖γ' s‖ ≤ 1) (s₀ : ℝ) :
    HasDerivAt (fun s ↦ streamFunction ω (γ s))
      ((1 / (2 * Real.pi)) *
        ∫ y : UnitSphere2,
          (⟪(γ s₀ : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)), γ' s₀⟫_ℝ /
            ‖(γ s₀ : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2) * ω y
          ∂sphereSurfaceMeasure)
      s₀ := by
  let M : ℝ := (eLpNorm ω ∞ sphereSurfaceMeasure).toReal
  have hae_bdd : ∀ᵐ y ∂sphereSurfaceMeasure, |ω y| ≤ M :=
    ae_abs_le_eLpNorm_top_toReal hω hω_top
  have hγ_cont : Continuous fun s ↦ (γ s : EuclideanSpace ℝ (Fin 3)) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hγ s).continuousAt
  let kReg : ℝ → ℝ → UnitSphere2 → ℝ := fun ε s y ↦
    ((1 / (4 * Real.pi)) *
        Real.log
          (‖(γ s : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 + ε ^ 2) -
      Real.log 2 / (2 * Real.pi) - Real.log 2 / (4 * Real.pi)) * ω y
  let dkReg : ℝ → ℝ → UnitSphere2 → ℝ := fun ε s y ↦
    ((1 / (2 * Real.pi)) *
      (⟪(γ s : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)), γ' s⟫_ℝ /
        (‖(γ s : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 + ε ^ 2))) * ω y
  let dk0 : ℝ → UnitSphere2 → ℝ := fun s y ↦
    ((1 / (2 * Real.pi)) *
      (⟪(γ s : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)), γ' s⟫_ℝ /
        ‖(γ s : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2)) * ω y
  let FReg : ℝ → ℝ → ℝ := fun ε s ↦ ∫ y : UnitSphere2, kReg ε s y ∂sphereSurfaceMeasure
  let GReg : ℝ → ℝ → ℝ := fun ε s ↦ ∫ y : UnitSphere2, dkReg ε s y ∂sphereSurfaceMeasure
  let G0 : ℝ → ℝ := fun s ↦
    (1 / (2 * Real.pi)) * ∫ y : UnitSphere2,
      (⟪(γ s : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)), γ' s⟫_ℝ /
        ‖(γ s : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2) * ω y
      ∂sphereSurfaceMeasure
  have hdkReg_bound : ∀ {ε : ℝ} (hε : 0 < ε) (s : ℝ),
      ∀ᵐ y ∂sphereSurfaceMeasure, ‖dkReg ε s y‖ ≤ M / (2 * Real.pi * ε) := by
    intro ε hε s
    filter_upwards [hae_bdd] with y hy
    dsimp only [dkReg]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_div, abs_one,
      abs_of_pos (by positivity : 0 < 2 * Real.pi),
      abs_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε))]
    set d : ℝ := ‖(γ s : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖
    have hcs : |⟪(γ s : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)), γ' s⟫_ℝ| ≤ d :=
      le_trans (abs_real_inner_le_norm _ _)
        (by simpa using mul_le_mul_of_nonneg_left (hγ'_bdd s) (norm_nonneg _))
    have hfrac : d / (d ^ 2 + ε ^ 2) ≤ 1 / ε := by
      rw [div_le_div_iff₀ (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)) hε]
      nlinarith [sq_nonneg (d - ε), norm_nonneg ((γ s : EuclideanSpace ℝ (Fin 3)) - y)]
    calc
      1 / (2 * Real.pi) *
          (|⟪(γ s : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)), γ' s⟫_ℝ| /
            (d ^ 2 + ε ^ 2)) * |ω y|
        ≤ 1 / (2 * Real.pi) * (1 / ε) * M :=
          mul_le_mul (mul_le_mul_of_nonneg_left
            (le_trans (div_le_div_of_nonneg_right hcs
              (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)).le) hfrac)
            (by positivity)) hy (abs_nonneg _) (by positivity)
      _ = M / (2 * Real.pi * ε) := by ring
  have hFReg_deriv : ∀ {ε : ℝ} (hε : 0 < ε) (s : ℝ), HasDerivAt (FReg ε) (GReg ε s) s := by
    intro ε hε s
    have hmeas_k : ∀ t, AEStronglyMeasurable (kReg ε t) sphereSurfaceMeasure := fun t ↦
      ((Measurable.mul (by fun_prop) hω)).aestronglyMeasurable
    have hint_k : Integrable (kReg ε s) sphereSurfaceMeasure := by
      refine Integrable.of_bound (hmeas_k s)
        (((1 / (4 * Real.pi)) * max (|Real.log (ε ^ 2)|) (|Real.log (4 + ε ^ 2)|) +
          Real.log 2 / (2 * Real.pi) + Real.log 2 / (4 * Real.pi)) * M) ?_
      filter_upwards [hae_bdd] with y hy
      dsimp only [kReg]
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul ?_ hy (abs_nonneg _) (by positivity)
      have hd2 := chordal_norm_le_two (γ s) y
      have harg_ge : ε ^ 2 ≤
          ‖(γ s : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 + ε ^ 2 := by
        linarith [sq_nonneg ‖(γ s : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖]
      have harg_le :
          ‖(γ s : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 + ε ^ 2 ≤
          4 + ε ^ 2 := by
        nlinarith [norm_nonneg ((γ s : EuclideanSpace ℝ (Fin 3)) - y)]
      have hlog_abs :
          |Real.log
            (‖(γ s : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 + ε ^ 2)| ≤
          max (|Real.log (ε ^ 2)|) (|Real.log (4 + ε ^ 2)|) := by
        rw [abs_le]
        constructor
        · have h1 := Real.log_le_log (sq_pos_of_pos hε) harg_ge
          linarith [neg_abs_le (Real.log (ε ^ 2)),
            le_max_left (|Real.log (ε ^ 2)|) (|Real.log (4 + ε ^ 2)|)]
        · have h2 := Real.log_le_log
            (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)) harg_le
          linarith [le_abs_self (Real.log (4 + ε ^ 2)),
            le_max_right (|Real.log (ε ^ 2)|) (|Real.log (4 + ε ^ 2)|)]
      have hp : 0 ≤ Real.log 2 / (2 * Real.pi) := by positivity
      have hq : 0 ≤ Real.log 2 / (4 * Real.pi) := by positivity
      have hr : 0 ≤ 1 / (4 * Real.pi) := by positivity
      have htri1 := abs_sub ((1 / (4 * Real.pi)) *
        Real.log
          (‖(γ s : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 + ε ^ 2) -
        Real.log 2 / (2 * Real.pi)) (Real.log 2 / (4 * Real.pi))
      have htri2 := abs_sub ((1 / (4 * Real.pi)) *
        Real.log
          (‖(γ s : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 + ε ^ 2))
        (Real.log 2 / (2 * Real.pi))
      rw [abs_of_nonneg hq] at htri1
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (4 * Real.pi)),
        abs_of_nonneg hp] at htri2
      nlinarith
    have hmeas_dk : AEStronglyMeasurable (dkReg ε s) sphereSurfaceMeasure :=
      (Measurable.mul (by fun_prop) hω).aestronglyMeasurable
    have hdiff_pt : ∀ᵐ y ∂sphereSurfaceMeasure, ∀ t ∈ Metric.ball s 1,
        HasDerivAt (fun r ↦ kReg ε r y) (dkReg ε t y) t := by
      filter_upwards with y t _
      exact (hasDerivAt_regGreen hγ hε.ne' t y).mul_const (ω y)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s zero_lt_one)
      (Eventually.of_forall hmeas_k) hint_k hmeas_dk
      (by
        filter_upwards [hae_bdd] with y hy t _
        have h1 : ‖dkReg ε t y‖ ≤ M / (2 * Real.pi * ε) := by
          dsimp only [dkReg]
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_div, abs_one,
            abs_of_pos (by positivity : 0 < 2 * Real.pi),
            abs_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε))]
          set d : ℝ := ‖(γ t : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖
          have hcs :
              |⟪(γ t : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)), γ' t⟫_ℝ| ≤ d :=
            le_trans (abs_real_inner_le_norm _ _)
              (by simpa using mul_le_mul_of_nonneg_left (hγ'_bdd t) (norm_nonneg _))
          have hfrac : d / (d ^ 2 + ε ^ 2) ≤ 1 / ε := by
            rw [div_le_div_iff₀ (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)) hε]
            nlinarith [sq_nonneg (d - ε), norm_nonneg ((γ t : EuclideanSpace ℝ (Fin 3)) - y)]
          calc
            1 / (2 * Real.pi) *
                (|⟪(γ t : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)), γ' t⟫_ℝ| /
                  (d ^ 2 + ε ^ 2)) * |ω y|
              ≤ 1 / (2 * Real.pi) * (1 / ε) * M :=
                mul_le_mul (mul_le_mul_of_nonneg_left
                  (le_trans (div_le_div_of_nonneg_right hcs
                    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)).le) hfrac)
                  (by positivity)) hy (abs_nonneg _) (by positivity)
            _ = M / (2 * Real.pi * ε) := by ring
        exact h1)
      (integrable_const (M / (2 * Real.pi * ε))) hdiff_pt).2
  have hGReg_cont : ∀ {ε : ℝ} (hε : 0 < ε), Continuous (GReg ε) := by
    intro ε hε
    refine continuous_of_dominated
      (fun t ↦ (Measurable.mul (by fun_prop) hω).aestronglyMeasurable)
      (fun t ↦ hdkReg_bound hε t)
      (integrable_const (M / (2 * Real.pi * ε)))
      (Filter.Eventually.of_forall fun y ↦ ?_)
    have hden_ne : ∀ t,
        ‖(γ t : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 + ε ^ 2 ≠ 0 :=
      fun t ↦ (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)).ne'
    dsimp only [dkReg]
    fun_prop (disch := exact hden_ne _)
  let eps : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have heps_pos : ∀ n, 0 < eps n := fun n ↦ by dsimp only [eps]; positivity
  have heps_le_one : ∀ n, eps n ≤ 1 := fun n ↦ by
    dsimp only [eps]
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have heps_tendsto : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hF_tendsto :
      ∀ t : ℝ, Tendsto (fun n ↦ FReg (eps n) t) atTop (𝓝 (streamFunction ω (γ t))) := by
    intro t
    rw [streamFunction_def]
    let bound : UnitSphere2 → ℝ := fun y ↦ (|greenKernel (γ t) y| + 2) * M
    have hbound_int : Integrable bound sphereSurfaceMeasure :=
      ((integrable_greenKernel (γ t)).abs.add (integrable_const 2)).mul_const M
    refine tendsto_integral_of_dominated_convergence bound
      (fun n ↦ (Measurable.mul (by fun_prop) hω).aestronglyMeasurable) hbound_int
      (fun n ↦ ?_) ?_
    · filter_upwards [hae_bdd,
        compl_mem_ae_iff.mpr (sphereSurfaceMeasure_singleton (γ t))] with y hy hyne
      rw [mem_compl_iff, mem_singleton_iff] at hyne
      have hd_pos : 0 < ‖(γ t : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hyne (Subtype.ext h.symm))
      have hd_le := chordal_norm_le_two (γ t) y
      dsimp only [kReg, bound]
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul ?_ hy (abs_nonneg _) (by positivity)
      set d : ℝ := ‖(γ t : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖
      have hlog_ge : 2 * Real.log d ≤ Real.log (d ^ 2 + (eps n) ^ 2) := by
        have hlp : Real.log (d ^ 2) = 2 * Real.log d := by rw [Real.log_pow]; push_cast; ring
        rw [← hlp]
        exact Real.log_le_log (sq_pos_of_pos hd_pos) (by linarith [sq_nonneg (eps n)])
      have harg_le5 : d ^ 2 + (eps n) ^ 2 ≤ 5 := by
        have hd2 : d ^ 2 ≤ 4 := by
          nlinarith
            [norm_nonneg ((γ t : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)))]
        have he2 : (eps n) ^ 2 ≤ 1 := by nlinarith [heps_pos n, heps_le_one n]
        linarith
      have hlog_le : Real.log (d ^ 2 + (eps n) ^ 2) ≤ Real.log 5 :=
        Real.log_le_log
          (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (heps_pos n))) harg_le5
      have hgreen_rel :
          (1 / (4 * Real.pi)) * (2 * Real.log d) -
            Real.log 2 / (2 * Real.pi) - Real.log 2 / (4 * Real.pi) =
          greenKernel (γ t) y := by
        rw [greenKernel_def, Real.log_div hd_pos.ne' two_ne_zero]; ring
      have hlog5 : Real.log 5 ≤ 4 * Real.pi := by
        have h1 : Real.log 5 ≤ 5 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
        nlinarith [Real.pi_gt_three]
      rw [abs_le]
      constructor
      · have hlow : greenKernel (γ t) y ≤
            (1 / (4 * Real.pi)) * Real.log (d ^ 2 + (eps n) ^ 2) -
              Real.log 2 / (2 * Real.pi) - Real.log 2 / (4 * Real.pi) := by
          rw [← hgreen_rel]
          gcongr
        linarith [neg_abs_le (greenKernel (γ t) y)]
      · have hp1 : (1 / (4 * Real.pi)) * Real.log (d ^ 2 + (eps n) ^ 2) ≤ 1 := by
          rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
          linarith
        have hp2 : 0 ≤ Real.log 2 / (2 * Real.pi) := by positivity
        have hp3 : 0 ≤ Real.log 2 / (4 * Real.pi) := by positivity
        linarith [abs_nonneg (greenKernel (γ t) y)]
    · filter_upwards [compl_mem_ae_iff.mpr (sphereSurfaceMeasure_singleton (γ t))] with y hyne
      rw [mem_compl_iff, mem_singleton_iff] at hyne
      have hd_pos : 0 < ‖(γ t : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hyne (Subtype.ext h.symm))
      dsimp only [kReg]
      rw [greenKernel_def]
      have harg_tendsto :
          Tendsto
            (fun n ↦
              ‖(γ t : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 + (eps n) ^ 2)
            atTop
            (𝓝 (‖(γ t : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2)) := by
        simpa using tendsto_const_nhds.add (heps_tendsto.pow 2)
      have hlog_tendsto :=
        (Real.continuousAt_log (sq_pos_of_pos hd_pos).ne').tendsto.comp harg_tendsto
      have hlim :
          ((1 / (4 * Real.pi)) *
              Real.log (‖(γ t : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2) -
            Real.log 2 / (2 * Real.pi) - Real.log 2 / (4 * Real.pi)) * ω y =
          ((1 / (2 * Real.pi)) *
            Real.log (‖(γ t : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ / 2) -
            Real.log 2 / (4 * Real.pi)) * ω y := by
        rw [Real.log_pow, Real.log_div hd_pos.ne' two_ne_zero]; push_cast; ring
      rw [← hlim]
      exact (((hlog_tendsto.const_mul (1 / (4 * Real.pi))).sub_const _).sub_const _).mul_const _
  have hG_tendsto : ∀ t : ℝ, Tendsto (fun n ↦ GReg (eps n) t) atTop (𝓝 (G0 t)) := by
    intro t
    dsimp only [GReg, G0]
    rw [← integral_const_mul]
    let bound : UnitSphere2 → ℝ := fun y ↦
      (M / (2 * Real.pi)) *
        (1 / ‖(γ t : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖)
    refine tendsto_integral_of_dominated_convergence bound
      (fun n ↦ (Measurable.mul (by fun_prop) hω).aestronglyMeasurable)
      ((integrable_inv_norm (γ t)).const_mul _)
      (fun n ↦ ?_) ?_
    · filter_upwards [hae_bdd,
        compl_mem_ae_iff.mpr (sphereSurfaceMeasure_singleton (γ t))] with y hy hyne
      rw [mem_compl_iff, mem_singleton_iff] at hyne
      have hd_pos : 0 < ‖(γ t : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hyne (Subtype.ext h.symm))
      rw [Real.norm_eq_abs]
      exact kernel_deriv_pointwise_le (hγ'_bdd t) hy hd_pos
    · filter_upwards [compl_mem_ae_iff.mpr (sphereSurfaceMeasure_singleton (γ t))] with y hyne
      rw [mem_compl_iff, mem_singleton_iff] at hyne
      have hd_pos : 0 < ‖(γ t : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hyne (Subtype.ext h.symm))
      dsimp only [dkReg]
      have hden_tendsto :
          Tendsto
            (fun n ↦
              ‖(γ t : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 + (eps n) ^ 2)
            atTop
            (𝓝 (‖(γ t : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2)) := by
        simpa using tendsto_const_nhds.add (heps_tendsto.pow 2)
      have hdiv_tendsto :=
        (tendsto_const_nhds
          (x := ⟪(γ t : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)), γ' t⟫_ℝ)).div
          hden_tendsto (sq_pos_of_pos hd_pos).ne'
      have hlim2 :
          (1 / (2 * Real.pi)) *
            (⟪(γ t : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)), γ' t⟫_ℝ /
              ‖(γ t : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2) * ω y =
          (1 / (2 * Real.pi)) *
            ((⟪(γ t : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3)), γ' t⟫_ℝ /
              ‖(γ t : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2) * ω y) := by
        ring
      rw [← hlim2]
      exact ((hdiv_tendsto.const_mul (1 / (2 * Real.pi))).mul_const _)
  have hGReg_unif : ∀ n (t : ℝ), ‖GReg (eps n) t‖ ≤ 2 * Real.sqrt 2 * M := by
    intro n t
    dsimp only [GReg]
    calc
      ‖∫ y : UnitSphere2, dkReg (eps n) t y ∂sphereSurfaceMeasure‖
        ≤ ∫ y : UnitSphere2, ‖dkReg (eps n) t y‖ ∂sphereSurfaceMeasure :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : UnitSphere2,
            (M / (2 * Real.pi)) *
              (1 / ‖(γ t : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖)
            ∂sphereSurfaceMeasure := by
          refine integral_mono_ae
            (Integrable.of_bound ((Measurable.mul (by fun_prop) hω).norm.aestronglyMeasurable)
              (M / (2 * Real.pi * eps n))
              (by
                filter_upwards [hdkReg_bound (heps_pos n) t] with y hy
                simpa [Real.norm_eq_abs] using hy))
            ((integrable_inv_norm (γ t)).const_mul _) ?_
          filter_upwards [hae_bdd,
            compl_mem_ae_iff.mpr (sphereSurfaceMeasure_singleton (γ t))] with y hy hyne
          rw [mem_compl_iff, mem_singleton_iff] at hyne
          have hd_pos : 0 < ‖(γ t : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ :=
            norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hyne (Subtype.ext h.symm))
          rw [Real.norm_eq_abs]
          exact kernel_deriv_pointwise_le (hγ'_bdd t) hy hd_pos
      _ ≤ (M / (2 * Real.pi)) * (4 * Real.pi * Real.sqrt 2) := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (integral_inv_norm_le (γ t)) (by positivity)
      _ = 2 * Real.sqrt 2 * M := by field_simp [Real.pi_pos.ne']; ring
  have hftc_lim :
      ∀ s : ℝ, streamFunction ω (γ s) - streamFunction ω (γ s₀) = ∫ t in s₀..s, G0 t := by
    intro s
    have h1 : ∀ n, FReg (eps n) s - FReg (eps n) s₀ = ∫ t in s₀..s, GReg (eps n) t := fun n ↦
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hFReg_deriv (heps_pos n) t)
        ((hGReg_cont (heps_pos n)).intervalIntegrable s₀ s)).symm
    have hlhs : Tendsto (fun n ↦ FReg (eps n) s - FReg (eps n) s₀) atTop
        (𝓝 (streamFunction ω (γ s) - streamFunction ω (γ s₀))) :=
      (hF_tendsto s).sub (hF_tendsto s₀)
    have hrhs : Tendsto (fun n ↦ ∫ t in s₀..s, GReg (eps n) t) atTop (𝓝 (∫ t in s₀..s, G0 t)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ 2 * Real.sqrt 2 * M)
        (Eventually.of_forall fun n ↦ (hGReg_cont (heps_pos n)).aestronglyMeasurable)
        (Eventually.of_forall fun n ↦ Eventually.of_forall fun t _ ↦ hGReg_unif n t)
        intervalIntegrable_const (Eventually.of_forall fun t _ ↦ hG_tendsto t)
    exact tendsto_nhds_unique hlhs (by simpa only [h1] using hrhs)
  have hG0_cont : Continuous G0 := by
    rw [continuous_iff_continuousAt]
    intro t₀
    by_cases hM0 : M = 0
    · have hG0_zero : G0 = fun _ ↦ 0 := by
        ext t
        have h1 : ‖G0 t‖ ≤ 2 * Real.sqrt 2 * M :=
          le_of_tendsto (hG_tendsto t).norm (Eventually.of_forall fun n ↦ hGReg_unif n t)
        rw [hM0, mul_zero, norm_le_zero_iff] at h1
        exact h1
      rw [hG0_zero]
      exact continuousAt_const
    · have hM_pos : 0 < M := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hM0)
      rw [Metric.continuousAt_iff]
      intro ε hε
      let r : ℝ := min (1 / 2) (ε * Real.pi / (64 * M))
      have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
      have hr_bound : 4 * M * r ≤ ε / 4 := by
        have hle : r ≤ ε * Real.pi / (64 * M) := min_le_right (1 / 2) (ε * Real.pi / (64 * M))
        have h1 : 64 * M * r ≤ ε * Real.pi := by
          rw [le_div_iff₀ (by positivity)] at hle
          linarith
        nlinarith [Real.pi_lt_four]
      let B : Set UnitSphere2 :=
        {y : UnitSphere2 |
          ‖(γ t₀ : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ < r}
      have hB_meas : MeasurableSet B := isOpen_lt (by fun_prop) continuous_const |>.measurableSet
      have hint_dk0 : ∀ t, Integrable (dk0 t) sphereSurfaceMeasure := by
        intro t
        refine Integrable.mono' ((integrable_inv_norm (γ t)).const_mul (M / (2 * Real.pi)))
          ((Measurable.mul (by fun_prop) hω).aestronglyMeasurable) ?_
        filter_upwards [hae_bdd,
          compl_mem_ae_iff.mpr (sphereSurfaceMeasure_singleton (γ t))] with y hy hyne
        rw [mem_compl_iff, mem_singleton_iff] at hyne
        have hd_pos : 0 < ‖(γ t : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hyne (Subtype.ext h.symm))
        rw [Real.norm_eq_abs]
        simpa [dk0] using kernel_deriv_pointwise_le (ε := 0) (hγ'_bdd t) hy hd_pos
      let outInt : ℝ → ℝ := fun t ↦ ∫ y in Bᶜ, dk0 t y ∂sphereSurfaceMeasure
      have hout_cont : ContinuousAt outInt t₀ := by
        obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp (hγ_cont.continuousAt (x := t₀))
          (r / 2) (half_pos hr_pos)
        refine continuousAt_of_dominated (bound := fun _ ↦ (M / (2 * Real.pi)) * (2 / r))
          (Eventually.of_forall fun t ↦ (hint_dk0 t).aestronglyMeasurable.restrict)
          ?_ (integrable_const _) ?_
        · filter_upwards [Metric.ball_mem_nhds t₀ hδ₀_pos] with t ht
          rw [ae_restrict_iff' hB_meas.compl]
          filter_upwards [hae_bdd] with y hy hyBc
          have hge_r : r ≤ ‖(γ t₀ : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ :=
            not_lt.mp hyBc
          have hlt_half :
              ‖(γ t : EuclideanSpace ℝ (Fin 3)) - (γ t₀ : EuclideanSpace ℝ (Fin 3))‖ < r / 2 :=
            hδ₀ ht
          have hge_half :
              r / 2 ≤ ‖(γ t : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ := by
            have htri :
                ‖(γ t₀ : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ≤
                ‖(γ t : EuclideanSpace ℝ (Fin 3)) - (γ t₀ : EuclideanSpace ℝ (Fin 3))‖ +
                ‖(γ t : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ := by
              rw [norm_sub_rev (γ t : EuclideanSpace ℝ (Fin 3)) (γ t₀ : EuclideanSpace ℝ (Fin 3))]
              exact norm_sub_le_norm_sub_add_norm_sub _ _ _
            linarith
          have hd_pos : 0 < ‖(γ t : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ :=
            lt_of_lt_of_le (half_pos hr_pos) hge_half
          rw [Real.norm_eq_abs]
          have h1 : |dk0 t y| ≤ (M / (2 * Real.pi)) *
              (1 / ‖(γ t : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖) := by
            simpa [dk0] using kernel_deriv_pointwise_le (ε := 0) (hγ'_bdd t) hy hd_pos
          have hinv :
              1 / ‖(γ t : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ≤ 2 / r := by
            rw [div_le_div_iff₀ hd_pos hr_pos]; linarith
          calc
            |dk0 t y| ≤ (M / (2 * Real.pi)) *
                (1 / ‖(γ t : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖) := h1
            _ ≤ (M / (2 * Real.pi)) * (2 / r) := by gcongr
        · rw [ae_restrict_iff' hB_meas.compl]
          filter_upwards with y hyBc
          have hge_r : r ≤ ‖(γ t₀ : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ :=
            not_lt.mp hyBc
          have hd_ne :
              ‖(γ t₀ : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 ≠ 0 :=
            (sq_pos_of_pos (lt_of_lt_of_le hr_pos hge_r)).ne'
          dsimp only [dk0]
          fun_prop (disch := exact hd_ne)
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp (hγ_cont.continuousAt (x := t₀))
        r hr_pos
      obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp hout_cont (ε / 2) (half_pos hε)
      refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun {t} ht ↦ ?_⟩
      have hG0_eq : ∀ s, G0 s = (∫ y in B, dk0 s y ∂sphereSurfaceMeasure) + outInt s := by
        intro s
        have hrew : G0 s = ∫ y : UnitSphere2, dk0 s y ∂sphereSurfaceMeasure := by
          dsimp only [G0, dk0]
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
          ring
        rw [hrew, ← integral_add_compl hB_meas (hint_dk0 s)]
      have hcap_est : ∀ s,
          ‖(γ s : EuclideanSpace ℝ (Fin 3)) - (γ t₀ : EuclideanSpace ℝ (Fin 3))‖ < r →
          |∫ y in B, dk0 s y ∂sphereSurfaceMeasure| ≤ 2 * M * r := by
        intro s hs_close
        let Bs : Set UnitSphere2 :=
          {y : UnitSphere2 |
            ‖(γ s : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ < 2 * r}
        have hB_sub : B ⊆ Bs := by
          intro y hy
          change ‖(γ s : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ < 2 * r
          have hy0 : ‖(γ t₀ : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ < r := hy
          calc
            ‖(γ s : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖
              ≤ ‖(γ s : EuclideanSpace ℝ (Fin 3)) - (γ t₀ : EuclideanSpace ℝ (Fin 3))‖ +
                ‖(γ t₀ : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ < r + r := add_lt_add hs_close hy0
            _ = 2 * r := by ring
        rw [← integral_indicator hB_meas]
        have hnorm_le :
            |∫ y : UnitSphere2, B.indicator (dk0 s) y ∂sphereSurfaceMeasure| ≤
            ∫ y : UnitSphere2, ‖B.indicator (dk0 s) y‖ ∂sphereSurfaceMeasure := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (B.indicator (dk0 s)) (μ := sphereSurfaceMeasure)
        calc
          |∫ y : UnitSphere2, B.indicator (dk0 s) y ∂sphereSurfaceMeasure|
            ≤ ∫ y : UnitSphere2, ‖B.indicator (dk0 s) y‖ ∂sphereSurfaceMeasure := hnorm_le
          _ ≤ ∫ y : UnitSphere2,
                (M / (2 * Real.pi)) *
                  Bs.indicator
                    (fun y ↦
                      1 / ‖(γ s : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖)
                    y
                ∂sphereSurfaceMeasure := by
              refine integral_mono_ae ((hint_dk0 s).indicator hB_meas).norm
                (((integrable_inv_norm (γ s)).indicator
                  (isOpen_lt (by fun_prop) continuous_const).measurableSet).const_mul _) ?_
              filter_upwards [hae_bdd,
                compl_mem_ae_iff.mpr (sphereSurfaceMeasure_singleton (γ s))] with y hy hyne
              rw [mem_compl_iff, mem_singleton_iff] at hyne
              by_cases hyB : y ∈ B
              · rw [Set.indicator_of_mem hyB, Set.indicator_of_mem (hB_sub hyB), Real.norm_eq_abs]
                have hd_pos :
                    0 < ‖(γ s : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ :=
                  norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hyne (Subtype.ext h.symm))
                simpa [dk0] using kernel_deriv_pointwise_le (ε := 0) (hγ'_bdd s) hy hd_pos
              · rw [Set.indicator_of_notMem hyB, norm_zero]
                exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ by positivity) _)
          _ = (M / (2 * Real.pi)) * (2 * Real.pi * (2 * r)) := by
              rw [integral_const_mul, integral_inv_norm_ball (γ s) (by positivity)
                (by linarith [min_le_left (1 / 2) (ε * Real.pi / (64 * M))])]
          _ = 2 * M * r := by field_simp [Real.pi_pos.ne']
      have hcap_t := hcap_est t (hδ₁ (lt_of_lt_of_le ht (min_le_left _ _)))
      have hcap_t0 := hcap_est t₀ (by simpa using hr_pos)
      have hout_diff : |outInt t - outInt t₀| < ε / 2 := by
        simpa [Real.dist_eq] using hδ₂ (lt_of_lt_of_le ht (min_le_right _ _))
      rw [Real.dist_eq, hG0_eq t, hG0_eq t₀]
      have h1 := abs_add_le
        ((∫ y in B, dk0 t y ∂sphereSurfaceMeasure) -
          (∫ y in B, dk0 t₀ y ∂sphereSurfaceMeasure))
        (outInt t - outInt t₀)
      have h2 := abs_sub
        (∫ y in B, dk0 t y ∂sphereSurfaceMeasure)
        (∫ y in B, dk0 t₀ y ∂sphereSurfaceMeasure)
      have heq :
          ((∫ y in B, dk0 t y ∂sphereSurfaceMeasure) + outInt t) -
            ((∫ y in B, dk0 t₀ y ∂sphereSurfaceMeasure) + outInt t₀) =
          ((∫ y in B, dk0 t y ∂sphereSurfaceMeasure) -
            (∫ y in B, dk0 t₀ y ∂sphereSurfaceMeasure)) + (outInt t - outInt t₀) := by ring
      rw [heq]
      linarith
  have hderiv_int : HasDerivAt (fun s ↦ ∫ t in s₀..s, G0 t) (G0 s₀) s₀ :=
    intervalIntegral.integral_hasDerivAt_right (hG0_cont.intervalIntegrable s₀ s₀)
      hG0_cont.stronglyMeasurable.stronglyMeasurableAtFilter hG0_cont.continuousAt
  have hcongr_fn : (fun s ↦ streamFunction ω (γ s)) =
      fun s ↦ streamFunction ω (γ s₀) + ∫ t in s₀..s, G0 t := by
    ext s; linarith [hftc_lim s]
  rw [hcongr_fn]
  have hres := hderiv_int.const_add (streamFunction ω (γ s₀))
  simpa only [zero_add] using hres

end Papers.arxiv_2505_12197
