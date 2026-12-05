/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Bayon, P. Fortuny Ayuso, P. J.
   Garcia-Nieto, J. A. Otero, P. M. Suarez, C. Tasis, "Mid-term bio-economic optimization of
   multi-species fisheries", arXiv:2501.09452, https://arxiv.org/abs/2501.09452v1, DOI:
   https://doi.org/10.1016/j.apm.2018.09.032. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09452.CyclicCoordinateAscent

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Counterexamples for Literal Unidimensional Coordinate Slices in Coupled Fisheries

Provides concrete, well-posed two-species competitive fishery counterexamples on genuine
`FisheryProblem 2` carriers establishing the statement discrepancies documented in
`## Formalization Notes` in `Papers/arxiv_2501_09452/README.md` for Section 3.1
(Definition 1 and `\label{Ucon}`):

1. **Loss of joint admissibility (`literal_coordMax_exits_admissibleSet`)**: an admissible
   strictly positive tent trajectory `errataExitPath` whose exact global maximizer `s₁* ≡ 2` of
   `literalUnidimProfit` on `literalUnidimSet` produces `coordUpdate errataExitPath 0 (fun _ ↦ 2)`
   violating species 2's harvest lower bound `h₂(t) ≥ 0` on `(0, 1/2)`.
2. **Strict profit decrease (`literal_coordMax_decreases_stateProfit`)**: an admissible strictly
   positive trajectory `errataDecreasePath` whose exact global maximizer `s₁* ≡ 2` on
   `literalUnidimSet` remains in `admissibleSet` after `coordUpdate`, yet strictly reduces total
   multi-species profit `stateProfit` because increased inter-species competition lowers species 2's
   sustainable harvest.

## Main declarations

- `Papers.arxiv_2501_09452.errataExitProblem`, `Papers.arxiv_2501_09452.errataExitPath`,
  `Papers.arxiv_2501_09452.literal_coordMax_exits_admissibleSet`.
- `Papers.arxiv_2501_09452.errataDecreaseProblem`,
  `Papers.arxiv_2501_09452.errataDecreasePath`,
  `Papers.arxiv_2501_09452.literal_coordMax_decreases_stateProfit`.

## Source correspondence

- `20180904-AMM-pesca.tex` (`arXiv:2501.09452`), Section 3.1:
  `\label{UFunct}`, Definition 1 (`literal_coordMax_exits_admissibleSet`,
  `literal_coordMax_decreases_stateProfit`).

## Formalization notes

Establishes the Section 3.1 statement discrepancies recorded in `## Formalization Notes` in
`Papers/arxiv_2501_09452/README.md` (Items 1a and 1b).
-/

@[expose] public section

namespace Papers.arxiv_2501_09452

open Dynamics MeasureTheory Set Filter

/-! ### Counterexamples to Definition 1 and Equation (27) -/

section SliceCounterexamples

private lemma ae_not_mem_finset (F : Finset ℝ) : ∀ᵐ t ∂volume, t ∉ (F : Set ℝ) := by
  rw [ae_iff]; simpa only [not_not, ofPred_mem_eq] using F.finite_toSet.measure_zero volume

private lemma min_tent_eq_left {t : ℝ} (ht : t ≤ 1 / 2) : min t (1 - t) = t :=
  min_eq_left (by linarith)

private lemma min_tent_eq_right {t : ℝ} (ht : 1 / 2 ≤ t) : min t (1 - t) = 1 - t :=
  min_eq_right (by linarith)

private lemma min_tent_mem_Icc {t : ℝ} (ht : t ∈ Icc 0 1) : min t (1 - t) ∈ Icc 0 (1 / 2) := by
  refine ⟨le_min ht.1 (by linarith [ht.2]), ?_⟩
  rcases le_total t (1 / 2) with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

private lemma isPiecewiseC1On_min_tent :
    TauCeti.IsPiecewiseC1On (fun t : ℝ ↦ min t (1 - t)) 0 1 := by
  have h1 := TauCeti.IsPiecewiseC1On.of_contDiffOn (a := (0 : ℝ)) (b := 1 / 2)
    contDiff_id.contDiffOn
  have h2 := TauCeti.IsPiecewiseC1On.of_contDiffOn (a := (1 / 2 : ℝ)) (b := 1)
    ((contDiff_const (c := (1 : ℝ))).sub contDiff_id).contDiffOn
  refine (h1.if_le h2 (by norm_num) (by norm_num) (by norm_num)).congr fun t _ ↦ ?_
  simp only [id_eq, min_def]; split_ifs <;> linarith

private lemma deriv_affine_tent_left (a c : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 (1 / 2)) :
    deriv (fun τ : ℝ ↦ a + c * min τ (1 - τ)) t = c := by
  have htent : HasDerivAt (fun τ : ℝ ↦ min τ (1 - τ)) 1 t :=
    (hasDerivAt_id' t).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds ht.2) fun _ hτ ↦ min_tent_eq_left hτ.le)
  convert ((hasDerivAt_const t a).fun_add (htent.const_mul c)).deriv using 1; ring

private lemma deriv_affine_tent_right (a c : ℝ) {t : ℝ} (ht : t ∈ Ioo (1 / 2) 1) :
    deriv (fun τ : ℝ ↦ a + c * min τ (1 - τ)) t = -c := by
  have hd : HasDerivAt (fun τ : ℝ ↦ 1 - τ) (-1) t := by
    simpa only [zero_sub] using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
  have htent := hd.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioi_mem_nhds ht.1) fun _ hτ ↦ min_tent_eq_right hτ.le)
  convert ((hasDerivAt_const t a).fun_add (htent.const_mul c)).deriv using 1; ring

private lemma intervalIntegrable_half_pieces {f g₁ g₂ : ℝ → ℝ} {F : Finset ℝ}
    (hg₁ : ContinuousOn g₁ (Icc 0 (1 / 2))) (hg₂ : ContinuousOn g₂ (Icc (1 / 2) 1))
    (h₁ : ∀ t ∈ Ioo 0 (1 / 2) \ (F : Set ℝ), f t = g₁ t)
    (h₂ : ∀ t ∈ Ioo (1 / 2) 1 \ (F : Set ℝ), f t = g₂ t) : IntervalIntegrable f volume 0 1 := by
  have hI1 : IntervalIntegrable f volume 0 (1 / 2) := by
    refine ((uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2) ▸ hg₁).intervalIntegrable).congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc, uIoc_of_le (by norm_num)]
    filter_upwards [ae_not_mem_finset (insert (1 / 2) F)] with t ht ht_Ioc
    exact (h₁ t ⟨⟨ht_Ioc.1, ht_Ioc.2.lt_of_ne fun h ↦
      ht (Finset.mem_coe.mpr (h ▸ Finset.mem_insert_self _ _))⟩,
      fun h ↦ ht (Finset.mem_coe.mpr (Finset.mem_insert_of_mem h))⟩).symm
  have hI2 : IntervalIntegrable f volume (1 / 2) 1 := by
    refine ((uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1) ▸ hg₂).intervalIntegrable).congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc, uIoc_of_le (by norm_num)]
    filter_upwards [ae_not_mem_finset (insert 1 F)] with t ht ht_Ioc
    exact (h₂ t ⟨⟨ht_Ioc.1, ht_Ioc.2.lt_of_ne fun h ↦
      ht (Finset.mem_coe.mpr (h ▸ Finset.mem_insert_self _ _))⟩,
      fun h ↦ ht (Finset.mem_coe.mpr (Finset.mem_insert_of_mem h))⟩).symm
  exact hI1.trans hI2

private lemma continuousOn_speciesRevenue_quad {p₀ : ℝ} {x h : ℝ → ℝ} {a b : ℝ}
    (hx : ContinuousOn x (Icc a b)) (hh : ContinuousOn h (Icc a b))
    (hx_nz : ∀ t ∈ Icc a b, x t ≠ 0) :
    ContinuousOn (fun t ↦ speciesRevenue p₀ 1 1 2 (x t) (h t) * Real.exp (-t)) (Icc a b) := by
  simp only [speciesRevenue_apply, Real.rpow_two, one_mul]
  exact (((continuousOn_const.mul hh).sub (hh.pow 2)).sub ((hh.pow 2).div hx hx_nz)).mul
    (Real.continuous_exp.comp continuous_neg).continuousOn

private lemma intervalIntegrable_of_bound_01 {f : ℝ → ℝ}
    (hf : AEMeasurable f (volume.restrict (Ioc 0 1))) (C : ℝ)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ C) : IntervalIntegrable f volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine IntegrableOn.of_bound measure_Ioc_lt_top hf.aestronglyMeasurable C ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards with t ht; exact (Real.norm_eq_abs _).le.trans (hb t (Ioc_subset_Icc_self ht))

private lemma errata_isWellPosed {P : FisheryProblem 2} (hT : P.horizon = 1) (hδ : P.δ = 1)
    (hr : ∀ i, P.bio.r i = 1) (hk : ∀ i, P.bio.k i = 4) (hp₀ : ∀ i, 0 < P.econ.p₀ i)
    (hp₁ : ∀ i, P.econ.p₁ i = 1) (hc : ∀ i, P.econ.c i = 1) (hα : ∀ i, P.econ.α i = 2)
    (hhMin : ∀ i, P.hMin i = 0) (hhMax : ∀ i, P.hMax i = 2) : P.IsWellPosed :=
  ⟨by norm_num [hT], by norm_num [hδ], fun i ↦ ⟨by norm_num [hr], by norm_num [hk]⟩,
    fun i ↦ ⟨hp₀ i, by norm_num [hp₁], by norm_num [hc], by norm_num [hα]⟩,
    fun i ↦ by norm_num [hα], fun i ↦ by norm_num [hhMin, hhMax]⟩

private lemma errata_species0_mem_box {P : FisheryProblem 2} (hT : P.horizon = 1)
    (hr0 : P.bio.r 0 = 1) (hk0 : P.bio.k 0 = 4) (hc₂0 : P.bio.c₂ 0 1 = 0)
    (hc₃0 : ∀ j k, P.bio.c₃ 0 j k = 0) (hhMin0 : P.hMin 0 = 0) (hhMax0 : P.hMax 0 = 2)
    {s : ℝ → EuclideanSpace ℝ (Fin 2)} (hs0 : ∀ t, s t 0 = 2 - (1 / 2) * min t (1 - t))
    {t : ℝ} (ht : t ∈ Ioo 0 P.horizon \ (({1 / 2} : Finset ℝ) : Set ℝ)) :
    P.hMin 0 ≤ inverseHarvestRate P.bio (s t) (deriv (fun τ ↦ s τ 0) t) 0 ∧
      inverseHarvestRate P.bio (s t) (deriv (fun τ ↦ s τ 0) t) 0 ≤ P.hMax 0 := by
  rw [hT] at ht
  have hfun : (fun τ ↦ s τ 0) = fun τ ↦ 2 + -(1 / 2) * min τ (1 - τ) := by
    ext τ; rw [hs0 τ]; ring
  rw [hfun]
  rcases lt_or_gt_of_ne (fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_singleton.mpr h))) with
    ht_lt | ht_gt
  · have ht_L : t ∈ Ioo 0 (1 / 2) := ⟨ht.1.1, ht_lt⟩
    rw [deriv_affine_tent_left 2 (-(1 / 2)) ht_L]
    simp only [inverseHarvestRate_apply, logisticGrowth_apply, speciesCoupling_apply,
      Finset.sum_filter, Fin.sum_univ_two, Fin.lt_def, hr0, hk0, hc₂0, hc₃0, hhMin0, hhMax0,
      hs0 t, min_tent_eq_left ht_lt.le]
    norm_num; constructor <;> nlinarith [ht_L.1, ht_L.2]
  · have ht_R : t ∈ Ioo (1 / 2) 1 := ⟨ht_gt, ht.1.2⟩
    rw [deriv_affine_tent_right 2 (-(1 / 2)) ht_R]
    simp only [inverseHarvestRate_apply, logisticGrowth_apply, speciesCoupling_apply,
      Finset.sum_filter, Fin.sum_univ_two, Fin.lt_def, hr0, hk0, hc₂0, hc₃0, hhMin0, hhMax0,
      hs0 t, min_tent_eq_right ht_gt.le]
    norm_num; constructor <;> nlinarith [ht_R.1, ht_R.2]

private lemma species0_lower_bound_pos {z : ℝ → ℝ} (hz1 : z 1 = 2)
    (hz_pw : TauCeti.IsPiecewiseC1On z 0 1) {F : Finset ℝ}
    (hF_lo : ∀ t ∈ Ioo 0 1 \ (F : Set ℝ), 0 ≤ z t * (1 - z t / 4) - deriv z t) :
    ∀ t ∈ Icc (0 : ℝ) 1, 2 * Real.exp (-1) ≤ z t := fun t ht ↦ by
  obtain ⟨F₀, hF₀⟩ := hz_pw.exists_finset_differentiableAt
  let w : ℝ → ℝ := fun τ ↦ Real.exp (-τ) * z τ
  have hw_cont : ContinuousOn w (uIcc t 1) := by
    rw [uIcc_of_le ht.2]
    exact (Real.continuous_exp.comp continuous_neg).continuousOn.mul
      ((uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hz_pw.continuousOn).mono
        (Icc_subset_Icc ht.1 le_rfl))
  have hw_deriv : ∀ τ ∈ Ioo (min t 1) (max t 1) \ ((F ∪ F₀ : Finset ℝ) : Set ℝ),
      HasDerivAt w (Real.exp (-τ) * (deriv z τ - z τ)) τ := fun τ hτ ↦ by
    rw [min_eq_left ht.2, max_eq_right ht.2] at hτ
    have hτ_01 : τ ∈ Ioo (min (0 : ℝ) 1) (max 0 1) \ (F₀ : Set ℝ) := by
      rw [min_eq_left zero_le_one, max_eq_right zero_le_one]
      exact ⟨⟨ht.1.trans_lt hτ.1.1, hτ.1.2⟩,
        fun h ↦ hτ.2 (Finset.mem_coe.mpr (Finset.mem_union_right F h))⟩
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-τ)) τ := by
      convert (hasDerivAt_id' τ).neg.exp using 1; simp
    convert hexp.fun_mul (hF₀ τ hτ_01).hasDerivAt using 1; ring
  have hsub := uIcc_subset_uIcc (mem_uIcc_of_le ht.1 ht.2) right_mem_uIcc
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset hw_cont hw_deriv
    (((hz_pw.intervalIntegrable_deriv.mono_set hsub).sub
      ((hz_pw.continuousOn.mono hsub).intervalIntegrable)).continuousOn_mul
        (Real.continuous_exp.comp continuous_neg).continuousOn)
  have hnonpos : ∫ τ in t..1, Real.exp (-τ) * (deriv z τ - z τ) ≤ 0 := by
    have hnonneg : 0 ≤ ∫ τ in t..1, -(Real.exp (-τ) * (deriv z τ - z τ)) := by
      refine intervalIntegral.integral_nonneg_of_ae_restrict ht.2
        ((ae_restrict_iff' measurableSet_Icc).mpr ?_)
      filter_upwards [ae_not_mem_finset (insert t (insert 1 (F ∪ F₀)))] with τ hτ hτ_Icc
      have hlo := hF_lo τ ⟨⟨ht.1.trans_lt (hτ_Icc.1.lt_of_ne' fun h ↦ hτ (by simp [h])),
        hτ_Icc.2.lt_of_ne fun h ↦ hτ (by simp [h])⟩, fun h ↦ hτ (by simp [h])⟩
      rw [neg_mul_eq_mul_neg, show deriv z τ - z τ =
        -(z τ ^ 2 / 4 + (z τ * (1 - z τ / 4) - deriv z τ)) by ring, neg_neg]
      exact mul_nonneg (Real.exp_pos _).le (add_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) hlo)
    rw [intervalIntegral.integral_neg] at hnonneg; linarith
  have hw_le : 2 * Real.exp (-1) ≤ Real.exp (-t) * z t := by
    have hw1 : w 1 = 2 * Real.exp (-1) := by simp [w, hz1, mul_comm]
    linarith [show w t = Real.exp (-t) * z t from rfl]
  have hz_gt : 0 < z t := by nlinarith [Real.exp_pos (-t), Real.exp_pos (-1)]
  nlinarith [Real.exp_le_one_iff.mpr (by linarith [ht.1] : -t ≤ 0)]

private lemma species0_bolza_minorant {z u_z : ℝ → ℝ} (hz0 : z 0 = 2) (hz1 : z 1 = 2)
    (hz_pw : TauCeti.IsPiecewiseC1On z 0 1) (hz_pos : ∀ t ∈ Icc (0 : ℝ) 1, 2 * Real.exp (-1) ≤ z t)
    (hu_z_mem : ∀ t ∈ Icc (0 : ℝ) 1, u_z t ∈ Icc (0 : ℝ) 2)
    (hz_ae : AEMeasurable z (volume.restrict (Ioc 0 1)))
    (hu_z_ae : AEMeasurable u_z (volume.restrict (Ioc 0 1)))
    {F : Finset ℝ} (hode : ∀ t ∈ Ioo 0 1 \ (F : Set ℝ), u_z t = z t * (1 - z t / 4) - deriv z t) :
    let L0 : ℝ → ℝ → ℝ → ℝ := fun t y v ↦ -speciesRevenue (13 / 4) 1 1 2 y v * Real.exp (-t)
    IntervalIntegrable (fun t ↦ L0 t (z t) (u_z t)) volume 0 1 ∧
      (∫ t in (0 : ℝ)..1, L0 t 2 1) ≤ ∫ t in (0 : ℝ)..1, L0 t (z t) (u_z t) := by
  let f0 : ℝ → ℝ → ℝ → ℝ := fun _ y v ↦ y * (1 - y / 4) - v
  let L0 : ℝ → ℝ → ℝ → ℝ := fun t y v ↦ -speciesRevenue (13 / 4) 1 1 2 y v * Real.exp (-t)
  let Llow : ℝ → ℝ → ℝ → ℝ := fun t y v ↦ -((9 / 4 : ℝ) * v - v ^ 2 + y / 4) * Real.exp (-t)
  let Ω : Set ℝ := Icc 0 2
  let p : ℝ → ℝ := fun t ↦ -(1 / 4 : ℝ) * Real.exp (-t)
  let p' : ℝ → ℝ := fun t ↦ (1 / 4 : ℝ) * Real.exp (-t)
  have hz_cont : ContinuousOn z (Icc 0 1) :=
    (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)) ▸ hz_pw.continuousOn
  obtain ⟨M_z, hM_z⟩ := (isCompact_Icc.image_of_continuousOn hz_cont).bddAbove
  have hLlow_int : IntervalIntegrable (fun t ↦ Llow t (z t) (u_z t)) volume 0 1 := by
    refine intervalIntegrable_of_bound_01
      ((((aemeasurable_const.mul hu_z_ae).sub (hu_z_ae.pow_const 2)).add
        (hz_ae.div_const 4)).neg.mul (aemeasurable_id.neg.exp))
      ((9 / 4 : ℝ) * 2 + 2 ^ 2 + max M_z 1 / 4) fun t ht_Icc ↦ ?_
    have hu_bnd := hu_z_mem t ht_Icc
    have hz_pos_t : 0 < z t :=
      lt_of_lt_of_le (mul_pos two_pos (Real.exp_pos (-1))) (hz_pos t ht_Icc)
    have hz_le_M : z t ≤ max M_z 1 := (hM_z ⟨t, ht_Icc, rfl⟩).trans (le_max_left _ _)
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht_Icc.1])
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos _
    dsimp only [Llow]; rw [abs_le]
    constructor <;> nlinarith [hu_bnd.1, hu_bnd.2, sq_nonneg (u_z t)]
  have hadm_star : IsPiecewiseAdmissibleProcess f0 Llow Ω 0 1 2 (fun _ ↦ 2) (fun _ ↦ 1) :=
    IsPiecewiseAdmissibleProcess.of_isPiecewiseC1On zero_le_one rfl
      (TauCeti.IsPiecewiseC1On.of_contDiffOn contDiff_const.contDiffOn)
      (fun _ _ ↦ ⟨by norm_num, by norm_num⟩)
      ((continuous_const.mul
        (Real.continuous_exp.comp continuous_neg)).continuousOn.intervalIntegrable)
      (F := ∅) fun t _ ↦ by simp [f0]; norm_num
  have hadm_z : IsPiecewiseAdmissibleProcess f0 Llow Ω 0 1 2 z u_z :=
    IsPiecewiseAdmissibleProcess.of_isPiecewiseC1On zero_le_one hz0 hz_pw hu_z_mem hLlow_int
      (F := F) fun t ht ↦ by dsimp only [f0]; rw [hode t ht]; ring
  have hp_cont : ContinuousOn p (Icc 0 1) :=
    (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).continuousOn
  have hp_deriv : ∀ t ∈ Ioo 0 1 \ ((∅ : Finset ℝ) : Set ℝ), HasDerivAt p (p' t) t := fun t _ ↦ by
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
      convert (hasDerivAt_id' t).neg.exp using 1; simp
    convert hexp.const_mul (-(1 / 4 : ℝ)) using 1; dsimp only [p']; ring
  have hmin : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Ω,
      pontryaginHamiltonian f0 Llow t 2 (p t) 1 ≤
        pontryaginHamiltonian f0 Llow t 2 (p t) u := fun t _ u _ ↦ by
    simp only [pontryaginHamiltonian_apply, f0, Llow, p, RCLike.inner_apply, RCLike.conj_to_real]
    have hdiff : -((9 / 4 : ℝ) * u - u ^ 2 + 2 / 4) * Real.exp (-t) +
        (2 * (1 - 2 / 4) - u) * (-(1 / 4) * Real.exp (-t)) -
        (-((9 / 4 : ℝ) * 1 - 1 ^ 2 + 2 / 4) * Real.exp (-t) +
          (2 * (1 - 2 / 4) - 1) * (-(1 / 4) * Real.exp (-t))) = (u - 1) ^ 2 * Real.exp (-t) := by
      ring
    linarith [mul_nonneg (sq_nonneg (u - 1)) (Real.exp_pos (-t)).le]
  have hadj : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ (y : ℝ), ∀ u ∈ Ω, -inner ℝ (p' t) (y - 2) ≤
      pontryaginHamiltonian f0 Llow t y (p t) u -
        pontryaginHamiltonian f0 Llow t 2 (p t) u := fun t _ y u _ ↦ by
    simp only [pontryaginHamiltonian_apply, f0, Llow, p, p', RCLike.inner_apply,
      RCLike.conj_to_real]
    have hdiff : -((9 / 4 : ℝ) * u - u ^ 2 + y / 4) * Real.exp (-t) +
        (y * (1 - y / 4) - u) * (-(1 / 4) * Real.exp (-t)) -
        (-((9 / 4 : ℝ) * u - u ^ 2 + 2 / 4) * Real.exp (-t) +
          (2 * (1 - 2 / 4) - u) * (-(1 / 4) * Real.exp (-t))) +
        (y - 2) * (1 / 4 * Real.exp (-t)) = (y - 2) ^ 2 / 16 * Real.exp (-t) := by ring
    linarith [mul_nonneg (div_nonneg (sq_nonneg (y - 2)) (by norm_num : (0 : ℝ) ≤ 16))
      (Real.exp_pos (-t)).le]
  have hbolza_low := bolzaCost_le_of_pontryagin_fixed_endpoint (Φ := fun _ ↦ 0) zero_le_one
    hadm_star rfl hp_cont (continuous_const.mul
      (Real.continuous_exp.comp continuous_neg)).continuousOn.intervalIntegrable
    hp_deriv hmin hadj hadm_z hz1
  simp only [bolzaCost_apply, add_zero] at hbolza_low
  have hL0_int_z : IntervalIntegrable (fun t ↦ L0 t (z t) (u_z t)) volume 0 1 := by
    refine intervalIntegrable_of_bound_01 ?_
      ((13 / 4 : ℝ) * 2 + 2 ^ 2 + 2 ^ 2 / (2 * Real.exp (-1))) fun t ht_Icc ↦ ?_
    · simp only [L0, speciesRevenue_apply]
      exact (((aemeasurable_const.mul hu_z_ae).sub (aemeasurable_const.mul
        (hu_z_ae.pow_const 2))).sub ((aemeasurable_const.mul (hu_z_ae.pow_const 2)).div
        hz_ae)).neg.mul (aemeasurable_id.neg.exp)
    · have hu_bnd := hu_z_mem t ht_Icc; have hz_lo := hz_pos t ht_Icc
      have hdiv_le : u_z t ^ 2 / z t ≤ 2 ^ 2 / (2 * Real.exp (-1)) := div_le_div₀ (by positivity)
        (by nlinarith [hu_bnd.1, hu_bnd.2]) (mul_pos two_pos (Real.exp_pos (-1))) hz_lo
      have hdiv_nn : 0 ≤ u_z t ^ 2 / z t :=
        div_nonneg (sq_nonneg _) (lt_of_lt_of_le (mul_pos two_pos (Real.exp_pos (-1))) hz_lo).le
      have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht_Icc.1])
      have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos _
      have hsq : u_z t ^ 2 ≤ 4 := by nlinarith [hu_bnd.1, hu_bnd.2]
      dsimp only [L0]; simp only [speciesRevenue_apply, Real.rpow_two, one_mul]
      rw [abs_le]; constructor <;> nlinarith [hu_bnd.1, hu_bnd.2]
  have hLlow_le_L0 :
      (∫ t in (0 : ℝ)..1, Llow t (z t) (u_z t)) ≤ ∫ t in (0 : ℝ)..1, L0 t (z t) (u_z t) := by
    refine intervalIntegral.integral_mono_on zero_le_one hLlow_int hL0_int_z fun t ht ↦ ?_
    have hz_pos_t : 0 < z t := lt_of_lt_of_le (mul_pos two_pos (Real.exp_pos (-1))) (hz_pos t ht)
    dsimp only [Llow, L0]; simp only [speciesRevenue_apply, Real.rpow_two]
    have hdiff : -((13 / 4 : ℝ) * u_z t - 1 * u_z t ^ 2 - 1 * u_z t ^ 2 / z t) * Real.exp (-t) -
        (-((9 / 4 : ℝ) * u_z t - u_z t ^ 2 + z t / 4) * Real.exp (-t)) =
        ((u_z t - z t / 2) ^ 2 / z t) * Real.exp (-t) := by field_simp [hz_pos_t.ne']; ring
    linarith [mul_nonneg (div_nonneg (sq_nonneg (u_z t - z t / 2)) hz_pos_t.le)
      (Real.exp_pos (-t)).le]
  have hL0_star_eq : (∫ t in (0 : ℝ)..1, Llow t 2 1) = ∫ t in (0 : ℝ)..1, L0 t 2 1 :=
    intervalIntegral.integral_congr fun t _ ↦ by
      dsimp only [Llow, L0]; simp only [speciesRevenue_apply, Real.rpow_two]; ring
  exact ⟨hL0_int_z, hL0_star_eq ▸ hbolza_low.trans hLlow_le_L0⟩

private lemma species0_isMaxOn_const_two {P : FisheryProblem 2}
    (hT : P.horizon = 1) (hδ : P.δ = 1) (hr0 : P.bio.r 0 = 1) (hk0 : P.bio.k 0 = 4)
    (hc₂0 : P.bio.c₂ 0 1 = 0) (hc₃0 : ∀ j k, P.bio.c₃ 0 j k = 0) (hp₀0 : P.econ.p₀ 0 = 13 / 4)
    (hp₁0 : P.econ.p₁ 0 = 1) (hc0 : P.econ.c 0 = 1) (hα0 : P.econ.α 0 = 2) (hhMin0 : P.hMin 0 = 0)
    (hhMax0 : P.hMax 0 = 2) (hx₀0 : P.x₀ 0 = 2) (hxT0 : P.xT 0 = 2)
    {s : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hrest_int : IntervalIntegrable (fun t ↦ speciesRevenue (P.econ.p₀ 1) (P.econ.p₁ 1)
      (P.econ.c 1) (P.econ.α 1) (s t 1) (stateInducedHarvest P s t 1) * Real.exp (-t)) volume 0 1) :
    (fun _ : ℝ ↦ (2 : ℝ)) ∈ literalUnidimSet P s 0 ∧
      IsMaxOn (literalUnidimProfit P s 0) (literalUnidimSet P s 0) (fun _ ↦ 2) := by
  have hinv0 : ∀ (z : ℝ → ℝ) (t : ℝ),
      inverseHarvestRate P.bio (coordUpdate s 0 z t) (deriv z t) 0 =
        z t * (1 - z t / 4) - deriv z t := fun z t ↦ by
    simp only [inverseHarvestRate_apply, logisticGrowth_apply, hr0, hk0, one_mul,
      coordUpdate_apply_same, speciesCoupling_apply, Finset.sum_filter, Fin.sum_univ_two,
      Fin.lt_def, hc₂0, hc₃0]
    norm_num
  have hmem_two : (fun _ : ℝ ↦ (2 : ℝ)) ∈ literalUnidimSet P s 0 := by
    rw [mem_literalUnidimSet_iff]
    refine ⟨hx₀0.symm, hxT0.symm,
      TauCeti.IsPiecewiseC1On.of_contDiffOn contDiff_const.contDiffOn, ∅, fun t _ ↦ ?_⟩
    rw [hinv0, deriv_const']; norm_num [hhMin0, hhMax0]
  refine ⟨hmem_two, fun z hz ↦ ?_⟩
  rw [mem_literalUnidimSet_iff, hT, hx₀0, hxT0, hhMin0, hhMax0] at hz
  obtain ⟨hz0, hz1, hz_pw, F, hF⟩ := hz
  have hz_pos := species0_lower_bound_pos hz1 hz_pw (F := F) fun t ht ↦ by
    have hlo := (hF t ht).1; rwa [hinv0] at hlo
  let u_z : ℝ → ℝ := fun t ↦
    if t ∈ Ioo 0 1 \ (F : Set ℝ) then z t * (1 - z t / 4) - deriv z t else 0
  have hu_z_mem : ∀ t ∈ Icc (0 : ℝ) 1, u_z t ∈ Icc (0 : ℝ) 2 := fun t _ ↦ by
    dsimp only [u_z]; split_ifs with ht
    · have hmem := hF t ht; rw [hinv0] at hmem; exact hmem
    · exact ⟨le_rfl, by norm_num⟩
  have hz_cont : ContinuousOn z (Icc 0 1) :=
    (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)) ▸ hz_pw.continuousOn
  have hz_ae : AEMeasurable z (volume.restrict (Ioc 0 1)) :=
    (hz_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc |>.aemeasurable
  have hu_z_ae : AEMeasurable u_z (volume.restrict (Ioc 0 1)) := by
    have hdz := hz_pw.intervalIntegrable_deriv.aestronglyMeasurable_restrict_uIoc
    rw [uIoc_of_le zero_le_one] at hdz
    refine ((hz_ae.mul ((aemeasurable_const (b := (1 : ℝ))).sub
      (hz_ae.div_const 4))).sub hdz.aemeasurable).congr ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_not_mem_finset (insert 1 F)] with t ht ht_Ioc
    exact (ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨⟨ht_Ioc.1, ht_Ioc.2.lt_of_ne fun h ↦
      ht (Finset.mem_coe.mpr (h ▸ Finset.mem_insert_self _ _))⟩,
      fun h ↦ ht (Finset.mem_coe.mpr (Finset.mem_insert_of_mem h))⟩)).symm
  obtain ⟨hL0_int_z, hL0_le⟩ := species0_bolza_minorant hz0 hz1 hz_pw hz_pos hu_z_mem hz_ae
    hu_z_ae (F := F) fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h ht)
  let L0 : ℝ → ℝ → ℝ → ℝ := fun t y v ↦ -speciesRevenue (13 / 4) 1 1 2 y v * Real.exp (-t)
  have hL0_star_int : IntervalIntegrable (fun t ↦ L0 t 2 1) volume 0 1 :=
    (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).continuousOn.intervalIntegrable
  let rest : ℝ → ℝ := fun t ↦ speciesRevenue (P.econ.p₀ 1) (P.econ.p₁ 1) (P.econ.c 1)
    (P.econ.α 1) (s t 1) (stateInducedHarvest P s t 1) * Real.exp (-t)
  have hJ_split : ∀ (y v : ℝ → ℝ), IntervalIntegrable (fun t ↦ L0 t (y t) (v t)) volume 0 1 →
      (∫ t in (0 : ℝ)..1, literalUnidimIntegrand P s 0 t (y t) (v t)) =
        -(∫ t in (0 : ℝ)..1, L0 t (y t) (v t)) + ∫ t in (0 : ℝ)..1, rest t := fun y v hint ↦ by
    have heq : (fun t ↦ literalUnidimIntegrand P s 0 t (y t) (v t)) =
        fun t ↦ -L0 t (y t) (v t) + rest t := by
      ext t; simp only [literalUnidimIntegrand_apply, discountedRevenue_apply, Fin.sum_univ_two,
        coordUpdate_apply_same, coordUpdate_apply_ne _ _ _ _ (by decide : (1 : Fin 2) ≠ 0),
        hδ, neg_one_mul, L0, rest, hp₀0, hp₁0, hc0, hα0]; ring
    have hneg : IntervalIntegrable (fun t ↦ -L0 t (y t) (v t)) volume 0 1 := hint.neg
    rw [heq, intervalIntegral.integral_add hneg hrest_int, intervalIntegral.integral_neg]
  have hJ_z : literalUnidimProfit P s 0 z =
      ∫ t in (0 : ℝ)..1, literalUnidimIntegrand P s 0 t (z t) (u_z t) := by
    rw [literalUnidimProfit_apply, hT]; refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le zero_le_one]; filter_upwards [ae_not_mem_finset (insert 1 F)] with t ht ht_Ioc
    have ht_F : t ∈ Ioo 0 1 \ (F : Set ℝ) := ⟨⟨ht_Ioc.1, ht_Ioc.2.lt_of_ne fun h ↦
      ht (Finset.mem_coe.mpr (h ▸ Finset.mem_insert_self _ _))⟩,
      fun h ↦ ht (Finset.mem_coe.mpr (Finset.mem_insert_of_mem h))⟩
    rw [show inverseHarvestRate P.bio (coordUpdate s 0 z t) (deriv z t) 0 = u_z t by
      dsimp only [u_z]; rw [hinv0, ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ht_F)]]
  have hJ_star : literalUnidimProfit P s 0 (fun _ ↦ 2) =
      ∫ t in (0 : ℝ)..1, literalUnidimIntegrand P s 0 t 2 1 := by
    rw [literalUnidimProfit_apply, hT]; refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [show inverseHarvestRate P.bio (coordUpdate s 0 (fun _ ↦ 2) t)
        (deriv (fun _ : ℝ ↦ (2 : ℝ)) t) 0 = 1 by rw [hinv0, deriv_const']; norm_num]
  change literalUnidimProfit P s 0 z ≤ literalUnidimProfit P s 0 (fun _ ↦ 2)
  rw [hJ_z, hJ_star, hJ_split z u_z hL0_int_z, hJ_split (fun _ ↦ 2) (fun _ ↦ 1) hL0_star_int]
  linarith

/-- Problem for `literal_coordMax_exits_admissibleSet`: competitive two-species fishery with
`c₂ 1 0 = 7/32` and `c₂ 0 1 = 0`. -/
noncomputable def errataExitProblem : FisheryProblem 2 where
  bio := { r := fun _ ↦ 1, k := fun _ ↦ 4, c₂ := fun i j ↦ if i = 1 ∧ j = 0 then 7 / 32 else 0,
           β₂ := fun _ _ ↦ 1, γ₂ := fun _ _ ↦ 1, c₃ := fun _ _ _ ↦ 0, β₃ := fun _ _ _ ↦ 0,
           γ₃ := fun _ _ _ ↦ 0 }
  econ := { p₀ := fun i ↦ if i = 0 then 13 / 4 else 1, p₁ := fun _ ↦ 1, c := fun _ ↦ 1,
            α := fun _ ↦ 2 }
  horizon := 1
  δ := 1
  x₀ := (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun _ ↦ 2
  xT := (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun _ ↦ 2
  hMin := (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun _ ↦ 0
  hMax := (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun _ ↦ 2

/-- Admissible tent trajectory `s(t) = (2 - (1/2) min(t, 1-t), 2 + (1/8) min(t, 1-t))` for
`errataExitProblem`. -/
noncomputable def errataExitPath (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i ↦
    if i = 0 then 2 - (1 / 2) * min t (1 - t) else 2 + (1 / 8) * min t (1 - t)

private lemma errataExitPath_mem_admissibleSet :
    errataExitPath ∈ admissibleSet errataExitProblem := by
  rw [mem_admissibleSet_iff]
  let base : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun _ ↦ 2
  let dir : EuclideanSpace ℝ (Fin 2) :=
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i ↦ if i = 0 then -(1 / 2) else 1 / 8
  have haff : ContDiff ℝ 1 (fun r : ℝ ↦ base + r • dir) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  refine ⟨by ext i; fin_cases i <;> simp [errataExitPath, errataExitProblem],
    by ext i; fin_cases i <;> simp [errataExitPath, errataExitProblem],
    (haff.contDiffOn.comp_isPiecewiseC1On isPiecewiseC1On_min_tent (mapsTo_univ _ _)).congr
      (fun t _ ↦ by ext i; fin_cases i <;> simp [errataExitPath, base, dir] <;> ring),
    {1 / 2}, fun t ht i ↦ ?_⟩
  fin_cases i
  · exact errata_species0_mem_box rfl rfl rfl rfl (fun _ _ ↦ rfl) rfl rfl (fun _ ↦ rfl) ht
  · simp only [Fin.mk_one]; rw [show errataExitProblem.horizon = 1 from rfl] at ht
    have hfun1 : (fun τ ↦ errataExitPath τ 1) = fun τ ↦ 2 + (1 / 8) * min τ (1 - τ) := rfl
    rcases lt_or_gt_of_ne (fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_singleton.mpr h))) with
      ht_lt | ht_gt
    · have ht_L : t ∈ Ioo 0 (1 / 2) := ⟨ht.1.1, ht_lt⟩
      rw [hfun1, deriv_affine_tent_left 2 (1 / 8) ht_L]
      simp only [errataExitProblem, inverseHarvestRate_apply, logisticGrowth_apply,
        speciesCoupling_apply, Finset.sum_filter, Fin.sum_univ_two, Fin.lt_def, Real.rpow_one,
        errataExitPath, min_tent_eq_left ht_lt.le]
      norm_num
      have hpoly : (2 + 1 / 8 * t) * (1 - (2 + 1 / 8 * t) / 4) -
          7 / 32 * (2 + 1 / 8 * t) * (2 - 1 / 2 * t) - 1 / 8 =
          21 / 128 * t + 5 / 512 * t ^ 2 := by ring
      constructor <;> nlinarith [ht_L.1, ht_L.2]
    · have ht_R : t ∈ Ioo (1 / 2) 1 := ⟨ht_gt, ht.1.2⟩
      rw [hfun1, deriv_affine_tent_right 2 (1 / 8) ht_R]
      simp only [errataExitProblem, inverseHarvestRate_apply, logisticGrowth_apply,
        speciesCoupling_apply, Finset.sum_filter, Fin.sum_univ_two, Fin.lt_def, Real.rpow_one,
        errataExitPath, min_tent_eq_right ht_gt.le]
      norm_num
      have hpoly : (2 + 1 / 8 * (1 - t)) * (1 - (2 + 1 / 8 * (1 - t)) / 4) -
          7 / 32 * (2 + 1 / 8 * (1 - t)) * (2 - 1 / 2 * (1 - t)) + 1 / 8 =
          1 / 4 + 21 / 128 * (1 - t) + 5 / 512 * (1 - t) ^ 2 := by ring
      constructor <;> nlinarith [ht_R.1, ht_R.2]

/-- Statement-discrepancy counterexample (loss of admissibility):
`errataExitPath` lies in `admissibleSet errataExitProblem` with strictly positive stock and
`s₁* ≡ 2` satisfies `IsLiteralCoordMaxStep`, yet `coordUpdate errataExitPath 0 (fun _ ↦ 2)` exits
`admissibleSet errataExitProblem` because species 1's induced harvest is negative on `(0, 1/2)`. -/
theorem literal_coordMax_exits_admissibleSet :
    errataExitProblem.IsWellPosed ∧
    (∀ t ∈ Icc 0 errataExitProblem.horizon, ∀ i : Fin 2, 0 < errataExitPath t i) ∧
    errataExitPath ∈ admissibleSet errataExitProblem ∧
    (fun _ : ℝ ↦ (2 : ℝ)) ∈ literalUnidimSet errataExitProblem errataExitPath 0 ∧
    IsMaxOn (literalUnidimProfit errataExitProblem errataExitPath 0)
      (literalUnidimSet errataExitProblem errataExitPath 0) (fun _ ↦ 2) ∧
    IsLiteralCoordMaxStep errataExitProblem 0 errataExitPath
      (coordUpdate errataExitPath 0 (fun _ ↦ 2)) ∧
    coordUpdate errataExitPath 0 (fun _ ↦ 2) ∉ admissibleSet errataExitProblem := by
  have hwp := errata_isWellPosed (P := errataExitProblem) rfl rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun i ↦ by fin_cases i <;> norm_num [errataExitProblem]) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hpos : ∀ t ∈ Icc 0 errataExitProblem.horizon, ∀ i : Fin 2, 0 < errataExitPath t i := by
    intro t ht i; have htent := min_tent_mem_Icc ht
    fin_cases i
    · change 0 < 2 - (1 / 2) * min t (1 - t); linarith [htent.1, htent.2]
    · change 0 < 2 + (1 / 8) * min t (1 - t); linarith [htent.1, htent.2]
  have hg₁ := continuousOn_speciesRevenue_quad (p₀ := 1) (a := 0) (b := 1 / 2)
    (x := fun t ↦ 2 + 1 / 8 * t) (h := fun t ↦ 21 / 128 * t + 5 / 512 * t ^ 2)
    (by fun_prop) (by fun_prop) (fun t ht ↦ by linarith [ht.1])
  have hg₂ := continuousOn_speciesRevenue_quad (p₀ := 1) (a := 1 / 2) (b := 1)
    (x := fun t ↦ 2 + 1 / 8 * (1 - t))
    (h := fun t ↦ 1 / 4 + 21 / 128 * (1 - t) + 5 / 512 * (1 - t) ^ 2)
    (by fun_prop) (by fun_prop) (fun t ht ↦ by linarith [ht.2])
  have hrest_int : IntervalIntegrable (fun t ↦ speciesRevenue (errataExitProblem.econ.p₀ 1)
      (errataExitProblem.econ.p₁ 1) (errataExitProblem.econ.c 1) (errataExitProblem.econ.α 1)
      (errataExitPath t 1) (stateInducedHarvest errataExitProblem errataExitPath t 1) *
      Real.exp (-t)) volume 0 1 := by
    refine intervalIntegrable_half_pieces (F := ∅) hg₁ hg₂ (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · have hd1 : deriv (fun τ ↦ errataExitPath τ 1) t = 1 / 8 := by
        simpa [errataExitPath] using deriv_affine_tent_left 2 (1 / 8) ht.1
      rw [stateInducedHarvest_apply, inverseHarvestRate_apply, hd1]
      simp only [errataExitProblem, logisticGrowth_apply, speciesCoupling_apply, Finset.sum_filter,
        Fin.sum_univ_two, Fin.lt_def, Real.rpow_one, errataExitPath, min_tent_eq_left ht.1.2.le,
        speciesRevenue_apply, Real.rpow_two]
      norm_num; ring
    · have hd1 : deriv (fun τ ↦ errataExitPath τ 1) t = -(1 / 8) := by
        simpa [errataExitPath] using deriv_affine_tent_right 2 (1 / 8) ht.1
      rw [stateInducedHarvest_apply, inverseHarvestRate_apply, hd1]
      simp only [errataExitProblem, logisticGrowth_apply, speciesCoupling_apply, Finset.sum_filter,
        Fin.sum_univ_two, Fin.lt_def, Real.rpow_one, errataExitPath, min_tent_eq_right ht.1.1.le,
        speciesRevenue_apply, Real.rpow_two]
      norm_num; ring
  obtain ⟨hmem_two, hmax_two⟩ := species0_isMaxOn_const_two rfl rfl rfl rfl
    rfl (fun _ _ ↦ rfl) rfl rfl rfl rfl rfl rfl rfl rfl hrest_int
  refine ⟨hwp, hpos, errataExitPath_mem_admissibleSet, hmem_two, hmax_two,
    ⟨fun _ ↦ 2, hmem_two, hmax_two, rfl⟩, fun hadm_new ↦ ?_⟩
  obtain ⟨-, -, -, F, hF⟩ := mem_admissibleSet_iff.mp hadm_new
  obtain ⟨t, ht_Ioo, ht_F⟩ :=
    (Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1 / 2)).exists_notMem_finset F
  have hlo := (hF t ⟨⟨ht_Ioo.1, ht_Ioo.2.trans (by norm_num [errataExitProblem])⟩, ht_F⟩ 1).1
  have hd_new : deriv (fun τ ↦ coordUpdate errataExitPath 0 (fun _ ↦ 2) τ 1) t = 1 / 8 := by
    have heq : (fun τ ↦ coordUpdate errataExitPath 0 (fun _ ↦ 2) τ 1) =
        fun τ ↦ errataExitPath τ 1 := funext fun τ ↦ coordUpdate_apply_ne _ _ _ _ (by decide)
    rw [heq]; simpa [errataExitPath] using deriv_affine_tent_left 2 (1 / 8) ht_Ioo
  rw [hd_new] at hlo
  simp only [errataExitProblem, inverseHarvestRate_apply, logisticGrowth_apply,
    speciesCoupling_apply, Finset.sum_filter, Fin.sum_univ_two, Fin.lt_def, Real.rpow_one,
    coordUpdate_apply_same, coordUpdate_apply_ne _ _ _ _ (by decide : (1 : Fin 2) ≠ 0),
    errataExitPath, min_tent_eq_left ht_Ioo.2.le] at hlo
  norm_num at hlo
  have hneg : (2 + 1 / 8 * t) * (1 - (2 + 1 / 8 * t) / 4) -
      7 / 32 * (2 + 1 / 8 * t) * 2 - 1 / 8 = -(7 / 128 * t + t ^ 2 / 256) := by ring
  nlinarith [ht_Ioo.1]

/-- Problem for `literal_coordMax_decreases_stateProfit`: competitive two-species fishery with
`c₂ 1 0 = 1/4`, `c₂ 0 1 = 0`, and `p₀ = (13/4, 100)`. -/
noncomputable def errataDecreaseProblem : FisheryProblem 2 where
  bio := { r := fun _ ↦ 1, k := fun _ ↦ 4, c₂ := fun i j ↦ if i = 1 ∧ j = 0 then 1 / 4 else 0,
           β₂ := fun _ _ ↦ 1, γ₂ := fun _ _ ↦ 1, c₃ := fun _ _ _ ↦ 0, β₃ := fun _ _ _ ↦ 0,
           γ₃ := fun _ _ _ ↦ 0 }
  econ := { p₀ := fun i ↦ if i = 0 then 13 / 4 else 100, p₁ := fun _ ↦ 1, c := fun _ ↦ 1,
            α := fun _ ↦ 2 }
  horizon := 1
  δ := 1
  x₀ := (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun _ ↦ 2
  xT := (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun _ ↦ 2
  hMin := (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun _ ↦ 0
  hMax := (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun _ ↦ 2

/-- Admissible tent trajectory `s(t) = (2 - (1/2) min(t, 1-t), 2)` for
`errataDecreaseProblem`. -/
noncomputable def errataDecreasePath (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i ↦ if i = 0 then 2 - (1 / 2) * min t (1 - t) else 2

private lemma errataDecreasePath_mem_admissibleSet :
    errataDecreasePath ∈ admissibleSet errataDecreaseProblem := by
  rw [mem_admissibleSet_iff]
  let base : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun _ ↦ 2
  let dir : EuclideanSpace ℝ (Fin 2) :=
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i ↦ if i = 0 then -(1 / 2) else 0
  have haff : ContDiff ℝ 1 (fun r : ℝ ↦ base + r • dir) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  refine ⟨by ext i; fin_cases i <;> simp [errataDecreasePath, errataDecreaseProblem],
    by ext i; fin_cases i <;> simp [errataDecreasePath, errataDecreaseProblem],
    (haff.contDiffOn.comp_isPiecewiseC1On isPiecewiseC1On_min_tent (mapsTo_univ _ _)).congr
      (fun t _ ↦ by ext i; fin_cases i <;> simp [errataDecreasePath, base, dir]; ring),
    {1 / 2}, fun t ht i ↦ ?_⟩
  fin_cases i
  · exact errata_species0_mem_box rfl rfl rfl rfl (fun _ _ ↦ rfl) rfl rfl (fun _ ↦ rfl) ht
  · simp only [Fin.mk_one]
    have htent := min_tent_mem_Icc (Ioo_subset_Icc_self ht.1)
    have hd1 : deriv (fun τ ↦ errataDecreasePath τ 1) t = 0 := by
      change deriv (fun _ : ℝ ↦ (2 : ℝ)) t = 0; exact deriv_const t (2 : ℝ)
    rw [hd1]; simp only [errataDecreaseProblem, inverseHarvestRate_apply, logisticGrowth_apply,
      speciesCoupling_apply, Finset.sum_filter, Fin.sum_univ_two, Fin.lt_def, Real.rpow_one,
      errataDecreasePath]
    norm_num; constructor <;> linarith [htent.1, htent.2]

private lemma errataDecrease_sp0_ge
    (h_sp0_int : IntervalIntegrable (fun t ↦ speciesRevenue (13 / 4) 1 1 2
      (errataDecreasePath t 0) (stateInducedHarvest errataDecreaseProblem errataDecreasePath t 0) *
      Real.exp (-t)) volume 0 1) :
    -(3 / 4 : ℝ) ≤ (∫ t in (0 : ℝ)..1, speciesRevenue (13 / 4) 1 1 2
      (errataDecreasePath t 0) (stateInducedHarvest errataDecreaseProblem errataDecreasePath t 0) *
      Real.exp (-t)) - ∫ t in (0 : ℝ)..1, (7 / 4 : ℝ) * Real.exp (-t) := by
  have h74_int : IntervalIntegrable (fun t ↦ (7 / 4 : ℝ) * Real.exp (-t)) volume 0 1 :=
    (continuous_const.mul
      (Real.continuous_exp.comp continuous_neg)).continuousOn.intervalIntegrable
  rw [← show ∫ _ in (0 : ℝ)..1, (-(3 / 4 : ℝ)) = -(3 / 4) by
      rw [intervalIntegral.integral_const]; norm_num,
    ← intervalIntegral.integral_sub h_sp0_int h74_int]
  refine intervalIntegral.integral_mono_ae_restrict zero_le_one intervalIntegrable_const
    (h_sp0_int.sub h74_int) ((ae_restrict_iff' measurableSet_Icc).mpr ?_)
  filter_upwards [ae_not_mem_finset ({0, 1 / 2, 1} : Finset ℝ)] with t ht ht_Icc
  have ht0 : t ≠ 0 := fun h ↦ ht (by simp [h])
  have ht_half : t ≠ 1 / 2 := fun h ↦ ht (by simp [h])
  have ht1 : t ≠ 1 := fun h ↦ ht (by simp [h])
  have hx0_lo : 7 / 4 ≤ errataDecreasePath t 0 := by
    change 7 / 4 ≤ 2 - (1 / 2) * min t (1 - t); linarith [(min_tent_mem_Icc ht_Icc).2]
  have hh0_bnd : 31 / 64 ≤ stateInducedHarvest errataDecreaseProblem errataDecreasePath t 0 ∧
      stateInducedHarvest errataDecreaseProblem errataDecreasePath t 0 ≤ 3 / 2 := by
    rcases lt_or_gt_of_ne ht_half with ht_lt | ht_gt
    · have ht_L : t ∈ Ioo 0 (1 / 2) := ⟨ht_Icc.1.lt_of_ne' ht0, ht_lt⟩
      have hd0 : deriv (fun τ ↦ errataDecreasePath τ 0) t = -(1 / 2) := by
        simpa [errataDecreasePath, sub_eq_add_neg, neg_mul] using
          deriv_affine_tent_left 2 (-(1 / 2)) ht_L
      rw [stateInducedHarvest_apply, inverseHarvestRate_apply, hd0]
      simp only [errataDecreaseProblem, logisticGrowth_apply, speciesCoupling_apply,
        Finset.sum_filter, Fin.sum_univ_two, Fin.lt_def, errataDecreasePath,
        min_tent_eq_left ht_lt.le]
      norm_num; constructor <;> nlinarith [ht_L.1, ht_L.2]
    · have ht_R : t ∈ Ioo (1 / 2) 1 := ⟨ht_gt, ht_Icc.2.lt_of_ne ht1⟩
      have hd0 : deriv (fun τ ↦ errataDecreasePath τ 0) t = 1 / 2 := by
        simpa [errataDecreasePath, sub_eq_add_neg, neg_mul] using
          deriv_affine_tent_right 2 (-(1 / 2)) ht_R
      rw [stateInducedHarvest_apply, inverseHarvestRate_apply, hd0]
      simp only [errataDecreaseProblem, logisticGrowth_apply, speciesCoupling_apply,
        Finset.sum_filter, Fin.sum_univ_two, Fin.lt_def, errataDecreasePath,
        min_tent_eq_right ht_gt.le]
      norm_num; constructor <;> nlinarith [ht_R.1, ht_R.2]
  have hrev_ge : 1 ≤ speciesRevenue (13 / 4) 1 1 2 (errataDecreasePath t 0)
      (stateInducedHarvest errataDecreaseProblem errataDecreasePath t 0) := by
    rw [speciesRevenue_apply, Real.rpow_two]
    set x := errataDecreasePath t 0
    set h := stateInducedHarvest errataDecreaseProblem errataDecreasePath t 0
    have hinv_le : h ^ 2 / x ≤ 4 / 7 * h ^ 2 := by
      rw [div_le_iff₀ (by linarith : 0 < x)]; nlinarith [sq_nonneg h]
    have hquad : 1 ≤ 13 / 4 * h - 11 / 7 * h ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hh0_bnd.1) (sub_nonneg.mpr hh0_bnd.2)]
    have hgoal : 1 ≤ 13 / 4 * h - h ^ 2 - h ^ 2 / x := by linarith
    simpa only [one_mul] using hgoal
  nlinarith [Real.exp_le_one_iff.mpr (by linarith [ht_Icc.1] : -t ≤ 0), Real.exp_pos (-t)]

private lemma errataDecrease_sp1_ge
    (hrest_int' : IntervalIntegrable
      (fun t ↦ (25 * min t (1 - t) - 3 / 32 * min t (1 - t) ^ 2) * Real.exp (-t)) volume 0 1) :
    1 ≤ ∫ t in (0 : ℝ)..1,
      (25 * min t (1 - t) - 3 / 32 * min t (1 - t) ^ 2) * Real.exp (-t) := by
  let f1 := fun t : ℝ ↦ (25 * min t (1 - t) - 3 / 32 * min t (1 - t) ^ 2) * Real.exp (-t)
  have hsub1 : IntervalIntegrable f1 volume 0 (1 / 4) := hrest_int'.mono_set
    (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc.mpr (.inl ⟨by norm_num, by norm_num⟩)))
  have hsub2 : IntervalIntegrable f1 volume (1 / 4) (3 / 4) := hrest_int'.mono_set
    (uIcc_subset_uIcc (mem_uIcc.mpr (.inl ⟨by norm_num, by norm_num⟩))
      (mem_uIcc.mpr (.inl ⟨by norm_num, by norm_num⟩)))
  have hsub3 : IntervalIntegrable f1 volume (3 / 4) 1 := hrest_int'.mono_set
    (uIcc_subset_uIcc (mem_uIcc.mpr (.inl ⟨by norm_num, by norm_num⟩)) right_mem_uIcc)
  have hsplit : (∫ t in (0 : ℝ)..1, f1 t) = (∫ t in (0 : ℝ)..(1 / 4), f1 t) +
      (∫ t in (1 / 4)..(3 / 4), f1 t) + ∫ t in (3 / 4)..1, f1 t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hsub1.trans hsub2) hsub3,
      ← intervalIntegral.integral_add_adjacent_intervals hsub1 hsub2]
  have hnn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f1 t := fun t ht ↦
    mul_nonneg (by nlinarith [(min_tent_mem_Icc ht).1, (min_tent_mem_Icc ht).2])
      (Real.exp_pos _).le
  have hI1 : 0 ≤ ∫ t in (0 : ℝ)..(1 / 4), f1 t := intervalIntegral.integral_nonneg (by norm_num)
    fun t ht ↦ hnn t ⟨ht.1, ht.2.trans (by norm_num)⟩
  have hI3 : 0 ≤ ∫ t in (3 / 4)..1, f1 t := intervalIntegral.integral_nonneg (by norm_num)
    fun t ht ↦ hnn t ⟨(by norm_num : (0 : ℝ) ≤ 3 / 4).trans ht.1, ht.2⟩
  have hexp_neg1_gt : (1 / 3 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (Real.exp_pos 1) (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have hI2 : 1 ≤ ∫ t in (1 / 4)..(3 / 4), f1 t := by
    have hconst_val : ∫ _ in (1 / 4 : ℝ)..(3 / 4), (2 : ℝ) = 1 := by
      rw [intervalIntegral.integral_const]; norm_num
    have hmono : ∫ _ in (1 / 4 : ℝ)..(3 / 4), (2 : ℝ) ≤ ∫ t in (1 / 4)..(3 / 4), f1 t := by
      refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const hsub2
        fun t ht ↦ ?_
      have htent_lo : 1 / 4 ≤ min t (1 - t) := le_min ht.1 (by linarith [ht.2])
      have htent_hi : min t (1 - t) ≤ 1 / 2 := (min_tent_mem_Icc
        ⟨(by norm_num : (0 : ℝ) ≤ 1 / 4).trans ht.1, ht.2.trans (by norm_num)⟩).2
      have hpoly_ge : 6 ≤ 25 * min t (1 - t) - 3 / 32 * min t (1 - t) ^ 2 := by nlinarith
      have hexp_ge : 1 / 3 ≤ Real.exp (-t) :=
        hexp_neg1_gt.le.trans (Real.exp_le_exp.mpr (by linarith [ht.2]))
      dsimp only [f1]; nlinarith
    linarith
  change 1 ≤ ∫ t in (0 : ℝ)..1, f1 t; linarith

/-- Statement-discrepancy counterexample (strict profit decrease):
`errataDecreasePath` lies in `admissibleSet errataDecreaseProblem` with strictly positive stock,
`s₁* ≡ 2` satisfies `IsLiteralCoordMaxStep`, and `coordUpdate errataDecreasePath 0 (fun _ ↦ 2)`
remains in `admissibleSet`, yet strictly decreases `stateProfit`. -/
theorem literal_coordMax_decreases_stateProfit :
    errataDecreaseProblem.IsWellPosed ∧
    (∀ t ∈ Icc 0 errataDecreaseProblem.horizon, ∀ i : Fin 2, 0 < errataDecreasePath t i) ∧
    errataDecreasePath ∈ admissibleSet errataDecreaseProblem ∧
    (fun _ : ℝ ↦ (2 : ℝ)) ∈ literalUnidimSet errataDecreaseProblem errataDecreasePath 0 ∧
    IsMaxOn (literalUnidimProfit errataDecreaseProblem errataDecreasePath 0)
      (literalUnidimSet errataDecreaseProblem errataDecreasePath 0) (fun _ ↦ 2) ∧
    IsLiteralCoordMaxStep errataDecreaseProblem 0 errataDecreasePath
      (coordUpdate errataDecreasePath 0 (fun _ ↦ 2)) ∧
    coordUpdate errataDecreasePath 0 (fun _ ↦ 2) ∈ admissibleSet errataDecreaseProblem ∧
    stateProfit errataDecreaseProblem (coordUpdate errataDecreasePath 0 (fun _ ↦ 2)) <
      stateProfit errataDecreaseProblem errataDecreasePath := by
  have hwp := errata_isWellPosed (P := errataDecreaseProblem) rfl rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun i ↦ by fin_cases i <;> norm_num [errataDecreaseProblem]) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hpos : ∀ t ∈ Icc 0 errataDecreaseProblem.horizon, ∀ i : Fin 2,
      0 < errataDecreasePath t i := fun t ht i ↦ by
    have htent := min_tent_mem_Icc ht
    fin_cases i
    · change 0 < 2 - (1 / 2) * min t (1 - t); linarith [htent.1, htent.2]
    · change 0 < (2 : ℝ); norm_num
  let c2 : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun _ ↦ 2
  have hnew_eq : coordUpdate errataDecreasePath 0 (fun _ ↦ 2) = fun _ ↦ c2 := by
    ext t i; fin_cases i <;> simp [errataDecreasePath, c2]
  have hnew_adm : coordUpdate errataDecreasePath 0 (fun _ ↦ 2) ∈
      admissibleSet errataDecreaseProblem := by
    rw [hnew_eq, mem_admissibleSet_iff]
    refine ⟨by ext i; simp [errataDecreaseProblem, c2], by ext i; simp [errataDecreaseProblem, c2],
      TauCeti.IsPiecewiseC1On.of_contDiffOn contDiff_const.contDiffOn, ∅, fun t _ i ↦ ?_⟩
    fin_cases i <;>
    · simp only [errataDecreaseProblem, inverseHarvestRate_apply, logisticGrowth_apply,
        speciesCoupling_apply, Finset.sum_filter, Fin.sum_univ_two, Fin.lt_def, Real.rpow_one,
        c2, deriv_const']; norm_num
  have hrest_eq : ∀ t : ℝ, speciesRevenue (errataDecreaseProblem.econ.p₀ 1)
      (errataDecreaseProblem.econ.p₁ 1) (errataDecreaseProblem.econ.c 1)
      (errataDecreaseProblem.econ.α 1) (errataDecreasePath t 1)
      (stateInducedHarvest errataDecreaseProblem errataDecreasePath t 1) =
      25 * min t (1 - t) - 3 / 32 * min t (1 - t) ^ 2 := fun t ↦ by
    have hd1 : deriv (fun τ ↦ errataDecreasePath τ 1) t = 0 := by
      change deriv (fun _ : ℝ ↦ (2 : ℝ)) t = 0; exact deriv_const t (2 : ℝ)
    have hh1 : stateInducedHarvest errataDecreaseProblem errataDecreasePath t 1 =
        (1 / 4 : ℝ) * min t (1 - t) := by
      rw [stateInducedHarvest_apply, inverseHarvestRate_apply, hd1]
      simp only [errataDecreaseProblem, logisticGrowth_apply, speciesCoupling_apply,
        Finset.sum_filter, Fin.sum_univ_two, Fin.lt_def, Real.rpow_one, errataDecreasePath]
      norm_num; ring
    rw [hh1]; change speciesRevenue 100 1 1 2 2 _ = _
    simp only [speciesRevenue_apply, Real.rpow_two]; ring
  have hrest_int : IntervalIntegrable (fun t ↦ speciesRevenue (errataDecreaseProblem.econ.p₀ 1)
      (errataDecreaseProblem.econ.p₁ 1) (errataDecreaseProblem.econ.c 1)
      (errataDecreaseProblem.econ.α 1) (errataDecreasePath t 1)
      (stateInducedHarvest errataDecreaseProblem errataDecreasePath t 1) * Real.exp (-t))
      volume 0 1 := by
    rw [show (fun t ↦ speciesRevenue (errataDecreaseProblem.econ.p₀ 1)
        (errataDecreaseProblem.econ.p₁ 1) (errataDecreaseProblem.econ.c 1)
        (errataDecreaseProblem.econ.α 1) (errataDecreasePath t 1)
        (stateInducedHarvest errataDecreaseProblem errataDecreasePath t 1) * Real.exp (-t)) =
        fun t ↦ (25 * min t (1 - t) - 3 / 32 * min t (1 - t) ^ 2) * Real.exp (-t) from
      funext fun t ↦ by rw [hrest_eq t]]
    have htc : Continuous (fun t : ℝ ↦ min t (1 - t)) :=
      continuous_id.min (continuous_const.sub continuous_id)
    exact (((continuous_const.mul htc).sub (continuous_const.mul (htc.pow 2))).mul
      (Real.continuous_exp.comp continuous_neg)).continuousOn.intervalIntegrable
  obtain ⟨hmem_two, hmax_two⟩ := species0_isMaxOn_const_two rfl rfl rfl rfl
    rfl (fun _ _ ↦ rfl) rfl rfl rfl rfl rfl rfl rfl rfl hrest_int
  refine ⟨hwp, hpos, errataDecreasePath_mem_admissibleSet, hmem_two, hmax_two,
    ⟨fun _ ↦ 2, hmem_two, hmax_two, rfl⟩, hnew_adm, ?_⟩
  have hprofit_new : stateProfit errataDecreaseProblem
      (coordUpdate errataDecreasePath 0 (fun _ ↦ 2)) =
      ∫ t in (0 : ℝ)..1, (7 / 4 : ℝ) * Real.exp (-t) := by
    rw [hnew_eq, stateProfit_apply, fisheryProfit_def,
      show errataDecreaseProblem.horizon = 1 from rfl]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [errataDecreaseProblem, discountedRevenue_apply, Fin.sum_univ_two,
      stateInducedHarvest_apply, inverseHarvestRate_apply, logisticGrowth_apply,
      speciesCoupling_apply, Finset.sum_filter, Fin.lt_def, speciesRevenue_apply,
      c2, deriv_const', Real.rpow_one]
    norm_num
  have hg₁ := continuousOn_speciesRevenue_quad (p₀ := 13 / 4) (a := 0) (b := 1 / 2)
    (x := fun t ↦ 2 - 1 / 2 * t) (h := fun t ↦ 3 / 2 - t ^ 2 / 16)
    (by fun_prop) (by fun_prop) (fun t ht ↦ by linarith [ht.2])
  have hg₂ := continuousOn_speciesRevenue_quad (p₀ := 13 / 4) (a := 1 / 2) (b := 1)
    (x := fun t ↦ 2 - 1 / 2 * (1 - t)) (h := fun t ↦ 1 / 2 - (1 - t) ^ 2 / 16)
    (by fun_prop) (by fun_prop) (fun t ht ↦ by linarith [ht.1])
  have h_sp0_int : IntervalIntegrable (fun t ↦ speciesRevenue (13 / 4) 1 1 2
      (errataDecreasePath t 0) (stateInducedHarvest errataDecreaseProblem errataDecreasePath t 0) *
      Real.exp (-t)) volume 0 1 := by
    refine intervalIntegrable_half_pieces (F := ∅) hg₁ hg₂ (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · have hd0 : deriv (fun τ ↦ errataDecreasePath τ 0) t = -(1 / 2) := by
        simpa [errataDecreasePath, sub_eq_add_neg, neg_mul] using
          deriv_affine_tent_left 2 (-(1 / 2)) ht.1
      rw [stateInducedHarvest_apply, inverseHarvestRate_apply, hd0]
      simp only [errataDecreaseProblem, logisticGrowth_apply, speciesCoupling_apply,
        Finset.sum_filter, Fin.sum_univ_two, Fin.lt_def, errataDecreasePath,
        min_tent_eq_left ht.1.2.le, speciesRevenue_apply, Real.rpow_two]
      norm_num; ring
    · have hd0 : deriv (fun τ ↦ errataDecreasePath τ 0) t = 1 / 2 := by
        simpa [errataDecreasePath, sub_eq_add_neg, neg_mul] using
          deriv_affine_tent_right 2 (-(1 / 2)) ht.1
      rw [stateInducedHarvest_apply, inverseHarvestRate_apply, hd0]
      simp only [errataDecreaseProblem, logisticGrowth_apply, speciesCoupling_apply,
        Finset.sum_filter, Fin.sum_univ_two, Fin.lt_def, errataDecreasePath,
        min_tent_eq_right ht.1.1.le, speciesRevenue_apply, Real.rpow_two]
      norm_num; ring
  have hrest_int' : IntervalIntegrable
      (fun t ↦ (25 * min t (1 - t) - 3 / 32 * min t (1 - t) ^ 2) * Real.exp (-t)) volume 0 1 := by
    convert hrest_int using 2 with t; exact congrArg (· * Real.exp (-t)) (hrest_eq t).symm
  have hprofit_s : stateProfit errataDecreaseProblem errataDecreasePath =
      (∫ t in (0 : ℝ)..1, speciesRevenue (13 / 4) 1 1 2 (errataDecreasePath t 0)
        (stateInducedHarvest errataDecreaseProblem errataDecreasePath t 0) * Real.exp (-t)) +
      ∫ t in (0 : ℝ)..1, (25 * min t (1 - t) - 3 / 32 * min t (1 - t) ^ 2) * Real.exp (-t) := by
    rw [stateProfit_apply, fisheryProfit_def, show errataDecreaseProblem.horizon = 1 from rfl]
    rw [show (fun t ↦ discountedRevenue errataDecreaseProblem.econ errataDecreaseProblem.δ t
        (errataDecreasePath t) (stateInducedHarvest errataDecreaseProblem errataDecreasePath t)) =
        fun t ↦ speciesRevenue (13 / 4) 1 1 2 (errataDecreasePath t 0)
            (stateInducedHarvest errataDecreaseProblem errataDecreasePath t 0) * Real.exp (-t) +
          (25 * min t (1 - t) - 3 / 32 * min t (1 - t) ^ 2) * Real.exp (-t) by
      ext t; rw [discountedRevenue_apply, Fin.sum_univ_two, add_mul, ← hrest_eq t]
      simp only [errataDecreaseProblem, neg_one_mul]; norm_num]
    exact intervalIntegral.integral_add h_sp0_int hrest_int'
  linarith [errataDecrease_sp0_ge h_sp0_int, errataDecrease_sp1_ge hrest_int']

end SliceCounterexamples

end Papers.arxiv_2501_09452
