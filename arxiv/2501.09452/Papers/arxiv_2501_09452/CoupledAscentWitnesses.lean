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

public import Papers.arxiv_2501_09452.CoupledCoordinationMaximum
public import Papers.arxiv_2501_09452.CyclicCoordinateAscent

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Coupled Two-Species Witnesses, Coupled Theorem 1, Remark 2, and Plateau Stall

Concrete genuine-carrier witnesses for §§3.1, 3.2, and 3.4 of L. Bayón, P. Fortuny Ayuso,
P. J. García-Nieto, J. A. Otero, P. M. Suárez, and C. Tasis, *Mid-term bio-economic optimization
of multi-species fisheries* (`arXiv:2501.09452`, *Appl. Math. Model.* 66 (2019), 548–561), under
standard Lean axioms. Declarations: `coupledStarPath`, `coupledModelProblem`,
`coupledWitnessProblem`, `symmetricCoupledProblem`, `coupledDecoupledMatchProblem`,
`coupledModelProblem_isWellPosed`, `coupledModelProblem_isPureCompetition`,
`coupledStarPath_mem_admissibleSet`, `coupledModelProblem_isMaxOn_coupledCoordSlice`,
`coupledWitness_isMaxOn_coupledCoordSlice`, `symmetricCoupled_isCoupledCyclicSweep`,
`symmetricCoupled_strict_ascent_witness`, `coupledAscent_tendsto_witness`,
`coupledWitness_necessary_maximum_condition_witness`,
`coupledDecoupledMatch_necessary_maximum_condition_witness`,
`unreachable_literalUnidimSet_empty_witness`, `shootingMap_plateau_secant_stall_witness`.

## Source correspondence & formalization notes

`20180904-AMM-pesca.tex`, §§3.1, 3.2, 3.4 (Remark 2 at `776–777`, `\label{T1}`–`\label{T3}`).
Remark 2 emptiness and
plateau stall match `## Formalization Notes` in `Papers/arxiv_2501_09452/README.md`.
-/

@[expose] public section

namespace Papers.arxiv_2501_09452

open Dynamics MeasureTheory Set Filter
open scoped Topology

/-! ### Coupled two-species equilibrium, slice optimality, and ascent witnesses -/

section CoupledWitnesses

/-- Constant equilibrium trajectory `x*(t) = (2, 2)` for coupled two-species fishery
witnesses. -/
def coupledStarPath (_t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun _ ↦ 2

lemma coupledStarPath_def :
    coupledStarPath = fun _ : ℝ ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun _ ↦ 2 := rfl

@[simp, grind =]
lemma coupledStarPath_apply (t : ℝ) (i : Fin 2) : coupledStarPath t i = 2 := rfl

/-- Parametric competitive two-species fishery problem (`c₂ = 1/4`, `k = 4`, `r = 2`, `T = 1`,
`δ = 1`, endpoints `(2, 2)`, harvest box `[0, 2]`). -/
noncomputable def coupledModelProblem (p₀₀ p₀₁ : ℝ) : FisheryProblem 2 where
  bio := { r := fun _ ↦ 2, k := fun _ ↦ 4, c₂ := fun i j ↦ if i = j then 0 else 1 / 4,
           β₂ := fun _ _ ↦ 1, γ₂ := fun _ _ ↦ 1, c₃ := fun _ _ _ ↦ 0, β₃ := fun _ _ _ ↦ 0,
           γ₃ := fun _ _ _ ↦ 0 }
  econ := { p₀ := fun i ↦ if i = 0 then p₀₀ else p₀₁, p₁ := fun _ ↦ 1, c := fun _ ↦ 1,
            α := fun _ ↦ 2 }
  horizon := 1; δ := 1
  x₀ := (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun _ ↦ 2
  xT := (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun _ ↦ 2
  hMin := (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun _ ↦ 0
  hMax := (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun _ ↦ 2

/-- Coupled two-species witness problem (`K = 1 / 2` on species `0`). -/
noncomputable def coupledWitnessProblem : FisheryProblem 2 := coupledModelProblem (7 / 2) 2

/-- Symmetric coupled two-species witness problem (`K = 1 / 8` on both species). -/
noncomputable def symmetricCoupledProblem : FisheryProblem 2 :=
  coupledModelProblem (25 / 8) (25 / 8)

/-- Coupled two-species witness problem (`K = 1 / 6` on species `0`) matching the uncoupled
coordination multiplier. -/
noncomputable def coupledDecoupledMatchProblem : FisheryProblem 2 := coupledModelProblem (19 / 6) 3

/-- `coupledModelProblem p₀₀ p₀₁` is well-posed whenever `0 < p₀₀` and `0 < p₀₁`. -/
theorem coupledModelProblem_isWellPosed {p₀₀ p₀₁ : ℝ} (h0 : 0 < p₀₀) (h1 : 0 < p₀₁) :
    (coupledModelProblem p₀₀ p₀₁).IsWellPosed :=
  ⟨by norm_num [coupledModelProblem], by norm_num [coupledModelProblem],
    fun _ ↦ ⟨by norm_num [coupledModelProblem], by norm_num [coupledModelProblem]⟩,
    fun i ↦ by fin_cases i <;> simp [coupledModelProblem, h0, h1],
    fun _ ↦ by norm_num [coupledModelProblem], fun _ ↦ by norm_num [coupledModelProblem]⟩

/-- `coupledModelProblem p₀₀ p₀₁` satisfies the pure inter-species competition condition. -/
theorem coupledModelProblem_isPureCompetition (p₀₀ p₀₁ : ℝ) :
    (coupledModelProblem p₀₀ p₀₁).bio.IsPureCompetition :=
  ⟨fun i j _ ↦ by dsimp [coupledModelProblem]; split_ifs <;> norm_num,
    fun _ _ _ _ _ _ ↦ by norm_num [coupledModelProblem]⟩

private lemma coupledModel_invHarvest_self (p₀₀ p₀₁ : ℝ) (i : Fin 2) (z : ℝ → ℝ) (t dz : ℝ) :
    inverseHarvestRate (coupledModelProblem p₀₀ p₀₁).bio
      (coordUpdate coupledStarPath i z t) dz i = (3 / 2 : ℝ) * z t - (1 / 2) * z t ^ 2 - dz := by
  fin_cases i <;> simp [coupledModelProblem, inverseHarvestRate_apply, logisticGrowth_apply,
    speciesCoupling_apply, Finset.sum_filter, Fin.sum_univ_two] <;> ring

private lemma coupledModel_invHarvest_other (p₀₀ p₀₁ : ℝ) {i j : Fin 2} (hj : j ≠ i)
    (z : ℝ → ℝ) (t : ℝ) : inverseHarvestRate (coupledModelProblem p₀₀ p₀₁).bio
      (coordUpdate coupledStarPath i z t) 0 j = 2 - z t / 2 := by
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hj
    | (simp [coupledModelProblem, inverseHarvestRate_apply, logisticGrowth_apply,
        speciesCoupling_apply, Finset.sum_filter, Fin.sum_univ_two]; ring)

/-- The constant trajectory `coupledStarPath ≡ (2, 2)` is admissible for `coupledModelProblem`. -/
theorem coupledStarPath_mem_admissibleSet {p₀₀ p₀₁ : ℝ} :
    coupledStarPath ∈ admissibleSet (coupledModelProblem p₀₀ p₀₁) := by
  refine mem_admissibleSet_iff.mpr ⟨by ext i; simp [coupledModelProblem],
    by ext i; simp [coupledModelProblem],
    TauCeti.IsPiecewiseC1On.of_contDiffOn contDiff_const.contDiffOn, ∅, fun t _ i ↦ ?_⟩
  have hself : coupledStarPath t = coordUpdate coupledStarPath i (fun _ ↦ 2) t := by
    ext j; by_cases hj : j = i <;> simp [hj]
  rw [show deriv (fun s ↦ coupledStarPath s i) t = 0 from deriv_const t (2 : ℝ), hself,
    coupledModel_invHarvest_self]; norm_num [coupledModelProblem]

private lemma intervalIntegrable_of_bound_01 {f : ℝ → ℝ}
    (hf : AEMeasurable f (volume.restrict (Ioc 0 1))) (C : ℝ)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ C) : IntervalIntegrable f volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (IntegrableOn.of_bound
    measure_Ioc_lt_top hf.aestronglyMeasurable C ((ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall fun t ht ↦ (Real.norm_eq_abs _).le.trans
        (hb t (Ioc_subset_Icc_self ht)))))

private lemma coupledModel_lower_bound_pos {z : ℝ → ℝ} (hz1 : z 1 = 2)
    (hz_pw : TauCeti.IsPiecewiseC1On z 0 1) {F : Finset ℝ} (hF_lo : ∀ t ∈ Ioo 0 1 \ (F : Set ℝ),
      0 ≤ (3 / 2 : ℝ) * z t - (1 / 2) * z t ^ 2 - deriv z t) :
    ∀ t ∈ Icc (0 : ℝ) 1, 2 * Real.exp (-(3 / 2)) ≤ z t := fun t ht ↦ by
  obtain ⟨F₀, hF₀⟩ := hz_pw.exists_finset_differentiableAt
  let w : ℝ → ℝ := fun τ ↦ Real.exp (-(3 / 2 : ℝ) * τ) * z τ
  have hexp_c : Continuous fun τ : ℝ ↦ Real.exp (-(3 / 2 : ℝ) * τ) := by fun_prop
  have hw_cont : ContinuousOn w (uIcc t 1) := uIcc_of_le ht.2 ▸ hexp_c.continuousOn.mul
    ((uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hz_pw.continuousOn).mono
      (Icc_subset_Icc ht.1 le_rfl))
  have hw_deriv : ∀ τ ∈ Ioo (min t 1) (max t 1) \ (F₀ : Set ℝ), HasDerivAt w
      (Real.exp (-(3 / 2 : ℝ) * τ) * (deriv z τ - (3 / 2) * z τ)) τ := fun τ hτ ↦ by
    rw [min_eq_left ht.2, max_eq_right ht.2] at hτ
    have hτ_01 : τ ∈ Ioo (min (0 : ℝ) 1) (max 0 1) \ (F₀ : Set ℝ) := by
      rw [min_eq_left zero_le_one, max_eq_right zero_le_one]
      exact ⟨⟨ht.1.trans_lt hτ.1.1, hτ.1.2⟩, hτ.2⟩
    convert (((hasDerivAt_id' τ).const_mul (-(3 / 2 : ℝ))).exp).fun_mul
      (hF₀ τ hτ_01).hasDerivAt using 1; ring
  have hsub := uIcc_subset_uIcc (mem_uIcc_of_le ht.1 ht.2) right_mem_uIcc
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset hw_cont hw_deriv
    (((hz_pw.intervalIntegrable_deriv.mono_set hsub).sub ((hz_pw.continuousOn.mono
      hsub).intervalIntegrable.const_mul (3 / 2))).continuousOn_mul hexp_c.continuousOn)
  have hnonpos : ∫ τ in t..1, Real.exp (-(3 / 2 : ℝ) * τ) * (deriv z τ - (3 / 2) * z τ) ≤ 0 := by
    rw [← neg_nonneg, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg_of_ae_restrict ht.2
      ((ae_restrict_iff' measurableSet_Icc).mpr ?_)
    filter_upwards [ae_notMem_finset_real (insert t (insert 1 (F ∪ F₀)))] with τ hτ hτ_Icc
    have hlo := hF_lo τ ⟨⟨ht.1.trans_lt (hτ_Icc.1.lt_of_ne' fun h ↦ hτ (by simp [h])),
      hτ_Icc.2.lt_of_ne fun h ↦ hτ (by simp [h])⟩, fun h ↦ hτ (by simp [h])⟩
    rw [neg_mul_eq_mul_neg, show deriv z τ - (3 / 2 : ℝ) * z τ =
      -((1 / 2) * z τ ^ 2 + ((3 / 2) * z τ - (1 / 2) * z τ ^ 2 - deriv z τ)) by ring, neg_neg]
    exact mul_nonneg (Real.exp_pos _).le (add_nonneg (by positivity) hlo)
  have hw_le : 2 * Real.exp (-(3 / 2)) ≤ Real.exp (-(3 / 2 : ℝ) * t) * z t := by
    linarith [show w 1 = 2 * Real.exp (-(3 / 2)) by simp [w, hz1, mul_comm],
      show w t = Real.exp (-(3 / 2 : ℝ) * t) * z t from rfl]
  have hz_gt : 0 < z t := by nlinarith [Real.exp_pos (-(3 / 2 : ℝ) * t), Real.exp_pos (-(3 / 2))]
  nlinarith [Real.exp_le_one_iff.mpr (by nlinarith [ht.1] : -(3 / 2 : ℝ) * t ≤ 0)]

private lemma coupledModel_L0_integrable (p₀_i p₀_j : ℝ) {z u_z : ℝ → ℝ}
    (hz_cont : ContinuousOn z (Icc 0 1))
    (hz_lo : ∀ t ∈ Icc (0 : ℝ) 1, 2 * Real.exp (-(3 / 2)) ≤ z t)
    (hu_z_mem : ∀ t ∈ Icc (0 : ℝ) 1, u_z t ∈ Icc (0 : ℝ) 2)
    (hz_ae : AEMeasurable z (volume.restrict (Ioc 0 1)))
    (hu_z_ae : AEMeasurable u_z (volume.restrict (Ioc 0 1))) :
    IntervalIntegrable (fun t ↦ -(speciesRevenue p₀_i 1 1 2 (z t) (u_z t) +
      (p₀_j * (2 - z t / 2) - (3 / 2) * (2 - z t / 2) ^ 2)) * Real.exp (-t)) volume 0 1 := by
  obtain ⟨M_z, hM_z⟩ := (isCompact_Icc.image_of_continuousOn hz_cont).bddAbove
  have hc_pos : 0 < 2 * Real.exp (-(3 / 2)) := mul_pos two_pos (Real.exp_pos _)
  refine intervalIntegrable_of_bound_01 ?_ (|p₀_i| * 2 + 4 + 4 / (2 * Real.exp (-(3 / 2))) +
      |p₀_j| * (2 + M_z / 2) + (3 / 2) * (2 + M_z / 2) ^ 2) fun t ht_Icc ↦ ?_
  · simp only [speciesRevenue_apply]
    have h2my : AEMeasurable (fun t ↦ 2 - z t / 2) (volume.restrict (Ioc 0 1)) :=
      (aemeasurable_const (b := (2 : ℝ))).sub (hz_ae.div_const 2)
    exact ((((aemeasurable_const.mul hu_z_ae).sub (aemeasurable_const.mul
      (hu_z_ae.pow_const 2))).sub ((aemeasurable_const.mul (hu_z_ae.pow_const 2)).div hz_ae)).add
      ((aemeasurable_const.mul h2my).sub (aemeasurable_const.mul
        (h2my.pow_const 2)))).neg.mul aemeasurable_id.neg.exp
  · have hu_bnd := hu_z_mem t ht_Icc; have hz_lo_t := hz_lo t ht_Icc
    have hz_pos_t := hc_pos.trans_le hz_lo_t; have hz_le_M := hM_z ⟨t, ht_Icc, rfl⟩
    have hu_sq : u_z t ^ 2 ≤ 4 := by nlinarith [hu_bnd.1, hu_bnd.2]
    have hrev_i : |speciesRevenue p₀_i 1 1 2 (z t) (u_z t)| ≤
        |p₀_i| * 2 + 4 + 4 / (2 * Real.exp (-(3 / 2))) := by
      rw [speciesRevenue_apply, Real.rpow_two, one_mul]
      have h1 : |p₀_i * u_z t| ≤ |p₀_i| * 2 := by
        rw [abs_mul, abs_of_nonneg hu_bnd.1]; gcongr; exact hu_bnd.2
      have h2 : |u_z t ^ 2| ≤ 4 := by rw [abs_of_nonneg (sq_nonneg _)]; exact hu_sq
      have h3 : |u_z t ^ 2 / z t| ≤ 4 / (2 * Real.exp (-(3 / 2))) := by
        rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hz_pos_t.le)]
        exact div_le_div₀ (by norm_num) hu_sq hc_pos hz_lo_t
      exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) h3)
    have h2my : |2 - z t / 2| ≤ 2 + M_z / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h2my_nn : 0 ≤ 2 + M_z / 2 := (abs_nonneg _).trans h2my
    have hrev_j : |p₀_j * (2 - z t / 2) - (3 / 2 : ℝ) * (2 - z t / 2) ^ 2| ≤ |p₀_j| *
        (2 + M_z / 2) + (3 / 2) * (2 + M_z / 2) ^ 2 := (abs_sub _ _).trans (add_le_add
      (by rw [abs_mul]; gcongr)
      (by rw [abs_mul, abs_pow, show |(3 / 2 : ℝ)| = 3 / 2 by norm_num]; gcongr))
    rw [abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul ((abs_add_le _ _).trans (add_le_add hrev_i hrev_j))
      (Real.exp_le_one_iff.mpr (by linarith [ht_Icc.1])) (Real.exp_pos _).le
      (by positivity)).trans_eq (by ring)

private lemma coupledModel_stateProfit_coordUpdate (p₀₀ p₀₁ : ℝ) (i : Fin 2)
    {z u_z : ℝ → ℝ} {F : Finset ℝ} (hode : ∀ t ∈ Ioo 0 1 \ (F : Set ℝ),
      u_z t = (3 / 2 : ℝ) * z t - (1 / 2) * z t ^ 2 - deriv z t) :
    let p₀_i : ℝ := if i = 0 then p₀₀ else p₀₁; let p₀_j : ℝ := if i = 0 then p₀₁ else p₀₀
    stateProfit (coupledModelProblem p₀₀ p₀₁) (coordUpdate coupledStarPath i z) =
      -(∫ t in (0 : ℝ)..1, -(speciesRevenue p₀_i 1 1 2 (z t) (u_z t) +
        (p₀_j * (2 - z t / 2) - (3 / 2) * (2 - z t / 2) ^ 2)) * Real.exp (-t)) := by
  intro p₀_i p₀_j
  rw [stateProfit_apply, fisheryProfit_def, show (coupledModelProblem p₀₀ p₀₁).horizon = 1 from rfl,
    ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr_ae ?_; rw [uIoc_of_le zero_le_one]
  filter_upwards [ae_notMem_finset_real (insert 1 F)] with t ht ht_Ioc
  have hi_eq : stateInducedHarvest (coupledModelProblem p₀₀ p₀₁)
      (coordUpdate coupledStarPath i z) t i = u_z t := by
    rw [stateInducedHarvest_apply, funext (coordUpdate_apply_same coupledStarPath i z),
      coupledModel_invHarvest_self, hode t ⟨⟨ht_Ioc.1, ht_Ioc.2.lt_of_ne fun h ↦
        ht (by simp [h])⟩, fun h ↦ ht (by simp [h])⟩]
  have hother : ∀ {j : Fin 2}, j ≠ i → stateInducedHarvest (coupledModelProblem p₀₀ p₀₁)
      (coordUpdate coupledStarPath i z) t j = 2 - z t / 2 := fun {j} hj ↦ by
    rw [stateInducedHarvest_apply, show deriv (fun τ ↦ coordUpdate coupledStarPath i z τ j) t = 0
      from (funext fun τ ↦ by simp [hj] : (fun τ ↦ coordUpdate coupledStarPath i z τ j) =
        fun _ ↦ 2) ▸ deriv_const t (2 : ℝ), coupledModel_invHarvest_other _ _ hj]
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
    · rw [discountedRevenue_apply, Fin.sum_univ_two, hi_eq, hother (by decide)]
      simp [coupledModelProblem, speciesRevenue_apply, p₀_i, p₀_j]; ring

private lemma coupledModel_stateProfit_star (p₀₀ p₀₁ : ℝ) (i : Fin 2) :
    let p₀_i : ℝ := if i = 0 then p₀₀ else p₀₁; let p₀_j : ℝ := if i = 0 then p₀₁ else p₀₀
    let L0 : ℝ → ℝ → ℝ → ℝ := fun t y v ↦ -(speciesRevenue p₀_i 1 1 2 y v +
      (p₀_j * (2 - y / 2) - (3 / 2) * (2 - y / 2) ^ 2)) * Real.exp (-t)
    IntervalIntegrable (fun t ↦ L0 t 2 1) volume 0 1 ∧
      stateProfit (coupledModelProblem p₀₀ p₀₁) coupledStarPath =
        -(∫ t in (0 : ℝ)..1, L0 t 2 1) := by
  intro p₀_i p₀_j L0
  have hupd : coordUpdate coupledStarPath i (fun _ ↦ 2) = coupledStarPath := by
    ext t j; by_cases hj : j = i <;> simp [hj]
  exact ⟨coupledModel_L0_integrable p₀_i p₀_j continuousOn_const (fun _ _ ↦ by
      linarith [Real.exp_le_one_iff.mpr (by norm_num : -(3 / 2 : ℝ) ≤ 0)])
      (fun _ _ ↦ ⟨by norm_num, by norm_num⟩) aemeasurable_const aemeasurable_const,
    hupd ▸ coupledModel_stateProfit_coordUpdate p₀₀ p₀₁ i (z := fun _ ↦ 2) (u_z := fun _ ↦ 1)
      (F := ∅) fun t _ ↦ by rw [deriv_const']; norm_num⟩

private lemma coupledModel_u_aemeasurable {z : ℝ → ℝ} (hz_pw : TauCeti.IsPiecewiseC1On z 0 1)
    (hz_ae : AEMeasurable z (volume.restrict (Ioc 0 1))) (F : Finset ℝ) :
    AEMeasurable (fun t ↦ if t ∈ Ioo 0 1 \ (F : Set ℝ) then
      (3 / 2 : ℝ) * z t - (1 / 2) * z t ^ 2 - deriv z t else 0)
      (volume.restrict (Ioc 0 1)) := by
  have hdz := hz_pw.intervalIntegrable_deriv.aestronglyMeasurable_restrict_uIoc
  rw [uIoc_of_le zero_le_one] at hdz
  refine (((aemeasurable_const (b := (3 / 2 : ℝ))).mul hz_ae).sub ((aemeasurable_const
    (b := (1 / 2 : ℝ))).mul (hz_ae.pow_const 2))).sub hdz.aemeasurable |>.congr ?_
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [ae_notMem_finset_real (insert 1 F)] with t ht ht_Ioc
  exact (ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot
    ⟨⟨ht_Ioc.1, ht_Ioc.2.lt_of_ne fun h ↦ ht (by simp [h])⟩, fun h ↦ ht (by simp [h])⟩)).symm

private lemma coupledModel_bolza_minorant {p₀_i p₀_j K : ℝ} (hK : -3 / 4 < K)
    (hp_i : p₀_i = 3 + K) (hp_j : 2 * p₀_j = 7 - 6 * K) {z u_z : ℝ → ℝ} (hz0 : z 0 = 2)
    (hz1 : z 1 = 2) (hz_pw : TauCeti.IsPiecewiseC1On z 0 1)
    (hz_pos : ∀ t ∈ Icc (0 : ℝ) 1, 2 * Real.exp (-(3 / 2)) ≤ z t)
    (hu_z_mem : ∀ t ∈ Icc (0 : ℝ) 1, u_z t ∈ Icc (0 : ℝ) 2)
    (hz_ae : AEMeasurable z (volume.restrict (Ioc 0 1)))
    (hu_z_ae : AEMeasurable u_z (volume.restrict (Ioc 0 1))) {F : Finset ℝ}
    (hode : ∀ t ∈ Ioo 0 1 \ (F : Set ℝ),
      u_z t = (3 / 2 : ℝ) * z t - (1 / 2) * z t ^ 2 - deriv z t) :
    let L0 : ℝ → ℝ → ℝ → ℝ := fun t y v ↦ -(speciesRevenue p₀_i 1 1 2 y v +
      (p₀_j * (2 - y / 2) - (3 / 2) * (2 - y / 2) ^ 2)) * Real.exp (-t)
    (∫ t in (0 : ℝ)..1, L0 t 2 1) ≤ ∫ t in (0 : ℝ)..1, L0 t (z t) (u_z t) := by
  intro L0
  let f0 : ℝ → ℝ → ℝ → ℝ := fun _ y v ↦ (3 / 2) * y - (1 / 2) * y ^ 2 - v
  let Llow : ℝ → ℝ → ℝ → ℝ := fun t y v ↦ -((2 + K) * v - v ^ 2 + y / 4 +
    (p₀_j * (2 - y / 2) - (3 / 2) * (2 - y / 2) ^ 2)) * Real.exp (-t)
  let Ω : Set ℝ := Icc 0 2; let p : ℝ → ℝ := fun t ↦ -K * Real.exp (-t)
  let p' : ℝ → ℝ := fun t ↦ K * Real.exp (-t)
  have hz_cont : ContinuousOn z (Icc 0 1) :=
    (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)) ▸ hz_pw.continuousOn
  obtain ⟨M_z, hM_z⟩ := (isCompact_Icc.image_of_continuousOn hz_cont).bddAbove
  have hc_pos : 0 < 2 * Real.exp (-(3 / 2)) := mul_pos two_pos (Real.exp_pos _)
  have hL0_int_z := coupledModel_L0_integrable p₀_i p₀_j hz_cont hz_pos hu_z_mem hz_ae hu_z_ae
  have hsurp_int : IntervalIntegrable
      (fun t ↦ ((u_z t - z t / 2) ^ 2 / z t) * Real.exp (-t)) volume 0 1 := by
    refine intervalIntegrable_of_bound_01
      ((((hu_z_ae.sub (hz_ae.div_const 2)).pow_const 2).div hz_ae).mul aemeasurable_id.neg.exp)
      ((2 + M_z / 2) ^ 2 / (2 * Real.exp (-(3 / 2)))) fun t ht_Icc ↦ ?_
    have hu_bnd := hu_z_mem t ht_Icc; have hz_lo_t := hz_pos t ht_Icc
    have hz_pos_t := hc_pos.trans_le hz_lo_t; have hz_le_M := hM_z ⟨t, ht_Icc, rfl⟩
    have hdiff_abs : |u_z t - z t / 2| ≤ 2 + M_z / 2 :=
      abs_le.mpr ⟨by linarith [hu_bnd.1], by linarith [hu_bnd.2]⟩
    have hu_sq : (u_z t - z t / 2) ^ 2 ≤ (2 + M_z / 2) ^ 2 :=
      (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hdiff_abs 2)
    rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (div_nonneg (sq_nonneg _) hz_pos_t.le)]
    exact (mul_le_mul (div_le_div₀ (by positivity) hu_sq hc_pos hz_lo_t) (Real.exp_le_one_iff.mpr
      (by linarith [ht_Icc.1])) (Real.exp_pos _).le (by positivity)).trans_eq (mul_one _)
  have hLlow_int : IntervalIntegrable (fun t ↦ Llow t (z t) (u_z t)) volume 0 1 := by
    refine (hL0_int_z.sub hsurp_int).congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc, uIoc_of_le zero_le_one]
    filter_upwards with t ht
    have hzt : z t ≠ 0 := (hc_pos.trans_le (hz_pos t (Ioc_subset_Icc_self ht))).ne'
    dsimp only [Llow, L0]; simp only [speciesRevenue_apply, Real.rpow_two, hp_i]
    field_simp [hzt]; ring
  have hexp_int : ∀ c : ℝ, IntervalIntegrable (fun t ↦ c * Real.exp (-t)) volume 0 1 := fun c ↦
    (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).continuousOn.intervalIntegrable
  have hadm_star : IsPiecewiseAdmissibleProcess f0 Llow Ω 0 1 2 (fun _ ↦ 2) (fun _ ↦ 1) :=
    IsPiecewiseAdmissibleProcess.of_isPiecewiseC1On zero_le_one rfl
      (TauCeti.IsPiecewiseC1On.of_contDiffOn contDiff_const.contDiffOn) (fun _ _ ↦ ⟨by norm_num,
        by norm_num⟩) (hexp_int _) (F := ∅) fun t _ ↦ by simp [f0]; norm_num
  have hadm_z : IsPiecewiseAdmissibleProcess f0 Llow Ω 0 1 2 z u_z :=
    IsPiecewiseAdmissibleProcess.of_isPiecewiseC1On zero_le_one hz0 hz_pw hu_z_mem hLlow_int
      (F := F) fun t ht ↦ by dsimp [f0]; rw [hode t ht]; ring
  have hmin : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Ω, pontryaginHamiltonian f0 Llow t 2 (p t) 1 ≤
      pontryaginHamiltonian f0 Llow t 2 (p t) u := fun t _ u _ ↦ by
    rw [← sub_nonneg, show pontryaginHamiltonian f0 Llow t 2 (p t) u - pontryaginHamiltonian f0
      Llow t 2 (p t) 1 = (u - 1) ^ 2 * Real.exp (-t) by
        simp [pontryaginHamiltonian_apply, f0, Llow, p]; ring]; positivity
  have h_pj : p₀_j = (7 - 6 * K) / 2 := by linarith
  have hadj : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ y : ℝ, ∀ u ∈ Ω, -inner ℝ (p' t) (y - 2) ≤
      pontryaginHamiltonian f0 Llow t y (p t) u -
        pontryaginHamiltonian f0 Llow t 2 (p t) u := fun t _ y u _ ↦ by
    have hpos : 0 ≤ (3 / 8 + K / 2) * (y - 2) ^ 2 * Real.exp (-t) :=
      mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (Real.exp_pos _).le
    linarith [show pontryaginHamiltonian f0 Llow t y (p t) u - pontryaginHamiltonian f0 Llow t 2
      (p t) u + inner ℝ (p' t) (y - 2) = (3 / 8 + K / 2) * (y - 2) ^ 2 * Real.exp (-t) by
        simp [pontryaginHamiltonian_apply, f0, Llow, p, p', h_pj]; ring]
  have hp_deriv : ∀ t ∈ Ioo 0 1 \ ((∅ : Finset ℝ) : Set ℝ), HasDerivAt p (p' t) t := fun t _ ↦ by
    convert ((hasDerivAt_id' t).neg.exp).const_mul (-K) using 1; dsimp [p']; ring
  have hbolza_low := bolzaCost_le_of_pontryagin_fixed_endpoint (Φ := fun _ ↦ 0) zero_le_one
    hadm_star rfl (continuous_const.mul (Real.continuous_exp.comp
      continuous_neg)).continuousOn (hexp_int K) hp_deriv hmin hadj hadm_z hz1
  simp only [bolzaCost_apply, add_zero] at hbolza_low
  have hLlow_le_L0 : (∫ t in (0 : ℝ)..1, Llow t (z t) (u_z t)) ≤
      ∫ t in (0 : ℝ)..1, L0 t (z t) (u_z t) := by
    refine intervalIntegral.integral_mono_on zero_le_one hLlow_int hL0_int_z fun t ht ↦ ?_
    have hz_pos_t : 0 < z t := hc_pos.trans_le (hz_pos t ht)
    rw [← sub_nonneg, show L0 t (z t) (u_z t) - Llow t (z t) (u_z t) = ((u_z t - z t / 2) ^ 2 /
      z t) * Real.exp (-t) by dsimp only [Llow, L0]; simp only [speciesRevenue_apply,
        Real.rpow_two, hp_i]; field_simp [hz_pos_t.ne']; ring]; positivity
  have hL0_star_eq : (∫ t in (0 : ℝ)..1, Llow t 2 1) = ∫ t in (0 : ℝ)..1, L0 t 2 1 :=
    intervalIntegral.integral_congr fun t _ ↦ by
      dsimp only [Llow, L0]; simp only [speciesRevenue_apply, Real.rpow_two, hp_i]; ring
  exact hL0_star_eq ▸ hbolza_low.trans hLlow_le_L0

/-- **Parametric coupled-slice global optimality:** for any `p₀₀, p₀₁, K : ℝ` and `i : Fin 2`
with `-3 / 4 < K`, `p_{0,i} = 3 + K`, and `2 * p_{0,j} = 7 - 6 * K` (`j ≠ i`), the constant
trajectory `2` lies in `coupledCoordSlice (coupledModelProblem p₀₀ p₀₁) coupledStarPath i` and
globally maximizes `z ↦ stateProfit (coupledModelProblem p₀₀ p₀₁) (coordUpdate coupledStarPath i z)`
over that slice. -/
theorem coupledModelProblem_isMaxOn_coupledCoordSlice {p₀₀ p₀₁ K : ℝ} {i : Fin 2}
    (hK : -3 / 4 < K) (hp_i : (if i = 0 then p₀₀ else p₀₁) = 3 + K)
    (hp_j : 2 * (if i = 0 then p₀₁ else p₀₀) = 7 - 6 * K) :
    (fun _ : ℝ ↦ (2 : ℝ)) ∈ coupledCoordSlice (coupledModelProblem p₀₀ p₀₁) coupledStarPath i ∧
      IsMaxOn (fun z ↦ stateProfit (coupledModelProblem p₀₀ p₀₁)
          (coordUpdate coupledStarPath i z))
        (coupledCoordSlice (coupledModelProblem p₀₀ p₀₁) coupledStarPath i) (fun _ ↦ 2) := by
  let P := coupledModelProblem p₀₀ p₀₁
  have hconst_eq : coordUpdate coupledStarPath i (fun _ ↦ 2) = coupledStarPath := by
    ext t j; by_cases hj : j = i <;> simp [hj]
  refine ⟨by rw [mem_coupledCoordSlice_iff, hconst_eq]; exact coupledStarPath_mem_admissibleSet,
    fun z hz ↦ ?_⟩
  obtain ⟨hz0, hz1, hz_pw, F, hF⟩ := mem_admissibleSet_iff.mp (mem_coupledCoordSlice_iff.mp hz)
  have hz_pw_i : TauCeti.IsPiecewiseC1On z 0 1 := ((PiLp.proj (p := 2) (𝕜 := ℝ)
    (fun _ : Fin 2 ↦ ℝ) i).contDiff.contDiffOn.comp_isPiecewiseC1On hz_pw
      (mapsTo_univ _ _)).congr fun t _ ↦ (coordUpdate_apply_same coupledStarPath i z t).symm
  have hz0_i : z 0 = 2 := by simpa [P, coupledModelProblem] using congrArg (· i) hz0
  have hz1_i : z 1 = 2 := by simpa [P, coupledModelProblem] using congrArg (· i) hz1
  have hz_pos : ∀ t ∈ Icc (0 : ℝ) 1, 2 * Real.exp (-(3 / 2)) ≤ z t :=
    coupledModel_lower_bound_pos hz1_i hz_pw_i (F := F) fun t ht ↦ by
      have hlo := (hF t (by simpa [P, coupledModelProblem] using ht) i).1
      rw [funext (coordUpdate_apply_same coupledStarPath i z), coupledModel_invHarvest_self] at hlo
      simpa [P, coupledModelProblem] using hlo
  let u_z : ℝ → ℝ := fun t ↦ if t ∈ Ioo 0 1 \ (F : Set ℝ) then
    (3 / 2 : ℝ) * z t - (1 / 2) * z t ^ 2 - deriv z t else 0
  have hu_z_mem : ∀ t ∈ Icc (0 : ℝ) 1, u_z t ∈ Icc (0 : ℝ) 2 := fun t _ ↦ by
    dsimp [u_z]; split_ifs with ht
    · have hmem := hF t (by simpa [P, coupledModelProblem] using ht) i
      rw [funext (coordUpdate_apply_same coupledStarPath i z), coupledModel_invHarvest_self] at hmem
      simpa [P, coupledModelProblem] using hmem
    · exact ⟨le_rfl, by norm_num⟩
  have hz_ae : AEMeasurable z (volume.restrict (Ioc 0 1)) := (((uIcc_of_le (zero_le_one :
    (0 : ℝ) ≤ 1) ▸ hz_pw_i.continuousOn).mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc).aemeasurable
  have hode_z : ∀ t ∈ Ioo 0 1 \ (F : Set ℝ), u_z t = (3 / 2 : ℝ) * z t - (1 / 2) * z t ^ 2 -
      deriv z t := fun _ ht ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h ht)
  have hbolza := coupledModel_bolza_minorant hK hp_i hp_j hz0_i hz1_i hz_pw_i
    hz_pos hu_z_mem hz_ae (coupledModel_u_aemeasurable hz_pw_i hz_ae F) hode_z
  have hprof_z := coupledModel_stateProfit_coordUpdate p₀₀ p₀₁ i hode_z
  obtain ⟨_, hprof_star⟩ := coupledModel_stateProfit_star p₀₀ p₀₁ i
  change stateProfit P (coordUpdate coupledStarPath i z) ≤
    stateProfit P (coordUpdate coupledStarPath i (fun _ ↦ 2))
  rw [hconst_eq, hprof_z, hprof_star]; linarith

/-- For `coupledWitnessProblem` (`K = 1 / 2`), the constant trajectory `2` maximizes
`stateProfit` over the species-`0` coupled coordinate slice at `coupledStarPath`. -/
theorem coupledWitness_isMaxOn_coupledCoordSlice :
    (fun _ : ℝ ↦ (2 : ℝ)) ∈ coupledCoordSlice coupledWitnessProblem coupledStarPath 0 ∧
      IsMaxOn (fun z ↦ stateProfit coupledWitnessProblem (coordUpdate coupledStarPath 0 z))
        (coupledCoordSlice coupledWitnessProblem coupledStarPath 0) (fun _ ↦ 2) :=
  coupledModelProblem_isMaxOn_coupledCoordSlice (K := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)

/-- `coupledStarPath` is a fixed point of `IsCoupledCyclicSweep` for `symmetricCoupledProblem`
(`K = 1 / 8` on both species). -/
theorem symmetricCoupled_isCoupledCyclicSweep :
    IsCoupledCyclicSweep symmetricCoupledProblem coupledStarPath coupledStarPath := by
  refine ⟨fun _ ↦ coupledStarPath, rfl, rfl, fun i ↦ ?_⟩
  have hmax := coupledModelProblem_isMaxOn_coupledCoordSlice (p₀₀ := 25 / 8) (p₀₁ := 25 / 8)
    (K := 1 / 8) (i := i) (by norm_num) (by fin_cases i <;> norm_num) (by fin_cases i <;> norm_num)
  exact ⟨fun _ ↦ 2, hmax.1, hmax.2, by ext t j; by_cases hj : j = i <;> simp [hj]⟩

private lemma min_tent_mem_Icc {t : ℝ} (ht : t ∈ Icc 0 1) : min t (1 - t) ∈ Icc 0 (1 / 2) :=
  ⟨le_min ht.1 (by linarith [ht.2]),
    min_le_iff.mpr (by rcases le_total t (1 / 2) with h | h <;> [left; right] <;> linarith)⟩

private lemma isPiecewiseC1On_min_tent :
    TauCeti.IsPiecewiseC1On (fun t : ℝ ↦ min t (1 - t)) 0 1 :=
  ((TauCeti.IsPiecewiseC1On.of_contDiffOn (a := (0 : ℝ)) (b := 1 / 2) contDiff_id.contDiffOn).if_le
    (TauCeti.IsPiecewiseC1On.of_contDiffOn (a := (1 / 2 : ℝ)) (b := 1)
      ((contDiff_const (c := (1 : ℝ))).sub contDiff_id).contDiffOn) (by norm_num) (by norm_num)
    (by norm_num)).congr fun t _ ↦ by simp only [id_eq, min_def]; split_ifs <;> linarith

private lemma hasDerivAt_affine_tent_left (a c : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 (1 / 2)) :
    HasDerivAt (fun τ : ℝ ↦ a + c * min τ (1 - τ)) c t := by
  convert (hasDerivAt_const t a).fun_add (((hasDerivAt_id' t).congr_of_eventuallyEq
    (f₁ := fun τ : ℝ ↦ min τ (1 - τ)) (Filter.eventually_of_mem (Iio_mem_nhds ht.2) fun _ hτ ↦
      min_eq_left (by linarith [hτ.le]))).const_mul c) using 1; ring

private lemma hasDerivAt_affine_tent_right (a c : ℝ) {t : ℝ} (ht : t ∈ Ioo (1 / 2) 1) :
    HasDerivAt (fun τ : ℝ ↦ a + c * min τ (1 - τ)) (-c) t := by
  have hd : HasDerivAt (fun τ : ℝ ↦ 1 - τ) (-1) t := by
    simpa only [zero_sub] using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
  convert (hasDerivAt_const t a).fun_add ((hd.congr_of_eventuallyEq
    (f₁ := fun τ : ℝ ↦ min τ (1 - τ)) (Filter.eventually_of_mem (Ioi_mem_nhds ht.1) fun _ hτ ↦
      min_eq_right (by linarith [hτ.le]))).const_mul c) using 1; ring

/-- Strict coupled coordinate ascent step witness on `symmetricCoupledProblem`: starting from
the admissible tent perturbation `s₀`, a single coupled coordinate maximization step on species
`0` reaches `coupledStarPath` with strictly higher multi-species profit. -/
theorem symmetricCoupled_strict_ascent_witness :
    let s₀ (t : ℝ) : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i ↦
      if i = 0 then 2 - (1 / 2) * min t (1 - t) else 2
    s₀ ∈ admissibleSet symmetricCoupledProblem ∧
      IsCoupledCoordStep symmetricCoupledProblem 0 s₀ coupledStarPath ∧
      stateProfit symmetricCoupledProblem s₀ <
        stateProfit symmetricCoupledProblem coupledStarPath := by
  intro s₀
  let z₀ : ℝ → ℝ := fun t ↦ 2 - (1 / 2) * min t (1 - t)
  have hs₀_upd : s₀ = coordUpdate coupledStarPath 0 z₀ := by ext t i; fin_cases i <;> simp [s₀, z₀]
  have hz₀_tent : z₀ = fun τ ↦ 2 + -(1 / 2) * min τ (1 - τ) := by ext τ; dsimp [z₀]; ring
  have hz₀_cont : Continuous z₀ := by dsimp [z₀]; fun_prop
  have hz₀_pw : TauCeti.IsPiecewiseC1On z₀ 0 1 := ((contDiff_const.add
    (contDiff_const.mul contDiff_id) : ContDiff ℝ 1 (fun r : ℝ ↦ 2 + -(1 / 2) * r)).contDiffOn
      |>.comp_isPiecewiseC1On isPiecewiseC1On_min_tent (mapsTo_univ _ _)).congr fun t _ ↦ by
        dsimp [z₀]; ring
  have hz₀_box : ∀ t ∈ Ioo 0 1 \ (({1 / 2} : Finset ℝ) : Set ℝ),
      (3 / 2 : ℝ) * z₀ t - (1 / 2) * z₀ t ^ 2 - deriv z₀ t ∈ Icc (0 : ℝ) 2 := fun t ht ↦ by
    rcases lt_or_gt_of_ne (fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_singleton.mpr h))) with
      ht_lt | ht_gt
    · have ht_L : t ∈ Ioo 0 (1 / 2) := ⟨ht.1.1, ht_lt⟩
      rw [show deriv z₀ t = -(1 / 2) from
        hz₀_tent ▸ (hasDerivAt_affine_tent_left 2 (-(1 / 2)) ht_L).deriv]
      simp only [z₀, min_eq_left (by linarith : t ≤ 1 - t)]
      constructor <;> nlinarith [ht_L.1, ht_L.2]
    · have ht_R : t ∈ Ioo (1 / 2) 1 := ⟨ht_gt, ht.1.2⟩
      rw [show deriv z₀ t = 1 / 2 by
        rw [hz₀_tent]; simpa only [neg_neg] using
          (hasDerivAt_affine_tent_right 2 (-(1 / 2)) ht_R).deriv]
      simp only [z₀, min_eq_right (by linarith : 1 - t ≤ t)]
      constructor <;> nlinarith [ht_R.1, ht_R.2]
  have hs₀_adm : s₀ ∈ admissibleSet symmetricCoupledProblem := by
    rw [mem_admissibleSet_iff]
    refine ⟨by ext i; simp [s₀, symmetricCoupledProblem, coupledModelProblem],
      by ext i; simp [s₀, symmetricCoupledProblem, coupledModelProblem],
      hs₀_upd ▸ isPiecewiseC1On_coordUpdate (TauCeti.IsPiecewiseC1On.of_contDiffOn
        contDiff_const.contDiffOn) hz₀_pw, {1 / 2}, fun t ht i ↦ ?_⟩
    rw [show symmetricCoupledProblem.horizon = 1 from rfl] at ht
    have hs₀_t : s₀ t = coordUpdate coupledStarPath 0 z₀ t := congrFun hs₀_upd t
    have hbox : inverseHarvestRate (coupledModelProblem (25 / 8) (25 / 8)).bio (s₀ t)
        (deriv (fun τ ↦ s₀ τ i) t) i ∈ Icc (0 : ℝ) 2 := by
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
      · rw [show (fun τ ↦ s₀ τ 0) = z₀ from rfl, hs₀_t, coupledModel_invHarvest_self]
        exact hz₀_box t ht
      · have htent := min_tent_mem_Icc (Ioo_subset_Icc_self ht.1)
        rw [show deriv (fun τ ↦ s₀ τ 1) t = 0 from deriv_const t (2 : ℝ), hs₀_t,
          coupledModel_invHarvest_other _ _ (by decide : (1 : Fin 2) ≠ 0)]
        simp only [z₀]; constructor <;> linarith [htent.1, htent.2]
    simpa [symmetricCoupledProblem, coupledModelProblem] using hbox
  have hmax0 := coupledModelProblem_isMaxOn_coupledCoordSlice (p₀₀ := 25 / 8) (p₀₁ := 25 / 8)
    (K := 1 / 8) (i := 0) (by norm_num) (by norm_num) (by norm_num)
  have hslice : coupledCoordSlice symmetricCoupledProblem s₀ 0 =
      coupledCoordSlice symmetricCoupledProblem coupledStarPath 0 := by
    ext z; simp only [mem_coupledCoordSlice_iff, hs₀_upd, coordUpdate_coordUpdate_same]
  have hstep : IsCoupledCoordStep symmetricCoupledProblem 0 s₀ coupledStarPath :=
    ⟨fun _ ↦ 2, hslice ▸ hmax0.1, fun z hz ↦ by
      simpa only [symmetricCoupledProblem, hs₀_upd, coordUpdate_coordUpdate_same] using
        hmax0.2 (hslice ▸ hz), by ext t j; fin_cases j <;> simp [s₀]⟩
  let L0 : ℝ → ℝ → ℝ → ℝ := fun t y v ↦ -(speciesRevenue (25 / 8) 1 1 2 y v +
    ((25 / 8) * (2 - y / 2) - (3 / 2) * (2 - y / 2) ^ 2)) * Real.exp (-t)
  let u₀ : ℝ → ℝ := fun t ↦ if t ∈ Ioo 0 1 \ (({1 / 2} : Finset ℝ) : Set ℝ) then
    (3 / 2 : ℝ) * z₀ t - (1 / 2) * z₀ t ^ 2 - deriv z₀ t else 0
  have hz₀_lo := coupledModel_lower_bound_pos (by simp [z₀]) hz₀_pw fun t ht ↦ (hz₀_box t ht).1
  have hu₀_mem : ∀ t ∈ Icc (0 : ℝ) 1, u₀ t ∈ Icc (0 : ℝ) 2 := fun t _ ↦ by
    dsimp only [u₀]; split_ifs with ht <;> [exact hz₀_box t ht; exact ⟨le_rfl, by norm_num⟩]
  have hz₀_ae : AEMeasurable z₀ (volume.restrict (Ioc 0 1)) := (hz₀_cont.continuousOn.mono
    Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc |>.aemeasurable
  have hode_z₀ : ∀ t ∈ Ioo 0 1 \ (({1 / 2} : Finset ℝ) : Set ℝ),
      u₀ t = (3 / 2 : ℝ) * z₀ t - (1 / 2) * z₀ t ^ 2 - deriv z₀ t := fun _ ht ↦
    ite_eq_left_iff.mpr fun h ↦ False.elim (h ht)
  have hL0_z₀_int := coupledModel_L0_integrable (25 / 8) (25 / 8) hz₀_cont.continuousOn hz₀_lo
    hu₀_mem hz₀_ae (coupledModel_u_aemeasurable hz₀_pw hz₀_ae {1 / 2})
  have hprof_s₀ : stateProfit symmetricCoupledProblem s₀ =
      -(∫ t in (0 : ℝ)..1, L0 t (z₀ t) (u₀ t)) :=
    hs₀_upd ▸ coupledModel_stateProfit_coordUpdate (25 / 8) (25 / 8) 0 hode_z₀
  obtain ⟨hL0_star_int, hprof_star⟩ := coupledModel_stateProfit_star (25 / 8) (25 / 8) 0
  simp only [↓reduceIte] at hL0_star_int hprof_star
  let g : ℝ → ℝ := fun t ↦ -(1 / 8 : ℝ) * Real.exp (-t) * (z₀ t - 2)
  let g' : ℝ → ℝ := fun t ↦
    (1 / 8 : ℝ) * Real.exp (-t) * (z₀ t - 2) - (1 / 8) * Real.exp (-t) * deriv z₀ t
  have hg'_int : IntervalIntegrable g' volume 0 1 := (by dsimp [z₀]; fun_prop : Continuous
    fun t : ℝ ↦ (1 / 8 : ℝ) * Real.exp (-t) * (z₀ t - 2)).continuousOn.intervalIntegrable.sub
      (hz₀_pw.intervalIntegrable_deriv.continuousOn_mul (by fun_prop :
        ContinuousOn (fun t : ℝ ↦ (1 / 8 : ℝ) * Real.exp (-t)) (uIcc 0 1)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset
    (by dsimp [g, z₀]; fun_prop : Continuous g).continuousOn (fun t ht ↦ by
      rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at ht
      have hz_hd : HasDerivAt z₀ (deriv z₀ t) t := by
        rcases lt_or_gt_of_ne (fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_singleton.mpr h))) with
          ht_lt | ht_gt
        · have hd := hasDerivAt_affine_tent_left 2 (-(1 / 2)) ⟨ht.1.1, ht_lt⟩
          rw [hz₀_tent, hd.deriv]; exact hd
        · have hd := hasDerivAt_affine_tent_right 2 (-(1 / 2)) ⟨ht_gt, ht.1.2⟩
          rw [hz₀_tent, hd.deriv]; exact hd
      convert (((hasDerivAt_id' t).neg.exp).const_mul (-(1 / 8 : ℝ))).fun_mul
        (hz_hd.sub_const 2) using 1; dsimp [g']; ring) hg'_int
  rw [show g 1 - g 0 = 0 by simp [g, z₀]] at hftc
  let q : ℝ → ℝ := fun t ↦ (7 / 16 : ℝ) * (z₀ t - 2) ^ 2 * Real.exp (-t)
  have hq_cont : ContinuousOn q (Icc 0 1) := by dsimp [q, z₀]; fun_prop
  have hq_pos : 0 < ∫ t in (0 : ℝ)..1, q t := by
    simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      zero_lt_one continuousOn_const hq_cont (fun t _ ↦ by dsimp [q]; positivity)
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by dsimp [q, z₀]; norm_num [min_self]; positivity⟩
  have hq_le : (∫ t in (0 : ℝ)..1, q t) ≤
      ∫ t in (0 : ℝ)..1, (L0 t (z₀ t) (u₀ t) - L0 t 2 1 + g' t) := by
    refine intervalIntegral.integral_mono_ae_restrict zero_le_one ((uIcc_of_le
      (zero_le_one : (0 : ℝ) ≤ 1) ▸ hq_cont).intervalIntegrable)
      ((hL0_z₀_int.sub hL0_star_int).add hg'_int) ((ae_restrict_iff' measurableSet_Icc).mpr ?_)
    filter_upwards [ae_notMem_finset_real ({0, 1 / 2, 1} : Finset ℝ)] with t ht ht_Icc
    have hz_pos_t : 0 < z₀ t := by dsimp [z₀]; linarith [(min_tent_mem_Icc ht_Icc).2]
    have hderiv_eq : deriv z₀ t = (3 / 2 : ℝ) * z₀ t - (1 / 2) * z₀ t ^ 2 - u₀ t := by
      linarith [hode_z₀ t ⟨⟨ht_Icc.1.lt_of_ne' fun h ↦ ht (by simp [h]), ht_Icc.2.lt_of_ne fun h ↦
        ht (by simp [h])⟩, fun h ↦ ht (by simp [Finset.mem_singleton.mp h])⟩]
    rw [← sub_nonneg, show L0 t (z₀ t) (u₀ t) - L0 t 2 1 + g' t - q t =
      ((u₀ t - 1) ^ 2 + (u₀ t - z₀ t / 2) ^ 2 / z₀ t) * Real.exp (-t) by
        dsimp only [L0, g', q]; simp only [speciesRevenue_apply, Real.rpow_two, hderiv_eq]
        field_simp [hz_pos_t.ne']; ring]; positivity
  dsimp only [L0] at hq_le hprof_s₀
  rw [intervalIntegral.integral_add (hL0_z₀_int.sub hL0_star_int) hg'_int,
    intervalIntegral.integral_sub hL0_z₀_int hL0_star_int, hftc, add_zero] at hq_le
  refine ⟨hs₀_adm, hstep, ?_⟩
  rw [show symmetricCoupledProblem = coupledModelProblem (25 / 8) (25 / 8) from rfl] at hprof_s₀ ⊢
  rw [hprof_s₀, hprof_star]; linarith

/-- Non-singleton Zangwill convergence witness for `coupledAscent_tendsto_of_isCompact` on
`symmetricCoupledProblem` with `K = {s₀, coupledStarPath}`, `Ω = {coupledStarPath}`, and
`φ = fun _ ↦ coupledStarPath`. -/
theorem coupledAscent_tendsto_witness :
    let s₀ (t : ℝ) : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i ↦
      if i = 0 then 2 - (1 / 2) * min t (1 - t) else 2
    s₀ ≠ coupledStarPath ∧
      Tendsto (fun k : ℕ ↦ (fun _ ↦ coupledStarPath)^[k] s₀) atTop (𝓝 coupledStarPath) := by
  intro s₀
  obtain ⟨hs₀_adm, hs₀_step0, hs₀_lt⟩ := symmetricCoupled_strict_ascent_witness
  have hs₀_ne : s₀ ≠ coupledStarPath := fun h_eq ↦ by
    have hval := congrArg (fun f : ℝ → EuclideanSpace ℝ (Fin 2) ↦ f (1 / 2) 0) h_eq
    simp only [s₀, coupledStarPath_apply, WithLp.equiv_symm_apply, ↓reduceIte] at hval
    norm_num [show min (1 / 2 : ℝ) (1 - 1 / 2) = 1 / 2 by norm_num] at hval
  have hstep1 : IsCoupledCoordStep symmetricCoupledProblem 1 coupledStarPath coupledStarPath := by
    have hmax := coupledModelProblem_isMaxOn_coupledCoordSlice (p₀₀ := 25 / 8) (p₀₁ := 25 / 8)
      (K := 1 / 8) (i := 1) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨fun _ ↦ 2, hmax.1, hmax.2, by ext t j; by_cases hj : j = 1 <;> simp [hj]⟩
  have hs₀_sweep : IsCoupledCyclicSweep symmetricCoupledProblem s₀ coupledStarPath := by
    refine ⟨![s₀, coupledStarPath, coupledStarPath], rfl, rfl, fun i ↦ ?_⟩
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl; exacts [hs₀_step0, hstep1]
  have hK_fin : ({s₀, coupledStarPath} : Set (ℝ → EuclideanSpace ℝ (Fin 2))).Finite :=
    (Set.finite_singleton coupledStarPath).insert s₀
  refine ⟨hs₀_ne, coupledAscent_tendsto_of_isCompact (P := symmetricCoupledProblem)
    inferInstance inferInstance (fun _ hs ↦ by
      rcases hs with rfl | rfl; exacts [hs₀_adm, coupledStarPath_mem_admissibleSet])
    hK_fin.isCompact (fun _ ↦ coupledStarPath)
    (fun _ _ ↦ Set.mem_insert_of_mem _ (Set.mem_singleton _)) (fun _ hs ↦ by
      rcases hs with rfl | rfl; exacts [hs₀_sweep, symmetricCoupled_isCoupledCyclicSweep])
    continuousOn_const (hK_fin.continuousOn _) (fun _ hs hns ↦ by
      rcases hs with rfl | rfl; exacts [hs₀_lt, False.elim (hns (Set.mem_singleton _))])
    (Set.mem_insert _ _) fun _ _ hz ↦ Set.mem_singleton_iff.mp hz⟩

end CoupledWitnesses

/-! ### Coupled-slice Theorem 1, Remark 2 emptiness, and plateau secant-stall witnesses -/

section CoupledTheoremOneWitnesses

private lemma coupledModel_coord_integral_eval (c₀ c₁ t : ℝ) :
    c₀ * Real.exp (-t) * Real.exp (∫ _ in (0 : ℝ)..t, (-1 / 2 : ℝ)) +
      ∫ v in (0 : ℝ)..t, (c₁ * Real.exp (-v)) * Real.exp (∫ _ in (0 : ℝ)..v, (-1 / 2 : ℝ)) =
      c₀ * Real.exp (-(3 / 2) * t) + (2 / 3 : ℝ) * c₁ * (1 - Real.exp (-(3 / 2) * t)) := by
  have hexp : ∀ τ : ℝ, Real.exp (-τ) * Real.exp (∫ _ in (0 : ℝ)..τ, (-1 / 2 : ℝ)) =
      Real.exp (-(3 / 2 : ℝ) * τ) := fun τ ↦ by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← Real.exp_add]; congr 1; ring
  have hint : (∫ v in (0 : ℝ)..t, (c₁ * Real.exp (-v)) *
      Real.exp (∫ _ in (0 : ℝ)..v, (-1 / 2 : ℝ))) =
      ∫ v in (0 : ℝ)..t, c₁ * Real.exp (-(3 / 2 : ℝ) * v) :=
    intervalIntegral.integral_congr fun v _ ↦ by rw [mul_assoc, hexp v]
  have hc_int : Continuous fun τ : ℝ ↦ c₁ * Real.exp (-(3 / 2 : ℝ) * τ) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (f := fun z ↦ -((2 / 3 : ℝ) * c₁) * Real.exp (-(3 / 2 : ℝ) * z))
    (f' := fun τ ↦ c₁ * Real.exp (-(3 / 2 : ℝ) * τ)) (fun τ _ ↦ by
      convert (((hasDerivAt_id' τ).const_mul (-(3 / 2 : ℝ))).exp).const_mul
        (-((2 / 3 : ℝ) * c₁)) using 1; ring) hc_int.continuousOn.intervalIntegrable
  rw [mul_assoc, hexp t, hint, hftc]; norm_num; ring

private lemma coupledModel_unidimRHS_deriv (p₀₀ p₀₁ τ v : ℝ) :
    deriv (fun y ↦ unidimRHS (coupledModelProblem p₀₀ p₀₁) coupledStarPath 0 τ y v) 2 =
      (-1 / 2 : ℝ) := by
  rw [(hasDerivAt_unidimRHS_state (coupledModelProblem p₀₀ p₀₁) coupledStarPath 0
    (by norm_num [coupledModelProblem]) τ (by norm_num : (2 : ℝ) ≠ 0) v).deriv]
  simp [coupledModelProblem, derivSpeciesCouplingDiag_apply, Finset.sum_filter, Fin.sum_univ_two]
  norm_num

private noncomputable abbrev coupledSliceRevenue (P : FisheryProblem 2) (t y v : ℝ) : ℝ :=
  discountedRevenue P.econ P.δ t (coordUpdate coupledStarPath 0 (fun _ ↦ y) t) (coordUpdate
    (fun τ ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun j ↦ inverseHarvestRate P.bio (coordUpdate
      coupledStarPath 0 (fun _ ↦ y) τ) (derivWithin (fun σ ↦ coupledStarPath σ j)
      (Icc 0 P.horizon) τ) j) 0 (fun _ ↦ v) t)

private lemma coupledModelProblem_coupled_necessary_maximum_condition {K₀ : ℝ}
    (hlo : -1 / 2 < K₀) (hhi : K₀ < 7 / 6) :
    let P := coupledModelProblem (3 + K₀) ((7 - 6 * K₀) / 2)
    let x_star : ℝ → ℝ := fun _ ↦ 2; let u_star : ℝ → ℝ := fun _ ↦ 1
    let F_coupled := coupledSliceRevenue P
    let cf := unidimCoordinationFun F_coupled (unidimRHS P coupledStarPath 0) x_star u_star
    ∃ K : ℝ, K = K₀ ∧ ∀ t ∈ Ioo 0 P.horizon, cf t = K₀ ∧
      ((P.hMin 0 < u_star t ∧ u_star t < P.hMax 0) → cf t = K) ∧
      (u_star t = P.hMin 0 → cf t ≤ K) ∧ (u_star t = P.hMax 0 → K ≤ cf t) := by
  intro P x_star u_star F_coupled cf
  have hmax := coupledModelProblem_isMaxOn_coupledCoordSlice (p₀₀ := 3 + K₀)
    (p₀₁ := (7 - 6 * K₀) / 2) (K := K₀) (i := 0) (by linarith) rfl (by simp; ring)
  have hdw_zero (τ : ℝ) : derivWithin (fun σ ↦ coupledStarPath σ 1) (Icc 0 P.horizon) τ = 0 :=
    congrFun (derivWithin_const (𝕜 := ℝ) (c := (2 : ℝ)) (s := Icc 0 P.horizon)) τ
  obtain ⟨K, hK⟩ := fishery_necessary_maximum_condition_coupled
    (coupledModelProblem_isWellPosed (by linarith) (by linarith)) 0
    (by norm_num [P, coupledModelProblem]) coupledStarPath_mem_admissibleSet
    (TauCeti.IsPiecewiseC1On.of_contDiffOn contDiff_const.contDiffOn)
    (fun _ _ _ ↦ by norm_num [coupledStarPath_apply]) hmax.1 (fun _ _ ↦ by norm_num [x_star])
    hmax.2 (u_star := u_star) (F_u := ∅) (F_ode := ∅)
    (fun _ _ ↦ ⟨by norm_num [u_star, P, coupledModelProblem],
      by norm_num [u_star, P, coupledModelProblem]⟩) continuousOn_const
    (fun t _ ↦ by
      rw [show deriv x_star t = 0 from deriv_const t (2 : ℝ), coupledModel_invHarvest_self]
      norm_num [u_star]) one_pos (fun _ _ ↦ contDiff_const.contDiffOn) fun j hj t _ ↦ by
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
      · exact absurd rfl hj
      · rw [hdw_zero t, coupledModel_invHarvest_other _ _ (by decide : (1 : Fin 2) ≠ 0)]
        norm_num [P, coupledModelProblem]
  have hF_eq : ∀ τ y v : ℝ, F_coupled τ y v = (speciesRevenue (3 + K₀) 1 1 2 y v +
      speciesRevenue ((7 - 6 * K₀) / 2) 1 1 2 2 (2 - y / 2)) * Real.exp (-τ) := fun τ y v ↦ by
    dsimp only [F_coupled, coupledSliceRevenue]
    rw [discountedRevenue_apply, Fin.sum_univ_two, coordUpdate_apply_same, coordUpdate_apply_same,
      coordUpdate_apply_ne _ _ _ _ (by decide : (1 : Fin 2) ≠ 0), coupledStarPath_apply,
      coordUpdate_apply_ne _ _ _ _ (by decide : (1 : Fin 2) ≠ 0), WithLp.equiv_symm_apply]
    dsimp only; rw [hdw_zero τ]
    dsimp only [P]; rw [coupledModel_invHarvest_other _ _ (by decide : (1 : Fin 2) ≠ 0)]
    simp [coupledModelProblem]
  have hd_u : ∀ τ : ℝ, deriv (fun w ↦ F_coupled τ 2 w) 1 = K₀ * Real.exp (-τ) := fun τ ↦ by
    have hdrv := ((hasDerivAt_speciesRevenue_marginalHarvestRevenue (3 + K₀) 1 1 2 2 1
      (Or.inr (by norm_num))).add_const (speciesRevenue ((7 - 6 * K₀) / 2) 1 1 2 2
      (2 - (2 : ℝ) / 2))).mul_const (Real.exp (-τ))
    rw [show (fun w ↦ F_coupled τ 2 w) = _ from funext fun w ↦ hF_eq τ 2 w, hdrv.deriv]
    simp [marginalHarvestRevenue_apply]; ring
  have hd_x : ∀ τ : ℝ, deriv (fun y ↦ F_coupled τ y 1) 2 = ((3 / 2) * K₀) * Real.exp (-τ) :=
    fun τ ↦ by
      have hd1 := hasDerivAt_speciesRevenue_stock (3 + K₀) 1 1 2 (by norm_num : (2 : ℝ) ≠ 0) 1
      have hd2_lin : HasDerivAt (fun y : ℝ ↦ 2 - y / 2) (-1 / 2) 2 := by
        simpa only [zero_sub, neg_div] using
          (hasDerivAt_const (2 : ℝ) (2 : ℝ)).fun_sub ((hasDerivAt_id' 2).div_const 2)
      have hd2 := (hasDerivAt_speciesRevenue_marginalHarvestRevenue ((7 - 6 * K₀) / 2) 1 1 2 2
        (2 - (2 : ℝ) / 2) (Or.inr (by norm_num))).comp 2 hd2_lin
      dsimp only [Function.comp_def] at hd2
      have hsum := (hd1.fun_add hd2).mul_const (Real.exp (-τ))
      rw [show (fun y ↦ F_coupled τ y 1) = _ from funext fun y ↦ hF_eq τ y 1, hsum.deriv]
      simp [marginalHarvestRevenue_apply]; ring
  have hdf : ∀ τ v : ℝ, deriv (fun y ↦ unidimRHS P coupledStarPath 0 τ y v) 2 = (-1 / 2 : ℝ) :=
    coupledModel_unidimRHS_deriv _ _
  have heval : ∀ t : ℝ, cf t = K₀ := fun t ↦ by
    simp only [cf, unidimCoordinationFun_apply, coordinationFun_apply, x_star, u_star, hd_u, hd_x,
      hdf, coupledModel_coord_integral_eval]; ring
  have h12 : K = K₀ := ((hK (1 / 2) ⟨⟨by norm_num [P, coupledModelProblem], by norm_num [P,
    coupledModelProblem]⟩, by simp⟩).1 ⟨by norm_num [u_star, P, coupledModelProblem],
      by norm_num [u_star, P, coupledModelProblem]⟩).symm.trans (heval (1 / 2))
  exact ⟨K, h12, fun t ht ↦ ⟨heval t, hK t ⟨ht, by simp⟩⟩⟩

/-- **Coupled Theorem 1 witness (`coupledWitnessProblem`, `K = 1 / 2`):** instantiates
`fishery_necessary_maximum_condition_coupled` on `coupledWitnessProblem` along `coupledStarPath`
and verifies `unidimCoordinationFun F_coupled ... = 1 / 2` on `(0, 1)`. -/
theorem coupledWitness_necessary_maximum_condition_witness :
    let P := coupledWitnessProblem
    let x_star : ℝ → ℝ := fun _ ↦ 2
    let u_star : ℝ → ℝ := fun _ ↦ 1
    let F_coupled : ℝ → ℝ → ℝ → ℝ := fun t y v ↦
      discountedRevenue P.econ P.δ t (coordUpdate coupledStarPath 0 (fun _ ↦ y) t)
        (coordUpdate (fun τ ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun j ↦
          inverseHarvestRate P.bio (coordUpdate coupledStarPath 0 (fun _ ↦ y) τ)
            (derivWithin (fun σ ↦ coupledStarPath σ j) (Icc 0 P.horizon) τ) j)
          0 (fun _ ↦ v) t)
    ∃ K : ℝ, K = 1 / 2 ∧ ∀ t ∈ Ioo 0 P.horizon,
      unidimCoordinationFun F_coupled (unidimRHS P coupledStarPath 0) x_star u_star t = 1 / 2 ∧
      ((P.hMin 0 < u_star t ∧ u_star t < P.hMax 0) →
        unidimCoordinationFun F_coupled (unidimRHS P coupledStarPath 0) x_star u_star t = K) ∧
      (u_star t = P.hMin 0 →
        unidimCoordinationFun F_coupled (unidimRHS P coupledStarPath 0) x_star u_star t ≤ K) ∧
      (u_star t = P.hMax 0 →
        K ≤ unidimCoordinationFun F_coupled (unidimRHS P coupledStarPath 0) x_star u_star t) := by
  have hP : coupledWitnessProblem = coupledModelProblem (3 + 1 / 2) ((7 - 6 * (1 / 2)) / 2) := by
    rw [coupledWitnessProblem]; norm_num
  simpa only [← hP] using coupledModelProblem_coupled_necessary_maximum_condition (K₀ := 1 / 2)
    (by norm_num) (by norm_num)

/-- **Coupled Theorem 1 witness (`coupledDecoupledMatchProblem`, `K = 1 / 6`):** instantiates
`fishery_necessary_maximum_condition_coupled` on `coupledDecoupledMatchProblem`, verifying both
the coupled coordination function and `fisheryCoordinationFun` equal `1 / 6` on `(0, 1)`. -/
theorem coupledDecoupledMatch_necessary_maximum_condition_witness :
    let P := coupledDecoupledMatchProblem
    let x_star : ℝ → ℝ := fun _ ↦ 2
    let u_star : ℝ → ℝ := fun _ ↦ 1
    let F_coupled : ℝ → ℝ → ℝ → ℝ := fun t y v ↦
      discountedRevenue P.econ P.δ t (coordUpdate coupledStarPath 0 (fun _ ↦ y) t)
        (coordUpdate (fun τ ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun j ↦
          inverseHarvestRate P.bio (coordUpdate coupledStarPath 0 (fun _ ↦ y) τ)
            (derivWithin (fun σ ↦ coupledStarPath σ j) (Icc 0 P.horizon) τ) j)
          0 (fun _ ↦ v) t)
    ∃ K : ℝ, K = 1 / 6 ∧ ∀ t ∈ Ioo 0 P.horizon,
      unidimCoordinationFun F_coupled (unidimRHS P coupledStarPath 0) x_star u_star t = 1 / 6 ∧
      fisheryCoordinationFun P coupledStarPath 0 x_star u_star t = 1 / 6 ∧
      ((P.hMin 0 < u_star t ∧ u_star t < P.hMax 0) →
        unidimCoordinationFun F_coupled (unidimRHS P coupledStarPath 0) x_star u_star t = K) ∧
      (u_star t = P.hMin 0 →
        unidimCoordinationFun F_coupled (unidimRHS P coupledStarPath 0) x_star u_star t ≤ K) ∧
      (u_star t = P.hMax 0 →
        K ≤ unidimCoordinationFun F_coupled (unidimRHS P coupledStarPath 0) x_star u_star t) := by
  have hP : coupledDecoupledMatchProblem =
      coupledModelProblem (3 + 1 / 6) ((7 - 6 * (1 / 6)) / 2) := by
    rw [coupledDecoupledMatchProblem]; norm_num
  have h := coupledModelProblem_coupled_necessary_maximum_condition (K₀ := 1 / 6)
    (by norm_num) (by norm_num)
  rw [← hP] at h; obtain ⟨K, rfl, hK⟩ := h
  refine ⟨1 / 6, rfl, fun t ht ↦ ?_⟩
  have hd_u : ∀ τ : ℝ, deriv (fun w ↦ literalUnidimIntegrand coupledDecoupledMatchProblem
      coupledStarPath 0 τ 2 w) 1 = (1 / 6 : ℝ) * Real.exp (-τ) := fun τ ↦ by
    rw [(hasDerivAt_literalUnidimIntegrand_control coupledDecoupledMatchProblem coupledStarPath 0 τ
      2 1 (Or.inr (by norm_num [coupledDecoupledMatchProblem, coupledModelProblem]))).deriv]
    simp [coupledDecoupledMatchProblem, coupledModelProblem, marginalHarvestRevenue_apply]; norm_num
  have hd_x : ∀ τ : ℝ, deriv (fun y ↦ literalUnidimIntegrand coupledDecoupledMatchProblem
      coupledStarPath 0 τ y 1) 2 = (1 / 4 : ℝ) * Real.exp (-τ) := fun τ ↦ by
    rw [(hasDerivAt_literalUnidimIntegrand_state coupledDecoupledMatchProblem coupledStarPath 0 τ
      (by norm_num : (2 : ℝ) ≠ 0) 1).deriv]
    simp [coupledDecoupledMatchProblem, coupledModelProblem]; norm_num
  have hdf : ∀ τ v : ℝ, deriv (fun y ↦ unidimRHS coupledDecoupledMatchProblem
      coupledStarPath 0 τ y v) 2 = (-1 / 2 : ℝ) := coupledModel_unidimRHS_deriv (19 / 6) 3
  have hfish : fisheryCoordinationFun coupledDecoupledMatchProblem coupledStarPath 0
      (fun _ ↦ 2) (fun _ ↦ 1) t = 1 / 6 := by
    simp only [fisheryCoordinationFun_apply, unidimCoordinationFun_apply, coordinationFun_apply,
      hd_u, hd_x, hdf, coupledModel_coord_integral_eval]; ring
  obtain ⟨h1, h2, h3, h4⟩ := hK t ht; exact ⟨h1, hfish, h2, h3, h4⟩

end CoupledTheoremOneWitnesses

/-! ### Remark 2 unreachable-target emptiness and clamped-plateau secant stall -/

section BoundaryAndPlateauWitnesses

/-- **Remark 2 unreachable-target witness:** for `r = 1, k = 4, T = 1, δ = 1, x₀ = 2, x_T = 10`,
`hMin = 0, hMax = 2`, `s ≡ 2`, any piecewise-`C¹` path has `z'(t) ≤ logisticGrowth 1 4 (z t) ≤ 1`
a.e., forcing `z(1) ≤ 3 < 10`, so `literalUnidimSet P s 0 = ∅` and `coupledCoordSlice P s 0 = ∅`. -/
theorem unreachable_literalUnidimSet_empty_witness :
    let P : FisheryProblem 1 :=
      { bio := { r := fun _ ↦ 1, k := fun _ ↦ 4, c₂ := fun _ _ ↦ 0, β₂ := fun _ _ ↦ 1,
                 γ₂ := fun _ _ ↦ 1, c₃ := fun _ _ _ ↦ 0, β₃ := fun _ _ _ ↦ 0,
                 γ₃ := fun _ _ _ ↦ 0 }
        econ := { p₀ := fun _ ↦ 1, p₁ := fun _ ↦ 1, c := fun _ ↦ 1, α := fun _ ↦ 2 }
        horizon := 1, δ := 1
        x₀ := (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ 2
        xT := (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ 10
        hMin := (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ 0
        hMax := (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ 2 }
    let s : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ 2
    P.IsWellPosed ∧ literalUnidimSet P s 0 = ∅ ∧ coupledCoordSlice P s 0 = ∅ := by
  intro P s
  have hwp : P.IsWellPosed := ⟨by norm_num [P], by norm_num [P], fun _ ↦ ⟨by norm_num [P],
    by norm_num [P]⟩, fun _ ↦ ⟨by norm_num [P], by norm_num [P], by norm_num [P], by norm_num [P]⟩,
    fun _ ↦ by norm_num [P], fun _ ↦ by norm_num [P]⟩
  have hlit_empty : literalUnidimSet P s 0 = ∅ := by
    rw [eq_empty_iff_forall_notMem]; intro z hz
    obtain ⟨hz0, hz1, hz_pw, F, hF⟩ := mem_literalUnidimSet_iff.mp hz
    obtain ⟨F₀, hF₀⟩ := hz_pw.exists_finset_differentiableAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset hz_pw.continuousOn
      (fun t ht ↦ (hF₀ t ⟨ht.1, fun h ↦ ht.2 (Finset.mem_coe.mpr
        (Finset.mem_union_right F h))⟩).hasDerivAt) hz_pw.intervalIntegrable_deriv
    have hint_le : ∫ t in (0 : ℝ)..1, deriv z t ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
      refine intervalIntegral.integral_mono_ae_restrict zero_le_one hz_pw.intervalIntegrable_deriv
        intervalIntegrable_const ((ae_restrict_iff' measurableSet_Icc).mpr ?_)
      filter_upwards [ae_notMem_finset_real (insert 0 (insert 1 F))] with t ht ht_Icc
      have hlo := (hF t ⟨⟨ht_Icc.1.lt_of_ne' fun h ↦ ht (by simp [h]),
        ht_Icc.2.lt_of_ne fun h ↦ ht (by simp [h])⟩, fun h ↦ ht (by simp [h])⟩).1
      simp only [P, inverseHarvestRate_apply, speciesCoupling_apply, Finset.sum_filter,
        Fin.sum_univ_one, Fin.lt_def, coordUpdate_apply_same, WithLp.equiv_symm_apply, ne_eq,
        not_true_eq_false, ↓reduceIte, lt_self_iff_false, false_and, add_zero, sub_zero] at hlo
      linarith [logisticGrowth_le_half (r := 1) (k := 4) zero_le_one (by norm_num) (z t),
        logisticGrowth_half_eq 1 (by norm_num : (4 : ℝ) ≠ 0)]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hint_le
    linarith [show z 0 = 2 by simpa [P] using hz0, show z 1 = 10 by simpa [P] using hz1]
  exact ⟨hwp, hlit_empty, eq_empty_of_subset_empty
    (hlit_empty ▸ coupledCoordSlice_subset_literalUnidimSet P s 0)⟩

/-- **Clamped-plateau secant-stall witness:** for the Table I–II Species 1 feedback shooting map
`φ(K)`, any `K ≥ 0.9` saturates `coordinationControl` at `hMin = 0`, producing identical rollouts
`φ 1 = φ 2` (`> 500`) that stall `repairedSecantStep φ 500 1 2 = 2` away from `x_T = 500`. -/
theorem shootingMap_plateau_secant_stall_witness :
    let φ : ℝ → ℝ := fun K ↦ eulerFeedbackRollout1D (fun _ y ↦ logisticGrowth 0.5 1000 y)
      10 150 20 (fun _ y ↦ coordinationControl 0.9 0.01 75 1.1 1 0 0 25 K y) 20
    φ 1 = φ 2 ∧ repairedSecantStep φ 500 1 2 = 2 ∧ 500 < φ 2 := by
  intro φ
  have hctrl_zero : ∀ K : ℝ, 0.9 ≤ K → ∀ y : ℝ, 0 < y →
      coordinationControl 0.9 0.01 75 1.1 1 0 0 25 K y = 0 := fun K hK y hy ↦ by
    obtain ⟨⟨hu_nn, _⟩, _, hu_ge⟩ :=
      coordinationControl_kkt 0.9 0.01 75 1.1 1 0 0 25 K y (by norm_num) (by norm_num)
    by_contra hne; have hu_pos := lt_of_le_of_ne hu_nn (Ne.symm hne)
    have hlt := strictAntiOn_marginalHarvestRevenue (p₁ := 0.01) (c := 75) (α := 1.1) 0.9
      (by norm_num) (by norm_num) (by norm_num) hy le_rfl hu_nn hu_pos
    linarith [hu_ge hu_pos, hlt, show marginalHarvestRevenue 0.9 0.01 75 1.1 y 0 = 0.9 by
      simp [marginalHarvestRevenue_apply, Real.zero_rpow (by norm_num : (1.1 : ℝ) - 1 ≠ 0)]]
  let z₀ := eulerFeedbackRollout1D (fun _ y ↦ logisticGrowth 0.5 1000 y) 10 150 20 (fun _ _ ↦ 0)
  have hh_val : timeGridStep 0 10 20 = 0.5 := by simp [timeGridStep_apply]; norm_num
  have hroll : ∀ k : ℕ,
      z₀ k ∈ Icc (150 : ℝ) 1000 ∧ (500 < z₀ k ∨ 150 + (k : ℝ) * (75 / 4) ≤ z₀ k) := fun k ↦ by
    induction k with
    | zero => exact ⟨⟨by norm_num [z₀], by norm_num [z₀]⟩, Or.inr (by simp [z₀])⟩
    | succ m ih =>
      obtain ⟨hm, hprog⟩ := ih
      have hsucc : z₀ (m + 1) = z₀ m + 0.5 * logisticGrowth 0.5 1000 (z₀ m) := by
        change eulerFeedbackRollout1D _ 10 150 20 (fun _ _ ↦ 0) (m + 1) = _
        rw [eulerFeedbackRollout1D_succ, hh_val, sub_zero]
      refine ⟨⟨by rw [hsucc, logisticGrowth_apply]; nlinarith [hm.1, hm.2],
        by rw [hsucc, logisticGrowth_apply]; nlinarith [hm.1, hm.2]⟩, ?_⟩
      rcases hprog with hgt | hlin
      · exact Or.inl (by rw [hsucc, logisticGrowth_apply]; nlinarith [hm.1, hm.2])
      · rcases lt_or_ge 500 (z₀ m) with hgt | hle
        · exact Or.inl (by rw [hsucc, logisticGrowth_apply]; nlinarith [hm.1, hm.2])
        · right; push_cast; rw [hsucc, logisticGrowth_apply]; nlinarith [hm.1, hle]
  have hroll_eq : ∀ K : ℝ, 0.9 ≤ K → ∀ k : ℕ,
      eulerFeedbackRollout1D (fun _ y ↦ logisticGrowth 0.5 1000 y) 10 150 20
        (fun _ y ↦ coordinationControl 0.9 0.01 75 1.1 1 0 0 25 K y) k = z₀ k := fun K hK k ↦ by
    induction k with
    | zero => rfl
    | succ m ih =>
      rw [eulerFeedbackRollout1D_succ, show z₀ (m + 1) = z₀ m + timeGridStep 0 10 20 *
        (logisticGrowth 0.5 1000 (z₀ m) - 0) from eulerFeedbackRollout1D_succ _ _ _ _ _ m,
        ih, hctrl_zero K hK _ (by linarith [(hroll m).1.1])]
  have h12 : φ 1 = φ 2 := (hroll_eq 1 (by norm_num) 20).trans (hroll_eq 2 (by norm_num) 20).symm
  have hsec : repairedSecantStep φ 500 1 2 = 2 := by
    rw [repairedSecantStep_apply, Optimization.secantStep_def, shootingResidual_apply,
      shootingResidual_apply, h12, sub_self, div_zero, sub_zero]
  have hgt_500 : 500 < z₀ 20 := by
    rcases (hroll 20).2 with hgt | hlin <;> [exact hgt; (norm_num at hlin; linarith)]
  exact ⟨h12, hsec, hgt_500.trans_eq (hroll_eq 2 (by norm_num) 20).symm⟩

end BoundaryAndPlateauWitnesses

end Papers.arxiv_2501_09452
