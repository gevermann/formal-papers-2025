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

public import Papers.arxiv_2501_09452.CoordinationMaximum

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Section 3.2 Frozen-Time Counterexamples and Theorem 1 Non-Vacuity Witnesses

Provides concrete, genuine-carrier fishery counterexamples and non-vacuity instantiations for
Section 3.2 of L. Bayón, P. Fortuny Ayuso, P. J. García-Nieto, J. A. Otero, P. M. Suárez, and
C. Tasis, *Mid-term bio-economic optimization of multi-species fisheries* (`arXiv:2501.09452`,
*Applied Mathematical Modelling* 66 (2019), 548–561), under standard Lean axioms:

1. **Frozen-time coordination formula discrepancy:** On the well-posed
   single-species problem `coordCounterexampleProblem` (`p₀ = 13/4`, `p₁ = 1`, `c = 1`, `α = 2`,
   `r = 1`, `k = 4`, `δ = 1`, `T = 1`, `x₀ = x_T = 2`, `hMin = 0`, `hMax = 2`), the equilibrium
   `(x_star ≡ 2, u_star ≡ 1)` is the exact global maximizer (`coordCounterexample_isMaxOn`), the
   repaired `fisheryCoordinationFun` equals `1 / 4` identically on `[0, 1]`, while the literal
   frozen-time `literalFisheryCoordinationFun` evaluates to `(1 / 4) * (1 + t) * exp (-t)`, which
   takes distinct values `1 / 4` at `0` and `(1 / 2) * exp (-1)` at `1` and matches no constant on
   `(0, 1)` (`literalFisheryCoordinationFun_not_const_witness`).
2. **Degenerate-box boundary sharpness (`hMin = hMax`):** On the well-posed single-species problem
   `eqBoundsProblem` (`p₀ = 5`, `p₁ = 1`, `c = 1`, `α = 2`, `r = 1`, `k = 4`, `δ = 1`, `T = 1`,
   `x₀ = x_T = 2`, `hMin = hMax = 1`), `(x_star ≡ 2, u_star ≡ 1)` is the unique admissible process
   (hence globally optimal), yet `fisheryCoordinationFun` is strictly non-constant on `(0, 1)`,
   witnessing that `hMin < hMax` is sharp for the coordination trichotomy
   (`not_coordination_trichotomy_of_eq_bounds_witness`).
3. **Theorem 1 non-vacuity (`fishery_necessary_maximum_condition_witness`):** Directly
   instantiates `fishery_necessary_maximum_condition` on `coordCounterexampleProblem` and verifies
   `K = 1 / 4`.

## Main declarations

- `Papers.arxiv_2501_09452.coordCounterexampleProblem`,
  `Papers.arxiv_2501_09452.coordCounterexample_isWellPosed`,
  `Papers.arxiv_2501_09452.coordCounterexample_isMaxOn`,
  `Papers.arxiv_2501_09452.literalFisheryCoordinationFun_not_const_witness`.
- `Papers.arxiv_2501_09452.eqBoundsProblem`,
  `Papers.arxiv_2501_09452.eqBoundsProblem_isWellPosed`,
  `Papers.arxiv_2501_09452.not_coordination_trichotomy_of_eq_bounds_witness`.
- `Papers.arxiv_2501_09452.fishery_necessary_maximum_condition_witness`,
  `Papers.arxiv_2501_09452.decoupledTwoSpeciesProblem`,
  `Papers.arxiv_2501_09452.decoupledTwoSpecies_isWellPosed`,
  `Papers.arxiv_2501_09452.decoupledTwoSpecies_necessary_maximum_condition_witness`.

## Source correspondence

- `20180904-AMM-pesca.tex` (`arXiv:2501.09452`), Section 3.2:
  Definition 2 and Theorem 1 (`\label{T1}`–`\label{T3}`).

## Formalization notes

Certifies the `\label{EQ COOR}` frozen-time discrepancy recorded in `## Formalization Notes` in
`Papers/arxiv_2501_09452/README.md`.
-/

@[expose] public section

namespace Papers.arxiv_2501_09452

open Dynamics MeasureTheory Set Filter
open scoped Topology

section CoordinationWitnesses

private lemma bolza_const_two_minorant {z u_z : ℝ → ℝ} (hz0 : z 0 = 2) (hz1 : z 1 = 2)
    (hz_pw : TauCeti.IsPiecewiseC1On z 0 1) (hz_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < z t)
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
  obtain ⟨m_z, hm_z_mem, hm_z_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hz_cont
  obtain ⟨M_z, _, hM_z⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hz_cont
  have hm_z_pos : 0 < z m_z := hz_pos m_z hm_z_mem
  have hLlow_int : IntervalIntegrable (fun t ↦ Llow t (z t) (u_z t)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine IntegrableOn.of_bound measure_Ioc_lt_top
      ((((aemeasurable_const.mul hu_z_ae).sub (hu_z_ae.pow_const 2)).add
        (hz_ae.div_const 4)).neg.mul (aemeasurable_id.neg.exp)).aestronglyMeasurable
      ((9 / 4 : ℝ) * 2 + 2 ^ 2 + max (z M_z) 1 / 4) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with t ht
    have htI := Ioc_subset_Icc_self ht
    have hu_bnd := hu_z_mem t htI
    have hz_pos_t : 0 < z t := hz_pos t htI
    have hz_le_M : z t ≤ max (z M_z) 1 := (hM_z htI).trans (le_max_left _ _)
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [htI.1])
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos _
    rw [Real.norm_eq_abs]; dsimp only [Llow]; rw [abs_le]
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
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine IntegrableOn.of_bound measure_Ioc_lt_top ?_
      ((13 / 4 : ℝ) * 2 + 2 ^ 2 + 2 ^ 2 / z m_z) ?_
    · simp only [L0, speciesRevenue_apply]
      exact (((aemeasurable_const.mul hu_z_ae).sub (aemeasurable_const.mul
        (hu_z_ae.pow_const 2))).sub ((aemeasurable_const.mul (hu_z_ae.pow_const 2)).div
        hz_ae)).neg.mul (aemeasurable_id.neg.exp) |>.aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with t ht
      have htI := Ioc_subset_Icc_self ht
      have hu_bnd := hu_z_mem t htI
      have hdiv_le : u_z t ^ 2 / z t ≤ 2 ^ 2 / z m_z := div_le_div₀ (by positivity)
        (by nlinarith [hu_bnd.1, hu_bnd.2]) hm_z_pos (hm_z_min htI)
      have hdiv_nn : 0 ≤ u_z t ^ 2 / z t := div_nonneg (sq_nonneg _) (hz_pos t htI).le
      have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [htI.1])
      have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos _
      have hsq : u_z t ^ 2 ≤ 4 := by nlinarith [hu_bnd.1, hu_bnd.2]
      rw [Real.norm_eq_abs]; dsimp only [L0]
      simp only [speciesRevenue_apply, Real.rpow_two, one_mul]; rw [abs_le]
      constructor <;> nlinarith [hu_bnd.1, hu_bnd.2]
  have hLlow_le_L0 :
      (∫ t in (0 : ℝ)..1, Llow t (z t) (u_z t)) ≤ ∫ t in (0 : ℝ)..1, L0 t (z t) (u_z t) := by
    refine intervalIntegral.integral_mono_on zero_le_one hLlow_int hL0_int_z fun t ht ↦ ?_
    have hz_pos_t : 0 < z t := hz_pos t ht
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

/-- Single-species well-posed fishery problem (`p₀ = 13/4`, `p₁ = 1`, `c = 1`, `α = 2`, `r = 1`,
`k = 4`, `δ = 1`, `T = 1`, `x₀ = x_T = 2`, `hMin = 0`, `hMax = 2`) whose exact global maximizer is
`(x_star ≡ 2, u_star ≡ 1)`. -/
noncomputable def coordCounterexampleProblem : FisheryProblem 1 where
  bio := { r := fun _ ↦ 1, k := fun _ ↦ 4, c₂ := fun _ _ ↦ 0, β₂ := fun _ _ ↦ 1,
           γ₂ := fun _ _ ↦ 1, c₃ := fun _ _ _ ↦ 0, β₃ := fun _ _ _ ↦ 0, γ₃ := fun _ _ _ ↦ 0 }
  econ := { p₀ := fun _ ↦ 13 / 4, p₁ := fun _ ↦ 1, c := fun _ ↦ 1, α := fun _ ↦ 2 }
  horizon := 1
  δ := 1
  x₀ := (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ 2
  xT := (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ 2
  hMin := (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ 0
  hMax := (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ 2

/-- `coordCounterexampleProblem` satisfies `FisheryProblem.IsWellPosed`. -/
theorem coordCounterexample_isWellPosed : coordCounterexampleProblem.IsWellPosed :=
  ⟨by norm_num [coordCounterexampleProblem], by norm_num [coordCounterexampleProblem],
   fun _ ↦ ⟨by norm_num [coordCounterexampleProblem], by norm_num [coordCounterexampleProblem]⟩,
   fun _ ↦ ⟨by norm_num [coordCounterexampleProblem], by norm_num [coordCounterexampleProblem],
     by norm_num [coordCounterexampleProblem], by norm_num [coordCounterexampleProblem]⟩,
   fun _ ↦ by norm_num [coordCounterexampleProblem],
   fun _ ↦ by norm_num [coordCounterexampleProblem]⟩

private lemma coordCounterexample_stock_pos {z : ℝ → ℝ} (hz1 : z 1 = 2)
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
      filter_upwards [ae_notMem_finset_real (insert t (insert 1 (F ∪ F₀)))] with τ hτ hτ_Icc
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

/-- Exact closed-form partial derivative of `unidimRHS` along `(fun _ ↦ 2, fun _ ↦ 1)` in
`coordCounterexampleProblem`. -/
private lemma deriv_unidimRHS_const_two (s : ℝ → EuclideanSpace ℝ (Fin 1)) (t v : ℝ) :
    deriv (fun y ↦ unidimRHS coordCounterexampleProblem s 0 t y v) 2 = 0 := by
  have hdrv := hasDerivAt_unidimRHS_state coordCounterexampleProblem s 0 (by
    norm_num [coordCounterexampleProblem]) t (by norm_num : (2 : ℝ) ≠ 0) v
  rw [hdrv.deriv]
  simp only [coordCounterexampleProblem, derivSpeciesCouplingDiag_apply, Finset.sum_filter,
    Fin.sum_univ_one, Fin.lt_def]
  norm_num

private lemma integral_quarter_exp_neg (t : ℝ) :
    (∫ v in (0 : ℝ)..t, (1 / 4 : ℝ) * Real.exp (-v)) = (1 / 4 : ℝ) * (1 - Real.exp (-t)) := by
  have hderiv_exp : ∀ τ ∈ uIcc 0 t,
      HasDerivAt (fun z : ℝ ↦ -(1 / 4 : ℝ) * Real.exp (-z)) ((1 / 4 : ℝ) * Real.exp (-τ)) τ :=
    fun τ _ ↦ by
      have hexp : HasDerivAt (fun z : ℝ ↦ Real.exp (-z)) (-Real.exp (-τ)) τ := by
        convert (hasDerivAt_id' τ).neg.exp using 1; simp
      convert hexp.const_mul (-(1 / 4 : ℝ)) using 1; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_exp
    ((continuous_const.mul
      (Real.continuous_exp.comp continuous_neg)).continuousOn.intervalIntegrable)
  rw [hftc]; norm_num; ring

/-- Global optimality of `(fun _ ↦ 2)` on `literalUnidimSet coordCounterexampleProblem s 0` for
any reference path `s`. -/
theorem coordCounterexample_isMaxOn (s : ℝ → EuclideanSpace ℝ (Fin 1)) :
    (fun _ : ℝ ↦ (2 : ℝ)) ∈ literalUnidimSet coordCounterexampleProblem s 0 ∧
      IsMaxOn (literalUnidimProfit coordCounterexampleProblem s 0)
        (literalUnidimSet coordCounterexampleProblem s 0) (fun _ ↦ 2) := by
  classical
  have hinv : ∀ (z : ℝ → ℝ) (t : ℝ),
      inverseHarvestRate coordCounterexampleProblem.bio (coordUpdate s 0 z t) (deriv z t) 0 =
        z t * (1 - z t / 4) - deriv z t := fun z t ↦ by
    simp only [inverseHarvestRate_apply, logisticGrowth_apply, coordUpdate_apply_same,
      speciesCoupling_apply, Finset.sum_filter, Fin.sum_univ_one, Fin.lt_def,
      coordCounterexampleProblem]
    norm_num
  have hmem_two : (fun _ : ℝ ↦ (2 : ℝ)) ∈ literalUnidimSet coordCounterexampleProblem s 0 := by
    rw [mem_literalUnidimSet_iff]
    refine ⟨rfl, rfl, TauCeti.IsPiecewiseC1On.of_contDiffOn contDiff_const.contDiffOn,
      ∅, fun t _ ↦ ?_⟩
    rw [hinv, deriv_const']; norm_num [coordCounterexampleProblem]
  refine ⟨hmem_two, fun z hz ↦ ?_⟩
  rw [mem_literalUnidimSet_iff] at hz
  obtain ⟨hz0, hz1, hz_pw, F, hF⟩ := hz
  change z 1 = 2 at hz1
  change TauCeti.IsPiecewiseC1On z 0 1 at hz_pw
  have hz_pos_lo := coordCounterexample_stock_pos hz1 hz_pw (F := F) fun t ht ↦ by
    have hlo := (hF t ht).1; rw [hinv] at hlo; exact hlo
  have hz_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < z t := fun t ht ↦
    lt_of_lt_of_le (mul_pos two_pos (Real.exp_pos (-1))) (hz_pos_lo t ht)
  let u_z : ℝ → ℝ := fun t ↦
    if t ∈ Ioo 0 1 \ (F : Set ℝ) then z t * (1 - z t / 4) - deriv z t else 0
  have hu_z_mem : ∀ t ∈ Icc (0 : ℝ) 1, u_z t ∈ Icc (0 : ℝ) 2 := fun t _ ↦ by
    dsimp only [u_z]; split_ifs with ht
    · have hmem := hF t ht; rw [hinv] at hmem; exact hmem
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
    filter_upwards [ae_notMem_finset_real (insert 1 F)] with t ht ht_Ioc
    exact (ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨⟨ht_Ioc.1, ht_Ioc.2.lt_of_ne fun h ↦
      ht (Finset.mem_coe.mpr (h ▸ Finset.mem_insert_self _ _))⟩,
      fun h ↦ ht (Finset.mem_coe.mpr (Finset.mem_insert_of_mem h))⟩)).symm
  obtain ⟨hL0_int_z, hL0_le⟩ := bolza_const_two_minorant hz0 hz1 hz_pw hz_pos hu_z_mem hz_ae
    hu_z_ae (F := F) fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h ht)
  let L0 : ℝ → ℝ → ℝ → ℝ := fun t y v ↦ -speciesRevenue (13 / 4) 1 1 2 y v * Real.exp (-t)
  have hJ_eq : ∀ (y v : ℝ → ℝ),
      (∫ t in (0 : ℝ)..1, literalUnidimIntegrand coordCounterexampleProblem s 0 t (y t) (v t)) =
        -(∫ t in (0 : ℝ)..1, L0 t (y t) (v t)) := fun y v ↦ by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [literalUnidimIntegrand_apply, discountedRevenue_apply, Fin.sum_univ_one,
      coordUpdate_apply_same, L0, coordCounterexampleProblem, speciesRevenue_apply,
      Real.rpow_two]
    ring_nf
  have hJ_z : literalUnidimProfit coordCounterexampleProblem s 0 z =
      ∫ t in (0 : ℝ)..1, literalUnidimIntegrand coordCounterexampleProblem s 0 t (z t) (u_z t) := by
    rw [literalUnidimProfit_apply]; change (∫ t in (0 : ℝ)..1, _) = _
    refine intervalIntegral.integral_congr_ae ?_; rw [uIoc_of_le zero_le_one]
    filter_upwards [ae_notMem_finset_real (insert 1 F)] with t ht ht_Ioc
    have ht_F : t ∈ Ioo 0 1 \ (F : Set ℝ) := ⟨⟨ht_Ioc.1, ht_Ioc.2.lt_of_ne fun h ↦
      ht (Finset.mem_coe.mpr (h ▸ Finset.mem_insert_self _ _))⟩,
      fun h ↦ ht (Finset.mem_coe.mpr (Finset.mem_insert_of_mem h))⟩
    rw [show inverseHarvestRate coordCounterexampleProblem.bio (coordUpdate s 0 z t)
        (deriv z t) 0 = u_z t by
      dsimp only [u_z]; rw [hinv, ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ht_F)]]
  have hJ_star : literalUnidimProfit coordCounterexampleProblem s 0 (fun _ ↦ 2) =
      ∫ t in (0 : ℝ)..1, literalUnidimIntegrand coordCounterexampleProblem s 0 t 2 1 := by
    rw [literalUnidimProfit_apply]; change (∫ t in (0 : ℝ)..1, _) = _
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [show inverseHarvestRate coordCounterexampleProblem.bio
        (coordUpdate s 0 (fun _ ↦ 2) t) (deriv (fun _ : ℝ ↦ (2 : ℝ)) t) 0 = 1 by
      rw [hinv, deriv_const']; norm_num]
  change literalUnidimProfit coordCounterexampleProblem s 0 z ≤
    literalUnidimProfit coordCounterexampleProblem s 0 (fun _ ↦ 2)
  rw [hJ_z, hJ_star, hJ_eq z u_z, hJ_eq (fun _ ↦ 2) (fun _ ↦ 1)]
  linarith

/-- **Section 3.2 Definition 2 counterexample:**
On `coordCounterexampleProblem` with strictly positive constant equilibrium path `s ≡ 2` and exact
global maximizer `(x_star ≡ 2, u_star ≡ 1)` strictly interior to `[0, 2]`:
- `fisheryCoordinationFun` equals `1 / 4` identically on `[0, 1]`;
- `literalFisheryCoordinationFun` evaluates to `(1 / 4) * (1 + t) * exp (-t)`, taking distinct
  values `1 / 4` at `0` and `(1 / 2) * exp (-1)` at `1`, so no constant `K` satisfies
  `literalFisheryCoordinationFun = K` on `(0, 1)`. -/
theorem literalFisheryCoordinationFun_not_const_witness :
    let P := coordCounterexampleProblem
    let s : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ 2
    let x_star : ℝ → ℝ := fun _ ↦ 2
    let u_star : ℝ → ℝ := fun _ ↦ 1
    P.IsWellPosed ∧ 0 < P.δ ∧ P.hMin 0 < P.hMax 0 ∧
    (∀ t ∈ Icc 0 P.horizon, ∀ j : Fin 1, 0 < s t j) ∧
    (∀ t ∈ Icc 0 P.horizon, 0 < x_star t) ∧
    (∀ t ∈ Icc 0 P.horizon, P.hMin 0 < u_star t ∧ u_star t < P.hMax 0) ∧
    x_star ∈ literalUnidimSet P s 0 ∧
    IsMaxOn (literalUnidimProfit P s 0) (literalUnidimSet P s 0) x_star ∧
    (∀ t ∈ Icc 0 P.horizon, fisheryCoordinationFun P s 0 x_star u_star t = 1 / 4) ∧
    (∀ t : ℝ, literalFisheryCoordinationFun P s 0 x_star u_star t =
      (1 / 4 : ℝ) * (1 + t) * Real.exp (-t)) ∧
    literalFisheryCoordinationFun P s 0 x_star u_star 0 = 1 / 4 ∧
    literalFisheryCoordinationFun P s 0 x_star u_star 1 = (1 / 2 : ℝ) * Real.exp (-1) ∧
    (¬ ∃ K : ℝ, ∀ t ∈ Ioo 0 P.horizon,
      literalFisheryCoordinationFun P s 0 x_star u_star t = K) := by
  intro P s x_star u_star
  obtain ⟨hmem_two, hmax_two⟩ := coordCounterexample_isMaxOn s
  have hd_u : ∀ τ : ℝ, deriv (fun w ↦ literalUnidimIntegrand P s 0 τ 2 w) 1 =
      (1 / 4 : ℝ) * Real.exp (-τ) := fun τ ↦ by
    have hdrv := hasDerivAt_literalUnidimIntegrand_control P s 0 τ 2 1 (Or.inr (by
      norm_num [P, coordCounterexampleProblem]))
    rw [hdrv.deriv]; simp only [P, coordCounterexampleProblem, marginalHarvestRevenue_apply]
    norm_num
  have hd_x : ∀ τ : ℝ, deriv (fun y ↦ literalUnidimIntegrand P s 0 τ y 1) 2 =
      (1 / 4 : ℝ) * Real.exp (-τ) := fun τ ↦ by
    have hdrv := hasDerivAt_literalUnidimIntegrand_state P s 0 τ (by norm_num : (2 : ℝ) ≠ 0) 1
    rw [hdrv.deriv]; simp only [P, coordCounterexampleProblem]; norm_num
  have hdf_0 : ∀ z v : ℝ, deriv (fun y ↦ unidimRHS P s 0 z y v) 2 = 0 := fun z v ↦
    deriv_unidimRHS_const_two s z v
  have hrep : ∀ t : ℝ, fisheryCoordinationFun P s 0 x_star u_star t = 1 / 4 := fun t ↦ by
    simp only [fisheryCoordinationFun_apply, unidimCoordinationFun_apply, coordinationFun_apply,
      x_star, u_star, hd_u, hd_x, hdf_0, intervalIntegral.integral_zero, Real.exp_zero, mul_one]
    rw [integral_quarter_exp_neg]; ring
  have hlit : ∀ t : ℝ, literalFisheryCoordinationFun P s 0 x_star u_star t =
      (1 / 4 : ℝ) * (1 + t) * Real.exp (-t) := fun t ↦ by
    simp only [literalFisheryCoordinationFun_apply, literalUnidimCoordinationFun_apply,
      x_star, u_star, hd_u, hd_x, hdf_0, intervalIntegral.integral_zero, Real.exp_zero, mul_one,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  refine ⟨coordCounterexample_isWellPosed, by norm_num [P, coordCounterexampleProblem],
    by norm_num [P, coordCounterexampleProblem], fun _ _ _ ↦ by norm_num [s],
    fun _ _ ↦ by norm_num [x_star], fun _ _ ↦ ⟨by norm_num [u_star, P, coordCounterexampleProblem],
      by norm_num [u_star, P, coordCounterexampleProblem]⟩, hmem_two, hmax_two,
    fun t _ ↦ hrep t, hlit, by rw [hlit 0]; norm_num, by rw [hlit 1]; ring, ?_⟩
  rintro ⟨K, hK⟩
  have h14 := hK (1 / 4) ⟨by norm_num [P, coordCounterexampleProblem],
    by norm_num [P, coordCounterexampleProblem]⟩
  have h34 := hK (3 / 4) ⟨by norm_num [P, coordCounterexampleProblem],
    by norm_num [P, coordCounterexampleProblem]⟩
  rw [hlit (1 / 4)] at h14; rw [hlit (3 / 4)] at h34
  have hgt : (7 / 5 : ℝ) < Real.exp (1 / 2) := by
    have hexp := Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)
    linarith
  have hratio : Real.exp (-(1 / 4 : ℝ)) = Real.exp (1 / 2) * Real.exp (-(3 / 4 : ℝ)) := by
    rw [← Real.exp_add]; ring_nf
  have hne : (1 / 4 : ℝ) * (1 + 3 / 4) * Real.exp (-(3 / 4)) <
      (1 / 4 : ℝ) * (1 + 1 / 4) * Real.exp (-(1 / 4)) := by
    rw [hratio]; nlinarith [Real.exp_pos (-(3 / 4 : ℝ))]
  linarith

/-- Well-posed degenerate-box fishery problem (`hMin = hMax = 1`) with `p₀ = 5`, `p₁ = 1`, `c = 1`,
`α = 2`, `r = 1`, `k = 4`, `δ = 1`, `T = 1`, `x₀ = x_T = 2`. -/
noncomputable def eqBoundsProblem : FisheryProblem 1 where
  bio := { r := fun _ ↦ 1, k := fun _ ↦ 4, c₂ := fun _ _ ↦ 0, β₂ := fun _ _ ↦ 1,
           γ₂ := fun _ _ ↦ 1, c₃ := fun _ _ _ ↦ 0, β₃ := fun _ _ _ ↦ 0, γ₃ := fun _ _ _ ↦ 0 }
  econ := { p₀ := fun _ ↦ 5, p₁ := fun _ ↦ 1, c := fun _ ↦ 1, α := fun _ ↦ 2 }
  horizon := 1
  δ := 1
  x₀ := (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ 2
  xT := (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ 2
  hMin := (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ 1
  hMax := (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ 1

/-- `eqBoundsProblem` satisfies `FisheryProblem.IsWellPosed`. -/
theorem eqBoundsProblem_isWellPosed : eqBoundsProblem.IsWellPosed :=
  ⟨by norm_num [eqBoundsProblem], by norm_num [eqBoundsProblem],
   fun _ ↦ ⟨by norm_num [eqBoundsProblem], by norm_num [eqBoundsProblem]⟩,
   fun _ ↦ ⟨by norm_num [eqBoundsProblem], by norm_num [eqBoundsProblem],
     by norm_num [eqBoundsProblem], by norm_num [eqBoundsProblem]⟩,
   fun _ ↦ by norm_num [eqBoundsProblem], fun _ ↦ by norm_num [eqBoundsProblem]⟩

/-- **Sharpness of `hMin < hMax`:** On `eqBoundsProblem` (`hMin = hMax = 1`),
`(x_star ≡ 2, u_star ≡ 1)` is admissible and globally optimal on
`literalUnidimSet eqBoundsProblem s 0` (indeed unique admissible constant equilibrium, and we prove
`IsMaxOn` by comparing directly to any `z`), yet the coordination trichotomy fails because
`fisheryCoordinationFun` equals `1 / 4 + (7 / 4) * exp (-t)` and is strictly decreasing on
`(0, 1)` rather than constant. -/
theorem not_coordination_trichotomy_of_eq_bounds_witness :
    let P := eqBoundsProblem
    let s : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ 2
    let x_star : ℝ → ℝ := fun _ ↦ 2
    let u_star : ℝ → ℝ := fun _ ↦ 1
    P.IsWellPosed ∧ P.hMin 0 = P.hMax 0 ∧
    x_star ∈ literalUnidimSet P s 0 ∧
    IsMaxOn (literalUnidimProfit P s 0) (literalUnidimSet P s 0) x_star ∧
    (∀ t : ℝ, fisheryCoordinationFun P s 0 x_star u_star t = 1 / 4 + (7 / 4 : ℝ) * Real.exp (-t)) ∧
    ¬ ∃ K : ℝ, ∀ t ∈ Ioo 0 P.horizon,
      (u_star t = P.hMin 0 → fisheryCoordinationFun P s 0 x_star u_star t ≤ K) ∧
      (u_star t = P.hMax 0 → K ≤ fisheryCoordinationFun P s 0 x_star u_star t) := by
  intro P s x_star u_star
  have hinv : ∀ (z : ℝ → ℝ) (t : ℝ),
      inverseHarvestRate P.bio (coordUpdate s 0 z t) (deriv z t) 0 =
        z t * (1 - z t / 4) - deriv z t := fun z t ↦ by
    simp only [inverseHarvestRate_apply, logisticGrowth_apply, coordUpdate_apply_same,
      speciesCoupling_apply, Finset.sum_filter, Fin.sum_univ_one, Fin.lt_def, P, eqBoundsProblem]
    norm_num
  have hmem : x_star ∈ literalUnidimSet P s 0 := by
    rw [mem_literalUnidimSet_iff]
    refine ⟨rfl, rfl, TauCeti.IsPiecewiseC1On.of_contDiffOn contDiff_const.contDiffOn,
      ∅, fun t _ ↦ ?_⟩
    rw [hinv, deriv_const']; norm_num [P, eqBoundsProblem]
  have hmax : IsMaxOn (literalUnidimProfit P s 0) (literalUnidimSet P s 0) x_star := by
    intro z hz; obtain ⟨hz0, hz1, hz_pw, F, hF⟩ := mem_literalUnidimSet_iff.mp hz
    change z 0 = 2 at hz0; change z 1 = 2 at hz1; change TauCeti.IsPiecewiseC1On z 0 1 at hz_pw
    have hz_cont : ContinuousOn z (Icc 0 1) :=
      (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)) ▸ hz_pw.continuousOn
    have hz_eq_2 : ∀ t ∈ Icc (0 : ℝ) 1, z t = 2 := by
      have hz_deriv : ∀ t ∈ Ioo 0 1 \ (F : Set ℝ), deriv z t = -(z t - 2) ^ 2 / 4 := fun t ht ↦ by
        have hbox := hF t ht; rw [hinv] at hbox
        have hh1 : z t * (1 - z t / 4) - deriv z t = 1 := by
          linarith [show P.hMin 0 = 1 from rfl, show P.hMax 0 = 1 from rfl]
        linarith [show z t * (1 - z t / 4) - 1 = -(z t - 2) ^ 2 / 4 by ring]
      have hz_noninc : ∀ t ∈ Icc (0 : ℝ) 1, z t ≤ 2 := fun t ht ↦ by
        obtain ⟨F₀, hF₀⟩ := hz_pw.exists_finset_differentiableAt
        have hz_c : ContinuousOn z (uIcc 0 t) :=
          (uIcc_of_le ht.1).symm ▸ hz_cont.mono (Icc_subset_Icc_right ht.2)
        have hd_np : ∀ τ ∈ Ioo (min 0 t) (max 0 t) \ ((F ∪ F₀ : Finset ℝ) : Set ℝ),
            HasDerivAt z (-(z τ - 2) ^ 2 / 4) τ := fun τ hτ ↦ by
          rw [min_eq_left ht.1, max_eq_right ht.1] at hτ
          have hτ0 : τ ∈ Ioo 0 1 \ (F : Set ℝ) := ⟨⟨hτ.1.1, hτ.1.2.trans_le ht.2⟩,
            fun h ↦ hτ.2 (Finset.mem_coe.mpr (Finset.mem_union_left F₀ h))⟩
          have hτ1 : τ ∈ Ioo (min (0 : ℝ) 1) (max 0 1) \ (F₀ : Set ℝ) := by
            rw [min_eq_left zero_le_one, max_eq_right zero_le_one]
            exact ⟨hτ0.1, fun h ↦ hτ.2 (Finset.mem_coe.mpr (Finset.mem_union_right F h))⟩
          rw [← hz_deriv τ hτ0]; exact (hF₀ τ hτ1).hasDerivAt
        have hii : IntervalIntegrable (fun τ ↦ -(z τ - 2) ^ 2 / 4) volume 0 t :=
          ((uIcc_of_le ht.1).symm ▸
            ((((hz_cont.sub continuousOn_const).pow 2).neg.div_const 4).mono
              (Icc_subset_Icc_right ht.2))).intervalIntegrable
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset hz_c hd_np hii
        have hnonpos : ∫ τ in (0 : ℝ)..t, -(z τ - 2) ^ 2 / 4 ≤ 0 := by
          have hnn : 0 ≤ ∫ τ in (0 : ℝ)..t, (z τ - 2) ^ 2 / 4 :=
            intervalIntegral.integral_nonneg ht.1 fun τ _ ↦ div_nonneg (sq_nonneg _) (by norm_num)
          rw [show (fun τ ↦ -(z τ - 2) ^ 2 / 4) = fun τ ↦ -((z τ - 2) ^ 2 / 4) by
            funext τ; ring, intervalIntegral.integral_neg]
          linarith
        linarith
      have hz_nondec : ∀ t ∈ Icc (0 : ℝ) 1, 2 ≤ z t := fun t ht ↦ by
        obtain ⟨F₀, hF₀⟩ := hz_pw.exists_finset_differentiableAt
        have hz_c : ContinuousOn z (uIcc t 1) :=
          (uIcc_of_le ht.2).symm ▸ hz_cont.mono (Icc_subset_Icc ht.1 le_rfl)
        have hd_np : ∀ τ ∈ Ioo (min t 1) (max t 1) \ ((F ∪ F₀ : Finset ℝ) : Set ℝ),
            HasDerivAt z (-(z τ - 2) ^ 2 / 4) τ := fun τ hτ ↦ by
          rw [min_eq_left ht.2, max_eq_right ht.2] at hτ
          have hτ0 : τ ∈ Ioo 0 1 \ (F : Set ℝ) := ⟨⟨ht.1.trans_lt hτ.1.1, hτ.1.2⟩,
            fun h ↦ hτ.2 (Finset.mem_coe.mpr (Finset.mem_union_left F₀ h))⟩
          have hτ1 : τ ∈ Ioo (min (0 : ℝ) 1) (max 0 1) \ (F₀ : Set ℝ) := by
            rw [min_eq_left zero_le_one, max_eq_right zero_le_one]
            exact ⟨hτ0.1, fun h ↦ hτ.2 (Finset.mem_coe.mpr (Finset.mem_union_right F h))⟩
          rw [← hz_deriv τ hτ0]; exact (hF₀ τ hτ1).hasDerivAt
        have hii : IntervalIntegrable (fun τ ↦ -(z τ - 2) ^ 2 / 4) volume t 1 :=
          ((uIcc_of_le ht.2).symm ▸
            ((((hz_cont.sub continuousOn_const).pow 2).neg.div_const 4).mono
              (Icc_subset_Icc ht.1 le_rfl))).intervalIntegrable
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset hz_c hd_np hii
        have hnonpos : ∫ τ in t..1, -(z τ - 2) ^ 2 / 4 ≤ 0 := by
          have hnn : 0 ≤ ∫ τ in t..1, (z τ - 2) ^ 2 / 4 :=
            intervalIntegral.integral_nonneg ht.2 fun τ _ ↦ div_nonneg (sq_nonneg _) (by norm_num)
          rw [show (fun τ ↦ -(z τ - 2) ^ 2 / 4) = fun τ ↦ -((z τ - 2) ^ 2 / 4) by
            funext τ; ring, intervalIntegral.integral_neg]
          linarith
        linarith
      exact fun t ht ↦ le_antisymm (hz_noninc t ht) (hz_nondec t ht)
    change literalUnidimProfit P s 0 z ≤ literalUnidimProfit P s 0 x_star
    rw [literalUnidimProfit_apply, literalUnidimProfit_apply]
    refine le_of_eq (intervalIntegral.integral_congr_ae ?_)
    rw [show P.horizon = 1 from rfl, uIoc_of_le zero_le_one]
    filter_upwards [ae_notMem_finset_real (insert 0 (insert 1 F))] with t ht htI
    have ht0 : t ∈ Ioo 0 1 \ (F : Set ℝ) :=
      ⟨⟨htI.1, htI.2.lt_of_ne fun h ↦ ht (by simp [h])⟩, fun h ↦ ht (by simp [h])⟩
    have hzt : z t = 2 := hz_eq_2 t (Ioc_subset_Icc_self htI)
    have hdz : deriv z t = 0 := by
      have hbox := hF t ht0; rw [hinv, hzt] at hbox
      linarith [show P.hMin 0 = 1 from rfl, show P.hMax 0 = 1 from rfl]
    have hupd : coordUpdate s 0 z t = coordUpdate s 0 x_star t := by
      ext j; fin_cases j; simp [coordUpdate_apply_same, hzt, x_star]
    rw [hzt, hupd, hdz, show deriv x_star t = 0 from deriv_const t 2]
  have hd_u : ∀ τ : ℝ, deriv (fun w ↦ literalUnidimIntegrand P s 0 τ 2 w) 1 =
      (2 : ℝ) * Real.exp (-τ) := fun τ ↦ by
    have hdrv := hasDerivAt_literalUnidimIntegrand_control P s 0 τ 2 1 (Or.inr (by
      norm_num [P, eqBoundsProblem]))
    rw [hdrv.deriv]; simp only [P, eqBoundsProblem, marginalHarvestRevenue_apply]; norm_num
  have hd_x : ∀ τ : ℝ, deriv (fun y ↦ literalUnidimIntegrand P s 0 τ y 1) 2 =
      (1 / 4 : ℝ) * Real.exp (-τ) := fun τ ↦ by
    have hdrv := hasDerivAt_literalUnidimIntegrand_state P s 0 τ (by norm_num : (2 : ℝ) ≠ 0) 1
    rw [hdrv.deriv]; simp only [P, eqBoundsProblem]; norm_num
  have hdf_0 : ∀ z v : ℝ, deriv (fun y ↦ unidimRHS P s 0 z y v) 2 = 0 := fun z v ↦ by
    have hdrv := hasDerivAt_unidimRHS_state P s 0 (by norm_num [P, eqBoundsProblem]) z
      (by norm_num : (2 : ℝ) ≠ 0) v
    rw [hdrv.deriv]; simp only [P, eqBoundsProblem, derivSpeciesCouplingDiag_apply,
      Finset.sum_filter, Fin.sum_univ_one, Fin.lt_def]; norm_num
  have hrep : ∀ t : ℝ, fisheryCoordinationFun P s 0 x_star u_star t =
      1 / 4 + (7 / 4 : ℝ) * Real.exp (-t) := fun t ↦ by
    simp only [fisheryCoordinationFun_apply, unidimCoordinationFun_apply, coordinationFun_apply,
      x_star, u_star, hd_u, hd_x, hdf_0, intervalIntegral.integral_zero, Real.exp_zero, mul_one]
    rw [integral_quarter_exp_neg]; ring
  refine ⟨eqBoundsProblem_isWellPosed, rfl, hmem, hmax, hrep, ?_⟩
  rintro ⟨K, hK⟩
  have h14 := hK (1 / 4) ⟨by norm_num [P, eqBoundsProblem], by norm_num [P, eqBoundsProblem]⟩
  have h34 := hK (3 / 4) ⟨by norm_num [P, eqBoundsProblem], by norm_num [P, eqBoundsProblem]⟩
  have h1 := h14.1 rfl
  have h2 := h34.2 rfl
  rw [hrep (1 / 4)] at h1; rw [hrep (3 / 4)] at h2
  linarith [Real.exp_lt_exp.mpr (by norm_num : -(3 / 4 : ℝ) < -(1 / 4 : ℝ))]

/-- **Concrete Theorem 1 non-vacuity witness:**
Instantiates `fishery_necessary_maximum_condition` on `coordCounterexampleProblem` (`s ≡ 2`,
`x_star ≡ 2`, `u_star ≡ 1`) and confirms `K = 1 / 4`. -/
theorem fishery_necessary_maximum_condition_witness :
    let P := coordCounterexampleProblem
    let s : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ 2
    let x_star : ℝ → ℝ := fun _ ↦ 2
    let u_star : ℝ → ℝ := fun _ ↦ 1
    ∃ K : ℝ, K = 1 / 4 ∧ ∀ t ∈ Ioo 0 P.horizon,
      ((P.hMin 0 < u_star t ∧ u_star t < P.hMax 0) →
        fisheryCoordinationFun P s 0 x_star u_star t = K) ∧
      (u_star t = P.hMin 0 → fisheryCoordinationFun P s 0 x_star u_star t ≤ K) ∧
      (u_star t = P.hMax 0 → K ≤ fisheryCoordinationFun P s 0 x_star u_star t) := by
  intro P s x_star u_star
  obtain ⟨hmem_two, hmax_two⟩ := coordCounterexample_isMaxOn s
  have hthm := fishery_necessary_maximum_condition coordCounterexample_isWellPosed 0
    (by norm_num [P, coordCounterexampleProblem])
    (TauCeti.IsPiecewiseC1On.of_contDiffOn contDiff_const.contDiffOn)
    (fun _ _ _ ↦ by norm_num [s]) hmem_two (fun _ _ ↦ by norm_num [x_star]) hmax_two
    (u_star := u_star) (F_u := ∅) (F_ode := ∅)
    (fun _ _ ↦ ⟨by norm_num [u_star, P, coordCounterexampleProblem],
      by norm_num [u_star, P, coordCounterexampleProblem]⟩)
    continuousOn_const (fun t _ ↦ by
      simp only [inverseHarvestRate_apply, logisticGrowth_apply, coordUpdate_apply_same,
        speciesCoupling_apply, Finset.sum_filter, Fin.sum_univ_one, Fin.lt_def,
        coordCounterexampleProblem, deriv_const']
      norm_num)
  obtain ⟨K, hK⟩ := hthm
  have h12 := (hK (1 / 2) ⟨⟨by norm_num [P, coordCounterexampleProblem],
    by norm_num [P, coordCounterexampleProblem]⟩, by simp⟩).1
    ⟨by norm_num [u_star, P, coordCounterexampleProblem],
      by norm_num [u_star, P, coordCounterexampleProblem]⟩
  have hval : fisheryCoordinationFun P s 0 x_star u_star (1 / 2) = 1 / 4 := by
    have hd_u : deriv (fun w ↦ literalUnidimIntegrand P s 0 (1 / 2) 2 w) 1 =
        (1 / 4 : ℝ) * Real.exp (-(1 / 2)) := by
      have hdrv := hasDerivAt_literalUnidimIntegrand_control P s 0 (1 / 2) 2 1 (Or.inr (by
        norm_num [P, coordCounterexampleProblem]))
      rw [hdrv.deriv]; simp only [P, coordCounterexampleProblem, marginalHarvestRevenue_apply]
      norm_num
    have hd_x : ∀ τ : ℝ, deriv (fun y ↦ literalUnidimIntegrand P s 0 τ y 1) 2 =
        (1 / 4 : ℝ) * Real.exp (-τ) := fun τ ↦ by
      have hdrv := hasDerivAt_literalUnidimIntegrand_state P s 0 τ (by norm_num : (2 : ℝ) ≠ 0) 1
      rw [hdrv.deriv]; simp only [P, coordCounterexampleProblem]; norm_num
    have hdf_0 : ∀ z v : ℝ, deriv (fun y ↦ unidimRHS P s 0 z y v) 2 = 0 := fun z v ↦
      deriv_unidimRHS_const_two s z v
    simp only [fisheryCoordinationFun_apply, unidimCoordinationFun_apply, coordinationFun_apply,
      x_star, u_star, hd_u, hd_x, hdf_0, intervalIntegral.integral_zero, Real.exp_zero, mul_one]
    rw [integral_quarter_exp_neg]; ring
  exact ⟨K, h12.symm.trans hval, fun t ht ↦ hK t ⟨ht, by simp⟩⟩

/-- Decoupled two-species well-posed fishery problem (`c₂ = 0`, `c₃ = 0`, `p₀ = 13/4`, `p₁ = 1`,
`c = 1`, `α = 2`, `r = 1`, `k = 4`, `δ = 1`, `T = 1`, `x₀ = x_T = (2, 2)`, `hMin = (0, 0)`,
`hMax = (2, 2)`). -/
noncomputable def decoupledTwoSpeciesProblem : FisheryProblem 2 where
  bio := { r := fun _ ↦ 1, k := fun _ ↦ 4, c₂ := fun _ _ ↦ 0, β₂ := fun _ _ ↦ 1,
           γ₂ := fun _ _ ↦ 1, c₃ := fun _ _ _ ↦ 0, β₃ := fun _ _ _ ↦ 0, γ₃ := fun _ _ _ ↦ 0 }
  econ := { p₀ := fun _ ↦ 13 / 4, p₁ := fun _ ↦ 1, c := fun _ ↦ 1, α := fun _ ↦ 2 }
  horizon := 1
  δ := 1
  x₀ := (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun _ ↦ 2
  xT := (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun _ ↦ 2
  hMin := (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun _ ↦ 0
  hMax := (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun _ ↦ 2

/-- `decoupledTwoSpeciesProblem` satisfies `FisheryProblem.IsWellPosed`. -/
theorem decoupledTwoSpecies_isWellPosed : decoupledTwoSpeciesProblem.IsWellPosed :=
  ⟨by norm_num [decoupledTwoSpeciesProblem], by norm_num [decoupledTwoSpeciesProblem],
   fun _ ↦ ⟨by norm_num [decoupledTwoSpeciesProblem], by norm_num [decoupledTwoSpeciesProblem]⟩,
   fun _ ↦ ⟨by norm_num [decoupledTwoSpeciesProblem], by norm_num [decoupledTwoSpeciesProblem],
     by norm_num [decoupledTwoSpeciesProblem], by norm_num [decoupledTwoSpeciesProblem]⟩,
   fun _ ↦ by norm_num [decoupledTwoSpeciesProblem],
   fun _ ↦ by norm_num [decoupledTwoSpeciesProblem]⟩

/-- **Decoupled two-species (`n = 2`) Theorem 1 non-vacuity witness:**
Instantiates `fishery_necessary_maximum_condition_coupled_of_decoupled` (which directly reduces
to `fishery_necessary_maximum_condition`) on `decoupledTwoSpeciesProblem` (`s ≡ (2, 2)`,
`x_star ≡ 2`, `u_star ≡ 1`) and confirms `K = 1 / 4`. -/
theorem decoupledTwoSpecies_necessary_maximum_condition_witness :
    let P := decoupledTwoSpeciesProblem
    let s : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun _ ↦ 2
    let x_star : ℝ → ℝ := fun _ ↦ 2
    let u_star : ℝ → ℝ := fun _ ↦ 1
    P.IsWellPosed ∧ s ∈ admissibleSet P ∧
    x_star ∈ literalUnidimSet P s 0 ∧ x_star ∈ coupledCoordSlice P s 0 ∧
    IsMaxOn (literalUnidimProfit P s 0) (literalUnidimSet P s 0) x_star ∧
    IsMaxOn (fun z ↦ stateProfit P (coordUpdate s 0 z)) (coupledCoordSlice P s 0) x_star ∧
    ∃ K : ℝ, K = 1 / 4 ∧ ∀ t ∈ Ioo 0 P.horizon,
      ((P.hMin 0 < u_star t ∧ u_star t < P.hMax 0) →
        fisheryCoordinationFun P s 0 x_star u_star t = K) ∧
      (u_star t = P.hMin 0 → fisheryCoordinationFun P s 0 x_star u_star t ≤ K) ∧
      (u_star t = P.hMax 0 → K ≤ fisheryCoordinationFun P s 0 x_star u_star t) := by
  classical
  intro P s x_star u_star
  have hinv : ∀ (z : ℝ → ℝ) (t : ℝ),
      inverseHarvestRate P.bio (coordUpdate s 0 z t) (deriv z t) 0 =
        z t * (1 - z t / 4) - deriv z t := fun z t ↦ by
    simp only [inverseHarvestRate_apply, logisticGrowth_apply, coordUpdate_apply_same,
      speciesCoupling_apply, Finset.sum_filter, Fin.sum_univ_two, Fin.lt_def, P,
      decoupledTwoSpeciesProblem]
    norm_num
  have hs_adm : s ∈ admissibleSet P := by
    rw [mem_admissibleSet_iff]
    refine ⟨by ext i; simp [s, P, decoupledTwoSpeciesProblem],
      by ext i; simp [s, P, decoupledTwoSpeciesProblem],
      TauCeti.IsPiecewiseC1On.of_contDiffOn contDiff_const.contDiffOn, ∅, fun t _ i ↦ ?_⟩
    have hdrv : deriv (fun σ ↦ s σ i) t = 0 := deriv_const t (2 : ℝ)
    rw [hdrv]; fin_cases i <;> simp [P, decoupledTwoSpeciesProblem, inverseHarvestRate_apply,
      logisticGrowth_apply, speciesCoupling_apply, s] <;> norm_num
  have hmem_two : x_star ∈ literalUnidimSet P s 0 := by
    rw [mem_literalUnidimSet_iff]
    refine ⟨by simp [x_star, P, decoupledTwoSpeciesProblem],
      by simp [x_star, P, decoupledTwoSpeciesProblem],
      TauCeti.IsPiecewiseC1On.of_contDiffOn contDiff_const.contDiffOn, ∅, fun t _ ↦ ?_⟩
    rw [hinv, show deriv x_star t = 0 from deriv_const t (2 : ℝ)]
    norm_num [P, decoupledTwoSpeciesProblem, x_star]
  have hmax_two : IsMaxOn (literalUnidimProfit P s 0) (literalUnidimSet P s 0) x_star := by
    intro z hz
    obtain ⟨hz0, hz1, hz_pw, F, hF⟩ := mem_literalUnidimSet_iff.mp hz
    have hz0' : z 0 = 2 := by simpa [P, decoupledTwoSpeciesProblem] using hz0
    have hz1' : z 1 = 2 := by simpa [P, decoupledTwoSpeciesProblem] using hz1
    have hz_pw' : TauCeti.IsPiecewiseC1On z 0 1 := hz_pw
    have hz_pos_lo := coordCounterexample_stock_pos hz1' hz_pw' (F := F) fun t ht ↦ by
      have hlo := (hF t (by simpa [P, decoupledTwoSpeciesProblem] using ht)).1
      rwa [hinv] at hlo
    have hz_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < z t := fun t ht ↦
      lt_of_lt_of_le (mul_pos two_pos (Real.exp_pos (-1))) (hz_pos_lo t ht)
    let u_z : ℝ → ℝ := fun t ↦
      if t ∈ Ioo 0 1 \ (F : Set ℝ) then z t * (1 - z t / 4) - deriv z t else 0
    have hu_z_mem : ∀ t ∈ Icc (0 : ℝ) 1, u_z t ∈ Icc (0 : ℝ) 2 := fun t _ ↦ by
      dsimp only [u_z]; split_ifs with ht
      · have hmem := hF t (by simpa [P, decoupledTwoSpeciesProblem] using ht)
        rw [hinv] at hmem; simpa [P, decoupledTwoSpeciesProblem] using hmem
      · exact ⟨le_rfl, by norm_num⟩
    have hz_cont : ContinuousOn z (Icc 0 1) :=
      (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)) ▸ hz_pw'.continuousOn
    have hz_ae : AEMeasurable z (volume.restrict (Ioc 0 1)) :=
      (hz_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc |>.aemeasurable
    have hu_z_ae : AEMeasurable u_z (volume.restrict (Ioc 0 1)) := by
      have hdz := hz_pw'.intervalIntegrable_deriv.aestronglyMeasurable_restrict_uIoc
      rw [uIoc_of_le zero_le_one] at hdz
      refine ((hz_ae.mul ((aemeasurable_const (b := (1 : ℝ))).sub
        (hz_ae.div_const 4))).sub hdz.aemeasurable).congr ?_
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [ae_notMem_finset_real (insert 1 F)] with t ht ht_Ioc
      exact (ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨⟨ht_Ioc.1, ht_Ioc.2.lt_of_ne fun h ↦
        ht (Finset.mem_coe.mpr (h ▸ Finset.mem_insert_self _ _))⟩,
        fun h ↦ ht (Finset.mem_coe.mpr (Finset.mem_insert_of_mem h))⟩)).symm
    obtain ⟨hL0_int_z, hL0_le⟩ := bolza_const_two_minorant hz0' hz1' hz_pw' hz_pos hu_z_mem hz_ae
      hu_z_ae (F := F) fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h ht)
    let L0 : ℝ → ℝ → ℝ → ℝ := fun t y v ↦ -speciesRevenue (13 / 4) 1 1 2 y v * Real.exp (-t)
    let rest : ℝ → ℝ := fun t ↦ (7 / 4 : ℝ) * Real.exp (-t)
    have hrest_int : IntervalIntegrable rest volume 0 1 :=
      (continuous_const.mul
        (Real.continuous_exp.comp continuous_neg)).continuousOn.intervalIntegrable
    have hL0_star_int : IntervalIntegrable (fun t ↦ L0 t 2 1) volume 0 1 :=
      (continuous_const.mul
        (Real.continuous_exp.comp continuous_neg)).continuousOn.intervalIntegrable
    have hJ_eq : ∀ (y v : ℝ → ℝ), IntervalIntegrable (fun t ↦ L0 t (y t) (v t)) volume 0 1 →
        (∫ t in (0 : ℝ)..1, literalUnidimIntegrand P s 0 t (y t) (v t)) =
          -(∫ t in (0 : ℝ)..1, L0 t (y t) (v t)) + ∫ t in (0 : ℝ)..1, rest t := fun y v hint ↦ by
      have heq : (fun t ↦ literalUnidimIntegrand P s 0 t (y t) (v t)) =
          fun t ↦ -L0 t (y t) (v t) + rest t := by
        ext t
        have hd1 : deriv (fun σ ↦ s σ 1) t = 0 := deriv_const t (2 : ℝ)
        simp only [literalUnidimIntegrand_apply, discountedRevenue_apply, Fin.sum_univ_two,
          coordUpdate_apply_same, coordUpdate_apply_ne _ _ _ _ (by decide : (1 : Fin 2) ≠ 0),
          stateInducedHarvest_apply, inverseHarvestRate_apply, logisticGrowth_apply,
          speciesCoupling_apply, Finset.sum_filter, Fin.lt_def, hd1, L0, rest, P,
          decoupledTwoSpeciesProblem, speciesRevenue_apply, Real.rpow_two, s]
        norm_num; ring
      rw [heq, intervalIntegral.integral_add (f := fun t ↦ -L0 t (y t) (v t)) hint.neg hrest_int,
        intervalIntegral.integral_neg]
    have hJ_z : literalUnidimProfit P s 0 z =
        ∫ t in (0 : ℝ)..1, literalUnidimIntegrand P s 0 t (z t) (u_z t) := by
      rw [literalUnidimProfit_apply, show P.horizon = 1 from rfl]
      refine intervalIntegral.integral_congr_ae ?_; rw [uIoc_of_le zero_le_one]
      filter_upwards [ae_notMem_finset_real (insert 1 F)] with t ht ht_Ioc
      have ht_F : t ∈ Ioo 0 1 \ (F : Set ℝ) := ⟨⟨ht_Ioc.1, ht_Ioc.2.lt_of_ne fun h ↦
        ht (Finset.mem_coe.mpr (h ▸ Finset.mem_insert_self _ _))⟩,
        fun h ↦ ht (Finset.mem_coe.mpr (Finset.mem_insert_of_mem h))⟩
      rw [show inverseHarvestRate P.bio (coordUpdate s 0 z t) (deriv z t) 0 = u_z t by
        dsimp only [u_z]; rw [hinv, ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ht_F)]]
    have hJ_star : literalUnidimProfit P s 0 x_star =
        ∫ t in (0 : ℝ)..1, literalUnidimIntegrand P s 0 t 2 1 := by
      rw [literalUnidimProfit_apply, show P.horizon = 1 from rfl]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [show x_star t = 2 from rfl,
        show inverseHarvestRate P.bio (coordUpdate s 0 x_star t) (deriv x_star t) 0 = 1 by
          rw [hinv, deriv_const']; norm_num [x_star]]
    change literalUnidimProfit P s 0 z ≤ literalUnidimProfit P s 0 x_star
    rw [hJ_z, hJ_star, hJ_eq z u_z hL0_int_z, hJ_eq (fun _ ↦ 2) (fun _ ↦ 1) hL0_star_int]
    linarith
  have hc₂ : ∀ a b : Fin 2, b ≠ a → P.bio.c₂ a b = 0 := fun _ _ _ ↦ rfl
  have hc₃ : ∀ a b c : Fin 2, b < c → b ≠ a → c ≠ a → P.bio.c₃ a b c = 0 := fun _ _ _ _ _ _ ↦ rfl
  have hset := literalUnidimSet_eq_coupledCoordSlice_of_decoupled hc₂ hc₃ hs_adm 0
  have hprof : literalUnidimProfit P s 0 = fun z ↦ stateProfit P (coordUpdate s 0 z) :=
    funext fun z ↦ literalUnidimProfit_eq_stateProfit_of_decoupled hc₂ hc₃ s 0 z
  have hmem_coup : x_star ∈ coupledCoordSlice P s 0 := hset ▸ hmem_two
  have hmax_coup : IsMaxOn (fun z ↦ stateProfit P (coordUpdate s 0 z))
      (coupledCoordSlice P s 0) x_star := by
    rw [← hset, ← hprof]; exact hmax_two
  obtain ⟨K, hK⟩ := fishery_necessary_maximum_condition_coupled_of_decoupled
    decoupledTwoSpecies_isWellPosed 0 (by norm_num [P, decoupledTwoSpeciesProblem]) hc₂ hc₃
    hs_adm (TauCeti.IsPiecewiseC1On.of_contDiffOn contDiff_const.contDiffOn)
    (fun _ _ _ ↦ by norm_num [s]) hmem_coup (fun _ _ ↦ by norm_num [x_star]) hmax_coup
    (u_star := u_star) (F_u := ∅) (F_ode := ∅)
    (fun _ _ ↦ ⟨by norm_num [u_star, P, decoupledTwoSpeciesProblem],
      by norm_num [u_star, P, decoupledTwoSpeciesProblem]⟩)
    continuousOn_const (fun t _ ↦ by rw [hinv, deriv_const']; norm_num [x_star, u_star])
  have h12 := (hK (1 / 2) ⟨⟨by norm_num [P, decoupledTwoSpeciesProblem],
    by norm_num [P, decoupledTwoSpeciesProblem]⟩, by simp⟩).1
    ⟨by norm_num [u_star, P, decoupledTwoSpeciesProblem],
      by norm_num [u_star, P, decoupledTwoSpeciesProblem]⟩
  have hval : fisheryCoordinationFun P s 0 x_star u_star (1 / 2) = 1 / 4 := by
    have hd_u : deriv (fun w ↦ literalUnidimIntegrand P s 0 (1 / 2) 2 w) 1 =
        (1 / 4 : ℝ) * Real.exp (-(1 / 2)) := by
      have hdrv := hasDerivAt_literalUnidimIntegrand_control P s 0 (1 / 2) 2 1 (Or.inr (by
        norm_num [P, decoupledTwoSpeciesProblem]))
      rw [hdrv.deriv]; simp only [P, decoupledTwoSpeciesProblem, marginalHarvestRevenue_apply]
      norm_num
    have hd_x : ∀ τ : ℝ, deriv (fun y ↦ literalUnidimIntegrand P s 0 τ y 1) 2 =
        (1 / 4 : ℝ) * Real.exp (-τ) := fun τ ↦ by
      have hdrv := hasDerivAt_literalUnidimIntegrand_state P s 0 τ (by norm_num : (2 : ℝ) ≠ 0) 1
      rw [hdrv.deriv]; simp only [P, decoupledTwoSpeciesProblem]; norm_num
    have hdf_0 : ∀ z v : ℝ, deriv (fun y ↦ unidimRHS P s 0 z y v) 2 = 0 := fun z v ↦ by
      have hdrv := hasDerivAt_unidimRHS_state P s 0 (by norm_num [P, decoupledTwoSpeciesProblem])
        z (by norm_num : (2 : ℝ) ≠ 0) v
      rw [hdrv.deriv]
      simp only [P, decoupledTwoSpeciesProblem, derivSpeciesCouplingDiag_apply,
        Finset.sum_filter, Fin.sum_univ_two, Fin.lt_def]
      norm_num
    simp only [fisheryCoordinationFun_apply, unidimCoordinationFun_apply, coordinationFun_apply,
      x_star, u_star, hd_u, hd_x, hdf_0, intervalIntegral.integral_zero, Real.exp_zero, mul_one]
    rw [integral_quarter_exp_neg]; ring
  exact ⟨decoupledTwoSpecies_isWellPosed, hs_adm, hmem_two, hmem_coup, hmax_two, hmax_coup,
    K, h12.symm.trans hval, fun t ht ↦ hK t ⟨ht, by simp⟩⟩

end CoordinationWitnesses

end Papers.arxiv_2501_09452
