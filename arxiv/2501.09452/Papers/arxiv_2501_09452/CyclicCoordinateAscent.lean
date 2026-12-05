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

public import PaperLib.Optimization.FirstOrder.SimplexMixture.Zangwill
public import Papers.arxiv_2501_09452.FisheryDynamics

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Cyclic Coordinate Ascent, Unidimensional Slices, and Coupled Zangwill Convergence

Formalizes Section 3.1 (Definition 1, Remark 2, and `\label{UFunct}`) of L. Bayón, P. Fortuny
Ayuso, P. J. García-Nieto, J. A. Otero, P. M. Suárez,
and C. Tasis, *Mid-term bio-economic optimization of multi-species fisheries* (`arXiv:2501.09452`,
*Applied Mathematical Modelling* 66 (2019), 548–561), together with the repaired coupled
coordinate ascent formulation, decoupled coincidence theorems, Zangwill global convergence, and
explicit trajectory admissibility for the three-species base case of Section 4.1 (the coupled
two-species ascent and Theorem 1 witnesses live in `CoupledAscentWitnesses.lean`).

## Main declarations

- `Papers.arxiv_2501_09452.stateInducedHarvest`, `Papers.arxiv_2501_09452.stateProfit`,
  `Papers.arxiv_2501_09452.stateProfit_eq_fisheryProfit_of_ode`,
  `Papers.arxiv_2501_09452.admissibleSet`,
  `Papers.arxiv_2501_09452.mem_admissibleSet_of_isAdmissibleFisheryProcess`,
  `Papers.arxiv_2501_09452.exists_isAdmissibleFisheryProcess_of_mem_admissibleSet`.
- `Papers.arxiv_2501_09452.coordUpdate`, `Papers.arxiv_2501_09452.coordUpdate_apply_same`,
  `Papers.arxiv_2501_09452.coordUpdate_apply_ne`,
  `Papers.arxiv_2501_09452.isPiecewiseC1On_coordUpdate`,
  `Papers.arxiv_2501_09452.literalUnidimIntegrand`,
  `Papers.arxiv_2501_09452.literalUnidimProfit`, `Papers.arxiv_2501_09452.literalUnidimSet`,
  `Papers.arxiv_2501_09452.IsLiteralCoordMaxStep`.
- `Papers.arxiv_2501_09452.coupledCoordSlice`, `Papers.arxiv_2501_09452.IsCoupledCoordStep`,
  `Papers.arxiv_2501_09452.IsCoupledCyclicSweep`,
  `Papers.arxiv_2501_09452.literalUnidimSet_eq_coupledCoordSlice_of_decoupled`,
  `Papers.arxiv_2501_09452.isLiteralCoordMaxStep_iff_isCoupledCoordStep_of_decoupled`,
  `Papers.arxiv_2501_09452.mem_admissibleSet_of_isCoupledCyclicSweep`,
  `Papers.arxiv_2501_09452.stateProfit_le_of_isCoupledCyclicSweep`,
  `Papers.arxiv_2501_09452.monotone_stateProfit_of_isCoupledCyclicSweep_seq`,
  `Papers.arxiv_2501_09452.coupledAscent_clusterPt_of_isCompact`,
  `Papers.arxiv_2501_09452.coupledAscent_tendsto_of_isCompact`.
- `Papers.arxiv_2501_09452.baseCaseTrajectory`,
  `Papers.arxiv_2501_09452.baseCaseTrajectory_pos`,
  `Papers.arxiv_2501_09452.baseCaseTrajectory_mem_admissibleSet`,
  `Papers.arxiv_2501_09452.exists_admissibleFisheryProcess_baseCaseProblem`,
  `Papers.arxiv_2501_09452.coupledCoordSlice_baseCase_nonempty`.

## Source correspondence

- `20180904-AMM-pesca.tex` (`arXiv:2501.09452`), Sections 3.1, 4.1:
  - `\label{Funct}`, `\label{state eq}`: `stateInducedHarvest`, `stateProfit`, `admissibleSet`.
  - `\label{UFunct}`, Definition 1: `literalUnidimIntegrand`, `literalUnidimProfit`,
    `literalUnidimSet`, `IsLiteralCoordMaxStep`.
  - `\label{conv}` (Zangwill coordinate ascent): `coupledCoordSlice`, `IsCoupledCoordStep`,
    `IsCoupledCyclicSweep`, `coupledAscent_clusterPt_of_isCompact`,
    `coupledAscent_tendsto_of_isCompact` (the coupled two-species ascent and Theorem 1 witnesses
    live in `CoupledAscentWitnesses.lean`).
  - Section 4.1 (`\label{X0}`, Tables I–II): `baseCaseTrajectory`, `baseCaseTrajectory_pos`,
    `baseCaseTrajectory_mem_admissibleSet`, `exists_admissibleFisheryProcess_baseCaseProblem`.

## Formalization notes

In coupled fisheries (`g_j ≠ 0`), fixing `s_j` and `h_j` (`j ≠ i`) while enforcing only the `i`-th
box constraint in `literalUnidimSet` allows a literal maximizer in Definition 1 to exit
`admissibleSet` or strictly decrease `stateProfit` (see `SliceCounterexamples.lean` and
`Papers/arxiv_2501_09452/README.md`, `## Formalization Notes`). Using `coupledCoordSlice` and
`z ↦ stateProfit P (coordUpdate s i z)` restores feasibility, monotone ascent, Zangwill
convergence, and exact coincidence in decoupled models.
-/

@[expose] public section

namespace Papers.arxiv_2501_09452

open Dynamics MeasureTheory Set Filter
open scoped Topology

/-! ### State-induced harvest, state profit, and admissible trajectory set -/

section StateFormulation

/-- Harvest vector induced by a state trajectory `z` via `G_i(z(t), ż_i(t))`. -/
noncomputable def stateInducedHarvest {n : ℕ} (P : FisheryProblem n)
    (z : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦
    inverseHarvestRate P.bio (z t) (deriv (fun s ↦ z s i) t) i

lemma stateInducedHarvest_def {n : ℕ} (P : FisheryProblem n) (z : ℝ → EuclideanSpace ℝ (Fin n)) :
    stateInducedHarvest P z = fun t ↦ (WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦
      inverseHarvestRate P.bio (z t) (deriv (fun s ↦ z s i) t) i := rfl

@[simp, grind =]
lemma stateInducedHarvest_apply {n : ℕ} (P : FisheryProblem n)
    (z : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) (i : Fin n) :
    stateInducedHarvest P z t i = inverseHarvestRate P.bio (z t) (deriv (fun s ↦ z s i) t) i :=
  rfl

/-- Total discounted fishery profit evaluated along the state-induced harvest of `z`. -/
noncomputable def stateProfit {n : ℕ} (P : FisheryProblem n)
    (z : ℝ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  fisheryProfit P.econ P.δ P.horizon z (stateInducedHarvest P z)

lemma stateProfit_def {n : ℕ} (P : FisheryProblem n) :
    stateProfit P = fun z ↦ fisheryProfit P.econ P.δ P.horizon z (stateInducedHarvest P z) := rfl

@[simp, grind =]
lemma stateProfit_apply {n : ℕ} (P : FisheryProblem n) (z : ℝ → EuclideanSpace ℝ (Fin n)) :
    stateProfit P z = fisheryProfit P.econ P.δ P.horizon z (stateInducedHarvest P z) := rfl

private lemma deriv_coord_eq_of_differentiableAt {n : ℕ}
    {z : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ} (hz : DifferentiableAt ℝ z t) (i : Fin n) :
    deriv (fun s ↦ z s i) t = deriv z t i :=
  ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t
    hz.hasDerivAt).deriv

private lemma ae_not_mem_finset (F : Finset ℝ) : ∀ᵐ t ∂volume, t ∉ (F : Set ℝ) := by
  rw [ae_iff]; simpa only [not_not, ofPred_mem_eq] using F.finite_toSet.measure_zero volume

/-- If `z` satisfies `ż_i(t) = speciesGrowthRHS P.bio (z t) (u t) i` outside a finite set `F` on
`(0, T)` (`0 ≤ T`), then `stateProfit P z = fisheryProfit P.econ P.δ T z u`. -/
theorem stateProfit_eq_fisheryProfit_of_ode {n : ℕ} {P : FisheryProblem n}
    (hT : 0 ≤ P.horizon) {z u : ℝ → EuclideanSpace ℝ (Fin n)} {F : Finset ℝ}
    (hode : ∀ t ∈ Ioo 0 P.horizon \ (F : Set ℝ), ∀ i : Fin n,
      deriv (fun s ↦ z s i) t = speciesGrowthRHS P.bio (z t) (u t) i) :
    stateProfit P z = fisheryProfit P.econ P.δ P.horizon z u := by
  rw [stateProfit_apply, fisheryProfit_def, fisheryProfit_def]
  refine intervalIntegral.integral_congr_ae ?_; rw [uIoc_of_le hT]
  filter_upwards [ae_not_mem_finset (insert P.horizon F)] with t ht ht_Ioc
  have ht_Ioo : t ∈ Ioo 0 P.horizon \ (F : Set ℝ) :=
    ⟨⟨ht_Ioc.1, ht_Ioc.2.lt_of_ne fun h ↦ ht (Finset.mem_coe.mpr (Finset.mem_insert.mpr (.inl h)))⟩,
      fun h ↦ ht (Finset.mem_coe.mpr (Finset.mem_insert.mpr (.inr h)))⟩
  congr 1; ext i; rw [stateInducedHarvest_apply]
  exact ((eq_inverseHarvestRate_iff P.bio (z t) (u t) (deriv (fun s ↦ z s i) t) i).mpr
    (hode t ht_Ioo i)).symm

/-- Admissible trajectory set `Θ`: piecewise-`C¹` state curves with fixed endpoints `z(0) = x₀`,
`z(T) = x_T`, and state-induced harvest inside `controlBox P.hMin P.hMax` off a finite set. -/
def admissibleSet {n : ℕ} (P : FisheryProblem n) : Set (ℝ → EuclideanSpace ℝ (Fin n)) :=
  {z | z 0 = P.x₀ ∧ z P.horizon = P.xT ∧ TauCeti.IsPiecewiseC1On z 0 P.horizon ∧
    ∃ F : Finset ℝ, ∀ t ∈ Ioo 0 P.horizon \ (F : Set ℝ), ∀ i : Fin n,
      P.hMin i ≤ inverseHarvestRate P.bio (z t) (deriv (fun s ↦ z s i) t) i ∧
      inverseHarvestRate P.bio (z t) (deriv (fun s ↦ z s i) t) i ≤ P.hMax i}

lemma admissibleSet_def {n : ℕ} (P : FisheryProblem n) :
    admissibleSet P = {z | z 0 = P.x₀ ∧ z P.horizon = P.xT ∧
      TauCeti.IsPiecewiseC1On z 0 P.horizon ∧ ∃ F : Finset ℝ,
        ∀ t ∈ Ioo 0 P.horizon \ (F : Set ℝ), ∀ i : Fin n,
          P.hMin i ≤ inverseHarvestRate P.bio (z t) (deriv (fun s ↦ z s i) t) i ∧
          inverseHarvestRate P.bio (z t) (deriv (fun s ↦ z s i) t) i ≤ P.hMax i} := rfl

@[simp, grind =]
lemma mem_admissibleSet_iff {n : ℕ} {P : FisheryProblem n} {z : ℝ → EuclideanSpace ℝ (Fin n)} :
    z ∈ admissibleSet P ↔ z 0 = P.x₀ ∧ z P.horizon = P.xT ∧
      TauCeti.IsPiecewiseC1On z 0 P.horizon ∧ ∃ F : Finset ℝ,
        ∀ t ∈ Ioo 0 P.horizon \ (F : Set ℝ), ∀ i : Fin n,
          P.hMin i ≤ inverseHarvestRate P.bio (z t) (deriv (fun s ↦ z s i) t) i ∧
          inverseHarvestRate P.bio (z t) (deriv (fun s ↦ z s i) t) i ≤ P.hMax i := Iff.rfl

/-- Any piecewise-`C¹` trajectory `z` in an `IsAdmissibleFisheryProcess` `(z, u)` lies in
`admissibleSet P`. -/
theorem mem_admissibleSet_of_isAdmissibleFisheryProcess {n : ℕ} {P : FisheryProblem n}
    {z u : ℝ → EuclideanSpace ℝ (Fin n)} (hadm : IsAdmissibleFisheryProcess P z u)
    (hz_pw : TauCeti.IsPiecewiseC1On z 0 P.horizon) : z ∈ admissibleSet P := by
  rw [isAdmissibleFisheryProcess_iff, isPiecewiseAdmissibleProcess_iff] at hadm
  obtain ⟨⟨hz0, -, hu_mem, -, -, F, hdx⟩, hzT⟩ := hadm; refine ⟨hz0, hzT, hz_pw, F, fun t ht i ↦ ?_⟩
  have hdz : deriv (fun s ↦ z s i) t = speciesGrowthRHS P.bio (z t) (u t) i :=
    ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t
      (hdx t ht)).deriv
  rw [((eq_inverseHarvestRate_iff P.bio (z t) (u t) (deriv (fun s ↦ z s i) t) i).mpr hdz).symm]
  exact (mem_controlBox_iff.mp (hu_mem t (Ioo_subset_Icc_self ht.1))) i

private lemma aemeasurable_speciesCoupling_coord {n : ℕ} (M : MultiSpeciesParams n)
    {z : ℝ → EuclideanSpace ℝ (Fin n)} {μ : Measure ℝ}
    (hz : ∀ j : Fin n, AEMeasurable (fun t ↦ z t j) μ) (i : Fin n) :
    AEMeasurable (fun t ↦ speciesCoupling M (z t).ofLp i) μ := by
  simp only [speciesCoupling_apply]
  refine (Finset.aemeasurable_fun_sum (Finset.univ.filter (fun j ↦ j ≠ i)) fun j _ ↦
    (aemeasurable_const.mul ((hz i).pow_const _)).mul ((hz j).pow_const _)).add
    (Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
      Finset.aemeasurable_fun_sum (Finset.univ.filter (fun k ↦ j < k ∧ j ≠ i ∧ k ≠ i))
        fun k _ ↦ ((aemeasurable_const.mul ((hz i).pow_const _)).mul
          ((hz j).pow_const _)).mul ((hz k).pow_const _))

/-- Any trajectory `z ∈ admissibleSet P` with nonzero coordinates on `[0, T]` induces an
`IsAdmissibleFisheryProcess P z u` with `stateProfit P z = fisheryProfit P.econ P.δ T z u`. -/
theorem exists_isAdmissibleFisheryProcess_of_mem_admissibleSet {n : ℕ} {P : FisheryProblem n}
    (hT : 0 ≤ P.horizon) (hh : ∀ i : Fin n, P.hMin i ≤ P.hMax i)
    (hα : ∀ i : Fin n, 0 ≤ P.econ.α i) {z : ℝ → EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ admissibleSet P) (hz_nz : ∀ t ∈ Icc 0 P.horizon, ∀ i : Fin n, z t i ≠ 0) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin n), IsAdmissibleFisheryProcess P z u ∧
      stateProfit P z = fisheryProfit P.econ P.δ P.horizon z u := by
  classical
  obtain ⟨hz0, hzT, hz_pw, F, hF⟩ := mem_admissibleSet_iff.mp hz
  let u : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦
    if t ∈ Ioo 0 P.horizon \ (F : Set ℝ) then stateInducedHarvest P z t else P.hMin
  have hu_mem : ∀ t ∈ Icc 0 P.horizon, u t ∈ controlBox P.hMin P.hMax := fun t _ i ↦ by
    dsimp only [u]; split_ifs with ht; exacts [hF t ht i, ⟨le_rfl, hh i⟩]
  obtain ⟨F₀, hF₀⟩ := hz_pw.exists_finset_differentiableAt
  have hode_full : ∀ t ∈ Ioo 0 P.horizon \ ((F ∪ F₀ : Finset ℝ) : Set ℝ), ∀ i : Fin n,
      u t i = inverseHarvestRate P.bio (z t) (deriv z t i) i := fun t ht i ↦ by
    have ht_F : t ∈ Ioo 0 P.horizon \ (F : Set ℝ) :=
      ⟨ht.1, fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_union_left F₀ h))⟩
    have ht_F₀ : t ∈ Ioo (min 0 P.horizon) (max 0 P.horizon) \ (F₀ : Set ℝ) := by
      rw [min_eq_left hT, max_eq_right hT]
      exact ⟨ht.1, fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_union_right F h))⟩
    dsimp only [u]; simp only [ht_F, ↓reduceIte, stateInducedHarvest_apply]
    rw [deriv_coord_eq_of_differentiableAt (hF₀ t ht_F₀) i]
  have hz_cont : ContinuousOn z (Icc 0 P.horizon) := (uIcc_of_le hT) ▸ hz_pw.continuousOn
  have hz_ae : ∀ i : Fin n, AEMeasurable (fun t ↦ z t i) (volume.restrict (Ioc 0 P.horizon)) :=
    fun i ↦ ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp_aestronglyMeasurable
      ((hz_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)).aemeasurable
  have hu_ae : ∀ i : Fin n, AEMeasurable (fun t ↦ u t i) (volume.restrict (Ioc 0 P.horizon)) := by
    intro i; have hdz := hz_pw.intervalIntegrable_deriv.aestronglyMeasurable_restrict_uIoc
    rw [uIoc_of_le hT] at hdz
    have hdz_i := ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp_aestronglyMeasurable
      hdz).aemeasurable
    refine (((((aemeasurable_const (b := P.bio.r i)).mul (hz_ae i)).mul
      ((aemeasurable_const (b := (1 : ℝ))).sub ((hz_ae i).div_const (P.bio.k i)))).sub
      (aemeasurable_speciesCoupling_coord P.bio hz_ae i)).sub hdz_i).congr ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_not_mem_finset (insert P.horizon (F ∪ F₀))] with t ht ht_Ioc
    exact (hode_full t ⟨⟨ht_Ioc.1, ht_Ioc.2.lt_of_ne fun h ↦
      ht (Finset.mem_coe.mpr (h ▸ Finset.mem_insert_self _ _))⟩,
      fun h ↦ ht (Finset.mem_coe.mpr (Finset.mem_insert_of_mem h))⟩ i).symm
  have hL_ae : AEStronglyMeasurable (fun t ↦ -discountedRevenue P.econ P.δ t (z t) (u t))
      (volume.restrict (Ioc 0 P.horizon)) := AEMeasurable.aestronglyMeasurable <| by
    simp only [discountedRevenue_apply, speciesRevenue_apply]
    exact ((Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      ((aemeasurable_const.mul (hu_ae i)).sub (aemeasurable_const.mul ((hu_ae i).pow_const 2))).sub
        ((aemeasurable_const.mul ((hu_ae i).pow_const (P.econ.α i))).div (hz_ae i))).mul
      (aemeasurable_id.const_mul (-P.δ)).exp).neg
  obtain ⟨C_exp, hC_exp⟩ := (isCompact_Icc.image_of_continuousOn
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).bddAbove
  have hinv_bdd : ∀ i : Fin n, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 P.horizon, |(z t i)⁻¹| ≤ M := fun i ↦ by
    obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn
      ((((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).continuousOn.comp hz_cont
        (mapsTo_univ _ _)).inv₀ (fun t ht ↦ hz_nz t ht i)).abs)).bddAbove
    exact ⟨max M 0, le_max_right _ _, fun t ht ↦ (hM ⟨t, ht, rfl⟩).trans (le_max_left _ _)⟩
  choose M_inv hM_inv_nn hM_inv using hinv_bdd
  let H_bnd : Fin n → ℝ := fun i ↦ max |P.hMin i| |P.hMax i|
  let C_rev : ℝ := ∑ i : Fin n, (|P.econ.p₀ i| * H_bnd i + |P.econ.p₁ i| * H_bnd i ^ 2 +
    |P.econ.c i| * H_bnd i ^ P.econ.α i * M_inv i)
  have hL_int : IntervalIntegrable (fun t ↦ -discountedRevenue P.econ P.δ t (z t) (u t))
      volume 0 P.horizon := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    refine IntegrableOn.of_bound measure_Ioc_lt_top hL_ae (C_rev * max C_exp 0) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]; filter_upwards with t ht_Ioc
    have ht_Icc := Ioc_subset_Icc_self ht_Ioc
    have hexp_le : |Real.exp (-P.δ * t)| ≤ max C_exp 0 :=
      (abs_of_pos (Real.exp_pos _)).symm ▸ (hC_exp ⟨t, ht_Icc, rfl⟩).trans (le_max_left _ _)
    have hrev_le : |∑ i : Fin n, speciesRevenue (P.econ.p₀ i) (P.econ.p₁ i) (P.econ.c i)
        (P.econ.α i) (z t i) (u t i)| ≤ C_rev := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      have hui := (mem_controlBox_iff.mp (hu_mem t ht_Icc)) i
      have hu_abs : |u t i| ≤ H_bnd i := abs_le.mpr
        ⟨(neg_le.mpr (le_trans (neg_le_abs _) (le_max_left _ _))).trans hui.1,
          hui.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
      rw [speciesRevenue_apply]
      refine ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_pow]
        exact add_le_add (mul_le_mul_of_nonneg_left hu_abs (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hu_abs 2) (abs_nonneg _))
      · rw [div_eq_mul_inv, abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul_of_nonneg_left ((Real.abs_rpow_le_abs_rpow _ _).trans
          (Real.rpow_le_rpow (abs_nonneg _) hu_abs (hα i))) (abs_nonneg _)) (hM_inv i t ht_Icc)
          (abs_nonneg _) (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (le_trans (abs_nonneg _)
            hu_abs) _))
    have hC_nn : 0 ≤ C_rev := Finset.sum_nonneg fun i _ ↦ add_nonneg (add_nonneg
      (mul_nonneg (abs_nonneg _) (le_max_of_le_left (abs_nonneg _)))
      (mul_nonneg (abs_nonneg _) (sq_nonneg _))) (mul_nonneg (mul_nonneg (abs_nonneg _)
        (Real.rpow_nonneg (le_max_of_le_left (abs_nonneg _)) _)) (hM_inv_nn i))
    rw [Real.norm_eq_abs, abs_neg, discountedRevenue_apply, abs_mul]
    exact mul_le_mul hrev_le hexp_le (abs_nonneg _) hC_nn
  refine ⟨u, IsAdmissibleFisheryProcess.of_isPiecewiseC1On hT hz0 hzT hz_pw hu_mem hL_int
    (F := F ∪ F₀) hode_full, stateProfit_eq_fisheryProfit_of_ode hT (F := F ∪ F₀) fun t ht i ↦ ?_⟩
  rw [deriv_coord_eq_of_differentiableAt (hF₀ t (by rw [min_eq_left hT, max_eq_right hT]; exact
    ⟨ht.1, fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_union_right F h))⟩)) i]
  exact (eq_inverseHarvestRate_iff P.bio (z t) (u t) (deriv z t i) i).mp (hode_full t ht i)

/-- Under well-posedness and positive stocks, `z ∈ admissibleSet P` induces an
`IsAdmissibleFisheryProcess P z u` with matching profit. -/
theorem FisheryProblem.IsWellPosed.exists_admissibleProcess {n : ℕ} {P : FisheryProblem n}
    (hwp : P.IsWellPosed) {z : ℝ → EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ admissibleSet P) (hz_pos : ∀ t ∈ Icc 0 P.horizon, ∀ i : Fin n, 0 < z t i) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin n), IsAdmissibleFisheryProcess P z u ∧
      stateProfit P z = fisheryProfit P.econ P.δ P.horizon z u :=
  exists_isAdmissibleFisheryProcess_of_mem_admissibleSet hwp.1.le hwp.2.2.2.2.2
    (fun i ↦ zero_le_one.trans (hwp.2.2.2.2.1 i)) hz (fun t ht i ↦ (hz_pos t ht i).ne')

end StateFormulation

/-! ### Coordinate replacement and literal unidimensional slice -/

section LiteralSlice

/-- Replaces the `i`-th coordinate of `s t : EuclideanSpace ℝ (Fin n)` with `z t : ℝ`. -/
def coordUpdate {n : ℕ} (s : ℝ → EuclideanSpace ℝ (Fin n)) (i : Fin n)
    (z : ℝ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm (Function.update (s t).ofLp i (z t))

lemma coordUpdate_def {n : ℕ} (s : ℝ → EuclideanSpace ℝ (Fin n)) (i : Fin n) (z : ℝ → ℝ) :
    coordUpdate s i z = fun t ↦
      (WithLp.equiv 2 (Fin n → ℝ)).symm (Function.update (s t).ofLp i (z t)) := rfl

@[simp, grind =]
lemma coordUpdate_apply_same {n : ℕ} (s : ℝ → EuclideanSpace ℝ (Fin n)) (i : Fin n)
    (z : ℝ → ℝ) (t : ℝ) : coordUpdate s i z t i = z t := by simp [coordUpdate]

@[simp, grind =]
lemma coordUpdate_apply_ne {n : ℕ} (s : ℝ → EuclideanSpace ℝ (Fin n)) (i : Fin n)
    (z : ℝ → ℝ) (t : ℝ) {j : Fin n} (hj : j ≠ i) :
    coordUpdate s i z t j = s t j := by simp [coordUpdate, hj]

lemma coordUpdate_self {n : ℕ} (s : ℝ → EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    coordUpdate s i (fun t ↦ s t i) = s := by ext t j; by_cases hj : j = i <;> simp [hj]

lemma coordUpdate_coordUpdate_same {n : ℕ} (s : ℝ → EuclideanSpace ℝ (Fin n)) (i : Fin n)
    (z₁ z₂ : ℝ → ℝ) : coordUpdate (coordUpdate s i z₁) i z₂ = coordUpdate s i z₂ := by
  ext t j; by_cases hj : j = i <;> simp [hj]

/-- Replacing one coordinate of a piecewise-`C¹` curve by a piecewise-`C¹` scalar curve yields a
piecewise-`C¹` curve. -/
theorem isPiecewiseC1On_coordUpdate {n : ℕ} {s : ℝ → EuclideanSpace ℝ (Fin n)} {i : Fin n}
    {z : ℝ → ℝ} {a b : ℝ} (hs : TauCeti.IsPiecewiseC1On s a b)
    (hz : TauCeti.IsPiecewiseC1On z a b) : TauCeti.IsPiecewiseC1On (coordUpdate s i z) a b := by
  let eᵢ : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm (Pi.single i (1 : ℝ))
  have hsi : TauCeti.IsPiecewiseC1On (fun t ↦ s t i) a b :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin n ↦ ℝ) i).contDiff.contDiffOn.comp_isPiecewiseC1On
      hs (mapsTo_univ _ _)
  refine (hs.add ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) eᵢ).contDiff.contDiffOn
    |>.comp_isPiecewiseC1On (hz.sub hsi) (mapsTo_univ _ _))).congr fun t _ ↦ ?_
  ext j; by_cases hj : j = i <;> simp [hj, eᵢ]

/-- Literal unidimensional integrand `F_i^s(t, x_i, u_i)` of Equation `(25)`. -/
noncomputable def literalUnidimIntegrand {n : ℕ} (P : FisheryProblem n)
    (s : ℝ → EuclideanSpace ℝ (Fin n)) (i : Fin n) (t x_i u_i : ℝ) : ℝ :=
  discountedRevenue P.econ P.δ t (coordUpdate s i (fun _ ↦ x_i) t)
    (coordUpdate (stateInducedHarvest P s) i (fun _ ↦ u_i) t)

lemma literalUnidimIntegrand_def {n : ℕ} (P : FisheryProblem n)
    (s : ℝ → EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    literalUnidimIntegrand P s i = fun t x_i u_i ↦ discountedRevenue P.econ P.δ t
      (coordUpdate s i (fun _ ↦ x_i) t) (coordUpdate (stateInducedHarvest P s) i (fun _ ↦ u_i) t) :=
  rfl

@[simp, grind =]
lemma literalUnidimIntegrand_apply {n : ℕ} (P : FisheryProblem n)
    (s : ℝ → EuclideanSpace ℝ (Fin n)) (i : Fin n) (t x_i u_i : ℝ) :
    literalUnidimIntegrand P s i t x_i u_i = discountedRevenue P.econ P.δ t
      (coordUpdate s i (fun _ ↦ x_i) t) (coordUpdate (stateInducedHarvest P s) i (fun _ ↦ u_i) t) :=
  rfl

/-- Literal unidimensional profit functional `J_i^s(z_i)` of Equation `(26)`. -/
noncomputable def literalUnidimProfit {n : ℕ} (P : FisheryProblem n)
    (s : ℝ → EuclideanSpace ℝ (Fin n)) (i : Fin n) (z_i : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..P.horizon, literalUnidimIntegrand P s i t (z_i t)
    (inverseHarvestRate P.bio (coordUpdate s i z_i t) (deriv z_i t) i)

lemma literalUnidimProfit_def {n : ℕ} (P : FisheryProblem n)
    (s : ℝ → EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    literalUnidimProfit P s i = fun z_i ↦ ∫ t in (0 : ℝ)..P.horizon,
      literalUnidimIntegrand P s i t (z_i t)
        (inverseHarvestRate P.bio (coordUpdate s i z_i t) (deriv z_i t) i) := rfl

@[simp, grind =]
lemma literalUnidimProfit_apply {n : ℕ} (P : FisheryProblem n)
    (s : ℝ → EuclideanSpace ℝ (Fin n)) (i : Fin n) (z_i : ℝ → ℝ) :
    literalUnidimProfit P s i z_i = ∫ t in (0 : ℝ)..P.horizon,
      literalUnidimIntegrand P s i t (z_i t)
        (inverseHarvestRate P.bio (coordUpdate s i z_i t) (deriv z_i t) i) := rfl

/-- Literal unidimensional constraint set `Θ_i^s` of Equation `(27)`. -/
def literalUnidimSet {n : ℕ} (P : FisheryProblem n)
    (s : ℝ → EuclideanSpace ℝ (Fin n)) (i : Fin n) : Set (ℝ → ℝ) :=
  {z_i | z_i 0 = P.x₀ i ∧ z_i P.horizon = P.xT i ∧ TauCeti.IsPiecewiseC1On z_i 0 P.horizon ∧
    ∃ F : Finset ℝ, ∀ t ∈ Ioo 0 P.horizon \ (F : Set ℝ),
      P.hMin i ≤ inverseHarvestRate P.bio (coordUpdate s i z_i t) (deriv z_i t) i ∧
      inverseHarvestRate P.bio (coordUpdate s i z_i t) (deriv z_i t) i ≤ P.hMax i}

lemma literalUnidimSet_def {n : ℕ} (P : FisheryProblem n)
    (s : ℝ → EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    literalUnidimSet P s i = {z_i | z_i 0 = P.x₀ i ∧ z_i P.horizon = P.xT i ∧
      TauCeti.IsPiecewiseC1On z_i 0 P.horizon ∧ ∃ F : Finset ℝ,
        ∀ t ∈ Ioo 0 P.horizon \ (F : Set ℝ),
          P.hMin i ≤ inverseHarvestRate P.bio (coordUpdate s i z_i t) (deriv z_i t) i ∧
          inverseHarvestRate P.bio (coordUpdate s i z_i t) (deriv z_i t) i ≤ P.hMax i} := rfl

@[simp, grind =]
lemma mem_literalUnidimSet_iff {n : ℕ} {P : FisheryProblem n}
    {s : ℝ → EuclideanSpace ℝ (Fin n)} {i : Fin n} {z_i : ℝ → ℝ} :
    z_i ∈ literalUnidimSet P s i ↔
      z_i 0 = P.x₀ i ∧ z_i P.horizon = P.xT i ∧ TauCeti.IsPiecewiseC1On z_i 0 P.horizon ∧
      ∃ F : Finset ℝ, ∀ t ∈ Ioo 0 P.horizon \ (F : Set ℝ),
        P.hMin i ≤ inverseHarvestRate P.bio (coordUpdate s i z_i t) (deriv z_i t) i ∧
        inverseHarvestRate P.bio (coordUpdate s i z_i t) (deriv z_i t) i ≤ P.hMax i := Iff.rfl

/-- Definition 1 step relation: `s_next` replaces `s i` by a maximizer of
`literalUnidimProfit P s i` on `literalUnidimSet P s i`. -/
def IsLiteralCoordMaxStep {n : ℕ} (P : FisheryProblem n) (i : Fin n)
    (s s_next : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ zStar ∈ literalUnidimSet P s i,
    IsMaxOn (literalUnidimProfit P s i) (literalUnidimSet P s i) zStar ∧
    s_next = coordUpdate s i zStar

lemma isLiteralCoordMaxStep_def {n : ℕ} (P : FisheryProblem n) (i : Fin n)
    (s s_next : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsLiteralCoordMaxStep P i s s_next = (∃ zStar ∈ literalUnidimSet P s i,
      IsMaxOn (literalUnidimProfit P s i) (literalUnidimSet P s i) zStar ∧
      s_next = coordUpdate s i zStar) := rfl

@[simp, grind =]
lemma isLiteralCoordMaxStep_iff {n : ℕ} {P : FisheryProblem n} {i : Fin n}
    {s s_next : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsLiteralCoordMaxStep P i s s_next ↔ ∃ zStar ∈ literalUnidimSet P s i,
      IsMaxOn (literalUnidimProfit P s i) (literalUnidimSet P s i) zStar ∧
      s_next = coordUpdate s i zStar := Iff.rfl

end LiteralSlice

/-! ### Repaired coupled coordinate ascent and Zangwill global convergence -/

section CoupledAscentAndZangwill

/-- Coupled admissible unidimensional slice `Θ_i^c(s)` consisting of all scalar curves `z_i`
whose coordinate replacement `coordUpdate s i z_i` remains in `admissibleSet P`. -/
def coupledCoordSlice {n : ℕ} (P : FisheryProblem n)
    (s : ℝ → EuclideanSpace ℝ (Fin n)) (i : Fin n) : Set (ℝ → ℝ) :=
  {z : ℝ → ℝ | coordUpdate s i z ∈ admissibleSet P}

lemma coupledCoordSlice_def {n : ℕ} (P : FisheryProblem n) (s : ℝ → EuclideanSpace ℝ (Fin n))
    (i : Fin n) : coupledCoordSlice P s i = {z : ℝ → ℝ | coordUpdate s i z ∈ admissibleSet P} := rfl

@[simp, grind =]
lemma mem_coupledCoordSlice_iff {n : ℕ} {P : FisheryProblem n}
    {s : ℝ → EuclideanSpace ℝ (Fin n)} {i : Fin n} {z : ℝ → ℝ} :
    z ∈ coupledCoordSlice P s i ↔ coordUpdate s i z ∈ admissibleSet P := Iff.rfl

/-- Every trajectory `s ∈ admissibleSet P` contains its `i`-th coordinate in `coupledCoordSlice`. -/
theorem self_mem_coupledCoordSlice {n : ℕ} {P : FisheryProblem n}
    {s : ℝ → EuclideanSpace ℝ (Fin n)} (hs : s ∈ admissibleSet P) (i : Fin n) :
    (fun t ↦ s t i) ∈ coupledCoordSlice P s i := by
  rw [mem_coupledCoordSlice_iff, coordUpdate_self]; exact hs

/-- The coupled slice `coupledCoordSlice P s i` is always a subset of `literalUnidimSet P s i`. -/
theorem coupledCoordSlice_subset_literalUnidimSet {n : ℕ} (P : FisheryProblem n)
    (s : ℝ → EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    coupledCoordSlice P s i ⊆ literalUnidimSet P s i := by
  intro z hz
  obtain ⟨hz0, hzT, hz_pw, F, hF⟩ := mem_admissibleSet_iff.mp (mem_coupledCoordSlice_iff.mp hz)
  rw [mem_literalUnidimSet_iff]
  have hz0_i : z 0 = P.x₀ i := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hz0
  have hzT_i : z P.horizon = P.xT i := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hzT
  have hz_pw_i : TauCeti.IsPiecewiseC1On z 0 P.horizon :=
    ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin n ↦ ℝ) i).contDiff.contDiffOn.comp_isPiecewiseC1On
      hz_pw (mapsTo_univ _ _)).congr fun t _ ↦ (coordUpdate_apply_same s i z t).symm
  refine ⟨hz0_i, hzT_i, hz_pw_i, F, fun t ht ↦ ?_⟩
  simpa only [funext (coordUpdate_apply_same s i z)] using hF t ht i

/-- Repaired `i`-th coupled coordinate maximization step replacing `s i` by a maximizer of
`z ↦ stateProfit P (coordUpdate s i z)` on `coupledCoordSlice P s i`. -/
def IsCoupledCoordStep {n : ℕ} (P : FisheryProblem n) (i : Fin n)
    (s s' : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ zStar ∈ coupledCoordSlice P s i,
    IsMaxOn (fun z ↦ stateProfit P (coordUpdate s i z)) (coupledCoordSlice P s i) zStar ∧
    s' = coordUpdate s i zStar

lemma isCoupledCoordStep_def {n : ℕ} (P : FisheryProblem n) (i : Fin n)
    (s s' : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsCoupledCoordStep P i s s' = (∃ zStar ∈ coupledCoordSlice P s i,
      IsMaxOn (fun z ↦ stateProfit P (coordUpdate s i z)) (coupledCoordSlice P s i) zStar ∧
      s' = coordUpdate s i zStar) := rfl

@[simp, grind =]
lemma isCoupledCoordStep_iff {n : ℕ} {P : FisheryProblem n} {i : Fin n}
    {s s' : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsCoupledCoordStep P i s s' ↔ ∃ zStar ∈ coupledCoordSlice P s i,
      IsMaxOn (fun z ↦ stateProfit P (coordUpdate s i z)) (coupledCoordSlice P s i) zStar ∧
      s' = coordUpdate s i zStar := Iff.rfl

/-- Repaired full cyclic sweep across all coordinates `i : Fin n` in order. -/
def IsCoupledCyclicSweep {n : ℕ} (P : FisheryProblem n)
    (s s' : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ chain : Fin (n + 1) → (ℝ → EuclideanSpace ℝ (Fin n)),
    chain 0 = s ∧ chain (Fin.last n) = s' ∧
    ∀ i : Fin n, IsCoupledCoordStep P i (chain i.castSucc) (chain i.succ)

lemma isCoupledCyclicSweep_def {n : ℕ} (P : FisheryProblem n)
    (s s' : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsCoupledCyclicSweep P s s' = (∃ chain : Fin (n + 1) → (ℝ → EuclideanSpace ℝ (Fin n)),
      chain 0 = s ∧ chain (Fin.last n) = s' ∧
      ∀ i : Fin n, IsCoupledCoordStep P i (chain i.castSucc) (chain i.succ)) := rfl

@[simp, grind =]
lemma isCoupledCyclicSweep_iff {n : ℕ} {P : FisheryProblem n}
    {s s' : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsCoupledCyclicSweep P s s' ↔ ∃ chain : Fin (n + 1) → (ℝ → EuclideanSpace ℝ (Fin n)),
      chain 0 = s ∧ chain (Fin.last n) = s' ∧
      ∀ i : Fin n, IsCoupledCoordStep P i (chain i.castSucc) (chain i.succ) := Iff.rfl

/-- In a decoupled fishery (`c₂ = 0` off-diagonal and `c₃ = 0`), `speciesCoupling` vanishes. -/
theorem speciesCoupling_eq_zero_of_decoupled {n : ℕ} (M : MultiSpeciesParams n)
    (hc₂ : ∀ i j : Fin n, j ≠ i → M.c₂ i j = 0)
    (hc₃ : ∀ i j k : Fin n, j < k → j ≠ i → k ≠ i → M.c₃ i j k = 0)
    (x : Fin n → ℝ) (i : Fin n) : speciesCoupling M x i = 0 := by
  rw [speciesCoupling_apply]
  have h1 : ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i),
      M.c₂ i j * (x i) ^ (M.β₂ i j) * (x j) ^ (M.γ₂ i j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [hc₂ i j (Finset.mem_filter.mp hj).2, zero_mul, zero_mul]
  have h2 : ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k ↦ j < k ∧ j ≠ i ∧ k ≠ i),
      M.c₃ i j k * (x i) ^ (M.β₃ i j k) * (x j) ^ (M.γ₃ i j k) * (x k) ^ (M.γ₃ i k j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k hk ↦ by
      have hk' := (Finset.mem_filter.mp hk).2
      rw [hc₃ i j k hk'.1 hk'.2.1 hk'.2.2, zero_mul, zero_mul, zero_mul]
  rw [h1, h2, add_zero]

/-- **Decoupled coincidence (constraint set):** when all inter-species coupling coefficients vanish
and `s ∈ admissibleSet P`, `literalUnidimSet P s i = coupledCoordSlice P s i`. -/
theorem literalUnidimSet_eq_coupledCoordSlice_of_decoupled {n : ℕ} {P : FisheryProblem n}
    (hc₂ : ∀ i j : Fin n, j ≠ i → P.bio.c₂ i j = 0)
    (hc₃ : ∀ i j k : Fin n, j < k → j ≠ i → k ≠ i → P.bio.c₃ i j k = 0)
    {s : ℝ → EuclideanSpace ℝ (Fin n)} (hs : s ∈ admissibleSet P) (i : Fin n) :
    literalUnidimSet P s i = coupledCoordSlice P s i := by
  refine Subset.antisymm ?_ (coupledCoordSlice_subset_literalUnidimSet P s i)
  intro z hz; obtain ⟨hz0, hzT, hz_pw, F, hF⟩ := mem_literalUnidimSet_iff.mp hz
  obtain ⟨hs0, hsT, hs_pw, F_s, hF_s⟩ := mem_admissibleSet_iff.mp hs
  rw [mem_coupledCoordSlice_iff, mem_admissibleSet_iff]
  refine ⟨by ext j; by_cases hj : j = i <;> simp [hj, hz0, hs0],
    by ext j; by_cases hj : j = i <;> simp [hj, hzT, hsT],
    isPiecewiseC1On_coordUpdate hs_pw hz_pw, F ∪ F_s, fun t ht j ↦ ?_⟩
  by_cases hj : j = i
  · subst hj; simpa only [funext (coordUpdate_apply_same s j z)] using
      hF t ⟨ht.1, fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_union_left F_s h))⟩
  · have heq : (fun τ ↦ coordUpdate s i z τ j) = fun τ ↦ s τ j :=
      funext fun τ ↦ coordUpdate_apply_ne s i z τ hj
    simpa only [inverseHarvestRate_apply, heq, coordUpdate_apply_ne s i z t hj,
      speciesCoupling_eq_zero_of_decoupled P.bio hc₂ hc₃] using
      hF_s t ⟨ht.1, fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_union_right F h))⟩ j

/-- **Decoupled coincidence (objective):** when all inter-species coupling coefficients vanish,
`literalUnidimProfit P s i z = stateProfit P (coordUpdate s i z)`. -/
theorem literalUnidimProfit_eq_stateProfit_of_decoupled {n : ℕ} {P : FisheryProblem n}
    (hc₂ : ∀ i j : Fin n, j ≠ i → P.bio.c₂ i j = 0)
    (hc₃ : ∀ i j k : Fin n, j < k → j ≠ i → k ≠ i → P.bio.c₃ i j k = 0)
    (s : ℝ → EuclideanSpace ℝ (Fin n)) (i : Fin n) (z : ℝ → ℝ) :
    literalUnidimProfit P s i z = stateProfit P (coordUpdate s i z) := by
  rw [literalUnidimProfit_apply, stateProfit_apply, fisheryProfit_def]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_; rw [literalUnidimIntegrand_apply]
  have hx_eq : coordUpdate s i (fun _ ↦ z t) t = coordUpdate s i z t := by
    ext j; by_cases hj : j = i <;> simp [hj]
  have hu_eq : coordUpdate (stateInducedHarvest P s) i
        (fun _ ↦ inverseHarvestRate P.bio (coordUpdate s i z t) (deriv z t) i) t =
      stateInducedHarvest P (coordUpdate s i z) t := by
    ext j; by_cases hj : j = i
    · subst hj; rw [coordUpdate_apply_same, stateInducedHarvest_apply,
        funext (coordUpdate_apply_same s j z)]
    · simp only [coordUpdate_apply_ne _ _ _ _ hj, stateInducedHarvest_apply,
        inverseHarvestRate_apply, speciesCoupling_eq_zero_of_decoupled P.bio hc₂ hc₃]
  rw [hx_eq, hu_eq]

/-- **Decoupled coincidence (step equivalence):** when inter-species coupling coefficients vanish
and `s ∈ admissibleSet P`, `IsLiteralCoordMaxStep P i s s' ↔ IsCoupledCoordStep P i s s'`. -/
theorem isLiteralCoordMaxStep_iff_isCoupledCoordStep_of_decoupled {n : ℕ} {P : FisheryProblem n}
    (hc₂ : ∀ i j : Fin n, j ≠ i → P.bio.c₂ i j = 0)
    (hc₃ : ∀ i j k : Fin n, j < k → j ≠ i → k ≠ i → P.bio.c₃ i j k = 0)
    {s : ℝ → EuclideanSpace ℝ (Fin n)} (hs : s ∈ admissibleSet P)
    (i : Fin n) (s' : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsLiteralCoordMaxStep P i s s' ↔ IsCoupledCoordStep P i s s' := by
  have hset := literalUnidimSet_eq_coupledCoordSlice_of_decoupled hc₂ hc₃ hs i
  have hprof : literalUnidimProfit P s i = fun z ↦ stateProfit P (coordUpdate s i z) :=
    funext fun z ↦ literalUnidimProfit_eq_stateProfit_of_decoupled hc₂ hc₃ s i z
  simp only [isLiteralCoordMaxStep_iff, isCoupledCoordStep_iff, hset, hprof]

/-- A coupled coordinate maximization step always lands in `admissibleSet P`. -/
theorem mem_admissibleSet_of_isCoupledCoordStep {n : ℕ} {P : FisheryProblem n} {i : Fin n}
    {s s' : ℝ → EuclideanSpace ℝ (Fin n)} (hstep : IsCoupledCoordStep P i s s') :
    s' ∈ admissibleSet P := by obtain ⟨_, h, -, rfl⟩ := hstep; exact h

/-- A coupled coordinate maximization step from `s ∈ admissibleSet P` never decreases profit. -/
theorem stateProfit_le_of_isCoupledCoordStep {n : ℕ} {P : FisheryProblem n} {i : Fin n}
    {s s' : ℝ → EuclideanSpace ℝ (Fin n)} (hs : s ∈ admissibleSet P)
    (hstep : IsCoupledCoordStep P i s s') : stateProfit P s ≤ stateProfit P s' := by
  obtain ⟨zStar, -, hzStar_max, rfl⟩ := hstep
  simpa only [mem_ofPred_eq, coordUpdate_self] using hzStar_max (self_mem_coupledCoordSlice hs i)

private lemma admissibleSet_and_profit_of_isCoupledCyclicSweep_aux {n : ℕ} {P : FisheryProblem n}
    {chain : Fin (n + 1) → (ℝ → EuclideanSpace ℝ (Fin n))} (h0 : chain 0 ∈ admissibleSet P)
    (hsteps : ∀ i : Fin n, IsCoupledCoordStep P i (chain i.castSucc) (chain i.succ)) :
    ∀ k : ℕ, (hk : k ≤ n) → chain ⟨k, Nat.lt_succ_of_le hk⟩ ∈ admissibleSet P ∧
      stateProfit P (chain 0) ≤ stateProfit P (chain ⟨k, Nat.lt_succ_of_le hk⟩) := by
  intro k; induction k with
  | zero => exact fun _ ↦ ⟨h0, le_rfl⟩
  | succ k ih =>
      intro hk; obtain ⟨ih_adm, ih_le⟩ := ih (Nat.le_of_succ_le hk); have h := hsteps ⟨k, hk⟩
      exact ⟨mem_admissibleSet_of_isCoupledCoordStep h,
        ih_le.trans (stateProfit_le_of_isCoupledCoordStep ih_adm h)⟩

/-- A coupled cyclic sweep preserves membership in `admissibleSet P`. -/
theorem mem_admissibleSet_of_isCoupledCyclicSweep {n : ℕ} {P : FisheryProblem n}
    {s s' : ℝ → EuclideanSpace ℝ (Fin n)} (hs : s ∈ admissibleSet P)
    (hsweep : IsCoupledCyclicSweep P s s') : s' ∈ admissibleSet P := by
  obtain ⟨chain, rfl, rfl, hsteps⟩ := hsweep
  exact (admissibleSet_and_profit_of_isCoupledCyclicSweep_aux hs hsteps n le_rfl).1

/-- A coupled cyclic sweep from `s ∈ admissibleSet P` never decreases `stateProfit P`. -/
theorem stateProfit_le_of_isCoupledCyclicSweep {n : ℕ} {P : FisheryProblem n}
    {s s' : ℝ → EuclideanSpace ℝ (Fin n)} (hs : s ∈ admissibleSet P)
    (hsweep : IsCoupledCyclicSweep P s s') : stateProfit P s ≤ stateProfit P s' := by
  obtain ⟨chain, rfl, rfl, hsteps⟩ := hsweep
  exact (admissibleSet_and_profit_of_isCoupledCyclicSweep_aux hs hsteps n le_rfl).2

/-- Any sequence generated by coupled cyclic sweeps from `s_seq 0 ∈ admissibleSet P` remains
inside `admissibleSet P` and achieves monotone nondecreasing `stateProfit P`. -/
theorem monotone_stateProfit_of_isCoupledCyclicSweep_seq {n : ℕ} {P : FisheryProblem n}
    {s_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin n)} (h0 : s_seq 0 ∈ admissibleSet P)
    (hstep : ∀ k : ℕ, IsCoupledCyclicSweep P (s_seq k) (s_seq (k + 1))) :
    (∀ k : ℕ, s_seq k ∈ admissibleSet P) ∧ Monotone (fun k ↦ stateProfit P (s_seq k)) := by
  have hadm : ∀ k : ℕ, s_seq k ∈ admissibleSet P :=
    Nat.rec h0 fun k ih ↦ mem_admissibleSet_of_isCoupledCyclicSweep ih (hstep k)
  exact ⟨hadm, monotone_nat_of_le_succ fun k ↦
    stateProfit_le_of_isCoupledCyclicSweep (hadm k) (hstep k)⟩

private lemma coupledAscent_mono_of_maps {n : ℕ} {P : FisheryProblem n}
    {K : Set (ℝ → EuclideanSpace ℝ (Fin n))} (hK_sub : K ⊆ admissibleSet P)
    {φ : (ℝ → EuclideanSpace ℝ (Fin n)) → (ℝ → EuclideanSpace ℝ (Fin n))}
    (hφ_maps : MapsTo φ K K) (hφ_sweep : ∀ s ∈ K, IsCoupledCyclicSweep P s (φ s))
    {s₀ : ℝ → EuclideanSpace ℝ (Fin n)} (hs₀ : s₀ ∈ K) :
    (∀ k : ℕ, φ^[k] s₀ ∈ K) ∧ Monotone (stateProfit P ∘ fun k ↦ φ^[k] s₀) := by
  have hmem : ∀ k : ℕ, φ^[k] s₀ ∈ K := fun k ↦ hφ_maps.iterate k hs₀
  exact ⟨hmem, (monotone_stateProfit_of_isCoupledCyclicSweep_seq (hK_sub (hmem 0)) fun k ↦ by
    rw [Function.iterate_succ_apply']; exact hφ_sweep _ (hmem k)).2⟩

/-- **Zangwill global convergence (cluster-point form)** for coupled cyclic coordinate ascent on a
compact subset `K ⊆ admissibleSet P` in a Hausdorff trajectory topology `τ`. -/
theorem coupledAscent_clusterPt_of_isCompact {n : ℕ} {P : FisheryProblem n}
    (τ : TopologicalSpace (ℝ → EuclideanSpace ℝ (Fin n))) (hT2 : @T2Space _ τ)
    {K Ω : Set (ℝ → EuclideanSpace ℝ (Fin n))} (hK_sub : K ⊆ admissibleSet P)
    (hK : @IsCompact _ τ K) (φ : (ℝ → EuclideanSpace ℝ (Fin n)) → (ℝ → EuclideanSpace ℝ (Fin n)))
    (hφ_maps : MapsTo φ K K) (hφ_sweep : ∀ s ∈ K, IsCoupledCyclicSweep P s (φ s))
    (hφ_cont : @ContinuousOn _ _ τ τ φ K)
    (hf_cont : @ContinuousOn _ _ τ inferInstance (stateProfit P) K)
    (hstrict : ∀ s ∈ K, s ∉ Ω → stateProfit P s < stateProfit P (φ s))
    {s₀ z : ℝ → EuclideanSpace ℝ (Fin n)} (hs₀ : s₀ ∈ K) (hz_mem : z ∈ K)
    (hz : @MapClusterPt _ τ _ z atTop (fun k ↦ φ^[k] s₀)) : z ∈ Ω := by
  obtain ⟨hmem, hmono⟩ := coupledAscent_mono_of_maps hK_sub hφ_maps hφ_sweep hs₀
  exact @PaperLib.Optimization.SimplexMixture.zangwill_clusterPt_of_continuousOn
    (ℝ → EuclideanSpace ℝ (Fin n)) τ hT2 K Ω hK φ (stateProfit P) hφ_cont hf_cont hstrict
    (fun k ↦ φ^[k] s₀) (Eventually.of_forall hmem)
    (Eventually.of_forall fun k ↦ Function.iterate_succ_apply' φ k s₀) hmono z hz_mem hz

/-- **Zangwill global convergence (full convergence form)** for coupled cyclic coordinate ascent
when `Ω ∩ K = {sStar}` consists of a unique stationary trajectory `sStar`. -/
theorem coupledAscent_tendsto_of_isCompact {n : ℕ} {P : FisheryProblem n}
    (τ : TopologicalSpace (ℝ → EuclideanSpace ℝ (Fin n))) (hT2 : @T2Space _ τ)
    {K Ω : Set (ℝ → EuclideanSpace ℝ (Fin n))} (hK_sub : K ⊆ admissibleSet P)
    (hK : @IsCompact _ τ K) (φ : (ℝ → EuclideanSpace ℝ (Fin n)) → (ℝ → EuclideanSpace ℝ (Fin n)))
    (hφ_maps : MapsTo φ K K) (hφ_sweep : ∀ s ∈ K, IsCoupledCyclicSweep P s (φ s))
    (hφ_cont : @ContinuousOn _ _ τ τ φ K)
    (hf_cont : @ContinuousOn _ _ τ inferInstance (stateProfit P) K)
    (hstrict : ∀ s ∈ K, s ∉ Ω → stateProfit P s < stateProfit P (φ s))
    {s₀ sStar : ℝ → EuclideanSpace ℝ (Fin n)} (hs₀ : s₀ ∈ K)
    (hunique : ∀ z ∈ K, z ∈ Ω → z = sStar) :
    @Tendsto ℕ (ℝ → EuclideanSpace ℝ (Fin n)) (fun k ↦ φ^[k] s₀) atTop (@nhds _ τ sStar) := by
  obtain ⟨hmem, hmono⟩ := coupledAscent_mono_of_maps hK_sub hφ_maps hφ_sweep hs₀
  exact @PaperLib.Optimization.SimplexMixture.zangwill_tendsto_of_isCompact
    (ℝ → EuclideanSpace ℝ (Fin n)) τ hT2 K Ω hK φ (stateProfit P) hφ_cont hf_cont hstrict
    (fun k ↦ φ^[k] s₀) (Eventually.of_forall hmem)
    (Eventually.of_forall fun k ↦ Function.iterate_succ_apply' φ k s₀) hmono sStar hunique

end CoupledAscentAndZangwill

/-! ### Base-case admissible trajectory witness (Section 4.1, Tables I–II) -/

section BaseCaseAdmissibleWitness

/-- Smooth strictly positive trajectory on `[0, 10]` connecting `x₀ = (150, 250, 150)` to
`x_T = (500, 500, 200)` with sustainable harvest `h_i(t) ∈ [0, 25]` for `baseCaseProblem`. -/
noncomputable def baseCaseTrajectory (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![150 + 36 * t + 19 / 10 * t ^ 2 - 1 / 5 * t ^ 3,
    250 + 30 * t - 1 / 2 * t ^ 2, 150 + 143 / 10 * t - 93 / 100 * t ^ 2]

lemma baseCaseTrajectory_def : baseCaseTrajectory = fun t ↦ (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    ![150 + 36 * t + 19 / 10 * t ^ 2 - 1 / 5 * t ^ 3,
      250 + 30 * t - 1 / 2 * t ^ 2, 150 + 143 / 10 * t - 93 / 100 * t ^ 2] := rfl

private lemma baseCaseTrajectory_bounds {t : ℝ} (ht : t ∈ Icc 0 (10 : ℝ)) :
    baseCaseTrajectory t 0 ∈ Icc 150 500 ∧ baseCaseTrajectory t 1 ∈ Icc 250 500 ∧
    baseCaseTrajectory t 2 ∈ Icc 150 205 := by
  have ht0 := ht.1; have ht10 : 0 ≤ 10 - t := sub_nonneg.mpr ht.2; dsimp [baseCaseTrajectory]
  exact ⟨⟨by linarith [show 0 ≤ t * (16 + 19 / 10 * t + 1 / 5 * (10 - t) * (10 + t)) by positivity],
    by linarith [show 0 ≤ (10 - t) * (14 + (10 - t) * (21 / 10 + 1 / 5 * t)) by positivity]⟩,
    ⟨by linarith [show 0 ≤ t * (25 + 1 / 2 * (10 - t)) by positivity],
     by linarith [show 0 ≤ (10 - t) * (20 + 1 / 2 * (10 - t)) by positivity]⟩,
    ⟨by linarith [show 0 ≤ t * (5 + 93 / 100 * (10 - t)) by positivity],
     by linarith [show 0 ≤ 93 / 100 * (t - 715 / 93) ^ 2 + 11 / 372 by positivity]⟩⟩

/-- Every species stock coordinate of `baseCaseTrajectory` is strictly positive on `[0, 10]`. -/
theorem baseCaseTrajectory_pos :
    ∀ t ∈ Icc 0 baseCaseProblem.horizon, ∀ i : Fin 3, 0 < baseCaseTrajectory t i := by
  intro t ht ⟨i, hi⟩; have hT : baseCaseProblem.horizon = 10 := rfl
  obtain ⟨h0, h1, h2⟩ := baseCaseTrajectory_bounds (hT ▸ ht)
  rcases i with _ | _ | _ | i <;> first | omega | exact lt_of_lt_of_le (by norm_num) h0.1 |
    exact lt_of_lt_of_le (by norm_num) h1.1 | exact lt_of_lt_of_le (by norm_num) h2.1

private lemma tenth_rpow_mem (a b : ℝ) {y₀ y₁ y : ℝ}
    (h : 0 ≤ a ∧ 0 ≤ b ∧ a ^ (10 : ℕ) ≤ y₀ ∧ y₁ ≤ b ^ (10 : ℕ)) (hy : y ∈ Icc y₀ y₁) :
    a ≤ y ^ (1 / 10 : ℝ) ∧ y ^ (1 / 10 : ℝ) ≤ b := by
  have hy_nn : 0 ≤ y := (pow_nonneg h.1 10).trans (h.2.2.1.trans hy.1)
  have h10 : (y ^ (1 / 10 : ℝ)) ^ (10 : ℝ) = y := by rw [← Real.rpow_mul hy_nn]; norm_num
  refine ⟨(Real.rpow_le_rpow_iff h.1 (Real.rpow_nonneg hy_nn _) (by norm_num : (0 : ℝ) < 10)).mp ?_,
    (Real.rpow_le_rpow_iff (Real.rpow_nonneg hy_nn _) h.2.1 (by norm_num : (0 : ℝ) < 10)).mp ?_⟩
  · rw [show (10 : ℝ) = (10 : ℕ) by norm_num, Real.rpow_natCast]
    simpa only [show ((10 : ℕ) : ℝ) = 10 by norm_num, h10] using h.2.2.1.trans hy.1
  · rw [h10, show (10 : ℝ) = (10 : ℕ) by norm_num, Real.rpow_natCast]; exact hy.2.trans h.2.2.2

private lemma rpow_exponents_of_pos {y : ℝ} (hy : 0 < y) :
    y ^ (1.0 : ℝ) = y ∧ y ^ (1.1 : ℝ) = y * y ^ (1 / 10 : ℝ) ∧
    y ^ (1.2 : ℝ) = y * (y ^ (1 / 10 : ℝ)) ^ 2 ∧ y ^ (0.9 : ℝ) = y / y ^ (1 / 10 : ℝ) :=
  ⟨by rw [show (1.0 : ℝ) = 1 by norm_num, Real.rpow_one],
   by rw [show (1.1 : ℝ) = 1 + 1 / 10 by norm_num, Real.rpow_add hy, Real.rpow_one],
   by rw [show (1.2 : ℝ) = 1 + (1 / 10 : ℝ) * (2 : ℕ) by norm_num, Real.rpow_add hy,
        Real.rpow_one, Real.rpow_mul_natCast hy.le],
   by rw [show (0.9 : ℝ) = 1 - 1 / 10 by norm_num, Real.rpow_sub hy, Real.rpow_one]⟩

private lemma hasDerivAt_cubic_poly (a₀ a₁ a₂ a₃ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a₀ + a₁ * s + a₂ * s ^ 2 - a₃ * s ^ 3)
      (a₁ + 2 * a₂ * t - 3 * a₃ * t ^ 2) t := by
  convert (((hasDerivAt_const t a₀).fun_add ((hasDerivAt_id' t).const_mul a₁)).fun_add
    ((hasDerivAt_pow 2 t).const_mul a₂)).fun_sub ((hasDerivAt_pow 3 t).const_mul a₃) using 1; ring

private lemma hasDerivAt_quad_poly (a₀ a₁ a₂ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a₀ + a₁ * s - a₂ * s ^ 2) (a₁ - 2 * a₂ * t) t := by
  convert ((hasDerivAt_const t a₀).fun_add ((hasDerivAt_id' t).const_mul a₁)).fun_sub
    ((hasDerivAt_pow 2 t).const_mul a₂) using 1; ring

private lemma invHarvest_mem (i : Fin 3) {x : EuclideanSpace ℝ (Fin 3)}
    {r_i k_i dx dx' g_lo g_hi B₁ B₂ : ℝ} (hr : baseCaseProblem.bio.r i = r_i)
    (hk : baseCaseProblem.bio.k i = k_i) (hdx : dx = dx')
    (hg_lo : g_lo ≤ speciesCoupling baseCaseProblem.bio x.ofLp i)
    (hg_hi : speciesCoupling baseCaseProblem.bio x.ofLp i ≤ g_hi) (h1 : 0 ≤ B₁) (h2 : 0 ≤ B₂)
    (heq₁ : r_i * x i * (1 - x i / k_i) - g_hi - dx' = B₁)
    (heq₂ : 25 - (r_i * x i * (1 - x i / k_i) - g_lo - dx') = B₂) :
    baseCaseProblem.hMin i ≤ inverseHarvestRate baseCaseProblem.bio x dx i ∧
    inverseHarvestRate baseCaseProblem.bio x dx i ≤ baseCaseProblem.hMax i := by
  have hh : baseCaseProblem.hMin i = 0 ∧ baseCaseProblem.hMax i = 25 := by
    rcases i with ⟨_ | _ | _ | j, hj⟩ <;> first | omega | exact ⟨rfl, rfl⟩
  rw [hh.1, hh.2, inverseHarvestRate_apply, hdx, logisticGrowth_apply, hr, hk]
  exact ⟨by linarith, by linarith⟩

/-- `baseCaseTrajectory` belongs to `admissibleSet baseCaseProblem`. -/
theorem baseCaseTrajectory_mem_admissibleSet :
    baseCaseTrajectory ∈ admissibleSet baseCaseProblem := by
  rw [mem_admissibleSet_iff]; have hT : baseCaseProblem.horizon = 10 := rfl
  have hcd : ContDiff ℝ 1 baseCaseTrajectory := (contDiff_piLp 2).mpr fun ⟨i, hi⟩ ↦ by
    rcases i with _ | _ | _ | i <;> first | omega | (rw [baseCaseTrajectory_def]; dsimp; fun_prop)
  refine ⟨?_, ?_, TauCeti.IsPiecewiseC1On.of_contDiffOn hcd.contDiffOn, ∅, fun t ht ⟨i, hi⟩ ↦ ?_⟩
  · ext ⟨_ | _ | _ | i, hi⟩ <;> first | omega | (dsimp [baseCaseTrajectory]; norm_num; rfl)
  · rw [hT]; ext ⟨_ | _ | _ | i, hi⟩ <;> first | omega | (dsimp [baseCaseTrajectory]; norm_num; rfl)
  · have ht_Icc : t ∈ Icc 0 (10 : ℝ) := ⟨ht.1.1.le, (hT ▸ ht.1.2).le⟩
    let u : ℝ := t / 10; let v : ℝ := 1 - t / 10
    have hu : 0 ≤ u := div_nonneg ht_Icc.1 (by norm_num)
    have hv : 0 ≤ v := by dsimp [v]; linarith [ht_Icc.2]
    let x : Fin 3 → ℝ := (baseCaseTrajectory t).ofLp
    obtain ⟨hb0, hb1, hb2⟩ := baseCaseTrajectory_bounds ht_Icc
    obtain ⟨hq0_lo, hq0_hi⟩ := tenth_rpow_mem (33 / 20) (15 / 8) (by norm_num) hb0
    obtain ⟨hq1_lo, hq1_hi⟩ := tenth_rpow_mem (17 / 10) (15 / 8) (by norm_num) hb1
    obtain ⟨hq2_lo, hq2_hi⟩ := tenth_rpow_mem (33 / 20) (7 / 4) (by norm_num) hb2
    have ⟨⟨hx0_1, hx0_2⟩, ⟨hx1_1, hx1_2⟩, ⟨hx2_1, hx2_2⟩⟩ :
        (150 ≤ x 0 ∧ x 0 ≤ 500) ∧ (250 ≤ x 1 ∧ x 1 ≤ 500) ∧ (150 ≤ x 2 ∧ x 2 ≤ 205) :=
      ⟨hb0, hb1, hb2⟩
    obtain ⟨e0_1, e0_11, e0_12, e0_09⟩ := rpow_exponents_of_pos (show 0 < x 0 by linarith)
    obtain ⟨e1_1, e1_11, -, -⟩ := rpow_exponents_of_pos (show 0 < x 1 by linarith)
    obtain ⟨e2_1, -, e2_12, -⟩ := rpow_exponents_of_pos (show 0 < x 2 by linarith)
    obtain ⟨hc0, hc1, hc2⟩ := speciesCoupling_fin_three baseCaseProblem.bio x
    rw [show baseCaseProblem.bio.γ₂ 0 1 = 1.1 by change (1.1 : ℝ) + 0 = 1.1; norm_num] at hc0
    rw [show baseCaseProblem.bio.γ₂ 1 2 = 1.2 by change (1.1 : ℝ) + 0.1 = 1.2; norm_num] at hc1
    rw [show baseCaseProblem.bio.γ₂ 2 0 = 1.1 by change (1.1 : ℝ) + 0 = 1.1; norm_num,
      show baseCaseProblem.bio.c₃ 2 0 1 = 0 from rfl, zero_mul, zero_mul, zero_mul, add_zero] at hc2
    change speciesCoupling baseCaseProblem.bio x 0 = 2e-4 * x 0 ^ (1.0 : ℝ) * x 1 ^ (1.1 : ℝ) +
      3e-5 * x 0 ^ (1.2 : ℝ) * x 2 ^ (1.0 : ℝ) +
      1e-8 * x 0 ^ (0.9 : ℝ) * x 1 ^ (1.1 : ℝ) * x 2 ^ (1.2 : ℝ) at hc0
    change speciesCoupling baseCaseProblem.bio x 1 = 1e-5 * x 1 ^ (1.0 : ℝ) * x 0 ^ (1.0 : ℝ) +
      2e-5 * x 1 ^ (1.0 : ℝ) * x 2 ^ (1.2 : ℝ) +
      1e-7 * x 1 ^ (1.0 : ℝ) * x 0 ^ (1.0 : ℝ) * x 2 ^ (1.0 : ℝ) at hc1
    change speciesCoupling baseCaseProblem.bio x 2 = 1e-4 * x 2 ^ (1.0 : ℝ) * x 0 ^ (1.1 : ℝ) +
      1e-4 * x 2 ^ (1.0 : ℝ) * x 1 ^ (1.0 : ℝ) at hc2
    simp only [e0_1, e1_11, e0_12, e2_1, e0_09, e2_12, e1_1, e0_11] at hc0 hc1 hc2
    have ⟨hx0_nn, hx1_nn, hx2_nn⟩ : 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 := ⟨by linarith, by linarith,
      by linarith⟩
    have ⟨hq0_pos, hq0_nn, hq1_nn, hq2_nn⟩ : 0 < x 0 ^ (1 / 10 : ℝ) ∧ 0 ≤ x 0 ^ (1 / 10 : ℝ) ∧
      0 ≤ x 1 ^ (1 / 10 : ℝ) ∧ 0 ≤ x 2 ^ (1 / 10 : ℝ) := ⟨by linarith, by linarith, by linarith,
      by linarith⟩
    rcases i with _ | _ | _ | i
    · exact invHarvest_mem 0 (r_i := 0.5) (k_i := 1000) rfl rfl
        (hasDerivAt_cubic_poly 150 36 (19 / 10) (1 / 5) t).deriv
        (g_lo := 2e-4 * x 0 * (x 1 * (17 / 10)) + 3e-5 * (x 0 * (33 / 20) ^ 2) * x 2 + 1 / 8)
        (g_hi := 2e-4 * x 0 * (x 1 * (15 / 8)) + 3e-5 * (x 0 * (15 / 8) ^ 2) * x 2 + 9 / 5)
        (by rw [hc0]
            exact add_le_add (by gcongr) (le_trans (by norm_num : (1 / 8 : ℝ) ≤
              1e-8 * (150 / (15 / 8)) * (250 * (17 / 10)) * (150 * (33 / 20) ^ 2)) (by gcongr)))
        (by rw [hc0]
            exact add_le_add (by gcongr) (le_trans (by gcongr) (by norm_num :
              1e-8 * (500 / (33 / 20)) * (500 * (15 / 8)) * (205 * (7 / 4) ^ 2) ≤ (9 / 5 : ℝ))))
        (by positivity : 0 ≤ 24357 / 2560 * v ^ 6 + 442901 / 5120 * u * v ^ 5 +
          3699707 / 12800 * u ^ 2 * v ^ 4 + 8984603 / 25600 * u ^ 3 * v ^ 3 +
          1611037 / 12800 * u ^ 4 * v ^ 2 + 30347 / 2560 * u ^ 5 * v + 1569 / 320 * u ^ 6)
        (by positivity : 0 ≤ 191403 / 16000 * v ^ 8 + 47811103 / 800000 * u * v ^ 7 +
          154809803 / 2000000 * u ^ 2 * v ^ 6 + 2748209 / 250000 * u ^ 3 * v ^ 5 +
          133758373 / 2000000 * u ^ 4 * v ^ 4 + 1003121259 / 4000000 * u ^ 5 * v ^ 3 +
          480013733 / 2000000 * u ^ 6 * v ^ 2 + 6560729 / 80000 * u ^ 7 * v + 2917 / 400 * u ^ 8)
        (by dsimp [x, u, v, baseCaseTrajectory]; ring)
        (by dsimp [x, u, v, baseCaseTrajectory]; ring)
    · exact invHarvest_mem 1 (r_i := 0.3) (k_i := 700) rfl rfl
        (hasDerivAt_quad_poly 250 30 (1 / 2) t).deriv (g_lo := 29 / 10) (g_hi := 14)
        (by rw [hc1]
            exact le_trans (by norm_num : (29 / 10 : ℝ) ≤ 1e-5 * 250 * 150 +
              2e-5 * 250 * (150 * (33 / 20) ^ 2) + 1e-7 * 250 * 150 * 150) (by gcongr))
        (by rw [hc1]
            exact le_trans (by gcongr) (by norm_num : 1e-5 * 500 * 500 +
              2e-5 * 500 * (205 * (7 / 4) ^ 2) + 1e-7 * 500 * 500 * 205 ≤ (14 : ℝ)))
        (by positivity : 0 ≤ 59 / 14 * v ^ 4 + 368 / 7 * u * v ^ 3 + 627 / 7 * u ^ 2 * v ^ 2 +
          358 / 7 * u ^ 3 * v + 62 / 7 * u ^ 4)
        (by positivity : 0 ≤ 339 / 35 * v ^ 7 + 1123 / 35 * u * v ^ 6 + 1119 / 35 * u ^ 2 * v ^ 5 +
          33 / 7 * u ^ 3 * v ^ 4 + 41 / 14 * u ^ 4 * v ^ 3 + 1563 / 70 * u ^ 5 * v ^ 2 +
          1371 / 70 * u ^ 6 * v + 353 / 70 * u ^ 7)
        (by dsimp [x, u, v, baseCaseTrajectory]; ring)
        (by dsimp [x, u, v, baseCaseTrajectory]; ring)
    · exact invHarvest_mem 2 (r_i := 0.2) (k_i := 600) rfl rfl
        (hasDerivAt_quad_poly 150 (143 / 10) (93 / 100) t).deriv (g_lo := 7)
        (g_hi := 1e-4 * x 2 * (x 0 * (15 / 8)) + 1e-4 * x 2 * x 1)
        (by rw [hc2]
            exact le_trans (by norm_num : (7 : ℝ) ≤
              1e-4 * 150 * (150 * (33 / 20)) + 1e-4 * 150 * 250) (by gcongr))
        (by rw [hc2]; gcongr)
        (by positivity : 0 ≤ 133 / 60 * u ^ 9 + 37 / 160 * v ^ 9 + 4083 / 320 * u * v ^ 8 +
          1536913 / 24000 * u ^ 2 * v ^ 7 + 311059 / 2400 * u ^ 3 * v ^ 6 +
          98851 / 800 * u ^ 4 * v ^ 5 + 228121 / 4800 * u ^ 5 * v ^ 4 +
          1873 / 4800 * u ^ 6 * v ^ 3 + 6799 / 2000 * u ^ 7 * v ^ 2 + 3497 / 480 * u ^ 8 * v)
        (by positivity : 0 ≤ 119 / 5 * v ^ 4 + 623 / 10 * u * v ^ 3 +
          180649 / 3000 * u ^ 2 * v ^ 2 + 298 / 15 * u ^ 3 * v + 31 / 30 * u ^ 4)
        (by dsimp [x, u, v, baseCaseTrajectory]; ring)
        (by dsimp [x, u, v, baseCaseTrajectory]; ring)
    · omega

/-- `baseCaseTrajectory` induces a genuine `IsAdmissibleFisheryProcess` for `baseCaseProblem` with
matching discounted total profit. -/
theorem exists_admissibleFisheryProcess_baseCaseProblem :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin 3),
      IsAdmissibleFisheryProcess baseCaseProblem baseCaseTrajectory u ∧
      stateProfit baseCaseProblem baseCaseTrajectory = fisheryProfit baseCaseProblem.econ
        baseCaseProblem.δ baseCaseProblem.horizon baseCaseTrajectory u :=
  baseCaseProblem_isWellPosed.exists_admissibleProcess
    baseCaseTrajectory_mem_admissibleSet baseCaseTrajectory_pos

/-- Every coordinate slice `coupledCoordSlice baseCaseProblem baseCaseTrajectory i` is nonempty. -/
theorem coupledCoordSlice_baseCase_nonempty (i : Fin 3) :
    (coupledCoordSlice baseCaseProblem baseCaseTrajectory i).Nonempty :=
  ⟨_, self_mem_coupledCoordSlice baseCaseTrajectory_mem_admissibleSet i⟩

end BaseCaseAdmissibleWitness

end Papers.arxiv_2501_09452
