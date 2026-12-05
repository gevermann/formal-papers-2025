module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhang Xu, Wei Zhao, "Privacy-Constrained
   Signals", arXiv:2511.21196 (v1), https://arxiv.org/abs/2511.21196. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2511.21196/README.md.
-/

public import Papers.arxiv_2511_21196.PosteriorMeanSelector
public import PaperLib.Probability.ConvexOrder.MartingaleStrassen

import TauCeti.MeasureTheory.Integral.Bind

/-!
# Proposition 3 Frontier Distribution Attainment & Equivalence (`arXiv:2511.21196v1`)

This module completes the formalization of Proposition 3 (`\label{prp:expectation}`, `pcs.tex`,
lines 521–524, proved in Appendix A.2, lines 771–796) of Zhang Xu and Wei Zhao,
*Privacy-Constrained Signals* (`arXiv:2511.21196v1`):

- **Constructive Strassen martingale contraction & frontier attainment**: given a frontier belief
  distribution `γ ∈ frontier (posteriorMeanPermissibleSet f hf hbdd κ_bar)` whose induced
  posterior-mean distribution `κ_γ = posteriorMeanDist f hf hbdd γ` satisfies `κ_γ ≤_{cx} κ_bar`,
  Strassen's 1D martingale coupling theorem
  (`ProbabilityTheory.exists_isMartingaleCouplingMeasure_of_convexOrder_real`) yields a Markov
  martingale kernel `Q : Kernel ℝ ℝ` transporting `κ_γ` to `κ_bar`. Under the nondegenerate
  Strassen locus hypothesis (that `Q` does not concentrate its non-Dirac transitions exclusively on
  single-level Dirac beliefs of `γ`), clamping the two-sided conditional barycenters of `Q y`
  onto `[min (f (Θ_1 ν)) (f (Θ_2 ν)), max (f (Θ_1 ν)) (f (Θ_2 ν))]` produces a mean-preserving
  dilation `γ' ∈ posteriorMeanPermissibleSet f hf hbdd κ_bar` strictly dominating `γ`, proving
  `posteriorMeanDist_eq_of_mem_frontier_of_nondegenerate_strassen_locus` (`κ_γ = κ_bar`).
- **Full characterization
  (`mem_frontier_posteriorMeanPermissibleSet_iff_of_nondegenerate_strassen_locus`)**:
  combines sufficiency (`mem_frontier_posteriorMeanPermissibleSet`), unconditional two-point
  necessity (`ae_isTwoPointStatisticBelief_of_mem_frontier_posteriorMeanPermissibleSet`), and
  Strassen frontier attainment
  (`posteriorMeanDist_eq_of_mem_frontier_of_nondegenerate_strassen_locus`).

## Main declarations

* `Papers.«arxiv-2511.21196».posteriorMeanDist_eq_of_mem_frontier_of_nondegenerate_strassen_locus`:
  frontier distribution attainment `posteriorMeanDist f hf hbdd γ = κ_bar` under the
  nondegenerate Strassen locus condition.
* `mem_frontier_posteriorMeanPermissibleSet_iff_of_nondegenerate_strassen_locus`:
  complete characterization of `frontier (posteriorMeanPermissibleSet f hf hbdd κ_bar)`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2511_21196

section Proposition3Attainment

private lemma measurable_kernel_set_toReal (Q : Kernel ℝ ℝ) [IsMarkovKernel Q]
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    Measurable fun y : ℝ ↦ (Q y {z | (y, z) ∈ S}).toReal := by
  have h_eq : (fun y : ℝ ↦ (Q y {z | (y, z) ∈ S}).toReal) =
      fun y : ℝ ↦ ∫ z, S.indicator (1 : ℝ × ℝ → ℝ) (y, z) ∂(Q y) := by
    ext y
    have hSy : MeasurableSet {z | (y, z) ∈ S} :=
      hS.preimage (measurable_const.prodMk measurable_id)
    have hind : (fun z ↦ S.indicator (1 : ℝ × ℝ → ℝ) (y, z)) =
        {z | (y, z) ∈ S}.indicator (1 : ℝ → ℝ) := by
      ext z
      by_cases hz : (y, z) ∈ S <;> simp [hz]
    rw [hind, integral_indicator_one hSy, Measure.real]
  rw [h_eq]
  have h_ind_uncurry : Measurable
      (Function.uncurry fun (y : ℝ) (z : ℝ) ↦ S.indicator (1 : ℝ × ℝ → ℝ) (y, z)) :=
    measurable_const.indicator hS
  exact h_ind_uncurry.stronglyMeasurable.integral_kernel_prod_right.measurable

private lemma measurableSet_eq_fun_real {X : Type*} [MeasurableSpace X]
    {g₁ g₂ : X → ℝ} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) :
    MeasurableSet {x : X | g₁ x = g₂ x} :=
  measurableSet_eq_fun hg₁ hg₂

/-- **Proposition 3 (`\label{prp:expectation}`, Frontier distribution attainment)**:
Let `Θ` be a standard Borel state space and `f : Θ → ℝ` a bounded measurable statistic. If
`γ ∈ frontier (posteriorMeanPermissibleSet f hf hbdd κ_bar)` satisfies the nondegenerate Strassen
locus condition—for every Markov martingale kernel `Q : Kernel ℝ ℝ` transporting
`κ_γ = posteriorMeanDist f hf hbdd γ` to `κ_bar`, whenever `κ_γ ≠ κ_bar`, `Q` does not
concentrate its non-Dirac transitions exclusively on single-level Dirac beliefs of `γ`—then
`posteriorMeanDist f hf hbdd γ = κ_bar` (`pcs.tex`, lines 521–524, Appendix A.2, lines 788–796). -/
theorem posteriorMeanDist_eq_of_mem_frontier_of_nondegenerate_strassen_locus
    {Θ : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ]
    {f : Θ → ℝ} (hf : Measurable f) (hbdd : ∃ C : ℝ, ∀ θ, |f θ| ≤ C)
    {κ_bar : ProbabilityMeasure ℝ}
    {γ : ProbabilityMeasure (ProbabilityMeasure Θ)}
    (hγ_front : γ ∈ frontier (posteriorMeanPermissibleSet f hf hbdd κ_bar))
    (h_nondeg : ∀ (Q : Kernel ℝ ℝ) [IsMarkovKernel Q],
      (κ_bar : Measure ℝ) = Q ∘ₘ (posteriorMeanDist f hf hbdd γ : Measure ℝ) →
      (∀ᵐ y ∂(posteriorMeanDist f hf hbdd γ : Measure ℝ), ∫ z, z ∂(Q y) = y) →
      posteriorMeanDist f hf hbdd γ ≠ κ_bar →
      ¬ ∀ᵐ y ∂(posteriorMeanDist f hf hbdd γ : Measure ℝ),
        Q y ≠ Measure.dirac y →
        ∀ᵐ ν ∂(γ : Measure (ProbabilityMeasure Θ)),
          posteriorMean f ν = y → ∃ θ₀ : Θ, (ν : Measure Θ) = Measure.dirac θ₀) :
    posteriorMeanDist f hf hbdd γ = κ_bar := by
  by_contra hne
  have hΘ : Nonempty Θ := by
    have : Nonempty (ProbabilityMeasure Θ) :=
      Measure.nonempty_of_neZero (γ : Measure (ProbabilityMeasure Θ))
    let ν₀ : ProbabilityMeasure Θ := Classical.arbitrary (ProbabilityMeasure Θ)
    exact Measure.nonempty_of_neZero (ν₀ : Measure Θ)
  obtain ⟨C, hC⟩ := hbdd
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC hΘ.some)
  have hcx : ConvexOrder (posteriorMeanDist f hf ⟨C, hC⟩ γ : Measure ℝ) (κ_bar : Measure ℝ) :=
    hγ_front.1
  obtain ⟨π, hπ_mart⟩ := exists_isMartingaleCouplingMeasure_of_convexOrder_real hcx
  have : IsProbabilityMeasure π := hπ_mart.isCoupling.isProbabilityMeasure
  obtain ⟨hπ, _, hκ_bar_int, hQ_mart⟩ := isMartingaleCouplingMeasure_iff_condKernel.mp hπ_mart
  have : IsProbabilityMeasure π.fst := by rw [hπ.fst_eq]; infer_instance
  let Q : Kernel ℝ ℝ := π.condKernel
  have hQ_comp : (κ_bar : Measure ℝ) = Q ∘ₘ (posteriorMeanDist f hf ⟨C, hC⟩ γ : Measure ℝ) :=
    hπ.condKernel_comp.symm
  have h_not_ae := h_nondeg Q hQ_comp hQ_mart hne
  have hae_two := ae_isTwoPointStatisticBelief_of_mem_frontier_posteriorMeanPermissibleSet
    hf ⟨C, hC⟩ hγ_front
  have h_null_eq_val := null_equal_values_of_frontier hΘ hf ⟨C, hC⟩ hγ_front
  let y_fn : ProbabilityMeasure Θ → ℝ := posteriorMean f
  let a_fn : ProbabilityMeasure Θ → ℝ := fun ν ↦ f (orderedLowTheta hΘ f ν)
  let b_fn : ProbabilityMeasure Θ → ℝ := fun ν ↦ f (orderedHighTheta hΘ f ν)
  let pL_fn : ProbabilityMeasure Θ → ℝ := fun ν ↦ (Q (y_fn ν) (Set.Iic (y_fn ν))).toReal
  let pR_fn : ProbabilityMeasure Θ → ℝ := fun ν ↦ (Q (y_fn ν) (Set.Ioi (y_fn ν))).toReal
  let mL_fn : ProbabilityMeasure Θ → ℝ := fun ν ↦ y_fn ν - negExcessMeas Q (y_fn ν) / pL_fn ν
  let mR_fn : ProbabilityMeasure Θ → ℝ := fun ν ↦ y_fn ν + posExcessMeas Q (y_fn ν) / pR_fn ν
  have hy_meas : Measurable y_fn := measurable_posteriorMean f hf ⟨C, hC⟩
  have ha_meas : Measurable a_fn := hf.comp (measurable_orderedLowTheta hΘ hf)
  have hb_meas : Measurable b_fn := hf.comp (measurable_orderedHighTheta hΘ hf)
  have hpL_meas : Measurable pL_fn := by
    have hSL : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
      measurableSet_le measurable_snd measurable_fst
    exact (measurable_kernel_set_toReal Q hSL).comp hy_meas
  have hpR_meas : Measurable pR_fn := by
    have hSR : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
      measurableSet_lt measurable_fst measurable_snd
    exact (measurable_kernel_set_toReal Q hSR).comp hy_meas
  have hmL_meas : Measurable mL_fn :=
    hy_meas.sub (((measurable_negExcessMeas Q).comp hy_meas).div hpL_meas)
  have hmR_meas : Measurable mR_fn :=
    hy_meas.add (((measurable_posExcessMeas Q).comp hy_meas).div hpR_meas)
  let G : Set (ProbabilityMeasure Θ) :=
    {ν | a_fn ν < y_fn ν ∧ y_fn ν < b_fn ν ∧ 0 < pL_fn ν ∧ 0 < pR_fn ν ∧
      0 < posExcessMeas Q (y_fn ν) ∧ negExcessMeas Q (y_fn ν) = posExcessMeas Q (y_fn ν)}
  have hG_meas : MeasurableSet G := by
    simp only [G, Set.ofPred_and]
    exact (measurableSet_lt ha_meas hy_meas).inter
      ((measurableSet_lt hy_meas hb_meas).inter
        (((measurableSet_Ioi (a := (0 : ℝ))).preimage hpL_meas).inter
          (((measurableSet_Ioi (a := (0 : ℝ))).preimage hpR_meas).inter
            (((measurableSet_Ioi (a := (0 : ℝ))).preimage
              ((measurable_posExcessMeas Q).comp hy_meas)).inter
              (measurableSet_eq_fun_real ((measurable_negExcessMeas Q).comp hy_meas)
                ((measurable_posExcessMeas Q).comp hy_meas))))))
  have hQ_int_ae : ∀ᵐ y ∂(posteriorMeanDist f hf ⟨C, hC⟩ γ : Measure ℝ),
      Integrable (id : ℝ → ℝ) (Q y) := by
    have h_int_bind : Integrable (id : ℝ → ℝ)
        (Q ∘ₘ (posteriorMeanDist f hf ⟨C, hC⟩ γ : Measure ℝ)) := by
      rw [← hQ_comp]; exact hκ_bar_int
    exact ((Measure.integrable_bind_iff Q.measurable
      h_int_bind.aestronglyMeasurable).mp h_int_bind).1
  have h_bad_y_null : (posteriorMeanDist f hf ⟨C, hC⟩ γ : Measure ℝ)
      {y | ¬(Integrable (id : ℝ → ℝ) (Q y) ∧ ∫ z, z ∂(Q y) = y)} = 0 := by
    rw [ae_iff] at hQ_int_ae hQ_mart
    have hsub : {y | ¬(Integrable (id : ℝ → ℝ) (Q y) ∧ ∫ z, z ∂(Q y) = y)} ⊆
        {y | ¬Integrable (id : ℝ → ℝ) (Q y)} ∪ {y | ¬∫ z, z ∂(Q y) = y} := by
      intro y hy
      simp only [Set.mem_ofPred_eq, not_and_or] at hy
      exact hy
    exact measure_mono_null hsub (measure_union_null hQ_int_ae hQ_mart)
  let S_bad := toMeasurable (posteriorMeanDist f hf ⟨C, hC⟩ γ : Measure ℝ)
    {y | ¬(Integrable (id : ℝ → ℝ) (Q y) ∧ ∫ z, z ∂(Q y) = y)}
  have h_pull_bad : (γ : Measure (ProbabilityMeasure Θ)) (y_fn ⁻¹' S_bad) = 0 := by
    rw [← posteriorMeanDist_apply f hf ⟨C, hC⟩ γ (measurableSet_toMeasurable _ _)]
    exact (measure_toMeasurable _).trans h_bad_y_null
  have hQ_good_ν : ∀ᵐ ν ∂(γ : Measure (ProbabilityMeasure Θ)),
      Integrable (id : ℝ → ℝ) (Q (y_fn ν)) ∧ ∫ z, z ∂(Q (y_fn ν)) = y_fn ν := by
    rw [ae_iff]
    have hsub : {ν | ¬(Integrable (id : ℝ → ℝ) (Q (y_fn ν)) ∧
        ∫ z, z ∂(Q (y_fn ν)) = y_fn ν)} ⊆ y_fn ⁻¹' S_bad :=
      fun ν hν ↦ subset_toMeasurable _ _ hν
    exact measure_mono_null hsub h_pull_bad
  have hG_pos : (γ : Measure (ProbabilityMeasure Θ)) G ≠ 0 := by
    intro hG0
    refine h_not_ae ?_
    have h_not_eq_ae : ∀ᵐ ν : ProbabilityMeasure Θ ∂(γ : Measure (ProbabilityMeasure Θ)),
        ¬((∀ θ₀ : Θ, (ν : Measure Θ) ≠ Measure.dirac θ₀) ∧
          f (orderedLowTheta hΘ f ν) = f (orderedHighTheta hΘ f ν)) := by
      rw [ae_iff]; simpa using h_null_eq_val
    have h_notG_ae : ∀ᵐ ν ∂(γ : Measure (ProbabilityMeasure Θ)), ν ∉ G := by
      rw [ae_iff]; simpa using hG0
    filter_upwards [hQ_int_ae, hQ_mart] with y _ _ hy_ne
    filter_upwards [hae_two, h_not_eq_ae, h_notG_ae, hQ_good_ν]
      with ν htwo h_ne_val h_notG ⟨hint_Q, hmart_Q⟩ hy_eq
    by_contra h_not_dir
    push Not at h_not_dir
    have hne_ab : a_fn ν ≠ b_fn ν := fun heq ↦ h_ne_val ⟨h_not_dir, heq⟩
    obtain ⟨hay, hyb⟩ := (orderedTwoPoint_spec hΘ hf ⟨C, hC⟩ htwo).2.2 h_not_dir hne_ab
    obtain ⟨heq_ex, hpos_ex_iff, hpos_LR⟩ := excess_props_of_martingale hint_Q hmart_Q
    have hpos_ex : 0 < ∫ z, max (z - y_fn ν) 0 ∂(Q (y_fn ν)) :=
      hpos_ex_iff.mpr (by dsimp only [y_fn]; rw [hy_eq]; exact hy_ne)
    obtain ⟨hposL, hposR⟩ := hpos_LR hpos_ex
    refine h_notG ⟨hay, hyb, ENNReal.toReal_pos hposL.ne' (measure_ne_top _ _),
      ENNReal.toReal_pos hposR.ne' (measure_ne_top _ _), ?_, ?_⟩
    · rw [posExcessMeas_eq Q hint_Q]; exact hpos_ex
    · rw [negExcessMeas_eq Q hint_Q, posExcessMeas_eq Q hint_Q, heq_ex]
  let α_fn : ProbabilityMeasure Θ → ℝ := fun ν ↦
    min 1 (min ((y_fn ν - a_fn ν) / (y_fn ν - mL_fn ν))
      ((b_fn ν - y_fn ν) / (mR_fn ν - y_fn ν)))
  let zL_fn : ProbabilityMeasure Θ → ℝ := fun ν ↦ y_fn ν - α_fn ν * (y_fn ν - mL_fn ν)
  let zR_fn : ProbabilityMeasure Θ → ℝ := fun ν ↦ y_fn ν + α_fn ν * (mR_fn ν - y_fn ν)
  let wL_fn : ProbabilityMeasure Θ → ℝ := fun ν ↦ (b_fn ν - zL_fn ν) / (b_fn ν - a_fn ν)
  let wR_fn : ProbabilityMeasure Θ → ℝ := fun ν ↦ (b_fn ν - zR_fn ν) / (b_fn ν - a_fn ν)
  let νL_fn : ProbabilityMeasure Θ → ProbabilityMeasure Θ := fun ν ↦
    twoPointBlend (wL_fn ν) (orderedLowTheta hΘ f ν) (orderedHighTheta hΘ f ν)
  let νR_fn : ProbabilityMeasure Θ → ProbabilityMeasure Θ := fun ν ↦
    twoPointBlend (wR_fn ν) (orderedLowTheta hΘ f ν) (orderedHighTheta hΘ f ν)
  have hα_meas : Measurable α_fn :=
    measurable_const.min (((hy_meas.sub ha_meas).div (hy_meas.sub hmL_meas)).min
      ((hb_meas.sub hy_meas).div (hmR_meas.sub hy_meas)))
  have hzL_meas : Measurable zL_fn := hy_meas.sub (hα_meas.mul (hy_meas.sub hmL_meas))
  have hzR_meas : Measurable zR_fn := hy_meas.add (hα_meas.mul (hmR_meas.sub hy_meas))
  have hwL_meas : Measurable wL_fn := (hb_meas.sub hzL_meas).div (hb_meas.sub ha_meas)
  have hwR_meas : Measurable wR_fn := (hb_meas.sub hzR_meas).div (hb_meas.sub ha_meas)
  have hνL_meas : Measurable νL_fn :=
    measurable_twoPointBlend hwL_meas (measurable_orderedLowTheta hΘ hf)
      (measurable_orderedHighTheta hΘ hf)
  have hνR_meas : Measurable νR_fn :=
    measurable_twoPointBlend hwR_meas (measurable_orderedLowTheta hΘ hf)
      (measurable_orderedHighTheta hΘ hf)
  have hpLR_sum : ∀ ν, pL_fn ν + pR_fn ν = 1 := fun ν ↦ by
    have hcomp : Set.Ioi (y_fn ν) = (Set.Iic (y_fn ν))ᶜ := by ext z; simp
    dsimp only [pL_fn, pR_fn]
    rw [hcomp, ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measure_add_measure_compl measurableSet_Iic, measure_univ, ENNReal.toReal_one]
  have hpL_nn : ∀ ν, 0 ≤ pL_fn ν := fun _ ↦ ENNReal.toReal_nonneg
  have hpR_nn : ∀ ν, 0 ≤ pR_fn ν := fun _ ↦ ENNReal.toReal_nonneg
  have hG_geom : ∀ ν ∈ G,
      0 < α_fn ν ∧ α_fn ν ≤ 1 ∧
      a_fn ν ≤ zL_fn ν ∧ zL_fn ν < y_fn ν ∧ y_fn ν < zR_fn ν ∧ zR_fn ν ≤ b_fn ν ∧
      pL_fn ν * zL_fn ν + pR_fn ν * zR_fn ν = y_fn ν ∧
      0 ≤ wL_fn ν ∧ wL_fn ν ≤ 1 ∧ 0 ≤ wR_fn ν ∧ wR_fn ν ≤ 1 ∧
      posteriorMean f (νL_fn ν) = zL_fn ν ∧ posteriorMean f (νR_fn ν) = zR_fn ν := by
    intro ν hν
    obtain ⟨hay, hyb, hpL0, hpR0, he0, he_eq⟩ := hν
    have h_stepL : y_fn ν - mL_fn ν = posExcessMeas Q (y_fn ν) / pL_fn ν := by
      dsimp only [mL_fn]; rw [he_eq]; ring
    have h_stepR : mR_fn ν - y_fn ν = posExcessMeas Q (y_fn ν) / pR_fn ν := by
      dsimp only [mR_fn]; ring
    have hsL0 : 0 < y_fn ν - mL_fn ν := by rw [h_stepL]; exact div_pos he0 hpL0
    have hsR0 : 0 < mR_fn ν - y_fn ν := by rw [h_stepR]; exact div_pos he0 hpR0
    have hα0 : 0 < α_fn ν :=
      lt_min zero_lt_one (lt_min (div_pos (sub_pos.mpr hay) hsL0) (div_pos (sub_pos.mpr hyb) hsR0))
    have hα1 : α_fn ν ≤ 1 := min_le_left _ _
    have hαL : α_fn ν ≤ (y_fn ν - a_fn ν) / (y_fn ν - mL_fn ν) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hαR : α_fn ν ≤ (b_fn ν - y_fn ν) / (mR_fn ν - y_fn ν) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hazL : a_fn ν ≤ zL_fn ν := by
      have hmul := (le_div_iff₀ hsL0).mp hαL
      dsimp only [zL_fn]; linarith
    have hzLy : zL_fn ν < y_fn ν := by dsimp only [zL_fn]; nlinarith
    have hyzR : y_fn ν < zR_fn ν := by dsimp only [zR_fn]; nlinarith
    have hzRb : zR_fn ν ≤ b_fn ν := by
      have hmul := (le_div_iff₀ hsR0).mp hαR
      dsimp only [zR_fn]; linarith
    have hbary_z : pL_fn ν * zL_fn ν + pR_fn ν * zR_fn ν = y_fn ν := by
      have hpL_s : pL_fn ν * (y_fn ν - mL_fn ν) = posExcessMeas Q (y_fn ν) := by
        rw [h_stepL, mul_div_cancel₀ _ hpL0.ne']
      have hpR_s : pR_fn ν * (mR_fn ν - y_fn ν) = posExcessMeas Q (y_fn ν) := by
        rw [h_stepR, mul_div_cancel₀ _ hpR0.ne']
      have hsum := hpLR_sum ν
      dsimp only [zL_fn, zR_fn]
      calc pL_fn ν * (y_fn ν - α_fn ν * (y_fn ν - mL_fn ν)) +
              pR_fn ν * (y_fn ν + α_fn ν * (mR_fn ν - y_fn ν))
          = (pL_fn ν + pR_fn ν) * y_fn ν -
              α_fn ν * (pL_fn ν * (y_fn ν - mL_fn ν) - pR_fn ν * (mR_fn ν - y_fn ν)) := by ring
        _ = y_fn ν := by rw [hsum, hpL_s, hpR_s]; ring
    have hba0 : 0 < b_fn ν - a_fn ν := sub_pos.mpr (hay.trans hyb)
    have hwL0 : 0 ≤ wL_fn ν :=
      div_nonneg (sub_nonneg.mpr (hzLy.le.trans (hyzR.le.trans hzRb))) hba0.le
    have hwL1 : wL_fn ν ≤ 1 := (div_le_one hba0).mpr (sub_le_sub_left hazL _)
    have hwR0 : 0 ≤ wR_fn ν := div_nonneg (sub_nonneg.mpr hzRb) hba0.le
    have hwR1 : wR_fn ν ≤ 1 :=
      (div_le_one hba0).mpr (sub_le_sub_left (hazL.trans (hzLy.le.trans hyzR.le)) _)
    have hmL_blend : posteriorMean f (νL_fn ν) = zL_fn ν := by
      rw [posteriorMean_twoPointBlend hf ⟨C, hC⟩ hwL0 hwL1]
      change wL_fn ν * a_fn ν + (1 - wL_fn ν) * b_fn ν = zL_fn ν
      dsimp only [wL_fn]
      field_simp [hba0.ne']
      ring
    have hmR_blend : posteriorMean f (νR_fn ν) = zR_fn ν := by
      rw [posteriorMean_twoPointBlend hf ⟨C, hC⟩ hwR0 hwR1]
      change wR_fn ν * a_fn ν + (1 - wR_fn ν) * b_fn ν = zR_fn ν
      dsimp only [wR_fn]
      field_simp [hba0.ne']
      ring
    exact ⟨hα0, hα1, hazL, hzLy, hyzR, hzRb, hbary_z, hwL0, hwL1, hwR0, hwR1, hmL_blend, hmR_blend⟩
  let K_fun : ProbabilityMeasure Θ → Measure (ProbabilityMeasure Θ) := fun ν ↦
    if ν ∈ G then
      ENNReal.ofReal (pL_fn ν) • Measure.dirac (νL_fn ν) +
        ENNReal.ofReal (pR_fn ν) • Measure.dirac (νR_fn ν)
    else Measure.dirac ν
  have hK_prob : ∀ ν, IsProbabilityMeasure (K_fun ν) := fun ν ↦ by
    dsimp only [K_fun]
    split_ifs
    · refine ⟨?_⟩
      rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ, smul_eq_mul, smul_eq_mul,
        mul_one, mul_one, ← ENNReal.ofReal_add (hpL_nn ν) (hpR_nn ν), hpLR_sum ν,
        ENNReal.ofReal_one]
    · infer_instance
  have hK_branch_meas : Measurable fun ν : ProbabilityMeasure Θ ↦
      ENNReal.ofReal (pL_fn ν) • Measure.dirac (νL_fn ν) +
        ENNReal.ofReal (pR_fn ν) • Measure.dirac (νR_fn ν) := by
    refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
    have heq : (fun ν : ProbabilityMeasure Θ ↦
        (ENNReal.ofReal (pL_fn ν) • Measure.dirac (νL_fn ν) +
          ENNReal.ofReal (pR_fn ν) • Measure.dirac (νR_fn ν)) E) =
        fun ν ↦ ENNReal.ofReal (pL_fn ν) * Measure.dirac (νL_fn ν) E +
          ENNReal.ofReal (pR_fn ν) * Measure.dirac (νR_fn ν) E := by
      ext ν; simp [add_apply, smul_apply, smul_eq_mul]
    rw [heq]
    exact ((ENNReal.measurable_ofReal.comp hpL_meas).mul
        ((Measure.measurable_coe hE).comp (Measure.measurable_dirac.comp hνL_meas))).add
      ((ENNReal.measurable_ofReal.comp hpR_meas).mul
        ((Measure.measurable_coe hE).comp (Measure.measurable_dirac.comp hνR_meas)))
  let K : Kernel (ProbabilityMeasure Θ) (ProbabilityMeasure Θ) :=
    { toFun := K_fun
      measurable' := Measurable.ite hG_meas hK_branch_meas Measure.measurable_dirac }
  have : IsMarkovKernel K := ⟨hK_prob⟩
  let γ' : ProbabilityMeasure (ProbabilityMeasure Θ) :=
    (K ∘ₘ (γ : Measure (ProbabilityMeasure Θ))).toProbabilityMeasure
  have hγ'_coe : (γ' : Measure (ProbabilityMeasure Θ)) =
      K ∘ₘ (γ : Measure (ProbabilityMeasure Θ)) :=
    Measure.coe_toProbabilityMeasure _
  have hK_bary : ∀ᵐ ν ∂(γ : Measure (ProbabilityMeasure Θ)),
      TauCeti.Probability.samplingKernel Θ ∘ₘ K ν = (ν : Measure Θ) := by
    filter_upwards [hae_two] with ν htwo
    dsimp only [K, Kernel.coe_mk, K_fun]
    split_ifs with hν
    · obtain ⟨_, _, hazL, hzLy, hyzR, hzRb, hbary_z, hwL0, hwL1, hwR0, hwR1, _, _⟩ := hG_geom ν hν
      have hba0 : 0 < b_fn ν - a_fn ν := by linarith
      obtain ⟨w, hw, hrepr⟩ := (orderedTwoPoint_spec hΘ hf ⟨C, hC⟩ htwo).2.1
      have hy_w : y_fn ν = w * a_fn ν + (1 - w) * b_fn ν := by
        change ∫ θ, f θ ∂(ν : Measure Θ) = _
        have h_int_d : ∀ θ : Θ, Integrable f (Measure.dirac θ) := fun θ ↦
          Integrable.of_bound hf.aestronglyMeasurable C
            (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hC x)
        rw [hrepr, integral_add_measure ((h_int_d _).smul_measure ENNReal.ofReal_ne_top)
            ((h_int_d _).smul_measure ENNReal.ofReal_ne_top),
          integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
          ENNReal.toReal_ofReal hw.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hw.2),
          smul_eq_mul, smul_eq_mul]
      have hw_comb : pL_fn ν * wL_fn ν + pR_fn ν * wR_fn ν = w := by
        apply mul_right_cancel₀ hba0.ne'
        have h1 : (pL_fn ν * wL_fn ν + pR_fn ν * wR_fn ν) * (b_fn ν - a_fn ν) =
            b_fn ν - y_fn ν := by
          dsimp only [wL_fn, wR_fn]
          have hsum := hpLR_sum ν
          calc (pL_fn ν * ((b_fn ν - zL_fn ν) / (b_fn ν - a_fn ν)) +
                  pR_fn ν * ((b_fn ν - zR_fn ν) / (b_fn ν - a_fn ν))) * (b_fn ν - a_fn ν)
              = (pL_fn ν + pR_fn ν) * b_fn ν - (pL_fn ν * zL_fn ν + pR_fn ν * zR_fn ν) := by
                  field_simp [hba0.ne']; ring
            _ = b_fn ν - y_fn ν := by rw [hsum, hbary_z, one_mul]
        rw [h1, hy_w]; ring
      have hw1_comb : pL_fn ν * (1 - wL_fn ν) + pR_fn ν * (1 - wR_fn ν) = 1 - w := by
        linarith [hpLR_sum ν]
      have hwLc : max (0 : ℝ) (min 1 (wL_fn ν)) = wL_fn ν := by
        rw [min_eq_right hwL1, max_eq_right hwL0]
      have hwRc : max (0 : ℝ) (min 1 (wR_fn ν)) = wR_fn ν := by
        rw [min_eq_right hwR1, max_eq_right hwR0]
      ext E hE
      rw [Measure.bind_apply hE (TauCeti.Probability.samplingKernel Θ).aemeasurable,
        lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
        lintegral_dirac' _ ((TauCeti.Probability.samplingKernel Θ).measurable_coe hE),
        lintegral_dirac' _ ((TauCeti.Probability.samplingKernel Θ).measurable_coe hE),
        TauCeti.Probability.samplingKernel_apply, TauCeti.Probability.samplingKernel_apply,
        hrepr]
      dsimp only [νL_fn, νR_fn]
      rw [twoPointBlend_coe, twoPointBlend_coe, hwLc, hwRc]
      simp only [add_apply, smul_apply, smul_eq_mul]
      have hterm1 : ENNReal.ofReal (pL_fn ν) *
            (ENNReal.ofReal (wL_fn ν) * Measure.dirac (orderedLowTheta hΘ f ν) E) +
          ENNReal.ofReal (pR_fn ν) *
            (ENNReal.ofReal (wR_fn ν) * Measure.dirac (orderedLowTheta hΘ f ν) E) =
          ENNReal.ofReal w * Measure.dirac (orderedLowTheta hΘ f ν) E := by
        rw [← mul_assoc, ← mul_assoc, ← add_mul,
          ← ENNReal.ofReal_mul (hpL_nn ν), ← ENNReal.ofReal_mul (hpR_nn ν),
          ← ENNReal.ofReal_add (mul_nonneg (hpL_nn ν) hwL0) (mul_nonneg (hpR_nn ν) hwR0),
          hw_comb]
      have hterm2 : ENNReal.ofReal (pL_fn ν) *
            (ENNReal.ofReal (1 - wL_fn ν) * Measure.dirac (orderedHighTheta hΘ f ν) E) +
          ENNReal.ofReal (pR_fn ν) *
            (ENNReal.ofReal (1 - wR_fn ν) * Measure.dirac (orderedHighTheta hΘ f ν) E) =
          ENNReal.ofReal (1 - w) * Measure.dirac (orderedHighTheta hΘ f ν) E := by
        rw [← mul_assoc, ← mul_assoc, ← add_mul,
          ← ENNReal.ofReal_mul (hpL_nn ν), ← ENNReal.ofReal_mul (hpR_nn ν),
          ← ENNReal.ofReal_add (mul_nonneg (hpL_nn ν) (sub_nonneg.mpr hwL1))
            (mul_nonneg (hpR_nn ν) (sub_nonneg.mpr hwR1)),
          hw1_comb]
      calc ENNReal.ofReal (pL_fn ν) *
              (ENNReal.ofReal (wL_fn ν) * Measure.dirac (orderedLowTheta hΘ f ν) E +
                ENNReal.ofReal (1 - wL_fn ν) * Measure.dirac (orderedHighTheta hΘ f ν) E) +
            ENNReal.ofReal (pR_fn ν) *
              (ENNReal.ofReal (wR_fn ν) * Measure.dirac (orderedLowTheta hΘ f ν) E +
                ENNReal.ofReal (1 - wR_fn ν) * Measure.dirac (orderedHighTheta hΘ f ν) E)
          = (ENNReal.ofReal (pL_fn ν) *
                (ENNReal.ofReal (wL_fn ν) * Measure.dirac (orderedLowTheta hΘ f ν) E) +
              ENNReal.ofReal (pR_fn ν) *
                (ENNReal.ofReal (wR_fn ν) * Measure.dirac (orderedLowTheta hΘ f ν) E)) +
            (ENNReal.ofReal (pL_fn ν) *
                (ENNReal.ofReal (1 - wL_fn ν) * Measure.dirac (orderedHighTheta hΘ f ν) E) +
              ENNReal.ofReal (pR_fn ν) *
                (ENNReal.ofReal (1 - wR_fn ν) * Measure.dirac (orderedHighTheta hΘ f ν) E)) := by
            simp only [mul_add]; ac_rfl
        _ = ENNReal.ofReal w * Measure.dirac (orderedLowTheta hΘ f ν) E +
              ENNReal.ofReal (1 - w) * Measure.dirac (orderedHighTheta hΘ f ν) E := by
            rw [hterm1, hterm2]
    · rw [Measure.dirac_bind (TauCeti.Probability.samplingKernel Θ).measurable,
        TauCeti.Probability.samplingKernel_apply]
  have hdom : BlackwellDom γ' γ := ⟨K, ⟨inferInstance, hK_bary⟩, hγ'_coe⟩
  have hγ'_ne : γ' ≠ γ := by
    intro h_eq
    let φ : ProbabilityMeasure Θ → ℝ := fun ν ↦ (y_fn ν) ^ 2
    have hφ_meas : Measurable φ := hy_meas.pow_const 2
    have hφ_bdd : ∀ ν, |φ ν| ≤ C ^ 2 := fun ν ↦ by
      dsimp only [φ]
      rw [abs_pow]
      nlinarith [abs_posteriorMean_le hC ν, abs_nonneg (y_fn ν), hC0]
    have hφ_int : Integrable φ (γ : Measure (ProbabilityMeasure Θ)) :=
      Integrable.of_bound hφ_meas.aestronglyMeasurable (C ^ 2)
        (ae_of_all _ fun ν ↦ by simpa [Real.norm_eq_abs] using hφ_bdd ν)
    have hφ_int' : Integrable φ (γ' : Measure (ProbabilityMeasure Θ)) := by
      rw [h_eq]; exact hφ_int
    have h_int_eq : ∫ ν', φ ν' ∂(γ' : Measure (ProbabilityMeasure Θ)) =
        ∫ ν, φ ν ∂(γ : Measure (ProbabilityMeasure Θ)) := by rw [h_eq]
    rw [hγ'_coe, Measure.integral_bind K.aemeasurable
      (by rw [← hγ'_coe]; exact hφ_int')] at h_int_eq
    let δ : ProbabilityMeasure Θ → ℝ := fun ν ↦
      if ν ∈ G then pL_fn ν * pR_fn ν * (zR_fn ν - zL_fn ν) ^ 2 else 0
    have h_ker_int : ∀ ν, ∫ ν', φ ν' ∂(K ν) = φ ν + δ ν := fun ν ↦ by
      dsimp only [K, Kernel.coe_mk, K_fun, δ]
      split_ifs with hν
      · obtain ⟨_, _, _, _, _, _, hbary_z, _, _, _, _, hmL_b, hmR_b⟩ := hG_geom ν hν
        have h_id1 : Integrable φ (Measure.dirac (νL_fn ν)) :=
          Integrable.of_bound hφ_meas.aestronglyMeasurable (C ^ 2)
            (ae_of_all _ fun μ ↦ by simpa [Real.norm_eq_abs] using hφ_bdd μ)
        have h_id2 : Integrable φ (Measure.dirac (νR_fn ν)) :=
          Integrable.of_bound hφ_meas.aestronglyMeasurable (C ^ 2)
            (ae_of_all _ fun μ ↦ by simpa [Real.norm_eq_abs] using hφ_bdd μ)
        rw [integral_add_measure (h_id1.smul_measure ENNReal.ofReal_ne_top)
            (h_id2.smul_measure ENNReal.ofReal_ne_top),
          integral_smul_measure, integral_smul_measure,
          integral_dirac' φ _ hφ_meas.stronglyMeasurable,
          integral_dirac' φ _ hφ_meas.stronglyMeasurable,
          ENNReal.toReal_ofReal (hpL_nn ν), ENNReal.toReal_ofReal (hpR_nn ν),
          smul_eq_mul, smul_eq_mul]
        dsimp only [φ]
        change pL_fn ν * (posteriorMean f (νL_fn ν)) ^ 2 +
            pR_fn ν * (posteriorMean f (νR_fn ν)) ^ 2 =
            (y_fn ν) ^ 2 + pL_fn ν * pR_fn ν * (zR_fn ν - zL_fn ν) ^ 2
        rw [hmL_b, hmR_b, ← hbary_z]
        have hsum := hpLR_sum ν
        calc pL_fn ν * (zL_fn ν) ^ 2 + pR_fn ν * (zR_fn ν) ^ 2
            = (pL_fn ν + pR_fn ν) * (pL_fn ν * (zL_fn ν) ^ 2 + pR_fn ν * (zR_fn ν) ^ 2) := by
                rw [hsum, one_mul]
          _ = (pL_fn ν * zL_fn ν + pR_fn ν * zR_fn ν) ^ 2 +
                pL_fn ν * pR_fn ν * (zR_fn ν - zL_fn ν) ^ 2 := by ring
      · rw [integral_dirac' φ _ hφ_meas.stronglyMeasurable, add_zero]
    have hδ_meas : Measurable δ :=
      Measurable.ite hG_meas
        ((hpL_meas.mul hpR_meas).mul ((hzR_meas.sub hzL_meas).pow_const 2))
        measurable_const
    have hδ_bdd : ∀ ν, |δ ν| ≤ 16 * C ^ 2 := fun ν ↦ by
      dsimp only [δ]
      split_ifs with hν
      · obtain ⟨_, _, hazL, hzLy, hyzR, hzRb, _, _, _, _, _, _, _⟩ := hG_geom ν hν
        have hpL1 : pL_fn ν ≤ 1 := by linarith [hpR_nn ν, hpLR_sum ν]
        have hpR1 : pR_fn ν ≤ 1 := by linarith [hpL_nn ν, hpLR_sum ν]
        have hab_bdd : |zR_fn ν - zL_fn ν| ≤ 4 * C := by
          have ha_b := abs_le.mp (hC (orderedLowTheta hΘ f ν))
          have hb_b := abs_le.mp (hC (orderedHighTheta hΘ f ν))
          change |zR_fn ν - zL_fn ν| ≤ 4 * C
          rw [abs_le]; constructor <;> linarith
        rw [abs_mul, abs_mul, abs_of_nonneg (hpL_nn ν), abs_of_nonneg (hpR_nn ν), abs_pow]
        have hsq : |zR_fn ν - zL_fn ν| ^ 2 ≤ 16 * C ^ 2 := by
          nlinarith [abs_nonneg (zR_fn ν - zL_fn ν)]
        have hp_prod : pL_fn ν * pR_fn ν ≤ 1 := by nlinarith [hpL_nn ν, hpR_nn ν]
        have hsq' : (zR_fn ν - zL_fn ν) ^ 2 ≤ 16 * C ^ 2 := by simpa [sq_abs] using hsq
        nlinarith [hpL_nn ν, hpR_nn ν, sq_nonneg (zR_fn ν - zL_fn ν)]
      · simp [hC0]
    have hδ_int : Integrable δ (γ : Measure (ProbabilityMeasure Θ)) :=
      Integrable.of_bound hδ_meas.aestronglyMeasurable (16 * C ^ 2)
        (ae_of_all _ fun ν ↦ by simpa [Real.norm_eq_abs] using hδ_bdd ν)
    simp_rw [h_ker_int] at h_int_eq
    rw [integral_add hφ_int hδ_int] at h_int_eq
    have hδ_int0 : ∫ ν, δ ν ∂(γ : Measure (ProbabilityMeasure Θ)) = 0 := by linarith
    have hδ_nn : 0 ≤ᵐ[(γ : Measure (ProbabilityMeasure Θ))] δ := by
      refine ae_of_all _ fun ν ↦ ?_
      dsimp only [δ]
      split_ifs
      · exact mul_nonneg (mul_nonneg (hpL_nn ν) (hpR_nn ν)) (sq_nonneg _)
      · exact le_rfl
    have hδ_ae0 := (integral_eq_zero_iff_of_nonneg_ae hδ_nn hδ_int).mp hδ_int0
    have hG_sub : G ⊆ {ν | δ ν ≠ 0} := by
      intro ν hν
      have ⟨_, _, hpL0, hpR0, _, _⟩ := hν
      obtain ⟨_, _, _, hzLy, hyzR, _, _, _, _, _, _, _, _⟩ := hG_geom ν hν
      dsimp only [δ]
      rw [Set.mem_ofPred_eq]
      split_ifs
      exact mul_ne_zero (mul_ne_zero hpL0.ne' hpR0.ne')
        (pow_ne_zero 2 (sub_pos.mpr (hzLy.trans hyzR)).ne')
    exact hG_pos (measure_mono_null hG_sub (ae_iff.mp hδ_ae0))
  have hγ'_mem : γ' ∈ posteriorMeanPermissibleSet f hf ⟨C, hC⟩ κ_bar := by
    change ConvexOrder (posteriorMeanDist f hf ⟨C, hC⟩ γ' : Measure ℝ) (κ_bar : Measure ℝ)
    rw [convexOrder_iff_forall_lipschitz]
    refine ⟨hasFiniteFirstMoment_iff.mpr ⟨inferInstance,
        Integrable.of_bound measurable_id.aestronglyMeasurable C ?_⟩,
      hcx.hasFiniteFirstMoment_right, fun L g hg_conv hg_lip ↦ ?_⟩
    · rw [posteriorMeanDist_coe]
      refine (ae_map_iff hy_meas.aemeasurable
        (measurableSet_le measurable_norm measurable_const)).mpr ?_
      exact ae_of_all _ fun ν ↦ by simpa [Real.norm_eq_abs] using abs_posteriorMean_le hC ν
    · have hg_cont : Continuous g := hg_lip.continuous
      rw [posteriorMeanDist_coe, integral_map hy_meas.aemeasurable hg_cont.aestronglyMeasurable]
      have hgy_meas : Measurable (fun ν' ↦ g (y_fn ν')) := hg_cont.measurable.comp hy_meas
      have hgy_int : ∀ μ : Measure (ProbabilityMeasure Θ), [IsProbabilityMeasure μ] →
          Integrable (fun ν' ↦ g (y_fn ν')) μ := fun μ _ ↦
        Integrable.of_bound hgy_meas.aestronglyMeasurable (‖g 0‖ + (L : ℝ) * C)
          (ae_of_all _ fun ν' ↦ by
            have hdist : dist (g (y_fn ν')) (g 0) ≤ (L : ℝ) * dist (y_fn ν') 0 :=
              hg_lip.dist_le_mul (y_fn ν') 0
            simp only [Real.dist_eq, sub_zero] at hdist
            have htri : ‖g (y_fn ν')‖ ≤ ‖g 0‖ + |g (y_fn ν') - g 0| := by
              simpa [Real.norm_eq_abs] using abs_add_le (g 0) (g (y_fn ν') - g 0)
            have hmul : (L : ℝ) * |y_fn ν'| ≤ (L : ℝ) * C :=
              mul_le_mul_of_nonneg_left (abs_posteriorMean_le hC ν') L.coe_nonneg
            linarith)
      have hg_bdd_γ' : Integrable (fun ν ↦ g (y_fn ν)) (γ' : Measure (ProbabilityMeasure Θ)) :=
        hgy_int _
      rw [hγ'_coe, Measure.integral_bind K.aemeasurable
        (by rw [← hγ'_coe]; exact hg_bdd_γ')]
      have h_step_le : ∀ᵐ ν ∂(γ : Measure (ProbabilityMeasure Θ)),
          ∫ ν', g (y_fn ν') ∂(K ν) ≤ ∫ z, g z ∂(Q (y_fn ν)) := by
        filter_upwards [hQ_good_ν] with ν ⟨hint_Q, hmart_Q⟩
        have hg_int_Q : Integrable g (Q (y_fn ν)) :=
          integrable_of_lipschitzWith_of_integrable_id hint_Q hg_lip
        have hj_base : g (y_fn ν) ≤ ∫ z, g z ∂(Q (y_fn ν)) := by
          conv_lhs => rw [← hmart_Q]
          exact hg_conv.map_integral_le hg_cont.continuousOn isClosed_univ
            (ae_of_all _ fun _ ↦ Set.mem_univ _) hint_Q hg_int_Q
        dsimp only [K, Kernel.coe_mk, K_fun]
        split_ifs with hν
        · have ⟨_, _, hpL0, hpR0, _, he_eq⟩ := hν
          obtain ⟨hα0, hα1, _, _, _, _, _, _, _, _, _, hmL_b, hmR_b⟩ := hG_geom ν hν
          have hposL_m : 0 < Q (y_fn ν) (Set.Iic (y_fn ν)) := by
            by_contra h0; simp [pL_fn, nonpos_iff_eq_zero.mp (not_lt.mp h0)] at hpL0
          have hposR_m : 0 < Q (y_fn ν) (Set.Ioi (y_fn ν)) := by
            by_contra h0; simp [pR_fn, nonpos_iff_eq_zero.mp (not_lt.mp h0)] at hpR0
          have hj2 := twoSidedJensen_le hint_Q hmart_Q hposL_m hposR_m hg_conv hg_cont hg_int_Q
          have hmL_match :
              y_fn ν - (∫ z, max (y_fn ν - z) 0 ∂(Q (y_fn ν))) / pL_fn ν = mL_fn ν := by
            dsimp only [mL_fn]; rw [negExcessMeas_eq Q hint_Q]
          have hmR_match :
              y_fn ν + (∫ z, max (z - y_fn ν) 0 ∂(Q (y_fn ν))) / pR_fn ν = mR_fn ν := by
            dsimp only [mR_fn]; rw [posExcessMeas_eq Q hint_Q]
          dsimp only at hj2
          rw [hmL_match, hmR_match] at hj2
          have h_id1 : Integrable (fun ν' ↦ g (y_fn ν')) (Measure.dirac (νL_fn ν)) := hgy_int _
          have h_id2 : Integrable (fun ν' ↦ g (y_fn ν')) (Measure.dirac (νR_fn ν)) := hgy_int _
          rw [integral_add_measure (h_id1.smul_measure ENNReal.ofReal_ne_top)
              (h_id2.smul_measure ENNReal.ofReal_ne_top),
            integral_smul_measure, integral_smul_measure,
            integral_dirac' (fun ν' ↦ g (y_fn ν')) _ hgy_meas.stronglyMeasurable,
            integral_dirac' (fun ν' ↦ g (y_fn ν')) _ hgy_meas.stronglyMeasurable,
            ENNReal.toReal_ofReal (hpL_nn ν), ENNReal.toReal_ofReal (hpR_nn ν),
            smul_eq_mul, smul_eq_mul]
          dsimp only [y_fn]
          rw [hmL_b, hmR_b]
          have hzL_comb : (1 - α_fn ν) * y_fn ν + α_fn ν * mL_fn ν = zL_fn ν := by
            dsimp only [zL_fn]; ring
          have hzR_comb : (1 - α_fn ν) * y_fn ν + α_fn ν * mR_fn ν = zR_fn ν := by
            dsimp only [zR_fn]; ring
          have hconvL : g (zL_fn ν) ≤ (1 - α_fn ν) * g (y_fn ν) + α_fn ν * g (mL_fn ν) := by
            rw [← hzL_comb]
            simpa [smul_eq_mul] using hg_conv.2 (Set.mem_univ _) (Set.mem_univ _)
              (sub_nonneg.mpr hα1) hα0.le (by ring)
          have hconvR : g (zR_fn ν) ≤ (1 - α_fn ν) * g (y_fn ν) + α_fn ν * g (mR_fn ν) := by
            rw [← hzR_comb]
            simpa [smul_eq_mul] using hg_conv.2 (Set.mem_univ _) (Set.mem_univ _)
              (sub_nonneg.mpr hα1) hα0.le (by ring)
          have h_comb1 : pL_fn ν * g (zL_fn ν) + pR_fn ν * g (zR_fn ν) ≤
              (1 - α_fn ν) * g (y_fn ν) +
                α_fn ν * (pL_fn ν * g (mL_fn ν) + pR_fn ν * g (mR_fn ν)) := by
            have hmulL := mul_le_mul_of_nonneg_left hconvL (hpL_nn ν)
            have hmulR := mul_le_mul_of_nonneg_left hconvR (hpR_nn ν)
            have hsum := hpLR_sum ν
            calc pL_fn ν * g (zL_fn ν) + pR_fn ν * g (zR_fn ν)
                ≤ pL_fn ν * ((1 - α_fn ν) * g (y_fn ν) + α_fn ν * g (mL_fn ν)) +
                    pR_fn ν * ((1 - α_fn ν) * g (y_fn ν) + α_fn ν * g (mR_fn ν)) :=
                  add_le_add hmulL hmulR
              _ = (pL_fn ν + pR_fn ν) * (1 - α_fn ν) * g (y_fn ν) +
                    α_fn ν * (pL_fn ν * g (mL_fn ν) + pR_fn ν * g (mR_fn ν)) := by ring
              _ = (1 - α_fn ν) * g (y_fn ν) +
                    α_fn ν * (pL_fn ν * g (mL_fn ν) + pR_fn ν * g (mR_fn ν)) := by
                  rw [hsum, one_mul]
          calc pL_fn ν * g (zL_fn ν) + pR_fn ν * g (zR_fn ν)
              ≤ (1 - α_fn ν) * g (y_fn ν) +
                  α_fn ν * (pL_fn ν * g (mL_fn ν) + pR_fn ν * g (mR_fn ν)) := h_comb1
            _ ≤ (1 - α_fn ν) * (∫ z, g z ∂(Q (y_fn ν))) +
                  α_fn ν * (∫ z, g z ∂(Q (y_fn ν))) :=
                add_le_add (mul_le_mul_of_nonneg_left hj_base (sub_nonneg.mpr hα1))
                  (mul_le_mul_of_nonneg_left hj2 hα0.le)
            _ = ∫ z, g z ∂(Q (y_fn ν)) := by ring
        · rw [integral_dirac' (fun ν' ↦ g (y_fn ν')) _
              (hg_cont.measurable.comp hy_meas).stronglyMeasurable]
          exact hj_base
      have hg_int_κ_bar : Integrable g (κ_bar : Measure ℝ) :=
        integrable_of_lipschitzWith_of_integrable_id hκ_bar_int hg_lip
      have hg_int_bind : Integrable g (Q ∘ₘ (posteriorMeanDist f hf ⟨C, hC⟩ γ : Measure ℝ)) := by
        rw [← hQ_comp]; exact hg_int_κ_bar
      have h_uncurry_meas : Measurable (Function.uncurry fun (_ : ℝ) (z : ℝ) ↦ g z) :=
        hg_cont.measurable.comp measurable_snd
      have h_meas_inner : Measurable fun y : ℝ ↦ ∫ z, g z ∂(Q y) :=
        h_uncurry_meas.stronglyMeasurable.integral_kernel_prod_right.measurable
      have h_rhs_eq : ∫ ν, (∫ z, g z ∂(Q (y_fn ν))) ∂(γ : Measure (ProbabilityMeasure Θ)) =
          ∫ z, g z ∂(κ_bar : Measure ℝ) := by
        rw [← integral_map hy_meas.aemeasurable h_meas_inner.aestronglyMeasurable,
          ← posteriorMeanDist_coe f hf ⟨C, hC⟩ γ,
          ← Measure.integral_bind Q.aemeasurable hg_int_bind,
          ← hQ_comp]
      have h_lhs_int : Integrable (fun ν ↦ ∫ ν', g (y_fn ν') ∂(K ν))
          (γ : Measure (ProbabilityMeasure Θ)) := by
        have h_lhs_uncurry : Measurable
            (Function.uncurry fun (_ : ProbabilityMeasure Θ) (ν' : ProbabilityMeasure Θ) ↦
              g (y_fn ν')) :=
          (hg_cont.measurable.comp hy_meas).comp measurable_snd
        have h_lhs_meas : Measurable fun ν ↦ ∫ ν', g (y_fn ν') ∂(K ν) :=
          h_lhs_uncurry.stronglyMeasurable.integral_kernel_prod_right.measurable
        have h_lhs_norm := ((Measure.integrable_bind_iff K.measurable
          (hg_cont.measurable.comp hy_meas).aestronglyMeasurable).mp
          (by rw [← hγ'_coe]; exact hg_bdd_γ')).2
        exact h_lhs_norm.mono' h_lhs_meas.aestronglyMeasurable
          (ae_of_all _ fun ν ↦ norm_integral_le_integral_norm _)
      have h_rhs_int : Integrable (fun ν ↦ ∫ z, g z ∂(Q (y_fn ν)))
          (γ : Measure (ProbabilityMeasure Θ)) := by
        change Integrable ((fun y : ℝ ↦ ∫ z, g z ∂(Q y)) ∘ y_fn)
          (γ : Measure (ProbabilityMeasure Θ))
        rw [← integrable_map_measure h_meas_inner.aestronglyMeasurable hy_meas.aemeasurable,
          ← posteriorMeanDist_coe f hf ⟨C, hC⟩ γ]
        have h_norm_int := ((Measure.integrable_bind_iff Q.measurable
          hg_cont.aestronglyMeasurable).mp hg_int_bind).2
        exact h_norm_int.mono' h_meas_inner.aestronglyMeasurable
          (ae_of_all _ fun y ↦ norm_integral_le_integral_norm g)
      exact (integral_mono_ae h_lhs_int h_rhs_int h_step_le).trans_eq h_rhs_eq
  have hrev : BlackwellDom γ γ' := by
    by_contra hnot
    exact hγ_front.2 ⟨γ', hγ'_mem, hdom, hnot⟩
  exact hγ'_ne (BlackwellEquiv.eq ⟨hdom, hrev⟩)

/-- **Proposition 3 (`\label{prp:expectation}`, Complete frontier characterization)**:
Let `Θ` be a standard Borel state space and `f : Θ → ℝ` a bounded measurable statistic. For any
belief distribution `γ ∈ Δ(Δ(Θ))` satisfying the nondegenerate Strassen locus condition,
`γ` lies on the Pareto frontier of `posteriorMeanPermissibleSet f hf hbdd κ_bar` if and only if
`γ`-almost every posterior belief has at most two support points (`IsTwoPointStatisticBelief f ν`)
and `posteriorMeanDist f hf hbdd γ = κ_bar` (`pcs.tex`, Proposition 3, lines 521–524). -/
theorem mem_frontier_posteriorMeanPermissibleSet_iff_of_nondegenerate_strassen_locus
    {Θ : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ]
    {f : Θ → ℝ} (hf : Measurable f) (hbdd : ∃ C : ℝ, ∀ θ, |f θ| ≤ C)
    {κ_bar : ProbabilityMeasure ℝ}
    {γ : ProbabilityMeasure (ProbabilityMeasure Θ)}
    (h_nondeg : ∀ (Q : Kernel ℝ ℝ) [IsMarkovKernel Q],
      (κ_bar : Measure ℝ) = Q ∘ₘ (posteriorMeanDist f hf hbdd γ : Measure ℝ) →
      (∀ᵐ y ∂(posteriorMeanDist f hf hbdd γ : Measure ℝ), ∫ z, z ∂(Q y) = y) →
      posteriorMeanDist f hf hbdd γ ≠ κ_bar →
      ¬ ∀ᵐ y ∂(posteriorMeanDist f hf hbdd γ : Measure ℝ),
        Q y ≠ Measure.dirac y →
        ∀ᵐ ν ∂(γ : Measure (ProbabilityMeasure Θ)),
          posteriorMean f ν = y → ∃ θ₀ : Θ, (ν : Measure Θ) = Measure.dirac θ₀) :
    γ ∈ frontier (posteriorMeanPermissibleSet f hf hbdd κ_bar) ↔
      (∀ᵐ ν ∂(γ : Measure (ProbabilityMeasure Θ)), IsTwoPointStatisticBelief f ν) ∧
        posteriorMeanDist f hf hbdd γ = κ_bar :=
  ⟨fun hγ ↦ ⟨ae_isTwoPointStatisticBelief_of_mem_frontier_posteriorMeanPermissibleSet
      hf hbdd hγ,
    posteriorMeanDist_eq_of_mem_frontier_of_nondegenerate_strassen_locus
      hf hbdd hγ h_nondeg⟩,
   fun ⟨htwo, hdist⟩ ↦ mem_frontier_posteriorMeanPermissibleSet hf hbdd htwo hdist⟩

end Proposition3Attainment

end Papers.arxiv_2511_21196
