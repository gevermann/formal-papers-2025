module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théo Leblanc, "Exponential moments for
   Hawkes processes under minimal assumptions", arXiv:2505.15253 (v1),
   https://arxiv.org/abs/2505.15253v1, DOI: https://doi.org/10.1214/24-ECP625. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.PointProcess.EuclideanPointConfig
public import Papers.arxiv_2505_15253.ClusterSuperposition
public import Papers.arxiv_2505_15253.ExponentialMoments
public import Papers.arxiv_2505_15253.InteractingWitnessHawkes
public import Papers.arxiv_2505_15253.InteractingWitnessSpace
public import Papers.arxiv_2505_15253.PredictableIntensity

import PaperLib.Probability.PointProcess.PoissonConfigMeasure
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Papers.arxiv_2505_15253.ClusterRepresentation
import TauCeti.MeasureTheory.Measure.NNReal

/-!
# Interacting Stationary Bivariate Hawkes Witness (`arXiv:2505.15253v1`)

Proves joint shift stationarity (`isStationaryPointProcess_witnessProcess`) of the Mecke-thinned
bivariate linear Hawkes process `witnessProcess` (`M = Fin 2`, `μ ≡ 1`, `h 1 0 = 2 · 1_{[0,1)}`,
`‖H‖_∞ = 2 > 1`, `perronRoot H = 0 < 1`, `H ∈ Ge(1/2, 4)`), establishing joint intended-domain
non-vacuity and directly instantiating Proposition 1, Theorem 1, and Theorem 2 of Théo Leblanc,
*Exponential moments for Hawkes processes under minimal assumptions*
(`moment_exp_ECP_post_print.tex`).

## Main declarations

* `isStationaryPointProcess_witnessProcess`: joint shift stationarity (`IsStationaryPointProcess`)
  of `witnessProcess` under `witnessProb`.
* `identDistrib_hawkesClusterPointConfig_witnessProcess`: Proposition 1
  instantiated on `witnessProcess`.
* `integrable_exp_mul_hawkesCount_witnessProcess`,
  `integral_exp_mul_hawkesCount_le_exp_witnessProcess`,
  `integral_exp_mul_hawkesCount_le_rpow_witnessProcess`: Theorem 1 instantiated on `witnessProcess`.
* `integrable_exp_mul_hawkesFunctional_witnessProcess`,
  `integral_exp_mul_hawkesFunctional_le_witnessProcess`: Theorem 2
  instantiated on `witnessProcess`.

## Source correspondence

Intended-domain non-vacuity and theorem instantiation witness for
`moment_exp_ECP_post_print.tex`:
* , , , ,
  , , ,
  .
-/

@[expose] public section

noncomputable section

open Bornology Filter Function MeasureTheory Set TopologicalSpace
open TauCeti.Probability ProbabilityTheory
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2505_15253

/-! ### 1. Joint shift stationarity of `witnessProcess` -/

section WitnessStationarity

private lemma ofMeasure_shift (μ : Measure ℝ) (x : ℝ) :
    PointConfig.ofMeasure (μ.shift x) = (PointConfig.ofMeasure μ).shift x := by
  classical
  let P : Measure ℝ → Prop := fun ν ↦
    IsLocallyFiniteMeasure ν ∧ ν.IsIntegerValued ∧ (∀ y : ℝ, ν {y} ≤ 1) ∧
      IsLocallyFiniteSet ν.positiveSingletons
  have hP_shift : ∀ (ν : Measure ℝ) (v : ℝ), P ν → P (ν.shift v) := by
    rintro ν v ⟨hlf, hint, hsimp, hpos⟩
    have hlf' : IsLocallyFiniteMeasure (ν.shift v) := by
      refine ⟨fun y ↦ ?_⟩
      obtain ⟨U, hU_mem, hU_lt⟩ := hlf.finiteAtNhds (y + v)
      rcases mem_nhds_iff.mp hU_mem with ⟨V, hVU, hV_open, hyV⟩
      let W : Set ℝ := (fun z ↦ z + v) ⁻¹' V
      have hW_open : IsOpen W := hV_open.preimage (continuous_id.add continuous_const)
      have hyW : y ∈ W := hyV
      refine ⟨W, hW_open.mem_nhds hyW, ?_⟩
      rw [Measure.shift_apply]
      have hpre : (fun z ↦ z - v) ⁻¹' W ⊆ U := by
        intro z hz
        simp only [Set.mem_preimage, W, sub_add_cancel] at hz
        exact hVU hz
      exact (measure_mono hpre).trans_lt hU_lt
    have hint' : (ν.shift v).IsIntegerValued := by
      rw [Measure.shift_def]
      exact Measure.IsIntegerValued.map hint
    have hsimp' : ∀ y : ℝ, (ν.shift v) {y} ≤ 1 := by
      intro y
      rw [Measure.shift_apply]
      have hpre : (fun z ↦ z - v) ⁻¹' {y} = {y + v} := by
        ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff]; exact sub_eq_iff_eq_add
      rw [hpre]
      exact hsimp (y + v)
    have hpos_eq : (ν.shift v).positiveSingletons = (fun z ↦ z - v) '' ν.positiveSingletons := by
      ext y
      simp only [Measure.mem_positiveSingletons_iff, Measure.shift_apply, Set.mem_image]
      have hpre : (fun z ↦ z - v) ⁻¹' {y} = {y + v} := by
        ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff]; exact sub_eq_iff_eq_add
      rw [hpre]
      exact ⟨fun h ↦ ⟨y + v, h, add_sub_cancel_right y v⟩,
        fun ⟨z, hz, hzy⟩ ↦ by rwa [← hzy, sub_add_cancel]⟩
    refine ⟨hlf', hint', hsimp', ?_⟩
    rw [hpos_eq]
    exact hpos.shift v
  have hshift_cancel : (μ.shift x).shift (-x) = μ := by
    ext A hA
    rw [Measure.shift_apply (-x) (μ.shift x) A,
      Measure.shift_apply x μ ((fun z ↦ z - -x) ⁻¹' A)]
    congr 1
    ext z; simp
  have hP_iff : P (μ.shift x) ↔ P μ :=
    ⟨fun h ↦ hshift_cancel ▸ hP_shift (μ.shift x) (-x) h, hP_shift μ x⟩
  by_cases hP : P μ
  · have hP' : P (μ.shift x) := hP_iff.mpr hP
    ext y
    have hpts : (PointConfig.ofMeasure μ).pts = μ.positiveSingletons := by
      rw [PointConfig.ofMeasure_def, dite_eq_left_of_eq_true (eq_true hP)]
    have hpts' : (PointConfig.ofMeasure (μ.shift x)).pts = (μ.shift x).positiveSingletons := by
      rw [PointConfig.ofMeasure_def, dite_eq_left_of_eq_true (eq_true hP')]
    rw [hpts', PointConfig.mem_pts_shift, hpts, Measure.mem_positiveSingletons_iff,
      Measure.mem_positiveSingletons_iff, Measure.shift_apply]
    have hpre : (fun z ↦ z - x) ⁻¹' {y} = {y + x} := by
      ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff]; exact sub_eq_iff_eq_add
    rw [hpre]
  · have hP' : ¬ P (μ.shift x) := mt hP_iff.mp hP
    have h1 : PointConfig.ofMeasure μ = PointConfig.empty := by
      rw [PointConfig.ofMeasure_def, dite_eq_right_of_eq_false (eq_false hP)]
    have h2 : PointConfig.ofMeasure (μ.shift x) = PointConfig.empty := by
      rw [PointConfig.ofMeasure_def, dite_eq_right_of_eq_false (eq_false hP')]
    rw [h1, h2, PointConfig.shift_empty]

private def shiftRef₂ (x : ℝ) : ℝ × ℝ≥0 → ℝ × ℝ≥0 := fun p ↦ (p.1 - x, p.2)

private lemma measurable_shiftRef₂ (x : ℝ) : Measurable (shiftRef₂ x) :=
  (measurable_sub_const x).prodMap measurable_id

private lemma measurePreserving_shiftRef₂ (x : ℝ) :
    MeasurePreserving (shiftRef₂ x) witnessRef₂ witnessRef₂ :=
  let _ : SigmaFinite TauCeti.nnvolume := sigmaFinite_nnvolume
  (measurePreserving_sub_right volume x).prod (MeasurePreserving.id TauCeti.nnvolume)

private lemma goodBoxes_map_shiftRef₂_iff (ω₂ : Measure (ℝ × ℝ≥0)) (x : ℝ) :
    ω₂.map (shiftRef₂ x) ∈ goodBoxes ↔ ω₂ ∈ goodBoxes := by
  have hdir (ν : Measure (ℝ × ℝ≥0)) (v : ℝ) (hv : ν ∈ goodBoxes) :
      ν.map (shiftRef₂ v) ∈ goodBoxes := by
    intro k n
    obtain ⟨m, hm⟩ := exists_nat_ge |v|
    rw [Measure.map_apply (measurable_shiftRef₂ v) (measurableSet_Icc.prod measurableSet_Iic)]
    have hsub : shiftRef₂ v ⁻¹' (Set.Icc (-(k : ℝ)) k ×ˢ Set.Iic (n : ℝ≥0)) ⊆
        Set.Icc (-((k + m : ℕ) : ℝ)) ((k + m : ℕ) : ℝ) ×ˢ Set.Iic (n : ℝ≥0) := by
      rintro ⟨u, z⟩ ⟨hu, hz⟩
      simp only [shiftRef₂, Set.mem_Icc] at hu
      refine ⟨⟨?_, ?_⟩, hz⟩
      · push_cast; linarith [neg_le_of_abs_le hm, hu.1]
      · push_cast; linarith [le_of_abs_le hm, hu.2]
    exact (measure_mono hsub).trans_lt (hv (k + m) n)
  refine ⟨fun h ↦ ?_, hdir ω₂ x⟩
  have hcancel : (ω₂.map (shiftRef₂ x)).map (shiftRef₂ (-x)) = ω₂ := by
    rw [Measure.map_map (measurable_shiftRef₂ (-x)) (measurable_shiftRef₂ x)]
    convert Measure.map_id
    ext ⟨u, z⟩ <;> simp [shiftRef₂]
  simpa only [hcancel] using hdir (ω₂.map (shiftRef₂ x)) (-x) h

private lemma thinMeasure_shift (ω₁ : PointConfig ℝ) (ω₂ : Measure (ℝ × ℝ≥0)) (x : ℝ) :
    thinMeasure (ω₁.shift x) (ω₂.map (shiftRef₂ x)) = (thinMeasure ω₁ ω₂).shift x := by
  by_cases hgood : ω₂ ∈ goodBoxes
  · have hgood' : ω₂.map (shiftRef₂ x) ∈ goodBoxes :=
      (goodBoxes_map_shiftRef₂_iff ω₂ x).mpr hgood
    rw [thinMeasure_of_mem hgood', thinMeasure_of_mem hgood]
    ext A hA
    rw [Measure.shift_apply x ((ω₂.restrict (thinRegion ω₁)).map Prod.fst) A,
      Measure.map_apply measurable_fst hA,
      Measure.map_apply measurable_fst ((measurable_sub_const x) hA),
      Measure.restrict_apply (measurable_fst hA),
      Measure.restrict_apply (measurable_fst ((measurable_sub_const x) hA)),
      Measure.map_apply (measurable_shiftRef₂ x)
        ((measurable_fst hA).inter (measurableSet_thinRegion (ω₁.shift x)))]
    congr 1
    ext ⟨u, z⟩
    simp only [Set.mem_preimage, Set.mem_inter_iff, shiftRef₂, thinRegion_def, Set.mem_ofPred_eq]
    refine and_congr_right fun _ ↦ ?_
    have hti : thinIntensity (ω₁.shift x) (u - x) = thinIntensity ω₁ u := by
      rw [thinIntensity_eq, thinIntensity_eq, ω₁.toMeasure_shift x,
        Measure.shift_apply x ω₁.toMeasure (Set.Ioo (u - x - 1) (u - x))]
      congr 3
      ext s
      simp only [Set.mem_preimage, Set.mem_Ioo]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    rw [hti]
  · have hgood' : ω₂.map (shiftRef₂ x) ∉ goodBoxes :=
      fun h ↦ hgood ((goodBoxes_map_shiftRef₂_iff ω₂ x).mp h)
    rw [thinMeasure_of_notMem hgood', thinMeasure_of_notMem hgood, Measure.shift_zero_measure]

/-- `witnessProcess` is jointly shift-stationary (`IsStationaryPointProcess`). -/
theorem isStationaryPointProcess_witnessProcess :
    IsStationaryPointProcess witnessProb witnessProcess := by
  let _ : SigmaFinite TauCeti.nnvolume := sigmaFinite_nnvolume
  rw [isStationaryPointProcess_iff]
  intro x
  let shiftOmega : WitnessSpace → WitnessSpace := fun ω ↦ (ω.1.shift x, ω.2.map (shiftRef₂ x))
  have hm_shift1 : Measurable (PointConfig.shift x : PointConfig ℝ → PointConfig ℝ) :=
    PointConfig.measurable_shift x
  have hm_shift2 : Measurable (fun ω₂ : Measure (ℝ × ℝ≥0) ↦ ω₂.map (shiftRef₂ x)) :=
    Measure.measurable_map (shiftRef₂ x) (measurable_shiftRef₂ x)
  have hm_omega : Measurable shiftOmega :=
    (hm_shift1.comp measurable_fst).prodMk (hm_shift2.comp measurable_snd)
  have hstat1 : (poissonConfigMeasure 1 (volume : Measure ℝ)).map (PointConfig.shift x) =
      poissonConfigMeasure 1 (volume : Measure ℝ) :=
    (isStationaryConfigLaw_iff.mp (isStationaryConfigLaw_poissonConfigMeasure 1 volume)) x
  have hstat2 :
      witnessRef₂.poissonLaw.map (fun ω₂ : Measure (ℝ × ℝ≥0) ↦ ω₂.map (shiftRef₂ x)) =
        witnessRef₂.poissonLaw := by
    have hprm := (isPoissonRandomMeasure_poissonLaw witnessRef₂).map (measurable_shiftRef₂ x)
    rw [(measurePreserving_shiftRef₂ x).map_eq] at hprm
    exact hprm.map_eq_poissonLaw
  have hmp_omega : witnessProb.map shiftOmega = witnessProb := by
    rw [witnessProb_def, show shiftOmega = Prod.map (PointConfig.shift x)
        (fun ω₂ : Measure (ℝ × ℝ≥0) ↦ ω₂.map (shiftRef₂ x)) from rfl,
      ← Measure.map_prod_map _ _ hm_shift1 hm_shift2, hstat1, hstat2]
  have heq_proc : (fun ω : WitnessSpace ↦ fun m : Fin 2 ↦ (witnessProcess ω m).shift x) =
      witnessProcess ∘ shiftOmega := by
    ext ω m
    rcases Fin.exists_fin_two.mp ⟨m, rfl⟩ with rfl | rfl
    · rfl
    · simp only [Function.comp_apply, witnessProcess_one, shiftOmega,
        thinMeasure_shift, ofMeasure_shift]
  have hm_lhs :
      Measurable (fun ω : WitnessSpace ↦ fun m : Fin 2 ↦ (witnessProcess ω m).shift x) :=
    measurable_pi_iff.mpr fun m ↦
      (PointConfig.measurable_shift x).comp (measurable_witnessProcess m)
  have hm_wp : Measurable witnessProcess := measurable_pi_iff.mpr measurable_witnessProcess
  refine ⟨hm_lhs.aemeasurable, hm_wp.aemeasurable, ?_⟩
  rw [heq_proc, ← Measure.map_map hm_wp hm_omega, hmp_omega]

end WitnessStationarity

/-! ### 2. Direct instantiations of Proposition 1, Theorem 1, and Theorem 2 -/

section WitnessInstantiations

/-- **Proposition 1** instantiated on the interacting stationary bivariate
Hawkes process `witnessProcess` (`h ≠ 0`, `‖H‖_∞ = 2 > 1`). -/
theorem identDistrib_hawkesClusterPointConfig_witnessProcess :
    IdentDistrib witnessProcess hawkesClusterPointConfig witnessProb
      (hawkesClusterProcessLaw witnessMu witnessKernel) :=
  identDistrib_hawkesClusterPointConfig_of_isHawkesProcess isHawkesProcess_witnessProcess
    isStationaryPointProcess_witnessProcess satisfiesAssumptionOne_witnessKernel

/-- **Theorem 1, integrability** instantiated on `witnessProcess` at
`(r, K) = (1 / 2, 4)` (`ξ_{1/2, 4} = log (3 / 2) / 17`). -/
theorem integrable_exp_mul_hawkesCount_witnessProcess {B : Set ℝ} (hB_bdd : IsBounded B)
    (hB_meas : MeasurableSet B) {t : ℝ} (ht_le : t ≤ Real.log (3 / 2) / 17) :
    Integrable (fun ω ↦ Real.exp (t * (hawkesCount witnessProcess B ω : ℝ))) witnessProb :=
  integrable_exp_mul_hawkesCount_of_hawkesMatrixInGe isHawkesProcess_witnessProcess
    isStationaryPointProcess_witnessProcess (by norm_num) (by norm_num)
    hawkesMatrixInGe_witnessKernel hB_bdd hB_meas
    (ht_le.trans_eq hawkesXi_witnessKernel.symm)

/-- **Theorem 1** instantiated on `witnessProcess` with
`(r, K) = (1 / 2, 4)`, `C_{1/2, 4} = 17`, and `∑ m, witnessMu m = 2`:
`E[exp(t * N(B))] ≤ exp(2 * L * (exp (17 * t) - 1))` for all `0 ≤ t ≤ log (3 / 2) / 17`. -/
theorem integral_exp_mul_hawkesCount_le_exp_witnessProcess {s L : ℝ} (hL : 0 < L) {B : Set ℝ}
    (hB : B ⊆ Set.Ico s (s + L)) (hB_meas : MeasurableSet B) {t : ℝ} (ht0 : 0 ≤ t)
    (ht_le : t ≤ Real.log (3 / 2) / 17) :
    ∫ ω, Real.exp (t * (hawkesCount witnessProcess B ω : ℝ)) ∂witnessProb ≤
      Real.exp ((Real.exp (17 * t) - 1) * L * 2) := by
  have hbd := integral_exp_mul_hawkesCount_le_exp_of_hawkesMatrixInGe isHawkesProcess_witnessProcess
    isStationaryPointProcess_witnessProcess (by norm_num) (by norm_num)
    hawkesMatrixInGe_witnessKernel hL hB hB_meas ht0
    (ht_le.trans_eq hawkesXi_witnessKernel.symm)
  have hsum : (∑ m : Fin 2, (witnessMu m : ℝ)) = 2 := by
    rw [Fin.sum_univ_two]; norm_num
  simpa only [hawkesC_witnessKernel, hsum, mul_comm t 17] using hbd

/-- **Theorem 1** instantiated on `witnessProcess` at `(1 / 2, 4)`:
`E[exp(u * (log (3 / 2) / 17) * N(B))] ≤ exp(2 * L * ((3 / 2)^u - 1))` for `u ∈ [0, 1]`. -/
theorem integral_exp_mul_hawkesCount_le_rpow_witnessProcess {s L : ℝ} (hL : 0 < L) {B : Set ℝ}
    (hB : B ⊆ Set.Ico s (s + L)) (hB_meas : MeasurableSet B) {u : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) :
    ∫ ω, Real.exp ((u * (Real.log (3 / 2) / 17)) * (hawkesCount witnessProcess B ω : ℝ))
        ∂witnessProb ≤
      Real.exp (((3 / 2 : ℝ) ^ u - 1) * L * 2) := by
  have hbd := integral_exp_mul_hawkesCount_le_rpow_of_hawkesMatrixInGe
    isHawkesProcess_witnessProcess isStationaryPointProcess_witnessProcess
    (by norm_num) (by norm_num) hawkesMatrixInGe_witnessKernel hL hB hB_meas hu0 hu1
  have hrat : (1 + (1 / 2 : ℝ)) / (2 * (1 / 2 : ℝ)) = 3 / 2 := by norm_num
  have hsum : (∑ m : Fin 2, (witnessMu m : ℝ)) = 2 := by
    rw [Fin.sum_univ_two]; norm_num
  simpa only [hawkesXi_witnessKernel, hrat, hsum] using hbd

/-- **Theorem 2, integrability** instantiated on `witnessProcess` at
`(r, K) = (1 / 2, 4)`. -/
theorem integrable_exp_mul_hawkesFunctional_witnessProcess {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf_m : Measurable f) (hf_nn : ∀ x : ℝ, 0 ≤ f x) (hsup_lt : periodicL1SupENN T f < ⊤)
    {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hxi_le : ξ * periodicL1Sup T f ≤ Real.log (3 / 2) / 17) :
    Integrable (fun ω ↦ Real.exp (ξ * hawkesFunctional witnessProcess f ω)) witnessProb :=
  integrable_exp_mul_hawkesFunctional isHawkesProcess_witnessProcess
    isStationaryPointProcess_witnessProcess (by norm_num) (by norm_num)
    hawkesMatrixInGe_witnessKernel hT hf_m hf_nn hsup_lt hξ0
    (hxi_le.trans_eq hawkesXi_witnessKernel.symm)

/-- **Theorem 2** instantiated on `witnessProcess` at
`(r, K) = (1 / 2, 4)`. -/
theorem integral_exp_mul_hawkesFunctional_le_witnessProcess {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf_m : Measurable f) (hf_nn : ∀ x : ℝ, 0 ≤ f x) (hsup_lt : periodicL1SupENN T f < ⊤)
    {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hxi_le : ξ * periodicL1Sup T f ≤ Real.log (3 / 2) / 17) :
    ∫ ω, Real.exp (ξ * hawkesFunctional witnessProcess f ω) ∂witnessProb ≤
      Real.exp ((Real.exp (17 * (ξ * periodicL1Sup T f)) - 1) * T * 2) := by
  have hbd := integral_exp_mul_hawkesFunctional_le isHawkesProcess_witnessProcess
    isStationaryPointProcess_witnessProcess (by norm_num) (by norm_num)
    hawkesMatrixInGe_witnessKernel hT hf_m hf_nn hsup_lt hξ0
    (hxi_le.trans_eq hawkesXi_witnessKernel.symm)
  have hsum : (∑ m : Fin 2, (witnessMu m : ℝ)) = 2 := by
    rw [Fin.sum_univ_two]; norm_num
  simpa only [hawkesC_witnessKernel, hsum, mul_comm (ξ * periodicL1Sup T f) 17] using hbd

end WitnessInstantiations

end Papers.arxiv_2505_15253
