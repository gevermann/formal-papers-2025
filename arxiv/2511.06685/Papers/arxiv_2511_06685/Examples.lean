module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Jia, Peter Frazier, Nathan Kallus,
   Christina Lee Yu, "Experimentation Under Non-stationary Interference", arXiv:2511.06685 (v1),
   https://arxiv.org/abs/2511.06685. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs formalized in Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import Papers.arxiv_2511_06685.VarianceMSE

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Non-Degenerate Intended-Domain Witnesses

Concrete non-degenerate intended-domain models verifying joint hypothesis satisfiability across all
main variance and mean squared error theorems for Su Jia, Peter Frazier, Nathan Kallus, and
Christina Lee Yu, *"Experimentation Under Non-stationary Interference"* (`arXiv:2511.06685v1`).

## Main declarations

* `Papers.arxiv_2511_06685.witnessModel`, `Papers.arxiv_2511_06685.witnessDesign`,
  `Papers.arxiv_2511_06685.isRegionBased_witnessDesign`,
  `Papers.arxiv_2511_06685.isRapidMixing_witnessModel`,
  `Papers.arxiv_2511_06685.ate_witnessModel_pos`,
  `Papers.arxiv_2511_06685.one_lt_clusterDegree_witness_zero`,
  `Papers.arxiv_2511_06685.lastInteractionTime_witness_zero_one`,
  `Papers.arxiv_2511_06685.lastInteractionTime_witness_zero_two`,
  `Papers.arxiv_2511_06685.witness_variance_htEstimator_le`,
  `Papers.arxiv_2511_06685.witness_htMSE_le`: 3-unit, 4-round non-stationary metric-interference
  MDP and region-based vertical design (`ℓ = 2`) with non-zero noise variance, strictly positive
  ATE, nontrivial cluster degree, and non-trivial last interaction time.
* `Papers.arxiv_2511_06685.logWitnessModel`, `Papers.arxiv_2511_06685.logWitnessDesign`,
  `Papers.arxiv_2511_06685.exists_nonstationary_logHorizon_htMSE_le`,
  `Papers.arxiv_2511_06685.exactLogWitnessModel`,
  `Papers.arxiv_2511_06685.exists_nonstationary_exact_log_htMSE_le`: non-stationary 2-unit,
  4-round models jointly inhabiting `htMSE_le_logHorizon`,
  `variance_htEstimator_le_of_eq_two_mul_log`, and `htMSE_le_of_eq_two_mul_log` (with exact
  equality `ℓ = r = 2 * tMix * Real.log (N * T)`).

## Source correspondence

* `_main.tex` (`arXiv:2511.06685v1`):
  - Concrete non-degenerate joint-satisfiability witnesses for Sections 2, 3.1--3.3, 4.1--4.3.

## Formalization Notes

None (compiling errata counterexamples live in `Papers/arxiv_2511_06685/Counterexamples.lean`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology ProbabilityTheory

namespace Papers.arxiv_2511_06685

/-! ### Section 1: 3-Unit, 4-Round Region-Based Non-Stationary Witness (`ℓ = 2`) -/

/-- Time-varying discrete metric locations (in `ℕ`) for `N = 3` individuals across `T = 4` rounds:
in block `0` (`t = 0, 1`), `0` and `1` sit at `0` while `2` sits at `10`;
in block `1` (`t = 2, 3`), `0` stays at `0` while `1` and `2` sit at `10`. -/
def witnessLocNat (t : Fin 4) (i : Fin 3) : ℕ :=
  if t.val < 2 then (if i.val ≤ 1 then 0 else 10) else (if i.val = 0 then 0 else 10)

/-- Real-valued metric locations for `witnessGraph` and `witnessDesign`. -/
def witnessLocations (t : Fin 4) (i : Fin 3) : ℝ := (witnessLocNat t i : ℝ)

/-- Non-stationary metric interference graph sequence (`κ = 1`): `0 ~ 1` in rounds `0, 1`, and
`1 ~ 2` in rounds `2, 3`. -/
def witnessGraph : Fin 4 → SimpleGraph (Fin 3) := metricInterferenceGraph witnessLocations 1

/-- Symmetric Rademacher exogenous noise law $\frac{1}{2} \delta_{1/2} + \frac{1}{2} \delta_{-1/2}$
with mean `0` and variance `1 / 4`. -/
def witnessNoiseLaw : Measure ℝ := bernoulliMeasure (1 / 2 : ℝ) (-1 / 2 : ℝ) ⟨1 / 2, by norm_num⟩

/-- `witnessNoiseLaw` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureWitnessNoiseLaw : IsProbabilityMeasure witnessNoiseLaw := by
  rw [witnessNoiseLaw]; infer_instance

private lemma integral_witnessNoiseLaw : ∫ x, x ∂witnessNoiseLaw = 0 := by
  rw [witnessNoiseLaw, integral_bernoulliMeasure]; norm_num

private lemma memLp_witnessNoiseLaw : MemLp id 2 witnessNoiseLaw := by
  refine MemLp.of_bound aestronglyMeasurable_id (1 / 2) ?_
  rw [Filter.Eventually, mem_ae_iff]
  have hcompl : ({x : ℝ | ‖id x‖ ≤ 1 / 2})ᶜ = {x : ℝ | ¬ ‖id x‖ ≤ 1 / 2} := rfl
  have hmeas : MeasurableSet {x : ℝ | ¬ ‖id x‖ ≤ 1 / 2} :=
    (measurableSet_le measurable_id.norm measurable_const).compl
  rw [hcompl, witnessNoiseLaw, bernoulliMeasure_apply_of_notMem_of_notMem _ hmeas] <;> norm_num

private lemma variance_witnessNoiseLaw : variance id witnessNoiseLaw = 1 / 4 := by
  rw [variance_eq_integral aemeasurable_id]
  have hmean : witnessNoiseLaw[id] = 0 := integral_witnessNoiseLaw
  rw [hmean, witnessNoiseLaw, integral_bernoulliMeasure]; norm_num

/-- Concrete non-stationary interference MDP on `N = 3`, `T = 4`, and state space `Bool`. -/
def witnessModel : InterferenceModel 3 4 Bool where
  graph := witnessGraph
  transition i t u := resetMixtureKernel (1 / 2) (bernoulliMeasure true false
    (if u ⟨i, mem_neighborhood_self witnessGraph t i⟩ then ⟨3 / 4, by norm_num⟩
      else ⟨1 / 4, by norm_num⟩))
  isMarkov_transition _ _ _ := isMarkovKernel_resetMixtureKernel (by norm_num) (by norm_num) _
  outcomeMean i t s u := (if s then (1 / 4 : ℝ) else 0) +
    (if u ⟨i, mem_neighborhood_self witnessGraph t i⟩ then (1 / 2 : ℝ) else (1 / 4 : ℝ))
  measurable_outcomeMean _ _ _ := measurable_of_countable _
  outcomeMean_mem_Icc i t s u := by
    cases s <;> cases u ⟨i, mem_neighborhood_self witnessGraph t i⟩ <;>
      exact ⟨by norm_num, by norm_num⟩
  noiseLaw _ _ := witnessNoiseLaw
  isProb_noiseLaw _ _ := inferInstance
  noiseVarBound := 1 / 4
  noiseVarBound_nonneg := by norm_num
  memLp_noiseLaw _ _ := memLp_witnessNoiseLaw
  integral_noiseLaw_eq_zero _ _ := integral_witnessNoiseLaw
  variance_noiseLaw_le _ _ := variance_witnessNoiseLaw.le

private def witnessSetoid (k : Fin (4 / 2)) : Setoid (Fin 3) where
  r i j := witnessLocNat ⟨k.val * 2, by omega⟩ i = witnessLocNat ⟨k.val * 2, by omega⟩ j
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩

private instance instDecidableRelWitnessSetoid (k : Fin (4 / 2)) :
    DecidableRel (witnessSetoid k).r :=
  fun i j ↦ inferInstanceAs (Decidable (witnessLocNat _ i = witnessLocNat _ j))

/-- Concrete region-based vertical design on `N = 3`, `T = 4`, `ℓ = 2`: block `0` has parts
`{{0, 1}, {2}}`, and block `1` has parts `{{0}, {1, 2}}`. -/
def witnessDesign : VerticalDesign 3 4 2 where
  blockLen_pos := by decide
  blockLen_dvd := ⟨2, rfl⟩
  partition k := Finpartition.ofSetoid (witnessSetoid k)

private lemma mem_part_witnessDesign_iff (k : Fin (4 / 2)) (i j : Fin 3) :
    i ∈ (witnessDesign.partition k).part j ↔
      witnessLocNat ⟨k.val * 2, by omega⟩ j = witnessLocNat ⟨k.val * 2, by omega⟩ i := by
  change i ∈ (Finpartition.ofSetoid (witnessSetoid k)).part j ↔ _
  exact Finpartition.mem_part_ofSetoid_iff_rel

/-- `witnessDesign` is genuinely region-based with respect to `witnessLocations`. -/
theorem isRegionBased_witnessDesign : witnessDesign.IsRegionBased witnessLocations := fun k ↦
  ⟨⟨(· = ·), eq_equivalence⟩, fun i j ↦ by
    have hblk : witnessDesign.blockStart k = ⟨k.val * 2, by omega⟩ :=
      Fin.ext (witnessDesign.val_blockStart k)
    rw [mem_part_witnessDesign_iff, ← hblk]
    simp [witnessLocations, eq_comm]⟩

/-- `witnessModel` satisfies `IsRapidMixing` with mixing time `tMix = 2`. -/
theorem isRapidMixing_witnessModel : witnessModel.IsRapidMixing 2 := by
  refine witnessModel.isRapidMixing_of_dobrushinCoeff_le (by norm_num) fun i t u ↦ ?_
  let ν : Measure Bool := bernoulliMeasure true false
    (if u ⟨i, mem_neighborhood_self witnessGraph t i⟩ then ⟨3 / 4, by norm_num⟩
      else ⟨1 / 4, by norm_num⟩)
  have hdob : dobrushinCoeff (witnessModel.transition i t u) = 1 / 2 := by
    change dobrushinCoeff (resetMixtureKernel (1 / 2) ν) = 1 / 2
    rw [dobrushinCoeff_resetMixtureKernel (X := Bool) (ε := 1 / 2) (by norm_num) (by norm_num) ν]
    norm_num
  rw [hdob]; linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]

/-- Strict positivity of the global average treatment effect on `witnessModel` (`ATE > 0`). -/
theorem ate_witnessModel_pos : 0 < witnessModel.ate (Measure.dirac false) := by
  rw [InterferenceModel.ate_def]
  refine mul_pos (by norm_num) (Finset.sum_pos (fun i _ ↦ Finset.sum_pos (fun t _ ↦ ?_)
    univ_nonempty) univ_nonempty)
  rw [witnessModel.integral_outcome_dirac, witnessModel.integral_outcome_dirac]
  have hhi : (1 / 2 : ℝ) ≤ ∫ s, witnessModel.outcomeMean i t s
      (localTreatment witnessModel.graph (allTreatmentMatrix 3 4 true) t i)
      ∂((witnessModel.unitTransitionFromTo (allTreatmentMatrix 3 4 true) i 0 t.val) ∘ₘ
        Measure.dirac false) := by
    have hle : ∀ s : Bool, (1 / 2 : ℝ) ≤ witnessModel.outcomeMean i t s
        (localTreatment witnessModel.graph (allTreatmentMatrix 3 4 true) t i) := by
      intro s; cases s <;> simp [witnessModel]
    calc (1 / 2 : ℝ)
      _ = ∫ _, (1 / 2 : ℝ)
            ∂((witnessModel.unitTransitionFromTo (allTreatmentMatrix 3 4 true) i 0 t.val) ∘ₘ
              Measure.dirac false) := by rw [integral_const, probReal_univ, one_smul]
      _ ≤ _ := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by norm_num)
            (Integrable.of_finite) (ae_of_all _ hle)
  have hlo : ∫ s, witnessModel.outcomeMean i t s
      (localTreatment witnessModel.graph (allTreatmentMatrix 3 4 false) t i)
      ∂((witnessModel.unitTransitionFromTo (allTreatmentMatrix 3 4 false) i 0 t.val) ∘ₘ
        Measure.dirac false) < 1 / 2 := by
    rcases hk : t.val with _ | k
    · have ht0 : t = 0 := Fin.ext hk
      subst ht0
      change ∫ s, witnessModel.outcomeMean i 0 s
          (localTreatment witnessModel.graph (allTreatmentMatrix 3 4 false) 0 i)
          ∂((witnessModel.unitTransitionFromTo (allTreatmentMatrix 3 4 false) i 0 0) ∘ₘ
            Measure.dirac false) < 1 / 2
      rw [witnessModel.unitTransitionFromTo_self, Measure.id_comp, integral_dirac]
      simp [witnessModel]; norm_num
    · have hklt : k < 4 := by omega
      have hsucc := witnessModel.unitTransitionFromTo_succ_of_le
        (allTreatmentMatrix 3 4 false) i (Nat.zero_le k) hklt
      set μ₀ : Measure Bool :=
        (witnessModel.unitTransitionFromTo (allTreatmentMatrix 3 4 false) i 0 (k + 1)) ∘ₘ
          Measure.dirac false
      have hle : ∀ s : Bool, witnessModel.outcomeMean i t s
          (localTreatment witnessModel.graph (allTreatmentMatrix 3 4 false) t i) ≤
            (if s then (1 / 2 : ℝ) else (1 / 4 : ℝ)) := by
        intro s; cases s
        · simp [witnessModel]
        · simp [witnessModel]; norm_num
      have hint1 := integral_mono (μ := μ₀) (Integrable.of_finite) (Integrable.of_finite) hle
      have hpos_false : 0 < μ₀.real {false} := by
        rw [Measure.real, ENNReal.toReal_pos_iff]
        refine ⟨?_, measure_lt_top μ₀ _⟩
        have hμ₀_eq : μ₀ = resetMixtureKernel (1 / 2)
            (bernoulliMeasure true false ⟨1 / 4, by norm_num⟩) ∘ₘ
            ((witnessModel.unitTransitionFromTo (allTreatmentMatrix 3 4 false) i 0 k) ∘ₘ
              Measure.dirac false) := by
          simp only [μ₀]; rw [hsucc, ← Measure.comp_assoc]; rfl
        rw [hμ₀_eq, resetMixtureKernel_comp, _root_.add_apply, _root_.smul_apply,
          _root_.smul_apply, smul_eq_mul, smul_eq_mul, measure_univ, mul_one,
          bernoulliMeasure_apply_of_notMem_of_mem _
            (measurableSet_singleton false) (by decide) (Set.mem_singleton false)]
        exact lt_of_lt_of_le
          (by simp [unitInterval.symm, ← NNReal.coe_lt_coe]; norm_num) le_add_self
      have hsum : ∫ s : Bool, (if s then (1 / 2 : ℝ) else (1 / 4 : ℝ)) ∂μ₀ =
          (1 / 2 : ℝ) * μ₀.real {true} + (1 / 4 : ℝ) * μ₀.real {false} := by
        rw [integral_fintype (Integrable.of_finite (μ := μ₀))]; simp [mul_comm]
      have htot : μ₀.real {true} + μ₀.real {false} = 1 := by
        have hu : ({true, false} : Set Bool) = Set.univ := by ext b; cases b <;> simp
        have hd : Disjoint ({true} : Set Bool) {false} := by simp
        have hr := (measureReal_union hd (measurableSet_singleton false) (μ := μ₀)).symm
        rwa [Set.singleton_union, hu, probReal_univ] at hr
      linarith
  linarith

/-- Strict positivity of every exposure probability under `witnessModel` and `witnessDesign`. -/
theorem exposureProb_witness_pos (r : ℕ) (i : Fin 3) (t : Fin 4) (a : Bool) :
    0 < exposureProb witnessModel.graph witnessDesign.design r i t a :=
  witnessDesign.exposureProb_pos witnessModel.graph r i t a

private lemma cigRel_witness_zero_zero_one :
    cigRel witnessDesign witnessModel.graph 0 0 1 :=
  ⟨witnessDesign.spatialBlockOf 0 0, witnessDesign.spatialBlockOf_mem_parts 0 0,
    ⟨0, witnessDesign.blockStart_mem_timeBlock 0, 0, mem_neighborhood_self _ 0 0,
      witnessDesign.mem_spatialBlockOf_self 0 0⟩,
    ⟨0, witnessDesign.blockStart_mem_timeBlock 0, 0,
      mem_neighborhood_iff.mpr (Or.inr ⟨by decide, by norm_num [witnessLocations, witnessLocNat]⟩),
      witnessDesign.mem_spatialBlockOf_self 0 0⟩⟩

/-- Nontrivial cluster degree (`1 < CD_0(0)`) in block `0` of `witnessDesign`. -/
theorem one_lt_clusterDegree_witness_zero :
    1 < clusterDegree witnessDesign witnessModel.graph 0 0 := by
  classical
  rw [clusterDegree_def]
  have hcoe : ({i' : Fin 3 | cigRel witnessDesign witnessModel.graph 0 0 i'} : Set (Fin 3)) =
      ↑(univ.filter fun i' : Fin 3 ↦ cigRel witnessDesign witnessModel.graph 0 0 i') := by
    ext; simp
  rw [hcoe, Set.ncard_coe_finset]
  exact Finset.one_lt_card.mpr ⟨0, mem_filter.mpr ⟨mem_univ 0, cigRel_refl _ _ 0 0⟩,
    1, mem_filter.mpr ⟨mem_univ 1, cigRel_witness_zero_zero_one⟩, by decide⟩

private lemma witness_same_loc_of_mem_neighborhood {τ : Fin 4} {i j : Fin 3}
    (hj : j ∈ neighborhood witnessModel.graph τ i) :
    witnessLocNat τ j = witnessLocNat τ i := by
  rw [show witnessModel.graph = metricInterferenceGraph witnessLocations 1 from rfl,
    mem_neighborhood_metricInterferenceGraph_iff _ (by norm_num)] at hj
  by_contra hne
  have h01 : ∀ t : Fin 4, ∀ u v : Fin 3, witnessLocNat t v ≠ witnessLocNat t u →
      (witnessLocNat t u = 0 ∧ witnessLocNat t v = 10) ∨
        (witnessLocNat t u = 10 ∧ witnessLocNat t v = 0) := by decide
  rcases h01 τ i j hne with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
    norm_num [witnessLocations, hu, hv] at hj

private lemma witness_block1_absurd :
    ∀ (τ τ' : Fin 4) (i' j j' : Fin 3),
      2 ≤ τ.val → 2 ≤ τ'.val → i' ≠ 0 →
      witnessLocNat τ j = witnessLocNat τ 0 →
      witnessLocNat τ' j' = witnessLocNat τ' i' →
      witnessLocNat 2 j = witnessLocNat 2 j' → False := by decide

private lemma witness_block0_absurd :
    ∀ (τ τ' : Fin 4) (j j' : Fin 3),
      τ.val < 2 → τ'.val < 2 →
      witnessLocNat τ j = witnessLocNat τ 0 →
      witnessLocNat τ' j' = witnessLocNat τ' 2 →
      witnessLocNat 0 j' = witnessLocNat 0 j → False := by decide

private lemma not_cigRel_witness_block1_zero_any {i' : Fin 3} (hi' : i' ≠ 0) :
    ¬ cigRel witnessDesign witnessModel.graph 1 0 i' := by
  rintro ⟨B, hB, ⟨τ, hτ, j, hj, hjB⟩, ⟨τ', hτ', j', hj', hj'B⟩⟩
  have hBeq := ((witnessDesign.partition 1).part_eq_of_mem hB hjB).symm
  rw [hBeq, mem_part_witnessDesign_iff] at hj'B
  exact witness_block1_absurd τ τ' i' j j' ((witnessDesign.mem_timeBlock_iff_Ico).mp hτ).1
    ((witnessDesign.mem_timeBlock_iff_Ico).mp hτ').1 hi'
    (witness_same_loc_of_mem_neighborhood hj) (witness_same_loc_of_mem_neighborhood hj') hj'B

/-- Non-stationary interaction decay check: `0` and `1` interact in block `0` and separate in
block `1`, so `lastInteractionTime witnessDesign witnessModel.graph 0 1 3 = 2`. -/
theorem lastInteractionTime_witness_zero_one :
    lastInteractionTime witnessDesign witnessModel.graph 0 1 3 = 2 := by
  rw [lastInteractionTime_def]
  have hnot1 : ¬ cigRel witnessDesign witnessModel.graph 1 0 1 :=
    not_cigRel_witness_block1_zero_any (by decide)
  have hS : {k' : Fin (4 / 2) |
      k'.val ≤ (3 : Fin 4).val / 2 ∧ cigRel witnessDesign witnessModel.graph k' 0 1} = {0} := by
    ext ⟨kval, hklt⟩; interval_cases kval <;>
      simp only [Set.mem_ofPred, Set.mem_singleton_iff]
    · exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨by decide, cigRel_witness_zero_zero_one⟩⟩
    · exact ⟨fun h ↦ False.elim (hnot1 h.2), fun h ↦ by cases h⟩
  rw [hS, Set.image_singleton, csSup_singleton]; rfl

/-- Non-interaction check: `0` and `2` never share a cluster-neighbor in block `0` or block `1`, so
`lastInteractionTime witnessDesign witnessModel.graph 0 2 3 = 0`. -/
theorem lastInteractionTime_witness_zero_two :
    lastInteractionTime witnessDesign witnessModel.graph 0 2 3 = 0 := by
  rw [lastInteractionTime_def]
  have hnot0 : ¬ cigRel witnessDesign witnessModel.graph 0 0 2 := by
    rintro ⟨B, hB, ⟨τ, hτ, j, hj, hjB⟩, ⟨τ', hτ', j', hj', hj'B⟩⟩
    have hBeq := ((witnessDesign.partition 0).part_eq_of_mem hB hj'B).symm
    rw [hBeq, mem_part_witnessDesign_iff] at hjB
    exact witness_block0_absurd τ τ' j j' ((witnessDesign.mem_timeBlock_iff_Ico).mp hτ).2
      ((witnessDesign.mem_timeBlock_iff_Ico).mp hτ').2
      (witness_same_loc_of_mem_neighborhood hj) (witness_same_loc_of_mem_neighborhood hj') hjB
  have hnot1 : ¬ cigRel witnessDesign witnessModel.graph 1 0 2 :=
    not_cigRel_witness_block1_zero_any (by decide)
  have hS : {k' : Fin (4 / 2) |
      k'.val ≤ (3 : Fin 4).val / 2 ∧ cigRel witnessDesign witnessModel.graph k' 0 2} = ∅ := by
    ext ⟨kval, hklt⟩; interval_cases kval <;>
      simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
    · exact fun h ↦ hnot0 h.2
    · exact fun h ↦ hnot1 h.2
  rw [hS]; simp

/-- Concrete instantiation of `variance_htEstimator_le_of_avgClusterDegree` on the non-stationary
3-unit, 4-round model `witnessModel` and region-based design `witnessDesign`. -/
theorem witness_variance_htEstimator_le :
    let pMin : ℝ := (1 / 2 : ℝ) ^ (2 * maxClusterDegree witnessDesign witnessModel.graph)
    Var[htEstimator witnessModel witnessDesign.design 1;
        witnessModel.jointMeasure (Measure.dirac false) witnessDesign.design] ≤
      ((1 + witnessModel.noiseVarBound) / pMin ^ 2) *
        ((1 / ((3 : ℝ) * (4 : ℝ))) * (((2 + 1 : ℕ) : ℝ) ^ 2 / (2 : ℝ)) *
          avgClusterDegree witnessDesign witnessModel.graph + Real.exp (-(1 : ℝ) / 2)) := by
  simpa using variance_htEstimator_le_of_avgClusterDegree witnessModel (Measure.dirac false)
    witnessDesign isRapidMixing_witnessModel 1 (by positivity) fun i t ↦
      exposureProb_verticalDesign_ge_of_le witnessDesign witnessModel.graph (by decide) i t true

/-- Concrete instantiation of `htMSE_le_of_avgClusterDegree` on `witnessModel` and `witnessDesign`.
-/
theorem witness_htMSE_le :
    htMSE witnessModel (Measure.dirac false) witnessDesign.design 1 ≤
      4 * Real.exp (-2 * (1 : ℝ) / 2) +
        (1 + witnessModel.noiseVarBound) *
          (2 : ℝ) ^ (4 * maxClusterDegree witnessDesign witnessModel.graph) *
          ((1 / ((3 : ℝ) * (4 : ℝ))) * (((2 + 1 : ℕ) : ℝ) ^ 2 / (2 : ℝ)) *
            avgClusterDegree witnessDesign witnessModel.graph + Real.exp (-(1 : ℝ) / 2)) := by
  simpa using htMSE_le_of_avgClusterDegree witnessModel (Measure.dirac false) witnessDesign
    isRapidMixing_witnessModel 1 (by decide)

/-! ### Section 2: Logarithmic-Horizon Witnesses (`ℓ = r = 4`) -/

/-- Non-stationary interference graph on 2 units and 4 rounds: complete for `t < 2` and edgeless
for `t ≥ 2`. -/
def logWitnessGraph (t : Fin 4) : SimpleGraph (Fin 2) :=
  if t.val < 2 then ⊤ else ⊥

/-- Non-stationary 2-unit, 4-round model with `IsRapidMixing (1 / 2)` for verifying the
logarithmic-horizon hypothesis `2 * tMix * log (N * T) ≤ r ≤ ℓ ≤ c * tMix * log (N * T)`. -/
def logWitnessModel : InterferenceModel 2 4 Bool where
  graph := logWitnessGraph
  transition i t u := resetMixtureKernel (1 - Real.exp (-2))
    (Measure.dirac (u ⟨i, mem_neighborhood_self logWitnessGraph t i⟩))
  isMarkov_transition _ _ _ := by
    have hexp : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    exact isMarkovKernel_resetMixtureKernel (sub_nonneg.mpr hexp.le)
      (by linarith [(Real.exp_pos (-2 : ℝ))]) _
  outcomeMean i t s u :=
    (if s then (1 / 2 : ℝ) else 0) +
      (if u ⟨i, mem_neighborhood_self logWitnessGraph t i⟩ then (1 / 2 : ℝ) else 0)
  measurable_outcomeMean _ _ _ := measurable_of_countable _
  outcomeMean_mem_Icc i t s u := by
    cases s <;> cases u ⟨i, mem_neighborhood_self logWitnessGraph t i⟩ <;>
      exact ⟨by norm_num, by norm_num⟩
  noiseLaw _ _ := Measure.dirac 0
  isProb_noiseLaw _ _ := inferInstance
  noiseVarBound := 0
  noiseVarBound_nonneg := le_rfl
  memLp_noiseLaw _ _ := memLp_dirac (by simp)
  integral_noiseLaw_eq_zero _ _ := by simp
  variance_noiseLaw_le _ _ := by simp

/-- Single-block vertical design on `N = 2`, `T = 4`, `ℓ = 4`. -/
def logWitnessDesign : VerticalDesign 2 4 4 where
  blockLen_pos := by decide
  blockLen_dvd := ⟨1, rfl⟩
  partition _ := ⊤

/-- Joint-satisfiability witness for `htMSE_le_logHorizon`: non-stationary 2-unit, 4-round model
(`ℓ = r = 4`, `tMix = 1 / 2`, `c = 4`) satisfying `logWitnessModel.IsRapidMixing (1 / 2)` and
`2 * (1 / 2) * log 8 ≤ 4 ≤ 4 * (1 / 2 * log 8)`. -/
theorem exists_nonstationary_logHorizon_htMSE_le :
    logWitnessModel.IsRapidMixing (1 / 2) ∧
      2 * (1 / 2 : ℝ) * Real.log ((2 : ℝ) * (4 : ℝ)) ≤ (4 : ℕ) ∧
      ((4 : ℕ) : ℝ) ≤ 4 * ((1 / 2 : ℝ) * Real.log ((2 : ℝ) * (4 : ℝ))) ∧
      htMSE logWitnessModel (Measure.dirac false) logWitnessDesign.design 4 ≤
        (9 * 4) * (1 + logWitnessModel.noiseVarBound) *
          (((1 / 2 : ℝ) * Real.log ((2 : ℝ) * (4 : ℝ))) / ((2 : ℝ) * (4 : ℝ))) *
          (2 : ℝ) ^ (4 * maxClusterDegree logWitnessDesign logWitnessModel.graph) *
          avgClusterDegree logWitnessDesign logWitnessModel.graph := by
  have hm : logWitnessModel.IsRapidMixing (1 / 2) := by
    refine logWitnessModel.isRapidMixing_of_dobrushinCoeff_le (by norm_num) fun i t u ↦ ?_
    have hexp : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hdob := dobrushinCoeff_resetMixtureKernel (X := Bool) (ε := 1 - Real.exp (-2))
      (sub_nonneg.mpr hexp.le) (by linarith [(Real.exp_pos (-2 : ℝ))])
      (Measure.dirac (u ⟨i, mem_neighborhood_self logWitnessGraph t i⟩))
    change dobrushinCoeff (resetMixtureKernel (1 - Real.exp (-2))
      (Measure.dirac (u ⟨i, mem_neighborhood_self logWitnessGraph t i⟩))) ≤
      Real.exp (-1 / (1 / 2))
    rw [hdob]
    have heq1 : 1 - (1 - Real.exp (-2)) = Real.exp (-2) := by ring
    have heq2 : (-1 : ℝ) / (1 / 2) = -2 := by norm_num
    rw [heq1, heq2]
  have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have hexp4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by
    rw [← Real.exp_add]; norm_num
  have hlog8_lo : 2 < Real.log ((2 : ℝ) * (4 : ℝ)) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have h1 := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos (1 : ℝ)]
  have hlog8_hi : Real.log ((2 : ℝ) * (4 : ℝ)) ≤ 4 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h1 := Real.exp_one_gt_d9
    have hexp2_lo : 7 < Real.exp 2 := by nlinarith
    nlinarith
  have hlog : 2 * (1 / 2 : ℝ) * Real.log ((2 : ℝ) * (4 : ℝ)) ≤ (4 : ℕ) := by
    norm_num at hlog8_hi ⊢; linarith
  have hℓ : ((4 : ℕ) : ℝ) ≤ 4 * ((1 / 2 : ℝ) * Real.log ((2 : ℝ) * (4 : ℝ))) := by
    norm_num at hlog8_lo ⊢; linarith
  exact ⟨hm, hlog, hℓ,
    htMSE_le_logHorizon logWitnessModel (Measure.dirac false) logWitnessDesign hm 4 le_rfl
      (by decide) (by decide) hlog hℓ⟩

/-- Non-stationary 2-unit, 4-round model with mixing time `tMix = 2 / Real.log 8`, inhabiting the
exact equality `ℓ = r = 2 * tMix * Real.log (N * T)` at `ℓ = r = 4`. -/
def exactLogWitnessModel : InterferenceModel 2 4 Bool where
  graph := logWitnessGraph
  transition i t u :=
    resetMixtureKernel (1 - Real.exp (-1 / (2 / Real.log ((2 : ℝ) * (4 : ℝ)))))
      (Measure.dirac (u ⟨i, mem_neighborhood_self logWitnessGraph t i⟩))
  isMarkov_transition _ _ _ := by
    have hlog_pos : 0 < Real.log ((2 : ℝ) * (4 : ℝ)) := Real.log_pos (by norm_num)
    have htMix_pos : 0 < 2 / Real.log ((2 : ℝ) * (4 : ℝ)) := div_pos (by norm_num) hlog_pos
    have hexp : Real.exp (-1 / (2 / Real.log ((2 : ℝ) * (4 : ℝ)))) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) htMix_pos)
    exact isMarkovKernel_resetMixtureKernel (sub_nonneg.mpr hexp.le)
      (by linarith [Real.exp_pos (-1 / (2 / Real.log ((2 : ℝ) * (4 : ℝ))))]) _
  outcomeMean := logWitnessModel.outcomeMean
  measurable_outcomeMean := logWitnessModel.measurable_outcomeMean
  outcomeMean_mem_Icc := logWitnessModel.outcomeMean_mem_Icc
  noiseLaw _ _ := witnessNoiseLaw
  isProb_noiseLaw _ _ := inferInstance
  noiseVarBound := 1 / 4
  noiseVarBound_nonneg := by norm_num
  memLp_noiseLaw _ _ := memLp_witnessNoiseLaw
  integral_noiseLaw_eq_zero _ _ := integral_witnessNoiseLaw
  variance_noiseLaw_le _ _ := variance_witnessNoiseLaw.le

/-- Joint-satisfiability witness for the exact `ℓ = r = 2 * tMix * log (N * T)` variance and MSE
theorems `variance_htEstimator_le_of_eq_two_mul_log` and `htMSE_le_of_eq_two_mul_log`. -/
theorem exists_nonstationary_exact_log_htMSE_le :
    let tMix : ℝ := 2 / Real.log ((2 : ℝ) * (4 : ℝ))
    exactLogWitnessModel.IsRapidMixing tMix ∧
      ((4 : ℕ) : ℝ) = 2 * tMix * Real.log ((2 : ℝ) * (4 : ℝ)) ∧
      htMSE exactLogWitnessModel (Measure.dirac false) logWitnessDesign.design 4 ≤
        18 * (1 + exactLogWitnessModel.noiseVarBound) *
          ((tMix * Real.log ((2 : ℝ) * (4 : ℝ))) / ((2 : ℝ) * (4 : ℝ))) *
          (2 : ℝ) ^ (4 * maxClusterDegree logWitnessDesign exactLogWitnessModel.graph) *
          avgClusterDegree logWitnessDesign exactLogWitnessModel.graph := by
  set tMix : ℝ := 2 / Real.log ((2 : ℝ) * (4 : ℝ))
  have hlog_pos : 0 < Real.log ((2 : ℝ) * (4 : ℝ)) := Real.log_pos (by norm_num)
  have htMix_pos : 0 < tMix := div_pos (by norm_num) hlog_pos
  have hm : exactLogWitnessModel.IsRapidMixing tMix := by
    refine exactLogWitnessModel.isRapidMixing_of_dobrushinCoeff_le htMix_pos fun i t u ↦ ?_
    have hexp : Real.exp (-1 / tMix) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) htMix_pos)
    have hdob := dobrushinCoeff_resetMixtureKernel (X := Bool) (ε := 1 - Real.exp (-1 / tMix))
      (sub_nonneg.mpr hexp.le) (by linarith [Real.exp_pos (-1 / tMix)])
      (Measure.dirac (u ⟨i, mem_neighborhood_self logWitnessGraph t i⟩))
    change dobrushinCoeff (resetMixtureKernel (1 - Real.exp (-1 / tMix))
      (Measure.dirac (u ⟨i, mem_neighborhood_self logWitnessGraph t i⟩))) ≤
      Real.exp (-1 / tMix)
    rw [hdob]; linarith
  have hr_eq : ((4 : ℕ) : ℝ) = 2 * tMix * Real.log ((2 : ℝ) * (4 : ℝ)) := by
    dsimp [tMix]
    field_simp [hlog_pos.ne']
    norm_num
  exact ⟨hm, hr_eq,
    htMSE_le_of_eq_two_mul_log exactLogWitnessModel (Measure.dirac false) logWitnessDesign hm 4
      rfl hr_eq⟩

end Papers.arxiv_2511_06685

end
end
