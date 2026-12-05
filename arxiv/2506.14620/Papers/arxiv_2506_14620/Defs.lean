module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Bernard Bonnéry, Julien Jamme,
   "Differential Privacy and Survey Sampling", arXiv:2506.14620,
   https://arxiv.org/abs/2506.14620v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Statistics.SurveySampling.DesignCovariance
public import PaperLib.Statistics.SurveySampling.HorvitzThompson
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Probability.Distributions.Laplace.Basic

/-!
# Definitions for Differential Privacy and Survey Sampling

Core statistical framework and differential privacy definitions from Section 1 of Bonnéry and
Jamme (*Differential Privacy and Survey Sampling*, `arXiv:2506.14620`): finite populations,
characteristic domains, without-replacement sampling plans, inclusion probabilities, survey
observations, Horvitz–Thompson estimators, $(\epsilon, \delta)$-differential privacy profiles,
Laplace-perturbed Horvitz–Thompson densities and laws, and conditional differential privacy
given the sample.

## Main declarations

* `Papers.arxiv_2506_14620.totalChar`, `Papers.arxiv_2506_14620.characteristicDomain`.
* `Papers.arxiv_2506_14620.IsSamplingPlan`,
  `Papers.arxiv_2506_14620.isSamplingPlan_iff_isProbDist`,
  `Papers.arxiv_2506_14620.planMeasure`,
  `Papers.arxiv_2506_14620.planMeasure_eq_toPMF_toMeasure`,
  `Papers.arxiv_2506_14620.inclProb₁`, `Papers.arxiv_2506_14620.inclProb₁_def`,
  `Papers.arxiv_2506_14620.inclProb₂`, `Papers.arxiv_2506_14620.inclProb₂_def`,
  `Papers.arxiv_2506_14620.inclProb₂_eq_secondOrderInclusionProb`,
  `Papers.arxiv_2506_14620.inclProb₃`, `Papers.arxiv_2506_14620.inclProb₃_def`,
  `Papers.arxiv_2506_14620.nonInclProb`.
* `Papers.arxiv_2506_14620.SurveyObs`, `Papers.arxiv_2506_14620.surveyObs`,
  `Papers.arxiv_2506_14620.surveyObsLaw`, `Papers.arxiv_2506_14620.htEstimator`,
  `Papers.arxiv_2506_14620.htEstimatorLeaveOne`.
* `Papers.arxiv_2506_14620.adjacentPairs`, `Papers.arxiv_2506_14620.adjacentPairs_def`,
  `Papers.arxiv_2506_14620.adjacentTotals`, `Papers.arxiv_2506_14620.adjacentTotals_def`,
  `Papers.arxiv_2506_14620.ApproxDPAt`, `Papers.arxiv_2506_14620.ApproxDP`,
  `Papers.arxiv_2506_14620.minDeltaPair`, `Papers.arxiv_2506_14620.minDeltaPair_def`,
  `Papers.arxiv_2506_14620.minDelta`, `Papers.arxiv_2506_14620.minDelta_def`,
  `Papers.arxiv_2506_14620.minEpsPair`, `Papers.arxiv_2506_14620.minEpsPair_def`,
  `Papers.arxiv_2506_14620.minEps`, `Papers.arxiv_2506_14620.minEps_def`,
  `Papers.arxiv_2506_14620.minNoiseScale`, `Papers.arxiv_2506_14620.minNoiseScale_def`,
  `Papers.arxiv_2506_14620.approxDPAt_iff_minDeltaPair_le`,
  `Papers.arxiv_2506_14620.minEpsPair_eq_sInf_minDeltaPair_le`,
  `Papers.arxiv_2506_14620.minEps_eq_sInf_minDelta_le`,
  `Papers.arxiv_2506_14620.strict_lt_zero_minDeltaPair_empty`,
  `Papers.arxiv_2506_14620.minNoiseScale_eq_zero_of_approxDP_zero`.
* `Papers.arxiv_2506_14620.laplaceKernelDensity`,
  `Papers.arxiv_2506_14620.perturbedHTDensity`,
  `Papers.arxiv_2506_14620.perturbedHTSupport`,
  `Papers.arxiv_2506_14620.perturbedHTMeasure`,
  `Papers.arxiv_2506_14620.hockeyStickAt`,
  `Papers.arxiv_2506_14620.privacyLossEvent`, `Papers.arxiv_2506_14620.privacyLossEvent_def`,
  `Papers.arxiv_2506_14620.ConditionalSampleDP`,
  `Papers.arxiv_2506_14620.conditionalSampleDP_def`.
-/

@[expose] public section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2506_14620

/-! ### 1. Population and individual characteristics -/

/-- Population total `t(x) = ∑_{i ∈ U} x_i` of a characteristic vector `x : U → ℝ`. -/
def totalChar {U : Type*} [Fintype U] (x : U → ℝ) : ℝ :=
  ∑ i : U, x i

/-- Definitional unfolding of `totalChar`. -/
theorem totalChar_def {U : Type*} [Fintype U] (x : U → ℝ) :
    totalChar x = ∑ i : U, x i := rfl

/-- Domain `X = {x ∈ X₁^U : t(x) ∈ [m_t, M_t]}` of admissible population vectors. -/
def characteristicDomain {U : Type*} [Fintype U] (X₁ : Set ℝ) (m_t M_t : ℝ) : Set (U → ℝ) :=
  {x | (∀ i : U, x i ∈ X₁) ∧ totalChar x ∈ Set.Icc m_t M_t}

/-- Definitional unfolding of `characteristicDomain`. -/
theorem characteristicDomain_def {U : Type*} [Fintype U] (X₁ : Set ℝ) (m_t M_t : ℝ) :
    characteristicDomain (U := U) X₁ m_t M_t =
      {x | (∀ i : U, x i ∈ X₁) ∧ totalChar x ∈ Set.Icc m_t M_t} := rfl

/-- Membership characterization for `characteristicDomain`. -/
@[simp, grind =]
theorem mem_characteristicDomain_iff {U : Type*} [Fintype U] {X₁ : Set ℝ} {m_t M_t : ℝ}
    {x : U → ℝ} :
    x ∈ characteristicDomain X₁ m_t M_t ↔
      (∀ i : U, x i ∈ X₁) ∧ totalChar x ∈ Set.Icc m_t M_t := Iff.rfl

/-! ### 2. Sampling plans, inclusion probabilities, and survey data -/

/-- A without-replacement sampling plan `p : Finset U → ℝ` on a finite population `U`: every subset
`s ⊆ U` has nonnegative probability `p s` and `∑_{s ⊆ U} p s = 1`. -/
abbrev IsSamplingPlan {U : Type*} [Fintype U] (p : Finset U → ℝ) : Prop :=
  ProbabilityTheory.IsProbDist p

/-- Definitional unfolding of `IsSamplingPlan`. -/
theorem isSamplingPlan_def {U : Type*} [Fintype U] (p : Finset U → ℝ) :
    IsSamplingPlan p = ((∀ s : Finset U, 0 ≤ p s) ∧ ∑ s : Finset U, p s = 1) := rfl

/-- Characterization of `IsSamplingPlan`. -/
@[grind =]
theorem isSamplingPlan_iff {U : Type*} [Fintype U] {p : Finset U → ℝ} :
    IsSamplingPlan p ↔ (∀ s : Finset U, 0 ≤ p s) ∧ ∑ s : Finset U, p s = 1 := Iff.rfl

/-- Equivalence between `IsSamplingPlan p` and `ProbabilityTheory.IsProbDist p`. -/
theorem isSamplingPlan_iff_isProbDist {U : Type*} [Fintype U] {p : Finset U → ℝ} :
    IsSamplingPlan p ↔ ProbabilityTheory.IsProbDist p := Iff.rfl

theorem IsSamplingPlan.nonneg {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) (s : Finset U) : 0 ≤ p s := hp.1 s

theorem IsSamplingPlan.sum_eq_one {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) : ∑ s : Finset U, p s = 1 := hp.2

theorem IsSamplingPlan.le_one {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) (s : Finset U) : p s ≤ 1 := by
  calc p s ≤ ∑ t : Finset U, p t :=
        Finset.single_le_sum (fun t _ ↦ hp.1 t) (Finset.mem_univ s)
    _ = 1 := hp.2

/-- Discrete probability measure on `Finset U` induced by a sampling plan `p`. -/
noncomputable def planMeasure {U : Type*} [Fintype U] (p : Finset U → ℝ) : Measure (Finset U) :=
  ∑ s : Finset U, ENNReal.ofReal (p s) • Measure.dirac s

/-- Definitional unfolding of `planMeasure`. -/
theorem planMeasure_def {U : Type*} [Fintype U] (p : Finset U → ℝ) :
    planMeasure p = ∑ s : Finset U, ENNReal.ofReal (p s) • Measure.dirac s := rfl

theorem planMeasure_apply {U : Type*} [Fintype U] (p : Finset U → ℝ) (A : Set (Finset U)) :
    planMeasure p A = ∑ s : Finset U, ENNReal.ofReal (p s) * A.indicator 1 s := by
  classical
  simp [planMeasure_def]

theorem isProbabilityMeasure_planMeasure {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) : IsProbabilityMeasure (planMeasure p) := by
  refine ⟨?_⟩
  rw [planMeasure_apply]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ hp.1 s), hp.2, ENNReal.ofReal_one]

theorem planMeasure_real_apply {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) (A : Set (Finset U)) :
    (planMeasure p).real A = ∑ s : Finset U, A.indicator p s := by
  classical
  rw [Measure.real, planMeasure_apply, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hs : s ∈ A
    · simp [hs, ENNReal.toReal_ofReal (hp.1 s)]
    · simp [hs]
  · intro s _
    by_cases hs : s ∈ A <;> simp [hs]

theorem planMeasure_real_singleton {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) (s : Finset U) :
    (planMeasure p).real {s} = p s := by
  classical
  rw [planMeasure_real_apply hp]
  simp

/-- Bridge equating `planMeasure p` with `hp.toPMF.toMeasure`. -/
theorem planMeasure_eq_toPMF_toMeasure {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) : planMeasure p = hp.toPMF.toMeasure := by
  classical
  ext A _
  rw [planMeasure_apply, PMF.toMeasure_apply_fintype]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : s ∈ A <;> simp [hs, hp.toPMF_apply]

/-- First-order inclusion probability `p_i = ∑_{s ∋ i} p(s)`. -/
noncomputable def inclProb₁ {U : Type*} [Fintype U] (p : Finset U → ℝ) (i : U) : ℝ :=
  ∑ s ∈ @Finset.filter (Finset U) (fun s ↦ i ∈ s) (Classical.decPred _) Finset.univ, p s

/-- Definitional unfolding of `inclProb₁`. -/
theorem inclProb₁_def {U : Type*} [Fintype U] (p : Finset U → ℝ) (i : U) :
    inclProb₁ p i = ∑ s ∈ @Finset.filter (Finset U) (fun s ↦ i ∈ s)
      (Classical.decPred _) Finset.univ, p s := rfl

theorem inclProb₁_nonneg {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) (i : U) : 0 ≤ inclProb₁ p i :=
  Finset.sum_nonneg fun s _ ↦ hp.1 s

theorem inclProb₁_le_one {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) (i : U) : inclProb₁ p i ≤ 1 := by
  rw [inclProb₁_def, ← hp.2]
  exact Finset.sum_le_univ_sum_of_nonneg hp.1

/-- Bridge equating `inclProb₁ p i` with `ProbabilityTheory.inclusionProb (planMeasure p) id i`. -/
theorem inclProb₁_eq_inclusionProb {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) (i : U) :
    inclProb₁ p i = ProbabilityTheory.inclusionProb (planMeasure p) id i := by
  rw [ProbabilityTheory.inclusionProb_def, planMeasure_real_apply hp, inclProb₁_def,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : i ∈ s <;> simp [hs]

/-- Second-order inclusion probability `p_{i, j} = ∑_{s ⊇ {i, j}} p(s)`. -/
noncomputable def inclProb₂ {U : Type*} [Fintype U] (p : Finset U → ℝ) (i j : U) : ℝ :=
  ∑ s ∈ @Finset.filter (Finset U) (fun s ↦ i ∈ s ∧ j ∈ s)
    (Classical.decPred _) Finset.univ, p s

/-- Definitional unfolding of `inclProb₂`. -/
theorem inclProb₂_def {U : Type*} [Fintype U] (p : Finset U → ℝ) (i j : U) :
    inclProb₂ p i j = ∑ s ∈ @Finset.filter (Finset U) (fun s ↦ i ∈ s ∧ j ∈ s)
      (Classical.decPred _) Finset.univ, p s := rfl

/-- Bridge equating `inclProb₂ p i j` with
`ProbabilityTheory.secondOrderInclusionProb (planMeasure p) id i j`. -/
theorem inclProb₂_eq_secondOrderInclusionProb {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) (i j : U) :
    inclProb₂ p i j = ProbabilityTheory.secondOrderInclusionProb (planMeasure p) id i j := by
  rw [ProbabilityTheory.secondOrderInclusionProb_apply, planMeasure_real_apply hp, inclProb₂_def,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : i ∈ s ∧ j ∈ s <;> simp [hs]

/-- Third-order inclusion probability `p_{i, j, ℓ} = ∑_{s ⊇ {i, j, ℓ}} p(s)`. -/
noncomputable def inclProb₃ {U : Type*} [Fintype U] (p : Finset U → ℝ) (i j ℓ : U) : ℝ :=
  ∑ s ∈ @Finset.filter (Finset U) (fun s ↦ i ∈ s ∧ j ∈ s ∧ ℓ ∈ s)
    (Classical.decPred _) Finset.univ, p s

/-- Definitional unfolding of `inclProb₃`. -/
theorem inclProb₃_def {U : Type*} [Fintype U] (p : Finset U → ℝ) (i j ℓ : U) :
    inclProb₃ p i j ℓ = ∑ s ∈ @Finset.filter (Finset U) (fun s ↦ i ∈ s ∧ j ∈ s ∧ ℓ ∈ s)
      (Classical.decPred _) Finset.univ, p s := rfl

/-- Non-inclusion probability `p_{-i} = 1 - p_i`. -/
noncomputable def nonInclProb {U : Type*} [Fintype U] (p : Finset U → ℝ) (i : U) : ℝ :=
  1 - inclProb₁ p i

/-- Definitional unfolding of `nonInclProb`. -/
theorem nonInclProb_def {U : Type*} [Fintype U] (p : Finset U → ℝ) (i : U) :
    nonInclProb p i = 1 - inclProb₁ p i := rfl

theorem nonInclProb_eq_sum_notMem {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) (i : U) :
    nonInclProb p i = ∑ s ∈ @Finset.filter (Finset U) (fun s ↦ i ∉ s)
      (Classical.decPred _) Finset.univ, p s := by
  classical
  rw [nonInclProb_def, inclProb₁_def, ← hp.2]
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset U))
    (fun s : Finset U ↦ i ∈ s) p
  have h1 : (@Finset.filter (Finset U) (fun s ↦ i ∈ s)
      (Classical.decPred _) Finset.univ).sum p =
      (Finset.univ.filter fun s : Finset U ↦ i ∈ s).sum p := by
    refine Finset.sum_congr (by ext s; simp) fun _ _ ↦ rfl
  have h2 : (@Finset.filter (Finset U) (fun s ↦ i ∉ s)
      (Classical.decPred _) Finset.univ).sum p =
      (Finset.univ.filter fun s : Finset U ↦ i ∉ s).sum p := by
    refine Finset.sum_congr (by ext s; simp) fun _ _ ↦ rfl
  linarith

/-- Type of labeled survey observations `(s, (x_i)_{i ∈ s})`. -/
abbrev SurveyObs (U : Type*) := Σ s : Finset U, (s → ℝ)

/-- Survey observation map `obs_x(s) = (s, (x_i)_{i ∈ s})`. -/
def surveyObs {U : Type*} (x : U → ℝ) (s : Finset U) : SurveyObs U :=
  ⟨s, fun i ↦ x i.1⟩

/-- Definitional unfolding of `surveyObs`. -/
theorem surveyObs_def {U : Type*} (x : U → ℝ) (s : Finset U) :
    surveyObs x s = ⟨s, fun i ↦ x i.1⟩ := rfl

theorem surveyObs_eq_of_notMem_update {U : Type*} [DecidableEq U] (x : U → ℝ)
    {i : U} (v : ℝ) {s : Finset U} (hs : i ∉ s) :
    surveyObs (Function.update x i v) s = surveyObs x s := by
  rw [surveyObs_def, surveyObs_def]
  congr 1
  ext ⟨j, hj⟩
  have hne : j ≠ i := fun h ↦ hs (h ▸ hj)
  exact Function.update_of_ne hne v x

/-- Induced distribution `p^{obs_x}` of `obs_x(S)` under sampling plan `p`. -/
noncomputable def surveyObsLaw {U : Type*} [Fintype U] (p : Finset U → ℝ) (x : U → ℝ) :
    Measure (SurveyObs U) :=
  (planMeasure p).map (surveyObs x)

/-- Definitional unfolding of `surveyObsLaw`. -/
theorem surveyObsLaw_def {U : Type*} [Fintype U] (p : Finset U → ℝ) (x : U → ℝ) :
    surveyObsLaw p x = (planMeasure p).map (surveyObs x) := rfl

theorem surveyObsLaw_real_apply {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) (x : U → ℝ) {A : Set (SurveyObs U)} (hA : MeasurableSet A) :
    (surveyObsLaw p x).real A = ∑ s ∈ @Finset.filter (Finset U) (fun s ↦ surveyObs x s ∈ A)
      (Classical.decPred _) Finset.univ, p s := by
  rw [surveyObsLaw_def, Measure.real,
    Measure.map_apply Measurable.of_discrete hA,
    ← Measure.real, planMeasure_real_apply hp, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : surveyObs x s ∈ A <;> simp [hs]

/-- Horvitz–Thompson estimator `t̂(x, s) = ∑_{i ∈ s} x_i / p_i`. -/
noncomputable def htEstimator {U : Type*} [Fintype U] (p : Finset U → ℝ) (x : U → ℝ)
    (s : Finset U) : ℝ :=
  ∑ i ∈ s, x i / inclProb₁ p i

/-- Definitional unfolding of `htEstimator`. -/
theorem htEstimator_def {U : Type*} [Fintype U] (p : Finset U → ℝ) (x : U → ℝ) (s : Finset U) :
    htEstimator p x s = ∑ i ∈ s, x i / inclProb₁ p i := rfl

/-- Bridge equating `htEstimator p x s` with
`ProbabilityTheory.horvitzThompsonEst (planMeasure p) id x s`. -/
theorem htEstimator_eq_horvitzThompsonEst {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) (x : U → ℝ) (s : Finset U) :
    htEstimator p x s = ProbabilityTheory.horvitzThompsonEst (planMeasure p) id x s := by
  rw [htEstimator_def, ProbabilityTheory.horvitzThompsonEst_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← inclProb₁_eq_inclusionProb hp i, div_eq_mul_inv, mul_comm]

/-- Leave-`i`-out Horvitz–Thompson estimator `t̂_{-i}(x, s) = ∑_{j ∈ s \ {i}} x_j / p_j`. -/
noncomputable def htEstimatorLeaveOne {U : Type*} [Fintype U] [DecidableEq U] (p : Finset U → ℝ)
    (x : U → ℝ) (i : U) (s : Finset U) : ℝ :=
  ∑ j ∈ s.erase i, x j / inclProb₁ p j

/-- Definitional unfolding of `htEstimatorLeaveOne`. -/
theorem htEstimatorLeaveOne_def {U : Type*} [Fintype U] [DecidableEq U] (p : Finset U → ℝ)
    (x : U → ℝ) (i : U) (s : Finset U) :
    htEstimatorLeaveOne p x i s = ∑ j ∈ s.erase i, x j / inclProb₁ p j := rfl

theorem htEstimator_eq_add_of_mem {U : Type*} [Fintype U] [DecidableEq U] (p : Finset U → ℝ)
    (x : U → ℝ) {i : U} {s : Finset U} (hs : i ∈ s) :
    htEstimator p x s = htEstimatorLeaveOne p x i s + x i / inclProb₁ p i := by
  rw [htEstimator_def, htEstimatorLeaveOne_def, ← Finset.sum_erase_add s _ hs]

theorem htEstimator_eq_of_notMem {U : Type*} [Fintype U] [DecidableEq U] (p : Finset U → ℝ)
    (x : U → ℝ) {i : U} {s : Finset U} (hs : i ∉ s) :
    htEstimator p x s = htEstimatorLeaveOne p x i s := by
  rw [htEstimator_def, htEstimatorLeaveOne_def, Finset.erase_eq_of_notMem hs]

theorem htEstimatorLeaveOne_update_self {U : Type*} [Fintype U] [DecidableEq U]
    (p : Finset U → ℝ) (x : U → ℝ) (i : U) (v : ℝ) (s : Finset U) :
    htEstimatorLeaveOne p (Function.update x i v) i s = htEstimatorLeaveOne p x i s := by
  rw [htEstimatorLeaveOne_def, htEstimatorLeaveOne_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem htEstimator_eq_of_notMem_update {U : Type*} [Fintype U] [DecidableEq U]
    (p : Finset U → ℝ) (x : U → ℝ) {i : U} (v : ℝ) {s : Finset U} (hs : i ∉ s) :
    htEstimator p (Function.update x i v) s = htEstimator p x s := by
  rw [htEstimator_eq_of_notMem p _ hs, htEstimator_eq_of_notMem p _ hs,
    htEstimatorLeaveOne_update_self]

/-! ### 3. Differential privacy definitions and privacy profiles -/

/-- Set `H₁(X) = {(x, x') ∈ X × X : H(x, x') ≤ 1}` of adjacent population vectors. -/
def adjacentPairs {U : Type*} [Fintype U] (X : Set (U → ℝ)) :
    Set ((U → ℝ) × (U → ℝ)) :=
  {q | q.1 ∈ X ∧ q.2 ∈ X ∧ hammingDist q.1 q.2 ≤ 1}

/-- Definitional unfolding of `adjacentPairs`. -/
theorem adjacentPairs_def {U : Type*} [Fintype U] (X : Set (U → ℝ)) :
    adjacentPairs X = {q | q.1 ∈ X ∧ q.2 ∈ X ∧ hammingDist q.1 q.2 ≤ 1} := rfl

/-- Set `H₁^t(X) = {(t(x), t(x')) : (x, x') ∈ H₁(X)}` of adjacent population totals. -/
def adjacentTotals {U : Type*} [Fintype U] (X : Set (U → ℝ)) : Set (ℝ × ℝ) :=
  {r | ∃ q ∈ adjacentPairs X, r = (totalChar q.1, totalChar q.2)}

/-- Definitional unfolding of `adjacentTotals`. -/
theorem adjacentTotals_def {U : Type*} [Fintype U] (X : Set (U → ℝ)) :
    adjacentTotals X = {r | ∃ q ∈ adjacentPairs X, r = (totalChar q.1, totalChar q.2)} := rfl

/-- One-sided `(ε, δ)`-indistinguishability condition `DP_{Z, X}(ε, δ, x, x')`. -/
def ApproxDPAt {D Ω : Type*} [MeasurableSpace Ω] (law : D → Measure Ω)
    (ε δ : ℝ) (x x' : D) : Prop :=
  ∀ A : Set Ω, MeasurableSet A → (law x).real A ≤ Real.exp ε * (law x').real A + δ

/-- Definitional unfolding of `ApproxDPAt`. -/
theorem approxDPAt_def {D Ω : Type*} [MeasurableSpace Ω] (law : D → Measure Ω)
    (ε δ : ℝ) (x x' : D) :
    ApproxDPAt law ε δ x x' =
      (∀ A : Set Ω, MeasurableSet A → (law x).real A ≤ Real.exp ε * (law x').real A + δ) := rfl

/-- Bridge connecting `ApproxDPAt` and symmetry to `InformationTheory.IsApproxIndistinguishable`. -/
theorem approxDPAt_and_symm_iff_isApproxIndistinguishable {D Ω : Type*} [MeasurableSpace Ω]
    {law : D → Measure Ω} (x x' : D) [IsFiniteMeasure (law x)] [IsFiniteMeasure (law x')]
    (ε δ : ℝ) :
    (ApproxDPAt law ε δ x x' ∧ ApproxDPAt law ε δ x' x) ↔
      InformationTheory.IsApproxIndistinguishable ε δ (law x) (law x') := by
  rw [InformationTheory.isApproxIndistinguishable_iff_forall]
  constructor
  · rintro ⟨h1, h2⟩ A hA
    exact ⟨h1 A hA, h2 A hA⟩
  · intro h
    exact ⟨fun A hA ↦ (h A hA).1, fun A hA ↦ (h A hA).2⟩

/-- `(ε, δ)`-differential privacy `DP_{Z, X}(ε, δ)` over domain `X`. -/
def ApproxDP {U Ω : Type*} [Fintype U] [MeasurableSpace Ω]
    (X : Set (U → ℝ)) (law : (U → ℝ) → Measure Ω) (ε δ : ℝ) : Prop :=
  ∀ x ∈ X, ∀ x' ∈ X, hammingDist x x' ≤ 1 → ApproxDPAt law ε δ x x'

/-- Definitional unfolding of `ApproxDP`. -/
theorem approxDP_def {U Ω : Type*} [Fintype U] [MeasurableSpace Ω]
    (X : Set (U → ℝ)) (law : (U → ℝ) → Measure Ω) (ε δ : ℝ) :
    ApproxDP X law ε δ =
      (∀ x ∈ X, ∀ x' ∈ X, hammingDist x x' ≤ 1 → ApproxDPAt law ε δ x x') := rfl

/-- Pairwise infimum parameter `δ_{Z, X}(ε, x, x') = inf {δ ≥ 0 : DP_{Z, X}(ε, δ, x, x')}`. -/
noncomputable def minDeltaPair {D Ω : Type*} [MeasurableSpace Ω]
    (law : D → Measure Ω) (ε : ℝ) (x x' : D) : ℝ :=
  sInf {δ : ℝ | 0 ≤ δ ∧ ApproxDPAt law ε δ x x'}

/-- Definitional unfolding of `minDeltaPair`. -/
theorem minDeltaPair_def {D Ω : Type*} [MeasurableSpace Ω] (law : D → Measure Ω) (ε : ℝ)
    (x x' : D) :
    minDeltaPair law ε x x' = sInf {δ : ℝ | 0 ≤ δ ∧ ApproxDPAt law ε δ x x'} := rfl

/-- Overall infimum parameter `δ_{Z, X}(ε) = sup {δ_{Z, X}(ε, x, x') : (x, x') ∈ H₁(X)}`. -/
noncomputable def minDelta {U Ω : Type*} [Fintype U] [MeasurableSpace Ω]
    (X : Set (U → ℝ)) (law : (U → ℝ) → Measure Ω) (ε : ℝ) : ℝ :=
  sSup {d : ℝ | ∃ x ∈ X, ∃ x' ∈ X, hammingDist x x' ≤ 1 ∧ d = minDeltaPair law ε x x'}

/-- Definitional unfolding of `minDelta`. -/
theorem minDelta_def {U Ω : Type*} [Fintype U] [MeasurableSpace Ω] (X : Set (U → ℝ))
    (law : (U → ℝ) → Measure Ω) (ε : ℝ) :
    minDelta X law ε =
      sSup {d : ℝ | ∃ x ∈ X, ∃ x' ∈ X, hammingDist x x' ≤ 1 ∧ d = minDeltaPair law ε x x'} :=
  rfl

/-- Pairwise infimum privacy loss `ε_{Z, X}(δ, x, x') = inf {ε ∈ ℝ : DP_{Z, X}(ε, δ, x, x')}`
valued in `EReal`. -/
noncomputable def minEpsPair {D Ω : Type*} [MeasurableSpace Ω]
    (law : D → Measure Ω) (δ : ℝ) (x x' : D) : EReal :=
  sInf {(ε : EReal) | ∃ ε₀ : ℝ, (ε : EReal) = (ε₀ : EReal) ∧ ApproxDPAt law ε₀ δ x x'}

/-- Definitional unfolding of `minEpsPair`. -/
theorem minEpsPair_def {D Ω : Type*} [MeasurableSpace Ω] (law : D → Measure Ω) (δ : ℝ)
    (x x' : D) :
    minEpsPair law δ x x' =
      sInf {(ε : EReal) | ∃ ε₀ : ℝ, (ε : EReal) = (ε₀ : EReal) ∧ ApproxDPAt law ε₀ δ x x'} :=
  rfl

/-- Overall infimum privacy loss `ε_{Z, X}(δ) = sup {ε_{Z, X}(δ, x, x') : (x, x') ∈ H₁(X)}`
valued in `EReal`. -/
noncomputable def minEps {U Ω : Type*} [Fintype U] [MeasurableSpace Ω]
    (X : Set (U → ℝ)) (law : (U → ℝ) → Measure Ω) (δ : ℝ) : EReal :=
  sSup {e : EReal | ∃ x ∈ X, ∃ x' ∈ X, hammingDist x x' ≤ 1 ∧ e = minEpsPair law δ x x'}

/-- Definitional unfolding of `minEps`. -/
theorem minEps_def {U Ω : Type*} [Fintype U] [MeasurableSpace Ω] (X : Set (U → ℝ))
    (law : (U → ℝ) → Measure Ω) (δ : ℝ) :
    minEps X law δ =
      sSup {e : EReal | ∃ x ∈ X, ∃ x' ∈ X, hammingDist x x' ≤ 1 ∧ e = minEpsPair law δ x x'} :=
  rfl

/-- Minimal Laplace noise scale `b_X(δ, ε) = inf {b ∈ [0, +∞] : DP_{Z_b, X}(ε, δ)}`. -/
noncomputable def minNoiseScale {U : Type*} [Fintype U]
    (X : Set (U → ℝ)) (law : ℝ → (U → ℝ) → Measure ℝ) (δ ε : ℝ) : EReal :=
  sInf {(b : EReal) | ∃ b₀ : ℝ, 0 ≤ b₀ ∧ (b : EReal) = (b₀ : EReal) ∧ ApproxDP X (law b₀) ε δ}

/-- Definitional unfolding of `minNoiseScale`. -/
theorem minNoiseScale_def {U : Type*} [Fintype U] (X : Set (U → ℝ))
    (law : ℝ → (U → ℝ) → Measure ℝ) (δ ε : ℝ) :
    minNoiseScale X law δ ε =
      sInf {(b : EReal) |
        ∃ b₀ : ℝ, 0 ≤ b₀ ∧ (b : EReal) = (b₀ : EReal) ∧ ApproxDP X (law b₀) ε δ} := rfl

/-! ### 4. Laplace perturbation `Z_b = t̂(X, S) + b W` -/

/-- Density `f_{bW}(w)` of scaled Laplace noise `b W` with respect to Lebesgue measure (`b > 0`)
or counting measure (`b = 0`). -/
noncomputable def laplaceKernelDensity (b w : ℝ) : ℝ :=
  if 0 < b then (2 * b)⁻¹ * Real.exp (-|w| / b) else if w = 0 then 1 else 0

/-- Definitional unfolding of `laplaceKernelDensity`. -/
theorem laplaceKernelDensity_def (b w : ℝ) :
    laplaceKernelDensity b w =
      if 0 < b then (2 * b)⁻¹ * Real.exp (-|w| / b) else if w = 0 then 1 else 0 := rfl

theorem laplaceKernelDensity_of_pos {b : ℝ} (hb : 0 < b) (w : ℝ) :
    laplaceKernelDensity b w = TauCeti.Probability.laplacePDFReal 0 b w := by
  simp [laplaceKernelDensity_def, hb]

theorem laplaceKernelDensity_of_nonpos {b : ℝ} (hb : b ≤ 0) (w : ℝ) :
    laplaceKernelDensity b w = if w = 0 then 1 else 0 := by
  simp [laplaceKernelDensity_def, not_lt.mpr hb]

theorem laplaceKernelDensity_nonneg (b w : ℝ) : 0 ≤ laplaceKernelDensity b w := by
  rw [laplaceKernelDensity_def]
  split_ifs with hb hw
  · positivity
  · norm_num
  · norm_num

/-- Marginal density `f_{Z_b | X = x}(z) = ∑_{s ⊆ U} p(s) f_{bW}(z - t̂(x, s))` of
`Z_b = t̂(X, S) + b W` given `X = x`. -/
noncomputable def perturbedHTDensity {U : Type*} [Fintype U] (p : Finset U → ℝ)
    (b : ℝ) (x : U → ℝ) (z : ℝ) : ℝ :=
  ∑ s : Finset U, p s * laplaceKernelDensity b (z - htEstimator p x s)

/-- Definitional unfolding of `perturbedHTDensity`. -/
theorem perturbedHTDensity_def {U : Type*} [Fintype U] (p : Finset U → ℝ)
    (b : ℝ) (x : U → ℝ) (z : ℝ) :
    perturbedHTDensity p b x z =
      ∑ s : Finset U, p s * laplaceKernelDensity b (z - htEstimator p x s) := rfl

theorem perturbedHTDensity_nonneg {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) (b : ℝ) (x : U → ℝ) (z : ℝ) :
    0 ≤ perturbedHTDensity p b x z :=
  Finset.sum_nonneg fun s _ ↦ mul_nonneg (hp.1 s) (laplaceKernelDensity_nonneg b _)

theorem perturbedHTDensity_pos_of_pos {U : Type*} [Fintype U] {p : Finset U → ℝ}
    (hp : IsSamplingPlan p) {b : ℝ} (hb : 0 < b) (x : U → ℝ) (z : ℝ) :
    0 < perturbedHTDensity p b x z := by
  have hsum : ∑ s : Finset U, p s = 1 := hp.2
  have hex : ∃ s ∈ (Finset.univ : Finset (Finset U)), 0 < p s := by
    by_contra hall
    push Not at hall
    have h0 : ∑ s : Finset U, p s = 0 :=
      Finset.sum_eq_zero fun s hs ↦ le_antisymm (hall s hs) (hp.1 s)
    linarith
  obtain ⟨s₀, hs₀, hps₀⟩ := hex
  rw [perturbedHTDensity_def]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (fun s _ ↦ mul_nonneg (hp.1 s) (laplaceKernelDensity_nonneg b _)) hs₀)
  rw [laplaceKernelDensity_of_pos hb]
  exact mul_pos hps₀ (TauCeti.Probability.laplacePDFReal_pos hb 0 _)

/-- Support `supp(f_{Z_b | X = x}) = {z ∈ ℝ : f_{Z_b | X = x}(z) > 0}`. -/
def perturbedHTSupport {U : Type*} [Fintype U] (p : Finset U → ℝ) (b : ℝ) (x : U → ℝ) : Set ℝ :=
  {z : ℝ | 0 < perturbedHTDensity p b x z}

/-- Definitional unfolding of `perturbedHTSupport`. -/
theorem perturbedHTSupport_def {U : Type*} [Fintype U] (p : Finset U → ℝ) (b : ℝ) (x : U → ℝ) :
    perturbedHTSupport p b x = {z : ℝ | 0 < perturbedHTDensity p b x z} := rfl

@[simp, grind =]
theorem mem_perturbedHTSupport_iff {U : Type*} [Fintype U] {p : Finset U → ℝ} {b : ℝ}
    {x : U → ℝ} {z : ℝ} :
    z ∈ perturbedHTSupport p b x ↔ 0 < perturbedHTDensity p b x z := Iff.rfl

/-- Conditional distribution of `Z_b = t̂(X, S) + b W` given `X = x`. -/
noncomputable def perturbedHTMeasure {U : Type*} [Fintype U] (p : Finset U → ℝ)
    (b : ℝ) (x : U → ℝ) : Measure ℝ :=
  if 0 < b then
    volume.withDensity (fun z ↦ ENNReal.ofReal (perturbedHTDensity p b x z))
  else
    ∑ s : Finset U, ENNReal.ofReal (p s) • Measure.dirac (htEstimator p x s)

/-- Definitional unfolding of `perturbedHTMeasure`. -/
theorem perturbedHTMeasure_def {U : Type*} [Fintype U] (p : Finset U → ℝ) (b : ℝ) (x : U → ℝ) :
    perturbedHTMeasure p b x =
      if 0 < b then
        volume.withDensity (fun z ↦ ENNReal.ofReal (perturbedHTDensity p b x z))
      else
        ∑ s : Finset U, ENNReal.ofReal (p s) • Measure.dirac (htEstimator p x s) := rfl

/-- Hockey-stick integral / discrete sum formula for `δ_{Z_b, X}(ε, x, x')`. -/
noncomputable def hockeyStickAt {U : Type*} [Fintype U] (p : Finset U → ℝ)
    (b ε : ℝ) (x x' : U → ℝ) : ℝ :=
  if 0 < b then
    ∫ z : ℝ, max (perturbedHTDensity p b x z - Real.exp ε * perturbedHTDensity p b x' z) 0
  else
    let supp := (Finset.univ.image (htEstimator p x)) ∪ (Finset.univ.image (htEstimator p x'))
    ∑ z ∈ supp, max (perturbedHTDensity p 0 x z - Real.exp ε * perturbedHTDensity p 0 x' z) 0

/-- Definitional unfolding of `hockeyStickAt`. -/
theorem hockeyStickAt_def {U : Type*} [Fintype U] (p : Finset U → ℝ) (b ε : ℝ) (x x' : U → ℝ) :
    hockeyStickAt p b ε x x' =
      if 0 < b then
        ∫ z : ℝ, max (perturbedHTDensity p b x z - Real.exp ε * perturbedHTDensity p b x' z) 0
      else
        let supp := (Finset.univ.image (htEstimator p x)) ∪ (Finset.univ.image (htEstimator p x'))
        ∑ z ∈ supp,
          max (perturbedHTDensity p 0 x z - Real.exp ε * perturbedHTDensity p 0 x' z) 0 := rfl

/-- Privacy loss event `A_{ε, x, x'} = {z : f_{Z_b | X = x}(z) - exp(ε) f_{Z_b | X = x'}(z) > 0}`.
-/
def privacyLossEvent {U : Type*} [Fintype U] (p : Finset U → ℝ) (b ε : ℝ) (x x' : U → ℝ) :
    Set ℝ :=
  {z : ℝ | 0 < perturbedHTDensity p b x z - Real.exp ε * perturbedHTDensity p b x' z}

/-- Definitional unfolding of `privacyLossEvent`. -/
theorem privacyLossEvent_def {U : Type*} [Fintype U] (p : Finset U → ℝ) (b ε : ℝ)
    (x x' : U → ℝ) :
    privacyLossEvent p b ε x x' =
      {z : ℝ | 0 < perturbedHTDensity p b x z - Real.exp ε * perturbedHTDensity p b x' z} :=
  rfl

/-! ### 5. Conditional differential privacy given the sample -/

/-- Conditional `(ε, δ)`-differential privacy of `Z_b` given a fixed sample `s ⊆ U`: for all
`x, x' ∈ X` whose restricted observations `obs_x(s), obs_{x'}(s)` differ in at most one coordinate,
the conditional law `t̂(x, s) + b W` satisfies `(ε, δ)`-indistinguishability. -/
def ConditionalSampleDP {U : Type*} [Fintype U] (X : Set (U → ℝ))
    (s : Finset U) (b ε δ : ℝ) (p : Finset U → ℝ) : Prop :=
  ∀ x ∈ X, ∀ x' ∈ X, hammingDist (fun i : s ↦ x i.1) (fun i : s ↦ x' i.1) ≤ 1 →
    ApproxDPAt (fun y : U → ℝ ↦
      if 0 < b then TauCeti.Probability.laplaceMeasure (htEstimator p y s) b
      else Measure.dirac (htEstimator p y s)) ε δ x x'

/-- Definitional unfolding of `ConditionalSampleDP`. -/
theorem conditionalSampleDP_def {U : Type*} [Fintype U] (X : Set (U → ℝ))
    (s : Finset U) (b ε δ : ℝ) (p : Finset U → ℝ) :
    ConditionalSampleDP X s b ε δ p =
      (∀ x ∈ X, ∀ x' ∈ X, hammingDist (fun i : s ↦ x i.1) (fun i : s ↦ x' i.1) ≤ 1 →
        ApproxDPAt (fun y : U → ℝ ↦
          if 0 < b then TauCeti.Probability.laplaceMeasure (htEstimator p y s) b
          else Measure.dirac (htEstimator p y s)) ε δ x x') := rfl

/-! ### 6. Privacy profile and canonical differential privacy equivalences -/

/-- Equivalence between `ApproxDP X law ε δ` and pairwise
`InformationTheory.IsApproxIndistinguishable ε δ (law x) (law x')` over adjacent vectors
`x, x' ∈ X`. -/
theorem approxDP_iff_forall_isApproxIndistinguishable {U Ω : Type*} [Fintype U]
    [MeasurableSpace Ω] (X : Set (U → ℝ)) (law : (U → ℝ) → Measure Ω)
    [∀ x, IsFiniteMeasure (law x)] (ε δ : ℝ) :
    ApproxDP X law ε δ ↔
      ∀ x ∈ X, ∀ x' ∈ X, hammingDist x x' ≤ 1 →
        InformationTheory.IsApproxIndistinguishable ε δ (law x) (law x') := by
  rw [approxDP_def]
  constructor
  · intro h x hx x' hx' hdist
    refine (approxDPAt_and_symm_iff_isApproxIndistinguishable x x' ε δ).mp ⟨?_, ?_⟩
    · exact h x hx x' hx' hdist
    · exact h x' hx' x hx (hammingDist_comm x' x ▸ hdist)
  · intro h x hx x' hx' hdist
    exact ((approxDPAt_and_symm_iff_isApproxIndistinguishable x x' ε δ).mpr
      (h x hx x' hx' hdist)).1

/-- For nonnegative privacy parameters `0 ≤ ε` and `0 ≤ δ`, `ApproxDP Set.univ law ε δ` on
`Fin n → ℝ` coincides with `InformationTheory.IsDifferentiallyPrivate law ε δ` for all
`n : ℕ`. -/
theorem approxDP_univ_fin_iff_isDifferentiallyPrivate {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (law : (Fin n → ℝ) → Measure Ω) [∀ x, IsFiniteMeasure (law x)]
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    ApproxDP Set.univ law ε δ ↔ InformationTheory.IsDifferentiallyPrivate law ε δ := by
  rw [approxDP_iff_forall_isApproxIndistinguishable, InformationTheory.isDifferentiallyPrivate_iff]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · constructor
    · intro _ S S' hAdj
      rw [InformationTheory.adjacentDatasets_iff] at hAdj
      rcases hAdj with ⟨i₀, _⟩
      exact Fin.elim0 i₀
    · intro _ x _ x' _ _
      rw [Subsingleton.elim x x']
      exact InformationTheory.isApproxIndistinguishable_refl (law x') hε hδ
  · have : NeZero n := ⟨Nat.ne_of_gt hn⟩
    simp only [Set.mem_univ, forall_true_left,
      ← InformationTheory.adjacentDatasets_iff_hammingDist_le_one]

/-- For positive sample size `NeZero n`, `ApproxDP Set.univ law ε δ` on `Fin n → ℝ` coincides
with `InformationTheory.IsDifferentiallyPrivate law ε δ` for all `ε, δ : ℝ`. -/
theorem approxDP_univ_fin_iff_isDifferentiallyPrivate_of_neZero {n : ℕ} [NeZero n]
    {Ω : Type*} [MeasurableSpace Ω] (law : (Fin n → ℝ) → Measure Ω)
    [∀ x, IsFiniteMeasure (law x)] (ε δ : ℝ) :
    ApproxDP Set.univ law ε δ ↔ InformationTheory.IsDifferentiallyPrivate law ε δ := by
  rw [approxDP_iff_forall_isApproxIndistinguishable, InformationTheory.isDifferentiallyPrivate_iff]
  simp only [Set.mem_univ, forall_true_left,
    ← InformationTheory.adjacentDatasets_iff_hammingDist_le_one]

private theorem approxDPAt_one_of_isProbabilityMeasure {D Ω : Type*} [MeasurableSpace Ω]
    (law : D → Measure Ω) [∀ x, IsProbabilityMeasure (law x)] (ε : ℝ) (x x' : D) :
    ApproxDPAt law ε 1 x x' := by
  intro A _
  have h1 : (law x).real A ≤ 1 := measureReal_le_one
  have h2 : 0 ≤ Real.exp ε * (law x').real A :=
    mul_nonneg (Real.exp_pos ε).le measureReal_nonneg
  linarith

private theorem minDeltaPair_nonneg {D Ω : Type*} [MeasurableSpace Ω]
    (law : D → Measure Ω) [∀ x, IsProbabilityMeasure (law x)] (ε : ℝ) (x x' : D) :
    0 ≤ minDeltaPair law ε x x' :=
  le_csInf ⟨1, zero_le_one, approxDPAt_one_of_isProbabilityMeasure law ε x x'⟩ fun _ h ↦ h.1

private theorem minDeltaPair_le_one {D Ω : Type*} [MeasurableSpace Ω]
    (law : D → Measure Ω) [∀ x, IsProbabilityMeasure (law x)] (ε : ℝ) (x x' : D) :
    minDeltaPair law ε x x' ≤ 1 :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨zero_le_one, approxDPAt_one_of_isProbabilityMeasure law ε x x'⟩

private theorem approxDPAt_minDeltaPair {D Ω : Type*} [MeasurableSpace Ω]
    (law : D → Measure Ω) [∀ x, IsProbabilityMeasure (law x)] (ε : ℝ) (x x' : D) :
    ApproxDPAt law ε (minDeltaPair law ε x x') x x' := by
  intro A hA
  have hne : {δ : ℝ | 0 ≤ δ ∧ ApproxDPAt law ε δ x x'}.Nonempty :=
    ⟨1, zero_le_one, approxDPAt_one_of_isProbabilityMeasure law ε x x'⟩
  have hle : (law x).real A - Real.exp ε * (law x').real A ≤ minDeltaPair law ε x x' := by
    refine le_csInf hne fun δ hδ ↦ ?_
    have hδA := hδ.2 A hA
    linarith
  linarith

/-- Characterization of `ApproxDPAt law ε δ x x'` via `minDeltaPair law ε x x' ≤ δ` for `0 ≤ δ`.
-/
theorem approxDPAt_iff_minDeltaPair_le {D Ω : Type*} [MeasurableSpace Ω]
    (law : D → Measure Ω) [∀ x, IsProbabilityMeasure (law x)] (ε : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (x x' : D) :
    ApproxDPAt law ε δ x x' ↔ minDeltaPair law ε x x' ≤ δ := by
  constructor
  · intro h
    exact csInf_le ⟨0, fun _ h' ↦ h'.1⟩ ⟨hδ, h⟩
  · intro hle A hA
    have hmin := approxDPAt_minDeltaPair law ε x x' A hA
    linarith

/-- Equivalence between the pairwise-supremum definition `minDelta X law ε` and the infimum
`inf {δ ≥ 0 : ApproxDP X law ε δ}` for probability-valued mechanisms. -/
theorem minDelta_eq_sInf_approxDP {U Ω : Type*} [Fintype U] [MeasurableSpace Ω]
    (X : Set (U → ℝ)) (law : (U → ℝ) → Measure Ω) [∀ x, IsProbabilityMeasure (law x)]
    (ε : ℝ) :
    minDelta X law ε = sInf {δ : ℝ | 0 ≤ δ ∧ ApproxDP X law ε δ} := by
  by_cases hX : X.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hX
    let S : Set ℝ :=
      {d : ℝ | ∃ x ∈ X, ∃ x' ∈ X, hammingDist x x' ≤ 1 ∧ d = minDeltaPair law ε x x'}
    have hSne : S.Nonempty :=
      ⟨minDeltaPair law ε x₀ x₀, x₀, hx₀, x₀, hx₀, by simp, rfl⟩
    have hSbdd : BddAbove S :=
      ⟨1, fun d ⟨x, _, x', _, _, hd⟩ ↦ hd ▸ minDeltaPair_le_one law ε x x'⟩
    have hSnonneg : 0 ≤ sSup S :=
      le_csSup_of_le hSbdd ⟨x₀, hx₀, x₀, hx₀, by simp, rfl⟩ (minDeltaPair_nonneg law ε x₀ x₀)
    have hset : {δ : ℝ | 0 ≤ δ ∧ ApproxDP X law ε δ} = Set.Ici (sSup S) := by
      ext δ
      simp only [Set.mem_ofPred_eq, Set.mem_Ici]
      constructor
      · rintro ⟨hδ0, hdp⟩
        refine csSup_le hSne fun d ⟨x, hx, x', hx', hdist, hd⟩ ↦ ?_
        rw [hd, ← approxDPAt_iff_minDeltaPair_le law ε hδ0 x x']
        exact hdp x hx x' hx' hdist
      · intro hle
        have hδ0 : 0 ≤ δ := le_trans hSnonneg hle
        refine ⟨hδ0, fun x hx x' hx' hdist ↦ ?_⟩
        rw [approxDPAt_iff_minDeltaPair_le law ε hδ0 x x']
        exact le_trans (le_csSup hSbdd ⟨x, hx, x', hx', hdist, rfl⟩) hle
    change sSup S = sInf {δ : ℝ | 0 ≤ δ ∧ ApproxDP X law ε δ}
    rw [hset, csInf_Ici]
  · rw [Set.not_nonempty_iff_eq_empty] at hX
    subst hX
    have hS : {d : ℝ | ∃ x ∈ (∅ : Set (U → ℝ)), ∃ x' ∈ (∅ : Set (U → ℝ)),
        hammingDist x x' ≤ 1 ∧ d = minDeltaPair law ε x x'} = ∅ := by
      ext d; simp
    have hset : {δ : ℝ | 0 ≤ δ ∧ ApproxDP (∅ : Set (U → ℝ)) law ε δ} = Set.Ici 0 := by
      ext δ; simp [ApproxDP]
    rw [minDelta, hS, Real.sSup_empty, hset, csInf_Ici]

private theorem approxDPAt_mono_eps {D Ω : Type*} [MeasurableSpace Ω]
    {law : D → Measure Ω} {ε₁ ε₂ δ : ℝ} {x x' : D}
    (h : ApproxDPAt law ε₁ δ x x') (hε : ε₁ ≤ ε₂) :
    ApproxDPAt law ε₂ δ x x' := by
  intro A hA
  have h1 := h A hA
  have h2 : Real.exp ε₁ * (law x').real A ≤ Real.exp ε₂ * (law x').real A :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hε) measureReal_nonneg
  linarith

private theorem approxDPAt_iff_minEpsPair_le {D Ω : Type*} [MeasurableSpace Ω]
    (law : D → Measure Ω) (ε₀ δ : ℝ) (x x' : D) :
    ApproxDPAt law ε₀ δ x x' ↔ minEpsPair law δ x x' ≤ (ε₀ : EReal) := by
  constructor
  · intro h
    exact sInf_le ⟨ε₀, rfl, h⟩
  · intro hle
    have hseq : ∀ n : ℕ, ApproxDPAt law (ε₀ + 1 / ((n : ℝ) + 1)) δ x x' := by
      intro n
      have hlt : minEpsPair law δ x x' < ((ε₀ + 1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
        refine lt_of_le_of_lt hle (EReal.coe_lt_coe_iff.mpr ?_)
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      have hex : ∃ e ∈ {(ε : EReal) | ∃ ε₁ : ℝ, (ε : EReal) = (ε₁ : EReal) ∧
          ApproxDPAt law ε₁ δ x x'},
          e < ((ε₀ + 1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
        by_contra hnot
        push Not at hnot
        exact not_le_of_gt hlt (le_sInf hnot)
      rcases hex with ⟨e, ⟨ε₁, rfl, hε₁⟩, he⟩
      exact approxDPAt_mono_eps hε₁ (le_of_lt (EReal.coe_lt_coe_iff.mp he))
    intro A hA
    have htend :
        Tendsto (fun n : ℕ ↦ Real.exp (ε₀ + 1 / ((n : ℝ) + 1)) * (law x').real A + δ)
          atTop (nhds (Real.exp ε₀ * (law x').real A + δ)) := by
      have h1 : Tendsto (fun n : ℕ ↦ ε₀ + 1 / ((n : ℝ) + 1)) atTop (nhds (ε₀ + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at h1
      exact ((Real.continuous_exp.continuousAt.tendsto.comp h1).mul_const _).add_const _
    exact ge_of_tendsto htend (Eventually.of_forall fun n ↦ hseq n A hA)

/-- Equivalence between the pairwise-supremum privacy loss `minEps X law δ` and the `EReal`
infimum `inf {ε ∈ ℝ : ApproxDP X law ε δ}`. -/
theorem minEps_eq_sInf_approxDP {U Ω : Type*} [Fintype U] [MeasurableSpace Ω]
    (X : Set (U → ℝ)) (law : (U → ℝ) → Measure Ω) (δ : ℝ) :
    minEps X law δ =
      sInf {(ε : EReal) | ∃ ε₀ : ℝ, (ε : EReal) = (ε₀ : EReal) ∧ ApproxDP X law ε₀ δ} := by
  have happ : ∀ ε₀ : ℝ, ApproxDP X law ε₀ δ ↔ minEps X law δ ≤ (ε₀ : EReal) := by
    intro ε₀
    rw [approxDP_def, minEps, sSup_le_iff]
    constructor
    · rintro h e ⟨x, hx, x', hx', hdist, rfl⟩
      exact (approxDPAt_iff_minEpsPair_le law ε₀ δ x x').mp (h x hx x' hx' hdist)
    · intro h x hx x' hx' hdist
      exact (approxDPAt_iff_minEpsPair_le law ε₀ δ x x').mpr
        (h (minEpsPair law δ x x') ⟨x, hx, x', hx', hdist, rfl⟩)
  simp_rw [happ]
  generalize minEps X law δ = m
  induction m using EReal.rec with
  | bot =>
    have hy : ∀ r : ℝ,
        sInf {(ε : EReal) | ∃ ε₀ : ℝ, (ε : EReal) = (ε₀ : EReal) ∧ (⊥ : EReal) ≤ (ε₀ : EReal)} ≤
          (r : EReal) :=
      fun r ↦ sInf_le ⟨r, rfl, bot_le⟩
    generalize
      sInf {(ε : EReal) | ∃ ε₀ : ℝ, (ε : EReal) = (ε₀ : EReal) ∧ (⊥ : EReal) ≤ (ε₀ : EReal)} = y
      at hy ⊢
    induction y using EReal.rec with
    | bot => rfl
    | coe a => exact absurd (EReal.coe_le_coe_iff.mp (hy (a - 1))) (by linarith)
    | top => exact absurd (hy 0) (not_le_of_gt (EReal.coe_lt_top 0))
  | coe e =>
    refine le_antisymm (le_sInf ?_) (sInf_le ⟨e, rfl, le_rfl⟩)
    rintro _ ⟨ε₀, rfl, hle⟩
    exact hle
  | top =>
    have hemp :
        {(ε : EReal) | ∃ ε₀ : ℝ, (ε : EReal) = (ε₀ : EReal) ∧ (⊤ : EReal) ≤ (ε₀ : EReal)} =
          ∅ := by
      ext ε
      simp [not_le_of_gt (EReal.coe_lt_top _)]
    rw [hemp]
    simp

/-- Characterization of `minEpsPair law δ x x'` as `inf {ε ∈ ℝ : minDeltaPair law ε x x' ≤ δ}`
for `0 ≤ δ` and probability-valued mechanisms. -/
theorem minEpsPair_eq_sInf_minDeltaPair_le {D Ω : Type*} [MeasurableSpace Ω]
    (law : D → Measure Ω) [∀ y, IsProbabilityMeasure (law y)] {δ : ℝ} (hδ : 0 ≤ δ)
    (x x' : D) :
    minEpsPair law δ x x' =
      sInf {(ε : EReal) | ∃ ε₀ : ℝ, (ε : EReal) = (ε₀ : EReal) ∧
        minDeltaPair law ε₀ x x' ≤ δ} := by
  rw [minEpsPair_def]
  congr 1
  ext ε
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ε₀, rfl, hdp⟩
    exact ⟨ε₀, rfl, (approxDPAt_iff_minDeltaPair_le law ε₀ hδ x x').mp hdp⟩
  · rintro ⟨ε₀, rfl, hle⟩
    exact ⟨ε₀, rfl, (approxDPAt_iff_minDeltaPair_le law ε₀ hδ x x').mpr hle⟩

private theorem approxDP_iff_minDelta_le {U Ω : Type*} [Fintype U] [MeasurableSpace Ω]
    (X : Set (U → ℝ)) (law : (U → ℝ) → Measure Ω) [∀ y, IsProbabilityMeasure (law y)]
    (ε : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ApproxDP X law ε δ ↔ minDelta X law ε ≤ δ := by
  rw [approxDP_def, minDelta_def]
  by_cases hX : X.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hX
    let S : Set ℝ :=
      {d : ℝ | ∃ x ∈ X, ∃ x' ∈ X, hammingDist x x' ≤ 1 ∧ d = minDeltaPair law ε x x'}
    have hSne : S.Nonempty := ⟨minDeltaPair law ε x₀ x₀, x₀, hx₀, x₀, hx₀, by simp, rfl⟩
    have hSbdd : BddAbove S :=
      ⟨1, fun d ⟨x, _, x', _, _, hd⟩ ↦ hd ▸ minDeltaPair_le_one law ε x x'⟩
    constructor
    · intro h
      refine csSup_le hSne fun d ⟨x, hx, x', hx', hdist, hd⟩ ↦ ?_
      rw [hd, ← approxDPAt_iff_minDeltaPair_le law ε hδ x x']
      exact h x hx x' hx' hdist
    · intro hle x hx x' hx' hdist
      rw [approxDPAt_iff_minDeltaPair_le law ε hδ x x']
      exact le_trans (le_csSup hSbdd ⟨x, hx, x', hx', hdist, rfl⟩) hle
  · rw [Set.not_nonempty_iff_eq_empty] at hX
    subst hX
    have hS : {d : ℝ | ∃ x ∈ (∅ : Set (U → ℝ)), ∃ x' ∈ (∅ : Set (U → ℝ)),
        hammingDist x x' ≤ 1 ∧ d = minDeltaPair law ε x x'} = ∅ := by
      ext d; simp
    rw [hS, Real.sSup_empty]
    simp [hδ]

/-- Characterization of `minEps X law δ` as `inf {ε ∈ ℝ : minDelta X law ε ≤ δ}` for `0 ≤ δ`
and probability-valued mechanisms. -/
theorem minEps_eq_sInf_minDelta_le {U Ω : Type*} [Fintype U] [MeasurableSpace Ω]
    (X : Set (U → ℝ)) (law : (U → ℝ) → Measure Ω) [∀ y, IsProbabilityMeasure (law y)]
    {δ : ℝ} (hδ : 0 ≤ δ) :
    minEps X law δ =
      sInf {(ε : EReal) | ∃ ε₀ : ℝ, (ε : EReal) = (ε₀ : EReal) ∧ minDelta X law ε₀ ≤ δ} := by
  rw [minEps_eq_sInf_approxDP]
  congr 1
  ext ε
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ε₀, rfl, hdp⟩
    exact ⟨ε₀, rfl, (approxDP_iff_minDelta_le X law ε₀ hδ).mp hdp⟩
  · rintro ⟨ε₀, rfl, hle⟩
    exact ⟨ε₀, rfl, (approxDP_iff_minDelta_le X law ε₀ hδ).mpr hle⟩

/-- For probability-valued mechanisms, no real privacy level `ε₀` achieves
`minDeltaPair law ε₀ x x' < 0`. -/
theorem strict_lt_zero_minDeltaPair_empty {D Ω : Type*} [MeasurableSpace Ω]
    (law : D → Measure Ω) [∀ y, IsProbabilityMeasure (law y)] (x x' : D) :
    {(ε : EReal) | ∃ ε₀ : ℝ, (ε : EReal) = (ε₀ : EReal) ∧ minDeltaPair law ε₀ x x' < 0} = ∅ := by
  ext ε
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro ε₀ _ hlt
  exact absurd (minDeltaPair_nonneg law ε₀ x x') (not_le_of_gt hlt)

/-- If unperturbed mechanism `law 0` satisfies `(ε, δ)`-differential privacy on `X`, then the
minimal noise scale `minNoiseScale X law δ ε` equals `0`. -/
theorem minNoiseScale_eq_zero_of_approxDP_zero {U : Type*} [Fintype U]
    {X : Set (U → ℝ)} {law : ℝ → (U → ℝ) → Measure ℝ} {δ ε : ℝ}
    (hdp : ApproxDP X (law 0) ε δ) :
    minNoiseScale X law δ ε = 0 := by
  rw [minNoiseScale_def]
  refine le_antisymm ?_ (le_sInf ?_)
  · exact sInf_le ⟨0, le_rfl, rfl, hdp⟩
  · rintro _ ⟨b₀, hb₀, rfl, _⟩
    exact EReal.coe_nonneg.mpr hb₀

end Papers.arxiv_2506_14620
