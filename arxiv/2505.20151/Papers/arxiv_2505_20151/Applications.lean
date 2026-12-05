module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Carrizo Vergara, Marc Kéry, Trevor
   Hefley, "The evolving categories multinomial distribution: introduction with applications to
   movement ecology and vote transfer", arXiv:2505.20151 (v1), https://arxiv.org/abs/2505.20151v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20151.Inference

/-!
# Applications: Moving-Individual Survey Counts, Behavioral Mixtures, and Vote Transfer

This module formalizes the core application framework of Section 5 of `arXiv:2505.20151v1`:
moving-individual abundance counts and ECM / ECM-Poisson survey arrangements
(`Sec:MovingIndividuals`, `Eq:DefPhit(A)Concept`, `Eq:PathProbPHI`), spatial inhomogeneous
Poisson process and bivariate Poisson cross-time marginals, general behavioral trajectory
mixture laws (`Eq:OneTimeMarginalMixture`, `Eq:TwoTimesMarginalMixture`), and two-round
multi-district vote-transfer conditional log-likelihood (`Sec:VoteTransfer`,
`Eq:LogLikeVoteTransfer`). Concrete 2D steady-state OU, Brownian motion, and non-steady-state OU
stochastic processes are constructed in `Papers.arxiv_2505_20151.SteadyStateOU` and
`Papers.arxiv_2505_20151.MovementProcesses`.

## Main declarations

* `Papers.arxiv_2505_20151.abundanceCount`, `Papers.arxiv_2505_20151.surveyArrangement`,
  `Papers.arxiv_2505_20151.poissonSurveyArrangement`,
  `Papers.arxiv_2505_20151.trajectoryPathSimplex`,
  `Papers.arxiv_2505_20151.hasLaw_surveyArrangement_ecmMeasure`,
  `Papers.arxiv_2505_20151.hasLaw_poissonSurveyArrangement_ecmPoissonMeasure`,
  `Papers.arxiv_2505_20151.hasLaw_timeSlice_poissonSurveyArrangement`,
  `Papers.arxiv_2505_20151.hasLaw_disjoint_poissonAbundanceCount`,
  `Papers.arxiv_2505_20151.hasLaw_pair_poissonSurveyArrangement`.
* `Papers.arxiv_2505_20151.trajectoryMixtureMeasure`,
  `Papers.arxiv_2505_20151.isProbabilityMeasure_trajectoryMixtureMeasure`,
  `Papers.arxiv_2505_20151.oneTimeProb_trajectoryMixtureMeasure`,
  `Papers.arxiv_2505_20151.twoTimeProb_trajectoryMixtureMeasure`.
* `Papers.arxiv_2505_20151.voteTransfer_cond_prob`,
  `Papers.arxiv_2505_20151.voteTransfer_cond_logLikelihood`.

## Source correspondence

* `arXiv:2505.20151v1`, Section 5 (`Sec:MovingIndividuals`, `Eq:DefPhit(A)Concept`,
  `Eq:PathProbPHI`, `Eq:OneTimeMarginalMixture`, `Eq:TwoTimesMarginalMixture`, `Sec:VoteTransfer`,
  `Eq:LogLikeVoteTransfer`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_20151

open Convexity Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

/-! ### 1. Counting Moving Individuals (Section 5.1) -/

/-- Population abundance count recording how many individuals `j : J` lie in `B` at time `s`. -/
def abundanceCount {J T E Ω : Type*} [Fintype J] (X : J → Ω → T → E) (s : T) (B : Set E)
    (ω : Ω) : ℕ := by
  classical exact (Finset.univ.filter fun j : J ↦ X j ω s ∈ B).card

/-- Defining equation for `abundanceCount`. -/
theorem abundanceCount_def {J T E Ω : Type*} [Fintype J] (X : J → Ω → T → E) (s : T) (B : Set E)
    (ω : Ω) :
    abundanceCount X s B ω =
      @Finset.card J (by classical exact Finset.univ.filter fun j : J ↦ X j ω s ∈ B) := (rfl)

/-- Survey count arrangement evaluating `abundanceCount` at times `t k` and regions `A k l`. -/
def surveyArrangement {n : ℕ} {m : Fin n → ℕ} {J T E Ω : Type*} [Fintype J]
    (X : J → Ω → T → E) (t : Fin n → T) (A : (k : Fin n) → Fin (m k) → Set E)
    (ω : Ω) : ECMIndex m → ℕ :=
  fun i ↦ abundanceCount X (t i.1) (A i.1 i.2) ω

@[simp]
theorem surveyArrangement_apply {n : ℕ} {m : Fin n → ℕ} {J T E Ω : Type*} [Fintype J]
    (X : J → Ω → T → E) (t : Fin n → T) (A : (k : Fin n) → Fin (m k) → Set E)
    (ω : Ω) (k : Fin n) (l : Fin (m k)) :
    surveyArrangement X t A ω ⟨k, l⟩ = abundanceCount X (t k) (A k l) ω := (rfl)

/-- Unapplied defining equation for `surveyArrangement`. -/
theorem surveyArrangement_def {n : ℕ} {m : Fin n → ℕ} {J T E Ω : Type*} [Fintype J]
    (X : J → Ω → T → E) (t : Fin n → T) (A : (k : Fin n) → Fin (m k) → Set E) (ω : Ω) :
    surveyArrangement X t A ω = fun i ↦ abundanceCount X (t i.1) (A i.1 i.2) ω := (rfl)

/-- Survey count arrangement over a random population size `Finset.range (N ω)`. -/
def poissonSurveyArrangement {n : ℕ} {m : Fin n → ℕ} {T E Ω : Type*}
    (N : Ω → ℕ) (X : ℕ → Ω → T → E) (t : Fin n → T) (A : (k : Fin n) → Fin (m k) → Set E)
    (ω : Ω) : ECMIndex m → ℕ :=
  fun i ↦ by classical exact ((Finset.range (N ω)).filter fun j ↦ X j ω (t i.1) ∈ A i.1 i.2).card

@[simp]
theorem poissonSurveyArrangement_apply {n : ℕ} {m : Fin n → ℕ} {T E Ω : Type*}
    (N : Ω → ℕ) (X : ℕ → Ω → T → E) (t : Fin n → T) (A : (k : Fin n) → Fin (m k) → Set E)
    (ω : Ω) (k : Fin n) (l : Fin (m k)) :
    poissonSurveyArrangement N X t A ω ⟨k, l⟩ =
      @Finset.card ℕ
        (by classical exact (Finset.range (N ω)).filter fun j ↦ X j ω (t k) ∈ A k l) := (rfl)

/-- Unapplied defining equation for `poissonSurveyArrangement`. -/
theorem poissonSurveyArrangement_def {n : ℕ} {m : Fin n → ℕ} {T E Ω : Type*}
    (N : Ω → ℕ) (X : ℕ → Ω → T → E) (t : Fin n → T) (A : (k : Fin n) → Fin (m k) → Set E)
    (ω : Ω) :
    poissonSurveyArrangement N X t A ω = fun i ↦ @Finset.card ℕ
      (by classical exact (Finset.range (N ω)).filter fun j ↦ X j ω (t i.1) ∈ A i.1 i.2) := (rfl)

section MovingIndividuals

variable {n : ℕ} {m : Fin n → ℕ} {T E : Type*}

private def pathOfTraj (t : Fin n → T) (A : (k : Fin n) → Fin (m k) → Set E)
    (hA_univ : ∀ k, ⋃ l : Fin (m k), A k l = Set.univ) (x : T → E) : FullPath m :=
  fun k ↦ (Set.mem_iUnion.mp (hA_univ k ▸ Set.mem_univ (x (t k)))).choose

private theorem pathOfTraj_eq_iff {t : Fin n → T} {A : (k : Fin n) → Fin (m k) → Set E}
    (hA_disj : ∀ k, Pairwise (Function.onFun Disjoint (A k)))
    (hA_univ : ∀ k, ⋃ l : Fin (m k), A k l = Set.univ)
    (x : T → E) (k : Fin n) (l : Fin (m k)) :
    pathOfTraj t A hA_univ x k = l ↔ x (t k) ∈ A k l :=
  ⟨fun h ↦ h ▸ (Set.mem_iUnion.mp (hA_univ k ▸ Set.mem_univ (x (t k)))).choose_spec,
    fun hm ↦ Classical.byContradiction fun hne ↦ Set.disjoint_left.mp (hA_disj k hne)
      (Set.mem_iUnion.mp (hA_univ k ▸ Set.mem_univ (x (t k)))).choose_spec hm⟩

private theorem preimage_pathOfTraj_singleton {t : Fin n → T} {A : (k : Fin n) → Fin (m k) → Set E}
    (hA_disj : ∀ k, Pairwise (Function.onFun Disjoint (A k)))
    (hA_univ : ∀ k, ⋃ l : Fin (m k), A k l = Set.univ) (w : FullPath m) :
    pathOfTraj t A hA_univ ⁻¹' {w} = {x : T → E | ∀ k, x (t k) ∈ A k (w k)} := by
  ext x; simp [funext_iff, pathOfTraj_eq_iff hA_disj hA_univ]

variable [MeasurableSpace E]

private theorem measurableSet_trajCylinder (t : Fin n → T) (A : (k : Fin n) → Fin (m k) → Set E)
    (hA_meas : ∀ k l, MeasurableSet (A k l)) (w : FullPath m) :
    MeasurableSet {x : T → E | ∀ k, x (t k) ∈ A k (w k)} := by
  rw [show {x : T → E | ∀ k, x (t k) ∈ A k (w k)} =
      ⋂ k : Fin n, (fun x : T → E ↦ x (t k)) ⁻¹' A k (w k) by ext; simp]
  exact MeasurableSet.iInter fun k ↦ measurable_pi_apply (t k) (hA_meas k (w k))

private theorem measurable_pathOfTraj (t : Fin n → T) (A : (k : Fin n) → Fin (m k) → Set E)
    (hA_meas : ∀ k l, MeasurableSet (A k l))
    (hA_disj : ∀ k, Pairwise (Function.onFun Disjoint (A k)))
    (hA_univ : ∀ k, ⋃ l : Fin (m k), A k l = Set.univ) :
    Measurable (pathOfTraj t A hA_univ) := fun S _ ↦ by
  rw [show pathOfTraj t A hA_univ ⁻¹' S = ⋃ w ∈ S, pathOfTraj t A hA_univ ⁻¹' {w} by ext; simp]
  exact MeasurableSet.biUnion S.to_countable fun w _ ↦
    preimage_pathOfTraj_singleton hA_disj hA_univ w ▸ measurableSet_trajCylinder t A hA_meas w

/-- Full-path probability simplex induced by a trajectory probability law `μX` on `T → E`, survey
times `t : Fin n → T`, and measurable spatial partitions `A k : Fin (m k) → Set E`. -/
def trajectoryPathSimplex (μX : Measure (T → E)) [IsProbabilityMeasure μX]
    (t : Fin n → T) (A : (k : Fin n) → Fin (m k) → Set E)
    (hA_meas : ∀ k l, MeasurableSet (A k l))
    (hA_disj : ∀ k, Pairwise (Function.onFun Disjoint (A k)))
    (hA_univ : ∀ k, ⋃ l : Fin (m k), A k l = Set.univ) :
    StdSimplex ℝ≥0 (FullPath m) where
  weights := Finsupp.equivFunOnFinite.symm fun w ↦
    (μX {x | ∀ k, x (t k) ∈ A k (w k)}).toNNReal
  nonneg := fun _ ↦ zero_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    rw [← ENNReal.toNNReal_sum fun w _ ↦ measure_ne_top μX _]
    have hdisj : ((Finset.univ : Finset (FullPath m)) : Set (FullPath m)).PairwiseDisjoint
        (fun w : FullPath m ↦ {x : T → E | ∀ k, x (t k) ∈ A k (w k)}) := by
      intro w₁ _ w₂ _ hne
      simp_rw [← preimage_pathOfTraj_singleton hA_disj hA_univ]
      exact Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne (hx₁.symm.trans hx₂)
    rw [← measure_biUnion_finset hdisj fun w _ ↦ measurableSet_trajCylinder t A hA_meas w]
    have hunion : (⋃ w ∈ (Finset.univ : Finset (FullPath m)),
        {x : T → E | ∀ k, x (t k) ∈ A k (w k)}) = Set.univ := by
      ext x; simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨pathOfTraj t A hA_univ x, fun k ↦ (pathOfTraj_eq_iff hA_disj hA_univ x k _).mp rfl⟩
    rw [hunion, measure_univ, ENNReal.toNNReal_one]

@[simp]
theorem trajectoryPathSimplex_weights (μX : Measure (T → E)) [IsProbabilityMeasure μX]
    (t : Fin n → T) (A : (k : Fin n) → Fin (m k) → Set E)
    (hA_meas : ∀ k l, MeasurableSet (A k l))
    (hA_disj : ∀ k, Pairwise (Function.onFun Disjoint (A k)))
    (hA_univ : ∀ k, ⋃ l : Fin (m k), A k l = Set.univ) (w : FullPath m) :
    (trajectoryPathSimplex μX t A hA_meas hA_disj hA_univ).weights w =
      (μX {x | ∀ k, x (t k) ∈ A k (w k)}).toNNReal := (rfl)

/-- Real-valued full-path probability weight of `trajectoryPathSimplex`. -/
theorem coe_trajectoryPathSimplex_weights (μX : Measure (T → E)) [IsProbabilityMeasure μX]
    (t : Fin n → T) (A : (k : Fin n) → Fin (m k) → Set E)
    (hA_meas : ∀ k l, MeasurableSet (A k l))
    (hA_disj : ∀ k, Pairwise (Function.onFun Disjoint (A k)))
    (hA_univ : ∀ k, ⋃ l : Fin (m k), A k l = Set.univ) (w : FullPath m) :
    ((trajectoryPathSimplex μX t A hA_meas hA_disj hA_univ).weights w : ℝ) =
      μX.real {x | ∀ k, x (t k) ∈ A k (w k)} := by
  rw [trajectoryPathSimplex_weights, ENNReal.coe_toNNReal_eq_toReal, measureReal_def]

private theorem map_pathOfTraj_eq_categoricalMeasure (μX : Measure (T → E))
    [IsProbabilityMeasure μX] (t : Fin n → T) (A : (k : Fin n) → Fin (m k) → Set E)
    (hA_meas : ∀ k l, MeasurableSet (A k l))
    (hA_disj : ∀ k, Pairwise (Function.onFun Disjoint (A k)))
    (hA_univ : ∀ k, ⋃ l : Fin (m k), A k l = Set.univ) :
    μX.map (pathOfTraj t A hA_univ) =
      categoricalMeasure (trajectoryPathSimplex μX t A hA_meas hA_disj hA_univ) := by
  classical
  ext S _
  let F : Finset (FullPath m) := Finset.univ.filter (· ∈ S)
  have hS : S = ⋃ w ∈ F, {w} := by ext w; simp [F]
  have hdisj : (F : Set (FullPath m)).PairwiseDisjoint (fun w : FullPath m ↦ ({w} : Set _)) :=
    fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
  rw [hS, measure_biUnion_finset hdisj (fun _ _ ↦ .singleton _),
    measure_biUnion_finset hdisj (fun _ _ ↦ .singleton _)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Measure.map_apply (measurable_pathOfTraj t A hA_meas hA_disj hA_univ) (.singleton w),
    preimage_pathOfTraj_singleton hA_disj hA_univ, categoricalMeasure_singleton,
    trajectoryPathSimplex_weights, ENNReal.coe_toNNReal (measure_ne_top μX _)]

/-- One-time marginal weight of `trajectoryPathSimplex` at survey time `t k` and region `A k l`. -/
@[simp]
theorem oneTimeProb_trajectoryPathSimplex_weights (μX : Measure (T → E)) [IsProbabilityMeasure μX]
    (t : Fin n → T) (A : (k : Fin n) → Fin (m k) → Set E)
    (hA_meas : ∀ k l, MeasurableSet (A k l))
    (hA_disj : ∀ k, Pairwise (Function.onFun Disjoint (A k)))
    (hA_univ : ∀ k, ⋃ l : Fin (m k), A k l = Set.univ) (k : Fin n) (l : Fin (m k)) :
    (oneTimeProb (trajectoryPathSimplex μX t A hA_meas hA_disj hA_univ) k).weights l =
      (μX {x | x (t k) ∈ A k l}).toNNReal := by
  have hm := measurable_pathOfTraj t A hA_meas hA_disj hA_univ
  have hcat := congr_arg (fun ν ↦ (ν.map (fun w : FullPath m ↦ w k) {l}).toNNReal)
    (map_pathOfTraj_eq_categoricalMeasure μX t A hA_meas hA_disj hA_univ)
  rw [Measure.map_map (measurable_of_countable _) hm,
    Measure.map_apply ((measurable_of_countable _).comp hm) (.singleton l),
    map_categoricalMeasure, ← oneTimeProb_def, categoricalMeasure_singleton,
    ENNReal.toNNReal_coe] at hcat
  rw [← hcat]
  congr 2; ext x; simp [pathOfTraj_eq_iff hA_disj hA_univ]

/-- Real-valued one-time marginal probability of `trajectoryPathSimplex`. -/
theorem coe_oneTimeProb_trajectoryPathSimplex_weights (μX : Measure (T → E))
    [IsProbabilityMeasure μX] (t : Fin n → T) (A : (k : Fin n) → Fin (m k) → Set E)
    (hA_meas : ∀ k l, MeasurableSet (A k l))
    (hA_disj : ∀ k, Pairwise (Function.onFun Disjoint (A k)))
    (hA_univ : ∀ k, ⋃ l : Fin (m k), A k l = Set.univ) (k : Fin n) (l : Fin (m k)) :
    ((oneTimeProb (trajectoryPathSimplex μX t A hA_meas hA_disj hA_univ) k).weights l : ℝ) =
      μX.real {x | x (t k) ∈ A k l} := by
  rw [oneTimeProb_trajectoryPathSimplex_weights, ENNReal.coe_toNNReal_eq_toReal, measureReal_def]

/-- Two-time marginal weight of `trajectoryPathSimplex` at `(t k, t k')` and `(A k l, A k' l')`. -/
@[simp]
theorem twoTimeProb_trajectoryPathSimplex_weights (μX : Measure (T → E)) [IsProbabilityMeasure μX]
    (t : Fin n → T) (A : (k : Fin n) → Fin (m k) → Set E)
    (hA_meas : ∀ k l, MeasurableSet (A k l))
    (hA_disj : ∀ k, Pairwise (Function.onFun Disjoint (A k)))
    (hA_univ : ∀ k, ⋃ l : Fin (m k), A k l = Set.univ)
    (k k' : Fin n) (l : Fin (m k)) (l' : Fin (m k')) :
    (twoTimeProb (trajectoryPathSimplex μX t A hA_meas hA_disj hA_univ) k k').weights (l, l') =
      (μX {x | x (t k) ∈ A k l ∧ x (t k') ∈ A k' l'}).toNNReal := by
  have hm := measurable_pathOfTraj t A hA_meas hA_disj hA_univ
  have hcat := congr_arg (fun ν ↦ (ν.map (fun w : FullPath m ↦ (w k, w k')) {(l, l')}).toNNReal)
    (map_pathOfTraj_eq_categoricalMeasure μX t A hA_meas hA_disj hA_univ)
  rw [Measure.map_map (measurable_of_countable _) hm,
    Measure.map_apply ((measurable_of_countable _).comp hm) (.singleton (l, l')),
    map_categoricalMeasure, ← twoTimeProb_def, categoricalMeasure_singleton,
    ENNReal.toNNReal_coe] at hcat
  rw [← hcat]
  congr 2; ext x; simp [pathOfTraj_eq_iff hA_disj hA_univ]

/-- Real-valued two-time marginal probability of `trajectoryPathSimplex`. -/
theorem coe_twoTimeProb_trajectoryPathSimplex_weights (μX : Measure (T → E))
    [IsProbabilityMeasure μX] (t : Fin n → T) (A : (k : Fin n) → Fin (m k) → Set E)
    (hA_meas : ∀ k l, MeasurableSet (A k l))
    (hA_disj : ∀ k, Pairwise (Function.onFun Disjoint (A k)))
    (hA_univ : ∀ k, ⋃ l : Fin (m k), A k l = Set.univ)
    (k k' : Fin n) (l : Fin (m k)) (l' : Fin (m k')) :
    ((twoTimeProb (trajectoryPathSimplex μX t A hA_meas hA_disj hA_univ) k k').weights (l, l') :
        ℝ) =
      μX.real {x | x (t k) ∈ A k l ∧ x (t k') ∈ A k' l'} := by
  rw [twoTimeProb_trajectoryPathSimplex_weights, ENNReal.coe_toNNReal_eq_toReal, measureReal_def]

/-- For `N` i.i.d. trajectories `X : Fin N → Ω → T → E` with law `μX`, `surveyArrangement X t A`
follows `ecmMeasure N (trajectoryPathSimplex μX t A hA_meas hA_disj hA_univ)`. -/
theorem hasLaw_surveyArrangement_ecmMeasure {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μX : Measure (T → E)} [IsProbabilityMeasure μX]
    {X : Fin N → Ω → T → E} (t : Fin n → T) (A : (k : Fin n) → Fin (m k) → Set E)
    (hA_meas : ∀ k l, MeasurableSet (A k l))
    (hA_disj : ∀ k, Pairwise (Function.onFun Disjoint (A k)))
    (hA_univ : ∀ k, ⋃ l : Fin (m k), A k l = Set.univ)
    (hind : iIndepFun X P) (hX : ∀ j, HasLaw (X j) μX P) :
    HasLaw (surveyArrangement X t A)
      (ecmMeasure N (trajectoryPathSimplex μX t A hA_meas hA_disj hA_univ)) P := by
  have hm := measurable_pathOfTraj t A hA_meas hA_disj hA_univ
  have hY_ind : iIndepFun (fun j ω ↦ pathOfTraj t A hA_univ (X j ω)) P :=
    hind.comp (fun _ ↦ pathOfTraj t A hA_univ) (fun _ ↦ hm)
  have hY_law : ∀ j, HasLaw (fun ω ↦ pathOfTraj t A hA_univ (X j ω))
      (categoricalMeasure (trajectoryPathSimplex μX t A hA_meas hA_disj hA_univ)) P := fun j ↦
    (HasLaw.mk hm.aemeasurable
      (map_pathOfTraj_eq_categoricalMeasure μX t A hA_meas hA_disj hA_univ)).fun_comp (hX j)
  convert hasLaw_ecmCountOfTraj hY_ind hY_law using 1
  funext ω; ext ⟨k, l⟩; classical
  simp only [surveyArrangement_apply, abundanceCount_def, ecmCountOfTraj_apply]
  congr 1; ext j; simp [pathOfTraj_eq_iff hA_disj hA_univ]

/-- For i.i.d. trajectories `X : ℕ → Ω → T → E` with law `μX` independent of `N ~ Po(lam)`,
`poissonSurveyArrangement N X t A` has law
`ecmPoissonMeasure lam (trajectoryPathSimplex μX t A hA_meas hA_disj hA_univ)`. -/
theorem hasLaw_poissonSurveyArrangement_ecmPoissonMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam : ℝ≥0} {μX : Measure (T → E)} [IsProbabilityMeasure μX]
    {N : Ω → ℕ} {X : ℕ → Ω → T → E} (t : Fin n → T) (A : (k : Fin n) → Fin (m k) → Set E)
    (hA_meas : ∀ k l, MeasurableSet (A k l))
    (hA_disj : ∀ k, Pairwise (Function.onFun Disjoint (A k)))
    (hA_univ : ∀ k, ⋃ l : Fin (m k), A k l = Set.univ)
    (hind : iIndepFun X P) (hX : ∀ j, HasLaw (X j) μX P)
    (hN : HasLaw N (poissonMeasure lam) P) (hNX : IndepFun N (fun ω j ↦ X j ω) P) :
    HasLaw (poissonSurveyArrangement N X t A)
      (ecmPoissonMeasure lam (trajectoryPathSimplex μX t A hA_meas hA_disj hA_univ)) P := by
  have hm := measurable_pathOfTraj t A hA_meas hA_disj hA_univ
  have hY_ind : iIndepFun (fun j ω ↦ pathOfTraj t A hA_univ (X j ω)) P :=
    hind.comp (fun _ ↦ pathOfTraj t A hA_univ) (fun _ ↦ hm)
  have hY_law : ∀ j, HasLaw (fun ω ↦ pathOfTraj t A hA_univ (X j ω))
      (categoricalMeasure (trajectoryPathSimplex μX t A hA_meas hA_disj hA_univ)) P := fun j ↦
    (HasLaw.mk hm.aemeasurable
      (map_pathOfTraj_eq_categoricalMeasure μX t A hA_meas hA_disj hA_univ)).fun_comp (hX j)
  have hNY : IndepFun N (fun ω j ↦ pathOfTraj t A hA_univ (X j ω)) P :=
    hNX.comp measurable_id (Measurable.of_eval fun j ↦ hm.comp (measurable_pi_apply j))
  convert hasLaw_ecmPoisson_of_poisson_size hY_ind hY_law hN hNY using 1
  funext ω; ext ⟨k, l⟩; classical
  simp only [poissonSurveyArrangement_apply]
  congr 1; ext j; simp [pathOfTraj_eq_iff hA_disj hA_univ]

/-- At each survey time `t k`, `poissonSurveyArrangement N X t A` forms mutually independent
Poisson counts across `l : Fin (m k)` with rates `lam * (μX {x | x (t k) ∈ A k l}).toNNReal` and
real expectation `(lam : ℝ) * μX.real {x | x (t k) ∈ A k l}`. -/
theorem hasLaw_timeSlice_poissonSurveyArrangement {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam : ℝ≥0} {μX : Measure (T → E)} [IsProbabilityMeasure μX]
    {N : Ω → ℕ} {X : ℕ → Ω → T → E} (t : Fin n → T) (A : (k : Fin n) → Fin (m k) → Set E)
    (hA_meas : ∀ k l, MeasurableSet (A k l))
    (hA_disj : ∀ k, Pairwise (Function.onFun Disjoint (A k)))
    (hA_univ : ∀ k, ⋃ l : Fin (m k), A k l = Set.univ)
    (hind : iIndepFun X P) (hX : ∀ j, HasLaw (X j) μX P)
    (hN : HasLaw N (poissonMeasure lam) P) (hNX : IndepFun N (fun ω j ↦ X j ω) P) (k : Fin n) :
    HasLaw (fun ω ↦ timeSlice (poissonSurveyArrangement N X t A ω) k)
        (Measure.pi fun l : Fin (m k) ↦
          poissonMeasure (lam * (μX {x | x (t k) ∈ A k l}).toNNReal)) P ∧
      iIndepFun (fun l ω ↦ poissonSurveyArrangement N X t A ω ⟨k, l⟩) P ∧
      ∀ l : Fin (m k), ∫ ω, (poissonSurveyArrangement N X t A ω ⟨k, l⟩ : ℝ) ∂P =
        (lam : ℝ) * μX.real {x | x (t k) ∈ A k l} := by
  have hQ := hasLaw_poissonSurveyArrangement_ecmPoissonMeasure t A hA_meas hA_disj hA_univ
    hind hX hN hNX
  refine ⟨?_, iIndepFun_timeSlice_of_hasLaw_ecmPoissonMeasure hQ, fun l ↦ ?_⟩
  · simpa only [oneTimeProb_trajectoryPathSimplex_weights] using
      hasLaw_timeSlice_of_hasLaw_ecmPoissonMeasure (k := k) hQ
  · rw [integral_of_hasLaw_ecmPoissonMeasure hQ k l, coe_oneTimeProb_trajectoryPathSimplex_weights]

/-- Cross-time bivariate Poisson marginal law for survey abundance counts at distinct times
`k ≠ k'`, with joint rate `lam * P(X (t k) ∈ A k l ∧ X (t k') ∈ A k' l')` and marginal rates
`lam * P(X (t k) ∈ A k l)` and `lam * P(X (t k') ∈ A k' l')`. -/
theorem hasLaw_pair_poissonSurveyArrangement {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam : ℝ≥0} {μX : Measure (T → E)} [IsProbabilityMeasure μX]
    {N : Ω → ℕ} {X : ℕ → Ω → T → E} (t : Fin n → T) (A : (k : Fin n) → Fin (m k) → Set E)
    (hA_meas : ∀ k l, MeasurableSet (A k l))
    (hA_disj : ∀ k, Pairwise (Function.onFun Disjoint (A k)))
    (hA_univ : ∀ k, ⋃ l : Fin (m k), A k l = Set.univ)
    (hind : iIndepFun X P) (hX : ∀ j, HasLaw (X j) μX P)
    (hN : HasLaw N (poissonMeasure lam) P) (hNX : IndepFun N (fun ω j ↦ X j ω) P)
    {k k' : Fin n} (hk : k ≠ k') (l : Fin (m k)) (l' : Fin (m k')) :
    HasLaw (fun ω ↦ (poissonSurveyArrangement N X t A ω ⟨k, l⟩,
        poissonSurveyArrangement N X t A ω ⟨k', l'⟩))
      (bivariatePoissonMeasure (ecmIsBivariatePoissonParam lam
        (trajectoryPathSimplex μX t A hA_meas hA_disj hA_univ) k k' l l')) P :=
  hasLaw_pair_of_hasLaw_ecmPoissonMeasure hk l l'
    (hasLaw_poissonSurveyArrangement_ecmPoissonMeasure t A hA_meas hA_disj hA_univ
      hind hX hN hNX)

/-- Spatial inhomogeneous Poisson process property at any time `s : T`: for any finite family of
pairwise disjoint measurable regions `B : Fin r → Set E` (not required to cover `Set.univ`), the
random-population counts in `B l` over `Finset.range (N ω)` are mutually independent Poisson
variables with rates `lam * (μX {x | x s ∈ B l}).toNNReal`. -/
theorem hasLaw_disjoint_poissonAbundanceCount {r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam : ℝ≥0} {μX : Measure (T → E)} [IsProbabilityMeasure μX]
    {N : Ω → ℕ} {X : ℕ → Ω → T → E} (s : T) (B : Fin r → Set E)
    (hB_meas : ∀ l, MeasurableSet (B l))
    (hB_disj : Pairwise (Function.onFun Disjoint B))
    (hind : iIndepFun X P) (hX : ∀ j, HasLaw (X j) μX P)
    (hN : HasLaw N (poissonMeasure lam) P) (hNX : IndepFun N (fun ω j ↦ X j ω) P) :
    HasLaw (fun ω (l : Fin r) ↦ @Finset.card ℕ
        (by classical exact (Finset.range (N ω)).filter fun j ↦ X j ω s ∈ B l))
      (Measure.pi fun l : Fin r ↦ poissonMeasure (lam * (μX {x | x s ∈ B l}).toNNReal)) P ∧
    iIndepFun (fun (l : Fin r) ω ↦ @Finset.card ℕ
        (by classical exact (Finset.range (N ω)).filter fun j ↦ X j ω s ∈ B l)) P := by
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  let A' : (k : Fin 1) → Fin (r + 1) → Set E :=
    fun _ ↦ Fin.snoc B (Set.univ \ ⋃ l : Fin r, B l)
  have hA'_meas : ∀ (k : Fin 1) (l : Fin (r + 1)), MeasurableSet (A' k l) := fun _ ↦
    Fin.lastCases (by simp only [A', Fin.snoc_last]; exact .diff .univ (.iUnion hB_meas))
      (fun l ↦ by simp [A', Fin.snoc_castSucc, hB_meas l])
  have hA'_disj : ∀ k : Fin 1, Pairwise (Function.onFun Disjoint (A' k)) := fun _ i₁ i₂ hne ↦ by
    rcases Fin.eq_castSucc_or_eq_last i₁ with ⟨j₁, rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last i₂ with ⟨j₂, rfl⟩ | rfl
    · simp only [Function.onFun, A', Fin.snoc_castSucc]
      exact hB_disj fun h ↦ hne (congr_arg Fin.castSucc h)
    · simp only [Function.onFun, A', Fin.snoc_castSucc, Fin.snoc_last]
      exact Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.2 (Set.mem_iUnion.mpr ⟨j₁, hx₁⟩)
    · simp only [Function.onFun, A', Fin.snoc_castSucc, Fin.snoc_last]
      exact Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2 (Set.mem_iUnion.mpr ⟨j₂, hx₂⟩)
    · exact absurd rfl hne
  have hA'_univ : ∀ k : Fin 1, ⋃ l : Fin (r + 1), A' k l = Set.univ := fun _ ↦ by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hx : ∃ j : Fin r, x ∈ B j
    · rcases hx with ⟨j, hxj⟩; exact ⟨Fin.castSucc j, by simpa [A', Fin.snoc_castSucc] using hxj⟩
    · exact ⟨Fin.last r, by simp [A', Fin.snoc_last, hx]⟩
  have hQ := hasLaw_poissonSurveyArrangement_ecmPoissonMeasure (m := fun _ : Fin 1 ↦ r + 1)
    (fun _ ↦ s) A' hA'_meas hA'_disj hA'_univ hind hX hN hNX
  have hind_all := (hasLaw_timeSlice_poissonSurveyArrangement (m := fun _ : Fin 1 ↦ r + 1)
    (fun _ ↦ s) A' hA'_meas hA'_disj hA'_univ hind hX hN hNX 0).2.1
  have hind_sub : iIndepFun (fun (l : Fin r) ω ↦
      poissonSurveyArrangement N X (fun _ : Fin 1 ↦ s) A' ω ⟨0, Fin.castSucc l⟩) P :=
    hind_all.precomp (Fin.castSucc_injective r)
  have hmarg_sub : ∀ l : Fin r, HasLaw (fun ω ↦
      poissonSurveyArrangement N X (fun _ : Fin 1 ↦ s) A' ω ⟨0, Fin.castSucc l⟩)
      (poissonMeasure (lam * (μX {x | x s ∈ B l}).toNNReal)) P := fun l ↦ by
    simpa only [oneTimeProb_trajectoryPathSimplex_weights, A', Fin.snoc_castSucc] using
      hasLaw_component_of_hasLaw_ecmPoissonMeasure (k := 0) (Fin.castSucc l) hQ
  have heq : (fun (l : Fin r) ω ↦
      poissonSurveyArrangement N X (fun _ : Fin 1 ↦ s) A' ω ⟨0, Fin.castSucc l⟩) =
      fun (l : Fin r) ω ↦ @Finset.card ℕ
        (by classical exact (Finset.range (N ω)).filter fun j ↦ X j ω s ∈ B l) := by
    funext l ω; classical simp only [poissonSurveyArrangement_apply]
    congr 1; ext j; simp [A', Fin.snoc_castSucc]
  refine ⟨?_, heq ▸ hind_sub⟩
  exact (heq ▸ hind_sub).hasLaw_pi fun l ↦ congr_fun heq l ▸ hmarg_sub l

end MovingIndividuals

/-! ### 2. Behavioral Trajectory Mixture Measures (Section 5.1.2) -/

/-- Convex behavioral mixture law `α μB + (1 - α) μO` on trajectory space `T → E`. -/
def trajectoryMixtureMeasure {T E : Type*} [MeasurableSpace E] (α : ℝ)
    (μB μO : Measure (T → E)) : Measure (T → E) :=
  ENNReal.ofReal α • μB + ENNReal.ofReal (1 - α) • μO

/-- Defining equation for `trajectoryMixtureMeasure`. -/
theorem trajectoryMixtureMeasure_def {T E : Type*} [MeasurableSpace E] (α : ℝ)
    (μB μO : Measure (T → E)) :
    trajectoryMixtureMeasure α μB μO = ENNReal.ofReal α • μB + ENNReal.ofReal (1 - α) • μO := (rfl)

/-- For `0 ≤ α ≤ 1` and probability measures `μB, μO`, `trajectoryMixtureMeasure α μB μO` is a
probability measure. -/
theorem isProbabilityMeasure_trajectoryMixtureMeasure {T E : Type*} [MeasurableSpace E]
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (μB μO : Measure (T → E)) [IsProbabilityMeasure μB] [IsProbabilityMeasure μO] :
    IsProbabilityMeasure (trajectoryMixtureMeasure α μB μO) := by
  refine isProbabilityMeasure_iff.mpr ?_
  rw [trajectoryMixtureMeasure_def, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add hα₀ (sub_nonneg.mpr hα₁),
    add_sub_cancel, ENNReal.ofReal_one]

private theorem trajectoryMixtureMeasure_real_apply {T E : Type*} [MeasurableSpace E]
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (μB μO : Measure (T → E)) [IsProbabilityMeasure μB] [IsProbabilityMeasure μO]
    (S : Set (T → E)) :
    (trajectoryMixtureMeasure α μB μO).real S = α * μB.real S + (1 - α) * μO.real S := by
  simp only [measureReal_def, trajectoryMixtureMeasure_def, add_apply, smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μB S))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μO S)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hα₀,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hα₁)]

/-- One-time marginal decomposition of a behavioral mixture trajectory law on `Measure.real`. -/
theorem trajectoryMixtureMeasure_oneTime_real {T E : Type*} [MeasurableSpace E]
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (μB μO : Measure (T → E)) [IsProbabilityMeasure μB] [IsProbabilityMeasure μO]
    (s : T) (B : Set E) :
    (trajectoryMixtureMeasure α μB μO).real {x | x s ∈ B} =
      α * μB.real {x | x s ∈ B} + (1 - α) * μO.real {x | x s ∈ B} :=
  trajectoryMixtureMeasure_real_apply hα₀ hα₁ μB μO {x | x s ∈ B}

/-- Two-time marginal decomposition of a behavioral mixture trajectory law on `Measure.real`. -/
theorem trajectoryMixtureMeasure_twoTime_real {T E : Type*} [MeasurableSpace E]
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (μB μO : Measure (T → E)) [IsProbabilityMeasure μB] [IsProbabilityMeasure μO]
    (s₁ s₂ : T) (B₁ B₂ : Set E) :
    (trajectoryMixtureMeasure α μB μO).real {x | x s₁ ∈ B₁ ∧ x s₂ ∈ B₂} =
      α * μB.real {x | x s₁ ∈ B₁ ∧ x s₂ ∈ B₂} +
        (1 - α) * μO.real {x | x s₁ ∈ B₁ ∧ x s₂ ∈ B₂} :=
  trajectoryMixtureMeasure_real_apply hα₀ hα₁ μB μO {x | x s₁ ∈ B₁ ∧ x s₂ ∈ B₂}

/-- One-time marginal probabilities of `trajectoryPathSimplex` under a behavioral mixture law. -/
theorem oneTimeProb_trajectoryMixtureMeasure {n : ℕ} {m : Fin n → ℕ} {T E : Type*}
    [MeasurableSpace E] {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (μB μO : Measure (T → E)) [IsProbabilityMeasure μB] [IsProbabilityMeasure μO]
    (t : Fin n → T) (A : (k : Fin n) → Fin (m k) → Set E)
    (hA_meas : ∀ k l, MeasurableSet (A k l))
    (hA_disj : ∀ k, Pairwise (Function.onFun Disjoint (A k)))
    (hA_univ : ∀ k, ⋃ l : Fin (m k), A k l = Set.univ) (k : Fin n) (l : Fin (m k)) :
    let _ : IsProbabilityMeasure (trajectoryMixtureMeasure α μB μO) :=
      isProbabilityMeasure_trajectoryMixtureMeasure hα₀ hα₁ μB μO
    ((oneTimeProb (trajectoryPathSimplex (trajectoryMixtureMeasure α μB μO)
        t A hA_meas hA_disj hA_univ) k).weights l : ℝ) =
      α * ((oneTimeProb (trajectoryPathSimplex μB t A hA_meas hA_disj hA_univ) k).weights l : ℝ) +
        (1 - α) * ((oneTimeProb (trajectoryPathSimplex μO t A hA_meas hA_disj hA_univ)
          k).weights l : ℝ) := by
  intro _
  simp_rw [coe_oneTimeProb_trajectoryPathSimplex_weights]
  exact trajectoryMixtureMeasure_oneTime_real hα₀ hα₁ μB μO (t k) (A k l)

/-- Two-time marginal probabilities of `trajectoryPathSimplex` under a behavioral mixture law. -/
theorem twoTimeProb_trajectoryMixtureMeasure {n : ℕ} {m : Fin n → ℕ} {T E : Type*}
    [MeasurableSpace E] {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (μB μO : Measure (T → E)) [IsProbabilityMeasure μB] [IsProbabilityMeasure μO]
    (t : Fin n → T) (A : (k : Fin n) → Fin (m k) → Set E)
    (hA_meas : ∀ k l, MeasurableSet (A k l))
    (hA_disj : ∀ k, Pairwise (Function.onFun Disjoint (A k)))
    (hA_univ : ∀ k, ⋃ l : Fin (m k), A k l = Set.univ)
    (k k' : Fin n) (l : Fin (m k)) (l' : Fin (m k')) :
    let _ : IsProbabilityMeasure (trajectoryMixtureMeasure α μB μO) :=
      isProbabilityMeasure_trajectoryMixtureMeasure hα₀ hα₁ μB μO
    ((twoTimeProb (trajectoryPathSimplex (trajectoryMixtureMeasure α μB μO)
        t A hA_meas hA_disj hA_univ) k k').weights (l, l') : ℝ) =
      α * ((twoTimeProb (trajectoryPathSimplex μB t A hA_meas hA_disj hA_univ)
          k k').weights (l, l') : ℝ) +
        (1 - α) * ((twoTimeProb (trajectoryPathSimplex μO t A hA_meas hA_disj hA_univ)
          k k').weights (l, l') : ℝ) := by
  intro _
  simp_rw [coe_twoTimeProb_trajectoryPathSimplex_weights]
  exact trajectoryMixtureMeasure_twoTime_real hα₀ hα₁ μB μO (t k) (t k') (A k l) (A k' l')

/-! ### 3. Two-Round Multi-District Vote Transfer (Section 5.2) -/

private theorem sumIndepMultinomial_eq_of_condTransition {m : Fin 2 → ℕ} {N : ℕ}
    {p : StdSimplex ℝ≥0 (FullPath m)} {K : Fin (m 0) → StdSimplex ℝ≥0 (Fin (m 1))}
    (hK : ∀ l, (oneTimeProb p 0).weights l ≠ 0 → condTransitionSimplex p 0 1 l = K l)
    {q1 : Fin (m 0) → ℕ} (hq1 : ecmMeasure N p {r | timeSlice r 0 = q1} ≠ 0) :
    sumIndepMultinomial p 0 1 q1 =
      (Measure.pi fun l : Fin (m 0) ↦ multinomialMeasure (q1 l) (K l)).map
        (fun z ↦ ∑ l : Fin (m 0), z l) := by
  have hmult : multinomialMeasure N (oneTimeProb p 0) {q1} ≠ 0 := by
    rwa [← map_timeSlice_ecmMeasure N p 0,
      Measure.map_apply (measurable_timeSlice 0) (.singleton q1)]
  have hsupp := (multinomialMeasure_singleton_ne_zero_iff N (oneTimeProb p 0) q1).mp hmult |>.2
  rw [sumIndepMultinomial_def]; congr 2; funext l
  by_cases hql : q1 l = 0
  · rw [hql, multinomialMeasure_zero, multinomialMeasure_zero]
  · rw [hK l (hsupp l hql)]

/-- Joint conditional probability across `nD` independent electoral districts of observing
second-round count vectors `q2` given first-round count vectors `q1` when all districts share
identical conditional transition simplices `K` on positive-probability first-round options. -/
theorem voteTransfer_cond_prob {m : Fin 2 → ℕ} {nD : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Fin nD → ℕ} {p : Fin nD → StdSimplex ℝ≥0 (FullPath m)}
    {Q : (j : Fin nD) → Ω → ECMIndex m → ℕ}
    (hind : iIndepFun Q P) (hQ : ∀ j, HasLaw (Q j) (ecmMeasure (N j) (p j)) P)
    (K : Fin (m 0) → StdSimplex ℝ≥0 (Fin (m 1)))
    (hK : ∀ j l, (oneTimeProb (p j) 0).weights l ≠ 0 → condTransitionSimplex (p j) 0 1 l = K l)
    (q1 : Fin nD → Fin (m 0) → ℕ) (q2 : Fin nD → Fin (m 1) → ℕ)
    (hq1 : ∀ j, P {ω | timeSlice (Q j ω) 0 = q1 j} ≠ 0) :
    (P[| {ω | ∀ j, timeSlice (Q j ω) 0 = q1 j}]).real
        {ω | ∀ j, timeSlice (Q j ω) 1 = q2 j} =
      ∏ j : Fin nD,
        ((Measure.pi fun l : Fin (m 0) ↦ multinomialMeasure (q1 j l) (K l)).map
          (fun z ↦ ∑ l : Fin (m 0), z l)).real {q2 j} := by
  have hpi : HasLaw (fun ω j ↦ Q j ω)
      (Measure.pi fun j : Fin nD ↦ ecmMeasure (N j) (p j)) P := hind.hasLaw_pi hQ
  let E1 : (j : Fin nD) → Set (ECMIndex m → ℕ) := fun j ↦ {r | timeSlice r 0 = q1 j}
  let E2 : (j : Fin nD) → Set (ECMIndex m → ℕ) := fun j ↦ {r | timeSlice r 1 = q2 j}
  have hE1_meas : ∀ j, MeasurableSet (E1 j) := fun j ↦ measurable_timeSlice 0 (.singleton (q1 j))
  have hE2_meas : ∀ j, MeasurableSet (E2 j) := fun j ↦ measurable_timeSlice 1 (.singleton (q2 j))
  have hA1_pre : {ω | ∀ j, timeSlice (Q j ω) 0 = q1 j} =
      (fun ω j ↦ Q j ω) ⁻¹' Set.pi Set.univ E1 := by ext ω; simp [E1]
  have hA12_pre : ({ω | ∀ j, timeSlice (Q j ω) 1 = q2 j} ∩
        {ω | ∀ j, timeSlice (Q j ω) 0 = q1 j}) =
      (fun ω j ↦ Q j ω) ⁻¹' Set.pi Set.univ (fun j ↦ E1 j ∩ E2 j) := by
    ext ω; simp [E1, E2, and_comm, forall_and]
  have hnull : NullMeasurableSet {ω | ∀ j, timeSlice (Q j ω) 0 = q1 j} P :=
    hA1_pre ▸ hpi.aemeasurable.nullMeasurableSet_preimage (MeasurableSet.univ_pi hE1_meas)
  have hPA1 : P {ω | ∀ j, timeSlice (Q j ω) 0 = q1 j} =
      ∏ j : Fin nD, ecmMeasure (N j) (p j) (E1 j) := by
    rw [hA1_pre, ← Measure.map_apply_of_aemeasurable hpi.aemeasurable
      (MeasurableSet.univ_pi hE1_meas), hpi.map_eq, Measure.pi_pi]
  have hPA12 : P ({ω | ∀ j, timeSlice (Q j ω) 1 = q2 j} ∩
        {ω | ∀ j, timeSlice (Q j ω) 0 = q1 j}) =
      ∏ j : Fin nD, ecmMeasure (N j) (p j) (E1 j ∩ E2 j) := by
    rw [hA12_pre, ← Measure.map_apply_of_aemeasurable hpi.aemeasurable
      (MeasurableSet.univ_pi fun j ↦ (hE1_meas j).inter (hE2_meas j)), hpi.map_eq, Measure.pi_pi]
  have hcond_enn : (P[| {ω | ∀ j, timeSlice (Q j ω) 0 = q1 j}])
        {ω | ∀ j, timeSlice (Q j ω) 1 = q2 j} =
      ∏ j : Fin nD, ((Measure.pi fun l : Fin (m 0) ↦ multinomialMeasure (q1 j l) (K l)).map
        (fun z ↦ ∑ l : Fin (m 0), z l)) {q2 j} := by
    rw [ProbabilityTheory.cond, smul_apply, smul_eq_mul, Measure.restrict_apply₀' hnull, hPA1,
      hPA12, ENNReal.prod_inv_distrib (fun _ _ _ _ _ ↦ Or.inr (measure_ne_top _ _)),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hqj : ecmMeasure (N j) (p j) (E1 j) ≠ 0 := (hQ j).measure_eq (hE1_meas j) ▸ hq1 j
    have hstep := congr_arg (fun ν ↦ ν {q2 j})
      (cond_timeSlice_ecmMeasure (k := (0 : Fin 2)) (k' := (1 : Fin 2)) (by decide) hqj)
    rw [Measure.map_apply (measurable_timeSlice 1) (.singleton (q2 j)),
      cond_apply (hE1_meas j), sumIndepMultinomial_eq_of_condTransition (hK j) hqj] at hstep
    exact hstep
  rw [measureReal_def, hcond_enn, ENNReal.toReal_prod]; rfl

/-- Two-round vote-transfer conditional log-likelihood decomposition across `nD` independent
electoral districts sharing identical transition simplices `K` on positive-probability first-round
options. -/
theorem voteTransfer_cond_logLikelihood {m : Fin 2 → ℕ} {nD : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Fin nD → ℕ} {p : Fin nD → StdSimplex ℝ≥0 (FullPath m)}
    {Q : (j : Fin nD) → Ω → ECMIndex m → ℕ}
    (hind : iIndepFun Q P) (hQ : ∀ j, HasLaw (Q j) (ecmMeasure (N j) (p j)) P)
    (K : Fin (m 0) → StdSimplex ℝ≥0 (Fin (m 1)))
    (hK : ∀ j l, (oneTimeProb (p j) 0).weights l ≠ 0 → condTransitionSimplex (p j) 0 1 l = K l)
    (q1 : Fin nD → Fin (m 0) → ℕ) (q2 : Fin nD → Fin (m 1) → ℕ)
    (hq1 : ∀ j, P {ω | timeSlice (Q j ω) 0 = q1 j} ≠ 0)
    (hq2 : ∀ j, (sumIndepMultinomial (p j) 0 1 (q1 j)).real {q2 j} ≠ 0) :
    Real.log ((P[| {ω | ∀ j, timeSlice (Q j ω) 0 = q1 j}]).real
        {ω | ∀ j, timeSlice (Q j ω) 1 = q2 j}) =
      ∑ j : Fin nD,
        Real.log (((Measure.pi fun l : Fin (m 0) ↦ multinomialMeasure (q1 j l) (K l)).map
          (fun z ↦ ∑ l : Fin (m 0), z l)).real {q2 j}) := by
  rw [voteTransfer_cond_prob hind hQ K hK q1 q2 hq1, Real.log_prod]
  intro j _
  have hE1 : MeasurableSet {r : ECMIndex m → ℕ | timeSlice r 0 = q1 j} :=
    measurable_timeSlice 0 (.singleton (q1 j))
  have hqj : ecmMeasure (N j) (p j) {r | timeSlice r 0 = q1 j} ≠ 0 :=
    (hQ j).measure_eq hE1 ▸ hq1 j
  rw [← sumIndepMultinomial_eq_of_condTransition (hK j) hqj]; exact hq2 j

end Papers.arxiv_2505_20151

end

end
