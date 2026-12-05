module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Stephenson, Alex Newcombe, Eric
   Piette, Dennis Soemers, "Best Agent Identification for General Game Playing",
   arXiv:2507.00451 (v1), https://arxiv.org/abs/2507.00451. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00451.RCPPAC

/-!
# One-Pull-Initialized RCP + PAC Execution and Fixed-Confidence Guarantees

Formalizes the 1-pull initialization phase from Section 5.3 of `arXiv:2507.00451v1` (*Best Agent
Identification for General Game Playing*): every bandit-arm pair `(m, k)` is pulled once across the
first `totalArms K` rounds, after which Algorithm 1 (`RCP`) continues from counts `fun _ _ ↦ 1`
and empirical means `fun m k ↦ X m k 0`. Establishes batch-state equivalence, positivity of pull
counts for all `t ≥ totalArms K`, measurability, and end-to-end fixed-confidence PAC guarantees.

## Main declarations

* `Papers.«arxiv-2507.00451».initArmOrder`: Canonical enumeration `Fin (totalArms K) ≃ ArmIndex K`.
* `Papers.«arxiv-2507.00451».rcpPACInitPullSeq`, `Papers.«arxiv-2507.00451».rcpPACInitRecommend`,
  `Papers.«arxiv-2507.00451».rcpPACInitStoppingTime`: 1-pull-initialized `RCP + PAC` execution.
* `Papers.«arxiv-2507.00451».pullCount_rcpPACInitPullSeq_totalArms`,
  `Papers.«arxiv-2507.00451».one_le_pullCount_rcpPACInitPullSeq`,
  `Papers.«arxiv-2507.00451».rcpPACInitPullSeq_eq_chooseArm`: Initialization counts, positivity, and
  batch `defaultChooseArm` characterization for `t ≥ totalArms K`.
* `Papers.«arxiv-2507.00451».rcpPACInit_prob_uniformCoverageEvent_ge`,
  `Papers.«arxiv-2507.00451».rcpPACInit_prob_exists_notMem_optimalArms_le`,
  `Papers.«arxiv-2507.00451».rcpPACInit_avgProbError_le`,
  `Papers.«arxiv-2507.00451».rcpPACInit_prob_simpleRegret_eq_zero_ge`,
  `Papers.«arxiv-2507.00451».rcpPACInit_expectedSimpleRegret_le`: Fixed-confidence PAC bounds.

## Source correspondence

* Section 5.3 (initial single-pull sweep) & Appendix D (`\label{lem:uniform_coverage}`,
  `\label{eq:stop_rule_full}`): all definitions and fixed-confidence guarantees in this module.

## Formalization notes

See `README.md#formalization-notes` (Note 3): 1-pull initialization circumvents zero-pull
starvation under Algorithm 1 with `(0, 1)` unpulled confidence bounds.
-/

public section

open MeasureTheory ProbabilityTheory Finset

namespace Papers.arxiv_2507_00451

section RCPPACInit

variable {M : ℕ} {K : Fin M → ℕ} [NeZero M] [∀ m, NeZero (K m)]

/-- Canonical enumeration of `ArmIndex K` for the initial single-pull sweep (Section 5.3). -/
noncomputable def initArmOrder (K : Fin M → ℕ) : Fin (totalArms K) ≃ ArmIndex K :=
  (Fintype.equivFinOfCardEq (card_armIndex K)).symm

/-- Arm-pull trajectory of `RCP + PAC` initialized by pulling each bandit-arm pair once across
the first `totalArms K` rounds (Section 5.3), then running `rcpContinuePullSeq`. -/
noncomputable def rcpPACInitPullSeq (δ : ℝ) (X : (m : Fin M) → Fin (K m) → ℕ → ℝ) (t : ℕ) :
    ArmIndex K :=
  if ht : t < totalArms K then initArmOrder K ⟨t, ht⟩
  else
    rcpContinuePullSeq (pacCI δ (totalArms K)) defaultChooseArm X (totalArms K)
      (fun _ _ ↦ 1) (fun m k ↦ X m k 0) (t - totalArms K)

/-- Closed-form initial-sweep value of `rcpPACInitPullSeq` for `t < totalArms K`. -/
theorem rcpPACInitPullSeq_of_lt (δ : ℝ) (X : (m : Fin M) → Fin (K m) → ℕ → ℝ) {t : ℕ}
    (ht : t < totalArms K) : rcpPACInitPullSeq δ X t = initArmOrder K ⟨t, ht⟩ := by
  rw [rcpPACInitPullSeq, dite_eq_left ht]

/-- Resumed-phase value of `rcpPACInitPullSeq` for `totalArms K ≤ t`. -/
theorem rcpPACInitPullSeq_of_le (δ : ℝ) (X : (m : Fin M) → Fin (K m) → ℕ → ℝ) {t : ℕ}
    (ht : totalArms K ≤ t) :
    rcpPACInitPullSeq δ X t =
      rcpContinuePullSeq (pacCI δ (totalArms K)) defaultChooseArm X (totalArms K)
        (fun _ _ ↦ 1) (fun m k ↦ X m k 0) (t - totalArms K) := by
  rw [rcpPACInitPullSeq, dite_eq_right (Nat.not_lt.mpr ht)]

/-- Empirical best-arm recommendations of 1-pull-initialized `RCP + PAC` after `t` rounds. -/
noncomputable def rcpPACInitRecommend (δ : ℝ) (X : (m : Fin M) → Fin (K m) → ℕ → ℝ) (t : ℕ) :
    (m : Fin M) → Fin (K m) :=
  fun m ↦ defaultChooseInBandit (empiricalMean (rcpPACInitPullSeq δ X) X t m)

theorem rcpPACInitRecommend_def (δ : ℝ) (X : (m : Fin M) → Fin (K m) → ℕ → ℝ) (t : ℕ) :
    rcpPACInitRecommend δ X t =
      fun m ↦ defaultChooseInBandit (empiricalMean (rcpPACInitPullSeq δ X) X t m) := by rfl

/-- First-hitting confidence-separation stopping time of 1-pull-initialized `RCP + PAC`. -/
noncomputable def rcpPACInitStoppingTime {Ω : Type*} (δ : ℝ)
    (X : (m : Fin M) → Fin (K m) → ℕ → Ω → ℝ) : Ω → ℕ :=
  pacStoppingTime
    (fun ω t m k ↦ (armPacInterval δ
      (fun ω' ↦ rcpPACInitPullSeq δ (fun m' k' s ↦ X m' k' s ω')) X ω t m k).1)
    (fun ω t m k ↦ (armPacInterval δ
      (fun ω' ↦ rcpPACInitPullSeq δ (fun m' k' s ↦ X m' k' s ω')) X ω t m k).2)
    (fun ω t ↦ rcpPACInitRecommend δ (fun m' k' s ↦ X m' k' s ω) t)

theorem rcpPACInitStoppingTime_def {Ω : Type*} (δ : ℝ)
    (X : (m : Fin M) → Fin (K m) → ℕ → Ω → ℝ) :
    rcpPACInitStoppingTime δ X =
      pacStoppingTime
        (fun ω t m k ↦ (armPacInterval δ
          (fun ω' ↦ rcpPACInitPullSeq δ (fun m' k' s ↦ X m' k' s ω')) X ω t m k).1)
        (fun ω t m k ↦ (armPacInterval δ
          (fun ω' ↦ rcpPACInitPullSeq δ (fun m' k' s ↦ X m' k' s ω')) X ω t m k).2)
        (fun ω t ↦ rcpPACInitRecommend δ (fun m' k' s ↦ X m' k' s ω) t) := by rfl

/-- After `totalArms K` rounds, every bandit-arm pair has been pulled exactly once under
`rcpPACInitPullSeq`. -/
theorem pullCount_rcpPACInitPullSeq_totalArms (δ : ℝ)
    (X : (m : Fin M) → Fin (K m) → ℕ → ℝ) (m : Fin M) (k : Fin (K m)) :
    pullCount (rcpPACInitPullSeq δ X) (totalArms K) m k = 1 := by
  rw [pullCount_def]
  let idx : Fin (totalArms K) := (initArmOrder K).symm ⟨m, k⟩
  have hfilt : (Finset.range (totalArms K)).filter
      (fun s ↦ rcpPACInitPullSeq δ X s = ⟨m, k⟩) = {idx.val} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hs, hEq⟩
      rw [rcpPACInitPullSeq_of_lt δ X hs] at hEq
      exact congrArg Fin.val ((initArmOrder K).symm_apply_eq.mpr hEq.symm).symm
    · rintro rfl
      refine ⟨idx.isLt, ?_⟩
      rw [rcpPACInitPullSeq_of_lt δ X idx.isLt]
      exact (initArmOrder K).apply_symm_apply ⟨m, k⟩
  rw [hfilt, Finset.card_singleton]

/-- After `totalArms K` rounds, each arm's empirical mean under `rcpPACInitPullSeq` equals its
first reward observation `X m k 0`. -/
theorem empiricalMean_rcpPACInitPullSeq_totalArms (δ : ℝ)
    (X : (m : Fin M) → Fin (K m) → ℕ → ℝ) (m : Fin M) (k : Fin (K m)) :
    empiricalMean (rcpPACInitPullSeq δ X) X (totalArms K) m k = X m k 0 := by
  rw [empiricalMean_def, pullCount_rcpPACInitPullSeq_totalArms, sampleMean_of_ne_zero _ one_ne_zero]
  simp

private theorem rcpPACInitPullSeq_state_add (δ : ℝ) (X : (m : Fin M) → Fin (K m) → ℕ → ℝ)
    (s : ℕ) :
    pullCount (rcpPACInitPullSeq δ X) (totalArms K + s) =
        rcpContinueCounts (pacCI δ (totalArms K)) defaultChooseArm X (totalArms K)
          (fun _ _ ↦ 1) (fun m k ↦ X m k 0) s ∧
      empiricalMean (rcpPACInitPullSeq δ X) X (totalArms K + s) =
        rcpContinueMean (pacCI δ (totalArms K)) defaultChooseArm X (totalArms K)
          (fun _ _ ↦ 1) (fun m k ↦ X m k 0) s := by
  induction s with
  | zero =>
    refine ⟨funext fun m ↦ funext fun k ↦ ?_, funext fun m ↦ funext fun k ↦ ?_⟩
    · rw [Nat.add_zero, pullCount_rcpPACInitPullSeq_totalArms, rcpContinueCounts_zero]
    · rw [Nat.add_zero, empiricalMean_rcpPACInitPullSeq_totalArms, rcpContinueMean_zero]
  | succ s ih =>
    obtain ⟨ihC, ihM⟩ := ih
    have hpull : rcpPACInitPullSeq δ X (totalArms K + s) =
        rcpContinuePullSeq (pacCI δ (totalArms K)) defaultChooseArm X (totalArms K)
          (fun _ _ ↦ 1) (fun m k ↦ X m k 0) s := by
      rw [rcpPACInitPullSeq_of_le δ X (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    refine ⟨funext fun m ↦ funext fun k ↦ ?_, funext fun m ↦ funext fun k ↦ ?_⟩
    · rw [← Nat.add_assoc, pullCount_succ, ihC, hpull, rcpContinueCounts_succ]
    · rw [← Nat.add_assoc, rcpContinueMean_succ]
      by_cases hEq : rcpPACInitPullSeq δ X (totalArms K + s) = ⟨m, k⟩
      · have hEq' : rcpContinuePullSeq (pacCI δ (totalArms K)) defaultChooseArm X (totalArms K)
            (fun _ _ ↦ 1) (fun m k ↦ X m k 0) s = ⟨m, k⟩ := hpull.symm.trans hEq
        simp only [hEq', ↓reduceIte, empiricalMean_succ_of_eq _ _ hEq, ihC, ihM]
      · have hNe' : rcpContinuePullSeq (pacCI δ (totalArms K)) defaultChooseArm X (totalArms K)
            (fun _ _ ↦ 1) (fun m k ↦ X m k 0) s ≠ ⟨m, k⟩ := fun h ↦ hEq (hpull.trans h)
        simp only [hNe', ↓reduceIte, empiricalMean_succ_of_ne _ _ hEq, ihM]

/-- For every `t ≥ totalArms K`, `rcpPACInitPullSeq` selects the `defaultChooseArm` maximizer of
`rcpPotentialAt (pacCI δ (totalArms K))`. -/
theorem rcpPACInitPullSeq_eq_chooseArm (δ : ℝ) (X : (m : Fin M) → Fin (K m) → ℕ → ℝ) {t : ℕ}
    (ht : totalArms K ≤ t) :
    rcpPACInitPullSeq δ X t =
      defaultChooseArm (rcpPotentialAt (pacCI δ (totalArms K)) (rcpPACInitPullSeq δ X) X t) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
  obtain ⟨hC, hM⟩ := rcpPACInitPullSeq_state_add δ X s
  rw [rcpPACInitPullSeq_of_le δ X ht, Nat.add_sub_cancel_left, rcpContinuePullSeq_def,
    ← hC, ← hM, ← rcpPotentialAt_eq_rcpStepPotential]

/-- For every `t ≥ totalArms K`, every arm has been pulled at least once under
`rcpPACInitPullSeq`. -/
theorem one_le_pullCount_rcpPACInitPullSeq (δ : ℝ) (X : (m : Fin M) → Fin (K m) → ℕ → ℝ) {t : ℕ}
    (ht : totalArms K ≤ t) (m : Fin M) (k : Fin (K m)) :
    1 ≤ pullCount (rcpPACInitPullSeq δ X) t m k := by
  calc 1 = pullCount (rcpPACInitPullSeq δ X) (totalArms K) m k :=
        (pullCount_rcpPACInitPullSeq_totalArms δ X m k).symm
    _ ≤ pullCount (rcpPACInitPullSeq δ X) t m k :=
        pullCount_monotone (rcpPACInitPullSeq δ X) m k ht

/-- Measurability of the 1-pull-initialized `RCP + PAC` selection trajectory. -/
theorem measurable_rcpPACInitPullSeq {Ω : Type*} [MeasurableSpace Ω] (δ : ℝ)
    {X : (m : Fin M) → Fin (K m) → ℕ → Ω → ℝ} (hX : ∀ m k s, Measurable (X m k s)) (t : ℕ) :
    Measurable fun ω ↦ rcpPACInitPullSeq δ (fun m k s ↦ X m k s ω) t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases ht : t < totalArms K
    · have hEq : (fun ω ↦ rcpPACInitPullSeq δ (fun m k s ↦ X m k s ω) t) =
          fun _ ↦ initArmOrder K ⟨t, ht⟩ :=
        funext fun _ ↦ rcpPACInitPullSeq_of_lt δ _ ht
      rw [hEq]; exact measurable_const
    · have hle : totalArms K ≤ t := Nat.le_of_not_lt ht
      have hEq : (fun ω ↦ rcpPACInitPullSeq δ (fun m k s ↦ X m k s ω) t) =
          fun ω ↦ defaultChooseArm (rcpPotentialAt (pacCI δ (totalArms K))
            (rcpPACInitPullSeq δ (fun m k s ↦ X m k s ω)) (fun m k s ↦ X m k s ω) t) :=
        funext fun ω ↦ rcpPACInitPullSeq_eq_chooseArm δ (fun m k s ↦ X m k s ω) hle
      rw [hEq]
      exact measurable_defaultChooseArm fun p ↦ measurable_rcpPotentialAt_pacCI_of_prefix δ ih hX p

/-- Measurability of 1-pull-initialized `RCP + PAC` recommendations. -/
theorem measurable_rcpPACInitRecommend {Ω : Type*} [MeasurableSpace Ω] (δ : ℝ)
    {X : (m : Fin M) → Fin (K m) → ℕ → Ω → ℝ} (hX : ∀ m k s, Measurable (X m k s))
    (t : ℕ) (m : Fin M) :
    Measurable fun ω ↦ rcpPACInitRecommend δ (fun m' k' s ↦ X m' k' s ω) t m := by
  simp_rw [rcpPACInitRecommend_def]
  exact measurable_defaultChooseInBandit
    (measurable_empiricalMean_of_prefix (fun s _ ↦ measurable_rcpPACInitPullSeq δ hX s) hX m)

/-- Measurability of `rcpPACInitStoppingTime δ X`. -/
theorem measurable_rcpPACInitStoppingTime {Ω : Type*} [MeasurableSpace Ω] (δ : ℝ)
    {X : (m : Fin M) → Fin (K m) → ℕ → Ω → ℝ} (hX : ∀ m k s, Measurable (X m k s)) :
    Measurable (rcpPACInitStoppingTime δ X) := by
  rw [rcpPACInitStoppingTime_def]
  have hint := measurable_armPacInterval_of_prefix δ (measurable_rcpPACInitPullSeq δ hX) hX
  exact measurable_pacStoppingTime (fun t m k ↦ (hint t m k).fst)
    (fun t m k ↦ (hint t m k).snd) (measurable_rcpPACInitRecommend δ hX)

section InitPACGuarantees

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma measurable_stopped_rcpPACInitRecommend (δ : ℝ)
    {X : (m : Fin M) → Fin (K m) → ℕ → Ω → ℝ} (hX_meas : ∀ m k s, Measurable (X m k s))
    (m : Fin M) :
    Measurable fun ω ↦ rcpPACInitRecommend δ (fun m' k' s ↦ X m' k' s ω)
      (rcpPACInitStoppingTime δ X ω) m :=
  measurable_select_countable (rcpPACInitStoppingTime δ X)
    (fun ω t ↦ rcpPACInitRecommend δ (fun m' k' s ↦ X m' k' s ω) t m)
    (fun t ↦ ((measurable_rcpPACInitStoppingTime δ hX_meas) (measurableSet_singleton t)).congr
      (by ext; simp))
    (fun t ↦ measurable_rcpPACInitRecommend δ hX_meas t m)

private lemma ae_mem_pacSeparatedStopEvent_rcpPACInit (δ : ℝ)
    {X : (m : Fin M) → Fin (K m) → ℕ → Ω → ℝ}
    (hhalt : ∀ᵐ ω ∂P, ∃ t, 1 ≤ t ∧ IsSeparatedAt
      (fun m k ↦ (armPacInterval δ (fun ω' ↦ rcpPACInitPullSeq δ (fun m' k' s ↦ X m' k' s ω'))
        X ω t m k).1)
      (fun m k ↦ (armPacInterval δ (fun ω' ↦ rcpPACInitPullSeq δ (fun m' k' s ↦ X m' k' s ω'))
        X ω t m k).2)
      (rcpPACInitRecommend δ (fun m' k' s ↦ X m' k' s ω) t)) :
    ∀ᵐ ω ∂P, ω ∈ pacSeparatedStopEvent
      (fun ω t m k ↦ (armPacInterval δ
        (fun ω' ↦ rcpPACInitPullSeq δ (fun m' k' s ↦ X m' k' s ω')) X ω t m k).1)
      (fun ω t m k ↦ (armPacInterval δ
        (fun ω' ↦ rcpPACInitPullSeq δ (fun m' k' s ↦ X m' k' s ω')) X ω t m k).2)
      (fun ω t ↦ rcpPACInitRecommend δ (fun m' k' s ↦ X m' k' s ω) t)
      (rcpPACInitStoppingTime δ X) :=
  hhalt.mono fun _ hex ↦ by
    rw [rcpPACInitStoppingTime_def]
    exact mem_pacSeparatedStopEvent_pacStoppingTime
      (L := fun ω t m k ↦ (armPacInterval δ
        (fun ω' ↦ rcpPACInitPullSeq δ (fun m' k' s ↦ X m' k' s ω')) X ω t m k).1)
      (U := fun ω t m k ↦ (armPacInterval δ
        (fun ω' ↦ rcpPACInitPullSeq δ (fun m' k' s ↦ X m' k' s ω')) X ω t m k).2)
      (kHat := fun ω t ↦ rcpPACInitRecommend δ (fun m' k' s ↦ X m' k' s ω) t) hex

variable [IsProbabilityMeasure P]

/-- **Anytime uniform coverage of 1-pull-initialized `RCP + PAC`**. -/
theorem rcpPACInit_prob_uniformCoverageEvent_ge (env : MultiBanditEnv M K) {δ : ℝ} (hδ : 0 < δ)
    {X : (m : Fin M) → Fin (K m) → ℕ → Ω → ℝ} (hX_indep : ∀ m k, iIndepFun (X m k) P)
    (hX_meas : ∀ m k s, Measurable (X m k s))
    (hX_bound : ∀ m k s, ∀ᵐ ω ∂P, X m k s ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_mean : ∀ m k s, P[X m k s] = env.mean m k) :
    1 - δ ≤ P.real (uniformCoverageEvent env δ
      (fun ω ↦ rcpPACInitPullSeq δ (fun m k s ↦ X m k s ω)) X) :=
  prob_uniformCoverageEvent_ge env hδ
    (fun s ↦ (measurable_rcpPACInitPullSeq δ hX_meas s).aemeasurable)
    hX_indep (fun m k s ↦ (hX_meas m k s).aemeasurable) hX_bound hX_mean

/-- **Fixed-confidence familywise error bound of 1-pull-initialized `RCP + PAC`**. -/
theorem rcpPACInit_prob_exists_notMem_optimalArms_le (env : MultiBanditEnv M K) {δ : ℝ} (hδ : 0 < δ)
    {X : (m : Fin M) → Fin (K m) → ℕ → Ω → ℝ} (hX_indep : ∀ m k, iIndepFun (X m k) P)
    (hX_meas : ∀ m k s, Measurable (X m k s))
    (hX_bound : ∀ m k s, ∀ᵐ ω ∂P, X m k s ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_mean : ∀ m k s, P[X m k s] = env.mean m k)
    (hhalt : ∀ᵐ ω ∂P, ∃ t, 1 ≤ t ∧ IsSeparatedAt
      (fun m k ↦ (armPacInterval δ (fun ω' ↦ rcpPACInitPullSeq δ (fun m' k' s ↦ X m' k' s ω'))
        X ω t m k).1)
      (fun m k ↦ (armPacInterval δ (fun ω' ↦ rcpPACInitPullSeq δ (fun m' k' s ↦ X m' k' s ω'))
        X ω t m k).2)
      (rcpPACInitRecommend δ (fun m' k' s ↦ X m' k' s ω) t)) :
    P.real {ω | ∃ m, rcpPACInitRecommend δ (fun m' k' s ↦ X m' k' s ω)
        (rcpPACInitStoppingTime δ X ω) m ∉ env.optimalArms m} ≤ δ :=
  pac_prob_exists_notMem_optimalArms_le env
    (fun ω ↦ rcpPACInitPullSeq δ (fun m k s ↦ X m k s ω)) hδ hX_indep
    (fun m k s ↦ (hX_meas m k s).aemeasurable) hX_bound hX_mean
    (fun ω t ↦ rcpPACInitRecommend δ (fun m k s ↦ X m k s ω) t) (rcpPACInitStoppingTime δ X)
    (ae_mem_pacSeparatedStopEvent_rcpPACInit δ hhalt)

/-- **Fixed-confidence average probability of error bound of 1-pull-initialized `RCP + PAC`**. -/
theorem rcpPACInit_avgProbError_le (env : MultiBanditEnv M K) {δ : ℝ} (hδ : 0 < δ)
    {X : (m : Fin M) → Fin (K m) → ℕ → Ω → ℝ} (hX_indep : ∀ m k, iIndepFun (X m k) P)
    (hX_meas : ∀ m k s, Measurable (X m k s))
    (hX_bound : ∀ m k s, ∀ᵐ ω ∂P, X m k s ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_mean : ∀ m k s, P[X m k s] = env.mean m k)
    (hhalt : ∀ᵐ ω ∂P, ∃ t, 1 ≤ t ∧ IsSeparatedAt
      (fun m k ↦ (armPacInterval δ (fun ω' ↦ rcpPACInitPullSeq δ (fun m' k' s ↦ X m' k' s ω'))
        X ω t m k).1)
      (fun m k ↦ (armPacInterval δ (fun ω' ↦ rcpPACInitPullSeq δ (fun m' k' s ↦ X m' k' s ω'))
        X ω t m k).2)
      (rcpPACInitRecommend δ (fun m' k' s ↦ X m' k' s ω) t)) :
    env.avgProbError P (fun ω ↦ rcpPACInitRecommend δ (fun m' k' s ↦ X m' k' s ω)
      (rcpPACInitStoppingTime δ X ω)) ≤ δ :=
  pac_avgProbError_le env (fun ω ↦ rcpPACInitPullSeq δ (fun m k s ↦ X m k s ω)) hδ hX_indep
    (fun m k s ↦ (hX_meas m k s).aemeasurable) hX_bound hX_mean
    (fun ω t ↦ rcpPACInitRecommend δ (fun m k s ↦ X m k s ω) t) (rcpPACInitStoppingTime δ X)
    (ae_mem_pacSeparatedStopEvent_rcpPACInit δ hhalt)

/-- **Fixed-confidence zero-simple-regret guarantee of 1-pull-initialized `RCP + PAC`**. -/
theorem rcpPACInit_prob_simpleRegret_eq_zero_ge (env : MultiBanditEnv M K) {δ : ℝ} (hδ : 0 < δ)
    {X : (m : Fin M) → Fin (K m) → ℕ → Ω → ℝ} (hX_indep : ∀ m k, iIndepFun (X m k) P)
    (hX_meas : ∀ m k s, Measurable (X m k s))
    (hX_bound : ∀ m k s, ∀ᵐ ω ∂P, X m k s ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_mean : ∀ m k s, P[X m k s] = env.mean m k)
    (hhalt : ∀ᵐ ω ∂P, ∃ t, 1 ≤ t ∧ IsSeparatedAt
      (fun m k ↦ (armPacInterval δ (fun ω' ↦ rcpPACInitPullSeq δ (fun m' k' s ↦ X m' k' s ω'))
        X ω t m k).1)
      (fun m k ↦ (armPacInterval δ (fun ω' ↦ rcpPACInitPullSeq δ (fun m' k' s ↦ X m' k' s ω'))
        X ω t m k).2)
      (rcpPACInitRecommend δ (fun m' k' s ↦ X m' k' s ω) t)) :
    1 - δ ≤ P.real {ω | env.simpleRegret
      (rcpPACInitRecommend δ (fun m' k' s ↦ X m' k' s ω) (rcpPACInitStoppingTime δ X ω)) = 0} :=
  pac_prob_simpleRegret_eq_zero_ge env (fun ω ↦ rcpPACInitPullSeq δ (fun m k s ↦ X m k s ω)) hδ
    hX_indep (fun m k s ↦ (hX_meas m k s).aemeasurable) hX_bound hX_mean
    (measurable_stopped_rcpPACInitRecommend δ hX_meas)
    (ae_mem_pacSeparatedStopEvent_rcpPACInit δ hhalt)

/-- **Fixed-confidence expected simple regret bound of 1-pull-initialized `RCP + PAC`**. -/
theorem rcpPACInit_expectedSimpleRegret_le (env : MultiBanditEnv M K) {δ : ℝ} (hδ : 0 < δ)
    {X : (m : Fin M) → Fin (K m) → ℕ → Ω → ℝ} (hX_indep : ∀ m k, iIndepFun (X m k) P)
    (hX_meas : ∀ m k s, Measurable (X m k s))
    (hX_bound : ∀ m k s, ∀ᵐ ω ∂P, X m k s ω ∈ Set.Icc (0 : ℝ) 1)
    (hX_mean : ∀ m k s, P[X m k s] = env.mean m k)
    (hhalt : ∀ᵐ ω ∂P, ∃ t, 1 ≤ t ∧ IsSeparatedAt
      (fun m k ↦ (armPacInterval δ (fun ω' ↦ rcpPACInitPullSeq δ (fun m' k' s ↦ X m' k' s ω'))
        X ω t m k).1)
      (fun m k ↦ (armPacInterval δ (fun ω' ↦ rcpPACInitPullSeq δ (fun m' k' s ↦ X m' k' s ω'))
        X ω t m k).2)
      (rcpPACInitRecommend δ (fun m' k' s ↦ X m' k' s ω) t)) :
    env.expectedSimpleRegret P (fun ω ↦ rcpPACInitRecommend δ (fun m' k' s ↦ X m' k' s ω)
      (rcpPACInitStoppingTime δ X ω)) ≤ env.bound * δ :=
  pac_expectedSimpleRegret_le env (fun ω ↦ rcpPACInitPullSeq δ (fun m k s ↦ X m k s ω)) hδ
    hX_indep (fun m k s ↦ (hX_meas m k s).aemeasurable) hX_bound hX_mean
    (measurable_stopped_rcpPACInitRecommend δ hX_meas)
    (ae_mem_pacSeparatedStopEvent_rcpPACInit δ hhalt)

end InitPACGuarantees

end RCPPACInit

end Papers.arxiv_2507_00451
