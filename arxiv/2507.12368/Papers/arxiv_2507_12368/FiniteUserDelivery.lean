module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sergey Foss, Dmitriy Kim, and Andrey Turlikov, "Efficient Remote Monitoring through Noisy Random
Access with Retransmissions", arXiv:2507.12368 (v1), https://arxiv.org/abs/2507.12368v1. Original
paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2507_12368.InclusionExclusion
public import Papers.arxiv_2507_12368.FiniteUserModel

/-!
# Finite-User Message Delivery Probabilities (Preemptive Protocol)

This module formalizes Section 3 and Appendix 1 of Foss, Kim, and Turlikov
(`arXiv:2507.12368v1`), deriving the exact finite-user individual delivery probability $V$ and
system delivery probability $W$ under the preemptive $K$-retransmission protocol.

## Main definitions

* `Papers.arxiv_2507_12368.userActiveAtZero`: the event that user `j` receives a new message at
  time $n = 0$.
* `Papers.arxiv_2507_12368.preemptiveMsgSent`,
  `Papers.arxiv_2507_12368.preemptiveMsgSuccess`,
  `Papers.arxiv_2507_12368.preemptiveMsgDeliveredAt`, and
  `Papers.arxiv_2507_12368.preemptiveMsgDelivered`: message transmission, collision-free success
  ($F_i$), slot delivery ($F_i \cap D_i$), and window delivery events.
* `Papers.arxiv_2507_12368.individualDeliveryProb` ($V$) and
  `Papers.arxiv_2507_12368.systemDeliveryProb` ($W$).
* `Papers.arxiv_2507_12368.theorem1IndividualFormula`: the closed-form expression for $V$ in
  Theorem 1.

## Main results

* `Papers.arxiv_2507_12368.cond_real_preemptiveMsgSuccess_inter`: exact joint probability
  $\mathbf{P}(F_i F_{i+j} \mid T_0^{(0)} = 1)$ (Eq. `\eqref{thu}` for $i + j \ge 1$, together
  with the $i = j = 0$ boundary case).
* `Papers.arxiv_2507_12368.theorem1_individual` and
  `Papers.arxiv_2507_12368.theorem1_system`: **Theorem 1**, proving the
  closed-form formulas for $V$ and $W = N \frac{q}{1+q} V$.
* `Papers.arxiv_2507_12368.corollary1_individual` and
  `Papers.arxiv_2507_12368.corollary1_system`: **Corollary 1** (`\eqref{V_finit}`) for a
  noiseless channel ($\varepsilon = 0$).
* `Papers.arxiv_2507_12368.corollary2_strictAnti_individual`,
  `Papers.arxiv_2507_12368.corollary2_strictAnti_system`, and
  `Papers.arxiv_2507_12368.corollary2_max_at_zero`: **Corollary 2**, showing that for
  $\varepsilon = 0$ and $N > 1$, $V$ and $W$ are strictly decreasing in $K$ and attain their
  maximum at $K = 0$.
* `Papers.arxiv_2507_12368.remark1_same_maximizers`,
  `Papers.arxiv_2507_12368.remark2_silence_window`, and
  `Papers.arxiv_2507_12368.remark2_deliveredAt_iff`: **Remarks 1 and 2**.
* `Papers.arxiv_2507_12368.figure1_preemptive_overlap`,
  `Papers.arxiv_2507_12368.figure1_second_msg_transmitted`, and
  `Papers.arxiv_2507_12368.figure2_collision_and_delivery_window`: **Figures 1 and 2**.

## Source correspondence

* Section 2, Figure 1 (`\label{fig_1}`, lines 125–171) and Appendix 1, Figure 2 (`\label{fig_2}`,
  lines 659–755): overlapping preemptive transmissions and collision-to-delivery window structure.
* Section 3 (`\label{sec3}`, lines 202–270) and Appendix 1 (lines 653–830): Theorem 1,
  Corollaries 1–2, Remarks 1–2, Eq. `\eqref{incl}`, and Eq. `\eqref{thu}`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2507_12368


section PreemptiveModel

/-- Event that user `j : Fin N` receives a new message at time `n = 0` (`T_0^{(j)} = 1`). -/
def userActiveAtZero (N : ℕ) (j : Fin N) : Set (FiniteNetworkSample N) :=
  {ω | ω.1 j 0 = true}

/-- Defining equation of `userActiveAtZero`. -/
theorem userActiveAtZero_def (N : ℕ) (j : Fin N) :
    userActiveAtZero N j = {ω | ω.1 j 0 = true} := by rfl

theorem measurableSet_userActiveAtZero (N : ℕ) (j : Fin N) :
    MeasurableSet (userActiveAtZero N j) := by
  rw [userActiveAtZero_def]
  have hmeas : Measurable (fun ω : FiniteNetworkSample N => ω.1 j 0) :=
    (measurable_pi_apply (0 : ℤ)).comp ((measurable_pi_apply j).comp measurable_fst)
  exact hmeas (measurableSet_singleton true)

theorem networkMeasure_real_userActiveAtZero (N : ℕ) (j : Fin N) (q : ℝ) (hq₀ : 0 < q)
    (hq₁ : q < 1) (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    (networkMeasure N q hq₀ hq₁ ε hε₀ hε₁).real (userActiveAtZero N j) = q / (1 + q) := by
  have heq :
      userActiveAtZero N j =
        {ω : FiniteNetworkSample N |
          (∀ i : Fin N, ω.1 i ∈ if i = j then {w : ℤ → Bool | w 0 = true} else Set.univ) ∧
            ω.2 ∈ Set.univ} := by
    ext ⟨T, z⟩
    simp [userActiveAtZero_def]
  rw [heq, networkMeasure_real_pi_prod]
  have hprod :
      (∏ i : Fin N,
        (userProcessLaw q hq₀ hq₁).real
          (if i = j then {w : ℤ → Bool | w 0 = true} else Set.univ)) = q / (1 + q) := by
    rw [Finset.prod_eq_single j]
    · simp [userProcessLaw_real_eval_true q hq₀ hq₁]
    · intro i _ hne
      simp [hne, probReal_univ]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [hprod, probReal_univ, mul_one]

/-- Event that user `j`'s message generated at time `0` is still being transmitted in slot `i : ℕ`
under the preemptive protocol (no new message arrived for user `j` in slots `1, ..., i`). -/
def preemptiveMsgSent (N : ℕ) (j : Fin N) (i : ℕ) : Set (FiniteNetworkSample N) :=
  {ω | ω.1 j 0 = true ∧ ∀ k : ℕ, 1 ≤ k → k ≤ i → ω.1 j k = false}

/-- Defining equation of `preemptiveMsgSent`. -/
theorem preemptiveMsgSent_def (N : ℕ) (j : Fin N) (i : ℕ) :
    preemptiveMsgSent N j i =
      {ω | ω.1 j 0 = true ∧ ∀ k : ℕ, 1 ≤ k → k ≤ i → ω.1 j k = false} := by rfl

theorem measurableSet_preemptiveMsgSent (N : ℕ) (j : Fin N) (i : ℕ) :
    MeasurableSet (preemptiveMsgSent N j i) := by
  have heq :
      preemptiveMsgSent N j i =
        userActiveAtZero N j ∩
          ⋂ k ∈ (Finset.Icc 1 i : Set ℕ),
            (fun ω : FiniteNetworkSample N => ω.1 j k) ⁻¹' {false} := by
    ext ω
    simp [preemptiveMsgSent_def, userActiveAtZero_def]
  rw [heq]
  refine (measurableSet_userActiveAtZero N j).inter ?_
  exact MeasurableSet.biInter (Finset.Icc 1 i).countable_toSet fun k _ => by
    have hmeas : Measurable (fun ω : FiniteNetworkSample N => ω.1 j k) :=
      (measurable_pi_apply (k : ℤ)).comp ((measurable_pi_apply j).comp measurable_fst)
    exact hmeas (measurableSet_singleton false)

/-- Event $F_i^{(j)}$: user `j`'s message generated at time `0` is successfully transmitted
(without collision) in slot `i : ℕ` under the preemptive protocol. -/
def preemptiveMsgSuccess (N K : ℕ) (j : Fin N) (i : ℕ) : Set (FiniteNetworkSample N) :=
  preemptiveMsgSent N j i ∩ {ω | ∀ j' : Fin N, j' ≠ j → ¬ userTransmits K (ω.1 j') i}

/-- Defining equation of `preemptiveMsgSuccess`. -/
theorem preemptiveMsgSuccess_def (N K : ℕ) (j : Fin N) (i : ℕ) :
    preemptiveMsgSuccess N K j i =
      preemptiveMsgSent N j i ∩ {ω | ∀ j' : Fin N, j' ≠ j → ¬ userTransmits K (ω.1 j') i} := by rfl

theorem measurableSet_preemptiveMsgSuccess (N K : ℕ) (j : Fin N) (i : ℕ) :
    MeasurableSet (preemptiveMsgSuccess N K j i) := by
  rw [preemptiveMsgSuccess_def]
  refine (measurableSet_preemptiveMsgSent N j i).inter ?_
  have heq :
      {ω : FiniteNetworkSample N | ∀ j' : Fin N, j' ≠ j → ¬ userTransmits K (ω.1 j') i} =
        ⋂ (j' : Fin N) (_ : j' ≠ j),
          ((fun ω : FiniteNetworkSample N => ω.1 j') ⁻¹'
            {T : ℤ → Bool | userTransmits K T i})ᶜ := by
    ext ω; simp
  rw [heq]
  refine MeasurableSet.iInter fun j' => MeasurableSet.iInter fun _ => ?_
  exact ((measurableSet_userTransmits K i).preimage
    ((measurable_pi_apply j').comp measurable_fst)).compl

theorem preemptiveMsgSuccess_eq_inter_slotSuccess (N K : ℕ) (j : Fin N) (i : ℕ) (hi : i ≤ K) :
    preemptiveMsgSuccess N K j i = preemptiveMsgSent N j i ∩ slotSuccess N K i := by
  ext ω
  simp only [preemptiveMsgSuccess_def, preemptiveMsgSent_def, slotSuccess_def, Set.mem_inter_iff,
    Set.mem_ofPred_eq, ExistsUnique]
  constructor
  · rintro ⟨⟨h0, hrest⟩, hother⟩
    refine ⟨⟨h0, hrest⟩, j, (userTransmits_def K (ω.1 j) i).mpr ⟨0, by omega, by omega, h0⟩,
      fun j' hj' => ?_⟩
    by_contra hne
    exact hother j' hne hj'
  · rintro ⟨⟨h0, hrest⟩, j₁, _, huniq⟩
    have hj₁ : j₁ = j :=
      (huniq j ((userTransmits_def K (ω.1 j) i).mpr ⟨0, by omega, by omega, h0⟩)).symm
    subst hj₁
    exact ⟨⟨h0, hrest⟩, fun j' hne hj' => hne (huniq j' hj')⟩

/-- Event that user `j`'s message generated at time `0` is delivered to the BS in slot `i : ℕ`
under the preemptive protocol. -/
def preemptiveMsgDeliveredAt (N K : ℕ) (j : Fin N) (i : ℕ) : Set (FiniteNetworkSample N) :=
  preemptiveMsgSuccess N K j i ∩ {ω | ω.2 i = true}

/-- Defining equation of `preemptiveMsgDeliveredAt`. -/
theorem preemptiveMsgDeliveredAt_def (N K : ℕ) (j : Fin N) (i : ℕ) :
    preemptiveMsgDeliveredAt N K j i = preemptiveMsgSuccess N K j i ∩ {ω | ω.2 i = true} := by rfl

theorem measurableSet_preemptiveMsgDeliveredAt (N K : ℕ) (j : Fin N) (i : ℕ) :
    MeasurableSet (preemptiveMsgDeliveredAt N K j i) := by
  rw [preemptiveMsgDeliveredAt_def]
  refine (measurableSet_preemptiveMsgSuccess N K j i).inter ?_
  have hmeas : Measurable (fun ω : FiniteNetworkSample N => ω.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  exact hmeas (measurableSet_singleton true)

/-- Event that user `j`'s message generated at time `0` is delivered to the BS within the
retransmission window `0, 1, ..., K` under the preemptive protocol. -/
def preemptiveMsgDelivered (N K : ℕ) (j : Fin N) : Set (FiniteNetworkSample N) :=
  ⋃ i ∈ Finset.range (K + 1), preemptiveMsgDeliveredAt N K j i

/-- Defining equation of `preemptiveMsgDelivered`. -/
theorem preemptiveMsgDelivered_def (N K : ℕ) (j : Fin N) :
    preemptiveMsgDelivered N K j =
      ⋃ i ∈ Finset.range (K + 1), preemptiveMsgDeliveredAt N K j i := by rfl

theorem measurableSet_preemptiveMsgDelivered (N K : ℕ) (j : Fin N) :
    MeasurableSet (preemptiveMsgDelivered N K j) := by
  rw [preemptiveMsgDelivered_def]
  exact MeasurableSet.biUnion (Finset.range (K + 1)).countable_toSet fun i _ =>
    measurableSet_preemptiveMsgDeliveredAt N K j i

theorem preemptiveMsgDelivered_subset_userActiveAtZero (N K : ℕ) (j : Fin N) :
    preemptiveMsgDelivered N K j ⊆ userActiveAtZero N j := by
  intro ω hω
  rw [preemptiveMsgDelivered_def, Set.mem_iUnion] at hω
  rcases hω with ⟨i, hi⟩
  rw [Set.mem_iUnion] at hi
  rcases hi with ⟨_, hdel⟩
  exact hdel.1.1.1

/-- Individual delivery probability $V$ for a user receiving a new message at time $n = 0$
under the preemptive protocol (for $N \ge 1$ users). -/
def individualDeliveryProb (N K : ℕ) (hN : 1 ≤ N) (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1)
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) : ℝ :=
  ((networkMeasure N q hq₀ hq₁ ε hε₀ hε₁)[|userActiveAtZero N ⟨0, hN⟩]).real
    (preemptiveMsgDelivered N K ⟨0, hN⟩)

/-- Defining equation of `individualDeliveryProb`. -/
theorem individualDeliveryProb_def (N K : ℕ) (hN : 1 ≤ N) (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1)
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    individualDeliveryProb N K hN q hq₀ hq₁ ε hε₀ hε₁ =
      ((networkMeasure N q hq₀ hq₁ ε hε₀ hε₁)[|userActiveAtZero N ⟨0, hN⟩]).real
        (preemptiveMsgDelivered N K ⟨0, hN⟩) := by rfl

/-- System delivery event: a unique user receives a new message at time `n = 0` and has that
message delivered to the BS within slots `0, ..., K`. -/
def systemDeliveryEvent (N K : ℕ) : Set (FiniteNetworkSample N) :=
  {ω | (∃! j : Fin N, ω.1 j 0 = true) ∧ ∃ j : Fin N, ω ∈ preemptiveMsgDelivered N K j}

/-- Defining equation of `systemDeliveryEvent`. -/
theorem systemDeliveryEvent_def (N K : ℕ) :
    systemDeliveryEvent N K =
      {ω | (∃! j : Fin N, ω.1 j 0 = true) ∧ ∃ j : Fin N, ω ∈ preemptiveMsgDelivered N K j} := by
  rfl

/-- System delivery probability $W$ under the preemptive protocol. -/
def systemDeliveryProb (N K : ℕ) (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1)
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) : ℝ :=
  (networkMeasure N q hq₀ hq₁ ε hε₀ hε₁).real (systemDeliveryEvent N K)

/-- Defining equation of `systemDeliveryProb`. -/
theorem systemDeliveryProb_def (N K : ℕ) (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1)
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    systemDeliveryProb N K q hq₀ hq₁ ε hε₀ hε₁ =
      (networkMeasure N q hq₀ hq₁ ε hε₀ hε₁).real (systemDeliveryEvent N K) := by rfl

/-- The user delivery events `preemptiveMsgDelivered N K j` for `j : Fin N` are pairwise
disjoint, and their union equals `systemDeliveryEvent N K`. -/
theorem pairwiseDisjoint_preemptiveMsgDelivered (N K : ℕ) :
    Pairwise
      (fun j₁ j₂ => Disjoint (preemptiveMsgDelivered N K j₁) (preemptiveMsgDelivered N K j₂)) := by
  intro j₁ j₂ hne
  rw [Set.disjoint_left]
  intro ω h₁ h₂
  rw [preemptiveMsgDelivered_def, Set.mem_iUnion] at h₁ h₂
  rcases h₁ with ⟨i₁, hi₁⟩
  rw [Set.mem_iUnion] at hi₁
  rcases hi₁ with ⟨hi₁K, hdel₁⟩
  rcases h₂ with ⟨i₂, hi₂⟩
  rw [Set.mem_iUnion] at hi₂
  rcases hi₂ with ⟨hi₂K, hdel₂⟩
  have h1K : i₁ ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₁K)
  have hact₂ : ω.1 j₂ 0 = true := hdel₂.1.1.1
  have hnot₂ : ¬ userTransmits K (ω.1 j₂) i₁ := hdel₁.1.2 j₂ hne.symm
  exact hnot₂ ((userTransmits_def K (ω.1 j₂) i₁).mpr ⟨0, by omega, by omega, hact₂⟩)

theorem systemDeliveryEvent_eq_iUnion (N K : ℕ) :
    systemDeliveryEvent N K = ⋃ j : Fin N, preemptiveMsgDelivered N K j := by
  ext ω
  simp only [systemDeliveryEvent_def, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨_, j, hj⟩
    exact ⟨j, hj⟩
  · rintro ⟨j, hj⟩
    refine ⟨⟨j, ?_, fun j' hj' => ?_⟩, j, hj⟩
    · exact preemptiveMsgDelivered_subset_userActiveAtZero N K j hj
    · by_contra hne
      rw [preemptiveMsgDelivered_def, Set.mem_iUnion] at hj
      rcases hj with ⟨i, hi⟩
      rw [Set.mem_iUnion] at hi
      rcases hi with ⟨hiK, hdel⟩
      have hiK' : i ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hiK)
      exact hdel.1.2 j' hne ((userTransmits_def K (ω.1 j') i).mpr ⟨0, by omega, by omega, hj'⟩)

/-- Every user `j : Fin N` has the same conditional delivery probability as user `⟨0, hN⟩`. -/
theorem cond_real_preemptiveMsgDelivered_eq_individual (N K : ℕ) (hN : 1 ≤ N) (j : Fin N)
    (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    ((networkMeasure N q hq₀ hq₁ ε hε₀ hε₁)[|userActiveAtZero N j]).real
      (preemptiveMsgDelivered N K j) =
      individualDeliveryProb N K hN q hq₀ hq₁ ε hε₀ hε₁ := by
  let μ := networkMeasure N q hq₀ hq₁ ε hε₀ hε₁
  let j₀ : Fin N := ⟨0, hN⟩
  have hmp := measurePreserving_swapUser N j₀ j q hq₀ hq₁ ε hε₀ hε₁
  have hpre_act : swapUser j₀ j ⁻¹' userActiveAtZero N j = userActiveAtZero N j₀ := by
    ext ω
    simp [swapUser_def, userActiveAtZero_def]
  have hpre_del :
      swapUser j₀ j ⁻¹' preemptiveMsgDelivered N K j = preemptiveMsgDelivered N K j₀ := by
    ext ω
    simp only [Set.mem_preimage, preemptiveMsgDelivered_def, Set.mem_iUnion,
      preemptiveMsgDeliveredAt_def, preemptiveMsgSuccess_def, preemptiveMsgSent_def,
      Set.mem_inter_iff, Set.mem_ofPred_eq, swapUser_def, Equiv.swap_apply_right]
    refine exists_congr fun i => exists_congr fun _ => ?_
    refine and_congr_left' (and_congr_right' ?_)
    constructor
    · intro h j' hne
      simpa [Equiv.swap_apply_of_ne_of_ne] using
        h (Equiv.swap j₀ j j') (fun heq => hne (by
          have := congrArg (Equiv.swap j₀ j) heq
          simpa using this))
    · intro h j' hne
      have hne' : Equiv.swap j₀ j j' ≠ j₀ := by
        intro heq
        have := congrArg (Equiv.swap j₀ j) heq
        simp only [Equiv.swap_apply_self] at this
        exact hne this
      exact h (Equiv.swap j₀ j j') hne'
  rw [individualDeliveryProb_def,
    cond_real_of_subset (measurableSet_preemptiveMsgDelivered N K j)
      (preemptiveMsgDelivered_subset_userActiveAtZero N K j),
    cond_real_of_subset (measurableSet_preemptiveMsgDelivered N K j₀)
      (preemptiveMsgDelivered_subset_userActiveAtZero N K j₀)]
  have h1 : μ.real (preemptiveMsgDelivered N K j) = μ.real (preemptiveMsgDelivered N K j₀) := by
    rw [measureReal_def, ← hmp.measure_preimage
      (measurableSet_preemptiveMsgDelivered N K j).nullMeasurableSet, hpre_del, ← measureReal_def]
  have h2 : μ.real (userActiveAtZero N j) = μ.real (userActiveAtZero N j₀) := by
    rw [measureReal_def, ← hmp.measure_preimage
      (measurableSet_userActiveAtZero N j).nullMeasurableSet, hpre_act, ← measureReal_def]
  rw [h1, h2]

/-- System delivery probability relates to individual delivery probability by
$W = N \frac{q}{1+q} V$ for any $N \ge 1$. -/
theorem systemDeliveryProb_eq_mul_individual (N K : ℕ) (hN : 1 ≤ N) (q : ℝ) (hq₀ : 0 < q)
    (hq₁ : q < 1) (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    systemDeliveryProb N K q hq₀ hq₁ ε hε₀ hε₁ =
      N * (q / (1 + q)) * individualDeliveryProb N K hN q hq₀ hq₁ ε hε₀ hε₁ := by
  let μ := networkMeasure N q hq₀ hq₁ ε hε₀ hε₁
  have hpos : 0 < 1 + q := by linarith
  have hqpos : 0 < q / (1 + q) := div_pos hq₀ hpos
  rw [systemDeliveryProb_def, systemDeliveryEvent_eq_iUnion, measureReal_def,
    measure_iUnion (pairwiseDisjoint_preemptiveMsgDelivered N K)
      (measurableSet_preemptiveMsgDelivered N K),
    ENNReal.tsum_toReal_eq (fun j => measure_ne_top μ _)]
  have hterm : ∀ j : Fin N,
      (μ (preemptiveMsgDelivered N K j)).toReal =
        (q / (1 + q)) * individualDeliveryProb N K hN q hq₀ hq₁ ε hε₀ hε₁ := by
    intro j
    rw [← measureReal_def,
      ← cond_real_preemptiveMsgDelivered_eq_individual N K hN j q hq₀ hq₁ ε hε₀ hε₁,
      cond_real_of_subset (measurableSet_preemptiveMsgDelivered N K j)
        (preemptiveMsgDelivered_subset_userActiveAtZero N K j),
      networkMeasure_real_userActiveAtZero N j q hq₀ hq₁ ε hε₀ hε₁,
      mul_div_cancel₀ _ hqpos.ne']
  simp_rw [hterm]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- Interval contiguity of `preemptiveMsgSuccess N K j`: if `a ≤ m ≤ b ≤ K`, then
`F_a ∩ F_b ⊆ F_m`. -/
theorem preemptiveMsgSuccess_inter_subset (N K : ℕ) (j : Fin N) (a m b : ℕ)
    (ham : a ≤ m) (hmb : m ≤ b) (hbK : b ≤ K) :
    preemptiveMsgSuccess N K j a ∩ preemptiveMsgSuccess N K j b ⊆ preemptiveMsgSuccess N K j m := by
  rintro ω ⟨⟨⟨h0, hsent_a⟩, hother_a⟩, ⟨_, hsent_b⟩, hother_b⟩
  refine ⟨⟨h0, fun k hk1 hkm => hsent_b k hk1 (hkm.trans hmb)⟩, fun j' hne htr => ?_⟩
  rcases (userTransmits_def K (ω.1 j') m).mp htr with ⟨t, ht1, ht2, hTt⟩
  by_cases hta : t ≤ (a : ℤ)
  · exact hother_a j' hne ((userTransmits_def K (ω.1 j') a).mpr ⟨t, by omega, hta, hTt⟩)
  · exact hother_b j' hne ((userTransmits_def K (ω.1 j') b).mpr ⟨t, by omega, by omega, hTt⟩)

/-- Joint probability of `preemptiveMsgSuccess N K j a ∩ preemptiveMsgSuccess N K j (a + j_lag)`
for `a + j_lag ≤ K` (Eq. `\eqref{thu}` for `a + j_lag ≥ 1`, and the `a = j_lag = 0` boundary case):
$$\mathbf{P}(F_a \cap F_{a+j}) = \frac{q}{1+q} \left(\frac{1}{1+q}\right)^{N-1}
  (1-q)^{(N-1)(K+j)} \cdot (\text{if } a + j = 0 \text{ then } 1 \text{ else } (1-q)^{a+j-1}).$$ -/
theorem networkMeasure_real_preemptiveMsgSuccess_inter (N K : ℕ) (j₀ : Fin N) (a j : ℕ)
    (haj : a + j ≤ K) (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1)
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    (networkMeasure N q hq₀ hq₁ ε hε₀ hε₁).real
      (preemptiveMsgSuccess N K j₀ a ∩ preemptiveMsgSuccess N K j₀ (a + j)) =
      (q / (1 + q)) * (1 / (1 + q)) ^ (N - 1) * (1 - q) ^ ((N - 1) * (K + j)) *
        (if a + j = 0 then 1 else (1 - q) ^ (a + j - 1)) := by
  let E₀ : Set (ℤ → Bool) :=
    {w : ℤ → Bool | w 0 = true ∧ ∀ k : ℕ, 1 ≤ k → k ≤ a + j → w k = false}
  let E₁ : Set (ℤ → Bool) :=
    {w : ℤ → Bool | ∀ t : ℤ, (a : ℤ) - K ≤ t → t ≤ (a + j : ℕ) → w t = false}
  have heq :
      preemptiveMsgSuccess N K j₀ a ∩ preemptiveMsgSuccess N K j₀ (a + j) =
        {ω : FiniteNetworkSample N |
          (∀ i : Fin N, ω.1 i ∈ if i = j₀ then E₀ else E₁) ∧ ω.2 ∈ Set.univ} := by
    ext ⟨T, z⟩
    simp only [preemptiveMsgSuccess_def, preemptiveMsgSent_def, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_univ, and_true, E₀, E₁]
    constructor
    · rintro ⟨⟨⟨h0, ha_sent⟩, ha_other⟩, ⟨_, haj_sent⟩, haj_other⟩ i
      by_cases hi : i = j₀
      · subst hi
        simp only [↓reduceIte]
        exact ⟨h0, haj_sent⟩
      · simp only [hi, ↓reduceIte]
        intro t ht1 ht2
        by_cases hta : t ≤ (a : ℤ)
        · have hnot := (not_userTransmits_iff K (T i) a).mp (ha_other i hi)
          exact hnot t ht1 hta
        · have hnot := (not_userTransmits_iff K (T i) ((a + j : ℕ) : ℤ)).mp (haj_other i hi)
          exact hnot t (by omega) ht2
    · intro h
      have hj₀ := h j₀
      simp only [↓reduceIte] at hj₀
      refine ⟨⟨⟨hj₀.1, fun k hk1 hka => hj₀.2 k hk1 (by omega)⟩, fun j' hne => ?_⟩,
        ⟨hj₀.1, hj₀.2⟩, fun j' hne => ?_⟩
      · rw [not_userTransmits_iff]
        have hj' := h j'
        simp only [hne, ↓reduceIte] at hj'
        intro m hm1 hm2
        exact hj' m hm1 (by omega)
      · rw [not_userTransmits_iff]
        have hj' := h j'
        simp only [hne, ↓reduceIte] at hj'
        intro m hm1 hm2
        exact hj' m (by omega) hm2
  rw [heq, networkMeasure_real_pi_prod]
  have hprod :
      (∏ i : Fin N, (userProcessLaw q hq₀ hq₁).real (if i = j₀ then E₀ else E₁)) =
        (userProcessLaw q hq₀ hq₁).real E₀ * ((userProcessLaw q hq₀ hq₁).real E₁) ^ (N - 1) := by
    have hsplit := Finset.mul_prod_erase Finset.univ
      (fun i : Fin N => (userProcessLaw q hq₀ hq₁).real (if i = j₀ then E₀ else E₁))
      (Finset.mem_univ j₀)
    rw [← hsplit]
    simp only [↓reduceIte]
    congr 1
    have herase :
        (∏ i ∈ Finset.univ.erase j₀,
          (userProcessLaw q hq₀ hq₁).real (if i = j₀ then E₀ else E₁)) =
          ∏ _i ∈ Finset.univ.erase j₀, (userProcessLaw q hq₀ hq₁).real E₁ := by
      refine Finset.prod_congr rfl fun i hi => ?_
      simp only [Finset.ne_of_mem_erase hi, ↓reduceIte]
    rw [herase, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j₀),
      Finset.card_univ, Fintype.card_fin]
  have hE₀ :
      (userProcessLaw q hq₀ hq₁).real E₀ =
        (q / (1 + q)) * (if a + j = 0 then 1 else (1 - q) ^ (a + j - 1)) :=
    userProcessLaw_real_zero_true_and_all_false q hq₀ hq₁ (a + j)
  have hE₁ :
      (userProcessLaw q hq₀ hq₁).real E₁ =
        (1 / (1 + q)) * (1 - q) ^ (K + j) := by
    have hle : (a : ℤ) - (K : ℤ) ≤ ((a + j : ℕ) : ℤ) := by omega
    rw [userProcessLaw_real_all_false_Icc q hq₀ hq₁ ((a : ℤ) - K) ((a + j : ℕ) : ℤ) hle]
    congr 2
    omega
  rw [hprod, hE₀, hE₁, probReal_univ, mul_one, mul_pow, ← pow_mul]
  ring

/-- Conditional joint probability $\mathbf{P}(F_a \cap F_{a+j} \mid T_0^{(j_0)} = 1)$
(Eq. `\eqref{thu}` for $a + j \ge 1$, together with the $a = j = 0$ boundary case). -/
theorem cond_real_preemptiveMsgSuccess_inter (N K : ℕ) (j₀ : Fin N) (a j : ℕ)
    (haj : a + j ≤ K) (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1)
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    ((networkMeasure N q hq₀ hq₁ ε hε₀ hε₁)[|userActiveAtZero N j₀]).real
      (preemptiveMsgSuccess N K j₀ a ∩ preemptiveMsgSuccess N K j₀ (a + j)) =
      (1 / (1 + q)) ^ (N - 1) * (1 - q) ^ ((N - 1) * (K + j)) *
        (if a + j = 0 then 1 else (1 - q) ^ (a + j - 1)) := by
  have hpos : 0 < 1 + q := by linarith
  have hqpos : 0 < q / (1 + q) := div_pos hq₀ hpos
  have hsub :
      preemptiveMsgSuccess N K j₀ a ∩ preemptiveMsgSuccess N K j₀ (a + j) ⊆
        userActiveAtZero N j₀ := by
    intro ω hω
    exact hω.1.1.1
  have hmeas :
      MeasurableSet (preemptiveMsgSuccess N K j₀ a ∩ preemptiveMsgSuccess N K j₀ (a + j)) :=
    (measurableSet_preemptiveMsgSuccess N K j₀ a).inter
      (measurableSet_preemptiveMsgSuccess N K j₀ (a + j))
  rw [cond_real_of_subset hmeas hsub,
    networkMeasure_real_preemptiveMsgSuccess_inter N K j₀ a j haj q hq₀ hq₁ ε hε₀ hε₁,
    networkMeasure_real_userActiveAtZero N j₀ q hq₀ hq₁ ε hε₀ hε₁]
  field_simp [hqpos.ne']

/-- Closed-form expression for the individual message delivery probability $V$ in Theorem 1. -/
def theorem1IndividualFormula (N K : ℕ) (q ε : ℝ) : ℝ :=
  (1 - ε) * (1 / (1 + q)) ^ (N - 1) * (1 - q) ^ ((N - 1) * K) *
    (1 + ε * (1 - q) ^ (N - 1) *
        ((1 - ε ^ K * (1 - q) ^ (K * N)) / (1 - ε * (1 - q) ^ N)) +
      ((1 - (1 - q) ^ (N - 1)) / (1 - ε * (1 - q) ^ N)) *
        ((1 - (1 - q) ^ K) / q -
          ε * (1 - q) ^ (N + K - 1) *
            ((1 - ε ^ K * (1 - q) ^ ((N - 1) * K)) / (1 - ε * (1 - q) ^ (N - 1)))))

/-- Defining equation of `theorem1IndividualFormula`. -/
theorem theorem1IndividualFormula_def (N K : ℕ) (q ε : ℝ) :
    theorem1IndividualFormula N K q ε =
      (1 - ε) * (1 / (1 + q)) ^ (N - 1) * (1 - q) ^ ((N - 1) * K) *
        (1 + ε * (1 - q) ^ (N - 1) *
            ((1 - ε ^ K * (1 - q) ^ (K * N)) / (1 - ε * (1 - q) ^ N)) +
          ((1 - (1 - q) ^ (N - 1)) / (1 - ε * (1 - q) ^ N)) *
            ((1 - (1 - q) ^ K) / q -
              ε * (1 - q) ^ (N + K - 1) *
                ((1 - ε ^ K * (1 - q) ^ ((N - 1) * K)) / (1 - ε * (1 - q) ^ (N - 1))))) := by rfl

private theorem geom_sum_one_sub {r : ℝ} (hr : r ≠ 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ k = (1 - r ^ n) / (1 - r) := by
  rw [geom_sum_eq hr n]
  have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  have hne' : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
  field_simp [hne, hne']
  ring

/-- **Theorem 1**:
closed-form formula for the individual delivery probability $V$. -/
theorem theorem1_individual (N K : ℕ) (hN : 1 ≤ N) (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1)
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    individualDeliveryProb N K hN q hq₀ hq₁ ε hε₀ hε₁ =
      theorem1IndividualFormula N K q ε := by
  let μ := networkMeasure N q hq₀ hq₁ ε hε₀ hε₁
  let j₀ : Fin N := ⟨0, hN⟩
  have hpos : 0 < 1 + q := by linarith
  have hqpos : 0 < q / (1 + q) := div_pos hq₀ hpos
  have hb_pos : 0 < 1 - q := by linarith
  have hb_lt1 : 1 - q < 1 := by linarith
  have hsub_del : preemptiveMsgDelivered N K j₀ ⊆ userActiveAtZero N j₀ :=
    preemptiveMsgDelivered_subset_userActiveAtZero N K j₀
  rw [individualDeliveryProb_def,
    cond_real_of_subset (measurableSet_preemptiveMsgDelivered N K j₀) hsub_del,
    networkMeasure_real_userActiveAtZero N j₀ q hq₀ hq₁ ε hε₀ hε₁]
  have hunion_eq :
      preemptiveMsgDelivered N K j₀ =
        ⋃ i ∈ Finset.range (K + 1),
          (preemptiveMsgSuccess N K j₀ i ∩ {ω : FiniteNetworkSample N | ω.2 i = true}) := by
    rw [preemptiveMsgDelivered_def]
    rfl
  have hnoise_factor : ∀ T : Finset ℕ, T ⊆ Finset.range (K + 1) → T.Nonempty →
      μ.real
        (⋂ i ∈ T, (preemptiveMsgSuccess N K j₀ i ∩ {ω : FiniteNetworkSample N | ω.2 i = true})) =
        (1 - ε) ^ T.card * μ.real (⋂ i ∈ T, preemptiveMsgSuccess N K j₀ i) := by
    intro T _ ⟨i₀, hi₀⟩
    let E : Fin N → Set (ℤ → Bool) := fun u =>
      if u = j₀ then
        {w : ℤ → Bool | w 0 = true ∧ ∀ i ∈ T, ∀ k : ℕ, 1 ≤ k → k ≤ i → w k = false}
      else
        {w : ℤ → Bool | ∀ i ∈ T, ∀ m : ℤ, (i : ℤ) - K ≤ m → m ≤ (i : ℤ) → w m = false}
    let G : Set (ℕ → Bool) := {z : ℕ → Bool | ∀ i ∈ T, z i = true}
    have h1 :
        (⋂ i ∈ T, (preemptiveMsgSuccess N K j₀ i ∩ {ω : FiniteNetworkSample N | ω.2 i = true})) =
          {ω : FiniteNetworkSample N | (∀ u : Fin N, ω.1 u ∈ E u) ∧ ω.2 ∈ G} := by
      ext ⟨w, z⟩
      simp only [Set.mem_iInter, preemptiveMsgSuccess_def, preemptiveMsgSent_def, Set.mem_inter_iff,
        Set.mem_ofPred_eq, E, G]
      constructor
      · intro h
        refine ⟨fun u => ?_, fun i hi => (h i hi).2⟩
        by_cases hu : u = j₀
        · subst hu
          simp only [↓reduceIte]
          exact ⟨(h i₀ hi₀).1.1.1, fun i hi k hk1 hki => (h i hi).1.1.2 k hk1 hki⟩
        · simp only [hu, ↓reduceIte]
          intro i hi m hm1 hm2
          have hnot := (not_userTransmits_iff K (w u) i).mp ((h i hi).1.2 u hu)
          exact hnot m hm1 hm2
      · rintro ⟨hw, hz⟩ i hi
        have hj₀ := hw j₀
        simp only [↓reduceIte] at hj₀
        refine ⟨⟨⟨hj₀.1, fun k hk1 hki => hj₀.2 i hi k hk1 hki⟩, fun u hu => ?_⟩, hz i hi⟩
        rw [not_userTransmits_iff]
        have huw := hw u
        simp only [hu, ↓reduceIte] at huw
        exact huw i hi
    have h2 :
        (⋂ i ∈ T, preemptiveMsgSuccess N K j₀ i) =
          {ω : FiniteNetworkSample N | (∀ u : Fin N, ω.1 u ∈ E u) ∧ ω.2 ∈ Set.univ} := by
      ext ⟨w, z⟩
      simp only [Set.mem_iInter, preemptiveMsgSuccess_def, preemptiveMsgSent_def, Set.mem_inter_iff,
        Set.mem_ofPred_eq, Set.mem_univ, and_true, E]
      constructor
      · intro h u
        by_cases hu : u = j₀
        · subst hu
          simp only [↓reduceIte]
          exact ⟨(h i₀ hi₀).1.1, fun i hi k hk1 hki => (h i hi).1.2 k hk1 hki⟩
        · simp only [hu, ↓reduceIte]
          intro i hi m hm1 hm2
          have hnot := (not_userTransmits_iff K (w u) i).mp ((h i hi).2 u hu)
          exact hnot m hm1 hm2
      · intro hw i hi
        have hj₀ := hw j₀
        simp only [↓reduceIte] at hj₀
        refine ⟨⟨hj₀.1, fun k hk1 hki => hj₀.2 i hi k hk1 hki⟩, fun u hu => ?_⟩
        rw [not_userTransmits_iff]
        have huw := hw u
        simp only [hu, ↓reduceIte] at huw
        exact huw i hi
    rw [h1, h2, networkMeasure_real_pi_prod, networkMeasure_real_pi_prod,
      noiseProcessLaw_real_all_true ε hε₀ hε₁ T, probReal_univ, mul_one]
    ring
  rw [hunion_eq, measureReal_biUnion_interval_contiguous μ K ε
    (fun i => preemptiveMsgSuccess N K j₀ i)
    (fun i => {ω : FiniteNetworkSample N | ω.2 i = true})
    (fun i _ => measurableSet_preemptiveMsgSuccess N K j₀ i)
    (fun i _ => by
      have hm : Measurable (fun ω : FiniteNetworkSample N => ω.2 i) :=
        (measurable_pi_apply i).comp measurable_snd
      exact hm (measurableSet_singleton true))
    (fun a m b ham hmb hbK => preemptiveMsgSuccess_inter_subset N K j₀ a m b ham hmb hbK)
    hnoise_factor]
  have hsingle : ∀ i ∈ Finset.range (K + 1),
      μ.real (preemptiveMsgSuccess N K j₀ i) =
        (q / (1 + q)) * (1 / (1 + q)) ^ (N - 1) * (1 - q) ^ ((N - 1) * K) *
          (if i = 0 then 1 else (1 - q) ^ (i - 1)) := by
    intro i hi
    have hiK : i ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hinter := networkMeasure_real_preemptiveMsgSuccess_inter N K j₀ i 0 (by omega)
      q hq₀ hq₁ ε hε₀ hε₁
    change μ.real _ = _ at hinter
    simpa using hinter
  have hpair : ∀ j ∈ Finset.Icc 1 K, ∀ i ∈ Finset.range (K + 1 - j),
      μ.real (preemptiveMsgSuccess N K j₀ i ∩ preemptiveMsgSuccess N K j₀ (i + j)) =
        (q / (1 + q)) * (1 / (1 + q)) ^ (N - 1) * (1 - q) ^ ((N - 1) * (K + j)) *
          (1 - q) ^ (i + j - 1) := by
    intro j hj i hi
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hijK : i + j ≤ K := by
      have := Finset.mem_range.mp hi
      omega
    have hij_false : ¬ (i = 0 ∧ j = 0) := by omega
    have hinter :=
      networkMeasure_real_preemptiveMsgSuccess_inter N K j₀ i j hijK q hq₀ hq₁ ε hε₀ hε₁
    change μ.real _ = _ at hinter
    simpa [hij_false] using hinter
  let a : ℝ := (1 - q) ^ (N - 1)
  let b : ℝ := 1 - q
  have hb_ne1 : b ≠ 1 := by linarith
  have ha_le1 : a ≤ 1 := pow_le_one₀ hb_pos.le hb_lt1.le
  have ha_nonneg : 0 ≤ a := pow_nonneg hb_pos.le _
  have hab_lt1 : ε * (a * b) < 1 := by
    have h1 : a * b ≤ 1 := by
      calc
        a * b ≤ 1 * 1 := mul_le_mul ha_le1 hb_lt1.le hb_pos.le zero_le_one
        _ = 1 := one_mul 1
    have h2 : ε * (a * b) ≤ ε * 1 := mul_le_mul_of_nonneg_left h1 hε₀
    linarith
  have hea_lt1 : ε * a < 1 := by
    have h1 : ε * a ≤ ε * 1 := mul_le_mul_of_nonneg_left ha_le1 hε₀
    linarith
  have hsum_single :
      (∑ i ∈ Finset.range (K + 1), μ.real (preemptiveMsgSuccess N K j₀ i)) =
        (q / (1 + q)) * (1 / (1 + q)) ^ (N - 1) * a ^ K * (1 + (1 - b ^ K) / q) := by
    rw [Finset.sum_congr rfl hsingle, ← Finset.mul_sum, Finset.sum_range_succ']
    simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, add_tsub_cancel_right]
    have hgeom : (∑ x ∈ Finset.range K, (1 - q) ^ x) = (1 - b ^ K) / q := by
      dsimp only [b]
      rw [geom_sum_one_sub hb_ne1 K]
      have : 1 - (1 - q) = q := by ring
      rw [this]
    rw [hgeom, add_comm]
    dsimp only [a]
    ring
  have hsum_double :
      (∑ j ∈ Finset.Icc 1 K, ε ^ (j - 1) *
        ∑ i ∈ Finset.range (K + 1 - j),
          μ.real (preemptiveMsgSuccess N K j₀ i ∩ preemptiveMsgSuccess N K j₀ (i + j))) =
        (q / (1 + q)) * (1 / (1 + q)) ^ (N - 1) * a ^ K *
          ((a / q) * ((1 - (ε * (a * b)) ^ K) / (1 - ε * (a * b)) -
            b ^ K * ((1 - (ε * a) ^ K) / (1 - ε * a)))) := by
    have hcongr1 :
        (∑ j ∈ Finset.Icc 1 K, ε ^ (j - 1) *
          ∑ i ∈ Finset.range (K + 1 - j),
            μ.real (preemptiveMsgSuccess N K j₀ i ∩ preemptiveMsgSuccess N K j₀ (i + j))) =
          (q / (1 + q)) * (1 / (1 + q)) ^ (N - 1) * a ^ K *
            ∑ j ∈ Finset.Icc 1 K, ε ^ (j - 1) * a ^ j *
              ∑ i ∈ Finset.range (K + 1 - j), b ^ (i + j - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.sum_congr rfl (hpair j hj), ← Finset.mul_sum]
      have hpow_split : (1 - q) ^ ((N - 1) * (K + j)) = a ^ K * a ^ j := by
        dsimp only [a]
        rw [mul_add, pow_add, pow_mul, pow_mul]
      rw [hpow_split]
      dsimp only [b]
      ring
    rw [hcongr1]
    congr 1
    have hcongr2 :
        (∑ j ∈ Finset.Icc 1 K, ε ^ (j - 1) * a ^ j *
          ∑ i ∈ Finset.range (K + 1 - j), b ^ (i + j - 1)) =
          (a / q) * ∑ j ∈ Finset.Icc 1 K,
            ((ε * (a * b)) ^ (j - 1) - b ^ K * (ε * a) ^ (j - 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjK : j ≤ K := (Finset.mem_Icc.mp hj).2
      have hinner :
          (∑ i ∈ Finset.range (K + 1 - j), b ^ (i + j - 1)) =
            b ^ (j - 1) * ∑ i ∈ Finset.range (K + 1 - j), b ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hidx : i + j - 1 = (j - 1) + i := by omega
        rw [hidx, pow_add]
      rw [hinner, geom_sum_one_sub hb_ne1 (K + 1 - j)]
      have h1mb : 1 - b = q := by dsimp only [b]; ring
      have hpow_b : b ^ (j - 1) * (1 - b ^ (K + 1 - j)) = b ^ (j - 1) - b ^ K := by
        rw [mul_sub, mul_one, ← pow_add]
        have hidx : j - 1 + (K + 1 - j) = K := by omega
        rw [hidx]
      have haj : a ^ j = a * a ^ (j - 1) := by
        obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, (Nat.sub_add_cancel hj1).symm⟩
        simp [pow_succ, mul_comm]
      rw [h1mb, haj]
      calc
        ε ^ (j - 1) * (a * a ^ (j - 1)) * (b ^ (j - 1) * ((1 - b ^ (K + 1 - j)) / q))
          = (a / q) * (ε ^ (j - 1) * a ^ (j - 1) * (b ^ (j - 1) * (1 - b ^ (K + 1 - j)))) := by ring
        _ = (a / q) * (ε ^ (j - 1) * a ^ (j - 1) * (b ^ (j - 1) - b ^ K)) := by rw [hpow_b]
        _ = (a / q) * ((ε * (a * b)) ^ (j - 1) - b ^ K * (ε * a) ^ (j - 1)) := by
            rw [mul_pow, mul_pow, mul_pow]
            ring
    rw [hcongr2]
    congr 1
    have hshift :
        (∑ j ∈ Finset.Icc 1 K, ((ε * (a * b)) ^ (j - 1) - b ^ K * (ε * a) ^ (j - 1))) =
          ∑ m ∈ Finset.range K, ((ε * (a * b)) ^ m - b ^ K * (ε * a) ^ m) := by
      refine Finset.sum_nbij (fun j => j - 1) ?_ ?_ ?_ ?_
      · intro j hj
        have hj' := Finset.mem_Icc.mp (Finset.mem_coe.mp hj)
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
      · intro j₁ hj₁ j₂ hj₂ h
        have h1' := Finset.mem_Icc.mp (Finset.mem_coe.mp hj₁)
        have h2' := Finset.mem_Icc.mp (Finset.mem_coe.mp hj₂)
        dsimp only at h
        omega
      · intro m hm
        have hm' := Finset.mem_range.mp (Finset.mem_coe.mp hm)
        exact ⟨m + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by simp⟩
      · intro _ _; rfl
    rw [hshift, Finset.sum_sub_distrib, ← Finset.mul_sum,
      geom_sum_one_sub hab_lt1.ne K, geom_sum_one_sub hea_lt1.ne K]
  rw [hsum_single, hsum_double]
  have hdiv :
      ((1 - ε) * ((q / (1 + q)) * (1 / (1 + q)) ^ (N - 1) * a ^ K * (1 + (1 - b ^ K) / q)) -
        (1 - ε) ^ 2 * ((q / (1 + q)) * (1 / (1 + q)) ^ (N - 1) * a ^ K *
          ((a / q) * ((1 - (ε * (a * b)) ^ K) / (1 - ε * (a * b)) -
            b ^ K * ((1 - (ε * a) ^ K) / (1 - ε * a)))))) / (q / (1 + q)) =
        (1 - ε) * (1 / (1 + q)) ^ (N - 1) * a ^ K *
          (1 + (1 - b ^ K) / q - (1 - ε) * (a / q) *
            ((1 - (ε * (a * b)) ^ K) / (1 - ε * (a * b)) -
              b ^ K * ((1 - (ε * a) ^ K) / (1 - ε * a)))) := by
    field_simp [hqpos.ne']
  rw [hdiv, theorem1IndividualFormula_def]
  have hab_pow : (1 - q) ^ (K * N) = (a * b) ^ K := by
    dsimp only [a, b]
    rw [mul_pow, ← pow_mul]
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · omega
    · have : (N - 1) * K + K = K * N := by
        calc
          (N - 1) * K + K = ((N - 1) + 1) * K := by ring
          _ = N * K := by rw [Nat.sub_add_cancel hNpos]
          _ = K * N := Nat.mul_comm N K
      rw [← pow_add, this]
  have hN_pow : (1 - q) ^ N = a * b := by
    dsimp only [a, b]
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · omega
    · conv_lhs => rw [← Nat.sub_add_cancel hNpos, pow_succ]
  have hN_K1 : (1 - q) ^ (N + K - 1) = a * b ^ K := by
    dsimp only [a, b]
    rw [← pow_add]
    congr 1
    omega
  have hABC : (ε * (a * b)) ^ K = b ^ K * (ε * a) ^ K := by
    rw [mul_pow, mul_pow, mul_pow]
    ring
  have hq_eq : q = 1 - b := by dsimp only [b]; ring
  have h1mb_ne : 1 - b ≠ 0 := by linarith
  have h1eab_ne : 1 - ε * (a * b) ≠ 0 := sub_ne_zero.mpr hab_lt1.ne'
  have h1eab_norm : 1 - b * ε * a ≠ 0 := by
    intro h
    apply h1eab_ne
    linear_combination h
  have h1ea_ne : 1 - ε * a ≠ 0 := sub_ne_zero.mpr hea_lt1.ne'
  have hmain_alg :
      1 + (1 - b ^ K) / (1 - b) - (1 - ε) * (a / (1 - b)) *
        ((1 - (ε * (a * b)) ^ K) / (1 - ε * (a * b)) -
          b ^ K * ((1 - (ε * a) ^ K) / (1 - ε * a))) =
        1 + ε * a * ((1 - ε ^ K * (a * b) ^ K) / (1 - ε * (a * b))) +
          ((1 - a) / (1 - ε * (a * b))) *
            ((1 - b ^ K) / (1 - b) - ε * (a * b ^ K) * ((1 - ε ^ K * a ^ K) / (1 - ε * a))) := by
    rw [hABC, mul_pow ε a K, mul_pow a b K]
    field_simp [h1mb_ne, h1eab_ne, h1eab_norm, h1ea_ne]
    ring
  have hrhs_rew :
      (1 - ε) * (1 / (1 + q)) ^ (N - 1) * (1 - q) ^ ((N - 1) * K) *
        (1 + ε * (1 - q) ^ (N - 1) *
            ((1 - ε ^ K * (1 - q) ^ (K * N)) / (1 - ε * (1 - q) ^ N)) +
          ((1 - (1 - q) ^ (N - 1)) / (1 - ε * (1 - q) ^ N)) *
            ((1 - (1 - q) ^ K) / q -
              ε * (1 - q) ^ (N + K - 1) *
                ((1 - ε ^ K * (1 - q) ^ ((N - 1) * K)) / (1 - ε * (1 - q) ^ (N - 1))))) =
        (1 - ε) * (1 / (1 + q)) ^ (N - 1) * a ^ K *
          (1 + ε * a * ((1 - ε ^ K * (a * b) ^ K) / (1 - ε * (a * b))) +
            ((1 - a) / (1 - ε * (a * b))) *
              ((1 - b ^ K) / (1 - b) - ε * (a * b ^ K) * ((1 - ε ^ K * a ^ K) / (1 - ε * a)))) := by
    have hpow_aK : (1 - q) ^ ((N - 1) * K) = a ^ K := by
      dsimp only [a]; rw [pow_mul]
    have h1m1mb : 1 - (1 - b) = b := by ring
    rw [hab_pow, hN_pow, hN_K1, hpow_aK, hq_eq, h1m1mb]
  rw [hrhs_rew]
  congr 1
  rw [hq_eq]
  exact hmain_alg

/-- **Theorem 1**: closed-form formula for the system delivery probability $W$. -/
theorem theorem1_system (N K : ℕ) (hN : 1 ≤ N) (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1)
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    systemDeliveryProb N K q hq₀ hq₁ ε hε₀ hε₁ =
      N * (q / (1 + q)) * theorem1IndividualFormula N K q ε := by
  rw [systemDeliveryProb_eq_mul_individual N K hN q hq₀ hq₁ ε hε₀ hε₁,
    theorem1_individual N K hN q hq₀ hq₁ ε hε₀ hε₁]

/-- **Corollary 1** (`\eqref{V_finit}`): in a noiseless channel ($\varepsilon = 0$),
$$V = \left(\frac{1}{1+q}\right)^{N-1} (1-q)^{(N-1)K}
  \left(1 + \left(1 - (1-q)^{N-1}\right) \frac{1 - (1-q)^K}{q}\right).$$ -/
theorem corollary1_individual (N K : ℕ) (hN : 1 ≤ N) (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    individualDeliveryProb N K hN q hq₀ hq₁ 0 le_rfl zero_lt_one =
      (1 / (1 + q)) ^ (N - 1) * (1 - q) ^ ((N - 1) * K) *
        (1 + (1 - (1 - q) ^ (N - 1)) * ((1 - (1 - q) ^ K) / q)) := by
  rw [theorem1_individual N K hN q hq₀ hq₁ 0 le_rfl zero_lt_one, theorem1IndividualFormula_def]
  simp

/-- **Corollary 1**: in a noiseless channel ($\varepsilon = 0$),
$$W = N \frac{q}{1+q} \left(\frac{1}{1+q}\right)^{N-1} (1-q)^{(N-1)K}
  \left(1 + \left(1 - (1-q)^{N-1}\right) \frac{1 - (1-q)^K}{q}\right).$$ -/
theorem corollary1_system (N K : ℕ) (hN : 1 ≤ N) (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    systemDeliveryProb N K q hq₀ hq₁ 0 le_rfl zero_lt_one =
      N * (q / (1 + q)) * (1 / (1 + q)) ^ (N - 1) * (1 - q) ^ ((N - 1) * K) *
        (1 + (1 - (1 - q) ^ (N - 1)) * ((1 - (1 - q) ^ K) / q)) := by
  rw [systemDeliveryProb_eq_mul_individual N K hN q hq₀ hq₁ 0 le_rfl zero_lt_one,
    corollary1_individual N K hN q hq₀ hq₁]
  ring

/-- **Corollary 2**: for $\varepsilon = 0$ and $N > 1$, the individual and system delivery
probabilities are strictly decreasing in $K$ and attain their maximum at $K = 0$. -/
theorem corollary2_strictAnti_individual (N : ℕ) (hN : 1 < N) (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    StrictAnti
      (fun K : ℕ => individualDeliveryProb N K (by omega) q hq₀ hq₁ 0 le_rfl zero_lt_one) := by
  refine strictAnti_nat_of_succ_lt fun K => ?_
  rw [corollary1_individual N (K + 1) (by omega) q hq₀ hq₁,
    corollary1_individual N K (by omega) q hq₀ hq₁]
  have hpos : 0 < 1 + q := by linarith
  have hb_pos : 0 < 1 - q := by linarith
  have hb_lt1 : 1 - q < 1 := by linarith
  let b : ℝ := 1 - q
  obtain ⟨m, hm⟩ : ∃ m : ℕ, N - 1 = m + 1 := ⟨N - 2, by omega⟩
  have hfactor : 0 < (1 / (1 + q)) ^ (N - 1) * b ^ ((N - 1) * K) := by
    positivity
  have hgeom : (1 - b ^ (m + 1)) / q = ∑ r ∈ Finset.range (m + 1), b ^ r := by
    rw [geom_sum_one_sub (by dsimp only [b]; linarith : b ≠ 1) (m + 1)]
    have : 1 - b = q := by dsimp only [b]; ring
    rw [this]
  have hsum_pos : 0 < ∑ r ∈ Finset.range (m + 1), b ^ r := by
    rw [Finset.sum_range_succ']
    have h0 : 0 ≤ ∑ r ∈ Finset.range m, b ^ (r + 1) :=
      Finset.sum_nonneg fun r _ => pow_nonneg hb_pos.le _
    linarith [pow_zero b]
  have hdiff :
      (1 + (1 - b ^ (N - 1)) * ((1 - b ^ K) / q)) -
        b ^ (N - 1) * (1 + (1 - b ^ (N - 1)) * ((1 - b ^ (K + 1)) / q)) =
        (∑ r ∈ Finset.range (m + 1), b ^ r) *
          ((1 - b ^ K) * (1 - b ^ (m + 1)) + (1 - b) * (1 - b ^ (m + K + 1))) := by
    rw [hm, mul_comm (1 - b ^ (m + 1)) ((1 - b ^ K) / q),
      mul_comm (1 - b ^ (m + 1)) ((1 - b ^ (K + 1)) / q)]
    have h1 : (1 - b ^ K) / q * (1 - b ^ (m + 1)) =
        (1 - b ^ K) * ((1 - b ^ (m + 1)) / q) := by ring
    have h2 : (1 - b ^ (K + 1)) / q * (1 - b ^ (m + 1)) =
        (1 - b ^ (K + 1)) * ((1 - b ^ (m + 1)) / q) := by ring
    have h3 : 1 - b ^ (m + 1) = (1 - b) * ((1 - b ^ (m + 1)) / q) := by
      have : 1 - b = q := by dsimp only [b]; ring
      rw [this]
      field_simp [hq₀.ne']
    rw [h1, h2, hgeom]
    have h3' : 1 - b ^ (m + 1) = (1 - b) * ∑ r ∈ Finset.range (m + 1), b ^ r := by
      rw [← hgeom]; exact h3
    calc
      1 + (1 - b ^ K) * ∑ r ∈ Finset.range (m + 1), b ^ r -
          b ^ (m + 1) * (1 + (1 - b ^ (K + 1)) * ∑ r ∈ Finset.range (m + 1), b ^ r)
        = (1 - b ^ (m + 1)) +
            ((1 - b ^ K) - b ^ (m + 1) * (1 - b ^ (K + 1))) *
              ∑ r ∈ Finset.range (m + 1), b ^ r := by ring
      _ = (1 - b) * (∑ r ∈ Finset.range (m + 1), b ^ r) +
            ((1 - b ^ K) - b ^ (m + 1) * (1 - b ^ (K + 1))) *
              ∑ r ∈ Finset.range (m + 1), b ^ r := by rw [h3']
      _ = (∑ r ∈ Finset.range (m + 1), b ^ r) *
            ((1 - b) + (1 - b ^ K) - b ^ (m + 1) * (1 - b ^ (K + 1))) := by ring
      _ = (∑ r ∈ Finset.range (m + 1), b ^ r) *
            ((1 - b ^ K) * (1 - b ^ (m + 1)) + (1 - b) * (1 - b ^ (m + K + 1))) := by
          congr 1
          rw [pow_succ, show m + K + 1 = (m + 1) + K by omega, pow_add]
          ring
  have hpos_bracket :
      0 < (∑ r ∈ Finset.range (m + 1), b ^ r) *
        ((1 - b ^ K) * (1 - b ^ (m + 1)) + (1 - b) * (1 - b ^ (m + K + 1))) := by
    have h1 : 0 ≤ 1 - b ^ K := sub_nonneg.mpr (pow_le_one₀ hb_pos.le hb_lt1.le)
    have h2 : 0 < 1 - b ^ (m + 1) := sub_pos.mpr (pow_lt_one₀ hb_pos.le hb_lt1 (by omega))
    have h3 : 0 < 1 - b := by dsimp only [b]; linarith
    have h4 : 0 < 1 - b ^ (m + K + 1) := sub_pos.mpr (pow_lt_one₀ hb_pos.le hb_lt1 (by omega))
    have hinner : 0 < (1 - b ^ K) * (1 - b ^ (m + 1)) + (1 - b) * (1 - b ^ (m + K + 1)) :=
      add_pos_of_nonneg_of_pos (mul_nonneg h1 h2.le) (mul_pos h3 h4)
    exact mul_pos hsum_pos hinner
  have hpow_step : b ^ ((N - 1) * (K + 1)) = b ^ ((N - 1) * K) * b ^ (N - 1) := by
    rw [mul_add, mul_one, pow_add]
  change (1 / (1 + q)) ^ (N - 1) * b ^ ((N - 1) * (K + 1)) *
      (1 + (1 - b ^ (N - 1)) * ((1 - b ^ (K + 1)) / q)) <
    (1 / (1 + q)) ^ (N - 1) * b ^ ((N - 1) * K) *
      (1 + (1 - b ^ (N - 1)) * ((1 - b ^ K) / q))
  rw [hpow_step]
  have hrewrite :
      (1 / (1 + q)) ^ (N - 1) * b ^ ((N - 1) * K) *
          (1 + (1 - b ^ (N - 1)) * ((1 - b ^ K) / q)) -
        (1 / (1 + q)) ^ (N - 1) * (b ^ ((N - 1) * K) * b ^ (N - 1)) *
          (1 + (1 - b ^ (N - 1)) * ((1 - b ^ (K + 1)) / q)) =
        ((1 / (1 + q)) ^ (N - 1) * b ^ ((N - 1) * K)) *
          ((1 + (1 - b ^ (N - 1)) * ((1 - b ^ K) / q)) -
            b ^ (N - 1) * (1 + (1 - b ^ (N - 1)) * ((1 - b ^ (K + 1)) / q))) := by ring
  linarith [mul_pos hfactor (hdiff ▸ hpos_bracket)]

/-- **Corollary 2**: for $\varepsilon = 0$ and $N > 1$, the system delivery probability $W$ is
strictly decreasing in $K$. -/
theorem corollary2_strictAnti_system (N : ℕ) (hN : 1 < N) (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    StrictAnti (fun K : ℕ => systemDeliveryProb N K q hq₀ hq₁ 0 le_rfl zero_lt_one) := by
  intro K₁ K₂ hlt
  dsimp only
  have hpos : 0 < 1 + q := by linarith
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hfac : 0 < (N : ℝ) * (q / (1 + q)) := mul_pos hNpos (div_pos hq₀ hpos)
  rw [systemDeliveryProb_eq_mul_individual N K₁ (by omega) q hq₀ hq₁ 0 le_rfl zero_lt_one,
    systemDeliveryProb_eq_mul_individual N K₂ (by omega) q hq₀ hq₁ 0 le_rfl zero_lt_one]
  exact mul_lt_mul_of_pos_left (corollary2_strictAnti_individual N hN q hq₀ hq₁ hlt) hfac

theorem corollary2_max_at_zero (N K : ℕ) (hN : 1 < N) (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    individualDeliveryProb N K (by omega) q hq₀ hq₁ 0 le_rfl zero_lt_one ≤
      individualDeliveryProb N 0 (by omega) q hq₀ hq₁ 0 le_rfl zero_lt_one ∧
    systemDeliveryProb N K q hq₀ hq₁ 0 le_rfl zero_lt_one ≤
      systemDeliveryProb N 0 q hq₀ hq₁ 0 le_rfl zero_lt_one := by
  have hind :
      individualDeliveryProb N K (by omega) q hq₀ hq₁ 0 le_rfl zero_lt_one ≤
        individualDeliveryProb N 0 (by omega) q hq₀ hq₁ 0 le_rfl zero_lt_one :=
    (corollary2_strictAnti_individual N hN q hq₀ hq₁).antitone (Nat.zero_le K)
  refine ⟨hind, ?_⟩
  rw [systemDeliveryProb_eq_mul_individual N K (by omega) q hq₀ hq₁ 0 le_rfl zero_lt_one,
    systemDeliveryProb_eq_mul_individual N 0 (by omega) q hq₀ hq₁ 0 le_rfl zero_lt_one]
  have hpos : 0 < 1 + q := by linarith
  have hfac : 0 ≤ (N : ℝ) * (q / (1 + q)) := by positivity
  exact mul_le_mul_of_nonneg_left hind hfac

/-- **Remark 1**: since $W = N \frac{q}{1+q} V$ with $N \frac{q}{1+q} > 0$ independent of $K$,
the system and individual delivery probabilities have the exact same maximizers in $K$. -/
theorem remark1_same_maximizers (N : ℕ) (hN : 1 ≤ N) (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1)
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (K₀ : ℕ) :
    IsMaxOn (fun K => systemDeliveryProb N K q hq₀ hq₁ ε hε₀ hε₁) Set.univ K₀ ↔
      IsMaxOn (fun K => individualDeliveryProb N K hN q hq₀ hq₁ ε hε₀ hε₁) Set.univ K₀ := by
  have hpos : 0 < 1 + q := by linarith
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hfac : 0 < (N : ℝ) * (q / (1 + q)) := mul_pos hNpos (div_pos hq₀ hpos)
  simp only [IsMaxOn, IsMaxFilter, Filter.eventually_principal, Set.mem_univ, forall_true_left]
  refine forall_congr' fun K => ?_
  rw [systemDeliveryProb_eq_mul_individual N K hN q hq₀ hq₁ ε hε₀ hε₁,
    systemDeliveryProb_eq_mul_individual N K₀ hN q hq₀ hq₁ ε hε₀ hε₁]
  exact ⟨fun h => le_of_mul_le_mul_left h hfac, fun h => mul_le_mul_of_nonneg_left h hfac.le⟩

/-- **Remark 2**: if user `j`'s message from time `0` is delivered at slot `i`, then every
other user `j' ≠ j` was in the inactive state `0` (`false`) throughout `[i - K, i]`. -/
theorem remark2_silence_window (N K : ℕ) (j : Fin N) (i : ℕ)
    (ω : FiniteNetworkSample N) (hdel : ω ∈ preemptiveMsgDeliveredAt N K j i)
    (j' : Fin N) (hne : j' ≠ j) (t : ℤ) (ht1 : (i : ℤ) - K ≤ t) (ht2 : t ≤ i) :
    ω.1 j' t = false := by
  have hnot := (not_userTransmits_iff K (ω.1 j') i).mp (hdel.1.2 j' hne)
  exact hnot t ht1 ht2

/-- **Remark 2** (full characterization, lines 268–270): for any slot `i ≤ K`, user `j`'s
message generated at time `0` is delivered at slot `i` if and only if it has not been preempted by
slot `i`, every other user `j' ≠ j` is inactive throughout `[i - K, i]`, and slot `i` is
uncorrupted by noise. -/
theorem remark2_deliveredAt_iff (N K : ℕ) (j : Fin N) (i : ℕ) (hi : i ≤ K)
    (ω : FiniteNetworkSample N) :
    ω ∈ preemptiveMsgDeliveredAt N K j i ↔
      ω ∈ preemptiveMsgSent N j i ∧
        (∀ j' : Fin N, j' ≠ j → ∀ t : ℤ, (i : ℤ) - K ≤ t → t ≤ i → ω.1 j' t = false) ∧
        ω.2 i = true := by
  rw [preemptiveMsgDeliveredAt_def, preemptiveMsgSuccess_eq_inter_slotSuccess N K j i hi]
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, slotSuccess_def, ExistsUnique]
  constructor
  · rintro ⟨⟨hsent, j₁, _, huniq⟩, hnoise⟩
    have hj₁ : j₁ = j :=
      (huniq j ((userTransmits_def K (ω.1 j) i).mpr ⟨0, by omega, by omega, hsent.1⟩)).symm
    subst hj₁
    refine ⟨hsent, fun j' hne => ?_, hnoise⟩
    rw [← not_userTransmits_iff]
    exact fun htr => hne (huniq j' htr)
  · rintro ⟨hsent, hsil, hnoise⟩
    refine ⟨⟨hsent, j, (userTransmits_def K (ω.1 j) i).mpr ⟨0, by omega, by omega, hsent.1⟩,
      fun j' htr => ?_⟩, hnoise⟩
    by_contra hne
    exact (not_userTransmits_iff K (ω.1 j') i).mpr (hsil j' hne) htr

/-- **Figure 1** (`\label{fig_1}`, lines 125–171): with $K = 6$, if user `j` receives messages
at $n = 0$ and $n = 4$ (and no others in $[0, 10]$), the first message is transmitted in slots
`0, 1, 2, 3` (preempted at `4`). -/
theorem figure1_preemptive_overlap (N : ℕ) (j : Fin N) (ω : FiniteNetworkSample N)
    (h0 : ω.1 j 0 = true) (h1 : ω.1 j 1 = false) (h2 : ω.1 j 2 = false) (h3 : ω.1 j 3 = false)
    (h4 : ω.1 j 4 = true) :
    (∀ i : ℕ, i ≤ 3 → ω ∈ preemptiveMsgSent N j i) ∧
    (∀ i : ℕ, 4 ≤ i → ω ∉ preemptiveMsgSent N j i) := by
  refine ⟨fun i hi => ⟨h0, fun k hk1 hki => ?_⟩, fun i hi hsent => ?_⟩
  · have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
  · have hfalse : ω.1 j 4 = false := hsent.2 4 (by omega) hi
    rw [h4] at hfalse
    exact Bool.false_ne_true hfalse.symm

/-- **Figure 1** (`\label{fig_1}`, lines 125–171): with $K = 6$, when user `j` activates at
$n = 4$ and remains inactive across slots `5, ..., 10`, the second message is transmitted in
every slot `4, 5, ..., 10` without preemption (equivalently, the time-shifted trajectory
`t ↦ ω.1 j (t + 4)` satisfies the non-preemption condition on `1, ..., 6`). -/
theorem figure1_second_msg_transmitted (N : ℕ) (j : Fin N) (ω : FiniteNetworkSample N)
    (h4 : ω.1 j 4 = true)
    (h5_10 : ∀ k : ℕ, 1 ≤ k → k ≤ 6 → ω.1 j ((k : ℤ) + 4) = false) :
    (∀ i : ℕ, 4 ≤ i → i ≤ 10 → userTransmits 6 (ω.1 j) i) ∧
    ((fun t : ℤ => ω.1 j (t + 4)) 0 = true ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ 6 → (fun t : ℤ => ω.1 j (t + 4)) k = false) := by
  refine ⟨fun i hi4 hi10 => (userTransmits_def 6 (ω.1 j) i).mpr ⟨4, by omega, by omega, h4⟩,
    ?_, h5_10⟩
  simpa using h4

/-- **Figure 2** (`\label{fig_2}`, lines 659–755): if user `j₀` activates at time `0` without
preemption through slot `K`, other users collide with `j₀` in slots `0, ..., i - 1`, and
interference from other users ceases at slot `i` and remains absent at slot `K`, then `j₀` suffers
collisions before slot `i`, succeeds without collision throughout `[i, K]`, and achieves message
delivery at both `i + j` and `K`. -/
theorem figure2_collision_and_delivery_window (N K i j : ℕ) (hK : i + j ≤ K) (j₀ : Fin N)
    (ω : FiniteNetworkSample N) (hact : ω.1 j₀ 0 = true)
    (hno_pre : ∀ k : ℕ, 1 ≤ k → k ≤ K → ω.1 j₀ k = false)
    (hconf : ∀ s : ℕ, s < i → ∃ j' : Fin N, j' ≠ j₀ ∧ userTransmits K (ω.1 j') s)
    (hsucc_start : ∀ j' : Fin N, j' ≠ j₀ → ¬ userTransmits K (ω.1 j') i)
    (hsucc_end : ∀ j' : Fin N, j' ≠ j₀ → ¬ userTransmits K (ω.1 j') K)
    (hnoise_ij : ω.2 (i + j) = true) (hnoise_K : ω.2 K = true) :
    (∀ s : ℕ, s < i → ω ∉ preemptiveMsgSuccess N K j₀ s) ∧
    (∀ s : ℕ, i ≤ s → s ≤ K → ω ∈ preemptiveMsgSuccess N K j₀ s) ∧
    ω ∈ preemptiveMsgDeliveredAt N K j₀ (i + j) ∧
    ω ∈ preemptiveMsgDeliveredAt N K j₀ K := by
  have hsuc_i : ω ∈ preemptiveMsgSuccess N K j₀ i :=
    ⟨⟨hact, fun k hk1 hki => hno_pre k hk1 (hki.trans (by omega))⟩, hsucc_start⟩
  have hsuc_K : ω ∈ preemptiveMsgSuccess N K j₀ K :=
    ⟨⟨hact, hno_pre⟩, hsucc_end⟩
  have hsuc : ∀ s : ℕ, i ≤ s → s ≤ K → ω ∈ preemptiveMsgSuccess N K j₀ s :=
    fun s hsi hsK => preemptiveMsgSuccess_inter_subset N K j₀ i s K hsi hsK le_rfl ⟨hsuc_i, hsuc_K⟩
  refine ⟨fun s hs hmem => ?_, hsuc, ⟨hsuc (i + j) (by omega) hK, hnoise_ij⟩,
    ⟨hsuc K (by omega) le_rfl, hnoise_K⟩⟩
  rcases hconf s hs with ⟨j', hj', htr⟩
  exact hmem.2 j' hj' htr

end PreemptiveModel

end Papers.arxiv_2507_12368
