module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sergey Foss, Dmitriy Kim, and Andrey Turlikov, "Efficient Remote Monitoring through Noisy Random
Access with Retransmissions", arXiv:2507.12368 (v1), https://arxiv.org/abs/2507.12368v1. Original
paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2507_12368.FiniteUserDelivery

/-!
# Non-Preemptive History-Vector Retransmission Protocol (Remark 3)

This module formalizes Remark 3 (`\label{rem_3}`, lines 272–295) and the accompanying state-history
vector construction and Figure 3 (`\label{fig_3}`, lines 297–346) of Foss, Kim, and Turlikov
(`arXiv:2507.12368v1`).

## Main definitions

* `Papers.arxiv_2507_12368.stateHistoryVector`: the binary vector of length
  $K + 1$ transmitted in slot $n$ recording a user's states $(T_n^{(j)}, T_{n-1}^{(j)}, \dots,
  T_{n-K}^{(j)})$ over the current and preceding $K$ time slots.
* `Papers.arxiv_2507_12368.nonPreemptiveMsgSuccess`,
  `Papers.arxiv_2507_12368.nonPreemptiveMsgDeliveredAt`, and
  `Papers.arxiv_2507_12368.nonPreemptiveMsgDelivered`: non-preemptive message
  success ($\widetilde{F}_i^{(j)}$), slot delivery ($\widetilde{F}_i^{(j)} \cap D_i$), and window
  delivery events when each packet includes the $(K+1)$-bit state history vector.
* `Papers.arxiv_2507_12368.nonPreemptiveIndividualProb` ($\widetilde{V}$) and
  `Papers.arxiv_2507_12368.nonPreemptiveSystemProb` ($\widetilde{W}$).
* `Papers.arxiv_2507_12368.remark3IndividualFormula`: the closed-form expression
  `\eqref{V_tilda}` for $\widetilde{V}$.

## Main results

* `Papers.arxiv_2507_12368.figure3_history_vectors`: verification of the
  $(K+1)$-bit state history vectors `(1000000)`, `(0100000)`, `(0010000)`, `(0001000)`, and
  `(1000100)` for $K = 6$ in Figure 3.
* `Papers.arxiv_2507_12368.nonPreemptiveMsgSuccess_eq_inter_slotSuccess`: decomposition of
  $\widetilde{F}_i^{(j)}$ in terms of `Papers.arxiv_2507_12368.stateHistoryVector` and
  `Papers.arxiv_2507_12368.slotSuccess`.
* `Papers.arxiv_2507_12368.cond_real_nonPreemptiveMsgSuccess_inter`: exact joint
  conditional probability $\mathbf{P}(\widetilde{F}_a \cap \widetilde{F}_{a+j} \mid T_0^{(0)} = 1) =
  \left(\frac{1}{1+q}\right)^{N-1} (1-q)^{(N-1)(K+j)}$ (Eq. `\eqref{thu}` without the preemption
  factor $(1-q)^{i+j-1}$).
* `Papers.arxiv_2507_12368.remark3_individual` and
  `Papers.arxiv_2507_12368.remark3_system`: closed-form formulas `\eqref{V_tilda}`
  for $\widetilde{V}$ and $\widetilde{W} = N \frac{q}{1+q} \widetilde{V}$.
* `Papers.arxiv_2507_12368.individualDeliveryProb_le_nonPreemptive`,
  `Papers.arxiv_2507_12368.systemDeliveryProb_le_nonPreemptive`,
  `Papers.arxiv_2507_12368.individualDeliveryProb_eq_nonPreemptive_of_le_one`,
  `Papers.arxiv_2507_12368.individualDeliveryProb_lt_nonPreemptive`,
  `Papers.arxiv_2507_12368.systemDeliveryProb_lt_nonPreemptive`,
  `Papers.arxiv_2507_12368.individualDeliveryProb_lt_nonPreemptive_one`, and
  `Papers.arxiv_2507_12368.systemDeliveryProb_lt_nonPreemptive_one`: comparison
  $V \le \widetilde{V}$ and $W \le \widetilde{W}$ for all $K \ge 0$, equality $V = \widetilde{V}$
  for $K \le 1$, and strict domination $V < \widetilde{V}$ and $W < \widetilde{W}$ for all
  $K \ge 2$ ($N \ge 2$, or $N = 1$ with $\varepsilon > 0$).

## Source correspondence

* Section 3, Remark 3 (`\label{rem_3}`, lines 272–295) and Figure 3 (`\label{fig_3}`,
  lines 297–346).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2507_12368

section StateHistoryVector

/-- Binary state-history vector of length `K + 1` transmitted by a user with trajectory `T` at
time slot `n : ℤ`: entry `k : Fin (K + 1)` records `T (n - k.1)`. -/
def stateHistoryVector (K : ℕ) (T : ℤ → Bool) (n : ℤ) : Fin (K + 1) → Bool :=
  fun k => T (n - (k.1 : ℤ))

/-- Defining equation of `stateHistoryVector`. -/
theorem stateHistoryVector_def (K : ℕ) (T : ℤ → Bool) (n : ℤ) :
    stateHistoryVector K T n = fun k : Fin (K + 1) => T (n - (k.1 : ℤ)) := by rfl

/-- If user `j` becomes active at time `0` (`T 0 = true`), then in every slot `i ≤ K` the user
transmits (`userTransmits K T i`) and entry `⟨i, hi⟩` of `stateHistoryVector K T i` equals `true`,
regardless of any new activations in `1, ..., i`. -/
theorem stateHistoryVector_records_zero (K : ℕ) (T : ℤ → Bool) (h0 : T 0 = true)
    (i : ℕ) (hi : i ≤ K) :
    userTransmits K T i ∧ stateHistoryVector K T i ⟨i, Nat.lt_succ_of_le hi⟩ = true := by
  refine ⟨(userTransmits_def K T i).mpr ⟨0, by omega, by omega, h0⟩, ?_⟩
  rw [stateHistoryVector_def]
  simp [h0]

/-- **Figure 3** (`\label{fig_3}`, lines 297–346): for $K = 6$, when a user is active at $n = 0$
and $n = 4$ (and inactive at $-6, \dots, -1$ and $1, 2, 3$), the $(K+1)$-bit history vectors at
slots $n = 0, 1, 2, 3, 4$ are `(1000000)`, `(0100000)`, `(0010000)`, `(0001000)`, and `(1000100)`.
At $n = 4$, entry `0` records the new activation $T_4 = 1$ while entry `4` (the fifth entry)
records the earlier activation $T_0 = 1$, so the time-0 message is not preempted. -/
theorem figure3_history_vectors (T : ℤ → Bool)
    (hneg : ∀ t : ℤ, -6 ≤ t → t ≤ -1 → T t = false)
    (h0 : T 0 = true) (h1 : T 1 = false) (h2 : T 2 = false) (h3 : T 3 = false) (h4 : T 4 = true) :
    (∀ k : Fin 7, stateHistoryVector 6 T 0 k = decide (k.1 = 0)) ∧
    (∀ k : Fin 7, stateHistoryVector 6 T 1 k = decide (k.1 = 1)) ∧
    (∀ k : Fin 7, stateHistoryVector 6 T 2 k = decide (k.1 = 2)) ∧
    (∀ k : Fin 7, stateHistoryVector 6 T 3 k = decide (k.1 = 3)) ∧
    (∀ k : Fin 7, stateHistoryVector 6 T 4 k = (decide (k.1 = 0) || decide (k.1 = 4))) := by
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
  · rw [stateHistoryVector_def]
    rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
    · simp [hk0, h0]
    · have hk_ne : k.1 ≠ 0 := hkpos.ne'
      simp [hk_ne, hneg (-(k.1 : ℤ)) (by omega) (by omega)]
  · rw [stateHistoryVector_def]
    have hk_cases : k.1 = 0 ∨ k.1 = 1 ∨ 2 ≤ k.1 := by omega
    rcases hk_cases with hk0 | hk1 | hk2
    · simp [hk0, h1]
    · simp [hk1, h0]
    · have hne1 : k.1 ≠ 1 := by omega
      have harg : (1 : ℤ) - (k.1 : ℤ) = -(k.1 - 1 : ℕ) := by omega
      simp [hne1, hneg ((1 : ℤ) - (k.1 : ℤ)) (by omega) (by omega)]
  · rw [stateHistoryVector_def]
    have hk_cases : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 ∨ 3 ≤ k.1 := by omega
    rcases hk_cases with hk0 | hk1 | hk2 | hk3
    · simp [hk0, h2]
    · simp [hk1, h1]
    · simp [hk2, h0]
    · have hne2 : k.1 ≠ 2 := by omega
      simp [hne2, hneg ((2 : ℤ) - (k.1 : ℤ)) (by omega) (by omega)]
  · rw [stateHistoryVector_def]
    have hk_cases : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 ∨ k.1 = 3 ∨ 4 ≤ k.1 := by omega
    rcases hk_cases with hk0 | hk1 | hk2 | hk3 | hk4
    · simp [hk0, h3]
    · simp [hk1, h2]
    · simp [hk2, h1]
    · simp [hk3, h0]
    · have hne3 : k.1 ≠ 3 := by omega
      simp [hne3, hneg ((3 : ℤ) - (k.1 : ℤ)) (by omega) (by omega)]
  · rw [stateHistoryVector_def]
    have hk_cases : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 ∨ k.1 = 3 ∨ k.1 = 4 ∨ 5 ≤ k.1 := by omega
    rcases hk_cases with hk0 | hk1 | hk2 | hk3 | hk4 | hk5
    · simp [hk0, h4]
    · simp [hk1, h3]
    · simp [hk2, h2]
    · simp [hk3, h1]
    · simp [hk4, h0]
    · have hne0 : k.1 ≠ 0 := by omega
      have hne4 : k.1 ≠ 4 := by omega
      simp [hne0, hne4, hneg ((4 : ℤ) - (k.1 : ℤ)) (by omega) (by omega)]

end StateHistoryVector

section NonPreemptiveEvents

/-- Event $\widetilde{F}_i^{(j)}$: under the non-preemptive $(K+1)$-bit history-vector protocol
(Remark 3), user `j`'s activation at time $n = 0$ is successfully transmitted (without collision)
in slot `i : ℕ`. -/
def nonPreemptiveMsgSuccess (N K : ℕ) (j : Fin N) (i : ℕ) : Set (FiniteNetworkSample N) :=
  userActiveAtZero N j ∩ {ω | ∀ j' : Fin N, j' ≠ j → ¬ userTransmits K (ω.1 j') i}

/-- Defining equation of `nonPreemptiveMsgSuccess`. -/
theorem nonPreemptiveMsgSuccess_def (N K : ℕ) (j : Fin N) (i : ℕ) :
    nonPreemptiveMsgSuccess N K j i =
      userActiveAtZero N j ∩ {ω | ∀ j' : Fin N, j' ≠ j → ¬ userTransmits K (ω.1 j') i} := by
  rfl

theorem measurableSet_nonPreemptiveMsgSuccess (N K : ℕ) (j : Fin N) (i : ℕ) :
    MeasurableSet (nonPreemptiveMsgSuccess N K j i) := by
  rw [nonPreemptiveMsgSuccess_def]
  refine (measurableSet_userActiveAtZero N j).inter ?_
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

theorem preemptiveMsgSuccess_subset_nonPreemptiveMsgSuccess (N K : ℕ) (j : Fin N) (i : ℕ) :
    preemptiveMsgSuccess N K j i ⊆ nonPreemptiveMsgSuccess N K j i := by
  intro ω hω
  rw [preemptiveMsgSuccess_def, preemptiveMsgSent_def] at hω
  rw [nonPreemptiveMsgSuccess_def, userActiveAtZero_def]
  exact ⟨hω.1.1, hω.2⟩

/-- Interval contiguity of `nonPreemptiveMsgSuccess N K j`: if `a ≤ m ≤ b ≤ K`, then
$\widetilde{F}_a \cap \widetilde{F}_b \subseteq \widetilde{F}_m$. -/
theorem nonPreemptiveMsgSuccess_inter_subset (N K : ℕ) (j : Fin N) (a m b : ℕ)
    (ham : a ≤ m) (hmb : m ≤ b) (hbK : b ≤ K) :
    nonPreemptiveMsgSuccess N K j a ∩ nonPreemptiveMsgSuccess N K j b ⊆
      nonPreemptiveMsgSuccess N K j m := by
  rintro ω ⟨⟨h0, hother_a⟩, _, hother_b⟩
  refine ⟨h0, fun j' hne htr => ?_⟩
  rcases (userTransmits_def K (ω.1 j') m).mp htr with ⟨t, ht1, ht2, hTt⟩
  by_cases hta : t ≤ (a : ℤ)
  · exact hother_a j' hne ((userTransmits_def K (ω.1 j') a).mpr ⟨t, by omega, hta, hTt⟩)
  · exact hother_b j' hne ((userTransmits_def K (ω.1 j') b).mpr ⟨t, by omega, by omega, hTt⟩)

/-- Decomposition of $\widetilde{F}_i^{(j)}$ (`nonPreemptiveMsgSuccess N K j i`) in terms of the
$(K+1)$-bit `stateHistoryVector` and collision-free `slotSuccess`. -/
theorem nonPreemptiveMsgSuccess_eq_inter_slotSuccess (N K : ℕ) (j : Fin N) (i : ℕ) (hi : i ≤ K) :
    nonPreemptiveMsgSuccess N K j i =
      {ω | ω.1 j 0 = true ∧
        stateHistoryVector K (ω.1 j) i ⟨i, Nat.lt_succ_of_le hi⟩ = true} ∩
        slotSuccess N K i := by
  ext ω
  simp only [nonPreemptiveMsgSuccess_def, userActiveAtZero_def, slotSuccess_def,
    Set.mem_inter_iff, Set.mem_ofPred_eq, ExistsUnique]
  constructor
  · rintro ⟨h0, hother⟩
    have hrec := stateHistoryVector_records_zero K (ω.1 j) h0 i hi
    refine ⟨⟨h0, hrec.2⟩, j, hrec.1, fun j' hj' => ?_⟩
    by_contra hne
    exact hother j' hne hj'
  · rintro ⟨⟨h0, _⟩, j₁, _, huniq⟩
    have hj₁ : j₁ = j :=
      (huniq j (stateHistoryVector_records_zero K (ω.1 j) h0 i hi).1).symm
    subst hj₁
    exact ⟨h0, fun j' hne hj' => hne (huniq j' hj')⟩

/-- Event that user `j`'s message generated at time $n = 0$ is delivered to the BS in slot `i : ℕ`
under the non-preemptive $(K+1)$-bit history-vector protocol. -/
def nonPreemptiveMsgDeliveredAt (N K : ℕ) (j : Fin N) (i : ℕ) : Set (FiniteNetworkSample N) :=
  nonPreemptiveMsgSuccess N K j i ∩ {ω | ω.2 i = true}

/-- Defining equation of `nonPreemptiveMsgDeliveredAt`. -/
theorem nonPreemptiveMsgDeliveredAt_def (N K : ℕ) (j : Fin N) (i : ℕ) :
    nonPreemptiveMsgDeliveredAt N K j i =
      nonPreemptiveMsgSuccess N K j i ∩ {ω | ω.2 i = true} := by rfl

theorem measurableSet_nonPreemptiveMsgDeliveredAt (N K : ℕ) (j : Fin N) (i : ℕ) :
    MeasurableSet (nonPreemptiveMsgDeliveredAt N K j i) := by
  rw [nonPreemptiveMsgDeliveredAt_def]
  refine (measurableSet_nonPreemptiveMsgSuccess N K j i).inter ?_
  have hmeas : Measurable (fun ω : FiniteNetworkSample N => ω.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  exact hmeas (measurableSet_singleton true)

theorem preemptiveMsgDeliveredAt_subset_nonPreemptiveMsgDeliveredAt (N K : ℕ) (j : Fin N) (i : ℕ) :
    preemptiveMsgDeliveredAt N K j i ⊆ nonPreemptiveMsgDeliveredAt N K j i := by
  intro ω hω
  rw [preemptiveMsgDeliveredAt_def] at hω
  rw [nonPreemptiveMsgDeliveredAt_def]
  exact ⟨preemptiveMsgSuccess_subset_nonPreemptiveMsgSuccess N K j i hω.1, hω.2⟩

/-- Event that user `j`'s message generated at time $n = 0$ is delivered to the BS within the
retransmission window `0, 1, ..., K` under the non-preemptive history-vector protocol. -/
def nonPreemptiveMsgDelivered (N K : ℕ) (j : Fin N) : Set (FiniteNetworkSample N) :=
  ⋃ i ∈ Finset.range (K + 1), nonPreemptiveMsgDeliveredAt N K j i

/-- Defining equation of `nonPreemptiveMsgDelivered`. -/
theorem nonPreemptiveMsgDelivered_def (N K : ℕ) (j : Fin N) :
    nonPreemptiveMsgDelivered N K j =
      ⋃ i ∈ Finset.range (K + 1), nonPreemptiveMsgDeliveredAt N K j i := by rfl

theorem measurableSet_nonPreemptiveMsgDelivered (N K : ℕ) (j : Fin N) :
    MeasurableSet (nonPreemptiveMsgDelivered N K j) := by
  rw [nonPreemptiveMsgDelivered_def]
  exact MeasurableSet.biUnion (Finset.range (K + 1)).countable_toSet fun i _ =>
    measurableSet_nonPreemptiveMsgDeliveredAt N K j i

theorem preemptiveMsgDelivered_subset_nonPreemptiveMsgDelivered (N K : ℕ) (j : Fin N) :
    preemptiveMsgDelivered N K j ⊆ nonPreemptiveMsgDelivered N K j := by
  intro ω hω
  rw [preemptiveMsgDelivered_def, Set.mem_iUnion] at hω
  rcases hω with ⟨i, hi⟩
  rw [Set.mem_iUnion] at hi
  rcases hi with ⟨hiK, hdel⟩
  rw [nonPreemptiveMsgDelivered_def, Set.mem_iUnion]
  refine ⟨i, ?_⟩
  rw [Set.mem_iUnion]
  exact ⟨hiK, preemptiveMsgDeliveredAt_subset_nonPreemptiveMsgDeliveredAt N K j i hdel⟩

theorem nonPreemptiveMsgDelivered_subset_userActiveAtZero (N K : ℕ) (j : Fin N) :
    nonPreemptiveMsgDelivered N K j ⊆ userActiveAtZero N j := by
  intro ω hω
  rw [nonPreemptiveMsgDelivered_def, Set.mem_iUnion] at hω
  rcases hω with ⟨i, hi⟩
  rw [Set.mem_iUnion] at hi
  rcases hi with ⟨_, hdel⟩
  exact hdel.1.1

/-- Individual delivery probability $\widetilde{V}$ (Remark 3) for a user receiving a new message
at time $n = 0$ under the non-preemptive $(K+1)$-bit history-vector protocol. -/
def nonPreemptiveIndividualProb (N K : ℕ) (hN : 1 ≤ N) (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1)
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) : ℝ :=
  ((networkMeasure N q hq₀ hq₁ ε hε₀ hε₁)[|userActiveAtZero N ⟨0, hN⟩]).real
    (nonPreemptiveMsgDelivered N K ⟨0, hN⟩)

/-- Defining equation of `nonPreemptiveIndividualProb`. -/
theorem nonPreemptiveIndividualProb_def (N K : ℕ) (hN : 1 ≤ N) (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1)
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    nonPreemptiveIndividualProb N K hN q hq₀ hq₁ ε hε₀ hε₁ =
      ((networkMeasure N q hq₀ hq₁ ε hε₀ hε₁)[|userActiveAtZero N ⟨0, hN⟩]).real
        (nonPreemptiveMsgDelivered N K ⟨0, hN⟩) := by rfl

/-- System delivery event under the non-preemptive $(K+1)$-bit history-vector protocol: a unique
user receives a new message at time $n = 0$ and has that message delivered to the BS within slots
`0, ..., K`. -/
def nonPreemptiveSystemEvent (N K : ℕ) : Set (FiniteNetworkSample N) :=
  {ω | (∃! j : Fin N, ω.1 j 0 = true) ∧ ∃ j : Fin N, ω ∈ nonPreemptiveMsgDelivered N K j}

/-- Defining equation of `nonPreemptiveSystemEvent`. -/
theorem nonPreemptiveSystemEvent_def (N K : ℕ) :
    nonPreemptiveSystemEvent N K =
      {ω | (∃! j : Fin N, ω.1 j 0 = true) ∧ ∃ j : Fin N, ω ∈ nonPreemptiveMsgDelivered N K j} := by
  rfl

/-- System delivery probability $\widetilde{W}$ (Remark 3) under the non-preemptive protocol. -/
def nonPreemptiveSystemProb (N K : ℕ) (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1)
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) : ℝ :=
  (networkMeasure N q hq₀ hq₁ ε hε₀ hε₁).real (nonPreemptiveSystemEvent N K)

/-- Defining equation of `nonPreemptiveSystemProb`. -/
theorem nonPreemptiveSystemProb_def (N K : ℕ) (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1)
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    nonPreemptiveSystemProb N K q hq₀ hq₁ ε hε₀ hε₁ =
      (networkMeasure N q hq₀ hq₁ ε hε₀ hε₁).real (nonPreemptiveSystemEvent N K) := by rfl

/-- The user delivery events `nonPreemptiveMsgDelivered N K j` for `j : Fin N` are pairwise
disjoint, and their union equals `nonPreemptiveSystemEvent N K`. -/
theorem pairwiseDisjoint_nonPreemptiveMsgDelivered (N K : ℕ) :
    Pairwise
      (fun j₁ j₂ =>
        Disjoint (nonPreemptiveMsgDelivered N K j₁) (nonPreemptiveMsgDelivered N K j₂)) := by
  intro j₁ j₂ hne
  rw [Set.disjoint_left]
  intro ω h₁ h₂
  rw [nonPreemptiveMsgDelivered_def, Set.mem_iUnion] at h₁ h₂
  rcases h₁ with ⟨i₁, hi₁⟩
  rw [Set.mem_iUnion] at hi₁
  rcases hi₁ with ⟨hi₁K, hdel₁⟩
  rcases h₂ with ⟨i₂, hi₂⟩
  rw [Set.mem_iUnion] at hi₂
  rcases hi₂ with ⟨hi₂K, hdel₂⟩
  have h1K : i₁ ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₁K)
  have hact₂ : ω.1 j₂ 0 = true := by
    have h := hdel₂.1.1
    rw [userActiveAtZero_def] at h
    exact h
  have hnot₂ : ¬ userTransmits K (ω.1 j₂) i₁ := hdel₁.1.2 j₂ hne.symm
  exact hnot₂ ((userTransmits_def K (ω.1 j₂) i₁).mpr ⟨0, by omega, by omega, hact₂⟩)

theorem nonPreemptiveSystemEvent_eq_iUnion (N K : ℕ) :
    nonPreemptiveSystemEvent N K = ⋃ j : Fin N, nonPreemptiveMsgDelivered N K j := by
  ext ω
  simp only [nonPreemptiveSystemEvent_def, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨_, j, hj⟩
    exact ⟨j, hj⟩
  · rintro ⟨j, hj⟩
    refine ⟨⟨j, ?_, fun j' hj' => ?_⟩, j, hj⟩
    · have h := nonPreemptiveMsgDelivered_subset_userActiveAtZero N K j hj
      rw [userActiveAtZero_def] at h
      exact h
    · by_contra hne
      rw [nonPreemptiveMsgDelivered_def, Set.mem_iUnion] at hj
      rcases hj with ⟨i, hi⟩
      rw [Set.mem_iUnion] at hi
      rcases hi with ⟨hiK, hdel⟩
      have hiK' : i ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hiK)
      exact hdel.1.2 j' hne ((userTransmits_def K (ω.1 j') i).mpr ⟨0, by omega, by omega, hj'⟩)

/-- Every user `j : Fin N` has the same non-preemptive conditional delivery probability as user
`⟨0, hN⟩`. -/
theorem cond_real_nonPreemptiveMsgDelivered_eq_individual (N K : ℕ) (hN : 1 ≤ N) (j : Fin N)
    (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    ((networkMeasure N q hq₀ hq₁ ε hε₀ hε₁)[|userActiveAtZero N j]).real
      (nonPreemptiveMsgDelivered N K j) =
      nonPreemptiveIndividualProb N K hN q hq₀ hq₁ ε hε₀ hε₁ := by
  let μ := networkMeasure N q hq₀ hq₁ ε hε₀ hε₁
  let j₀ : Fin N := ⟨0, hN⟩
  have hmp := measurePreserving_swapUser N j₀ j q hq₀ hq₁ ε hε₀ hε₁
  have hpre_act : swapUser j₀ j ⁻¹' userActiveAtZero N j = userActiveAtZero N j₀ := by
    ext ω
    simp [swapUser_def, userActiveAtZero_def]
  have hpre_del :
      swapUser j₀ j ⁻¹' nonPreemptiveMsgDelivered N K j = nonPreemptiveMsgDelivered N K j₀ := by
    ext ω
    simp only [Set.mem_preimage, nonPreemptiveMsgDelivered_def, Set.mem_iUnion,
      nonPreemptiveMsgDeliveredAt_def, nonPreemptiveMsgSuccess_def, userActiveAtZero_def,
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
  rw [nonPreemptiveIndividualProb_def,
    cond_real_of_subset (measurableSet_nonPreemptiveMsgDelivered N K j)
      (nonPreemptiveMsgDelivered_subset_userActiveAtZero N K j),
    cond_real_of_subset (measurableSet_nonPreemptiveMsgDelivered N K j₀)
      (nonPreemptiveMsgDelivered_subset_userActiveAtZero N K j₀)]
  have h1 :
      μ.real (nonPreemptiveMsgDelivered N K j) = μ.real (nonPreemptiveMsgDelivered N K j₀) := by
    rw [measureReal_def, ← hmp.measure_preimage
      (measurableSet_nonPreemptiveMsgDelivered N K j).nullMeasurableSet, hpre_del,
      ← measureReal_def]
  have h2 : μ.real (userActiveAtZero N j) = μ.real (userActiveAtZero N j₀) := by
    rw [measureReal_def, ← hmp.measure_preimage
      (measurableSet_userActiveAtZero N j).nullMeasurableSet, hpre_act, ← measureReal_def]
  rw [h1, h2]

/-- System delivery probability relates to individual delivery probability by
$\widetilde{W} = N \frac{q}{1+q} \widetilde{V}$ for any $N \ge 1$. -/
theorem nonPreemptiveSystemProb_eq_mul_individual (N K : ℕ) (hN : 1 ≤ N) (q : ℝ) (hq₀ : 0 < q)
    (hq₁ : q < 1) (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    nonPreemptiveSystemProb N K q hq₀ hq₁ ε hε₀ hε₁ =
      N * (q / (1 + q)) * nonPreemptiveIndividualProb N K hN q hq₀ hq₁ ε hε₀ hε₁ := by
  let μ := networkMeasure N q hq₀ hq₁ ε hε₀ hε₁
  have hpos : 0 < 1 + q := by linarith
  have hqpos : 0 < q / (1 + q) := div_pos hq₀ hpos
  rw [nonPreemptiveSystemProb_def, nonPreemptiveSystemEvent_eq_iUnion, measureReal_def,
    measure_iUnion (pairwiseDisjoint_nonPreemptiveMsgDelivered N K)
      (measurableSet_nonPreemptiveMsgDelivered N K),
    ENNReal.tsum_toReal_eq (fun j => measure_ne_top μ _)]
  have hterm : ∀ j : Fin N,
      (μ (nonPreemptiveMsgDelivered N K j)).toReal =
        (q / (1 + q)) * nonPreemptiveIndividualProb N K hN q hq₀ hq₁ ε hε₀ hε₁ := by
    intro j
    rw [← measureReal_def,
      ← cond_real_nonPreemptiveMsgDelivered_eq_individual N K hN j q hq₀ hq₁ ε hε₀ hε₁,
      cond_real_of_subset (measurableSet_nonPreemptiveMsgDelivered N K j)
        (nonPreemptiveMsgDelivered_subset_userActiveAtZero N K j),
      networkMeasure_real_userActiveAtZero N j q hq₀ hq₁ ε hε₀ hε₁,
      mul_div_cancel₀ _ hqpos.ne']
  simp_rw [hterm]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

end NonPreemptiveEvents

section Remark3Formula

/-- Joint probability of
`nonPreemptiveMsgSuccess N K j₀ a ∩ nonPreemptiveMsgSuccess N K j₀ (a + j)`
for `a + j ≤ K`:
$$\mathbf{P}(\widetilde{F}_a \cap \widetilde{F}_{a+j}) =
  \frac{q}{1+q} \left(\frac{1}{1+q}\right)^{N-1} (1-q)^{(N-1)(K+j)}.$$ -/
theorem networkMeasure_real_nonPreemptiveMsgSuccess_inter (N K : ℕ) (j₀ : Fin N) (a j : ℕ)
    (haj : a + j ≤ K) (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1)
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    (networkMeasure N q hq₀ hq₁ ε hε₀ hε₁).real
      (nonPreemptiveMsgSuccess N K j₀ a ∩ nonPreemptiveMsgSuccess N K j₀ (a + j)) =
      (q / (1 + q)) * (1 / (1 + q)) ^ (N - 1) * (1 - q) ^ ((N - 1) * (K + j)) := by
  let E₀ : Set (ℤ → Bool) := {w : ℤ → Bool | w 0 = true}
  let E₁ : Set (ℤ → Bool) :=
    {w : ℤ → Bool | ∀ t : ℤ, (a : ℤ) - K ≤ t → t ≤ (a + j : ℕ) → w t = false}
  have heq :
      nonPreemptiveMsgSuccess N K j₀ a ∩ nonPreemptiveMsgSuccess N K j₀ (a + j) =
        {ω : FiniteNetworkSample N |
          (∀ i : Fin N, ω.1 i ∈ if i = j₀ then E₀ else E₁) ∧ ω.2 ∈ Set.univ} := by
    ext ⟨T, z⟩
    simp only [nonPreemptiveMsgSuccess_def, userActiveAtZero_def, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_univ, and_true, E₀, E₁]
    constructor
    · rintro ⟨⟨h0, ha_other⟩, ⟨_, haj_other⟩⟩ i
      by_cases hi : i = j₀
      · subst hi
        simp only [↓reduceIte]
        exact h0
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
      refine ⟨⟨hj₀, fun j' hne => ?_⟩, ⟨hj₀, fun j' hne => ?_⟩⟩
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
  have hE₀ : (userProcessLaw q hq₀ hq₁).real E₀ = q / (1 + q) :=
    userProcessLaw_real_eval_true q hq₀ hq₁
  have hE₁ : (userProcessLaw q hq₀ hq₁).real E₁ = (1 / (1 + q)) * (1 - q) ^ (K + j) := by
    have hle : (a : ℤ) - (K : ℤ) ≤ ((a + j : ℕ) : ℤ) := by omega
    rw [userProcessLaw_real_all_false_Icc q hq₀ hq₁ ((a : ℤ) - K) ((a + j : ℕ) : ℤ) hle]
    congr 2
    omega
  rw [hprod, hE₀, hE₁, probReal_univ, mul_one, mul_pow, ← pow_mul]
  ring

/-- Conditional joint probability $\mathbf{P}(\widetilde{F}_a \cap \widetilde{F}_{a+j} \mid
T_0^{(j_0)} = 1) = \left(\frac{1}{1+q}\right)^{N-1} (1-q)^{(N-1)(K+j)}$ (Eq. `\eqref{thu}` without
the preemption multiplier $(1-q)^{i+j-1}$, as noted in Remark 3). -/
theorem cond_real_nonPreemptiveMsgSuccess_inter (N K : ℕ) (j₀ : Fin N) (a j : ℕ)
    (haj : a + j ≤ K) (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1)
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    ((networkMeasure N q hq₀ hq₁ ε hε₀ hε₁)[|userActiveAtZero N j₀]).real
      (nonPreemptiveMsgSuccess N K j₀ a ∩ nonPreemptiveMsgSuccess N K j₀ (a + j)) =
      (1 / (1 + q)) ^ (N - 1) * (1 - q) ^ ((N - 1) * (K + j)) := by
  have hpos : 0 < 1 + q := by linarith
  have hqpos : 0 < q / (1 + q) := div_pos hq₀ hpos
  have hsub :
      nonPreemptiveMsgSuccess N K j₀ a ∩ nonPreemptiveMsgSuccess N K j₀ (a + j) ⊆
        userActiveAtZero N j₀ := by
    intro ω hω
    exact hω.1.1
  have hmeas :
      MeasurableSet
        (nonPreemptiveMsgSuccess N K j₀ a ∩ nonPreemptiveMsgSuccess N K j₀ (a + j)) :=
    (measurableSet_nonPreemptiveMsgSuccess N K j₀ a).inter
      (measurableSet_nonPreemptiveMsgSuccess N K j₀ (a + j))
  rw [cond_real_of_subset hmeas hsub,
    networkMeasure_real_nonPreemptiveMsgSuccess_inter N K j₀ a j haj q hq₀ hq₁ ε hε₀ hε₁,
    networkMeasure_real_userActiveAtZero N j₀ q hq₀ hq₁ ε hε₀ hε₁]
  field_simp [hqpos.ne']

/-- Closed-form expression `\eqref{V_tilda}` (Remark 3) for the individual delivery probability
$\widetilde{V}$ under the non-preemptive $(K+1)$-bit history-vector protocol. -/
def remark3IndividualFormula (N K : ℕ) (q ε : ℝ) : ℝ :=
  (1 - ε) * ((1 - q) ^ ((N - 1) * K) / (1 + q) ^ (N - 1)) *
    ((1 - ε ^ (K + 1) * (1 - q) ^ ((N - 1) * (K + 1))) / (1 - ε * (1 - q) ^ (N - 1)) +
      ((1 - (1 - q) ^ (N - 1)) / (1 - ε * (1 - q) ^ (N - 1))) *
        ((K : ℝ) - ε * (1 - q) ^ (N - 1) *
          ((1 - (ε * (1 - q) ^ (N - 1)) ^ K) / (1 - ε * (1 - q) ^ (N - 1)))))

/-- Defining equation of `remark3IndividualFormula`. -/
theorem remark3IndividualFormula_def (N K : ℕ) (q ε : ℝ) :
    remark3IndividualFormula N K q ε =
      (1 - ε) * ((1 - q) ^ ((N - 1) * K) / (1 + q) ^ (N - 1)) *
        ((1 - ε ^ (K + 1) * (1 - q) ^ ((N - 1) * (K + 1))) / (1 - ε * (1 - q) ^ (N - 1)) +
          ((1 - (1 - q) ^ (N - 1)) / (1 - ε * (1 - q) ^ (N - 1))) *
            ((K : ℝ) - ε * (1 - q) ^ (N - 1) *
              ((1 - (ε * (1 - q) ^ (N - 1)) ^ K) / (1 - ε * (1 - q) ^ (N - 1))))) := by rfl

private theorem geom_sum_one_sub_np {r : ℝ} (hr : r ≠ 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ k = (1 - r ^ n) / (1 - r) := by
  rw [geom_sum_eq hr n]
  have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  have hne' : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
  field_simp [hne, hne']
  ring

theorem remark3_bracket_induct (a ε : ℝ) (hr_ne : ε * a ≠ 1) (K : ℕ) :
    ((K + 1 : ℝ) - (1 - ε) * a * ∑ j ∈ Finset.Icc 1 K, ((K + 1 - j : ℕ) : ℝ) * (ε * a) ^ (j - 1)) =
      (1 - ε ^ (K + 1) * a ^ (K + 1)) / (1 - ε * a) +
        ((1 - a) / (1 - ε * a)) * ((K : ℝ) - ε * a * ((1 - (ε * a) ^ K) / (1 - ε * a))) := by
  have h1mr_ne : 1 - ε * a ≠ 0 := sub_ne_zero.mpr hr_ne.symm
  induction K with
  | zero =>
      simp only [Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty, mul_zero, sub_zero,
        Nat.cast_zero, zero_add, pow_one, pow_zero]
      rw [div_self h1mr_ne]
      ring
  | succ K ih =>
      have hsplit :
          (∑ j ∈ Finset.Icc 1 (K + 1), ((K + 1 + 1 - j : ℕ) : ℝ) * (ε * a) ^ (j - 1)) =
            (∑ j ∈ Finset.Icc 1 K, ((K + 1 - j : ℕ) : ℝ) * (ε * a) ^ (j - 1)) +
              ∑ j ∈ Finset.Icc 1 (K + 1), (ε * a) ^ (j - 1) := by
        have hIcc_succ : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
          ext j
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnotMem : (K + 1 : ℕ) ∉ Finset.Icc 1 K := by simp
        rw [hIcc_succ, Finset.sum_insert hnotMem, Finset.sum_insert hnotMem]
        have hlast : ((K + 1 + 1 - (K + 1) : ℕ) : ℝ) * (ε * a) ^ (K + 1 - 1) =
            (ε * a) ^ (K + 1 - 1) := by
          simp
        rw [hlast]
        have hsum_eq :
            (∑ x ∈ Finset.Icc 1 K, ((K + 1 + 1 - x : ℕ) : ℝ) * (ε * a) ^ (x - 1)) =
              (∑ x ∈ Finset.Icc 1 K, ((K + 1 - x : ℕ) : ℝ) * (ε * a) ^ (x - 1)) +
                ∑ x ∈ Finset.Icc 1 K, (ε * a) ^ (x - 1) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxK : x ≤ K := (Finset.mem_Icc.mp hx).2
          have hcast : ((K + 1 + 1 - x : ℕ) : ℝ) = ((K + 1 - x : ℕ) : ℝ) + 1 := by
            have : K + 1 + 1 - x = (K + 1 - x) + 1 := by omega
            rw [this, Nat.cast_add, Nat.cast_one]
          rw [hcast]
          ring
        rw [hsum_eq]
        ring
      have hgeom_shift :
          (∑ j ∈ Finset.Icc 1 (K + 1), (ε * a) ^ (j - 1)) =
            (1 - (ε * a) ^ (K + 1)) / (1 - ε * a) := by
        have hnbij :
            (∑ j ∈ Finset.Icc 1 (K + 1), (ε * a) ^ (j - 1)) =
              ∑ m ∈ Finset.range (K + 1), (ε * a) ^ m := by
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
        rw [hnbij, geom_sum_one_sub_np hr_ne (K + 1)]
      have hlhs :
          (((K + 1 : ℕ) : ℝ) + 1 -
              (1 - ε) * a *
                ∑ j ∈ Finset.Icc 1 (K + 1), ((K + 1 + 1 - j : ℕ) : ℝ) * (ε * a) ^ (j - 1)) =
            ((K + 1 : ℝ) -
                (1 - ε) * a * ∑ j ∈ Finset.Icc 1 K, ((K + 1 - j : ℕ) : ℝ) * (ε * a) ^ (j - 1)) +
              (1 - (1 - ε) * a * ((1 - (ε * a) ^ (K + 1)) / (1 - ε * a))) := by
        rw [hsplit, hgeom_shift, Nat.cast_add, Nat.cast_one]
        ring
      rw [hlhs, ih, Nat.cast_add, Nat.cast_one, mul_pow ε a (K + 1)]
      field_simp [h1mr_ne]
      ring

/-- **Remark 3** (`\label{rem_3}`, Eq. `\eqref{V_tilda}`): closed-form formula for the
individual delivery probability $\widetilde{V}$ under the non-preemptive $(K+1)$-bit history-vector
protocol. -/
theorem remark3_individual (N K : ℕ) (hN : 1 ≤ N) (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1)
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    nonPreemptiveIndividualProb N K hN q hq₀ hq₁ ε hε₀ hε₁ =
      remark3IndividualFormula N K q ε := by
  let μ := networkMeasure N q hq₀ hq₁ ε hε₀ hε₁
  let j₀ : Fin N := ⟨0, hN⟩
  have hpos : 0 < 1 + q := by linarith
  have hqpos : 0 < q / (1 + q) := div_pos hq₀ hpos
  have hb_pos : 0 < 1 - q := by linarith
  have hb_lt1 : 1 - q < 1 := by linarith
  have hsub_del : nonPreemptiveMsgDelivered N K j₀ ⊆ userActiveAtZero N j₀ :=
    nonPreemptiveMsgDelivered_subset_userActiveAtZero N K j₀
  rw [nonPreemptiveIndividualProb_def,
    cond_real_of_subset (measurableSet_nonPreemptiveMsgDelivered N K j₀) hsub_del,
    networkMeasure_real_userActiveAtZero N j₀ q hq₀ hq₁ ε hε₀ hε₁]
  have hunion_eq :
      nonPreemptiveMsgDelivered N K j₀ =
        ⋃ i ∈ Finset.range (K + 1),
          (nonPreemptiveMsgSuccess N K j₀ i ∩ {ω : FiniteNetworkSample N | ω.2 i = true}) := by
    rw [nonPreemptiveMsgDelivered_def]
    rfl
  have hnoise_factor : ∀ T : Finset ℕ, T ⊆ Finset.range (K + 1) → T.Nonempty →
      μ.real
        (⋂ i ∈ T,
          (nonPreemptiveMsgSuccess N K j₀ i ∩ {ω : FiniteNetworkSample N | ω.2 i = true})) =
        (1 - ε) ^ T.card * μ.real (⋂ i ∈ T, nonPreemptiveMsgSuccess N K j₀ i) := by
    intro T _ ⟨i₀, hi₀⟩
    let E : Fin N → Set (ℤ → Bool) := fun u =>
      if u = j₀ then {w : ℤ → Bool | w 0 = true}
      else {w : ℤ → Bool | ∀ i ∈ T, ∀ m : ℤ, (i : ℤ) - K ≤ m → m ≤ (i : ℤ) → w m = false}
    let G : Set (ℕ → Bool) := {z : ℕ → Bool | ∀ i ∈ T, z i = true}
    have h1 :
        (⋂ i ∈ T,
          (nonPreemptiveMsgSuccess N K j₀ i ∩ {ω : FiniteNetworkSample N | ω.2 i = true})) =
          {ω : FiniteNetworkSample N | (∀ u : Fin N, ω.1 u ∈ E u) ∧ ω.2 ∈ G} := by
      ext ⟨w, z⟩
      simp only [Set.mem_iInter, nonPreemptiveMsgSuccess_def, userActiveAtZero_def,
        Set.mem_inter_iff, Set.mem_ofPred_eq, E, G]
      constructor
      · intro h
        refine ⟨fun u => ?_, fun i hi => (h i hi).2⟩
        by_cases hu : u = j₀
        · subst hu
          simp only [↓reduceIte]
          exact (h i₀ hi₀).1.1
        · simp only [hu, ↓reduceIte]
          intro i hi m hm1 hm2
          have hnot := (not_userTransmits_iff K (w u) i).mp ((h i hi).1.2 u hu)
          exact hnot m hm1 hm2
      · rintro ⟨hw, hz⟩ i hi
        have hj₀ := hw j₀
        simp only [↓reduceIte] at hj₀
        refine ⟨⟨hj₀, fun u hu => ?_⟩, hz i hi⟩
        rw [not_userTransmits_iff]
        have huw := hw u
        simp only [hu, ↓reduceIte] at huw
        exact huw i hi
    have h2 :
        (⋂ i ∈ T, nonPreemptiveMsgSuccess N K j₀ i) =
          {ω : FiniteNetworkSample N | (∀ u : Fin N, ω.1 u ∈ E u) ∧ ω.2 ∈ Set.univ} := by
      ext ⟨w, z⟩
      simp only [Set.mem_iInter, nonPreemptiveMsgSuccess_def, userActiveAtZero_def,
        Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ, and_true, E]
      constructor
      · intro h u
        by_cases hu : u = j₀
        · subst hu
          simp only [↓reduceIte]
          exact (h i₀ hi₀).1
        · simp only [hu, ↓reduceIte]
          intro i hi m hm1 hm2
          have hnot := (not_userTransmits_iff K (w u) i).mp ((h i hi).2 u hu)
          exact hnot m hm1 hm2
      · intro hw i hi
        have hj₀ := hw j₀
        simp only [↓reduceIte] at hj₀
        refine ⟨hj₀, fun u hu => ?_⟩
        rw [not_userTransmits_iff]
        have huw := hw u
        simp only [hu, ↓reduceIte] at huw
        exact huw i hi
    rw [h1, h2, networkMeasure_real_pi_prod, networkMeasure_real_pi_prod,
      noiseProcessLaw_real_all_true ε hε₀ hε₁ T, probReal_univ, mul_one]
    ring
  rw [hunion_eq, measureReal_biUnion_interval_contiguous μ K ε
    (fun i => nonPreemptiveMsgSuccess N K j₀ i)
    (fun i => {ω : FiniteNetworkSample N | ω.2 i = true})
    (fun i _ => measurableSet_nonPreemptiveMsgSuccess N K j₀ i)
    (fun i _ => by
      have hm : Measurable (fun ω : FiniteNetworkSample N => ω.2 i) :=
        (measurable_pi_apply i).comp measurable_snd
      exact hm (measurableSet_singleton true))
    (fun a m b ham hmb hbK => nonPreemptiveMsgSuccess_inter_subset N K j₀ a m b ham hmb hbK)
    hnoise_factor]
  let a : ℝ := (1 - q) ^ (N - 1)
  have ha_le1 : a ≤ 1 := pow_le_one₀ hb_pos.le hb_lt1.le
  have hea_lt1 : ε * a < 1 := by
    have h1 : ε * a ≤ ε * 1 := mul_le_mul_of_nonneg_left ha_le1 hε₀
    linarith
  have hsingle : ∀ i ∈ Finset.range (K + 1),
      μ.real (nonPreemptiveMsgSuccess N K j₀ i) =
        (q / (1 + q)) * (1 / (1 + q)) ^ (N - 1) * a ^ K := by
    intro i hi
    have hiK : i ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hinter := networkMeasure_real_nonPreemptiveMsgSuccess_inter N K j₀ i 0 (by omega)
      q hq₀ hq₁ ε hε₀ hε₁
    change μ.real _ = _ at hinter
    have hpow : (1 - q) ^ ((N - 1) * (K + 0)) = a ^ K := by
      dsimp only [a]
      rw [Nat.add_zero, pow_mul]
    have hinter' :
        μ.real (nonPreemptiveMsgSuccess N K j₀ i ∩ nonPreemptiveMsgSuccess N K j₀ (i + 0)) =
          (q / (1 + q)) * (1 / (1 + q)) ^ (N - 1) * a ^ K := by
      rw [hinter, hpow]
    simpa only [Nat.add_zero, Set.inter_self] using hinter'
  have hpair : ∀ j ∈ Finset.Icc 1 K, ∀ i ∈ Finset.range (K + 1 - j),
      μ.real (nonPreemptiveMsgSuccess N K j₀ i ∩ nonPreemptiveMsgSuccess N K j₀ (i + j)) =
        (q / (1 + q)) * (1 / (1 + q)) ^ (N - 1) * a ^ K * a ^ j := by
    intro j hj i hi
    have hijK : i + j ≤ K := by
      have := Finset.mem_range.mp hi
      omega
    have hinter :=
      networkMeasure_real_nonPreemptiveMsgSuccess_inter N K j₀ i j hijK q hq₀ hq₁ ε hε₀ hε₁
    change μ.real _ = _ at hinter
    have hpow : (1 - q) ^ ((N - 1) * (K + j)) = a ^ K * a ^ j := by
      dsimp only [a]
      rw [mul_add, pow_add, pow_mul, pow_mul]
    rw [hinter, hpow]
    ring
  have hsum_single :
      (∑ i ∈ Finset.range (K + 1), μ.real (nonPreemptiveMsgSuccess N K j₀ i)) =
        (q / (1 + q)) * (1 / (1 + q)) ^ (N - 1) * a ^ K * (K + 1 : ℝ) := by
    rw [Finset.sum_congr rfl hsingle, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    ring
  have hsum_double :
      (∑ j ∈ Finset.Icc 1 K, ε ^ (j - 1) *
        ∑ i ∈ Finset.range (K + 1 - j),
          μ.real (nonPreemptiveMsgSuccess N K j₀ i ∩ nonPreemptiveMsgSuccess N K j₀ (i + j))) =
        (q / (1 + q)) * (1 / (1 + q)) ^ (N - 1) * a ^ K *
          (a * ∑ j ∈ Finset.Icc 1 K, ((K + 1 - j : ℕ) : ℝ) * (ε * a) ^ (j - 1)) := by
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [Finset.sum_congr rfl (hpair j hj), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have haj : a ^ j = a * a ^ (j - 1) := by
      obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, (Nat.sub_add_cancel hj1).symm⟩
      simp [pow_succ, mul_comm]
    rw [haj, mul_pow]
    ring
  rw [hsum_single, hsum_double]
  have hinv_pow : (1 / (1 + q)) ^ (N - 1) = ((1 + q) ^ (N - 1))⁻¹ := by
    rw [one_div, inv_pow]
  have h1qN_ne : (1 + q) ^ (N - 1) ≠ 0 := pow_ne_zero _ hpos.ne'
  have hdiv :
      ((1 - ε) * ((q / (1 + q)) * (1 / (1 + q)) ^ (N - 1) * a ^ K * (K + 1 : ℝ)) -
        (1 - ε) ^ 2 * ((q / (1 + q)) * (1 / (1 + q)) ^ (N - 1) * a ^ K *
          (a * ∑ j ∈ Finset.Icc 1 K, ((K + 1 - j : ℕ) : ℝ) * (ε * a) ^ (j - 1)))) /
        (q / (1 + q)) =
        (1 - ε) * (a ^ K / (1 + q) ^ (N - 1)) *
          ((K + 1 : ℝ) -
            (1 - ε) * a * ∑ j ∈ Finset.Icc 1 K, ((K + 1 - j : ℕ) : ℝ) * (ε * a) ^ (j - 1)) := by
    rw [hinv_pow]
    field_simp [hqpos.ne', h1qN_ne]
  rw [hdiv, remark3_bracket_induct a ε hea_lt1.ne K, remark3IndividualFormula_def]
  have haK : a ^ K = (1 - q) ^ ((N - 1) * K) := by
    dsimp only [a]; rw [pow_mul]
  have haK1 : (1 - q) ^ ((N - 1) * (K + 1)) = a ^ (K + 1) := by
    dsimp only [a]; rw [pow_mul]
  rw [haK, haK1]

/-- **Remark 3**: closed-form formula for the system delivery probability
$\widetilde{W} = N \frac{q}{1+q} \widetilde{V}$. -/
theorem remark3_system (N K : ℕ) (hN : 1 ≤ N) (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1)
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    nonPreemptiveSystemProb N K q hq₀ hq₁ ε hε₀ hε₁ =
      N * (q / (1 + q)) * remark3IndividualFormula N K q ε := by
  rw [nonPreemptiveSystemProb_eq_mul_individual N K hN q hq₀ hq₁ ε hε₀ hε₁,
    remark3_individual N K hN q hq₀ hq₁ ε hε₀ hε₁]

end Remark3Formula

section ComparisonWithPreemptive

/-- For all parameters $N \ge 1, K \ge 0, q \in (0, 1), \varepsilon \in [0, 1)$, the non-preemptive
individual delivery probability dominates the preemptive one: $V \le \widetilde{V}$. -/
theorem individualDeliveryProb_le_nonPreemptive (N K : ℕ) (hN : 1 ≤ N) (q : ℝ) (hq₀ : 0 < q)
    (hq₁ : q < 1) (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    individualDeliveryProb N K hN q hq₀ hq₁ ε hε₀ hε₁ ≤
      nonPreemptiveIndividualProb N K hN q hq₀ hq₁ ε hε₀ hε₁ := by
  let μ := networkMeasure N q hq₀ hq₁ ε hε₀ hε₁
  let j₀ : Fin N := ⟨0, hN⟩
  have hpos : 0 < 1 + q := by linarith
  have hqpos : 0 < q / (1 + q) := div_pos hq₀ hpos
  rw [individualDeliveryProb_def, nonPreemptiveIndividualProb_def,
    cond_real_of_subset (measurableSet_preemptiveMsgDelivered N K j₀)
      (preemptiveMsgDelivered_subset_userActiveAtZero N K j₀),
    cond_real_of_subset (measurableSet_nonPreemptiveMsgDelivered N K j₀)
      (nonPreemptiveMsgDelivered_subset_userActiveAtZero N K j₀)]
  refine div_le_div_of_nonneg_right ?_ ?_
  · exact measureReal_mono (preemptiveMsgDelivered_subset_nonPreemptiveMsgDelivered N K j₀)
      (measure_ne_top μ _)
  · rw [networkMeasure_real_userActiveAtZero N j₀ q hq₀ hq₁ ε hε₀ hε₁]
    exact hqpos.le

/-- System delivery probability domination $W \le \widetilde{W}$. -/
theorem systemDeliveryProb_le_nonPreemptive (N K : ℕ) (hN : 1 ≤ N) (q : ℝ) (hq₀ : 0 < q)
    (hq₁ : q < 1) (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    systemDeliveryProb N K q hq₀ hq₁ ε hε₀ hε₁ ≤
      nonPreemptiveSystemProb N K q hq₀ hq₁ ε hε₀ hε₁ := by
  rw [systemDeliveryProb_eq_mul_individual N K hN q hq₀ hq₁ ε hε₀ hε₁,
    nonPreemptiveSystemProb_eq_mul_individual N K hN q hq₀ hq₁ ε hε₀ hε₁]
  have hpos : 0 < 1 + q := by linarith
  have hfac : 0 ≤ (N : ℝ) * (q / (1 + q)) := by positivity
  exact mul_le_mul_of_nonneg_left
    (individualDeliveryProb_le_nonPreemptive N K hN q hq₀ hq₁ ε hε₀ hε₁) hfac

/-- For $K \le 1$, preemption never occurs (since $p_{1,1} = 0$), so $V = \widetilde{V}$. -/
theorem individualDeliveryProb_eq_nonPreemptive_of_le_one (N K : ℕ) (hN : 1 ≤ N) (hK : K ≤ 1)
    (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    individualDeliveryProb N K hN q hq₀ hq₁ ε hε₀ hε₁ =
      nonPreemptiveIndividualProb N K hN q hq₀ hq₁ ε hε₀ hε₁ := by
  rw [theorem1_individual N K hN q hq₀ hq₁ ε hε₀ hε₁,
    remark3_individual N K hN q hq₀ hq₁ ε hε₀ hε₁,
    theorem1IndividualFormula_def, remark3IndividualFormula_def]
  have hb_pos : 0 < 1 - q := by linarith
  have hb_lt1 : 1 - q < 1 := by linarith
  have hq_ne : q ≠ 0 := hq₀.ne'
  have h1ea_ne : 1 - ε * (1 - q) ^ (N - 1) ≠ 0 := by
    have : ε * (1 - q) ^ (N - 1) ≤ ε * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ hb_pos.le hb_lt1.le) hε₀
    linarith
  have h1eN_ne : 1 - ε * (1 - q) ^ N ≠ 0 := by
    have : ε * (1 - q) ^ N ≤ ε * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ hb_pos.le hb_lt1.le) hε₀
    linarith
  have hpref :
      (1 - ε) * ((1 - q) ^ ((N - 1) * K) / (1 + q) ^ (N - 1)) =
        (1 - ε) * (1 / (1 + q)) ^ (N - 1) * (1 - q) ^ ((N - 1) * K) := by
    ring
  rw [hpref]
  congr 1
  have hK_cases : K = 0 ∨ K = 1 := by omega
  rcases hK_cases with rfl | rfl
  · simp only [mul_zero, pow_zero, mul_one, sub_self, zero_div, zero_mul, add_zero,
      zero_add, Nat.cast_zero, pow_one]
    rw [div_self h1ea_ne]
  · have hN_split : (1 - q) ^ N = (1 - q) ^ (N - 1) * (1 - q) := by
      conv_lhs => rw [← Nat.sub_add_cancel hN, pow_succ]
    have hNK_split : (1 - q) ^ (N + 1 - 1) = (1 - q) ^ (N - 1) * (1 - q) := by
      have : N + 1 - 1 = N := by omega
      rw [this, hN_split]
    have h2_split : (1 - q) ^ ((N - 1) * 2) = (1 - q) ^ (N - 1) * (1 - q) ^ (N - 1) := by
      rw [mul_two, pow_add]
    simp only [mul_one, one_mul, pow_one, Nat.cast_one]
    rw [hNK_split, hN_split, h2_split]
    have h1eab_ne : 1 - ε * ((1 - q) ^ (N - 1) * (1 - q)) ≠ 0 := by
      rw [← hN_split]
      exact h1eN_ne
    have hq_div : (1 - (1 - q)) / q = 1 := by
      have : 1 - (1 - q) = q := by ring
      rw [this, div_self hq_ne]
    have h2_div :
        (1 - ε ^ 2 * ((1 - q) ^ (N - 1) * (1 - q) ^ (N - 1))) / (1 - ε * (1 - q) ^ (N - 1)) =
          1 + ε * (1 - q) ^ (N - 1) := by
      have hfac :
          1 - ε ^ 2 * ((1 - q) ^ (N - 1) * (1 - q) ^ (N - 1)) =
            (1 - ε * (1 - q) ^ (N - 1)) * (1 + ε * (1 - q) ^ (N - 1)) := by ring
      rw [hfac, mul_div_cancel_left₀ _ h1ea_ne]
    rw [div_self h1eab_ne, div_self h1ea_ne, hq_div, h2_div, mul_one, mul_one,
      div_mul_cancel₀ _ h1eab_ne, div_mul_cancel₀ _ h1ea_ne]

private theorem measureReal_strictMono_of_witness {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {A B C : Set Ω}
    (hC : MeasurableSet C)
    (hAB : A ⊆ B) (hCB : C ⊆ B) (hdisj : Disjoint A C) (hCpos : 0 < μ.real C) :
    μ.real A < μ.real B := by
  have hunion_sub : A ∪ C ⊆ B := Set.union_subset hAB hCB
  have hadd : μ.real (A ∪ C) = μ.real A + μ.real C :=
    measureReal_union hdisj hC
  have hle : μ.real (A ∪ C) ≤ μ.real B :=
    measureReal_mono hunion_sub (measure_ne_top μ _)
  linarith

private theorem userProcessLaw_real_true_false_true (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    (userProcessLaw q hq₀ hq₁).real
      {w : ℤ → Bool | w 0 = true ∧ w 1 = false ∧ w 2 = true} = q ^ 2 / (1 + q) := by
  let μ := userProcessLaw q hq₀ hq₁
  let S₁ : Set (ℤ → Bool) := {w | w 0 = true ∧ ∀ k : ℕ, 1 ≤ k → k ≤ 1 → w k = false}
  let S₂ : Set (ℤ → Bool) := {w | w 0 = true ∧ ∀ k : ℕ, 1 ≤ k → k ≤ 2 → w k = false}
  let E : Set (ℤ → Bool) := {w | w 0 = true ∧ w 1 = false ∧ w 2 = true}
  have hmeasS₂ : MeasurableSet S₂ := by
    have heq : S₂ = (fun w : ℤ → Bool => w 0) ⁻¹' {true} ∩
        ⋂ k ∈ (Finset.Icc 1 2 : Set ℕ), (fun w : ℤ → Bool => w k) ⁻¹' {false} := by
      ext w; simp [S₂]
    rw [heq]
    exact ((measurable_pi_apply (0 : ℤ)) (measurableSet_singleton true)).inter
      (MeasurableSet.biInter (Finset.Icc 1 2).countable_toSet fun k _ =>
        (measurable_pi_apply (k : ℤ)) (measurableSet_singleton false))
  have hmeasE : MeasurableSet E := by
    have heq : E = (fun w : ℤ → Bool => w 0) ⁻¹' {true} ∩
        ((fun w : ℤ → Bool => w 1) ⁻¹' {false} ∩ (fun w : ℤ → Bool => w 2) ⁻¹' {true}) := by
      ext w; simp [E]
    rw [heq]
    exact ((measurable_pi_apply (0 : ℤ)) (measurableSet_singleton true)).inter
      (((measurable_pi_apply (1 : ℤ)) (measurableSet_singleton false)).inter
        ((measurable_pi_apply (2 : ℤ)) (measurableSet_singleton true)))
  have hS₁_eq : S₁ = S₂ ∪ E := by
    ext w
    simp only [Set.mem_union]
    dsimp only [S₁, S₂, E]
    constructor
    · rintro ⟨h0, h1⟩
      cases hw2 : w 2
      · left
        refine ⟨h0, fun k hk1 hk2 => ?_⟩
        have hk_cases : k = 1 ∨ k = 2 := by omega
        rcases hk_cases with rfl | rfl
        · exact h1 1 le_rfl le_rfl
        · exact hw2
      · right
        exact ⟨h0, h1 1 le_rfl le_rfl, hw2⟩
    · rintro (⟨h0, h12⟩ | ⟨h0, h1, _⟩)
      · exact ⟨h0, fun k hk1 hk2 => h12 k hk1 (by omega)⟩
      · exact ⟨h0, fun k hk1 hk2 => by
          have : k = 1 := by omega
          subst this
          exact h1⟩
  have hdisj : Disjoint S₂ E := by
    rw [Set.disjoint_left]
    intro w h1 h2
    have hf : w 2 = false := h1.2 2 (by omega) le_rfl
    rw [h2.2.2] at hf
    exact Bool.false_ne_true hf.symm
  have hμS₁ : μ.real S₁ = q / (1 + q) := by
    simpa [μ, S₁] using userProcessLaw_real_zero_true_and_all_false q hq₀ hq₁ 1
  have hμS₂ : μ.real S₂ = (q / (1 + q)) * (1 - q) := by
    simpa [μ, S₂] using userProcessLaw_real_zero_true_and_all_false q hq₀ hq₁ 2
  have hunion : μ.real S₁ = μ.real S₂ + μ.real E := by
    rw [hS₁_eq, measureReal_union hdisj hmeasE]
  have hpos : 0 < 1 + q := by linarith
  have hdiff : μ.real E = μ.real S₁ - μ.real S₂ := by linarith
  change μ.real E = _
  rw [hdiff, hμS₁, hμS₂]
  field_simp [hpos.ne']
  ring

private theorem userProcessLaw_real_true_at_start_all_false (K : ℕ) (hK : 2 ≤ K)
    (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    (userProcessLaw q hq₀ hq₁).real
      {w : ℤ → Bool |
        w (1 - (K : ℤ)) = true ∧ ∀ t : ℤ, 2 - (K : ℤ) ≤ t → t ≤ 2 → w t = false} =
      (q / (1 + q)) * (1 - q) ^ K := by
  let μ := userProcessLaw q hq₀ hq₁
  let A_all : Set (ℤ → Bool) := {w | ∀ t : ℤ, 1 - (K : ℤ) ≤ t → t ≤ 2 → w t = false}
  let A_tail : Set (ℤ → Bool) := {w | ∀ t : ℤ, 2 - (K : ℤ) ≤ t → t ≤ 2 → w t = false}
  let E : Set (ℤ → Bool) :=
    {w | w (1 - (K : ℤ)) = true ∧ ∀ t : ℤ, 2 - (K : ℤ) ≤ t → t ≤ 2 → w t = false}
  have hmeasE : MeasurableSet E := by
    have heq : E = (fun w : ℤ → Bool => w (1 - (K : ℤ))) ⁻¹' {true} ∩
        ⋂ k ∈ (Finset.range (K + 1) : Set ℕ),
          (fun w : ℤ → Bool => w (2 - (K : ℤ) + (k : ℤ))) ⁻¹' {false} := by
      ext w
      simp only [E, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff, Set.mem_iInter, Finset.mem_coe, Finset.mem_range]
      refine and_congr_right' ⟨fun h k hk => h (2 - (K : ℤ) + k) (by omega) (by omega),
        fun h t ht1 ht2 => ?_⟩
      have hk := h (t - (2 - (K : ℤ))).toNat (by omega)
      have hadd : 2 - (K : ℤ) + ((t - (2 - (K : ℤ))).toNat : ℤ) = t := by omega
      rw [hadd] at hk
      exact hk
    rw [heq]
    exact ((measurable_pi_apply (1 - (K : ℤ))) (measurableSet_singleton true)).inter
      (MeasurableSet.biInter (Finset.range (K + 1)).countable_toSet fun k _ =>
        (measurable_pi_apply (2 - (K : ℤ) + (k : ℤ))) (measurableSet_singleton false))
  have hAtail_eq : A_tail = A_all ∪ E := by
    ext w
    simp only [Set.mem_union]
    dsimp only [A_tail, A_all, E]
    constructor
    · intro h
      cases hw : w (1 - (K : ℤ))
      · left
        intro t ht1 ht2
        by_cases hteq : t = 1 - (K : ℤ)
        · rw [hteq, hw]
        · exact h t (by omega) ht2
      · right
        exact ⟨hw, h⟩
    · rintro (h | ⟨_, h⟩)
      · exact fun t ht1 ht2 => h t (by omega) ht2
      · exact h
  have hdisj : Disjoint A_all E := by
    rw [Set.disjoint_left]
    intro w h1 h2
    have hf : w (1 - (K : ℤ)) = false := h1 (1 - (K : ℤ)) le_rfl (by omega)
    rw [h2.1] at hf
    exact Bool.false_ne_true hf.symm
  have hμ_all : μ.real A_all = (1 / (1 + q)) * (1 - q) ^ (K + 1) := by
    have hle : 1 - (K : ℤ) ≤ 2 := by omega
    have h := userProcessLaw_real_all_false_Icc q hq₀ hq₁ (1 - (K : ℤ)) 2 hle
    have hnat : ((2 : ℤ) - (1 - (K : ℤ))).toNat = K + 1 := by omega
    rw [hnat] at h
    exact h
  have hμ_tail : μ.real A_tail = (1 / (1 + q)) * (1 - q) ^ K := by
    have hle : 2 - (K : ℤ) ≤ 2 := by omega
    have h := userProcessLaw_real_all_false_Icc q hq₀ hq₁ (2 - (K : ℤ)) 2 hle
    have hnat : ((2 : ℤ) - (2 - (K : ℤ))).toNat = K := by omega
    rw [hnat] at h
    exact h
  have hunion : μ.real A_tail = μ.real A_all + μ.real E := by
    rw [hAtail_eq, measureReal_union hdisj hmeasE]
  have hdiff : μ.real E = μ.real A_tail - μ.real A_all := by linarith
  change μ.real E = _
  rw [hdiff, hμ_tail, hμ_all, pow_succ]
  ring

/-- For any $N \ge 2$ and $K \ge 2$, the non-preemptive individual delivery probability strictly
exceeds the preemptive one: $V < \widetilde{V}$. -/
theorem individualDeliveryProb_lt_nonPreemptive (N K : ℕ) (hN : 2 ≤ N) (hK : 2 ≤ K)
    (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    individualDeliveryProb N K (by omega) q hq₀ hq₁ ε hε₀ hε₁ <
      nonPreemptiveIndividualProb N K (by omega) q hq₀ hq₁ ε hε₀ hε₁ := by
  let μ := networkMeasure N q hq₀ hq₁ ε hε₀ hε₁
  let j₀ : Fin N := ⟨0, by omega⟩
  let j₁ : Fin N := ⟨1, by omega⟩
  have hjne : j₁ ≠ j₀ := by
    intro h
    exact Nat.one_ne_zero (congrArg Fin.val h)
  have hpos : 0 < 1 + q := by linarith
  have hqpos : 0 < q / (1 + q) := div_pos hq₀ hpos
  have hb_pos : 0 < 1 - q := by linarith
  have he_pos : 0 < 1 - ε := by linarith
  rw [individualDeliveryProb_def, nonPreemptiveIndividualProb_def,
    cond_real_of_subset (measurableSet_preemptiveMsgDelivered N K j₀)
      (preemptiveMsgDelivered_subset_userActiveAtZero N K j₀),
    cond_real_of_subset (measurableSet_nonPreemptiveMsgDelivered N K j₀)
      (nonPreemptiveMsgDelivered_subset_userActiveAtZero N K j₀)]
  refine div_lt_div_of_pos_right ?_ ?_
  · let E₀ : Set (ℤ → Bool) := {w : ℤ → Bool | w 0 = true ∧ w 1 = false ∧ w 2 = true}
    let E₁ : Set (ℤ → Bool) :=
      {w : ℤ → Bool |
        w (1 - (K : ℤ)) = true ∧ ∀ t : ℤ, 2 - (K : ℤ) ≤ t → t ≤ 2 → w t = false}
    let E_other : Set (ℤ → Bool) :=
      {w : ℤ → Bool | ∀ t : ℤ, -(K : ℤ) ≤ t → t ≤ 2 → w t = false}
    let G : Set (ℕ → Bool) := {z : ℕ → Bool | z 2 = true}
    let C : Set (FiniteNetworkSample N) :=
      {ω | (∀ j : Fin N, ω.1 j ∈ if j = j₀ then E₀ else if j = j₁ then E₁ else E_other) ∧
        ω.2 ∈ G}
    have hmeasE₀ : MeasurableSet E₀ := by
      have heq : E₀ = (fun w : ℤ → Bool => w 0) ⁻¹' {true} ∩
          ((fun w : ℤ → Bool => w 1) ⁻¹' {false} ∩ (fun w : ℤ → Bool => w 2) ⁻¹' {true}) := by
        ext w; simp [E₀]
      rw [heq]
      exact ((measurable_pi_apply (0 : ℤ)) (measurableSet_singleton true)).inter
        (((measurable_pi_apply (1 : ℤ)) (measurableSet_singleton false)).inter
          ((measurable_pi_apply (2 : ℤ)) (measurableSet_singleton true)))
    have hmeasE₁ : MeasurableSet E₁ := by
      have heq : E₁ = (fun w : ℤ → Bool => w (1 - (K : ℤ))) ⁻¹' {true} ∩
          ⋂ k ∈ (Finset.range (K + 1) : Set ℕ),
            (fun w : ℤ → Bool => w (2 - (K : ℤ) + (k : ℤ))) ⁻¹' {false} := by
        ext w
        simp only [E₁, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
          Set.mem_singleton_iff, Set.mem_iInter, Finset.mem_coe, Finset.mem_range]
        refine and_congr_right' ⟨fun h k hk => h (2 - (K : ℤ) + k) (by omega) (by omega),
          fun h t ht1 ht2 => ?_⟩
        have hk := h (t - (2 - (K : ℤ))).toNat (by omega)
        have hadd : 2 - (K : ℤ) + ((t - (2 - (K : ℤ))).toNat : ℤ) = t := by omega
        rw [hadd] at hk
        exact hk
      rw [heq]
      exact ((measurable_pi_apply (1 - (K : ℤ))) (measurableSet_singleton true)).inter
        (MeasurableSet.biInter (Finset.range (K + 1)).countable_toSet fun k _ =>
          (measurable_pi_apply (2 - (K : ℤ) + (k : ℤ))) (measurableSet_singleton false))
    have hmeasE_other : MeasurableSet E_other := by
      have heq : E_other = ⋂ k ∈ (Finset.range (K + 3) : Set ℕ),
          (fun w : ℤ → Bool => w (-(K : ℤ) + (k : ℤ))) ⁻¹' {false} := by
        ext w
        simp only [E_other, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_coe, Finset.mem_range,
          Set.mem_preimage, Set.mem_singleton_iff]
        refine ⟨fun h k hk => h (-(K : ℤ) + k) (by omega) (by omega), fun h t ht1 ht2 => ?_⟩
        have hk := h (t - (-(K : ℤ))).toNat (by omega)
        have hadd : -(K : ℤ) + ((t - (-(K : ℤ))).toNat : ℤ) = t := by omega
        rw [hadd] at hk
        exact hk
      rw [heq]
      exact MeasurableSet.biInter (Finset.range (K + 3)).countable_toSet fun k _ =>
        (measurable_pi_apply (-(K : ℤ) + (k : ℤ))) (measurableSet_singleton false)
    have hmeasG : MeasurableSet G := by
      have hm : Measurable (fun z : ℕ → Bool => z 2) := measurable_pi_apply 2
      exact hm (measurableSet_singleton true)
    have hmeasC : MeasurableSet C := by
      have heq : C = (Set.univ.pi
          (fun j : Fin N => if j = j₀ then E₀ else if j = j₁ then E₁ else E_other)) ×ˢ G := by
        ext ⟨w, z⟩
        simp [C]
      rw [heq]
      refine (MeasurableSet.univ_pi fun j => ?_).prod hmeasG
      split_ifs
      · exact hmeasE₀
      · exact hmeasE₁
      · exact hmeasE_other
    have hCB : C ⊆ nonPreemptiveMsgDelivered N K j₀ := by
      rintro ⟨w, z⟩ ⟨hw, hz⟩
      rw [nonPreemptiveMsgDelivered_def, Set.mem_iUnion]
      refine ⟨2, ?_⟩
      rw [Set.mem_iUnion]
      refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
      have hj₀ := hw j₀
      simp only [↓reduceIte] at hj₀
      rw [nonPreemptiveMsgDeliveredAt_def, nonPreemptiveMsgSuccess_def, userActiveAtZero_def]
      refine ⟨⟨hj₀.1, fun j' hne htr => ?_⟩, hz⟩
      rcases (userTransmits_def K (w j') 2).mp htr with ⟨m, hm1, hm2, hmT⟩
      have hj' := hw j'
      simp only [hne, ↓reduceIte] at hj'
      by_cases hj'1 : j' = j₁
      · subst hj'1
        simp only [↓reduceIte] at hj'
        have hf := hj'.2 m (by omega) hm2
        rw [hmT] at hf
        exact Bool.false_ne_true hf.symm
      · simp only [hj'1, ↓reduceIte] at hj'
        have hf := hj' m (by omega) hm2
        rw [hmT] at hf
        exact Bool.false_ne_true hf.symm
    have hdisj : Disjoint (preemptiveMsgDelivered N K j₀) C := by
      rw [Set.disjoint_left]
      rintro ⟨w, z⟩ hdel ⟨hw, _⟩
      rw [preemptiveMsgDelivered_def, Set.mem_iUnion] at hdel
      rcases hdel with ⟨i, hi⟩
      rw [Set.mem_iUnion] at hi
      rcases hi with ⟨hiK, hdel_i⟩
      rw [preemptiveMsgDeliveredAt_def, preemptiveMsgSuccess_def, preemptiveMsgSent_def] at hdel_i
      have hiK' : i ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hiK)
      have hj₁ := hw j₁
      simp only [hjne, ↓reduceIte] at hj₁
      have hj₀ := hw j₀
      simp only [↓reduceIte] at hj₀
      have hi_cases : i = 0 ∨ i = 1 ∨ 2 ≤ i := by omega
      rcases hi_cases with rfl | rfl | hi2
      · exact hdel_i.1.2 j₁ hjne
          ((userTransmits_def K (w j₁) 0).mpr ⟨1 - (K : ℤ), by omega, by omega, hj₁.1⟩)
      · exact hdel_i.1.2 j₁ hjne
          ((userTransmits_def K (w j₁) 1).mpr ⟨1 - (K : ℤ), by omega, by omega, hj₁.1⟩)
      · have hf := hdel_i.1.1.2 2 (by omega) hi2
        norm_num at hf
        rw [hj₀.2.2] at hf
        exact Bool.false_ne_true hf.symm
    have hCpos : 0 < μ.real C := by
      dsimp only [μ, C]
      rw [networkMeasure_real_pi_prod]
      have hG_eq : G = {z : ℕ → Bool | ∀ k ∈ ({2} : Finset ℕ), z k = true} := by
        ext z; simp [G]
      have hμG : 0 < (noiseProcessLaw ε hε₀ hε₁).real G := by
        rw [hG_eq, noiseProcessLaw_real_all_true ε hε₀ hε₁ {2}]
        simp [he_pos]
      refine mul_pos (Finset.prod_pos fun j _ => ?_) hμG
      split_ifs with hj0 hj1
      · dsimp only [E₀]
        rw [userProcessLaw_real_true_false_true q hq₀ hq₁]
        positivity
      · dsimp only [E₁]
        rw [userProcessLaw_real_true_at_start_all_false K hK q hq₀ hq₁]
        positivity
      · dsimp only [E_other]
        rw [userProcessLaw_real_all_false_Icc q hq₀ hq₁ (-(K : ℤ)) 2 (by omega)]
        positivity
    exact measureReal_strictMono_of_witness μ
      hmeasC (preemptiveMsgDelivered_subset_nonPreemptiveMsgDelivered N K j₀) hCB hdisj hCpos
  · rw [networkMeasure_real_userActiveAtZero N j₀ q hq₀ hq₁ ε hε₀ hε₁]
    exact hqpos

/-- System delivery probability strict domination $W < \widetilde{W}$ for $N \ge 2$ and
$K \ge 2$. -/
theorem systemDeliveryProb_lt_nonPreemptive (N K : ℕ) (hN : 2 ≤ N) (hK : 2 ≤ K)
    (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    systemDeliveryProb N K q hq₀ hq₁ ε hε₀ hε₁ <
      nonPreemptiveSystemProb N K q hq₀ hq₁ ε hε₀ hε₁ := by
  rw [systemDeliveryProb_eq_mul_individual N K (by omega) q hq₀ hq₁ ε hε₀ hε₁,
    nonPreemptiveSystemProb_eq_mul_individual N K (by omega) q hq₀ hq₁ ε hε₀ hε₁]
  have hpos : 0 < 1 + q := by linarith
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hfac : 0 < (N : ℝ) * (q / (1 + q)) := mul_pos hNpos (div_pos hq₀ hpos)
  exact mul_lt_mul_of_pos_left
    (individualDeliveryProb_lt_nonPreemptive N K hN hK q hq₀ hq₁ ε hε₀ hε₁) hfac

/-- For $N = 1$, $K \ge 2$, and $\varepsilon > 0$, the non-preemptive individual delivery
probability strictly exceeds the preemptive one: $V < \widetilde{V}$. -/
theorem individualDeliveryProb_lt_nonPreemptive_one (K : ℕ) (hK : 2 ≤ K)
    (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) (ε : ℝ) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    individualDeliveryProb 1 K le_rfl q hq₀ hq₁ ε hε₀.le hε₁ <
      nonPreemptiveIndividualProb 1 K le_rfl q hq₀ hq₁ ε hε₀.le hε₁ := by
  let μ := networkMeasure 1 q hq₀ hq₁ ε hε₀.le hε₁
  let j₀ : Fin 1 := ⟨0, Nat.zero_lt_one⟩
  have hpos : 0 < 1 + q := by linarith
  have hqpos : 0 < q / (1 + q) := div_pos hq₀ hpos
  have he_pos : 0 < 1 - ε := by linarith
  rw [individualDeliveryProb_def, nonPreemptiveIndividualProb_def,
    cond_real_of_subset (measurableSet_preemptiveMsgDelivered 1 K j₀)
      (preemptiveMsgDelivered_subset_userActiveAtZero 1 K j₀),
    cond_real_of_subset (measurableSet_nonPreemptiveMsgDelivered 1 K j₀)
      (nonPreemptiveMsgDelivered_subset_userActiveAtZero 1 K j₀)]
  refine div_lt_div_of_pos_right ?_ ?_
  · let E₀ : Set (ℤ → Bool) := {w : ℤ → Bool | w 0 = true ∧ w 1 = false ∧ w 2 = true}
    let S : Finset ℕ := {0, 1, 2}
    let F : ℕ → Set Bool := fun n => if n = 2 then {true} else {false}
    let G : Set (ℕ → Bool) := (S : Set ℕ).pi F
    let C : Set (FiniteNetworkSample 1) :=
      {ω : FiniteNetworkSample 1 | (∀ j : Fin 1, ω.1 j ∈ E₀) ∧ ω.2 ∈ G}
    have hmeasE₀ : MeasurableSet E₀ := by
      have heq : E₀ = (fun w : ℤ → Bool => w 0) ⁻¹' {true} ∩
          ((fun w : ℤ → Bool => w 1) ⁻¹' {false} ∩ (fun w : ℤ → Bool => w 2) ⁻¹' {true}) := by
        ext w; simp [E₀]
      rw [heq]
      exact ((measurable_pi_apply (0 : ℤ)) (measurableSet_singleton true)).inter
        (((measurable_pi_apply (1 : ℤ)) (measurableSet_singleton false)).inter
          ((measurable_pi_apply (2 : ℤ)) (measurableSet_singleton true)))
    have hmeasF : ∀ n ∈ (S : Set ℕ), MeasurableSet (F n) := fun n _ => by
      dsimp only [F]
      split_ifs <;> exact measurableSet_singleton _
    have hmeasG : MeasurableSet G := MeasurableSet.pi S.countable_toSet hmeasF
    have hmeasC : MeasurableSet C := by
      have heq : C = (Set.univ.pi (fun _ : Fin 1 => E₀)) ×ˢ G := by
        ext ⟨w, z⟩
        simp [C]
      rw [heq]
      exact (MeasurableSet.univ_pi fun _ => hmeasE₀).prod hmeasG
    have hCB : C ⊆ nonPreemptiveMsgDelivered 1 K j₀ := by
      rintro ⟨w, z⟩ ⟨hw, hz⟩
      rw [nonPreemptiveMsgDelivered_def, Set.mem_iUnion]
      refine ⟨2, ?_⟩
      rw [Set.mem_iUnion]
      refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
      have hj₀ : w j₀ ∈ E₀ := hw j₀
      rw [nonPreemptiveMsgDeliveredAt_def, nonPreemptiveMsgSuccess_def, userActiveAtZero_def]
      refine ⟨⟨hj₀.1, fun j' hne _ => ?_⟩, ?_⟩
      · exact hne (by rw [Fin.eq_zero j', Fin.eq_zero j₀])
      · have hz2 := hz 2 (by simp [S])
        simpa [F] using hz2
    have hdisj : Disjoint (preemptiveMsgDelivered 1 K j₀) C := by
      rw [Set.disjoint_left]
      rintro ⟨w, z⟩ hdel ⟨hw, hz⟩
      rw [preemptiveMsgDelivered_def, Set.mem_iUnion] at hdel
      rcases hdel with ⟨i, hi⟩
      rw [Set.mem_iUnion] at hi
      rcases hi with ⟨_, hdel_i⟩
      rw [preemptiveMsgDeliveredAt_def, preemptiveMsgSuccess_def, preemptiveMsgSent_def] at hdel_i
      have hj₀ : w j₀ ∈ E₀ := hw j₀
      have hi_cases : i = 0 ∨ i = 1 ∨ 2 ≤ i := by omega
      rcases hi_cases with rfl | rfl | hi2
      · have hz0 : z 0 = false := by
          have h := hz 0 (by simp [S])
          simpa [F] using h
        have hz0' : z 0 = true := hdel_i.2
        rw [hz0'] at hz0
        exact Bool.false_ne_true hz0.symm
      · have hz1 : z 1 = false := by
          have h := hz 1 (by simp [S])
          simpa [F] using h
        have hz1' : z 1 = true := hdel_i.2
        rw [hz1'] at hz1
        exact Bool.false_ne_true hz1.symm
      · have hf := hdel_i.1.1.2 2 (by omega) hi2
        norm_num at hf
        rw [hj₀.2.2] at hf
        exact Bool.false_ne_true hf.symm
    have hCpos : 0 < μ.real C := by
      have hμG : 0 < (noiseProcessLaw ε hε₀.le hε₁).real G := by
        rw [measureReal_def]
        dsimp only [G]
        rw [noiseProcessLaw_def, Measure.infinitePi_pi _ hmeasF, ENNReal.toReal_prod]
        refine Finset.prod_pos fun n _ => ?_
        dsimp only [F]
        split_ifs
        · rw [← measureReal_def, noiseSlotLaw_real_true ε hε₀.le hε₁]
          exact he_pos
        · rw [← measureReal_def, noiseSlotLaw_real_false ε hε₀.le hε₁]
          exact hε₀
      dsimp only [μ, C]
      rw [networkMeasure_real_pi_prod]
      refine mul_pos (Finset.prod_pos fun _ _ => ?_) hμG
      dsimp only [E₀]
      rw [userProcessLaw_real_true_false_true q hq₀ hq₁]
      positivity
    exact measureReal_strictMono_of_witness μ
      hmeasC (preemptiveMsgDelivered_subset_nonPreemptiveMsgDelivered 1 K j₀) hCB hdisj hCpos
  · rw [networkMeasure_real_userActiveAtZero 1 j₀ q hq₀ hq₁ ε hε₀.le hε₁]
    exact hqpos

/-- System delivery probability strict domination $W < \widetilde{W}$ for $N = 1$,
$K \ge 2$, and $\varepsilon > 0$. -/
theorem systemDeliveryProb_lt_nonPreemptive_one (K : ℕ) (hK : 2 ≤ K)
    (q : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) (ε : ℝ) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    systemDeliveryProb 1 K q hq₀ hq₁ ε hε₀.le hε₁ <
      nonPreemptiveSystemProb 1 K q hq₀ hq₁ ε hε₀.le hε₁ := by
  rw [systemDeliveryProb_eq_mul_individual 1 K le_rfl q hq₀ hq₁ ε hε₀.le hε₁,
    nonPreemptiveSystemProb_eq_mul_individual 1 K le_rfl q hq₀ hq₁ ε hε₀.le hε₁]
  have hfac : 0 < ((1 : ℕ) : ℝ) * (q / (1 + q)) := by positivity
  exact mul_lt_mul_of_pos_left
    (individualDeliveryProb_lt_nonPreemptive_one K hK q hq₀ hq₁ ε hε₀ hε₁) hfac

end ComparisonWithPreemptive

end Papers.arxiv_2507_12368
