module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aneesh Raghavan, M. Umar B. Niazi, and Karl H.
   Johansson, "Sequential Binary Hypothesis Testing with Competing Agents under Information
   Asymmetry", arXiv:2504.02743 (v1), https://arxiv.org/abs/2504.02743. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2504_02743.CondIIDSpace
public import Papers.arxiv_2504_02743.SignalingAndEntropy

/-!
# Optimal Belief Fusion, Stopping-Time Synchronization, and Entropy Concavity

This module formalizes Section III-B (`Optimal Belief Fusion and Stopping Time`) of Aneesh
Raghavan, M. Umar B. Niazi, and Karl H. Johansson, *"Sequential Binary Hypothesis Testing with
Competing Agents under Information Asymmetry"* (`arXiv:2504.02743v1`,
`main-cdc2025.tex`):

1. **Asymptotic individual accuracy (Lemma 1, lines 401--407)**:
   - `Papers.arxiv_2504_02743.CompetitiveHypothesisSpace.lemma1_asymptotic_accuracy`: under
     asymptotic identifiability, for every $\beta > 0$, $\mathbb{P}$-almost every sample path
     $\omega$ satisfies $\exists N^i_\beta(\omega), \forall n > N^i_\beta(\omega)$,
     $\pi^i_n(\theta^0)(\omega) < \beta \lor \pi^i_n(\theta^1)(\omega) < \beta$.
   - `Papers.arxiv_2504_02743.CondIIDHypothesisSpec.lemma1_asymptotic_accuracy`: unconditional
     verification of Lemma 1 on canonical conditionally i.i.d. spaces.
2. **Individual and synchronized stopping times (Proposition 2, lines 416--445)**:
   - `CompetitiveHypothesisSpace.agentStoppingTime`: individual threshold stopping time
     $\tau^i(\omega) = \inf \{n \ge 1 : \min(\pi^i_n(\theta^0), \pi^i_n(\theta^1)) \le \beta\}$.
   - `CompetitiveHypothesisSpace.systemStoppingTime`: competitive stopping time
     $\tau(\omega) = \min(\tau^{\mathsf{A}}(\omega), \tau^{\mathsf{B}}(\omega))$.
   - `CompetitiveHypothesisSpace.observedStoppingTime` and
     `CompetitiveHypothesisSpace.observedStoppingTime_eq_systemStoppingTime`: exact pathwise
     stopping-time synchronization $\tau^{\mathsf{A}}_{\mathrm{obs}}(\omega) = \tau(\omega) =
     \tau^{\mathsf{B}}_{\mathrm{obs}}(\omega)$ via invariance of `BinaryBelief.minProb` under
     `signaledBelief`.
   - `stoppingAgentDecision`, `alternateAgentDecision`,
     `proposition3_stopping_agent_optimality`, `proposition3_alternate_agent_optimality`,
     `proposition3_continuation_invariant`, and `proposition3_problem4_min_stoppingTime`:
     optimality of $w^i_n = 1$ for $n \le \tau$ and thresholds $T^i_{\theta^0} = T^i_{\theta^1} =
     \beta$ in Problem (8), threshold policy `stoppingAgentDecision` (Eq. (10)), and alternate
     agent MAP policy `alternateAgentDecision` (Eq. (11)).
3. **Entropy-based interpretation of belief fusion** (lines 454--465):
   - `fusedBelief_entropy_concave` and `fusedBelief_entropy_min_extremal`.

## Main declarations

- `Papers.arxiv_2504_02743.CompetitiveHypothesisSpace.lemma1_asymptotic_accuracy`
- `Papers.arxiv_2504_02743.CompetitiveHypothesisSpace.agentStoppingTime`,
  `Papers.arxiv_2504_02743.CompetitiveHypothesisSpace.systemStoppingTime`,
  `Papers.arxiv_2504_02743.CompetitiveHypothesisSpace.observedStoppingTime`,
  `Papers.arxiv_2504_02743.CompetitiveHypothesisSpace.observedStoppingTime_eq_systemStoppingTime`,
  `Papers.arxiv_2504_02743.CompetitiveHypothesisSpace.systemStoppingTime_ae_ne_top`
- `Papers.arxiv_2504_02743.stoppingAgentDecision`,
  `Papers.arxiv_2504_02743.alternateAgentDecision`,
  `Papers.arxiv_2504_02743.proposition3_stopping_agent_optimality`,
  `Papers.arxiv_2504_02743.proposition3_alternate_agent_optimality`,
  `Papers.arxiv_2504_02743.proposition3_continuation_invariant`,
  `Papers.arxiv_2504_02743.proposition3_problem4_min_stoppingTime`
- `Papers.arxiv_2504_02743.fusedBelief_entropy_concave`,
  `Papers.arxiv_2504_02743.fusedBelief_entropy_min_extremal`

## Source correspondence

Corresponds to `main-cdc2025.tex`, Section II-C (Problem (8),
lines 287--298) and Section III-B (`Optimal Belief Fusion and Stopping Time`,
Lemma 1 and Proposition 2, lines 395--466).
-/

@[expose] public section

namespace Papers.arxiv_2504_02743

open Filter Finset Function InformationTheory MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

/-! ### Asymptotic individual accuracy (Lemma 1 / `\label{Proposition 1}`) and stopping times -/

section StoppingSynchronization

private lemma hittingAfter_min_Iic {Ω : Type*} (f g : ℕ → Ω → ℝ) (β : ℝ) (n : ℕ) (ω : Ω) :
    hittingAfter (fun k ω' ↦ min (f k ω') (g k ω')) (Set.Iic β) n ω =
      min (hittingAfter f (Set.Iic β) n ω) (hittingAfter g (Set.Iic β) n ω) := by
  refine le_antisymm ?_ ?_
  · refine le_min ?_ ?_
    · rcases eq_or_ne (hittingAfter f (Set.Iic β) n ω) ⊤ with htop | hne
      · rw [htop]; exact le_top
      · have hmem := hittingAfter_mem_set_of_ne_top hne
        have hle := le_hittingAfter (u := f) (s := Set.Iic β) (n := n) ω
        lift hittingAfter f (Set.Iic β) n ω to ℕ using hne with k hk
        exact hittingAfter_le_of_mem (by exact_mod_cast hle)
          (min_le_of_left_le (Set.mem_Iic.mp hmem))
    · rcases eq_or_ne (hittingAfter g (Set.Iic β) n ω) ⊤ with htop | hne
      · rw [htop]; exact le_top
      · have hmem := hittingAfter_mem_set_of_ne_top hne
        have hle := le_hittingAfter (u := g) (s := Set.Iic β) (n := n) ω
        lift hittingAfter g (Set.Iic β) n ω to ℕ using hne with k hk
        exact hittingAfter_le_of_mem (by exact_mod_cast hle)
          (min_le_of_right_le (Set.mem_Iic.mp hmem))
  · rcases eq_or_ne
        (hittingAfter (fun k ω' ↦ min (f k ω') (g k ω')) (Set.Iic β) n ω) ⊤ with htop | hne
    · rw [htop]; exact le_top
    · have hmem := hittingAfter_mem_set_of_ne_top hne
      have hle := le_hittingAfter
        (u := fun k ω' ↦ min (f k ω') (g k ω')) (s := Set.Iic β) (n := n) ω
      lift hittingAfter (fun k ω' ↦ min (f k ω') (g k ω')) (Set.Iic β) n ω to ℕ using hne
        with k hk
      rcases min_le_iff.mp (Set.mem_Iic.mp hmem) with hf | hg
      · exact min_le_of_left_le (hittingAfter_le_of_mem (by exact_mod_cast hle) hf)
      · exact min_le_of_right_le (hittingAfter_le_of_mem (by exact_mod_cast hle) hg)

namespace CompetitiveHypothesisSpace

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {S_A S_B : Type*}
  [MeasurableSpace S_A] [MeasurableSpace S_B]
  (H : CompetitiveHypothesisSpace Ω S_A S_B)

/-- **Lemma 1 (`\label{Proposition 1}`, lines 401--407)**: under asymptotic identifiability of
agent $i$'s filtration, for every $\beta > 0$ and $\mathbb{P}$-almost every $\omega \in \Omega$,
there exists $N^i_\beta(\omega) \in \mathbb{N}$ such that either $\pi^i_n(\theta^0)(\omega) < \beta$
or $\pi^i_n(\theta^1)(\omega) < \beta$ for all $n > N^i_\beta(\omega)$. -/
theorem lemma1_asymptotic_accuracy (i : Agent)
    (hId : IsAsymptoticallyIdentifiable H.P (H.filtration i) H.event1)
    {β : ℝ} (hβ : 0 < β) :
    ∀ᵐ ω ∂H.P, ∃ N : ℕ, ∀ n > N,
      (H.localBelief i n ω).prob State.theta0 < β ∨
        (H.localBelief i n ω).prob State.theta1 < β := by
  have hev := hId.eventually_posteriorProb_lt_or H.measurableSet_event1 hβ
  have h1 : ∀ᵐ ω ∂H.P, ∀ n : ℕ,
      (H.localBelief i n ω).prob State.theta1 = H.posterior1 i n ω :=
    ae_all_iff.mpr fun n ↦ (H.localBelief_ae_eq i n).1
  have h0 : ∀ᵐ ω ∂H.P, ∀ n : ℕ,
      (H.localBelief i n ω).prob State.theta0 = H.posterior0 i n ω :=
    ae_all_iff.mpr fun n ↦ (H.localBelief_ae_eq i n).2
  have hc : ∀ᵐ ω ∂H.P, ∀ n : ℕ,
      H.posterior0 i n ω = 1 - H.posterior1 i n ω :=
    ae_all_iff.mpr fun n ↦ H.posterior0_ae_eq_one_sub_posterior1 i n
  filter_upwards [hev, h1, h0, hc] with ω ⟨N, hN⟩ hb1 hb0 hcomp
  refine ⟨N, fun n hn ↦ ?_⟩
  rcases hN n hn with hlt1 | hlt0
  · refine Or.inr ?_
    rw [hb1 n]
    exact hlt1
  · refine Or.inl ?_
    rw [hb0 n, hcomp n]
    exact hlt0

/-- Individual threshold stopping time $\tau^i(\omega)$ of agent $i \in \{\mathsf{A}, \mathsf{B}\}$:
first iteration $n \ge 1$ at which $\min(\pi^i_n(\theta^0)(\omega), \pi^i_n(\theta^1)(\omega)) \le
\beta$. -/
noncomputable def agentStoppingTime (i : Agent) (β : ℝ) (ω : Ω) : WithTop ℕ :=
  bayesThresholdTime (fun n ω' ↦ (H.localBelief i n ω').prob State.theta1) β ω

theorem agentStoppingTime_def (i : Agent) (β : ℝ) (ω : Ω) :
    H.agentStoppingTime i β ω =
      bayesThresholdTime (fun n ω' ↦ (H.localBelief i n ω').prob State.theta1) β ω :=
  rfl

theorem isStoppingTime_agentStoppingTime (i : Agent) (β : ℝ) :
    IsStoppingTime (H.filtration i) (H.agentStoppingTime i β) :=
  isStoppingTime_bayesThresholdTime
    (fun n ↦ H.stronglyMeasurable_localBelief_prob i n State.theta1) β

theorem one_le_agentStoppingTime (i : Agent) (β : ℝ) (ω : Ω) :
    (1 : WithTop ℕ) ≤ H.agentStoppingTime i β ω :=
  one_le_bayesThresholdTime _ β ω

theorem lt_of_lt_agentStoppingTime (i : Agent) {β : ℝ} {k : ℕ} {ω : Ω} (hk1 : 1 ≤ k)
    (hk : (k : WithTop ℕ) < H.agentStoppingTime i β ω) :
    β < (H.localBelief i k ω).prob State.theta0 ∧
      β < (H.localBelief i k ω).prob State.theta1 := by
  obtain ⟨h1, h0⟩ := lt_of_lt_bayesThresholdTime hk1 hk
  have hcomp : 1 - (H.localBelief i k ω).prob State.theta1 =
      (H.localBelief i k ω).prob State.theta0 := by
    simp only [BinaryBelief.prob_theta0, BinaryBelief.prob_theta1]
  exact ⟨hcomp ▸ h0, h1⟩

theorem stoppedValue_agentStoppingTime_le (i : Agent) {β : ℝ} {ω : Ω}
    (hfin : H.agentStoppingTime i β ω ≠ ⊤) :
    (H.localBelief i (H.agentStoppingTime i β ω).untopA ω).minProb ≤ β := by
  have hstop := stoppedValue_bayesThresholdTime_le hfin
  change min ((H.localBelief i (H.agentStoppingTime i β ω).untopA ω).prob State.theta1)
    (1 - (H.localBelief i (H.agentStoppingTime i β ω).untopA ω).prob State.theta1) ≤ β at hstop
  have hcomp : 1 - (H.localBelief i (H.agentStoppingTime i β ω).untopA ω).prob State.theta1 =
      (H.localBelief i (H.agentStoppingTime i β ω).untopA ω).prob State.theta0 := by
    simp only [BinaryBelief.prob_theta0, BinaryBelief.prob_theta1]
  rw [BinaryBelief.minProb_def, min_comm, ← hcomp]
  exact hstop

/-- For any $\beta > 0$, under asymptotic identifiability of agent $i$'s filtration,
$\tau^i(\omega) < \infty$ for $\mathbb{P}$-almost every $\omega \in \Omega$. -/
theorem agentStoppingTime_ae_ne_top (i : Agent)
    (hId : IsAsymptoticallyIdentifiable H.P (H.filtration i) H.event1)
    {β : ℝ} (hβ : 0 < β) :
    ∀ᵐ ω ∂H.P, H.agentStoppingTime i β ω ≠ ⊤ := by
  filter_upwards [H.lemma1_asymptotic_accuracy i hId hβ] with ω ⟨N, hN⟩
  rw [agentStoppingTime_def, bayesThresholdTime_def, ne_eq, hittingAfter_eq_top_iff]
  push Not
  refine ⟨max N 1 + 1, by omega, ?_⟩
  rcases hN (max N 1 + 1) (by omega) with h0 | h1
  · have h0' : 1 - (H.localBelief i (max N 1 + 1) ω).prob State.theta1 < β := by
      simpa only [BinaryBelief.prob_theta0, BinaryBelief.prob_theta1] using h0
    exact (min_le_right _ _).trans h0'.le
  · exact (min_le_left _ _).trans h1.le

/-- Synchronized competitive system stopping time $\tau(\omega) = \min(\tau^{\mathsf{A}}(\omega),
\tau^{\mathsf{B}}(\omega))$ (`\label{Proposition 3}`). -/
noncomputable def systemStoppingTime (β : ℝ) (ω : Ω) : WithTop ℕ :=
  min (H.agentStoppingTime Agent.A β ω) (H.agentStoppingTime Agent.B β ω)

theorem systemStoppingTime_def (β : ℝ) (ω : Ω) :
    H.systemStoppingTime β ω =
      min (H.agentStoppingTime Agent.A β ω) (H.agentStoppingTime Agent.B β ω) :=
  rfl

theorem one_le_systemStoppingTime (β : ℝ) (ω : Ω) :
    (1 : WithTop ℕ) ≤ H.systemStoppingTime β ω :=
  le_min (H.one_le_agentStoppingTime Agent.A β ω) (H.one_le_agentStoppingTime Agent.B β ω)

theorem lt_of_lt_systemStoppingTime {β : ℝ} {k : ℕ} {ω : Ω} (hk1 : 1 ≤ k)
    (hk : (k : WithTop ℕ) < H.systemStoppingTime β ω) (i : Agent) :
    β < (H.localBelief i k ω).prob State.theta0 ∧
      β < (H.localBelief i k ω).prob State.theta1 := by
  rw [systemStoppingTime_def, lt_min_iff] at hk
  cases i
  · exact H.lt_of_lt_agentStoppingTime Agent.A hk1 hk.1
  · exact H.lt_of_lt_agentStoppingTime Agent.B hk1 hk.2

theorem systemStoppingTime_ae_ne_top (i : Agent)
    (hId : IsAsymptoticallyIdentifiable H.P (H.filtration i) H.event1)
    {β : ℝ} (hβ : 0 < β) :
    ∀ᵐ ω ∂H.P, H.systemStoppingTime β ω ≠ ⊤ := by
  filter_upwards [H.agentStoppingTime_ae_ne_top i hId hβ] with ω hω
  rw [systemStoppingTime_def]
  cases i
  · exact ne_top_of_le_ne_top hω (min_le_left _ _)
  · exact ne_top_of_le_ne_top hω (min_le_right _ _)

/-- Agent $i$'s observable stopping time $\tau^i_{\mathrm{obs}}(\omega)$ based on its own local
belief $\pi^i_n$ and the potentially corrupted belief signal $\tilde{\pi}^{\sim i}_n =
\mathrm{signaledBelief}(\pi^{\sim i}_n, Z^{\sim i}_n)$ received from $\sim i$
(lines 439--445). -/
noncomputable def observedStoppingTime (i : Agent) (β : ℝ) (ω : Ω) : WithTop ℕ :=
  hittingAfter
    (fun n ω' ↦ min ((H.localBelief i n ω').minProb)
      ((signaledBelief (H.localBelief i.other n ω') (H.coin i.other n ω')).minProb))
    (Set.Iic β) 1 ω

theorem observedStoppingTime_def (i : Agent) (β : ℝ) (ω : Ω) :
    H.observedStoppingTime i β ω =
      hittingAfter
        (fun n ω' ↦ min ((H.localBelief i n ω').minProb)
          ((signaledBelief (H.localBelief i.other n ω') (H.coin i.other n ω')).minProb))
        (Set.Iic β) 1 ω :=
  rfl

/-- **Proposition 2 stopping-time synchronization (source label `Proposition 3`, line 417)**:
because `signaledBelief` preserves `minProb` regardless of whether agent $\sim i$ transmits its
true or inverted belief, every agent detects counterpart stopping immediately and both agents stop
at the exact same iteration $\tau^{\mathsf{A}}_{\mathrm{obs}}(\omega) = \tau(\omega) =
\tau^{\mathsf{B}}_{\mathrm{obs}}(\omega)$ on every sample path $\omega \in \Omega$. -/
theorem observedStoppingTime_eq_systemStoppingTime (i : Agent) (β : ℝ) (ω : Ω) :
    H.observedStoppingTime i β ω = H.systemStoppingTime β ω := by
  have hfn : ∀ j : Agent,
      hittingAfter (fun n ω' ↦ (H.localBelief j n ω').minProb) (Set.Iic β) 1 ω =
        H.agentStoppingTime j β ω := fun j ↦ by
    rw [agentStoppingTime_def, bayesThresholdTime_def]
    congr 1
    ext n ω'
    rw [BinaryBelief.minProb_def, min_comm, BinaryBelief.prob_theta0, BinaryBelief.prob_theta1]
  have hobs :
      H.observedStoppingTime i β ω =
        min (H.agentStoppingTime i β ω) (H.agentStoppingTime i.other β ω) := by
    rw [observedStoppingTime_def]
    have hmin_eq :
        (fun n ω' ↦ min ((H.localBelief i n ω').minProb)
          ((signaledBelief (H.localBelief i.other n ω') (H.coin i.other n ω')).minProb)) =
        fun n ω' ↦ min ((H.localBelief i n ω').minProb)
          ((H.localBelief i.other n ω').minProb) := by
      ext n ω'
      rw [minProb_signaledBelief]
    rw [hmin_eq, hittingAfter_min_Iic, hfn i, hfn i.other]
  rw [hobs, systemStoppingTime_def]
  cases i
  · rfl
  · exact min_comm _ _

theorem observedStoppingTime_A_eq_B (β : ℝ) (ω : Ω) :
    H.observedStoppingTime Agent.A β ω = H.observedStoppingTime Agent.B β ω := by
  rw [H.observedStoppingTime_eq_systemStoppingTime Agent.A,
    H.observedStoppingTime_eq_systemStoppingTime Agent.B]

end CompetitiveHypothesisSpace

end StoppingSynchronization

/-! ### Optimality of local belief reliance (`w = 1`) and terminal policies (`Proposition 3`) -/

section FusionAndThresholdOptimality

/-- Terminal threshold decision policy of the stopping-initiating agent
(`\eqref{Eq: Decision Policy Stopping Agent}`, lines 420--425). -/
noncomputable def stoppingAgentDecision (β : ℝ) (π : BinaryBelief) : Decision :=
  decisionPolicy β β π

theorem stoppingAgentDecision_def (β : ℝ) (π : BinaryBelief) :
    stoppingAgentDecision β π = decisionPolicy β β π :=
  rfl

/-- Terminal MAP decision policy of the alternate agent
(`\eqref{Eq: Decision Policy Alternate Agent}`, lines 429--433). -/
noncomputable def alternateAgentDecision (π : BinaryBelief) : Decision :=
  mapDecisionPolicy π

theorem alternateAgentDecision_def (π : BinaryBelief) :
    alternateAgentDecision π = mapDecisionPolicy π :=
  rfl

/-- Whenever $\beta < 1/2$ and $\pi.\mathrm{minProb} \le \beta$, the stopping-agent threshold
policy `stoppingAgentDecision β π` agrees with the MAP policy `alternateAgentDecision π`. -/
theorem stoppingAgentDecision_eq_alternateAgentDecision {β : ℝ} (hβ_half : β < 1 / 2)
    {π : BinaryBelief} (hmin : π.minProb ≤ β) :
    stoppingAgentDecision β π = alternateAgentDecision π := by
  rw [stoppingAgentDecision_def, alternateAgentDecision_def, decisionPolicy_def]
  have hsum := π.prob_theta0_add_prob_theta1
  rw [BinaryBelief.minProb_def, min_le_iff] at hmin
  split_ifs with h0 h1
  · exact ((mapDecisionPolicy_eq_stop_theta1_iff π).mpr (by linarith)).symm
  · exact ((mapDecisionPolicy_eq_stop_theta0_iff π).mpr (by linarith)).symm
  · exfalso
    rcases hmin with h | h <;> contradiction

/-- **Proposition 2 stopping-agent optimality (source label `Proposition 3`, Problem (8),
Eq. (10))**:
1. Whenever an agent's local belief achieves the confidence threshold `πOwn.minProb ≤ β`
   ($0 \le \beta$), choosing $w^i_n = 1$ and $T^i_{\theta^0} = T^i_{\theta^1} = \beta$
   (`stoppingAgentDecision β πOwn`) stops (`≠ Decision.continue`) and satisfies the worst-case
   error constraint `≤ β` uniformly over all counterpart beliefs `πOther` and truthfulness
   parameters $\alpha^{\sim i} \in [0, 1]$.
2. Conversely, when $\beta < 1/2$, no fusion weight $w \in [0, 1]$ and thresholds $(T_0, T_1)$
   can stop while satisfying the worst-case error constraint against $\alpha^{\sim i} = 1/2$
   unless `πOwn.minProb ≤ β` (so $w^i_n = 1, T^i_{\theta^0} = T^i_{\theta^1} = \beta$ achieves
   the earliest feasible stopping time in `\eqref{Problem 4}`). -/
theorem proposition3_stopping_agent_optimality {β : ℝ} (hβ0 : 0 ≤ β)
    (πOwn : BinaryBelief) :
    (πOwn.minProb ≤ β →
      stoppingAgentDecision β πOwn ≠ Decision.continue ∧
      ∀ (πOther : BinaryBelief) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1),
        let πbar := fusedBelief 1 zero_le_one le_rfl πOwn
          (inducedSignaledBelief α hα0 hα1 πOther)
        fusedErrorProb (stoppingAgentDecision β πOwn) πbar ≤ β) ∧
    (β < 1 / 2 →
      ∀ (w T₀ T₁ : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1),
        let πbarWorst := fusedBelief w hw0 hw1 πOwn
          (inducedSignaledBelief (1 / 2) (by norm_num) (by norm_num) BinaryBelief.uniform)
        decisionPolicy T₀ T₁ πbarWorst ≠ Decision.continue →
        fusedErrorProb (decisionPolicy T₀ T₁ πbarWorst) πbarWorst ≤ β →
        πOwn.minProb ≤ β) := by
  refine ⟨fun hmin ↦ ⟨?_, ?_⟩, fun hβ_half w T₀ T₁ hw0 hw1 hstop herr ↦ ?_⟩
  · rw [ne_eq, stoppingAgentDecision_def, decisionPolicy_eq_continue_iff, not_and_or, not_lt,
      not_lt]
    rw [BinaryBelief.minProb_def, min_le_iff] at hmin
    exact hmin
  · intro πOther α hα0 hα1 πbar
    have hpi : πbar = πOwn := fusedBelief_one zero_le_one le_rfl πOwn _
    rw [hpi, stoppingAgentDecision_def]
    exact fusedErrorProb_decisionPolicy_le le_rfl le_rfl hβ0 πOwn
  · by_contra! hgt
    rw [BinaryBelief.minProb_def, lt_min_iff] at hgt
    rcases hgt with ⟨hgt0, hgt1⟩
    set πbarWorst := fusedBelief w hw0 hw1 πOwn
      (inducedSignaledBelief (1 / 2) (by norm_num) (by norm_num) BinaryBelief.uniform)
    have hw1' : 0 ≤ 1 - w := sub_nonneg.mpr hw1
    have h0_gt : β < πbarWorst.prob State.theta0 := by
      rw [fusedBelief_prob, inducedSignaledBelief_half, BinaryBelief.uniform_prob]
      rcases eq_or_lt_of_le hw0 with rfl | hw_pos
      · linarith
      · nlinarith
    have h1_gt : β < πbarWorst.prob State.theta1 := by
      rw [fusedBelief_prob, inducedSignaledBelief_half, BinaryBelief.uniform_prob]
      rcases eq_or_lt_of_le hw0 with rfl | hw_pos
      · linarith
      · nlinarith
    change decisionPolicy T₀ T₁ πbarWorst ≠ Decision.continue at hstop
    change fusedErrorProb (decisionPolicy T₀ T₁ πbarWorst) πbarWorst ≤ β at herr
    rw [decisionPolicy_def] at hstop herr
    split_ifs at hstop herr
    · rw [fusedErrorProb_stop_theta1] at herr
      linarith
    · rw [fusedErrorProb_stop_theta0] at herr
      linarith
    · exact hstop rfl

private lemma hittingAfter_le_of_mem_imp {Ω : Type*} {α β : Type*}
    (u : ℕ → Ω → α) (s : Set α) (v : ℕ → Ω → β) (t : Set β) (n : ℕ) (ω : Ω)
    (himp : ∀ k, n ≤ k → v k ω ∈ t → u k ω ∈ s) :
    hittingAfter u s n ω ≤ hittingAfter v t n ω := by
  rcases eq_or_ne (hittingAfter v t n ω) ⊤ with htop | hne
  · rw [htop]; exact le_top
  · have hmem := hittingAfter_mem_set_of_ne_top hne
    have hle := le_hittingAfter (u := v) (s := t) (n := n) ω
    lift hittingAfter v t n ω to ℕ using hne with m hm
    have hm_le : n ≤ m := WithTop.coe_le_coe.mp hle
    exact hittingAfter_le_of_mem hm_le (himp m hm_le hmem)

private lemma hittingAfter_eq_of_mem_iff {Ω : Type*} {α β : Type*}
    (u : ℕ → Ω → α) (s : Set α) (v : ℕ → Ω → β) (t : Set β) (n : ℕ) (ω : Ω)
    (hiff : ∀ k, n ≤ k → (u k ω ∈ s ↔ v k ω ∈ t)) :
    hittingAfter u s n ω = hittingAfter v t n ω :=
  le_antisymm
    (hittingAfter_le_of_mem_imp u s v t n ω fun k hk h ↦ (hiff k hk).mpr h)
    (hittingAfter_le_of_mem_imp v t u s n ω fun k hk h ↦ (hiff k hk).mp h)

/-- **Trajectory-level Problem 4 stopping-time optimality (`\eqref{Problem 4}`, lines 288--298 and
418--426)**: for any confidence level $0 \le \beta < 1/2$, any weight sequence
$w : \mathbb{N} \to [0, 1]$ (`hw0`, `hw1`), and any thresholds $(T_0, T_1)$ whose worst-case error
against $\alpha^{\sim i} = 1/2$ is at most $\beta$ whenever stopping occurs, the resulting
individual stopping time is pathwise at least `H.agentStoppingTime i β ω`, and the constant choice
$w_n = 1$, $T_0 = T_1 = \beta$ achieves exact equality `H.agentStoppingTime i β ω` while satisfying
the error constraint uniformly over all $\pi^{\sim i}_n \in \Delta(\Theta)$ and
$\alpha^{\sim i} \in [0, 1]$. -/
theorem proposition3_problem4_min_stoppingTime {Ω : Type*} [MeasurableSpace Ω]
    {S_A S_B : Type*} [MeasurableSpace S_A] [MeasurableSpace S_B]
    (H : CompetitiveHypothesisSpace Ω S_A S_B) (i : Agent)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ_half : β < 1 / 2) :
    (∀ (w : ℕ → ℝ) (hw0 : ∀ n, 0 ≤ w n) (hw1 : ∀ n, w n ≤ 1) (T₀ T₁ : ℝ),
      (∀ n (π : BinaryBelief),
        let πbarWorst := fusedBelief (w n) (hw0 n) (hw1 n) π
          (inducedSignaledBelief (1 / 2) (by norm_num) (by norm_num) BinaryBelief.uniform)
        decisionPolicy T₀ T₁ πbarWorst ≠ Decision.continue →
        fusedErrorProb (decisionPolicy T₀ T₁ πbarWorst) πbarWorst ≤ β) →
      ∀ ω : Ω,
        H.agentStoppingTime i β ω ≤
          hittingAfter (fun n ω' ↦
            if decisionPolicy T₀ T₁ (fusedBelief (w n) (hw0 n) (hw1 n)
                (H.localBelief i n ω')
                (inducedSignaledBelief (1 / 2) (by norm_num) (by norm_num)
                  BinaryBelief.uniform)) = Decision.continue
            then (1 : ℝ) else 0) (Set.Iic (0 : ℝ)) 1 ω) ∧
    (∀ ω : Ω,
      hittingAfter (fun n ω' ↦
        if decisionPolicy β β (fusedBelief 1 zero_le_one le_rfl
            (H.localBelief i n ω')
            (inducedSignaledBelief (1 / 2) (by norm_num) (by norm_num)
              BinaryBelief.uniform)) = Decision.continue
        then (1 : ℝ) else 0) (Set.Iic (0 : ℝ)) 1 ω = H.agentStoppingTime i β ω) := by
  refine ⟨fun w hw0 hw1 T₀ T₁ hfeas ω ↦ ?_, fun ω ↦ ?_⟩
  · set τPol := hittingAfter (fun n ω' ↦
      if decisionPolicy T₀ T₁ (fusedBelief (w n) (hw0 n) (hw1 n)
          (H.localBelief i n ω')
          (inducedSignaledBelief (1 / 2) (by norm_num) (by norm_num)
            BinaryBelief.uniform)) = Decision.continue
      then (1 : ℝ) else 0) (Set.Iic (0 : ℝ)) 1 ω
    rcases eq_or_ne τPol ⊤ with htop | hne
    · rw [htop]; exact le_top
    · have hmem := hittingAfter_mem_set_of_ne_top hne
      have h1le := le_hittingAfter (u := fun n ω' ↦
        if decisionPolicy T₀ T₁ (fusedBelief (w n) (hw0 n) (hw1 n)
            (H.localBelief i n ω')
            (inducedSignaledBelief (1 / 2) (by norm_num) (by norm_num)
              BinaryBelief.uniform)) = Decision.continue
        then (1 : ℝ) else 0) (s := Set.Iic (0 : ℝ)) (n := 1) ω
      change (1 : WithTop ℕ) ≤ τPol at h1le
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
      have hm1 : 1 ≤ m := WithTop.coe_le_coe.mp (hm ▸ h1le)
      have huntop : τPol.untopA = m := by rw [← hm]; rfl
      have hnot_cont : decisionPolicy T₀ T₁ (fusedBelief (w m) (hw0 m) (hw1 m)
          (H.localBelief i m ω)
          (inducedSignaledBelief (1 / 2) (by norm_num) (by norm_num)
            BinaryBelief.uniform)) ≠ Decision.continue := by
        intro hcont
        change (if decisionPolicy T₀ T₁ (fusedBelief (w τPol.untopA) (hw0 τPol.untopA)
            (hw1 τPol.untopA) (H.localBelief i τPol.untopA ω)
            (inducedSignaledBelief (1 / 2) (by norm_num) (by norm_num)
              BinaryBelief.uniform)) = Decision.continue
          then (1 : ℝ) else 0) ∈ Set.Iic (0 : ℝ) at hmem
        rw [huntop, hcont, Set.mem_Iic] at hmem
        norm_num at hmem
      have hmin : (H.localBelief i m ω).minProb ≤ β :=
        (proposition3_stopping_agent_optimality hβ0 (H.localBelief i m ω)).2
          hβ_half (w m) T₀ T₁ (hw0 m) (hw1 m) hnot_cont
          (hfeas m (H.localBelief i m ω) hnot_cont)
      rw [CompetitiveHypothesisSpace.agentStoppingTime_def, bayesThresholdTime_def, ← hm]
      refine hittingAfter_le_of_mem hm1 ?_
      rw [Set.mem_Iic, min_le_iff]
      rw [BinaryBelief.minProb_def, min_le_iff, BinaryBelief.prob_theta0,
        BinaryBelief.prob_theta1] at hmin
      exact hmin.symm
  · rw [CompetitiveHypothesisSpace.agentStoppingTime_def, bayesThresholdTime_def]
    refine hittingAfter_eq_of_mem_iff _ (Set.Iic (0 : ℝ)) _ (Set.Iic β) 1 ω fun n _ ↦ ?_
    simp only [fusedBelief_one, Set.mem_Iic]
    split_ifs with hcont
    · rw [decisionPolicy_eq_continue_iff, BinaryBelief.prob_theta0,
        BinaryBelief.prob_theta1] at hcont
      have hnot : ¬ min ((H.localBelief i n ω).prob State.theta1)
          (1 - (H.localBelief i n ω).prob State.theta1) ≤ β := by
        rw [not_le, lt_min_iff, BinaryBelief.prob_theta1]
        exact ⟨hcont.2, hcont.1⟩
      exact ⟨fun h ↦ absurd h (by norm_num), fun h ↦ absurd h hnot⟩
    · rw [decisionPolicy_eq_continue_iff, not_and_or, not_lt, not_lt,
        BinaryBelief.prob_theta0, BinaryBelief.prob_theta1] at hcont
      have hle : min ((H.localBelief i n ω).prob State.theta1)
          (1 - (H.localBelief i n ω).prob State.theta1) ≤ β := by
        rw [min_le_iff, BinaryBelief.prob_theta1]
        exact hcont.symm
      exact ⟨fun _ ↦ hle, fun _ ↦ le_rfl⟩

/-- **Proposition 2 alternate-agent optimality (source label `Proposition 3`,
Eq. (11))**: at the synchronized stopping time $\tau$, for any
local belief `πAlt` of the alternate agent $\sim i$, choosing $w^{\sim i}_\tau = 1$ and the MAP
policy `alternateAgentDecision πAlt` always stops and achieves the exact minimax-optimal
conditional error probability against worst-case signaling $\alpha^i = 1/2$ across all fusion
weights $w \in [0, 1]$ and all stopping decisions $s \in \Theta$ (with strict inequality whenever
$w < 1$ and `πAlt ≠ BinaryBelief.uniform`, or when $s$ disagrees with `alternateAgentDecision`). -/
theorem proposition3_alternate_agent_optimality (πAlt : BinaryBelief) :
    alternateAgentDecision πAlt ≠ Decision.continue ∧
    (∀ (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (πOther : BinaryBelief) (s : State),
      let πbar := fusedBelief w hw0 hw1 πAlt
        (inducedSignaledBelief (1 / 2) (by norm_num) (by norm_num) πOther)
      fusedErrorProb (alternateAgentDecision πAlt) πAlt ≤
        fusedErrorProb (Decision.stop s) πbar ∧
      (w < 1 → πAlt ≠ BinaryBelief.uniform →
        fusedErrorProb (alternateAgentDecision πAlt) πAlt <
          fusedErrorProb (Decision.stop s) πbar)) := by
  refine ⟨mapDecisionPolicy_ne_continue πAlt, fun w hw0 hw1 πOther s ↦ ?_⟩
  dsimp only
  rw [inducedSignaledBelief_half, alternateAgentDecision_def,
    fusedErrorProb_mapDecisionPolicy_eq_minProb]
  have hmin_le : πAlt.minProb ≤ πAlt.prob s.other := by
    rw [BinaryBelief.minProb_def]
    cases s
    · exact min_le_right _ _
    · exact min_le_left _ _
  have herr_eq : fusedErrorProb (Decision.stop s)
      (fusedBelief w hw0 hw1 πAlt BinaryBelief.uniform) =
      w * πAlt.prob s.other + (1 - w) * (1 / 2) := by
    cases s
    · rw [fusedErrorProb_stop_theta0, fusedBelief_prob, BinaryBelief.uniform_prob]
      rfl
    · rw [fusedErrorProb_stop_theta1, fusedBelief_prob, BinaryBelief.uniform_prob]
      rfl
  rw [herr_eq]
  have hle_half : πAlt.minProb ≤ 1 / 2 := πAlt.minProb_le_half
  refine ⟨by nlinarith, fun hw_lt hne ↦ ?_⟩
  have hlt_half : πAlt.minProb < 1 / 2 := by
    refine lt_of_le_of_ne hle_half fun heq ↦ hne ?_
    rw [BinaryBelief.minProb_def] at heq
    have h0 : 1 / 2 ≤ πAlt.prob State.theta0 := heq ▸ min_le_left _ _
    have h1 : 1 / 2 ≤ πAlt.prob State.theta1 := heq ▸ min_le_right _ _
    simp only [BinaryBelief.prob_theta0, BinaryBelief.prob_theta1] at h0 h1
    ext
    rw [BinaryBelief.uniform_prob1]
    linarith
  nlinarith

/-- **Proposition 2 continuation invariance (source label `Proposition 3`, line 444)**:
for every iteration $1 \le n < \tau(\omega)$ prior to the synchronized stopping time, neither agent
has reached the confidence threshold $\beta$, and setting $w^i_n = 1$ keeps the modified belief
$\bar{\pi}^i_n$ identical to the local Bayesian posterior $\pi^i_n$. -/
theorem proposition3_continuation_invariant {Ω : Type*} [MeasurableSpace Ω]
    {S_A S_B : Type*} [MeasurableSpace S_A] [MeasurableSpace S_B]
    (H : CompetitiveHypothesisSpace Ω S_A S_B) {β : ℝ} {n : ℕ} {ω : Ω}
    (hn1 : 1 ≤ n) (hn : (n : WithTop ℕ) < H.systemStoppingTime β ω)
    (i : Agent) (πRecv : BinaryBelief) :
    β < (H.localBelief i n ω).prob State.theta0 ∧
    β < (H.localBelief i n ω).prob State.theta1 ∧
    fusedBelief 1 zero_le_one le_rfl (H.localBelief i n ω) πRecv = H.localBelief i n ω := by
  obtain ⟨h0, h1⟩ := H.lt_of_lt_systemStoppingTime hn1 hn i
  exact ⟨h0, h1, fusedBelief_one zero_le_one le_rfl _ _⟩

end FusionAndThresholdOptimality

/-! ### Entropy-based interpretation of belief fusion (`lines 454--465`) -/

section FusionEntropyInterpretation

/-- **Concavity of Shannon entropy under belief fusion** (lines 455--462):
for any fusion weight $w \in [0, 1]$ and beliefs $\pi_1, \pi_2 \in \Delta(\Theta)$,
$$w H(\pi_1) + (1 - w) H(\pi_2) \le H(\mathrm{fusedBelief}\, w\, \pi_1\, \pi_2)$$
in both nats and bits, with strict inequality for $w \in (0, 1)$ and $\pi_1 \ne \pi_2$. -/
theorem fusedBelief_entropy_concave (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (π₁ π₂ : BinaryBelief) :
    w * beliefEntropyNats π₁ + (1 - w) * beliefEntropyNats π₂ ≤
      beliefEntropyNats (fusedBelief w hw0 hw1 π₁ π₂) ∧
    w * beliefEntropyBits π₁ + (1 - w) * beliefEntropyBits π₂ ≤
      beliefEntropyBits (fusedBelief w hw0 hw1 π₁ π₂) ∧
    (0 < w → w < 1 → π₁ ≠ π₂ →
      w * beliefEntropyNats π₁ + (1 - w) * beliefEntropyNats π₂ <
        beliefEntropyNats (fusedBelief w hw0 hw1 π₁ π₂)) := by
  let a : ℝ≥0 := ⟨w, hw0⟩
  let b : ℝ≥0 := ⟨1 - w, sub_nonneg.mpr hw1⟩
  have hab : a + b = 1 := by
    ext
    change w + (1 - w) = 1
    ring
  have hmix : (fusedBelief w hw0 hw1 π₁ π₂).toPMF = π₁.toPMF.mix hab π₂.toPMF := by
    ext k
    have hne1 : (fusedBelief w hw0 hw1 π₁ π₂).toPMF k ≠ ∞ := PMF.apply_ne_top _ k
    have hne2 : (π₁.toPMF.mix hab π₂.toPMF) k ≠ ∞ := PMF.apply_ne_top _ k
    rw [← ENNReal.ofReal_toReal hne1, ← ENNReal.ofReal_toReal hne2]
    congr 1
    rw [BinaryBelief.toPMF_apply_toReal, fusedBelief_prob, PMF.mix_apply,
      ENNReal.toReal_add
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ k))
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ k)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
      BinaryBelief.toPMF_apply_toReal, BinaryBelief.toPMF_apply_toReal]
    rfl
  have hconc := add_mul_pmfShannonEntropyReal_le_mix hab π₁.toPMF π₂.toPMF
  rw [← hmix, ← beliefEntropyNats_def, ← beliefEntropyNats_def, ← beliefEntropyNats_def] at hconc
  change w * beliefEntropyNats π₁ + (1 - w) * beliefEntropyNats π₂ ≤
    beliefEntropyNats (fusedBelief w hw0 hw1 π₁ π₂) at hconc
  have hbits : w * beliefEntropyBits π₁ + (1 - w) * beliefEntropyBits π₂ ≤
      beliefEntropyBits (fusedBelief w hw0 hw1 π₁ π₂) := by
    have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [beliefEntropyBits_def, beliefEntropyBits_def, beliefEntropyBits_def]
    calc w * (beliefEntropyNats π₁ / Real.log 2) +
          (1 - w) * (beliefEntropyNats π₂ / Real.log 2)
        = (w * beliefEntropyNats π₁ + (1 - w) * beliefEntropyNats π₂) / Real.log 2 := by ring
      _ ≤ beliefEntropyNats (fusedBelief w hw0 hw1 π₁ π₂) / Real.log 2 :=
          div_le_div_of_nonneg_right hconc hlog_pos.le
  refine ⟨hconc, hbits, fun hw_pos hw_lt hne ↦ ?_⟩
  refine lt_of_le_of_ne hconc fun heq ↦ hne ?_
  have ha_pos : 0 < a := hw_pos
  have hb_pos : 0 < b := sub_pos.mpr hw_lt
  have heq_pmf : (a : ℝ) * pmfShannonEntropyReal π₁.toPMF +
      (b : ℝ) * pmfShannonEntropyReal π₂.toPMF =
      pmfShannonEntropyReal (π₁.toPMF.mix hab π₂.toPMF) := by
    rw [← hmix, ← beliefEntropyNats_def, ← beliefEntropyNats_def, ← beliefEntropyNats_def]
    exact heq
  have hpmf_eq := (add_mul_pmfShannonEntropyReal_eq_mix_iff ha_pos hb_pos hab
    π₁.toPMF π₂.toPMF).mp heq_pmf
  have h1 := congrArg (fun p : PMF State ↦ (p State.theta1).toReal) hpmf_eq
  rw [BinaryBelief.toPMF_apply_toReal, BinaryBelief.toPMF_apply_toReal,
    BinaryBelief.prob_theta1, BinaryBelief.prob_theta1] at h1
  ext
  exact h1

/-- **Extremal entropy minimization selects $w^i_n = 1$** (lines 463--464):
minimizing $H(\mathrm{fusedBelief}\, w\, \pi_1\, \pi_2)$ over $w \in [0, 1]$ always attains its
minimum at the endpoints $\{0, 1\}$ (`min (H π₁) (H π₂) ≤ H (fusedBelief w π₁ π₂)`), and against
worst-case counterpart signaling $\alpha^{\sim i} = 1/2$ (`BinaryBelief.uniform`, where
$H = \log 2$), choosing $w = 1$ achieves the unique global minimum of fused entropy whenever
$\pi_1 \ne [1/2, 1/2]^T$. -/
theorem fusedBelief_entropy_min_extremal (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (π₁ π₂ : BinaryBelief) :
    min (beliefEntropyNats π₁) (beliefEntropyNats π₂) ≤
      beliefEntropyNats (fusedBelief w hw0 hw1 π₁ π₂) ∧
    (beliefEntropyNats π₁ ≤ beliefEntropyNats (fusedBelief w hw0 hw1 π₁ BinaryBelief.uniform) ∧
      (w < 1 → π₁ ≠ BinaryBelief.uniform →
        beliefEntropyNats π₁ <
          beliefEntropyNats (fusedBelief w hw0 hw1 π₁ BinaryBelief.uniform))) := by
  obtain ⟨hconc, _, hstrict⟩ := fusedBelief_entropy_concave w hw0 hw1 π₁ π₂
  have hmin : min (beliefEntropyNats π₁) (beliefEntropyNats π₂) ≤
      beliefEntropyNats (fusedBelief w hw0 hw1 π₁ π₂) := by
    have h1 : w * min (beliefEntropyNats π₁) (beliefEntropyNats π₂) ≤ w * beliefEntropyNats π₁ :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) hw0
    have h2 : (1 - w) * min (beliefEntropyNats π₁) (beliefEntropyNats π₂) ≤
        (1 - w) * beliefEntropyNats π₂ :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr hw1)
    linarith
  refine ⟨hmin, ?_, ?_⟩
  · obtain ⟨hconc_u, _, _⟩ := fusedBelief_entropy_concave w hw0 hw1 π₁ BinaryBelief.uniform
    have hu_le : beliefEntropyNats π₁ ≤ beliefEntropyNats BinaryBelief.uniform := by
      rw [beliefEntropyNats_eq_binEntropy BinaryBelief.uniform, BinaryBelief.uniform_prob1,
        show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.binEntropy_two_inv]
      exact beliefEntropyNats_le_log_two π₁
    have h1 : (1 - w) * beliefEntropyNats π₁ ≤ (1 - w) * beliefEntropyNats BinaryBelief.uniform :=
      mul_le_mul_of_nonneg_left hu_le (sub_nonneg.mpr hw1)
    linarith
  · intro hw_lt hne
    have hlt_u : beliefEntropyNats π₁ < beliefEntropyNats BinaryBelief.uniform := by
      refine lt_of_le_of_ne ?_ fun heq ↦ hne ?_
      · rw [beliefEntropyNats_eq_binEntropy BinaryBelief.uniform, BinaryBelief.uniform_prob1,
          show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.binEntropy_two_inv]
        exact beliefEntropyNats_le_log_two π₁
      · rw [beliefEntropyNats_eq_binEntropy BinaryBelief.uniform, BinaryBelief.uniform_prob1,
          show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.binEntropy_two_inv] at heq
        exact (beliefEntropyNats_eq_log_two_iff π₁).mp heq
    rcases eq_or_lt_of_le hw0 with rfl | hw_pos
    · rw [fusedBelief_zero]
      exact hlt_u
    · obtain ⟨_, _, hstrict_u⟩ := fusedBelief_entropy_concave w hw0 hw1 π₁ BinaryBelief.uniform
      have hstr := hstrict_u hw_pos hw_lt hne
      have h1 : (1 - w) * beliefEntropyNats π₁ <
          (1 - w) * beliefEntropyNats BinaryBelief.uniform :=
        mul_lt_mul_of_pos_left hlt_u (sub_pos.mpr hw_lt)
      linarith

end FusionEntropyInterpretation

/-! ### Unconditional specialization on conditionally i.i.d. spaces -/

section CondIIDSpecialization

variable {S_A S_B : Type*} [Fintype S_A] [Fintype S_B]
  [MeasurableSpace S_A] [MeasurableSpace S_B]
  [MeasurableSingletonClass S_A] [MeasurableSingletonClass S_B]

/-- Unconditional verification of **Lemma 1 (`\label{Proposition 1}`)** on a canonical conditionally
i.i.d. experiment `spec.toSpace`. -/
theorem CondIIDHypothesisSpec.lemma1_asymptotic_accuracy
    (spec : CondIIDHypothesisSpec S_A S_B) (i : Agent) {β : ℝ} (hβ : 0 < β) :
    ∀ᵐ ω ∂spec.toSpace.P, ∃ N : ℕ, ∀ n > N,
      (spec.toSpace.localBelief i n ω).prob State.theta0 < β ∨
        (spec.toSpace.localBelief i n ω).prob State.theta1 < β :=
  spec.toSpace.lemma1_asymptotic_accuracy i (spec.isAsymptoticallyIdentifiable_toSpace i) hβ

/-- Unconditional **Proposition 2 stopping-time synchronization and almost-sure finiteness** on a
canonical conditionally i.i.d. experiment `spec.toSpace`: for every $\beta > 0$, $\mathbb{P}$-almost
every sample path terminates in finitely many iterations with
$\tau^{\mathsf{A}}_{\mathrm{obs}}(\omega) = \tau(\omega) = \tau^{\mathsf{B}}_{\mathrm{obs}}(\omega)
< \infty$. -/
theorem CondIIDHypothesisSpec.proposition3_ae_synchronized_finite
    (spec : CondIIDHypothesisSpec S_A S_B) {β : ℝ} (hβ : 0 < β) :
    ∀ᵐ ω ∂spec.toSpace.P,
      spec.toSpace.observedStoppingTime Agent.A β ω = spec.toSpace.systemStoppingTime β ω ∧
      spec.toSpace.observedStoppingTime Agent.B β ω = spec.toSpace.systemStoppingTime β ω ∧
      spec.toSpace.systemStoppingTime β ω ≠ ⊤ := by
  filter_upwards [spec.toSpace.systemStoppingTime_ae_ne_top Agent.A
    (spec.isAsymptoticallyIdentifiable_toSpace Agent.A) hβ] with ω hne
  exact ⟨spec.toSpace.observedStoppingTime_eq_systemStoppingTime Agent.A β ω,
    spec.toSpace.observedStoppingTime_eq_systemStoppingTime Agent.B β ω, hne⟩

end CondIIDSpecialization

end Papers.arxiv_2504_02743
