module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenye Li, Hongxu Chen, Jiacai Liu, Ke Wei,
   "Policy Mirror Descent with Temporal Difference Learning: Sample Complexity under Online Markov
   Data", arXiv:2512.24056 (v1), https://arxiv.org/abs/2512.24056v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2512_24056/README.md.
-/

public import Papers.arxiv_2512_24056.NoiseControl
public import Papers.arxiv_2512_24056.MirrorDecomposition

/-!
# Expected TD-PMD with Adaptive Step Sizes

Formalizes Section 3.2 of *Policy Mirror Descent with Temporal Difference Learning:
Sample Complexity under Online Markov Data* (`arXiv:2512.24056v1`):

- **Greedy policies & adaptive-step trace semantics**: `IsGreedyPolicy`, `greedyPolicy`,
  `expectedAdaptiveStateOfTrace`, `expectedAdaptiveTracePMF`.
- **Linear critic convergence**:
  `expected_linear_critic_convergence_step`, `expected_linear_critic_convergence`.
- **Linear actor convergence**:
  `expected_linear_actor_convergence_step`, `expected_linear_actor_convergence`.
- **Expected critic error bound**:
  `expectedAdaptiveXi`, `expVal_norm_optQ_sub_expectedAdaptiveQ_le`.
- **Adaptive-step-size convergence theorem**:
  `expected_td_pmd_adaptive_step_size`.

## Source correspondence

- `manuscript.tex`:
  - Lemma `\label{lem:Expected-TD-AC-PMD:linear-critic-convergence}`:
    `expected_linear_critic_convergence_step`, `expected_linear_critic_convergence`.
  - Lemma `\label{lem:Expected-TD-AC-PMD:linear-actor-convergence}`:
    `expected_linear_actor_convergence_step`, `expected_linear_actor_convergence`.
  - Eq. `\label{eq:Expected-TD-AC-PMD:adaptive-stepsize-critic-convergence}`:
    `expVal_norm_optQ_sub_expectedAdaptiveQ_le`.
  - Theorem `\label{thm:Expected-TD-AC-PMD:adaptive-step-size}`:
    `expected_td_pmd_adaptive_step_size`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_24056

open scoped BigOperators ENNReal Matrix NNReal Topology
open Finset ProbabilityTheory Set

section GreedyPolicies

variable {S A : Type*} [Fintype A] [Nonempty A]

/-- A policy $\tilde\pi$ is greedy with respect to $Q$ if
$\langle \tilde\pi(\cdot \mid s), Q(s, \cdot) \rangle = \max_{a \in \mathcal{A}} Q(s, a)$
for every state $s \in \mathcal{S}$. -/
def IsGreedyPolicy (Q : S × A → ℝ) (π : S → PMF A) : Prop :=
  ∀ s : S, ∑ a : A, (π s a).toReal * Q (s, a) =
    Finset.univ.sup' Finset.univ_nonempty (fun a : A ↦ Q (s, a))

lemma isGreedyPolicy_def (Q : S × A → ℝ) (π : S → PMF A) :
    IsGreedyPolicy Q π =
      (∀ s : S, ∑ a : A, (π s a).toReal * Q (s, a) =
        Finset.univ.sup' Finset.univ_nonempty (fun a : A ↦ Q (s, a))) := rfl

@[simp, grind =]
lemma isGreedyPolicy_iff (Q : S × A → ℝ) (π : S → PMF A) :
    IsGreedyPolicy Q π ↔
      ∀ s : S, ∑ a : A, (π s a).toReal * Q (s, a) =
        Finset.univ.sup' Finset.univ_nonempty (fun a : A ↦ Q (s, a)) := Iff.rfl

/-- Canonical deterministic greedy policy choosing an action maximizing $Q(s, \cdot)$ at each state
$s$. -/
noncomputable def greedyPolicy (Q : S × A → ℝ) : S → PMF A :=
  fun s ↦ PMF.pure (Classical.choose
    (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a : A ↦ Q (s, a))))

lemma isGreedyPolicy_greedyPolicy (Q : S × A → ℝ) :
    IsGreedyPolicy Q (greedyPolicy Q) := by
  classical
  intro s
  let a₀ := Classical.choose
    (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a : A ↦ Q (s, a)))
  have ha₀ : Finset.univ.sup' Finset.univ_nonempty (fun a : A ↦ Q (s, a)) = Q (s, a₀) :=
    (Classical.choose_spec
      (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a : A ↦ Q (s, a)))).2
  rw [ha₀, Finset.sum_eq_single a₀]
  · simp [greedyPolicy, a₀]
  · intro a _ hne
    dsimp only [greedyPolicy]
    rw [PMF.pure_apply]
    split_ifs with hc
    · exact absurd hc hne
    · rw [ENNReal.toReal_zero, zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ a₀) hmem

lemma bellmanQOp_eq_optBellmanQOp_of_isGreedyPolicy [Fintype S] (M : FiniteMDP S A)
    {Q : S × A → ℝ} {π : S → PMF A} (hπ : IsGreedyPolicy Q π) :
    bellmanQOp M π Q = optBellmanQOp M Q := by
  ext ⟨s, a⟩
  simp only [bellmanQOp_apply, optBellmanQOp_apply]
  congr 2
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [hπ s']

end GreedyPolicies

section ExpectedAdaptiveTraces

variable {S A : Type*} [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]

/-- Current state `(Q^k, \pi_k, s_0^k)` extracted from an `ExpectedTrace` under **Expected TD-PMD**
with trace-dependent (adaptive) policy step sizes `η : ∀ {k}, ExpectedTrace S A B k → ℝ`. -/
noncomputable def expectedAdaptiveStateOfTrace
    (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A) (s₀ : S)
    (α : ℕ → ℝ) (B : ℕ → ℕ) (η : ∀ {k : ℕ}, ExpectedTrace S A B k → ℝ)
    (c : ∀ k, Fin (B k) → ℝ) :
    ∀ {k : ℕ}, ExpectedTrace S A B k → (S × A → ℝ) × (S → PMF A) × S
  | 0, .init => (0, π₀, s₀)
  | k + 1, .step prev traj sEnd =>
    let st := expectedAdaptiveStateOfTrace M mir π₀ s₀ α B η c prev
    let π_next := policyMirrorStep mir (η prev) st.1 st.2.1
    let Q_next := expectedCriticStep M (α k) (c k) st.1 π_next traj
    (Q_next, π_next, sEnd)

/-- Critic estimate $Q^k$ at step $k$ of an adaptive-step **Expected TD-PMD** trace. -/
noncomputable def expectedAdaptiveQ
    (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A) (s₀ : S)
    (α : ℕ → ℝ) (B : ℕ → ℕ) (η : ∀ {k : ℕ}, ExpectedTrace S A B k → ℝ)
    (c : ∀ k, Fin (B k) → ℝ) {k : ℕ} (t : ExpectedTrace S A B k) : S × A → ℝ :=
  (expectedAdaptiveStateOfTrace M mir π₀ s₀ α B η c t).1

/-- Policy $\pi_k$ at step $k$ of an adaptive-step **Expected TD-PMD** trace. -/
noncomputable def expectedAdaptivePi
    (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A) (s₀ : S)
    (α : ℕ → ℝ) (B : ℕ → ℕ) (η : ∀ {k : ℕ}, ExpectedTrace S A B k → ℝ)
    (c : ∀ k, Fin (B k) → ℝ) {k : ℕ} (t : ExpectedTrace S A B k) : S → PMF A :=
  (expectedAdaptiveStateOfTrace M mir π₀ s₀ α B η c t).2.1

/-- Current Markov chain state $s_0^k$ at step $k$ of an adaptive-step **Expected TD-PMD** trace.
-/
noncomputable def expectedAdaptiveCurState
    (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A) (s₀ : S)
    (α : ℕ → ℝ) (B : ℕ → ℕ) (η : ∀ {k : ℕ}, ExpectedTrace S A B k → ℝ)
    (c : ∀ k, Fin (B k) → ℝ) {k : ℕ} (t : ExpectedTrace S A B k) : S :=
  (expectedAdaptiveStateOfTrace M mir π₀ s₀ α B η c t).2.2

private lemma expectedAdaptivePi_init_eq (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A)
    (s₀ : S) (α : ℕ → ℝ) (B : ℕ → ℕ) (η : ∀ {k : ℕ}, ExpectedTrace S A B k → ℝ)
    (c : ∀ k, Fin (B k) → ℝ) :
    expectedAdaptivePi M mir π₀ s₀ α B η c .init = π₀ := rfl

private lemma expectedAdaptiveQ_init_eq (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A)
    (s₀ : S) (α : ℕ → ℝ) (B : ℕ → ℕ) (η : ∀ {k : ℕ}, ExpectedTrace S A B k → ℝ)
    (c : ∀ k, Fin (B k) → ℝ) :
    expectedAdaptiveQ M mir π₀ s₀ α B η c .init = 0 := rfl

private lemma expectedAdaptivePi_step_eq (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A)
    (s₀ : S) (α : ℕ → ℝ) (B : ℕ → ℕ) (η : ∀ {k : ℕ}, ExpectedTrace S A B k → ℝ)
    (c : ∀ k, Fin (B k) → ℝ) {m : ℕ} (prev : ExpectedTrace S A B m)
    (traj : Fin (B m) → S × A × S) (sEnd : S) :
    expectedAdaptivePi M mir π₀ s₀ α B η c (.step prev traj sEnd) =
      policyMirrorStep mir (η prev) (expectedAdaptiveQ M mir π₀ s₀ α B η c prev)
        (expectedAdaptivePi M mir π₀ s₀ α B η c prev) := rfl

private lemma expectedAdaptiveQ_step_eq (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A)
    (s₀ : S) (α : ℕ → ℝ) (B : ℕ → ℕ) (η : ∀ {k : ℕ}, ExpectedTrace S A B k → ℝ)
    (c : ∀ k, Fin (B k) → ℝ) {m : ℕ} (prev : ExpectedTrace S A B m)
    (traj : Fin (B m) → S × A × S) (sEnd : S) :
    expectedAdaptiveQ M mir π₀ s₀ α B η c (.step prev traj sEnd) =
      expectedCriticStep M (α m) (c m) (expectedAdaptiveQ M mir π₀ s₀ α B η c prev)
        (policyMirrorStep mir (η prev) (expectedAdaptiveQ M mir π₀ s₀ α B η c prev)
          (expectedAdaptivePi M mir π₀ s₀ α B η c prev)) traj := rfl

private lemma expectedAdaptiveCurState_step_eq (M : FiniteMDP S A) (mir : MirrorMap A)
    (π₀ : S → PMF A) (s₀ : S) (α : ℕ → ℝ) (B : ℕ → ℕ)
    (η : ∀ {k : ℕ}, ExpectedTrace S A B k → ℝ) (c : ∀ k, Fin (B k) → ℝ)
    {m : ℕ} (prev : ExpectedTrace S A B m) (traj : Fin (B m) → S × A × S) (sEnd : S) :
    expectedAdaptiveCurState M mir π₀ s₀ α B η c (.step prev traj sEnd) = sEnd := rfl

/-- Distribution of **Expected TD-PMD** with adaptive
trace-dependent step sizes up to step $k$. -/
noncomputable def expectedAdaptiveTracePMF
    (M : FiniteMDP S A) (mir : MirrorMap A) (πb π₀ : S → PMF A) (s₀ : S)
    (α : ℕ → ℝ) (B : ℕ → ℕ) (η : ∀ {k : ℕ}, ExpectedTrace S A B k → ℝ)
    (c : ∀ k, Fin (B k) → ℝ) :
    (k : ℕ) → PMF (ExpectedTrace S A B k)
  | 0 => PMF.pure .init
  | k + 1 =>
    (expectedAdaptiveTracePMF M mir πb π₀ s₀ α B η c k).bind fun prev ↦
      (expectedRollout M πb (expectedAdaptiveCurState M mir π₀ s₀ α B η c prev) (B k)).bind
        fun r ↦ PMF.pure (.step prev r.1 r.2)

lemma expectedAdaptiveTracePMF_succ
    (M : FiniteMDP S A) (mir : MirrorMap A) (πb π₀ : S → PMF A) (s₀ : S)
    (α : ℕ → ℝ) (B : ℕ → ℕ) (η : ∀ {k : ℕ}, ExpectedTrace S A B k → ℝ)
    (c : ∀ k, Fin (B k) → ℝ) (k : ℕ) :
    expectedAdaptiveTracePMF M mir πb π₀ s₀ α B η c (k + 1) =
      (expectedAdaptiveTracePMF M mir πb π₀ s₀ α B η c k).bind fun prev ↦
        (expectedRollout M πb (expectedAdaptiveCurState M mir π₀ s₀ α B η c prev) (B k)).bind
          fun r ↦ PMF.pure (.step prev r.1 r.2) := rfl

lemma finite_support_expectedAdaptiveTracePMF [Finite S]
    (M : FiniteMDP S A) (mir : MirrorMap A) (πb π₀ : S → PMF A) (s₀ : S)
    (α : ℕ → ℝ) (B : ℕ → ℕ) (η : ∀ {k : ℕ}, ExpectedTrace S A B k → ℝ)
    (c : ∀ k, Fin (B k) → ℝ) (k : ℕ) :
    (expectedAdaptiveTracePMF M mir πb π₀ s₀ α B η c k).support.Finite := by
  induction k with
  | zero => exact finite_support_pure _
  | succ k ih =>
    exact finite_support_bind ih fun _ _ ↦
      finite_support_bind (finite_support_of_finite _) fun _ _ ↦ finite_support_pure _

lemma map_truncate_expectedAdaptiveTracePMF
    (M : FiniteMDP S A) (mir : MirrorMap A) (πb π₀ : S → PMF A) (s₀ : S)
    (α : ℕ → ℝ) (B : ℕ → ℕ) (η : ∀ {k : ℕ}, ExpectedTrace S A B k → ℝ)
    (c : ∀ k, Fin (B k) → ℝ) :
    ∀ {k j : ℕ} (hj : j ≤ k),
      (expectedAdaptiveTracePMF M mir πb π₀ s₀ α B η c k).map (ExpectedTrace.truncate hj) =
        expectedAdaptiveTracePMF M mir πb π₀ s₀ α B η c j := by
  intro k
  induction k with
  | zero =>
    intro j hj
    have : j = 0 := Nat.eq_zero_of_le_zero hj
    subst this
    rw [expectedAdaptiveTracePMF, PMF.map, PMF.pure_bind]
    rfl
  | succ k ih =>
    intro j hj
    by_cases hjk : j = k + 1
    · subst hjk
      have htr : (ExpectedTrace.truncate (le_refl (k + 1)) :
          ExpectedTrace S A B (k + 1) → ExpectedTrace S A B (k + 1)) = id := by
        ext t
        cases t
        simp [ExpectedTrace.truncate_refl]
      rw [htr, PMF.map_id]
    · have hj_le : j ≤ k := by omega
      have htr : ExpectedTrace.truncate hj =
          fun t : ExpectedTrace S A B (k + 1) ↦ match t with
            | .step prev _ _ => prev.truncate hj_le := by
        ext t
        cases t
        exact ExpectedTrace.truncate_step_le hj_le _ _ _
      rw [htr, expectedAdaptiveTracePMF, PMF.map_bind]
      have hbind : (expectedAdaptiveTracePMF M mir πb π₀ s₀ α B η c k).bind (fun prev ↦
          ((expectedRollout M πb (expectedAdaptiveCurState M mir π₀ s₀ α B η c prev) (B k)).bind
            fun r ↦ PMF.pure (ExpectedTrace.step prev r.1 r.2)).map fun t ↦ match t with
              | .step prev _ _ => prev.truncate hj_le) =
          (expectedAdaptiveTracePMF M mir πb π₀ s₀ α B η c k).map
            (ExpectedTrace.truncate hj_le) := by
        rw [PMF.map]
        congr 1
        funext prev
        rw [PMF.map_bind]
        simp only [PMF.map, PMF.pure_bind, Function.comp_apply, PMF.bind_const]
      rw [hbind, ih hj_le]

lemma expVal_expectedAdaptiveTracePMF_truncate [Finite S]
    (M : FiniteMDP S A) (mir : MirrorMap A) (πb π₀ : S → PMF A) (s₀ : S)
    (α : ℕ → ℝ) (B : ℕ → ℕ) (η : ∀ {k : ℕ}, ExpectedTrace S A B k → ℝ)
    (c : ∀ k, Fin (B k) → ℝ) {k j : ℕ} (hj : j ≤ k) (f : ExpectedTrace S A B j → ℝ) :
    expVal (expectedAdaptiveTracePMF M mir πb π₀ s₀ α B η c k) (fun t ↦ f (t.truncate hj)) =
      expVal (expectedAdaptiveTracePMF M mir πb π₀ s₀ α B η c j) f := by
  rw [← expVal_map (finite_support_expectedAdaptiveTracePMF M mir πb π₀ s₀ α B η c k),
    map_truncate_expectedAdaptiveTracePMF]

lemma expectedAdaptiveTrace_Q_mem_Icc
    (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A) (s₀ : S)
    (α : ℕ → ℝ) (B : ℕ → ℕ) (η : ∀ {k : ℕ}, ExpectedTrace S A B k → ℝ)
    (c : ∀ k, Fin (B k) → ℝ)
    (hα : ∀ k, α k ∈ Set.Icc 0 1) (hc0 : ∀ k t, 0 ≤ c k t) (hc1 : ∀ k, ∑ t, c k t = 1) :
    ∀ {k : ℕ} (t : ExpectedTrace S A B k) (sa : S × A),
      expectedAdaptiveQ M mir π₀ s₀ α B η c t sa ∈ Set.Icc 0 (1 - M.γ)⁻¹ := by
  intro k t
  induction t with
  | init =>
    intro sa
    have h1γ : 0 < 1 - M.γ := sub_pos.mpr M.gamma_lt_one
    exact ⟨le_rfl, inv_nonneg.mpr h1γ.le⟩
  | @step k prev traj sEnd ih =>
    intro sa
    rw [expectedAdaptiveQ_step_eq]
    exact expectedCriticStep_mem_Icc M (hα k).1 (hα k).2 (c k) (hc0 k) (hc1 k) ih _ traj sa

lemma expectedAdaptivePi_mem_rintDom
    (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A)
    (hπ₀ : ∀ s, pmfToVec (π₀ s) ∈ mir.rintDom) (s₀ : S)
    (α : ℕ → ℝ) (B : ℕ → ℕ) (η : ∀ {k : ℕ}, ExpectedTrace S A B k → ℝ)
    (c : ∀ k, Fin (B k) → ℝ) :
    ∀ {k : ℕ} (t : ExpectedTrace S A B k) (s : S),
      pmfToVec (expectedAdaptivePi M mir π₀ s₀ α B η c t s) ∈ mir.rintDom := by
  intro k t
  induction t with
  | init => exact hπ₀
  | @step m prev traj sEnd _ =>
    intro s
    rw [expectedAdaptivePi_step_eq, pmfToVec_policyMirrorStep]
    exact (pmdUpdate_mem_rintDom mir (η prev) _ _).1

lemma expectedAdaptiveStateOfTrace_const
    (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A) (s₀ : S)
    (α η : ℕ → ℝ) (B : ℕ → ℕ) (c : ∀ k, Fin (B k) → ℝ) :
    ∀ {k : ℕ} (t : ExpectedTrace S A B k),
      expectedAdaptiveStateOfTrace M mir π₀ s₀ α B (fun {m} _ ↦ η m) c t =
        expectedStateOfTrace M mir π₀ s₀ α η B c t
  | 0, .init => rfl
  | _ + 1, .step prev traj sEnd => by
    have ih := expectedAdaptiveStateOfTrace_const M mir π₀ s₀ α η B c prev
    change (let st := expectedAdaptiveStateOfTrace M mir π₀ s₀ α B (fun {m} _ ↦ η m) c prev
            let π_next := policyMirrorStep mir (η _) st.1 st.2.1
            let Q_next := expectedCriticStep M (α _) (c _) st.1 π_next traj
            (Q_next, π_next, sEnd)) =
           (let st := expectedStateOfTrace M mir π₀ s₀ α η B c prev
            let π_next := policyMirrorStep mir (η _) st.1 st.2.1
            let Q_next := expectedCriticStep M (α _) (c _) st.1 π_next traj
            (Q_next, π_next, sEnd))
    rw [ih]

lemma expectedAdaptiveTracePMF_const
    (M : FiniteMDP S A) (mir : MirrorMap A) (πb π₀ : S → PMF A) (s₀ : S)
    (α η : ℕ → ℝ) (B : ℕ → ℕ) (c : ∀ k, Fin (B k) → ℝ) (k : ℕ) :
    expectedAdaptiveTracePMF M mir πb π₀ s₀ α B (fun {m} _ ↦ η m) c k =
      expectedTracePMF M mir πb π₀ s₀ α η B c k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [expectedAdaptiveTracePMF_succ, expectedTracePMF_succ, ih]
    congr 1
    funext prev
    have hcur : expectedAdaptiveCurState M mir π₀ s₀ α B (fun {m} _ ↦ η m) c prev =
        expectedCurState M mir π₀ s₀ α η B c prev := by
      change (expectedAdaptiveStateOfTrace M mir π₀ s₀ α B (fun {m} _ ↦ η m) c prev).2.2 =
        (expectedStateOfTrace M mir π₀ s₀ α η B c prev).2.2
      rw [expectedAdaptiveStateOfTrace_const]
    rw [hcur]

end ExpectedAdaptiveTraces

section AdaptiveConvergence

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
variable [DecidableEq S] [DecidableEq A]

omit [DecidableEq S] [DecidableEq A] in
private lemma pmdUpdate_zero_eq_self' (mir : MirrorMap A) {π₀ : A → ℝ}
    (hπ₀ : π₀ ∈ mir.rintDom ∩ simplex A) (q_vec : A → ℝ) :
    pmdUpdate mir 0 q_vec π₀ = π₀ := by
  have h3 := three_point_descent mir 0 q_vec π₀ hπ₀.2
  rw [zero_mul, bregmanDiv_self, sub_zero] at h3
  have hb1 : 0 ≤ bregmanDiv mir (pmdUpdate mir 0 q_vec π₀) π₀ :=
    bregmanDiv_nonneg mir (pmdUpdate_mem_simplex mir 0 q_vec π₀) hπ₀
  have hb2 : 0 ≤ bregmanDiv mir π₀ (pmdUpdate mir 0 q_vec π₀) :=
    bregmanDiv_nonneg mir hπ₀.2 (pmdUpdate_mem_rintDom mir 0 q_vec π₀)
  by_contra hne
  have hpos := bregmanDiv_pos_of_ne mir (pmdUpdate_mem_simplex mir 0 q_vec π₀) hπ₀ hne
  linarith

omit [Nonempty A] [DecidableEq S] [DecidableEq A] in
private lemma eq_of_maxBregmanDiv_eq_zero
    {mir : MirrorMap A} {π' π : S → PMF A}
    (hπ : ∀ s, pmfToVec (π s) ∈ mir.rintDom)
    (h0 : maxBregmanDiv mir π' π = 0) :
    π = π' := by
  ext s a
  have hvec : pmfToVec (π' s) = pmfToVec (π s) := by
    by_contra hne
    have hb_pos : 0 < bregmanDiv mir (pmfToVec (π' s)) (pmfToVec (π s)) :=
      bregmanDiv_pos_of_ne mir (pmfToVec_mem_simplex _) ⟨hπ s, pmfToVec_mem_simplex _⟩ hne
    have hb_le := le_maxBregmanDiv mir π' π s
    linarith
  have h := congrFun hvec a
  simp only [pmfToVec_apply] at h
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp h.symm

omit [DecidableEq S] [DecidableEq A] in
/-- Greedy Bellman lower bound from three-point descent (`manuscript.tex` lines 1546–1559):
for any `η_k > 0`, `π_{k+1}` satisfies
`optBellmanQOp M Q sa - M.γ / η_k * maxBregmanDiv mir π_tilde π_k ≤ bellmanQOp M π_{k+1} Q sa`.
Also holds when `η_k = 0` and `maxBregmanDiv mir π_tilde π_k = 0`. -/
lemma bellmanQOp_policyMirrorStep_ge (M : FiniteMDP S A) (mir : MirrorMap A)
    (π_k π_tilde : S → PMF A) (hπ_k : ∀ s, pmfToVec (π_k s) ∈ mir.rintDom)
    (Q : S × A → ℝ) (hGreedy : IsGreedyPolicy Q π_tilde)
    {η_k : ℝ} (hη : 0 < η_k ∨ (η_k = 0 ∧ maxBregmanDiv mir π_tilde π_k = 0)) (sa : S × A) :
    optBellmanQOp M Q sa - M.γ / η_k * maxBregmanDiv mir π_tilde π_k ≤
      bellmanQOp M (policyMirrorStep mir η_k Q π_k) Q sa := by
  let π_next := policyMirrorStep mir η_k Q π_k
  rcases hη with hη_pos | ⟨rfl, hD0⟩
  · have hstate : ∀ s' : S,
        Finset.univ.sup' Finset.univ_nonempty (fun a' : A ↦ Q (s', a')) -
          maxBregmanDiv mir π_tilde π_k / η_k ≤
          ∑ a' : A, (π_next s' a').toReal * Q (s', a') := by
      intro s'
      have h3 := three_point_descent mir η_k (fun a' ↦ Q (s', a')) (pmfToVec (π_k s'))
        (pmfToVec_mem_simplex (π_tilde s'))
      have hupd : pmdUpdate mir η_k (fun a' ↦ Q (s', a')) (pmfToVec (π_k s')) =
          pmfToVec (π_next s') := by
        rw [pmfToVec_policyMirrorStep]
      rw [hupd] at h3
      have hb1 : 0 ≤ bregmanDiv mir (pmfToVec (π_next s')) (pmfToVec (π_k s')) :=
        bregmanDiv_nonneg mir (pmfToVec_mem_simplex _) ⟨hπ_k s', pmfToVec_mem_simplex _⟩
      have hb2 : 0 ≤ bregmanDiv mir (pmfToVec (π_tilde s')) (pmfToVec (π_next s')) := by
        refine bregmanDiv_nonneg mir (pmfToVec_mem_simplex _) ?_
        rw [← hupd]
        exact pmdUpdate_mem_rintDom mir η_k _ _
      have hbd : bregmanDiv mir (pmfToVec (π_tilde s')) (pmfToVec (π_k s')) ≤
          maxBregmanDiv mir π_tilde π_k := le_maxBregmanDiv mir π_tilde π_k s'
      have hdot : dotProduct (pmfToVec (π_next s') - pmfToVec (π_tilde s')) (fun a' ↦ Q (s', a')) =
          ∑ a' : A, (π_next s' a').toReal * Q (s', a') -
            ∑ a' : A, (π_tilde s' a').toReal * Q (s', a') := by
        simp only [dotProduct, Pi.sub_apply, pmfToVec_apply, sub_mul, Finset.sum_sub_distrib]
      change _ ≤ _ at h3
      rw [hdot] at h3
      have hmul : -maxBregmanDiv mir π_tilde π_k ≤
          η_k * (∑ a' : A, (π_next s' a').toReal * Q (s', a') -
            ∑ a' : A, (π_tilde s' a').toReal * Q (s', a')) := by linarith
      have hdiv := (div_le_iff₀' hη_pos).mpr hmul
      rw [neg_div, hGreedy s'] at hdiv
      linarith
    rw [bellmanQOp_apply, optBellmanQOp_apply]
    have hsum_le : ∑ s' : S, (M.P sa.1 sa.2 s').toReal *
          (Finset.univ.sup' Finset.univ_nonempty (fun a' : A ↦ Q (s', a')) -
            maxBregmanDiv mir π_tilde π_k / η_k) ≤
        ∑ s' : S, (M.P sa.1 sa.2 s').toReal *
          ∑ a' : A, (π_next s' a').toReal * Q (s', a') :=
      Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (hstate s') ENNReal.toReal_nonneg
    have hsplit : ∑ s' : S, (M.P sa.1 sa.2 s').toReal *
          (Finset.univ.sup' Finset.univ_nonempty (fun a' : A ↦ Q (s', a')) -
            maxBregmanDiv mir π_tilde π_k / η_k) =
        (∑ s' : S, (M.P sa.1 sa.2 s').toReal *
          Finset.univ.sup' Finset.univ_nonempty (fun a' : A ↦ Q (s', a'))) -
          maxBregmanDiv mir π_tilde π_k / η_k := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    rw [hsplit] at hsum_le
    have hmul := mul_le_mul_of_nonneg_left hsum_le M.gamma_nonneg
    linarith [show M.γ * (maxBregmanDiv mir π_tilde π_k / η_k) =
      M.γ / η_k * maxBregmanDiv mir π_tilde π_k by ring]
  · have hπ_eq : π_k = π_tilde := eq_of_maxBregmanDiv_eq_zero hπ_k hD0
    have hnext_eq : π_next = π_tilde := by
      dsimp only [π_next]
      ext s a
      rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
        ← policyProb_apply, policyProb_policyMirrorStep,
        pmdUpdate_zero_eq_self' mir ⟨hπ_k s, pmfToVec_mem_simplex _⟩, pmfToVec_apply, hπ_eq]
    rw [hD0, mul_zero, sub_zero]
    change optBellmanQOp M Q sa ≤ bellmanQOp M π_next Q sa
    rw [hnext_eq, bellmanQOp_eq_optBellmanQOp_of_isGreedyPolicy M hGreedy]

omit [DecidableEq S] [DecidableEq A] in
private lemma norm_optQ_sub_weightedBellmanOp_le (M : FiniteMDP S A) (mir : MirrorMap A)
    {σ : S × A → ℝ} (hσ_nn : ∀ sa, 0 ≤ σ sa) (hσ_le : ∀ sa, σ sa ≤ 1)
    {σ_min : ℝ} (hσ_min_nn : 0 ≤ σ_min) (hσ_ge : ∀ sa, σ_min ≤ σ sa)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (π_k π_tilde : S → PMF A) (hπ_k : ∀ s, pmfToVec (π_k s) ∈ mir.rintDom)
    (Q : S × A → ℝ) (hGreedy : IsGreedyPolicy Q π_tilde)
    {η_k : ℝ} (hη : 0 < η_k ∨ (η_k = 0 ∧ maxBregmanDiv mir π_tilde π_k = 0))
    (ω : S × A → ℝ) (Q_next : S × A → ℝ)
    (hQ_next : Q_next = weightedBellmanOp M σ α (policyMirrorStep mir η_k Q π_k) Q + α • ω) :
    ‖optQ M - Q_next‖ ≤
      (1 - (1 - M.γ) * α * σ_min) * ‖optQ M - Q‖ +
        α * M.γ / η_k * maxBregmanDiv mir π_tilde π_k + α * ‖ω‖ := by
  let π_next := policyMirrorStep mir η_k Q π_k
  let D := maxBregmanDiv mir π_tilde π_k
  have hγ0 : 0 ≤ M.γ := M.gamma_nonneg
  have h1γ : 0 < 1 - M.γ := sub_pos.mpr M.gamma_lt_one
  have hD_nn : 0 ≤ D := maxBregmanDiv_nonneg mir π_tilde π_k hπ_k
  have hη_nn : 0 ≤ η_k := by
    rcases hη with h | ⟨rfl, _⟩
    · exact h.le
    · exact le_rfl
  have hterm_nn : 0 ≤ α * M.γ / η_k * D := by positivity
  have hrhs_nn : 0 ≤ (1 - (1 - M.γ) * α * σ_min) * ‖optQ M - Q‖ +
      α * M.γ / η_k * D + α * ‖ω‖ := by
    have hσ_le1 : σ_min ≤ 1 := by
      obtain ⟨s₀⟩ := ‹Nonempty S›
      obtain ⟨a₀⟩ := ‹Nonempty A›
      exact (hσ_ge (s₀, a₀)).trans (hσ_le (s₀, a₀))
    have hfac_nn : 0 ≤ 1 - (1 - M.γ) * α * σ_min := by
      have h1 : (1 - M.γ) * α ≤ 1 := by nlinarith [M.gamma_nonneg]
      have h2 : (1 - M.γ) * α * σ_min ≤ 1 * 1 := mul_le_mul h1 hσ_le1 hσ_min_nn zero_le_one
      linarith
    positivity
  rw [pi_norm_le_iff_of_nonneg hrhs_nn]
  intro sa
  rw [Pi.sub_apply, Real.norm_eq_abs, hQ_next, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    weightedBellmanOp_apply]
  have hrew : optQ M sa - (Q sa + α * σ sa * (bellmanQOp M π_next Q sa - Q sa) + α * ω sa) =
      (1 - α * σ sa) * (optQ M sa - Q sa) +
        α * σ sa * (optQ M sa - bellmanQOp M π_next Q sa) - α * ω sa := by ring
  rw [hrew]
  have hcoef_nn : 0 ≤ 1 - α * σ sa := by nlinarith [hσ_le sa]
  have hopt_eq : optQ M sa = optBellmanQOp M (optQ M) sa :=
    (congrFun (optBellmanQOp_optQ M) sa).symm
  have hF_up : optQ M sa - bellmanQOp M π_next Q sa ≤
      (optBellmanQOp M (optQ M) sa - optBellmanQOp M Q sa) + M.γ / η_k * D := by
    have hge := bellmanQOp_policyMirrorStep_ge M mir π_k π_tilde hπ_k Q hGreedy hη sa
    rw [hopt_eq]
    linarith
  have hF_lo : optBellmanQOp M (optQ M) sa - optBellmanQOp M Q sa ≤
      optQ M sa - bellmanQOp M π_next Q sa := by
    have hle := bellmanQOp_le_optBellmanQOp M π_next Q sa
    rw [hopt_eq]
    linarith
  have hQ_abs : |optQ M sa - Q sa| ≤ ‖optQ M - Q‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (optQ M - Q) sa
  have hoptF_abs : |optBellmanQOp M (optQ M) sa - optBellmanQOp M Q sa| ≤ M.γ * ‖optQ M - Q‖ := by
    have h1 : |optBellmanQOp M (optQ M) sa - optBellmanQOp M Q sa| ≤
        ‖optBellmanQOp M (optQ M) - optBellmanQOp M Q‖ := by
      simpa [Real.norm_eq_abs] using
        norm_le_pi_norm (optBellmanQOp M (optQ M) - optBellmanQOp M Q) sa
    exact h1.trans (norm_optBellmanQOp_sub_le M (optQ M) Q)
  have hω_abs : |ω sa| ≤ ‖ω‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm ω sa
  have hbound :
      (1 - α * σ sa) * (optQ M sa - Q sa) +
          α * σ sa * (optQ M sa - bellmanQOp M π_next Q sa) - α * ω sa ≤
        (1 - (1 - M.γ) * α * σ_min) * ‖optQ M - Q‖ + α * M.γ / η_k * D + α * ‖ω‖ ∧
      -((1 - (1 - M.γ) * α * σ_min) * ‖optQ M - Q‖ + α * M.γ / η_k * D + α * ‖ω‖) ≤
        (1 - α * σ sa) * (optQ M sa - Q sa) +
          α * σ sa * (optQ M sa - bellmanQOp M π_next Q sa) - α * ω sa := by
    have hQ1 : (1 - α * σ sa) * (optQ M sa - Q sa) ≤ (1 - α * σ sa) * ‖optQ M - Q‖ :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hQ_abs) hcoef_nn
    have hQ2 : -(1 - α * σ sa) * ‖optQ M - Q‖ ≤ (1 - α * σ sa) * (optQ M sa - Q sa) := by
      have h := mul_le_mul_of_nonneg_left (abs_le.mp hQ_abs).1 hcoef_nn
      linarith
    have hF1 : α * σ sa * (optQ M sa - bellmanQOp M π_next Q sa) ≤
        α * σ sa * (M.γ * ‖optQ M - Q‖ + M.γ / η_k * D) := by
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hα0 (hσ_nn sa))
      linarith [(le_abs_self _).trans hoptF_abs]
    have hF2 : -(α * σ sa * (M.γ * ‖optQ M - Q‖)) ≤
        α * σ sa * (optQ M sa - bellmanQOp M π_next Q sa) := by
      have h1 : -(M.γ * ‖optQ M - Q‖) ≤ optBellmanQOp M (optQ M) sa - optBellmanQOp M Q sa := by
        linarith [neg_le_abs (optBellmanQOp M (optQ M) sa - optBellmanQOp M Q sa), hoptF_abs]
      have h2 := mul_le_mul_of_nonneg_left (h1.trans hF_lo) (mul_nonneg hα0 (hσ_nn sa))
      linarith
    have hω1 : -(α * ω sa) ≤ α * ‖ω‖ := by
      have h := mul_le_mul_of_nonneg_left (abs_le.mp hω_abs).1 hα0
      linarith
    have hω2 : -(α * ‖ω‖) ≤ -(α * ω sa) := by
      have h := mul_le_mul_of_nonneg_left (abs_le.mp hω_abs).2 hα0
      linarith
    have hσD : α * σ sa * (M.γ / η_k * D) ≤ α * M.γ / η_k * D := by
      have h1 : α * σ sa * (M.γ / η_k * D) = σ sa * (α * M.γ / η_k * D) := by ring
      rw [h1]
      exact mul_le_of_le_one_left hterm_nn (hσ_le sa)
    have hsig : (1 - α * σ sa) * ‖optQ M - Q‖ + α * σ sa * (M.γ * ‖optQ M - Q‖) ≤
        (1 - (1 - M.γ) * α * σ_min) * ‖optQ M - Q‖ := by
      have hid : (1 - α * σ sa) * ‖optQ M - Q‖ + α * σ sa * (M.γ * ‖optQ M - Q‖) =
          (1 - (1 - M.γ) * α * σ sa) * ‖optQ M - Q‖ := by ring
      rw [hid]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h1 : (1 - M.γ) * α * σ_min ≤ (1 - M.γ) * α * σ sa :=
        mul_le_mul_of_nonneg_left (hσ_ge sa) (mul_nonneg h1γ.le hα0)
      linarith
    constructor
    · linarith
    · linarith
  exact abs_le.mpr ⟨hbound.2, hbound.1⟩

/-- **Lemma `\label{lem:Expected-TD-AC-PMD:linear-critic-convergence}` (one-step form)**:
for any step $k$ along an `ExpectedTrace`,
$\|Q^* - Q^{k+1}\|_\infty \le [1 - (1-\gamma)\alpha\tilde\sigma_b] \|Q^* - Q^k\|_\infty +
\frac{\alpha\gamma}{\eta_k} \|D^{\tilde\pi_k}_{\pi_k}\|_\infty + \alpha \|\bar\omega_k\|_\infty$. -/
theorem expected_linear_critic_convergence_step (M : FiniteMDP S A) (mir : MirrorMap A)
    {πb : S → PMF A} (π₀ : S → PMF A) (hπ₀ : ∀ s, pmfToVec (π₀ s) ∈ mir.rintDom)
    (hExp : HasBehaviorExploration πb) (hErg : (stateTransitionMatrix M πb).IsPrimitive)
    (s₀ : S) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (B : ℕ → ℕ) (η : ∀ {k : ℕ}, ExpectedTrace S A B k → ℝ) (c : ∀ k, Fin (B k) → ℝ)
    {k : ℕ} (prev : ExpectedTrace S A B k) (traj : Fin (B k) → S × A × S) (sEnd : S)
    (π_tilde : S → PMF A)
    (hGreedy : IsGreedyPolicy (expectedAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η c prev) π_tilde)
    (hη : 0 < η prev ∨ (η prev = 0 ∧
      maxBregmanDiv mir π_tilde (expectedAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η c prev) = 0)) :
    ‖optQ M - expectedAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η c (.step prev traj sEnd)‖ ≤
      (1 - (1 - M.γ) * α * minBehaviorSAProb M πb hErg) *
          ‖optQ M - expectedAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η c prev‖ +
        α * M.γ / η prev *
          maxBregmanDiv mir π_tilde (expectedAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η c prev) +
        α * ‖expectedStochNoise M (behaviorStateActionDist M πb hErg)
          (policyMirrorStep mir (η prev)
            (expectedAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η c prev)
            (expectedAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η c prev))
          (expectedAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η c prev) (c k) traj‖ := by
  let σ := behaviorStateActionDist M πb hErg
  let σ_min := minBehaviorSAProb M πb hErg
  let Qk := expectedAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η c prev
  let πk := expectedAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η c prev
  have hσ_nn : ∀ sa, 0 ≤ σ sa := (isProbDist_behaviorStateActionDist M πb hErg).nonneg
  have hσ_le : ∀ sa, σ sa ≤ 1 := behaviorStateActionDist_le_one M πb hErg
  have hσ_min_nn : 0 ≤ σ_min := (minBehaviorSAProb_pos M hExp hErg).le
  have hσ_ge : ∀ sa, σ_min ≤ σ sa := minBehaviorSAProb_le M πb hErg
  have hπk_rint : ∀ s, pmfToVec (πk s) ∈ mir.rintDom :=
    expectedAdaptivePi_mem_rintDom M mir π₀ hπ₀ s₀ (fun _ ↦ α) B η c prev
  have hQ_eq : expectedAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η c (.step prev traj sEnd) =
      weightedBellmanOp M σ α (policyMirrorStep mir (η prev) Qk πk) Qk +
        α • expectedStochNoise M σ (policyMirrorStep mir (η prev) Qk πk) Qk (c k) traj := by
    rw [expectedAdaptiveQ_step_eq]
    exact expectedCriticStep_eq_weightedBellmanOp_add_noise M σ α (c k) Qk
      (policyMirrorStep mir (η prev) Qk πk) traj
  exact norm_optQ_sub_weightedBellmanOp_le M mir hσ_nn hσ_le hσ_min_nn hσ_ge hα0 hα1 πk π_tilde
    hπk_rint Qk hGreedy hη _ _ hQ_eq

/-- **Lemma `\label{lem:Expected-TD-AC-PMD:linear-critic-convergence}` (for `0 ≤ k ≤ K`)**. -/
theorem expected_linear_critic_convergence (M : FiniteMDP S A) (mir : MirrorMap A)
    {πb : S → PMF A} (π₀ : S → PMF A) (hπ₀ : ∀ s, pmfToVec (π₀ s) ∈ mir.rintDom)
    (hExp : HasBehaviorExploration πb) (hErg : (stateTransitionMatrix M πb).IsPrimitive)
    (s₀ : S) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (B : ℕ → ℕ) (η : ∀ {k : ℕ}, ExpectedTrace S A B k → ℝ) (c : ∀ k, Fin (B k) → ℝ)
    {K : ℕ} (t : ExpectedTrace S A B (K + 1)) {k : ℕ} (hk : k ≤ K)
    (π_tilde : S → PMF A)
    (hGreedy : IsGreedyPolicy
      (expectedAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η c
        (t.truncate (Nat.le_of_lt (Nat.lt_succ_of_le hk))))
      π_tilde)
    (hη : 0 < η (t.truncate (Nat.le_of_lt (Nat.lt_succ_of_le hk))) ∨
      (η (t.truncate (Nat.le_of_lt (Nat.lt_succ_of_le hk))) = 0 ∧
        maxBregmanDiv mir π_tilde
          (expectedAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η c
            (t.truncate (Nat.le_of_lt (Nat.lt_succ_of_le hk)))) = 0)) :
    ∀ prev traj sEnd, t.truncate (Nat.succ_le_of_lt (Nat.lt_succ_of_le hk)) = .step prev traj sEnd →
    ‖optQ M - expectedAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η c (.step prev traj sEnd)‖ ≤
      (1 - (1 - M.γ) * α * minBehaviorSAProb M πb hErg) *
          ‖optQ M - expectedAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η c prev‖ +
        α * M.γ / η prev *
          maxBregmanDiv mir π_tilde (expectedAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η c prev) +
        α * ‖expectedStochNoise M (behaviorStateActionDist M πb hErg)
          (policyMirrorStep mir (η prev)
            (expectedAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η c prev)
            (expectedAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η c prev))
          (expectedAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η c prev) (c k) traj‖ := by
  intro prev traj sEnd ht
  have hprev : t.truncate (Nat.le_of_lt (Nat.lt_succ_of_le hk)) = prev := by
    rw [← ExpectedTrace.truncate_trans (Nat.le_succ k)
        (Nat.succ_le_of_lt (Nat.lt_succ_of_le hk)) t, ht,
      ExpectedTrace.truncate_step_le (le_refl k), ExpectedTrace.truncate_refl]
  rw [hprev] at hGreedy hη
  exact expected_linear_critic_convergence_step M mir π₀ hπ₀ hExp hErg s₀ hα0 hα1 B η c
    prev traj sEnd π_tilde hGreedy hη

omit [DecidableEq S] [DecidableEq A] in
private lemma norm_optQ_sub_policyQ_of_weightedBellmanOp (M : FiniteMDP S A)
    {σ : S × A → ℝ} {σ_min : ℝ} (hσ_min_pos : 0 < σ_min) (hσ_ge : ∀ sa, σ_min ≤ σ sa)
    (hσ_le : ∀ sa, σ sa ≤ 1)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (π_next : S → PMF A) (Q_prev Q_next ω : S × A → ℝ)
    (hQ_next : Q_next = weightedBellmanOp M σ α π_next Q_prev + α • ω) :
    ‖optQ M - policyQ M π_next‖ ≤
      (α * (1 - M.γ) * σ_min)⁻¹ *
        (‖optQ M - Q_next‖ + ‖optQ M - Q_prev‖ + α * ‖ω‖) := by
  have h1γ : 0 < 1 - M.γ := sub_pos.mpr M.gamma_lt_one
  have hden_pos : 0 < α * (1 - M.γ) * σ_min := mul_pos (mul_pos hα0 h1γ) hσ_min_pos
  have hσ_le1 : σ_min ≤ 1 := by
    obtain ⟨s₀⟩ := ‹Nonempty S›
    obtain ⟨a₀⟩ := ‹Nonempty A›
    exact (hσ_ge (s₀, a₀)).trans (hσ_le (s₀, a₀))
  have hcontr_le1 : 1 - α * (1 - M.γ) * σ_min ≤ 1 := by linarith
  have hcontr_nn : 0 ≤ 1 - α * (1 - M.γ) * σ_min := by
    have h1 : α * (1 - M.γ) ≤ 1 := by nlinarith [M.gamma_nonneg]
    have h2 : α * (1 - M.γ) * σ_min ≤ 1 * 1 := mul_le_mul h1 hσ_le1 hσ_min_pos.le zero_le_one
    linarith
  have hdiff_eq : policyQ M π_next - Q_next =
      (weightedBellmanOp M σ α π_next (policyQ M π_next) -
        weightedBellmanOp M σ α π_next Q_prev) - α • ω := by
    rw [weightedBellmanOp_policyQ M σ α π_next, hQ_next]
    ext sa; simp; ring
  have hsub1 : ‖policyQ M π_next - Q_next‖ ≤
      ‖weightedBellmanOp M σ α π_next (policyQ M π_next) -
        weightedBellmanOp M σ α π_next Q_prev‖ + α * ‖ω‖ := by
    rw [hdiff_eq]
    calc ‖(weightedBellmanOp M σ α π_next (policyQ M π_next) -
            weightedBellmanOp M σ α π_next Q_prev) - α • ω‖
        ≤ ‖weightedBellmanOp M σ α π_next (policyQ M π_next) -
            weightedBellmanOp M σ α π_next Q_prev‖ + ‖α • ω‖ := norm_sub_le _ _
      _ = _ := by rw [norm_smul, Real.norm_of_nonneg hα0.le]
  have hcontr := norm_weightedBellmanOp_sub_le M hα0.le hα1 hσ_min_pos.le hσ_ge hσ_le
    π_next (policyQ M π_next) Q_prev
  have htri : ‖policyQ M π_next - Q_prev‖ ≤ ‖optQ M - policyQ M π_next‖ + ‖optQ M - Q_prev‖ := by
    calc ‖policyQ M π_next - Q_prev‖
        = ‖(optQ M - Q_prev) - (optQ M - policyQ M π_next)‖ := by congr 1; ext sa; simp; ring
      _ ≤ ‖optQ M - Q_prev‖ + ‖optQ M - policyQ M π_next‖ := norm_sub_le _ _
      _ = ‖optQ M - policyQ M π_next‖ + ‖optQ M - Q_prev‖ := add_comm _ _
  have hmain_sub : ‖policyQ M π_next - Q_next‖ ≤
      (1 - α * (1 - M.γ) * σ_min) * ‖optQ M - policyQ M π_next‖ +
        ‖optQ M - Q_prev‖ + α * ‖ω‖ := by
    calc ‖policyQ M π_next - Q_next‖
        ≤ (1 - α * (1 - M.γ) * σ_min) * ‖policyQ M π_next - Q_prev‖ + α * ‖ω‖ :=
          hsub1.trans (add_le_add hcontr le_rfl)
      _ ≤ (1 - α * (1 - M.γ) * σ_min) *
            (‖optQ M - policyQ M π_next‖ + ‖optQ M - Q_prev‖) + α * ‖ω‖ := by
          gcongr
      _ = (1 - α * (1 - M.γ) * σ_min) * ‖optQ M - policyQ M π_next‖ +
            (1 - α * (1 - M.γ) * σ_min) * ‖optQ M - Q_prev‖ + α * ‖ω‖ := by ring
      _ ≤ (1 - α * (1 - M.γ) * σ_min) * ‖optQ M - policyQ M π_next‖ +
            1 * ‖optQ M - Q_prev‖ + α * ‖ω‖ := by
          gcongr
      _ = _ := by ring
  have hopt_tri :
      ‖optQ M - policyQ M π_next‖ ≤ ‖optQ M - Q_next‖ + ‖policyQ M π_next - Q_next‖ := by
    calc ‖optQ M - policyQ M π_next‖
        = ‖(optQ M - Q_next) - (policyQ M π_next - Q_next)‖ := by congr 1; ext sa; simp
      _ ≤ ‖optQ M - Q_next‖ + ‖policyQ M π_next - Q_next‖ := norm_sub_le _ _
  have hmul : α * (1 - M.γ) * σ_min * ‖optQ M - policyQ M π_next‖ ≤
      ‖optQ M - Q_next‖ + ‖optQ M - Q_prev‖ + α * ‖ω‖ := by linarith
  exact (le_inv_mul_iff₀ hden_pos).mpr hmul

/-- **Lemma `\label{lem:Expected-TD-AC-PMD:linear-actor-convergence}` (one-step form)**:
$\|Q^* - Q^{\pi_{k+1}}\|_\infty \le \frac{1}{\alpha(1-\gamma)\tilde\sigma_b}
(\|Q^* - Q^{k+1}\|_\infty + \|Q^* - Q^k\|_\infty + \alpha \|\bar\omega_k\|_\infty)$. -/
theorem expected_linear_actor_convergence_step (M : FiniteMDP S A) (mir : MirrorMap A)
    {πb : S → PMF A} (π₀ : S → PMF A)
    (hExp : HasBehaviorExploration πb) (hErg : (stateTransitionMatrix M πb).IsPrimitive)
    (s₀ : S) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (B : ℕ → ℕ) (η : ∀ {k : ℕ}, ExpectedTrace S A B k → ℝ) (c : ∀ k, Fin (B k) → ℝ)
    {k : ℕ} (prev : ExpectedTrace S A B k) (traj : Fin (B k) → S × A × S) (sEnd : S) :
    ‖optQ M - policyQ M
        (expectedAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η c (.step prev traj sEnd))‖ ≤
      (α * (1 - M.γ) * minBehaviorSAProb M πb hErg)⁻¹ *
        (‖optQ M - expectedAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η c (.step prev traj sEnd)‖ +
          ‖optQ M - expectedAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η c prev‖ +
          α * ‖expectedStochNoise M (behaviorStateActionDist M πb hErg)
            (expectedAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η c (.step prev traj sEnd))
            (expectedAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η c prev) (c k) traj‖) := by
  let σ := behaviorStateActionDist M πb hErg
  let σ_min := minBehaviorSAProb M πb hErg
  let Qk := expectedAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η c prev
  let πk1 := expectedAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η c (.step prev traj sEnd)
  let Qk1 := expectedAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η c (.step prev traj sEnd)
  have hQ_eq : Qk1 = weightedBellmanOp M σ α πk1 Qk +
      α • expectedStochNoise M σ πk1 Qk (c k) traj := by
    dsimp only [Qk1, πk1, Qk]
    rw [expectedAdaptiveQ_step_eq, expectedAdaptivePi_step_eq]
    exact expectedCriticStep_eq_weightedBellmanOp_add_noise M σ α (c k) Qk _ traj
  exact norm_optQ_sub_policyQ_of_weightedBellmanOp M (minBehaviorSAProb_pos M hExp hErg)
    (minBehaviorSAProb_le M πb hErg) (behaviorStateActionDist_le_one M πb hErg) hα0 hα1 πk1 Qk Qk1
    _ hQ_eq

/-- **Lemma `\label{lem:Expected-TD-AC-PMD:linear-actor-convergence}` (for `0 ≤ k ≤ K`)**. -/
theorem expected_linear_actor_convergence (M : FiniteMDP S A) (mir : MirrorMap A)
    {πb : S → PMF A} (π₀ : S → PMF A)
    (hExp : HasBehaviorExploration πb) (hErg : (stateTransitionMatrix M πb).IsPrimitive)
    (s₀ : S) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (B : ℕ → ℕ) (η : ∀ {k : ℕ}, ExpectedTrace S A B k → ℝ) (c : ∀ k, Fin (B k) → ℝ)
    {K : ℕ} (t : ExpectedTrace S A B (K + 1)) {k : ℕ} (hk : k ≤ K) :
    ∀ prev traj sEnd, t.truncate (Nat.succ_le_of_lt (Nat.lt_succ_of_le hk)) = .step prev traj sEnd →
    ‖optQ M - policyQ M
        (expectedAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η c (.step prev traj sEnd))‖ ≤
      (α * (1 - M.γ) * minBehaviorSAProb M πb hErg)⁻¹ *
        (‖optQ M - expectedAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η c (.step prev traj sEnd)‖ +
          ‖optQ M - expectedAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η c prev‖ +
          α * ‖expectedStochNoise M (behaviorStateActionDist M πb hErg)
            (expectedAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η c (.step prev traj sEnd))
            (expectedAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η c prev) (c k) traj‖) := by
  intro prev traj sEnd _
  exact expected_linear_actor_convergence_step M mir π₀ hExp hErg s₀ hα0 hα1 B η c prev traj sEnd

/-- Adaptive-step-size horizon decay sum $\Xi(t) := \sum_{k=0}^{t-1}
[1 - (1-\gamma)\alpha\tilde\sigma_b]^{t - 1 - k} B_k^{-1/2}$ from Theorem
`\label{thm:Expected-TD-AC-PMD:adaptive-step-size}` (`manuscript.tex` line 806). -/
noncomputable def expectedAdaptiveXi (M : FiniteMDP S A) (α σ_min : ℝ)
    (B : ℕ → ℕ) (t : ℕ) : ℝ :=
  ∑ k ∈ Finset.range t, (1 - (1 - M.γ) * α * σ_min) ^ (t - 1 - k) * Real.sqrt (B k : ℝ)⁻¹

omit [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] [DecidableEq S] [DecidableEq A] in
lemma expectedAdaptiveXi_def (M : FiniteMDP S A) (α σ_min : ℝ) (B : ℕ → ℕ) (t : ℕ) :
    expectedAdaptiveXi M α σ_min B t =
      ∑ k ∈ Finset.range t,
        (1 - (1 - M.γ) * α * σ_min) ^ (t - 1 - k) * Real.sqrt (B k : ℝ)⁻¹ := rfl

omit [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] [DecidableEq S] [DecidableEq A] in
lemma expectedAdaptiveXi_succ (M : FiniteMDP S A) (α σ_min : ℝ) (B : ℕ → ℕ) (t : ℕ) :
    expectedAdaptiveXi M α σ_min B (t + 1) =
      (1 - (1 - M.γ) * α * σ_min) * expectedAdaptiveXi M α σ_min B t +
        Real.sqrt (B t : ℝ)⁻¹ := by
  simp only [expectedAdaptiveXi_def, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self,
    pow_zero, one_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < t := Finset.mem_range.mp hk
  have hexp : t - k = (t - 1 - k) + 1 := by omega
  rw [hexp, pow_succ']
  ring

/-- Adaptive-step-size trace-level version of Lemma
`\label{lem:Expected-TD-AC-PMD:error-control-2}`. -/
theorem expVal_norm_expectedAdaptiveStochNoise_le (M : FiniteMDP S A) (mir : MirrorMap A)
    {πb : S → PMF A} (π₀ : S → PMF A) (s₀ : S)
    (α : ℕ → ℝ) (B : ℕ → ℕ) (η : ∀ {k : ℕ}, ExpectedTrace S A B k → ℝ)
    (hErg : (stateTransitionMatrix M πb).IsPrimitive)
    {m κ : ℝ} (hm : 0 < m) (hκ : κ ∈ Set.Ioo (0 : ℝ) 1)
    (hmix : ∀ s : S, ∀ t : ℕ,
      tvDistVec (((stateTransitionMatrix M πb) ^ t) s) (stationaryStateDist M πb hErg) ≤ m * κ ^ t)
    (hα : ∀ k, α k ∈ Set.Icc 0 1) (hB : ∀ k, 0 < B k) (k : ℕ) :
    expVal (expectedAdaptiveTracePMF M mir πb π₀ s₀ α B η (fun j ↦ avgWeight (B j) 1) (k + 1))
      (fun t ↦ match t with
        | .step prev traj _ =>
          let Qk := expectedAdaptiveQ M mir π₀ s₀ α B η (fun j ↦ avgWeight (B j) 1) prev
          let πk1 := policyMirrorStep mir (η prev) Qk
            (expectedAdaptivePi M mir π₀ s₀ α B η (fun j ↦ avgWeight (B j) 1) prev)
          ‖expectedStochNoise M (behaviorStateActionDist M πb hErg) πk1 Qk
            (avgWeight (B k) 1) traj‖) ≤
      Real.sqrt (4 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (1 - M.γ)⁻¹ ^ 2 *
        (1 + m * (1 - κ)⁻¹)) * Real.sqrt (B k : ℝ)⁻¹ := by
  let c := fun j ↦ avgWeight (B j) 1
  have htr := finite_support_expectedAdaptiveTracePMF M mir πb π₀ s₀ α B η c k
  have hc0 : ∀ j t, 0 ≤ c j t := fun j t ↦ avgWeight_nonneg zero_le_one t
  have hc1 : ∀ j, ∑ t : Fin (B j), c j t = 1 := fun j ↦ sum_avgWeight_eq_one (hB j) zero_le_one
  rw [expectedAdaptiveTracePMF_succ, expVal_bind htr (fun prev _ ↦
    finite_support_bind (finite_support_of_finite _) fun _ _ ↦ finite_support_pure _)]
  refine (expVal_mono_of_le htr fun prev ↦ ?_).trans_eq (expVal_const htr _)
  rw [expVal_bind (finite_support_of_finite _) (fun _ _ ↦ finite_support_pure _)]
  simp only [expVal_pure]
  have hQk := expectedAdaptiveTrace_Q_mem_Icc M mir π₀ s₀ α B η c hα hc0 hc1 prev
  exact expVal_expectedRollout_norm_expectedStochNoise_le M hErg hm hκ hmix (hB k) _ hQk _

/-- **Expected critic error bound**:
for every $t \ge 0$,
$\mathbb{E}\|Q^* - Q^t\|_\infty \le [1 - (1-\gamma)\alpha\tilde\sigma_b]^t (1-\gamma)^{-1} +
\frac{\gamma}{\eta(1-\gamma)\tilde\sigma_b} + \alpha C_1 \Xi(t)$. -/
theorem expVal_norm_optQ_sub_expectedAdaptiveQ_le (M : FiniteMDP S A) (mir : MirrorMap A)
    {πb : S → PMF A} (π₀ : S → PMF A) (hπ₀ : ∀ s, pmfToVec (π₀ s) ∈ mir.rintDom)
    (hExp : HasBehaviorExploration πb) (hErg : (stateTransitionMatrix M πb).IsPrimitive)
    {m κ : ℝ} (hm : 0 < m) (hκ : κ ∈ Set.Ioo (0 : ℝ) 1)
    (hmix : ∀ s : S, ∀ t : ℕ,
      tvDistVec (((stateTransitionMatrix M πb) ^ t) s) (stationaryStateDist M πb hErg) ≤ m * κ ^ t)
    (s₀ : S) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (B : ℕ → ℕ) (hB : ∀ k, 0 < B k)
    (η_fn : ∀ {k : ℕ}, ExpectedTrace S A B k → ℝ)
    (π_tilde : ∀ {k : ℕ}, ExpectedTrace S A B k → S → PMF A)
    (hGreedy : ∀ {k : ℕ} (tr : ExpectedTrace S A B k),
      IsGreedyPolicy
        (expectedAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn (fun j ↦ avgWeight (B j) 1) tr)
        (π_tilde tr))
    {η : ℝ} (hη_pos : 0 < η)
    (hη_adap : ∀ {k : ℕ} (tr : ExpectedTrace S A B k),
      η * maxBregmanDiv mir (π_tilde tr)
        (expectedAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η_fn (fun j ↦ avgWeight (B j) 1) tr) ≤
        η_fn tr)
    (t : ℕ) :
    let σ_min := minBehaviorSAProb M πb hErg
    let C₁ := Real.sqrt (4 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (1 - M.γ)⁻¹ ^ 2 *
      (1 + m * (1 - κ)⁻¹))
    expVal (expectedAdaptiveTracePMF M mir πb π₀ s₀ (fun _ ↦ α) B η_fn
        (fun j ↦ avgWeight (B j) 1) t)
      (fun tr ↦ ‖optQ M -
        expectedAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn (fun j ↦ avgWeight (B j) 1) tr‖) ≤
      (1 - (1 - M.γ) * α * σ_min) ^ t * (1 - M.γ)⁻¹ +
        M.γ / (η * (1 - M.γ) * σ_min) +
        α * C₁ * expectedAdaptiveXi M α σ_min B t := by
  intro σ_min C₁
  let c := fun j ↦ avgWeight (B j) 1
  let q : ℝ := 1 - (1 - M.γ) * α * σ_min
  have hγ0 : 0 ≤ M.γ := M.gamma_nonneg
  have h1γ : 0 < 1 - M.γ := sub_pos.mpr M.gamma_lt_one
  have hσ_pos : 0 < σ_min := minBehaviorSAProb_pos M hExp hErg
  have hσ_le1 : σ_min ≤ 1 := minBehaviorSAProb_le_one M πb hErg
  have hq0 : 0 ≤ q := by
    have h1 : (1 - M.γ) * α ≤ 1 := by nlinarith [M.gamma_nonneg]
    have h2 : (1 - M.γ) * α * σ_min ≤ 1 * 1 := mul_le_mul h1 hσ_le1 hσ_pos.le zero_le_one
    dsimp [q]; linarith
  have hq1 : q < 1 := by
    have : 0 < (1 - M.γ) * α * σ_min := mul_pos (mul_pos h1γ hα0) hσ_pos
    dsimp [q]; linarith
  have hC₁_nn : 0 ≤ C₁ := Real.sqrt_nonneg _
  induction t with
  | zero =>
    rw [expectedAdaptiveTracePMF, expVal_pure, expectedAdaptiveQ_init_eq, sub_zero, pow_zero,
      one_mul, expectedAdaptiveXi_def, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
    have h1 : ‖optQ M‖ ≤ (1 - M.γ)⁻¹ := norm_optQ_le M
    have h2 : 0 ≤ M.γ / (η * (1 - M.γ) * σ_min) := by positivity
    linarith
  | succ t ih =>
    let p_t := expectedAdaptiveTracePMF M mir πb π₀ s₀ (fun _ ↦ α) B η_fn c t
    let p_t1 := expectedAdaptiveTracePMF M mir πb π₀ s₀ (fun _ ↦ α) B η_fn c (t + 1)
    have hp_t : p_t.support.Finite :=
      finite_support_expectedAdaptiveTracePMF M mir πb π₀ s₀ (fun _ ↦ α) B η_fn c t
    have hp_t1 : p_t1.support.Finite :=
      finite_support_expectedAdaptiveTracePMF M mir πb π₀ s₀ (fun _ ↦ α) B η_fn c (t + 1)
    have hcond_adap : ∀ prev : ExpectedTrace S A B t,
        0 < η_fn prev ∨ (η_fn prev = 0 ∧
          maxBregmanDiv mir (π_tilde prev)
            (expectedAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η_fn c prev) = 0) := by
      intro prev
      let πprev := expectedAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η_fn c prev
      have hD_nn : 0 ≤ maxBregmanDiv mir (π_tilde prev) πprev :=
        maxBregmanDiv_nonneg mir (π_tilde prev) πprev
          (expectedAdaptivePi_mem_rintDom M mir π₀ hπ₀ s₀ (fun _ ↦ α) B η_fn c prev)
      have hle := hη_adap prev
      rcases hD_nn.eq_or_lt with hD0 | hDpos
      · have hη_nn : 0 ≤ η_fn prev := by linarith [mul_nonneg hη_pos.le hD_nn]
        rcases hη_nn.eq_or_lt with h0 | hpos
        · exact Or.inr ⟨h0.symm, hD0.symm⟩
        · exact Or.inl hpos
      · exact Or.inl (lt_of_lt_of_le (mul_pos hη_pos hDpos) hle)
    have hstep_pt : ∀ tr : ExpectedTrace S A B (t + 1),
        ‖optQ M - expectedAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn c tr‖ ≤
          q * ‖optQ M - expectedAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn c
                (tr.truncate (Nat.le_succ t))‖ +
            α * M.γ * η⁻¹ +
            α * (match tr with
              | .step prev traj _ =>
                let Qk := expectedAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn c prev
                let πk1 := policyMirrorStep mir (η_fn prev) Qk
                  (expectedAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η_fn c prev)
                ‖expectedStochNoise M (behaviorStateActionDist M πb hErg) πk1 Qk (c t) traj‖) := by
      intro tr
      cases tr with
      | step prev traj sEnd =>
        rw [ExpectedTrace.truncate_step_le (le_refl t), ExpectedTrace.truncate_refl]
        have hlin := expected_linear_critic_convergence_step M mir π₀ hπ₀ hExp hErg s₀ hα0.le hα1
          B η_fn c prev traj sEnd (π_tilde prev) (hGreedy prev) (hcond_adap prev)
        have hD_le : α * M.γ / η_fn prev *
            maxBregmanDiv mir (π_tilde prev)
              (expectedAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η_fn c prev) ≤ α * M.γ * η⁻¹ := by
          let D := maxBregmanDiv mir (π_tilde prev)
            (expectedAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η_fn c prev)
          have hD_nn : 0 ≤ D := maxBregmanDiv_nonneg mir (π_tilde prev) _
            (expectedAdaptivePi_mem_rintDom M mir π₀ hπ₀ s₀ (fun _ ↦ α) B η_fn c prev)
          rcases hcond_adap prev with hpos | ⟨h0, hD0⟩
          · have hmul : η * D ≤ η_fn prev := hη_adap prev
            have h1 : D / η_fn prev ≤ η⁻¹ := by
              rw [div_le_iff₀ hpos]
              have : η⁻¹ * η_fn prev ≥ D := by
                have := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hη_pos.le)
                rwa [← mul_assoc, inv_mul_cancel₀ hη_pos.ne', one_mul] at this
              linarith
            calc α * M.γ / η_fn prev * D
                = (α * M.γ) * (D / η_fn prev) := by ring
              _ ≤ (α * M.γ) * η⁻¹ := mul_le_mul_of_nonneg_left h1 (mul_nonneg hα0.le M.gamma_nonneg)
              _ = α * M.γ * η⁻¹ := by ring
          · change α * M.γ / η_fn prev * D ≤ _
            dsimp only [D]
            rw [hD0, mul_zero]
            positivity
        dsimp only at hlin ⊢
        exact hlin.trans (add_le_add (add_le_add le_rfl hD_le) le_rfl)
    have hexp_mono := expVal_mono_of_le hp_t1 hstep_pt
    have hsplit_exp :
        expVal p_t1 (fun tr ↦
            q * ‖optQ M - expectedAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn c
                  (tr.truncate (Nat.le_succ t))‖ +
              α * M.γ * η⁻¹ +
              α * (match tr with
                | .step prev traj _ =>
                  let Qk := expectedAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn c prev
                  let πk1 := policyMirrorStep mir (η_fn prev) Qk
                    (expectedAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η_fn c prev)
                  ‖expectedStochNoise M (behaviorStateActionDist M πb hErg) πk1 Qk (c t) traj‖)) =
          q * expVal p_t (fun prev ↦
              ‖optQ M - expectedAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn c prev‖) +
            α * M.γ * η⁻¹ +
            α * expVal p_t1 (fun tr ↦ match tr with
              | .step prev traj _ =>
                let Qk := expectedAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn c prev
                let πk1 := policyMirrorStep mir (η_fn prev) Qk
                  (expectedAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η_fn c prev)
                ‖expectedStochNoise M (behaviorStateActionDist M πb hErg) πk1 Qk (c t) traj‖) := by
      rw [expVal_add hp_t1, expVal_add hp_t1, expVal_const hp_t1,
        expVal_mul_left hp_t1, expVal_mul_left hp_t1]
      congr 2
      congr 1
      exact expVal_expectedAdaptiveTracePMF_truncate M mir πb π₀ s₀ (fun _ ↦ α) B η_fn c
        (Nat.le_succ t)
        (fun prev ↦ ‖optQ M - expectedAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn c prev‖)
    have hnoise := expVal_norm_expectedAdaptiveStochNoise_le M mir π₀ s₀ (fun _ ↦ α) B η_fn hErg
      hm hκ hmix (fun _ ↦ ⟨hα0.le, hα1⟩) hB t
    have hcomb : expVal p_t1 (fun tr ↦
          ‖optQ M - expectedAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn c tr‖) ≤
        q * ((q ^ t * (1 - M.γ)⁻¹ + M.γ / (η * (1 - M.γ) * σ_min) +
            α * C₁ * expectedAdaptiveXi M α σ_min B t)) +
          α * M.γ * η⁻¹ + α * (C₁ * Real.sqrt (B t : ℝ)⁻¹) := by
      calc expVal p_t1 (fun tr ↦
              ‖optQ M - expectedAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn c tr‖)
          ≤ q * expVal p_t (fun prev ↦
                ‖optQ M - expectedAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn c prev‖) +
              α * M.γ * η⁻¹ +
              α * expVal p_t1 (fun tr ↦ match tr with
                | .step prev traj _ =>
                  let Qk := expectedAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn c prev
                  let πk1 := policyMirrorStep mir (η_fn prev) Qk
                    (expectedAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η_fn c prev)
                  ‖expectedStochNoise M (behaviorStateActionDist M πb hErg) πk1 Qk (c t) traj‖) :=
            hexp_mono.trans_eq hsplit_exp
        _ ≤ q * (q ^ t * (1 - M.γ)⁻¹ + M.γ / (η * (1 - M.γ) * σ_min) +
              α * C₁ * expectedAdaptiveXi M α σ_min B t) +
            α * M.γ * η⁻¹ + α * (C₁ * Real.sqrt (B t : ℝ)⁻¹) :=
            add_le_add (add_le_add (mul_le_mul_of_nonneg_left ih hq0) le_rfl)
              (mul_le_mul_of_nonneg_left hnoise hα0.le)
    refine hcomb.trans_eq ?_
    have hgeom : q * (M.γ / (η * (1 - M.γ) * σ_min)) + α * M.γ * η⁻¹ =
        M.γ / (η * (1 - M.γ) * σ_min) := by
      dsimp [q]
      field_simp [hη_pos.ne', h1γ.ne', hσ_pos.ne']
      ring
    have hxi : q * (α * C₁ * expectedAdaptiveXi M α σ_min B t) + α * (C₁ * Real.sqrt (B t : ℝ)⁻¹) =
        α * C₁ * expectedAdaptiveXi M α σ_min B (t + 1) := by
      rw [expectedAdaptiveXi_succ]
      dsimp [q]
      ring
    calc q * (q ^ t * (1 - M.γ)⁻¹ + M.γ / (η * (1 - M.γ) * σ_min) +
            α * C₁ * expectedAdaptiveXi M α σ_min B t) +
          α * M.γ * η⁻¹ + α * (C₁ * Real.sqrt (B t : ℝ)⁻¹)
        = (q * q ^ t) * (1 - M.γ)⁻¹ +
            (q * (M.γ / (η * (1 - M.γ) * σ_min)) + α * M.γ * η⁻¹) +
            (q * (α * C₁ * expectedAdaptiveXi M α σ_min B t) +
              α * (C₁ * Real.sqrt (B t : ℝ)⁻¹)) := by ring
      _ = q ^ (t + 1) * (1 - M.γ)⁻¹ + M.γ / (η * (1 - M.γ) * σ_min) +
            α * C₁ * expectedAdaptiveXi M α σ_min B (t + 1) := by
          rw [← pow_succ', hgeom, hxi]

/-- **Theorem `\label{thm:Expected-TD-AC-PMD:adaptive-step-size}`**: last-iterate error bound for
Expected TD-PMD with adaptive step sizes
$\eta_k \ge \eta \|D^{\tilde\pi_k}_{\pi_k}\|_\infty$ ($\eta > 0$), $\alpha_k = \alpha \in (0, 1]$,
and uniform weights $c_t^k = 1 / B_k$ for any $K \ge 1$. -/
theorem expected_td_pmd_adaptive_step_size (M : FiniteMDP S A) (mir : MirrorMap A)
    {πb : S → PMF A} (π₀ : S → PMF A) (hπ₀ : ∀ s, pmfToVec (π₀ s) ∈ mir.rintDom)
    (hExp : HasBehaviorExploration πb) (hErg : (stateTransitionMatrix M πb).IsPrimitive)
    {m κ : ℝ} (hm : 0 < m) (hκ : κ ∈ Set.Ioo (0 : ℝ) 1)
    (hmix : ∀ s : S, ∀ t : ℕ,
      tvDistVec (((stateTransitionMatrix M πb) ^ t) s) (stationaryStateDist M πb hErg) ≤ m * κ ^ t)
    (s₀ : S) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (B : ℕ → ℕ) (hB : ∀ k, 0 < B k)
    (η_fn : ∀ {k : ℕ}, ExpectedTrace S A B k → ℝ)
    (π_tilde : ∀ {k : ℕ}, ExpectedTrace S A B k → S → PMF A)
    (hGreedy : ∀ {k : ℕ} (tr : ExpectedTrace S A B k),
      IsGreedyPolicy
        (expectedAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn (fun j ↦ avgWeight (B j) 1) tr)
        (π_tilde tr))
    {η : ℝ} (hη_pos : 0 < η)
    (hη_adap : ∀ {k : ℕ} (tr : ExpectedTrace S A B k),
      η * maxBregmanDiv mir (π_tilde tr)
        (expectedAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η_fn (fun j ↦ avgWeight (B j) 1) tr) ≤
        η_fn tr)
    {K : ℕ} (hK : 1 ≤ K) :
    let σ_min := minBehaviorSAProb M πb hErg
    let C₁ := Real.sqrt (4 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (1 - M.γ)⁻¹ ^ 2 *
      (1 + m * (1 - κ)⁻¹))
    expVal (expectedAdaptiveTracePMF M mir πb π₀ s₀ (fun _ ↦ α) B η_fn
        (fun j ↦ avgWeight (B j) 1) K)
      (fun tr ↦ ‖optQ M - policyQ M
        (expectedAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η_fn (fun j ↦ avgWeight (B j) 1) tr)‖) ≤
      2 / (α * σ_min * (1 - M.γ) ^ 2) * (1 - (1 - M.γ) * α * σ_min) ^ (K - 1) +
        2 * M.γ / (α * η * (1 - M.γ) ^ 2 * σ_min ^ 2) +
        C₁ / (σ_min * (1 - M.γ)) *
          (expectedAdaptiveXi M α σ_min B K + expectedAdaptiveXi M α σ_min B (K - 1) +
            Real.sqrt (B (K - 1) : ℝ)⁻¹) := by
  intro σ_min C₁
  obtain ⟨K', rfl⟩ := Nat.exists_eq_add_of_le' hK
  simp only [Nat.add_sub_cancel]
  let c := fun j ↦ avgWeight (B j) 1
  let p_K1 := expectedAdaptiveTracePMF M mir πb π₀ s₀ (fun _ ↦ α) B η_fn c (K' + 1)
  let p_K := expectedAdaptiveTracePMF M mir πb π₀ s₀ (fun _ ↦ α) B η_fn c K'
  have hp_K1 : p_K1.support.Finite :=
    finite_support_expectedAdaptiveTracePMF M mir πb π₀ s₀ (fun _ ↦ α) B η_fn c (K' + 1)
  have h1γ : 0 < 1 - M.γ := sub_pos.mpr M.gamma_lt_one
  have hσ_pos : 0 < σ_min := minBehaviorSAProb_pos M hExp hErg
  have hσ_le1 : σ_min ≤ 1 := minBehaviorSAProb_le_one M πb hErg
  have hden_pos : 0 < α * (1 - M.γ) * σ_min := mul_pos (mul_pos hα0 h1γ) hσ_pos
  let q : ℝ := 1 - (1 - M.γ) * α * σ_min
  have hq0 : 0 ≤ q := by
    have h1 : (1 - M.γ) * α ≤ 1 := by nlinarith [M.gamma_nonneg]
    have h2 : (1 - M.γ) * α * σ_min ≤ 1 * 1 := mul_le_mul h1 hσ_le1 hσ_pos.le zero_le_one
    dsimp [q]; linarith
  have hq1 : q ≤ 1 := by
    have : 0 ≤ (1 - M.γ) * α * σ_min := by positivity
    dsimp [q]; linarith
  have hact_pt : ∀ tr : ExpectedTrace S A B (K' + 1),
      ‖optQ M - policyQ M (expectedAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η_fn c tr)‖ ≤
        (α * (1 - M.γ) * σ_min)⁻¹ *
          (‖optQ M - expectedAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn c tr‖ +
            ‖optQ M - expectedAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn c
              (tr.truncate (Nat.le_succ K'))‖ +
            α * (match tr with
              | .step prev traj _ =>
                let Qk := expectedAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn c prev
                let πk1 := policyMirrorStep mir (η_fn prev) Qk
                  (expectedAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η_fn c prev)
                ‖expectedStochNoise M (behaviorStateActionDist M πb hErg)
                  πk1 Qk (c K') traj‖)) := by
    intro tr
    cases tr with
    | step prev traj sEnd =>
      rw [ExpectedTrace.truncate_step_le (le_refl K'), ExpectedTrace.truncate_refl]
      exact expected_linear_actor_convergence_step M mir π₀ hExp hErg s₀ hα0 hα1 B η_fn c
        prev traj sEnd
  have hexp_act : expVal p_K1 (fun tr ↦
        ‖optQ M - policyQ M (expectedAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η_fn c tr)‖) ≤
      (α * (1 - M.γ) * σ_min)⁻¹ *
        (expVal p_K1 (fun tr ↦
            ‖optQ M - expectedAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn c tr‖) +
          expVal p_K (fun prev ↦
            ‖optQ M - expectedAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn c prev‖) +
          α * expVal p_K1 (fun tr ↦ match tr with
            | .step prev traj _ =>
              let Qk := expectedAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn c prev
              let πk1 := policyMirrorStep mir (η_fn prev) Qk
                (expectedAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η_fn c prev)
              ‖expectedStochNoise M (behaviorStateActionDist M πb hErg) πk1 Qk (c K') traj‖)) := by
    refine (expVal_mono_of_le hp_K1 hact_pt).trans_eq ?_
    rw [expVal_mul_left hp_K1, expVal_add hp_K1, expVal_add hp_K1, expVal_mul_left hp_K1]
    congr 2
    congr 1
    exact expVal_expectedAdaptiveTracePMF_truncate M mir πb π₀ s₀ (fun _ ↦ α) B η_fn c
      (Nat.le_succ K')
      (fun prev ↦ ‖optQ M - expectedAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn c prev‖)
  have hQ_K1 := expVal_norm_optQ_sub_expectedAdaptiveQ_le M mir π₀ hπ₀ hExp hErg hm hκ hmix s₀
    hα0 hα1 B hB η_fn π_tilde hGreedy hη_pos hη_adap (K' + 1)
  have hQ_K := expVal_norm_optQ_sub_expectedAdaptiveQ_le M mir π₀ hπ₀ hExp hErg hm hκ hmix s₀
    hα0 hα1 B hB η_fn π_tilde hGreedy hη_pos hη_adap K'
  have hnoise := expVal_norm_expectedAdaptiveStochNoise_le M mir π₀ s₀ (fun _ ↦ α) B η_fn hErg
    hm hκ hmix (fun _ ↦ ⟨hα0.le, hα1⟩) hB K'
  have hpow_le : q ^ (K' + 1) ≤ q ^ K' := by
    rw [pow_succ']
    exact mul_le_of_le_one_left (pow_nonneg hq0 K') hq1
  have hsum_le :
      expVal p_K1 (fun tr ↦
          ‖optQ M - expectedAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn c tr‖) +
        expVal p_K (fun prev ↦
          ‖optQ M - expectedAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn c prev‖) +
        α * expVal p_K1 (fun tr ↦ match tr with
          | .step prev traj _ =>
            let Qk := expectedAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn c prev
            let πk1 := policyMirrorStep mir (η_fn prev) Qk
              (expectedAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η_fn c prev)
            ‖expectedStochNoise M (behaviorStateActionDist M πb hErg) πk1 Qk (c K') traj‖) ≤
      (2 * q ^ K' * (1 - M.γ)⁻¹ + 2 * (M.γ / (η * (1 - M.γ) * σ_min))) +
        α * C₁ * (expectedAdaptiveXi M α σ_min B (K' + 1) +
          expectedAdaptiveXi M α σ_min B K' + Real.sqrt (B K' : ℝ)⁻¹) := by
    have h1 : q ^ (K' + 1) * (1 - M.γ)⁻¹ ≤ q ^ K' * (1 - M.γ)⁻¹ :=
      mul_le_mul_of_nonneg_right hpow_le (inv_nonneg.mpr h1γ.le)
    have h2 := mul_le_mul_of_nonneg_left hnoise hα0.le
    dsimp only [p_K1, p_K, c, σ_min, C₁] at hQ_K1 hQ_K hnoise ⊢
    linarith
  have hscaled := hexp_act.trans (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hden_pos.le))
  refine hscaled.trans_eq ?_
  dsimp only [q]
  field_simp [hα0.ne', h1γ.ne', hσ_pos.ne', hη_pos.ne']

end AdaptiveConvergence

end Papers.arxiv_2512_24056
