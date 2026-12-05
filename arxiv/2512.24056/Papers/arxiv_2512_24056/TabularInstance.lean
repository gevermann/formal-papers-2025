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

public import Papers.arxiv_2512_24056.ExpectedConstant
public import Papers.arxiv_2512_24056.BatchQLearning
public import Papers.arxiv_2512_24056.ApproxConstant
public import Papers.arxiv_2512_24056.ApproxAdaptive

/-!
# Canonical Adaptive Step-Size Schedules and Tabular MDP Benchmark Instantiation

Constructs canonical adaptive step-size schedules for **Expected TD-PMD**, **Approximate TD-PMD**,
and **Euclidean TD-PQA / Batch Q-learning**, and verifies joint intended-domain satisfiability of
all assumptions and main convergence theorems of *Policy Mirror Descent with Temporal Difference
Learning: Sample Complexity under Online Markov Data* (`arXiv:2512.24056v1`) on a concrete
non-degenerate 2-state, 2-action discounted MDP (`tabularBenchmarkMDP : FiniteMDP (Fin 2) (Fin 2)`)
under both negative-entropy (**TD-NPG**) and squared-$\ell_2$ (**TD-PQA**) mirror maps.

## Main declarations

- **Canonical adaptive step-size schedules**:
  `canonicalExpectedAdaptiveEta`, `canonicalApproxAdaptiveEta`, `canonicalEuclideanBatchQEta`.
- **Non-degenerate 2-state, 2-action benchmark MDP**:
  `tabularBenchmarkMDP`, `tabularBehaviorPolicy`, `tabularInitPolicy`, `tabularOptPolicy`,
  `isOptimalPolicy_tabularOptPolicy`, `isPrimitive_tabularStateTransition`,
  `isPrimitive_tabularCompTransition`, `geom_mixing_tabularStateTransition`,
  `geom_mixing_tabularCompTransition`.
- **Joint convergence instantiations**:
  `tabular_joint_td_npg_convergence` (instantiating
  `\label{thm:Expected-TD-AC-PMD:constant-step-size}`, and
  `\label{thm:Approximated-TD-AC-PMD:adaptive-step-size}` for TD-NPG) and
  `tabular_joint_td_pqa_and_batch_q_convergence` (instantiating all four main theorems together
  with `\label{pro:Expected-TD-AC-PMD:equivalence}` and `\label{cor:batch-Q-learning}` for TD-PQA
  and Batch Q-learning).
-/

public section

namespace Papers.arxiv_2512_24056

open scoped BigOperators ENNReal Matrix NNReal Topology
open Finset ProbabilityTheory Set

/-! ### 1. Canonical Adaptive Step-Size Schedules -/

section CanonicalAdaptiveSchedules

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
variable [DecidableEq S] [DecidableEq A]

private noncomputable def canonicalExpectedAdaptiveAux
    (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A) (s₀ : S)
    (α : ℕ → ℝ) (B : ℕ → ℕ) (c : ∀ k, Fin (B k) → ℝ) (η : ℝ) :
    ∀ {k : ℕ}, ExpectedTrace S A B k → (S × A → ℝ) × (S → PMF A) × S × ℝ
  | 0, .init =>
    (0, π₀, s₀, η * maxBregmanDiv mir (greedyPolicy (0 : S × A → ℝ)) π₀)
  | k + 1, .step prev traj sEnd =>
    let st := canonicalExpectedAdaptiveAux M mir π₀ s₀ α B c η prev
    let π_next := policyMirrorStep mir st.2.2.2 st.1 st.2.1
    let Q_next := expectedCriticStep M (α k) (c k) st.1 π_next traj
    (Q_next, π_next, sEnd, η * maxBregmanDiv mir (greedyPolicy Q_next) π_next)

/-- Canonical adaptive step-size schedule $\eta_k = \eta \|D^{\tilde\pi_k}_{\pi_k}\|_\infty$ for
**Expected TD-PMD**, with greedy target
policy $\tilde\pi_k = \mathrm{greedyPolicy}\ Q^k$. -/
noncomputable def canonicalExpectedAdaptiveEta
    (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A) (s₀ : S)
    (α : ℕ → ℝ) (B : ℕ → ℕ) (c : ∀ k, Fin (B k) → ℝ) (η : ℝ)
    {k : ℕ} (tr : ExpectedTrace S A B k) : ℝ :=
  (canonicalExpectedAdaptiveAux M mir π₀ s₀ α B c η tr).2.2.2

private lemma expectedAdaptiveQ_and_Pi_canonicalExpectedAdaptiveEta
    (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A) (s₀ : S)
    (α : ℕ → ℝ) (B : ℕ → ℕ) (c : ∀ k, Fin (B k) → ℝ) (η : ℝ) :
    ∀ {k : ℕ} (tr : ExpectedTrace S A B k),
      expectedAdaptiveQ M mir π₀ s₀ α B
        (canonicalExpectedAdaptiveEta M mir π₀ s₀ α B c η) c tr =
        (canonicalExpectedAdaptiveAux M mir π₀ s₀ α B c η tr).1 ∧
      expectedAdaptivePi M mir π₀ s₀ α B
        (canonicalExpectedAdaptiveEta M mir π₀ s₀ α B c η) c tr =
        (canonicalExpectedAdaptiveAux M mir π₀ s₀ α B c η tr).2.1
  | 0, .init => ⟨rfl, rfl⟩
  | k + 1, .step prev traj sEnd => by
    obtain ⟨ihQ, ihPi⟩ :=
      expectedAdaptiveQ_and_Pi_canonicalExpectedAdaptiveEta M mir π₀ s₀ α B c η prev
    let η_fn : ∀ {j : ℕ}, ExpectedTrace S A B j → ℝ :=
      canonicalExpectedAdaptiveEta M mir π₀ s₀ α B c η
    refine ⟨?_, ?_⟩
    · change expectedCriticStep M (α k) (c k)
          (expectedAdaptiveQ M mir π₀ s₀ α B η_fn c prev)
          (policyMirrorStep mir (η_fn prev)
            (expectedAdaptiveQ M mir π₀ s₀ α B η_fn c prev)
            (expectedAdaptivePi M mir π₀ s₀ α B η_fn c prev)) traj = _
      rw [ihQ, ihPi]
      rfl
    · change policyMirrorStep mir (η_fn prev)
          (expectedAdaptiveQ M mir π₀ s₀ α B η_fn c prev)
          (expectedAdaptivePi M mir π₀ s₀ α B η_fn c prev) = _
      rw [ihQ, ihPi]
      rfl

/-- `canonicalExpectedAdaptiveEta` satisfies the exact equality
$\eta_k = \eta \|D^{\tilde\pi_k}_{\pi_k}\|_\infty$ along every `ExpectedTrace`. -/
lemma canonicalExpectedAdaptiveEta_eq
    (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A) (s₀ : S)
    (α : ℕ → ℝ) (B : ℕ → ℕ) (c : ∀ k, Fin (B k) → ℝ) (η : ℝ)
    {k : ℕ} (tr : ExpectedTrace S A B k) :
    canonicalExpectedAdaptiveEta M mir π₀ s₀ α B c η tr =
      η * maxBregmanDiv mir
        (greedyPolicy (expectedAdaptiveQ M mir π₀ s₀ α B
          (canonicalExpectedAdaptiveEta M mir π₀ s₀ α B c η) c tr))
        (expectedAdaptivePi M mir π₀ s₀ α B
          (canonicalExpectedAdaptiveEta M mir π₀ s₀ α B c η) c tr) := by
  obtain ⟨hQ, hPi⟩ :=
    expectedAdaptiveQ_and_Pi_canonicalExpectedAdaptiveEta M mir π₀ s₀ α B c η tr
  rw [hQ, hPi]
  cases tr <;> rfl

private noncomputable def canonicalApproxAdaptiveAux
    (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A) (s₀ : S)
    (α : ℕ → ℝ) (B : ℕ → ℕ) (c : ∀ k, Fin (B k) → ℝ) (η : ℝ) :
    ∀ {k : ℕ}, ApproxTrace S A B k → (S × A → ℝ) × (S → PMF A) × S × ℝ
  | 0, .init =>
    (0, π₀, s₀, η * maxBregmanDiv mir (greedyPolicy (0 : S × A → ℝ)) π₀)
  | k + 1, .step prev traj sEnd =>
    let st := canonicalApproxAdaptiveAux M mir π₀ s₀ α B c η prev
    let π_next := policyMirrorStep mir st.2.2.2 st.1 st.2.1
    let Q_next := approxCriticStep M (α k) (c k) st.1 traj
    (Q_next, π_next, sEnd, η * maxBregmanDiv mir (greedyPolicy Q_next) π_next)

/-- Canonical adaptive step-size schedule $\eta_k = \eta \|D^{\tilde\pi_k}_{\pi_k}\|_\infty$ for
**Approximate TD-PMD**, with greedy
target policy $\tilde\pi_k = \mathrm{greedyPolicy}\ Q^k$. -/
noncomputable def canonicalApproxAdaptiveEta
    (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A) (s₀ : S)
    (α : ℕ → ℝ) (B : ℕ → ℕ) (c : ∀ k, Fin (B k) → ℝ) (η : ℝ)
    {k : ℕ} (tr : ApproxTrace S A B k) : ℝ :=
  (canonicalApproxAdaptiveAux M mir π₀ s₀ α B c η tr).2.2.2

private lemma approxAdaptiveQ_and_Pi_canonicalApproxAdaptiveEta
    (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A) (s₀ : S)
    (α : ℕ → ℝ) (B : ℕ → ℕ) (c : ∀ k, Fin (B k) → ℝ) (η : ℝ) :
    ∀ {k : ℕ} (tr : ApproxTrace S A B k),
      approxAdaptiveQ M mir π₀ s₀ α B
        (canonicalApproxAdaptiveEta M mir π₀ s₀ α B c η) c tr =
        (canonicalApproxAdaptiveAux M mir π₀ s₀ α B c η tr).1 ∧
      approxAdaptivePi M mir π₀ s₀ α B
        (canonicalApproxAdaptiveEta M mir π₀ s₀ α B c η) c tr =
        (canonicalApproxAdaptiveAux M mir π₀ s₀ α B c η tr).2.1
  | 0, .init => ⟨approxAdaptiveQ_init .., approxAdaptivePi_init ..⟩
  | k + 1, .step prev traj sEnd => by
    obtain ⟨ihQ, ihPi⟩ :=
      approxAdaptiveQ_and_Pi_canonicalApproxAdaptiveEta M mir π₀ s₀ α B c η prev
    refine ⟨?_, ?_⟩
    · rw [approxAdaptiveQ_step, ihQ]
      rfl
    · rw [approxAdaptivePi_step, ihQ, ihPi]
      rfl

/-- `canonicalApproxAdaptiveEta` satisfies the exact equality
$\eta_k = \eta \|D^{\tilde\pi_k}_{\pi_k}\|_\infty$ along every `ApproxTrace`. -/
lemma canonicalApproxAdaptiveEta_eq
    (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A) (s₀ : S)
    (α : ℕ → ℝ) (B : ℕ → ℕ) (c : ∀ k, Fin (B k) → ℝ) (η : ℝ)
    {k : ℕ} (tr : ApproxTrace S A B k) :
    canonicalApproxAdaptiveEta M mir π₀ s₀ α B c η tr =
      η * maxBregmanDiv mir
        (greedyPolicy (approxAdaptiveQ M mir π₀ s₀ α B
          (canonicalApproxAdaptiveEta M mir π₀ s₀ α B c η) c tr))
        (approxAdaptivePi M mir π₀ s₀ α B
          (canonicalApproxAdaptiveEta M mir π₀ s₀ α B c η) c tr) := by
  obtain ⟨hQ, hPi⟩ :=
    approxAdaptiveQ_and_Pi_canonicalApproxAdaptiveEta M mir π₀ s₀ α B c η tr
  rw [hQ, hPi]
  cases tr <;> rfl

/-- Canonical finite-threshold step-size schedule
$\eta_k = 2 \max_{s \in \mathcal{S}} (\Delta_s(Q^k))^{-1}$ realizing the exact Batch Q-learning
equivalence of Proposition `\label{pro:Expected-TD-AC-PMD:equivalence}`. -/
noncomputable def canonicalEuclideanBatchQEta
    (M : FiniteMDP S A) (s₀ : S) (α : ℕ → ℝ) (B : ℕ → ℕ) (c : ∀ k, Fin (B k) → ℝ)
    {k : ℕ} (tr : ExpectedTrace S A B k) : ℝ :=
  2 * Finset.univ.sup' Finset.univ_nonempty (invActionValueGap (batchQQ M s₀ α B c tr))

lemma le_canonicalEuclideanBatchQEta
    (M : FiniteMDP S A) (π₀ : S → PMF A) (s₀ : S)
    (α : ℕ → ℝ) (B : ℕ → ℕ) (c : ∀ k, Fin (B k) → ℝ) :
    ∀ {k : ℕ} (tr : ExpectedTrace S A B k),
      2 * Finset.univ.sup' Finset.univ_nonempty
        (invActionValueGap
          (expectedAdaptiveQ M (euclideanMirrorMap A) π₀ s₀ α B
            (canonicalEuclideanBatchQEta M s₀ α B c) c tr)) ≤
        canonicalEuclideanBatchQEta M s₀ α B c tr := by
  let η_fn : ∀ {k : ℕ}, ExpectedTrace S A B k → ℝ :=
    canonicalEuclideanBatchQEta M s₀ α B c
  have hQ : ∀ {k : ℕ} (tr : ExpectedTrace S A B k),
      expectedAdaptiveQ M (euclideanMirrorMap A) π₀ s₀ α B η_fn c tr =
      batchQQ M s₀ α B c tr := by
    intro k tr
    induction tr with
    | init => rfl
    | @step j prev traj sEnd ih =>
      have hstep_prev :
          2 * Finset.univ.sup' Finset.univ_nonempty
            (invActionValueGap
              (expectedAdaptiveQ M (euclideanMirrorMap A) π₀ s₀ α B η_fn c prev)) ≤
            η_fn prev := by
        rw [ih]; exact le_rfl
      have hGr : IsGreedyPolicy
          (expectedAdaptiveQ M (euclideanMirrorMap A) π₀ s₀ α B η_fn c prev)
          (policyMirrorStep (euclideanMirrorMap A) (η_fn prev)
            (expectedAdaptiveQ M (euclideanMirrorMap A) π₀ s₀ α B η_fn c prev)
            (expectedAdaptivePi M (euclideanMirrorMap A) π₀ s₀ α B η_fn c prev)) :=
        isGreedyPolicy_policyMirrorStep_euclidean_of_stepsize _ hstep_prev
      change expectedCriticStep M (α j) (c j)
          (expectedAdaptiveQ M (euclideanMirrorMap A) π₀ s₀ α B η_fn c prev)
          (policyMirrorStep (euclideanMirrorMap A) (η_fn prev)
            (expectedAdaptiveQ M (euclideanMirrorMap A) π₀ s₀ α B η_fn c prev)
            (expectedAdaptivePi M (euclideanMirrorMap A) π₀ s₀ α B η_fn c prev)) traj =
        batchQCriticStep M (α j) (c j) (batchQQ M s₀ α B c prev) traj
      rw [expectedCriticStep_eq_batchQCriticStep_of_isGreedyPolicy M (α j) (c j) hGr traj, ih]
  intro k tr
  change 2 * Finset.univ.sup' Finset.univ_nonempty
      (invActionValueGap (expectedAdaptiveQ M (euclideanMirrorMap A) π₀ s₀ α B η_fn c tr)) ≤
    η_fn tr
  rw [hQ tr]
  exact le_rfl

end CanonicalAdaptiveSchedules

/-! ### 2. Concrete 2-State, 2-Action Discounted MDP Benchmark -/

section TabularBenchmark

private noncomputable def twoPointPMF (p₀ p₁ : ℝ≥0∞) (h : p₀ + p₁ = 1) : PMF (Fin 2) :=
  PMF.ofFintype (fun i : Fin 2 ↦ if i = 0 then p₀ else p₁) (by
    rw [Fin.sum_univ_two]; simpa using h)

private lemma twoPointPMF_toReal_zero (p₀ p₁ : ℝ≥0∞) (h : p₀ + p₁ = 1) :
    (twoPointPMF p₀ p₁ h 0).toReal = p₀.toReal := by
  simp [twoPointPMF, PMF.ofFintype_apply]

private lemma twoPointPMF_toReal_one (p₀ p₁ : ℝ≥0∞) (h : p₀ + p₁ = 1) :
    (twoPointPMF p₀ p₁ h 1).toReal = p₁.toReal := by
  simp [twoPointPMF, PMF.ofFintype_apply]

private lemma three_quarters_add_quarter : (3 / 4 : ℝ≥0∞) + 1 / 4 = 1 := by
  have h4 : (4 : ℝ≥0∞) ≠ 0 := by norm_num
  have h4t : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h31 : (3 : ℝ≥0∞) + 1 = 4 := by norm_num
  rw [ENNReal.div_add_div_same, h31]
  exact ENNReal.div_self h4 h4t

private lemma quarter_add_three_quarters : (1 / 4 : ℝ≥0∞) + 3 / 4 = 1 := by
  rw [add_comm]
  exact three_quarters_add_quarter

private lemma half_add_half : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := by
  simpa [one_div] using ENNReal.inv_two_add_inv_two

private lemma two_thirds_add_third : (2 / 3 : ℝ≥0∞) + 1 / 3 = 1 := by
  have h3 : (3 : ℝ≥0∞) ≠ 0 := by norm_num
  have h3t : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h21 : (2 : ℝ≥0∞) + 1 = 3 := by norm_num
  rw [ENNReal.div_add_div_same, h21]
  exact ENNReal.div_self h3 h3t

private lemma third_add_two_thirds : (1 / 3 : ℝ≥0∞) + 2 / 3 = 1 := by
  rw [add_comm]
  exact two_thirds_add_third

/-- Non-degenerate 2-state, 2-action discounted MDP with state-and-action-dependent transitions
($P(s' \mid s, a) \in \{1/4, 1/2, 3/4\}$), non-constant rewards $r(s, a) \in \{0, 1/4, 3/4, 1\}$,
and discount factor $\gamma = 1 / 2$. -/
noncomputable def tabularBenchmarkMDP : FiniteMDP (Fin 2) (Fin 2) where
  P s a :=
    if a = 0 then
      if s = 0 then twoPointPMF (3 / 4) (1 / 4) three_quarters_add_quarter
      else twoPointPMF (1 / 4) (3 / 4) quarter_add_three_quarters
    else twoPointPMF (1 / 2) (1 / 2) half_add_half
  r s a :=
    if s = 0 then (if a = 0 then 1 else 1 / 4)
    else (if a = 0 then 3 / 4 else 0)
  γ := 1 / 2
  r_nonneg s a := by fin_cases s <;> fin_cases a <;> norm_num
  r_le_one s a := by fin_cases s <;> fin_cases a <;> norm_num
  gamma_nonneg := by norm_num
  gamma_lt_one := by norm_num

private lemma tabularBenchmarkMDP_P_ge_quarter (s a s' : Fin 2) :
    (1 / 4 : ℝ) ≤ (tabularBenchmarkMDP.P s a s').toReal := by
  dsimp only [tabularBenchmarkMDP]
  fin_cases s <;> fin_cases a <;> fin_cases s' <;>
    simp [twoPointPMF, PMF.ofFintype_apply] <;> norm_num

private lemma stateTransitionMatrix_tabular_ge_quarter (π : Fin 2 → PMF (Fin 2)) (s s' : Fin 2) :
    (1 / 4 : ℝ) ≤ stateTransitionMatrix tabularBenchmarkMDP π s s' := by
  rw [stateTransitionMatrix_apply]
  calc (1 / 4 : ℝ) = (∑ a : Fin 2, (π s a).toReal) * (1 / 4) := by
        rw [PMF.sum_toReal_eq_one, one_mul]
    _ = ∑ a : Fin 2, (π s a).toReal * (1 / 4) := Finset.sum_mul ..
    _ ≤ ∑ a : Fin 2, (π s a).toReal * (tabularBenchmarkMDP.P s a s').toReal :=
        Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left (tabularBenchmarkMDP_P_ge_quarter s a s') ENNReal.toReal_nonneg

private lemma compStateTransitionMatrix_tabular_ge_quarter (πb π : Fin 2 → PMF (Fin 2))
    (s s' : Fin 2) :
    (1 / 4 : ℝ) ≤ compStateTransitionMatrix tabularBenchmarkMDP πb π s s' := by
  rw [compStateTransitionMatrix_def, Matrix.mul_apply]
  have hrow := (isStochasticMatrix_stateTransitionMatrix tabularBenchmarkMDP πb).row_sum s
  have hnn := (isStochasticMatrix_stateTransitionMatrix tabularBenchmarkMDP πb).nonneg s
  calc (1 / 4 : ℝ) = (∑ x : Fin 2, stateTransitionMatrix tabularBenchmarkMDP πb s x) * (1 / 4) := by
        rw [hrow, one_mul]
    _ = ∑ x : Fin 2, stateTransitionMatrix tabularBenchmarkMDP πb s x * (1 / 4) :=
        Finset.sum_mul ..
    _ ≤ ∑ x : Fin 2, stateTransitionMatrix tabularBenchmarkMDP πb s x *
          stateTransitionMatrix tabularBenchmarkMDP π x s' :=
        Finset.sum_le_sum fun x _ ↦
          mul_le_mul_of_nonneg_left (stateTransitionMatrix_tabular_ge_quarter π x s') (hnn x)

/-- State-dependent exploratory behavior policy $\pi_b$ on `tabularBenchmarkMDP`, assigning
$(2/3, 1/3)$ at state $0$ and $(1/3, 2/3)$ at state $1$. -/
noncomputable def tabularBehaviorPolicy : Fin 2 → PMF (Fin 2) :=
  fun s ↦ if s = 0 then twoPointPMF (2 / 3) (1 / 3) two_thirds_add_third
  else twoPointPMF (1 / 3) (2 / 3) third_add_two_thirds

/-- Interior initial policy $\pi_0(a \mid s) = 1 / 2$ on `tabularBenchmarkMDP`. -/
noncomputable def tabularInitPolicy : Fin 2 → PMF (Fin 2) :=
  fun _ ↦ twoPointPMF (1 / 2) (1 / 2) half_add_half

/-- Deterministic optimal policy $\pi^*(s) = \delta_0$ on `tabularBenchmarkMDP`. -/
noncomputable def tabularOptPolicy : Fin 2 → PMF (Fin 2) :=
  fun _ ↦ PMF.pure 0

/-- Initial state distribution $\mu = (1 / 2, 1 / 2)$ on `Fin 2`. -/
noncomputable def tabularInitStateDist : Fin 2 → ℝ := fun _ ↦ 1 / 2

lemma isProbDist_tabularInitStateDist : IsProbDist tabularInitStateDist :=
  ⟨fun _ ↦ by norm_num [tabularInitStateDist],
   by norm_num [tabularInitStateDist, Fin.sum_univ_two]⟩

lemma hasBehaviorExploration_tabularBehaviorPolicy :
    HasBehaviorExploration tabularBehaviorPolicy := by
  intro s a
  dsimp only [tabularBehaviorPolicy]
  fin_cases s <;> fin_cases a <;>
    simp [twoPointPMF, PMF.ofFintype_apply]

lemma tabularInitPolicy_mem_rintDom_negEntropy (s : Fin 2) :
    pmfToVec (tabularInitPolicy s) ∈ (negEntropyMirrorMap (Fin 2)).rintDom := by
  intro a
  dsimp only [tabularInitPolicy, pmfToVec_apply]
  fin_cases a <;> simp [twoPointPMF, PMF.ofFintype_apply]

lemma tabularInitPolicy_mem_rintDom_euclidean (s : Fin 2) :
    pmfToVec (tabularInitPolicy s) ∈ (euclideanMirrorMap (Fin 2)).rintDom :=
  trivial

lemma isPrimitive_tabularStateTransition :
    (stateTransitionMatrix tabularBenchmarkMDP tabularBehaviorPolicy).IsPrimitive := by
  refine ⟨(isStochasticMatrix_stateTransitionMatrix _ _).nonneg, ⟨1, Nat.one_pos, fun i j ↦ ?_⟩⟩
  rw [pow_one]
  exact lt_of_lt_of_le (by norm_num) (stateTransitionMatrix_tabular_ge_quarter _ i j)

lemma isPrimitive_tabularCompTransition :
    ∀ π' : Fin 2 → PMF (Fin 2),
      (compStateTransitionMatrix tabularBenchmarkMDP tabularBehaviorPolicy π').IsPrimitive := by
  intro π'
  refine ⟨(isStochasticMatrix_compStateTransitionMatrix _ _ _).nonneg,
    ⟨1, Nat.one_pos, fun i j ↦ ?_⟩⟩
  rw [pow_one]
  exact lt_of_lt_of_le (by norm_num) (compStateTransitionMatrix_tabular_ge_quarter _ π' i j)

private lemma geom_mixing_of_entry_ge_quarter {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : IsStochasticMatrix P) (hge : ∀ i j : Fin 2, (1 / 4 : ℝ) ≤ P i j)
    {ν : Fin 2 → ℝ} (hν_prob : IsProbDist ν) (hν_stat : IsStationaryMeasure P ν)
    (s : Fin 2) (t : ℕ) :
    tvDistVec ((P ^ t) s) ν ≤ (1 : ℝ) * (1 / 2 : ℝ) ^ t := by
  have hrow_prob : ∀ n : ℕ, IsProbDist ((P ^ n) s) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun j ↦ ?_, ?_⟩
      · simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
      · simp [pow_zero, Matrix.one_apply]
    | succ n ih =>
      have heq : (P ^ (n + 1)) s = ((P ^ n) s) ᵥ* P := by
        ext j; simp [pow_succ, Matrix.mul_apply, Matrix.vecMul, dotProduct]
      rw [heq]
      exact hP.vecMul_isProbDist ih
  induction t with
  | zero =>
    simpa using tvDistVec_le_one (hrow_prob 0) hν_prob
  | succ t ih =>
    have heq : (P ^ (t + 1)) s = ((P ^ t) s) ᵥ* P := by
      ext j; simp [pow_succ, Matrix.mul_apply, Matrix.vecMul, dotProduct]
    rw [heq, ← hν_stat]
    have hcontr := tvDistVec_vecMul_le_of_entry_ge hP hge
      ((hrow_prob t).sum_eq_one.trans hν_prob.sum_eq_one.symm)
    have hcard : (1 - (Fintype.card (Fin 2) : ℝ) * (1 / 4)) = (1 / 2 : ℝ) := by norm_num
    rw [hcard] at hcontr
    calc tvDistVec (((P ^ t) s) ᵥ* P) (ν ᵥ* P)
        ≤ (1 / 2 : ℝ) * tvDistVec ((P ^ t) s) ν := hcontr
      _ ≤ (1 / 2 : ℝ) * ((1 : ℝ) * (1 / 2 : ℝ) ^ t) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (1 : ℝ) * (1 / 2 : ℝ) ^ (t + 1) := by rw [pow_succ']; ring

lemma geom_mixing_tabularStateTransition (s : Fin 2) (t : ℕ) :
    tvDistVec (((stateTransitionMatrix tabularBenchmarkMDP tabularBehaviorPolicy) ^ t) s)
      (stationaryStateDist tabularBenchmarkMDP tabularBehaviorPolicy
        isPrimitive_tabularStateTransition) ≤ (1 : ℝ) * (1 / 2 : ℝ) ^ t :=
  geom_mixing_of_entry_ge_quarter
    (isStochasticMatrix_stateTransitionMatrix _ _)
    (stateTransitionMatrix_tabular_ge_quarter _)
    (isProbDist_stationaryStateDist _ _ _)
    (isStationaryMeasure_stationaryStateDist _ _ _) s t

lemma geom_mixing_tabularCompTransition (π' : Fin 2 → PMF (Fin 2)) (s : Fin 2) (t : ℕ) :
    tvDistVec (((compStateTransitionMatrix tabularBenchmarkMDP tabularBehaviorPolicy π') ^ t) s)
      (stationaryCompDist tabularBenchmarkMDP tabularBehaviorPolicy
        isPrimitive_tabularCompTransition π') ≤ (1 : ℝ) * (1 / 2 : ℝ) ^ t :=
  geom_mixing_of_entry_ge_quarter
    (isStochasticMatrix_compStateTransitionMatrix _ _ _)
    (compStateTransitionMatrix_tabular_ge_quarter _ π')
    (isProbDist_stationaryCompDist _ _ _ π')
    (isStationaryMeasure_stationaryCompDist _ _ _ π') s t

lemma policyV_tabularOptPolicy :
    policyV tabularBenchmarkMDP tabularOptPolicy =
      fun s : Fin 2 ↦ if s = 0 then (23 / 12 : ℝ) else 19 / 12 := by
  symm
  refine policyV_unique tabularBenchmarkMDP tabularOptPolicy ?_
  ext s
  rw [bellmanVOp_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases s <;>
    simp [tabularOptPolicy, tabularBenchmarkMDP, twoPointPMF, PMF.ofFintype_apply] <;>
    norm_num

lemma isOptimalPolicy_tabularOptPolicy :
    IsOptimalPolicy tabularBenchmarkMDP tabularOptPolicy := by
  have hQ_fix : optBellmanQOp tabularBenchmarkMDP
      (policyQ tabularBenchmarkMDP tabularOptPolicy) =
      policyQ tabularBenchmarkMDP tabularOptPolicy := by
    ext ⟨s, a⟩
    have hsup : ∀ x : Fin 2,
        Finset.univ.sup' Finset.univ_nonempty
          (fun b : Fin 2 ↦ policyQ tabularBenchmarkMDP tabularOptPolicy (x, b)) =
        max (policyQ tabularBenchmarkMDP tabularOptPolicy (x, 0))
          (policyQ tabularBenchmarkMDP tabularOptPolicy (x, 1)) := fun x ↦
      le_antisymm
        (Finset.sup'_le _ _ fun b _ ↦ by
          fin_cases b <;> [exact le_max_left _ _; exact le_max_right _ _])
        (max_le (Finset.le_sup' (fun b : Fin 2 ↦ policyQ _ _ (x, b)) (Finset.mem_univ 0))
          (Finset.le_sup' (fun b : Fin 2 ↦ policyQ _ _ (x, b)) (Finset.mem_univ 1)))
    rw [optBellmanQOp_apply, Fin.sum_univ_two, hsup 0, hsup 1]
    simp only [policyQ_apply, policyV_tabularOptPolicy, Fin.sum_univ_two]
    fin_cases s <;> fin_cases a <;>
      simp [tabularBenchmarkMDP, twoPointPMF, PMF.ofFintype_apply] <;>
      norm_num
  have hQ_eq : policyQ tabularBenchmarkMDP tabularOptPolicy = optQ tabularBenchmarkMDP :=
    optQ_unique tabularBenchmarkMDP hQ_fix
  rw [isOptimalPolicy_def]
  ext s
  rw [policyV_eq_sum_policyQ, optV_eq_sup_optQ, hQ_eq]
  have hsup : Finset.univ.sup' Finset.univ_nonempty
        (fun a : Fin 2 ↦ optQ tabularBenchmarkMDP (s, a)) =
      max (optQ tabularBenchmarkMDP (s, 0)) (optQ tabularBenchmarkMDP (s, 1)) :=
    le_antisymm
      (Finset.sup'_le _ _ fun b _ ↦ by
        fin_cases b <;> [exact le_max_left _ _; exact le_max_right _ _])
      (max_le (Finset.le_sup' (fun b : Fin 2 ↦ optQ _ (s, b)) (Finset.mem_univ 0))
        (Finset.le_sup' (fun b : Fin 2 ↦ optQ _ (s, b)) (Finset.mem_univ 1)))
  rw [hsup, ← hQ_eq, Fin.sum_univ_two]
  simp only [policyQ_apply, policyV_tabularOptPolicy, Fin.sum_univ_two]
  fin_cases s <;>
    simp [tabularOptPolicy, tabularBenchmarkMDP, twoPointPMF, PMF.ofFintype_apply] <;>
    norm_num

end TabularBenchmark

/-! ### 3. Joint Intended-Domain Instantiations of All Main Theorems -/

section JointConvergenceInstantiation

/-- **Joint TD-NPG convergence on `tabularBenchmarkMDP`**: simultaneously instantiates
Theorem `\label{thm:Expected-TD-AC-PMD:constant-step-size}`,
Theorem `\label{thm:Expected-TD-AC-PMD:adaptive-step-size}`,
Theorem `\label{thm:Approximated-TD-AC-PMD:constant-step-size}` (verbatim uncurtailed form with
$m = 1 \ge 1$), and Theorem `\label{thm:Approximated-TD-AC-PMD:adaptive-step-size}` on the
non-degenerate 2-state, 2-action MDP `tabularBenchmarkMDP` with `negEntropyMirrorMap (Fin 2)`
($p = 1$, $\lambda = 1$). -/
theorem tabular_joint_td_npg_convergence {K : ℕ} (hK : 1 ≤ K) {B : ℕ} (hB : 0 < B) :
    let M := tabularBenchmarkMDP
    let mir := negEntropyMirrorMap (Fin 2)
    let πb := tabularBehaviorPolicy
    let π₀ := tabularInitPolicy
    let π_star := tabularOptPolicy
    let μ := tabularInitStateDist
    let hErg_exp := isPrimitive_tabularStateTransition
    let hErg_comp := isPrimitive_tabularCompTransition
    let σ_b := minBehaviorSAProb M πb hErg_exp
    let σ_c := minCompSAProb M πb hErg_comp
    let D₀ := maxBregmanDiv mir π_star π₀
    let α : ℝ := 1 / 2
    let ϑ : ℝ := 1 / 4
    let m : ℝ := 1
    let κ : ℝ := 1 / 2
    let L := (Fintype.card (Fin 2) : ℝ) * ((Int.ceil (Real.log m⁻¹ / Real.log κ) : ℝ) + (1 - κ)⁻¹)
    let η_exp := Real.sqrt (α * 1 * σ_b ^ 2 * (1 - M.γ) ^ 4 * D₀ /
      (6 * (Fintype.card (Fin 2) : ℝ) ^ 2 * ((K : ℝ) + 1)))
    let η_app := Real.sqrt (α * 1 * σ_c ^ 2 * (1 - M.γ) ^ 4 * D₀ /
      ((6 + 4 * L) * (Fintype.card (Fin 2) : ℝ) ^ 2 * ((K : ℝ) + 1)))
    let B_seq : ℕ → ℕ := fun _ ↦ B
    let c_unif : ∀ j, Fin (B_seq j) → ℝ := fun j ↦ avgWeight (B_seq j) 1
    let η_fn_exp : ∀ {k : ℕ}, ExpectedTrace (Fin 2) (Fin 2) B_seq k → ℝ :=
      canonicalExpectedAdaptiveEta M mir π₀ 0 (fun _ ↦ α) B_seq c_unif 1
    let η_fn_app : ∀ {k : ℕ}, ApproxTrace (Fin 2) (Fin 2) B_seq k → ℝ :=
      canonicalApproxAdaptiveEta M mir π₀ 0 (fun _ ↦ α) B_seq c_unif 1
    let C₁ := Real.sqrt (4 * (Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 2) : ℝ) *
      (1 - M.γ)⁻¹ ^ 2 * (1 + m * (1 - κ)⁻¹))
    0 < D₀ ∧
    (expVal (expectedTracePMF M mir πb π₀ 0 (fun _ ↦ α) (fun _ ↦ η_exp) (fun _ ↦ B)
        (fun _ ↦ avgWeight B ϑ) K) (fun t ↦
      expVal (uniformPMF (Fin (K + 1))) (fun k ↦
        dotProduct μ (optV M -
          policyV M (expectedPi M mir π₀ 0 (fun _ ↦ α) (fun _ ↦ η_exp) (fun _ ↦ B)
            (fun _ ↦ avgWeight B ϑ) (t.truncate (Nat.le_of_lt_succ k.2)))))) ≤
      ((K : ℝ) + 1)⁻¹ * (3 / (α * σ_b * (1 - M.γ) ^ 3)) +
      2 / Real.sqrt ((K : ℝ) + 1) *
        Real.sqrt (6 * (Fintype.card (Fin 2) : ℝ) ^ 2 * D₀ /
          (α * 1 * σ_b ^ 2 * (1 - M.γ) ^ 6)) +
      2 / (σ_b * (1 - M.γ) ^ 2) * errorControlPsi M.γ B ϑ m κ) ∧
    (expVal (expectedAdaptiveTracePMF M mir πb π₀ 0 (fun _ ↦ α) B_seq η_fn_exp c_unif K)
        (fun tr ↦ ‖optQ M - policyQ M
          (expectedAdaptivePi M mir π₀ 0 (fun _ ↦ α) B_seq η_fn_exp c_unif tr)‖) ≤
      2 / (α * σ_b * (1 - M.γ) ^ 2) * (1 - (1 - M.γ) * α * σ_b) ^ (K - 1) +
        2 * M.γ / (α * 1 * (1 - M.γ) ^ 2 * σ_b ^ 2) +
        C₁ / (σ_b * (1 - M.γ)) *
          (expectedAdaptiveXi M α σ_b B_seq K + expectedAdaptiveXi M α σ_b B_seq (K - 1) +
            Real.sqrt (B_seq (K - 1) : ℝ)⁻¹)) ∧
    (expVal (approxTracePMF M mir πb π₀ 0 (fun _ ↦ α) (fun _ ↦ η_app) (fun _ ↦ B)
        (fun _ ↦ avgWeight B ϑ) K) (fun t ↦
      expVal (uniformPMF (Fin (K + 1))) (fun k ↦
        dotProduct μ (optV M -
          policyV M (approxPi M mir π₀ 0 (fun _ ↦ α) (fun _ ↦ η_app) (fun _ ↦ B)
            (fun _ ↦ avgWeight B ϑ) (t.truncate (Nat.le_of_lt_succ k.2)))))) ≤
      ((K : ℝ) + 1)⁻¹ * (3 / (α * σ_c * (1 - M.γ) ^ 3)) +
      2 / Real.sqrt ((K : ℝ) + 1) *
        Real.sqrt ((6 + 4 * L) * (Fintype.card (Fin 2) : ℝ) ^ 2 * D₀ /
          (α * 1 * σ_c ^ 2 * (1 - M.γ) ^ 6)) +
      2 / (σ_c * (1 - M.γ) ^ 2) * errorControlPsi M.γ B ϑ m κ) ∧
    (expVal (approxAdaptiveTracePMF M mir πb π₀ 0 (fun _ ↦ α) B_seq η_fn_app c_unif K)
        (fun tr ↦ ‖optQ M - policyQ M
          (approxAdaptivePi M mir π₀ 0 (fun _ ↦ α) B_seq η_fn_app c_unif tr)‖) ≤
      2 / (α * σ_c * (1 - M.γ) ^ 2) * (1 - (1 - M.γ) * α * σ_c) ^ (K - 1) +
        2 * M.γ / (α * 1 * (1 - M.γ) ^ 2 * σ_c ^ 2) +
        C₁ / (σ_c * (1 - M.γ)) *
          ((B_seq (K - 1) : ℝ)⁻¹.sqrt + approxAdaptiveXi M πb hErg_comp α B_seq K +
            approxAdaptiveXi M πb hErg_comp α B_seq (K - 1))) := by
  intro M mir πb π₀ π_star μ hErg_exp hErg_comp σ_b σ_c D₀ α ϑ m κ L η_exp η_app
    B_seq c_unif η_fn_exp η_fn_app C₁
  have hMir := isStronglyConvex_negEntropyMirrorMap (Fin 2)
  have hExp := hasBehaviorExploration_tabularBehaviorPolicy
  have hπ₀ := tabularInitPolicy_mem_rintDom_negEntropy
  have hOpt := isOptimalPolicy_tabularOptPolicy
  have hμ := isProbDist_tabularInitStateDist
  have hne : pmfToVec (π_star 0) ≠ pmfToVec (π₀ 0) := by
    intro heq
    have h0 := congrFun heq 0
    simp [π_star, π₀, tabularOptPolicy, tabularInitPolicy, pmfToVec_apply,
      twoPointPMF, PMF.ofFintype_apply] at h0
  have hD₀_pos : 0 < D₀ :=
    lt_of_lt_of_le (bregmanDiv_pos_of_ne mir (pmfToVec_mem_simplex _)
      ⟨hπ₀ 0, pmfToVec_mem_simplex _⟩ hne) (le_maxBregmanDiv mir π_star π₀ 0)
  refine ⟨hD₀_pos, ?_, ?_, ?_, ?_⟩
  · exact expected_td_pmd_constant_step_size M hMir π₀ hπ₀ hExp hErg_exp zero_lt_one
      ⟨by norm_num, by norm_num⟩ geom_mixing_tabularStateTransition 0 (by norm_num) (by norm_num)
      hB (by norm_num) (by norm_num) π_star hOpt hμ K
  · exact expected_td_pmd_adaptive_step_size M mir π₀ hπ₀ hExp hErg_exp zero_lt_one
      ⟨by norm_num, by norm_num⟩ geom_mixing_tabularStateTransition 0 (by norm_num) (by norm_num)
      B_seq (fun _ ↦ hB) η_fn_exp
      (fun tr ↦ greedyPolicy (expectedAdaptiveQ M mir π₀ 0 (fun _ ↦ α) B_seq η_fn_exp c_unif tr))
      (fun _ ↦ isGreedyPolicy_greedyPolicy _) zero_lt_one
      (fun tr ↦ (canonicalExpectedAdaptiveEta_eq M mir π₀ 0 (fun _ ↦ α) B_seq c_unif 1 tr).ge) hK
  · exact approx_td_pmd_constant_step_size_of_one_le M hMir π₀ hπ₀ hExp hErg_comp le_rfl
      ⟨by norm_num, by norm_num⟩ geom_mixing_tabularCompTransition 0 (by norm_num) (by norm_num)
      hB (by norm_num) (by norm_num) π_star hOpt hμ K
  · exact approx_td_pmd_adaptive_step_size M mir π₀ hπ₀ hExp hErg_comp zero_lt_one
      ⟨by norm_num, by norm_num⟩ geom_mixing_tabularCompTransition 0 (by norm_num) (by norm_num)
      B_seq (fun _ ↦ hB) η_fn_app
      (fun tr ↦ greedyPolicy (approxAdaptiveQ M mir π₀ 0 (fun _ ↦ α) B_seq η_fn_app c_unif tr))
      (fun _ ↦ isGreedyPolicy_greedyPolicy _) zero_lt_one
      (fun tr ↦ (canonicalApproxAdaptiveEta_eq M mir π₀ 0 (fun _ ↦ α) B_seq c_unif 1 tr).ge) hK

/-- **Joint TD-PQA and Batch Q-learning convergence on `tabularBenchmarkMDP`**: simultaneously
instantiates Theorems `\label{thm:Expected-TD-AC-PMD:constant-step-size}`, and
`\label{thm:Approximated-TD-AC-PMD:adaptive-step-size}`, Proposition
`\label{pro:Expected-TD-AC-PMD:equivalence}`, and Corollary `\label{cor:batch-Q-learning}` on
`tabularBenchmarkMDP` with `euclideanMirrorMap (Fin 2)` ($p = 2$, $\lambda = 1$). -/
theorem tabular_joint_td_pqa_and_batch_q_convergence {K : ℕ} (hK : 1 ≤ K) {B : ℕ} (hB : 0 < B) :
    let M := tabularBenchmarkMDP
    let mir := euclideanMirrorMap (Fin 2)
    let πb := tabularBehaviorPolicy
    let π₀ := tabularInitPolicy
    let π_star := tabularOptPolicy
    let μ := tabularInitStateDist
    let hErg_exp := isPrimitive_tabularStateTransition
    let hErg_comp := isPrimitive_tabularCompTransition
    let σ_b := minBehaviorSAProb M πb hErg_exp
    let σ_c := minCompSAProb M πb hErg_comp
    let D₀ := maxBregmanDiv mir π_star π₀
    let α : ℝ := 1 / 2
    let ϑ : ℝ := 1 / 4
    let m : ℝ := 1
    let κ : ℝ := 1 / 2
    let L := (Fintype.card (Fin 2) : ℝ) * ((Int.ceil (Real.log m⁻¹ / Real.log κ) : ℝ) + (1 - κ)⁻¹)
    let η_exp := Real.sqrt (α * 1 * σ_b ^ 2 * (1 - M.γ) ^ 4 * D₀ /
      (6 * (Fintype.card (Fin 2) : ℝ) ^ 2 * ((K : ℝ) + 1)))
    let η_app := Real.sqrt (α * 1 * σ_c ^ 2 * (1 - M.γ) ^ 4 * D₀ /
      ((6 + 4 * L) * (Fintype.card (Fin 2) : ℝ) ^ 2 * ((K : ℝ) + 1)))
    let B_seq : ℕ → ℕ := fun _ ↦ B
    let c_unif : ∀ j, Fin (B_seq j) → ℝ := fun j ↦ avgWeight (B_seq j) 1
    let η_fn_q : ∀ {k : ℕ}, ExpectedTrace (Fin 2) (Fin 2) B_seq k → ℝ :=
      canonicalEuclideanBatchQEta M 0 (fun _ ↦ α) B_seq c_unif
    let η_fn_exp : ∀ {k : ℕ}, ExpectedTrace (Fin 2) (Fin 2) B_seq k → ℝ :=
      canonicalExpectedAdaptiveEta M mir π₀ 0 (fun _ ↦ α) B_seq c_unif 1
    let η_fn_app : ∀ {k : ℕ}, ApproxTrace (Fin 2) (Fin 2) B_seq k → ℝ :=
      canonicalApproxAdaptiveEta M mir π₀ 0 (fun _ ↦ α) B_seq c_unif 1
    let C₁ := Real.sqrt (4 * (Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 2) : ℝ) *
      (1 - M.γ)⁻¹ ^ 2 * (1 + m * (1 - κ)⁻¹))
    ((expectedAdaptiveTracePMF M mir πb π₀ 0 (fun _ ↦ α) B_seq η_fn_q c_unif K).map
        (expectedAdaptiveQ M mir π₀ 0 (fun _ ↦ α) B_seq η_fn_q c_unif) =
      (batchQTracePMF M πb 0 (fun _ ↦ α) B_seq c_unif K).map
        (batchQQ M 0 (fun _ ↦ α) B_seq c_unif)) ∧
    (expVal (batchQTracePMF M πb 0 (fun _ ↦ α) B_seq c_unif K)
        (fun tr ↦ ‖optQ M - batchQQ M 0 (fun _ ↦ α) B_seq c_unif tr‖) ≤
      (1 - M.γ)⁻¹ * (1 - (1 - M.γ) * α * σ_b) ^ K +
        α * C₁ * expectedAdaptiveXi M α σ_b B_seq K) ∧
    (expVal (expectedTracePMF M mir πb π₀ 0 (fun _ ↦ α) (fun _ ↦ η_exp) (fun _ ↦ B)
        (fun _ ↦ avgWeight B ϑ) K) (fun t ↦
      expVal (uniformPMF (Fin (K + 1))) (fun k ↦
        dotProduct μ (optV M -
          policyV M (expectedPi M mir π₀ 0 (fun _ ↦ α) (fun _ ↦ η_exp) (fun _ ↦ B)
            (fun _ ↦ avgWeight B ϑ) (t.truncate (Nat.le_of_lt_succ k.2)))))) ≤
      ((K : ℝ) + 1)⁻¹ * (3 / (α * σ_b * (1 - M.γ) ^ 3)) +
      2 / Real.sqrt ((K : ℝ) + 1) *
        Real.sqrt (6 * (Fintype.card (Fin 2) : ℝ) ^ 2 * D₀ /
          (α * 1 * σ_b ^ 2 * (1 - M.γ) ^ 6)) +
      2 / (σ_b * (1 - M.γ) ^ 2) * errorControlPsi M.γ B ϑ m κ) ∧
    (expVal (expectedAdaptiveTracePMF M mir πb π₀ 0 (fun _ ↦ α) B_seq η_fn_exp c_unif K)
        (fun tr ↦ ‖optQ M - policyQ M
          (expectedAdaptivePi M mir π₀ 0 (fun _ ↦ α) B_seq η_fn_exp c_unif tr)‖) ≤
      2 / (α * σ_b * (1 - M.γ) ^ 2) * (1 - (1 - M.γ) * α * σ_b) ^ (K - 1) +
        2 * M.γ / (α * 1 * (1 - M.γ) ^ 2 * σ_b ^ 2) +
        C₁ / (σ_b * (1 - M.γ)) *
          (expectedAdaptiveXi M α σ_b B_seq K + expectedAdaptiveXi M α σ_b B_seq (K - 1) +
            Real.sqrt (B_seq (K - 1) : ℝ)⁻¹)) ∧
    (expVal (approxTracePMF M mir πb π₀ 0 (fun _ ↦ α) (fun _ ↦ η_app) (fun _ ↦ B)
        (fun _ ↦ avgWeight B ϑ) K) (fun t ↦
      expVal (uniformPMF (Fin (K + 1))) (fun k ↦
        dotProduct μ (optV M -
          policyV M (approxPi M mir π₀ 0 (fun _ ↦ α) (fun _ ↦ η_app) (fun _ ↦ B)
            (fun _ ↦ avgWeight B ϑ) (t.truncate (Nat.le_of_lt_succ k.2)))))) ≤
      ((K : ℝ) + 1)⁻¹ * (3 / (α * σ_c * (1 - M.γ) ^ 3)) +
      2 / Real.sqrt ((K : ℝ) + 1) *
        Real.sqrt ((6 + 4 * L) * (Fintype.card (Fin 2) : ℝ) ^ 2 * D₀ /
          (α * 1 * σ_c ^ 2 * (1 - M.γ) ^ 6)) +
      2 / (σ_c * (1 - M.γ) ^ 2) * errorControlPsi M.γ B ϑ m κ) ∧
    (expVal (approxAdaptiveTracePMF M mir πb π₀ 0 (fun _ ↦ α) B_seq η_fn_app c_unif K)
        (fun tr ↦ ‖optQ M - policyQ M
          (approxAdaptivePi M mir π₀ 0 (fun _ ↦ α) B_seq η_fn_app c_unif tr)‖) ≤
      2 / (α * σ_c * (1 - M.γ) ^ 2) * (1 - (1 - M.γ) * α * σ_c) ^ (K - 1) +
        2 * M.γ / (α * 1 * (1 - M.γ) ^ 2 * σ_c ^ 2) +
        C₁ / (σ_c * (1 - M.γ)) *
          ((B_seq (K - 1) : ℝ)⁻¹.sqrt + approxAdaptiveXi M πb hErg_comp α B_seq K +
            approxAdaptiveXi M πb hErg_comp α B_seq (K - 1))) := by
  intro M mir πb π₀ π_star μ hErg_exp hErg_comp σ_b σ_c D₀ α ϑ m κ L η_exp η_app
    B_seq c_unif η_fn_q η_fn_exp η_fn_app C₁
  have hMir := isStronglyConvex_euclideanMirrorMap (Fin 2)
  have hExp := hasBehaviorExploration_tabularBehaviorPolicy
  have hπ₀ := tabularInitPolicy_mem_rintDom_euclidean
  have hOpt := isOptimalPolicy_tabularOptPolicy
  have hμ := isProbDist_tabularInitStateDist
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact map_expectedAdaptiveQ_eq_map_batchQQ_of_stepsize M πb π₀ 0 (fun _ ↦ α) B_seq
      η_fn_q c_unif (le_canonicalEuclideanBatchQEta M π₀ 0 (fun _ ↦ α) B_seq c_unif) K
  · exact batch_q_learning_convergence M hExp hErg_exp zero_lt_one ⟨by norm_num, by norm_num⟩
      geom_mixing_tabularStateTransition 0 (by norm_num) (by norm_num) B_seq (fun _ ↦ hB) K
  · exact expected_td_pmd_constant_step_size M hMir π₀ hπ₀ hExp hErg_exp zero_lt_one
      ⟨by norm_num, by norm_num⟩ geom_mixing_tabularStateTransition 0 (by norm_num) (by norm_num)
      hB (by norm_num) (by norm_num) π_star hOpt hμ K
  · exact expected_td_pmd_adaptive_step_size M mir π₀ hπ₀ hExp hErg_exp zero_lt_one
      ⟨by norm_num, by norm_num⟩ geom_mixing_tabularStateTransition 0 (by norm_num) (by norm_num)
      B_seq (fun _ ↦ hB) η_fn_exp
      (fun tr ↦ greedyPolicy (expectedAdaptiveQ M mir π₀ 0 (fun _ ↦ α) B_seq η_fn_exp c_unif tr))
      (fun _ ↦ isGreedyPolicy_greedyPolicy _) zero_lt_one
      (fun tr ↦ (canonicalExpectedAdaptiveEta_eq M mir π₀ 0 (fun _ ↦ α) B_seq c_unif 1 tr).ge) hK
  · exact approx_td_pmd_constant_step_size_of_one_le M hMir π₀ hπ₀ hExp hErg_comp le_rfl
      ⟨by norm_num, by norm_num⟩ geom_mixing_tabularCompTransition 0 (by norm_num) (by norm_num)
      hB (by norm_num) (by norm_num) π_star hOpt hμ K
  · exact approx_td_pmd_adaptive_step_size M mir π₀ hπ₀ hExp hErg_comp zero_lt_one
      ⟨by norm_num, by norm_num⟩ geom_mixing_tabularCompTransition 0 (by norm_num) (by norm_num)
      B_seq (fun _ ↦ hB) η_fn_app
      (fun tr ↦ greedyPolicy (approxAdaptiveQ M mir π₀ 0 (fun _ ↦ α) B_seq η_fn_app c_unif tr))
      (fun _ ↦ isGreedyPolicy_greedyPolicy _) zero_lt_one
      (fun tr ↦ (canonicalApproxAdaptiveEta_eq M mir π₀ 0 (fun _ ↦ α) B_seq c_unif 1 tr).ge) hK

end JointConvergenceInstantiation

end Papers.arxiv_2512_24056
