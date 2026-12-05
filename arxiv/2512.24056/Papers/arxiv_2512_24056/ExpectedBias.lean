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
# Stochastic Bias Decomposition for Expected TD-PMD

Formalizes the stochastic bias decomposition and initial
bias bound from Section 3.1 of *Policy Mirror Descent with
Temporal Difference Learning: Sample Complexity under Online Markov Data* (`arXiv:2512.24056v1`).

## Source correspondence

- `manuscript.tex`:
  - Lemma `\label{lem:decomposition of bias}`: `expected_bias_decomposition`.
  - Eq. `\label{eq:expected-B0k-bound}`: `abs_expectedBiasB_zero_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_24056

open scoped BigOperators ENNReal Matrix NNReal Topology
open Finset ProbabilityTheory Set


section ExpectedConstantSection

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
variable [DecidableEq S] [DecidableEq A]

omit [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] [DecidableEq S] [DecidableEq A] in
/-- Extract the batch trajectory from a non-initial `ExpectedTrace`. -/
def expectedLastTraj {B : ℕ → ℕ} :
    ∀ {m : ℕ}, ExpectedTrace S A B (m + 1) → Fin (B m) → S × A × S
  | _, .step _ traj _ => traj

omit [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] [DecidableEq S] [DecidableEq A] in
lemma expectedLastTraj_step {B : ℕ → ℕ} {m : ℕ} (prev : ExpectedTrace S A B m)
    (traj : Fin (B m) → S × A × S) (sEnd : S) :
    expectedLastTraj (.step prev traj sEnd) = traj := rfl

omit [Fintype S] [Nonempty S] in
lemma expectedPi_init_eq (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A)
    (s₀ : S) (α η : ℕ → ℝ) (B : ℕ → ℕ) (c : ∀ m, Fin (B m) → ℝ) :
    expectedPi M mir π₀ s₀ α η B c .init = π₀ := rfl

omit [Fintype S] [Nonempty S] in
lemma expectedQ_init_eq (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A)
    (s₀ : S) (α η : ℕ → ℝ) (B : ℕ → ℕ) (c : ∀ m, Fin (B m) → ℝ) :
    expectedQ M mir π₀ s₀ α η B c .init = 0 := rfl

omit [Fintype S] [Nonempty S] in
lemma expectedQ_step_eq (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A)
    (s₀ : S) (α η : ℕ → ℝ) (B : ℕ → ℕ) (c : ∀ m, Fin (B m) → ℝ)
    {m : ℕ} (prev : ExpectedTrace S A B m) (traj : Fin (B m) → S × A × S) (sEnd : S) :
    expectedQ M mir π₀ s₀ α η B c (.step prev traj sEnd) =
      expectedCriticStep M (α m) (c m) (expectedQ M mir π₀ s₀ α η B c prev)
        (policyMirrorStep mir (η m) (expectedQ M mir π₀ s₀ α η B c prev)
          (expectedPi M mir π₀ s₀ α η B c prev)) traj := rfl

omit [Fintype S] [Nonempty S] in
lemma expectedPi_step_eq (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A)
    (s₀ : S) (α η : ℕ → ℝ) (B : ℕ → ℕ) (c : ∀ m, Fin (B m) → ℝ)
    {m : ℕ} (prev : ExpectedTrace S A B m) (traj : Fin (B m) → S × A × S) (sEnd : S) :
    expectedPi M mir π₀ s₀ α η B c (.step prev traj sEnd) =
      policyMirrorStep mir (η m) (expectedQ M mir π₀ s₀ α η B c prev)
        (expectedPi M mir π₀ s₀ α η B c prev) := rfl

omit [Fintype S] [Nonempty S] in
lemma expectedPi_mem_rintDom (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A)
    (hπ₀ : ∀ s, pmfToVec (π₀ s) ∈ mir.rintDom) (s₀ : S) (α η : ℕ → ℝ) (B : ℕ → ℕ)
    (c : ∀ m, Fin (B m) → ℝ) :
    ∀ {k : ℕ} (t : ExpectedTrace S A B k) (s : S),
      pmfToVec (expectedPi M mir π₀ s₀ α η B c t s) ∈ mir.rintDom := by
  intro k t
  induction t with
  | init => exact hπ₀
  | @step m prev traj sEnd _ =>
    intro s
    rw [expectedPi_step_eq, pmfToVec_policyMirrorStep]
    exact (pmdUpdate_mem_rintDom mir (η m) _ _).1

omit [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] [DecidableEq S] [DecidableEq A] in
private lemma dotProduct_transpose_mulVec {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℝ) (u : I → ℝ) (v : J → ℝ) :
    dotProduct (Aᵀ *ᵥ u) v = dotProduct u (A *ᵥ v) := by
  rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

/-- Bias decomposition term $B_j^{(k)} = \langle ((A_j)^{k-j})^\top J_s(\pi^* - \pi_j),
Q^{\pi_j} - Q^j \rangle$ along an `ExpectedTrace` of length $k$. -/
noncomputable def expectedBiasB (M : FiniteMDP S A) (mir : MirrorMap A)
    (πb π₀ : S → PMF A) (hErg : (stateTransitionMatrix M πb).IsPrimitive)
    (s₀ : S) (α η : ℝ) (B : ℕ → ℕ) (c : ∀ m, Fin (B m) → ℝ)
    (π_star : S → PMF A) (s : S) {k j : ℕ} (hj : j ≤ k)
    (t : ExpectedTrace S A B k) : ℝ :=
  let σ := behaviorStateActionDist M πb hErg
  let tj := t.truncate hj
  let πj := expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c tj
  let Qj := expectedQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c tj
  let Aj := weightedBellmanMatrix M σ α πj
  dotProduct ((Aj ^ (k - j))ᵀ *ᵥ (stateSliceIdemMat s *ᵥ (policyProb π_star - policyProb πj)))
    (policyQ M πj - Qj)

lemma expectedBiasB_def (M : FiniteMDP S A) (mir : MirrorMap A)
    (πb π₀ : S → PMF A) (hErg : (stateTransitionMatrix M πb).IsPrimitive)
    (s₀ : S) (α η : ℝ) (B : ℕ → ℕ) (c : ∀ m, Fin (B m) → ℝ)
    (π_star : S → PMF A) (s : S) {k j : ℕ} (hj : j ≤ k) (t : ExpectedTrace S A B k) :
    expectedBiasB M mir πb π₀ hErg s₀ α η B c π_star s hj t =
      dotProduct (((weightedBellmanMatrix M (behaviorStateActionDist M πb hErg) α
          (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c (t.truncate hj))) ^ (k - j))ᵀ *ᵥ
        (stateSliceIdemMat s *ᵥ (policyProb π_star -
          policyProb (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c (t.truncate hj)))))
        (policyQ M (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c (t.truncate hj)) -
          expectedQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c (t.truncate hj)) := rfl

/-- Bias decomposition term $C_{j+1}^{(k)} = \langle ((A_{j+1})^{k-j})^\top J_s(\pi^* -
\pi_{j+1}), Q^{\pi_{j+1}} - Q^{\pi_j} \rangle$ (with index `j : Fin k` for step $j+1$). -/
noncomputable def expectedBiasC (M : FiniteMDP S A) (mir : MirrorMap A)
    (πb π₀ : S → PMF A) (hErg : (stateTransitionMatrix M πb).IsPrimitive)
    (s₀ : S) (α η : ℝ) (B : ℕ → ℕ) (c : ∀ m, Fin (B m) → ℝ)
    (π_star : S → PMF A) (s : S) {k : ℕ} (j : Fin k)
    (t : ExpectedTrace S A B k) : ℝ :=
  let σ := behaviorStateActionDist M πb hErg
  let t_prev := t.truncate (Nat.le_of_lt j.2)
  let t_curr := t.truncate (Nat.succ_le_of_lt j.2)
  let π_prev := expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_prev
  let π_curr := expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_curr
  let A_curr := weightedBellmanMatrix M σ α π_curr
  dotProduct
    ((A_curr ^ (k - j.1))ᵀ *ᵥ (stateSliceIdemMat s *ᵥ (policyProb π_star - policyProb π_curr)))
    (policyQ M π_curr - policyQ M π_prev)

lemma expectedBiasC_def (M : FiniteMDP S A) (mir : MirrorMap A)
    (πb π₀ : S → PMF A) (hErg : (stateTransitionMatrix M πb).IsPrimitive)
    (s₀ : S) (α η : ℝ) (B : ℕ → ℕ) (c : ∀ m, Fin (B m) → ℝ)
    (π_star : S → PMF A) (s : S) {k : ℕ} (j : Fin k) (t : ExpectedTrace S A B k) :
    expectedBiasC M mir πb π₀ hErg s₀ α η B c π_star s j t =
      dotProduct (((weightedBellmanMatrix M (behaviorStateActionDist M πb hErg) α
          (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
            (t.truncate (Nat.succ_le_of_lt j.2)))) ^ (k - j.1))ᵀ *ᵥ
        (stateSliceIdemMat s *ᵥ (policyProb π_star -
          policyProb (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
            (t.truncate (Nat.succ_le_of_lt j.2))))))
        (policyQ M (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
            (t.truncate (Nat.succ_le_of_lt j.2))) -
          policyQ M (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
            (t.truncate (Nat.le_of_lt j.2)))) := rfl

/-- Bias decomposition term $D_{j+1}^{(k)} = \langle ((A_{j+1})^{k-j})^\top J_s(\pi_j -
\pi_{j+1}), Q^{\pi_j} - Q^j \rangle$ (with index `j : Fin k` for step $j+1$). -/
noncomputable def expectedBiasD (M : FiniteMDP S A) (mir : MirrorMap A)
    (πb π₀ : S → PMF A) (hErg : (stateTransitionMatrix M πb).IsPrimitive)
    (s₀ : S) (α η : ℝ) (B : ℕ → ℕ) (c : ∀ m, Fin (B m) → ℝ)
    (s : S) {k : ℕ} (j : Fin k)
    (t : ExpectedTrace S A B k) : ℝ :=
  let σ := behaviorStateActionDist M πb hErg
  let t_prev := t.truncate (Nat.le_of_lt j.2)
  let t_curr := t.truncate (Nat.succ_le_of_lt j.2)
  let π_prev := expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_prev
  let Q_prev := expectedQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_prev
  let π_curr := expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_curr
  let A_curr := weightedBellmanMatrix M σ α π_curr
  dotProduct
    ((A_curr ^ (k - j.1))ᵀ *ᵥ (stateSliceIdemMat s *ᵥ (policyProb π_prev - policyProb π_curr)))
    (policyQ M π_prev - Q_prev)

lemma expectedBiasD_def (M : FiniteMDP S A) (mir : MirrorMap A)
    (πb π₀ : S → PMF A) (hErg : (stateTransitionMatrix M πb).IsPrimitive)
    (s₀ : S) (α η : ℝ) (B : ℕ → ℕ) (c : ∀ m, Fin (B m) → ℝ)
    (s : S) {k : ℕ} (j : Fin k) (t : ExpectedTrace S A B k) :
    expectedBiasD M mir πb π₀ hErg s₀ α η B c s j t =
      dotProduct (((weightedBellmanMatrix M (behaviorStateActionDist M πb hErg) α
          (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
            (t.truncate (Nat.succ_le_of_lt j.2)))) ^ (k - j.1))ᵀ *ᵥ
        (stateSliceIdemMat s *ᵥ (policyProb (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
            (t.truncate (Nat.le_of_lt j.2))) -
          policyProb (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
            (t.truncate (Nat.succ_le_of_lt j.2))))))
        (policyQ M (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
            (t.truncate (Nat.le_of_lt j.2))) -
          expectedQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
            (t.truncate (Nat.le_of_lt j.2))) := rfl

/-- Bias decomposition term $E_{j+1}^{(k)} = \langle ((A_{j+1})^{k-j} - (A_j)^{k-j})^\top
J_s(\pi^* - \pi_j), Q^{\pi_j} - Q^j \rangle$ (with index `j : Fin k` for step $j+1$). -/
noncomputable def expectedBiasE (M : FiniteMDP S A) (mir : MirrorMap A)
    (πb π₀ : S → PMF A) (hErg : (stateTransitionMatrix M πb).IsPrimitive)
    (s₀ : S) (α η : ℝ) (B : ℕ → ℕ) (c : ∀ m, Fin (B m) → ℝ)
    (π_star : S → PMF A) (s : S) {k : ℕ} (j : Fin k)
    (t : ExpectedTrace S A B k) : ℝ :=
  let σ := behaviorStateActionDist M πb hErg
  let t_prev := t.truncate (Nat.le_of_lt j.2)
  let t_curr := t.truncate (Nat.succ_le_of_lt j.2)
  let π_prev := expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_prev
  let Q_prev := expectedQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_prev
  let π_curr := expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_curr
  let A_prev := weightedBellmanMatrix M σ α π_prev
  let A_curr := weightedBellmanMatrix M σ α π_curr
  dotProduct
    (((A_curr ^ (k - j.1) - A_prev ^ (k - j.1)))ᵀ *ᵥ
      (stateSliceIdemMat s *ᵥ (policyProb π_star - policyProb π_prev)))
    (policyQ M π_prev - Q_prev)

lemma expectedBiasE_def (M : FiniteMDP S A) (mir : MirrorMap A)
    (πb π₀ : S → PMF A) (hErg : (stateTransitionMatrix M πb).IsPrimitive)
    (s₀ : S) (α η : ℝ) (B : ℕ → ℕ) (c : ∀ m, Fin (B m) → ℝ)
    (π_star : S → PMF A) (s : S) {k : ℕ} (j : Fin k) (t : ExpectedTrace S A B k) :
    expectedBiasE M mir πb π₀ hErg s₀ α η B c π_star s j t =
      dotProduct (((weightedBellmanMatrix M (behaviorStateActionDist M πb hErg) α
          (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
            (t.truncate (Nat.succ_le_of_lt j.2))) ^ (k - j.1) -
          weightedBellmanMatrix M (behaviorStateActionDist M πb hErg) α
          (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
            (t.truncate (Nat.le_of_lt j.2))) ^ (k - j.1)))ᵀ *ᵥ
        (stateSliceIdemMat s *ᵥ (policyProb π_star -
          policyProb (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
            (t.truncate (Nat.le_of_lt j.2))))))
        (policyQ M (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
            (t.truncate (Nat.le_of_lt j.2))) -
          expectedQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
            (t.truncate (Nat.le_of_lt j.2))) := rfl

/-- Bias decomposition stochastic-noise term $F_{j+1}^{(k)} = \langle ((A_{j+1})^{k-j-1})^\top
J_s(\pi^* - \pi_{j+1}), \alpha \bar\omega_j \rangle$ (with index `j : Fin k` for step $j+1$).
-/
noncomputable def expectedBiasF (M : FiniteMDP S A) (mir : MirrorMap A)
    (πb π₀ : S → PMF A) (hErg : (stateTransitionMatrix M πb).IsPrimitive)
    (s₀ : S) (α η : ℝ) (B : ℕ → ℕ) (c : ∀ m, Fin (B m) → ℝ)
    (π_star : S → PMF A) (s : S) {k : ℕ} (j : Fin k)
    (t : ExpectedTrace S A B k) : ℝ :=
  let σ := behaviorStateActionDist M πb hErg
  let t_prev := t.truncate (Nat.le_of_lt j.2)
  let t_curr := t.truncate (Nat.succ_le_of_lt j.2)
  let π_curr := expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_curr
  let Q_prev := expectedQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_prev
  let A_curr := weightedBellmanMatrix M σ α π_curr
  let traj := expectedLastTraj t_curr
  dotProduct
    ((A_curr ^ (k - (j.1 + 1)))ᵀ *ᵥ
      (stateSliceIdemMat s *ᵥ (policyProb π_star - policyProb π_curr)))
    (α • expectedStochNoise M σ π_curr Q_prev (c j.1) traj)

lemma expectedBiasF_def (M : FiniteMDP S A) (mir : MirrorMap A)
    (πb π₀ : S → PMF A) (hErg : (stateTransitionMatrix M πb).IsPrimitive)
    (s₀ : S) (α η : ℝ) (B : ℕ → ℕ) (c : ∀ m, Fin (B m) → ℝ)
    (π_star : S → PMF A) (s : S) {k : ℕ} (j : Fin k) (t : ExpectedTrace S A B k) :
    expectedBiasF M mir πb π₀ hErg s₀ α η B c π_star s j t =
      dotProduct (((weightedBellmanMatrix M (behaviorStateActionDist M πb hErg) α
          (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
            (t.truncate (Nat.succ_le_of_lt j.2)))) ^ (k - (j.1 + 1)))ᵀ *ᵥ
        (stateSliceIdemMat s *ᵥ (policyProb π_star -
          policyProb (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
            (t.truncate (Nat.succ_le_of_lt j.2))))))
        (α • expectedStochNoise M (behaviorStateActionDist M πb hErg)
          (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
            (t.truncate (Nat.succ_le_of_lt j.2)))
          (expectedQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
            (t.truncate (Nat.le_of_lt j.2)))
          (c j.1) (expectedLastTraj (t.truncate (Nat.succ_le_of_lt j.2)))) := rfl

private lemma expected_bias_pathwise_step_eq (M : FiniteMDP S A) (mir : MirrorMap A)
    (πb π₀ : S → PMF A) (hErg : (stateTransitionMatrix M πb).IsPrimitive)
    (s₀ : S) (α η : ℝ) (B : ℕ → ℕ) (c : ∀ m, Fin (B m) → ℝ)
    (π_star : S → PMF A) (s : S) {k : ℕ} (t : ExpectedTrace S A B k) (j : Fin k) :
    expectedBiasB M mir πb π₀ hErg s₀ α η B c π_star s (Nat.succ_le_of_lt j.2) t -
      expectedBiasB M mir πb π₀ hErg s₀ α η B c π_star s (Nat.le_of_lt j.2) t =
      expectedBiasC M mir πb π₀ hErg s₀ α η B c π_star s j t +
      expectedBiasD M mir πb π₀ hErg s₀ α η B c s j t +
      expectedBiasE M mir πb π₀ hErg s₀ α η B c π_star s j t -
      expectedBiasF M mir πb π₀ hErg s₀ α η B c π_star s j t := by
  let σ := behaviorStateActionDist M πb hErg
  let t_prev := t.truncate (Nat.le_of_lt j.2)
  let t_curr := t.truncate (Nat.succ_le_of_lt j.2)
  let π_prev := expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_prev
  let Q_prev := expectedQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_prev
  let π_curr := expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_curr
  let Q_curr := expectedQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_curr
  let A_prev := weightedBellmanMatrix M σ α π_prev
  let A_curr := weightedBellmanMatrix M σ α π_curr
  have hQ_curr_eq : Q_curr =
      weightedBellmanOp M σ α π_curr Q_prev +
        α • expectedStochNoise M σ π_curr Q_prev (c j.1) (expectedLastTraj t_curr) := by
    cases ht : t_curr with
    | step prev traj sEnd =>
      have hprev : t_prev = prev := by
        dsimp only [t_prev]
        rw [← ExpectedTrace.truncate_trans (Nat.le_succ j.1) (Nat.succ_le_of_lt j.2) t]
        change t_curr.truncate (Nat.le_succ j.1) = prev
        rw [ht, ExpectedTrace.truncate_step_le (le_refl j.1), ExpectedTrace.truncate_refl]
      have hπ_prev_eq : π_curr = policyMirrorStep mir η
          (expectedQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c prev)
          (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c prev) := by
        change expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_curr = _
        rw [ht, expectedPi_step_eq]
      change expectedQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_curr = _
      rw [ht, expectedQ_step_eq, expectedLastTraj_step, ← hπ_prev_eq, ← hprev]
      exact expectedCriticStep_eq_weightedBellmanOp_add_noise M σ α (c j.1) Q_prev π_curr traj
  have hQ_diff : policyQ M π_curr - Q_curr =
      A_curr *ᵥ (policyQ M π_curr - Q_prev) -
        α • expectedStochNoise M σ π_curr Q_prev (c j.1) (expectedLastTraj t_curr) := by
    rw [hQ_curr_eq]
    have hfix : policyQ M π_curr = weightedBellmanOp M σ α π_curr (policyQ M π_curr) :=
      (expectedWeightedBellmanOp_policyQ M πb hErg α π_curr).symm
    have hmat : weightedBellmanOp M σ α π_curr (policyQ M π_curr) -
        weightedBellmanOp M σ α π_curr Q_prev = A_curr *ᵥ (policyQ M π_curr - Q_prev) :=
      weightedBellmanOp_sub_eq_mulVec M σ α π_curr (policyQ M π_curr) Q_prev
    rw [sub_add_eq_sub_sub, ← hmat]
    conv_lhs => lhs; lhs; rw [hfix]
  have hexp : k - (j.1 + 1) + 1 = k - j.1 := by omega
  have hpow : A_curr ^ (k - (j.1 + 1)) * A_curr = A_curr ^ (k - j.1) := by
    rw [← pow_succ, hexp]
  have hB_curr : expectedBiasB M mir πb π₀ hErg s₀ α η B c π_star s (Nat.succ_le_of_lt j.2) t =
      dotProduct ((A_curr ^ (k - j.1))ᵀ *ᵥ
          (stateSliceIdemMat s *ᵥ (policyProb π_star - policyProb π_curr)))
        (policyQ M π_curr - Q_prev) -
        expectedBiasF M mir πb π₀ hErg s₀ α η B c π_star s j t := by
    rw [expectedBiasB_def, expectedBiasF_def]
    change dotProduct ((A_curr ^ (k - (j.1 + 1)))ᵀ *ᵥ
          (stateSliceIdemMat s *ᵥ (policyProb π_star - policyProb π_curr)))
        (policyQ M π_curr - Q_curr) = _
    rw [hQ_diff, dotProduct_sub]
    congr 1
    rw [dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hpow, ← dotProduct_transpose_mulVec]
  have hpol : policyProb π_star - policyProb π_curr =
      (policyProb π_star - policyProb π_prev) + (policyProb π_prev - policyProb π_curr) :=
    (sub_add_sub_cancel _ _ _).symm
  have hQsplit : policyQ M π_curr - Q_prev =
      (policyQ M π_curr - policyQ M π_prev) + (policyQ M π_prev - Q_prev) :=
    (sub_add_sub_cancel _ _ _).symm
  have hmat_split : A_curr ^ (k - j.1) =
      A_prev ^ (k - j.1) + (A_curr ^ (k - j.1) - A_prev ^ (k - j.1)) :=
    (add_sub_cancel _ _).symm
  have hmain : dotProduct ((A_curr ^ (k - j.1))ᵀ *ᵥ
        (stateSliceIdemMat s *ᵥ (policyProb π_star - policyProb π_curr)))
        (policyQ M π_curr - Q_prev) =
      expectedBiasB M mir πb π₀ hErg s₀ α η B c π_star s (Nat.le_of_lt j.2) t +
        expectedBiasC M mir πb π₀ hErg s₀ α η B c π_star s j t +
        expectedBiasD M mir πb π₀ hErg s₀ α η B c s j t +
        expectedBiasE M mir πb π₀ hErg s₀ α η B c π_star s j t := by
    rw [expectedBiasB_def, expectedBiasC_def, expectedBiasD_def, expectedBiasE_def]
    have h1 : dotProduct ((A_curr ^ (k - j.1))ᵀ *ᵥ
          (stateSliceIdemMat s *ᵥ (policyProb π_star - policyProb π_curr)))
          (policyQ M π_curr - Q_prev) =
        dotProduct ((A_curr ^ (k - j.1))ᵀ *ᵥ
          (stateSliceIdemMat s *ᵥ (policyProb π_star - policyProb π_curr)))
          (policyQ M π_curr - policyQ M π_prev) +
        dotProduct ((A_curr ^ (k - j.1))ᵀ *ᵥ
          (stateSliceIdemMat s *ᵥ (policyProb π_star - policyProb π_curr)))
          (policyQ M π_prev - Q_prev) := by
      rw [hQsplit, dotProduct_add]
    have h2 : dotProduct ((A_curr ^ (k - j.1))ᵀ *ᵥ
          (stateSliceIdemMat s *ᵥ (policyProb π_star - policyProb π_curr)))
          (policyQ M π_prev - Q_prev) =
        dotProduct ((A_curr ^ (k - j.1))ᵀ *ᵥ
          (stateSliceIdemMat s *ᵥ (policyProb π_star - policyProb π_prev)))
          (policyQ M π_prev - Q_prev) +
        dotProduct ((A_curr ^ (k - j.1))ᵀ *ᵥ
          (stateSliceIdemMat s *ᵥ (policyProb π_prev - policyProb π_curr)))
          (policyQ M π_prev - Q_prev) := by
      rw [hpol, Matrix.mulVec_add, Matrix.mulVec_add, add_dotProduct]
    have h3 : dotProduct ((A_curr ^ (k - j.1))ᵀ *ᵥ
          (stateSliceIdemMat s *ᵥ (policyProb π_star - policyProb π_prev)))
          (policyQ M π_prev - Q_prev) =
        dotProduct ((A_prev ^ (k - j.1))ᵀ *ᵥ
          (stateSliceIdemMat s *ᵥ (policyProb π_star - policyProb π_prev)))
          (policyQ M π_prev - Q_prev) +
        dotProduct (((A_curr ^ (k - j.1) - A_prev ^ (k - j.1)))ᵀ *ᵥ
          (stateSliceIdemMat s *ᵥ (policyProb π_star - policyProb π_prev)))
          (policyQ M π_prev - Q_prev) := by
      have hm : (A_curr ^ (k - j.1))ᵀ *ᵥ
            (stateSliceIdemMat s *ᵥ (policyProb π_star - policyProb π_prev)) =
          (A_prev ^ (k - j.1))ᵀ *ᵥ
            (stateSliceIdemMat s *ᵥ (policyProb π_star - policyProb π_prev)) +
          (A_curr ^ (k - j.1) - A_prev ^ (k - j.1))ᵀ *ᵥ
            (stateSliceIdemMat s *ᵥ (policyProb π_star - policyProb π_prev)) := by
        rw [← Matrix.add_mulVec, ← Matrix.transpose_add, ← hmat_split]
      rw [hm, add_dotProduct]
    linarith
  rw [hB_curr, hmain]
  ring

/-- Pathwise step identity for the bias decomposition (`manuscript.tex` lines 1396–1417):
$\langle \pi^*(\cdot \mid s) - \pi_k(\cdot \mid s), Q^{\pi_k}(s, \cdot) - Q^k(s, \cdot) \rangle =
B_0^{(k)} + \sum_{j=0}^{k-1} (C_{j+1}^{(k)} + D_{j+1}^{(k)} + E_{j+1}^{(k)} - F_{j+1}^{(k)})$.
-/
lemma expected_bias_pathwise_eq (M : FiniteMDP S A) (mir : MirrorMap A)
    (πb π₀ : S → PMF A) (hErg : (stateTransitionMatrix M πb).IsPrimitive)
    (s₀ : S) (α η : ℝ) (B : ℕ → ℕ) (c : ∀ m, Fin (B m) → ℝ)
    (π_star : S → PMF A) (s : S) (k : ℕ) (t : ExpectedTrace S A B k) :
    (∑ a : A, ((π_star s a).toReal -
        (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t s a).toReal) *
        (policyQ M (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t) (s, a) -
          expectedQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t (s, a))) =
      expectedBiasB M mir πb π₀ hErg s₀ α η B c π_star s (Nat.zero_le k) t +
        ∑ j : Fin k,
          (expectedBiasC M mir πb π₀ hErg s₀ α η B c π_star s j t +
           expectedBiasD M mir πb π₀ hErg s₀ α η B c s j t +
           expectedBiasE M mir πb π₀ hErg s₀ α η B c π_star s j t -
           expectedBiasF M mir πb π₀ hErg s₀ α η B c π_star s j t) := by
  have hBk : expectedBiasB M mir πb π₀ hErg s₀ α η B c π_star s (le_refl k) t =
      ∑ a : A, ((π_star s a).toReal -
        (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t s a).toReal) *
        (policyQ M (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t) (s, a) -
          expectedQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t (s, a)) := by
    rw [expectedBiasB_def, Nat.sub_self, pow_zero, Matrix.transpose_one, Matrix.one_mulVec,
      ExpectedTrace.truncate_refl, dotProduct_stateSliceIdemMat_mulVec]
    rfl
  have htele :
      expectedBiasB M mir πb π₀ hErg s₀ α η B c π_star s (le_refl k) t -
        expectedBiasB M mir πb π₀ hErg s₀ α η B c π_star s (Nat.zero_le k) t =
      ∑ j : Fin k,
        (expectedBiasB M mir πb π₀ hErg s₀ α η B c π_star s (Nat.succ_le_of_lt j.2) t -
          expectedBiasB M mir πb π₀ hErg s₀ α η B c π_star s (Nat.le_of_lt j.2) t) := by
    let f : ℕ → ℝ := fun m ↦
      if hm : m ≤ k then expectedBiasB M mir πb π₀ hErg s₀ α η B c π_star s hm t else 0
    have hsum := Finset.sum_range_sub f k
    have hf0 : f 0 = expectedBiasB M mir πb π₀ hErg s₀ α η B c π_star s (Nat.zero_le k) t := by
      simp [f]
    have hfk : f k = expectedBiasB M mir πb π₀ hErg s₀ α η B c π_star s (le_refl k) t := by
      simp [f]
    have h1 : (∑ j : Fin k, (f (j.1 + 1) - f j.1)) =
        ∑ i ∈ Finset.range k, (f (i + 1) - f i) :=
      Fin.sum_univ_eq_sum_range (fun i ↦ f (i + 1) - f i) k
    rw [← h1, hf0, hfk] at hsum
    rw [← hsum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [f, Nat.succ_le_of_lt j.2, Nat.le_of_lt j.2]
  rw [← hBk]
  have hsum_eq : ∑ j : Fin k,
      (expectedBiasB M mir πb π₀ hErg s₀ α η B c π_star s (Nat.succ_le_of_lt j.2) t -
        expectedBiasB M mir πb π₀ hErg s₀ α η B c π_star s (Nat.le_of_lt j.2) t) =
      ∑ j : Fin k,
        (expectedBiasC M mir πb π₀ hErg s₀ α η B c π_star s j t +
         expectedBiasD M mir πb π₀ hErg s₀ α η B c s j t +
         expectedBiasE M mir πb π₀ hErg s₀ α η B c π_star s j t -
         expectedBiasF M mir πb π₀ hErg s₀ α η B c π_star s j t) :=
    Finset.sum_congr rfl fun j _ ↦
      expected_bias_pathwise_step_eq M mir πb π₀ hErg s₀ α η B c π_star s t j
  linarith

/-- **Lemma `\label{lem:decomposition of bias}`**: stochastic bias decomposition in expectation
over `expectedTracePMF`. -/
theorem expected_bias_decomposition (M : FiniteMDP S A) (mir : MirrorMap A)
    (πb π₀ : S → PMF A) (hErg : (stateTransitionMatrix M πb).IsPrimitive)
    (s₀ : S) (α η : ℝ) (B : ℕ → ℕ) (c : ∀ m, Fin (B m) → ℝ)
    (π_star : S → PMF A) (s : S) (k : ℕ) :
    |expVal (expectedTracePMF M mir πb π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c k) (fun t ↦
        ∑ a : A, ((π_star s a).toReal -
          (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t s a).toReal) *
          (policyQ M (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t) (s, a) -
            expectedQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t (s, a)))| ≤
      |expVal (expectedTracePMF M mir πb π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c k) (fun t ↦
        expectedBiasB M mir πb π₀ hErg s₀ α η B c π_star s (Nat.zero_le k) t)| +
      ∑ j : Fin k,
        expVal (expectedTracePMF M mir πb π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c k) (fun t ↦
          |expectedBiasC M mir πb π₀ hErg s₀ α η B c π_star s j t| +
          |expectedBiasD M mir πb π₀ hErg s₀ α η B c s j t| +
          |expectedBiasE M mir πb π₀ hErg s₀ α η B c π_star s j t|) +
      ∑ j : Fin k,
        |expVal (expectedTracePMF M mir πb π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c k) (fun t ↦
          expectedBiasF M mir πb π₀ hErg s₀ α η B c π_star s j t)| := by
  let p := expectedTracePMF M mir πb π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c k
  have hp := finite_support_expectedTracePMF M mir πb π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c k
  have hfun : (fun t ↦ ∑ a : A, ((π_star s a).toReal -
        (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t s a).toReal) *
        (policyQ M (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t) (s, a) -
          expectedQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t (s, a))) =
      fun t ↦ expectedBiasB M mir πb π₀ hErg s₀ α η B c π_star s (Nat.zero_le k) t +
        ∑ j : Fin k,
          ((expectedBiasC M mir πb π₀ hErg s₀ α η B c π_star s j t +
            expectedBiasD M mir πb π₀ hErg s₀ α η B c s j t +
            expectedBiasE M mir πb π₀ hErg s₀ α η B c π_star s j t) -
            expectedBiasF M mir πb π₀ hErg s₀ α η B c π_star s j t) := by
    ext t
    exact expected_bias_pathwise_eq M mir πb π₀ hErg s₀ α η B c π_star s k t
  rw [hfun, expVal_add hp, expVal_sum hp]
  have htri1 : |expVal p (fun t ↦
        expectedBiasB M mir πb π₀ hErg s₀ α η B c π_star s (Nat.zero_le k) t) +
      ∑ j : Fin k, expVal p (fun t ↦
        (expectedBiasC M mir πb π₀ hErg s₀ α η B c π_star s j t +
         expectedBiasD M mir πb π₀ hErg s₀ α η B c s j t +
         expectedBiasE M mir πb π₀ hErg s₀ α η B c π_star s j t) -
        expectedBiasF M mir πb π₀ hErg s₀ α η B c π_star s j t)| ≤
      |expVal p (fun t ↦
        expectedBiasB M mir πb π₀ hErg s₀ α η B c π_star s (Nat.zero_le k) t)| +
      ∑ j : Fin k, |expVal p (fun t ↦
        (expectedBiasC M mir πb π₀ hErg s₀ α η B c π_star s j t +
         expectedBiasD M mir πb π₀ hErg s₀ α η B c s j t +
         expectedBiasE M mir πb π₀ hErg s₀ α η B c π_star s j t) -
        expectedBiasF M mir πb π₀ hErg s₀ α η B c π_star s j t)| :=
    (abs_add_le _ _).trans (add_le_add_right (Finset.abs_sum_le_sum_abs _ Finset.univ) _)
  have hterm : ∀ j : Fin k,
      |expVal p (fun t ↦
        (expectedBiasC M mir πb π₀ hErg s₀ α η B c π_star s j t +
         expectedBiasD M mir πb π₀ hErg s₀ α η B c s j t +
         expectedBiasE M mir πb π₀ hErg s₀ α η B c π_star s j t) -
        expectedBiasF M mir πb π₀ hErg s₀ α η B c π_star s j t)| ≤
      expVal p (fun t ↦
        |expectedBiasC M mir πb π₀ hErg s₀ α η B c π_star s j t| +
        |expectedBiasD M mir πb π₀ hErg s₀ α η B c s j t| +
        |expectedBiasE M mir πb π₀ hErg s₀ α η B c π_star s j t|) +
      |expVal p (fun t ↦
        expectedBiasF M mir πb π₀ hErg s₀ α η B c π_star s j t)| := by
    intro j
    rw [expVal_sub hp]
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    refine (abs_expVal_le hp _).trans (expVal_mono_of_le hp fun t ↦ ?_)
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  calc |expVal p (fun t ↦
          expectedBiasB M mir πb π₀ hErg s₀ α η B c π_star s (Nat.zero_le k) t) +
        ∑ j : Fin k, expVal p (fun t ↦
          (expectedBiasC M mir πb π₀ hErg s₀ α η B c π_star s j t +
           expectedBiasD M mir πb π₀ hErg s₀ α η B c s j t +
           expectedBiasE M mir πb π₀ hErg s₀ α η B c π_star s j t) -
          expectedBiasF M mir πb π₀ hErg s₀ α η B c π_star s j t)|
      ≤ |expVal p (fun t ↦
            expectedBiasB M mir πb π₀ hErg s₀ α η B c π_star s (Nat.zero_le k) t)| +
        ∑ j : Fin k, |expVal p (fun t ↦
          (expectedBiasC M mir πb π₀ hErg s₀ α η B c π_star s j t +
           expectedBiasD M mir πb π₀ hErg s₀ α η B c s j t +
           expectedBiasE M mir πb π₀ hErg s₀ α η B c π_star s j t) -
          expectedBiasF M mir πb π₀ hErg s₀ α η B c π_star s j t)| := htri1
    _ ≤ |expVal p (fun t ↦
            expectedBiasB M mir πb π₀ hErg s₀ α η B c π_star s (Nat.zero_le k) t)| +
        ∑ j : Fin k,
          (expVal p (fun t ↦
            |expectedBiasC M mir πb π₀ hErg s₀ α η B c π_star s j t| +
            |expectedBiasD M mir πb π₀ hErg s₀ α η B c s j t| +
            |expectedBiasE M mir πb π₀ hErg s₀ α η B c π_star s j t|) +
          |expVal p (fun t ↦
            expectedBiasF M mir πb π₀ hErg s₀ α η B c π_star s j t)|) := by
          gcongr with j
          exact hterm j
    _ = |expVal p (fun t ↦
            expectedBiasB M mir πb π₀ hErg s₀ α η B c π_star s (Nat.zero_le k) t)| +
        ∑ j : Fin k, expVal p (fun t ↦
          |expectedBiasC M mir πb π₀ hErg s₀ α η B c π_star s j t| +
          |expectedBiasD M mir πb π₀ hErg s₀ α η B c s j t| +
          |expectedBiasE M mir πb π₀ hErg s₀ α η B c π_star s j t|) +
        ∑ j : Fin k, |expVal p (fun t ↦
          expectedBiasF M mir πb π₀ hErg s₀ α η B c π_star s j t)| := by
          rw [Finset.sum_add_distrib, add_assoc]

/-- **Bound on $B_0^{(k)}$**:
$|B_0^{(k)}| \le \frac{2}{1 - \gamma} (1 - (1-\gamma)\alpha \tilde\sigma_b)^k$. -/
theorem abs_expectedBiasB_zero_le (M : FiniteMDP S A) (mir : MirrorMap A)
    {πb : S → PMF A} (π₀ : S → PMF A)
    (hExp : HasBehaviorExploration πb) (hErg : (stateTransitionMatrix M πb).IsPrimitive)
    (s₀ : S) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (η : ℝ) (B : ℕ → ℕ)
    (c : ∀ m, Fin (B m) → ℝ) (π_star : S → PMF A) (s : S) (k : ℕ)
    (t : ExpectedTrace S A B k) :
    |expectedBiasB M mir πb π₀ hErg s₀ α η B c π_star s (Nat.zero_le k) t| ≤
      2 * (1 - M.γ)⁻¹ *
        (1 - α * (1 - M.γ) * minBehaviorSAProb M πb hErg) ^ k := by
  let σ := behaviorStateActionDist M πb hErg
  let σ_min := minBehaviorSAProb M πb hErg
  let A₀ := weightedBellmanMatrix M σ α π₀
  have ht0 : t.truncate (Nat.zero_le k) = .init := by
    cases t.truncate (Nat.zero_le k); rfl
  have hπ0 : expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c (t.truncate (Nat.zero_le k)) =
      π₀ := by
    rw [ht0, expectedPi_init_eq]
  have hQ0 : expectedQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c (t.truncate (Nat.zero_le k)) =
      0 := by
    rw [ht0, expectedQ_init_eq]
  have hA0 : matInfNorm A₀ ≤ 1 - α * (1 - M.γ) * σ_min :=
    matInfNorm_expectedWeightedBellmanMatrix_le M hExp hErg hα0 hα1 π₀
  have hsub0 : k - 0 = k := Nat.sub_zero k
  rw [expectedBiasB_def, hπ0, hQ0, hsub0, sub_zero]
  calc |dotProduct ((A₀ ^ k)ᵀ *ᵥ (stateSliceIdemMat s *ᵥ (policyProb π_star - policyProb π₀)))
          (policyQ M π₀)|
      ≤ vecL1Norm ((A₀ ^ k)ᵀ *ᵥ (stateSliceIdemMat s *ᵥ (policyProb π_star - policyProb π₀))) *
          ‖policyQ M π₀‖ := abs_dotProduct_le_vecL1Norm_mul_norm _ _
    _ ≤ (matInfNorm (A₀ ^ k) *
          vecL1Norm (stateSliceIdemMat s *ᵥ (policyProb π_star - policyProb π₀))) *
          ‖policyQ M π₀‖ :=
        mul_le_mul_of_nonneg_right (vecL1Norm_transpose_mulVec_le _ _) (norm_nonneg _)
    _ ≤ ((matInfNorm A₀) ^ k * 2) * (1 - M.γ)⁻¹ := by
        refine mul_le_mul (mul_le_mul (matInfNorm_pow_le A₀ k)
          (vecL1Norm_stateSliceIdemMat_mulVec_sub_le_two s π_star π₀)
          (vecL1Norm_nonneg _) (pow_nonneg (matInfNorm_nonneg A₀) k))
          (norm_policyQ_le M π₀) (norm_nonneg _) (mul_nonneg (pow_nonneg (matInfNorm_nonneg A₀) k)
          zero_le_two)
    _ ≤ ((1 - α * (1 - M.γ) * σ_min) ^ k * 2) * (1 - M.γ)⁻¹ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (matInfNorm_nonneg A₀) hA0 k) zero_le_two)
          (inv_nonneg.mpr (sub_pos.mpr M.gamma_lt_one).le)
    _ = 2 * (1 - M.γ)⁻¹ * (1 - α * (1 - M.γ) * σ_min) ^ k := by ring


end ExpectedConstantSection

end Papers.arxiv_2512_24056
