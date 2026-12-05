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
# Stochastic Bias Decomposition and $B_0, C_j, D_j$ Bounds for Approximate TD-PMD

Formalizes the stochastic bias decomposition
and the bounds on $B_0^{(k)}, C_j^{(k)}, D_j^{(k)}$
from Section 4.1 of *Policy Mirror Descent with Temporal Difference Learning: Sample Complexity
under Online Markov Data* (`arXiv:2512.24056v1`), proved under standard Lean axioms.

## Source correspondence

- `manuscript.tex`:
  - Lemma `\label{lem:Approxiamted decomposition of bias}`: `approx_bias_pathwise_step_eq`,
    `approx_bias_pathwise_eq`, `approx_bias_decomposition`.
  - Lemma `\label{lem:approximated-B0kCjkDjk-bounds}`: `abs_approxBiasB_zero_le`,
    `sum_abs_approxBiasC_le`, `sum_abs_approxBiasD_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_24056

open scoped BigOperators ENNReal Matrix NNReal Topology
open Finset ProbabilityTheory Set

section ApproxBiasSection

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
variable [DecidableEq S] [DecidableEq A]

omit [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] [DecidableEq S] [DecidableEq A] in
/-- Extract the batch trajectory from a non-initial `ApproxTrace`. -/
def approxLastTraj {B : ℕ → ℕ} :
    ∀ {m : ℕ}, ApproxTrace S A B (m + 1) → Fin (B m) → S × A × S × A × S
  | _, .step _ traj _ => traj

omit [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] [DecidableEq S] [DecidableEq A] in
lemma approxLastTraj_step {B : ℕ → ℕ} {m : ℕ} (prev : ApproxTrace S A B m)
    (traj : Fin (B m) → S × A × S × A × S) (sEnd : S) :
    approxLastTraj (.step prev traj sEnd) = traj := by rfl

omit [Fintype S] [Nonempty S] in
lemma approxPi_init_eq (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A)
    (s₀ : S) (α η : ℕ → ℝ) (B : ℕ → ℕ) (c : ∀ m, Fin (B m) → ℝ) :
    approxPi M mir π₀ s₀ α η B c .init = π₀ := rfl

omit [Fintype S] [Nonempty S] in
lemma approxQ_init_eq (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A)
    (s₀ : S) (α η : ℕ → ℝ) (B : ℕ → ℕ) (c : ∀ m, Fin (B m) → ℝ) :
    approxQ M mir π₀ s₀ α η B c .init = 0 := rfl

omit [Fintype S] [Nonempty S] in
lemma approxQ_step_eq (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A)
    (s₀ : S) (α η : ℕ → ℝ) (B : ℕ → ℕ) (c : ∀ m, Fin (B m) → ℝ)
    {m : ℕ} (prev : ApproxTrace S A B m) (traj : Fin (B m) → S × A × S × A × S) (sEnd : S) :
    approxQ M mir π₀ s₀ α η B c (.step prev traj sEnd) =
      approxCriticStep M (α m) (c m) (approxQ M mir π₀ s₀ α η B c prev) traj := rfl

omit [Fintype S] [Nonempty S] in
lemma approxPi_step_eq (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A)
    (s₀ : S) (α η : ℕ → ℝ) (B : ℕ → ℕ) (c : ∀ m, Fin (B m) → ℝ)
    {m : ℕ} (prev : ApproxTrace S A B m) (traj : Fin (B m) → S × A × S × A × S) (sEnd : S) :
    approxPi M mir π₀ s₀ α η B c (.step prev traj sEnd) =
      policyMirrorStep mir (η m) (approxQ M mir π₀ s₀ α η B c prev)
        (approxPi M mir π₀ s₀ α η B c prev) := rfl

omit [Fintype S] [Nonempty S] in
lemma approxPi_mem_rintDom (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A)
    (hπ₀ : ∀ s, pmfToVec (π₀ s) ∈ mir.rintDom) (s₀ : S) (α η : ℕ → ℝ) (B : ℕ → ℕ)
    (c : ∀ m, Fin (B m) → ℝ) :
    ∀ {k : ℕ} (t : ApproxTrace S A B k) (s : S),
      pmfToVec (approxPi M mir π₀ s₀ α η B c t s) ∈ mir.rintDom := by
  intro k t
  induction t with
  | init => exact hπ₀
  | @step m prev traj sEnd _ =>
    intro s
    rw [approxPi_step_eq, pmfToVec_policyMirrorStep]
    exact (pmdUpdate_mem_rintDom mir (η m) _ _).1

omit [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] [DecidableEq S] [DecidableEq A] in
private lemma dotProduct_transpose_mulVec {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℝ) (u : I → ℝ) (v : J → ℝ) :
    dotProduct (Aᵀ *ᵥ u) v = dotProduct u (A *ᵥ v) := by
  rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

/-- Approximate TD-PMD bias decomposition term $B_j^{(k)} = \langle ((A_j)^{k-j})^\top
J_s(\pi^* - \pi_j), Q^{\pi_j} - Q^j \rangle$ along an `ApproxTrace` of length $k$, where
$A_j = A^{\pi_b \circ \pi_j}$. -/
noncomputable def approxBiasB (M : FiniteMDP S A) (mir : MirrorMap A)
    (πb π₀ : S → PMF A)
    (hErg : ∀ π' : S → PMF A, (compStateTransitionMatrix M πb π').IsPrimitive)
    (s₀ : S) (α η : ℝ) (B : ℕ → ℕ) (c : ∀ m, Fin (B m) → ℝ)
    (π_star : S → PMF A) (s : S) {k j : ℕ} (hj : j ≤ k)
    (t : ApproxTrace S A B k) : ℝ :=
  let tj := t.truncate hj
  let πj := approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c tj
  let Qj := approxQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c tj
  let σj := compStateActionDist M πb hErg πj
  let Aj := weightedBellmanMatrix M σj α πj
  dotProduct ((Aj ^ (k - j))ᵀ *ᵥ (stateSliceIdemMat s *ᵥ (policyProb π_star - policyProb πj)))
    (policyQ M πj - Qj)

lemma approxBiasB_def (M : FiniteMDP S A) (mir : MirrorMap A)
    (πb π₀ : S → PMF A)
    (hErg : ∀ π' : S → PMF A, (compStateTransitionMatrix M πb π').IsPrimitive)
    (s₀ : S) (α η : ℝ) (B : ℕ → ℕ) (c : ∀ m, Fin (B m) → ℝ)
    (π_star : S → PMF A) (s : S) {k j : ℕ} (hj : j ≤ k) (t : ApproxTrace S A B k) :
    approxBiasB M mir πb π₀ hErg s₀ α η B c π_star s hj t =
      dotProduct (((weightedBellmanMatrix M (compStateActionDist M πb hErg
          (approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c (t.truncate hj))) α
          (approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c (t.truncate hj))) ^ (k - j))ᵀ *ᵥ
        (stateSliceIdemMat s *ᵥ (policyProb π_star -
          policyProb (approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c (t.truncate hj)))))
        (policyQ M (approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c (t.truncate hj)) -
          approxQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c (t.truncate hj)) := by rfl

/-- Approximate TD-PMD bias decomposition term $C_{j+1}^{(k)} = \langle ((A_{j+1})^{k-j})^\top
J_s(\pi^* - \pi_{j+1}), Q^{\pi_{j+1}} - Q^{\pi_j} \rangle$ (with index `j : Fin k` for step
$j+1$). -/
noncomputable def approxBiasC (M : FiniteMDP S A) (mir : MirrorMap A)
    (πb π₀ : S → PMF A)
    (hErg : ∀ π' : S → PMF A, (compStateTransitionMatrix M πb π').IsPrimitive)
    (s₀ : S) (α η : ℝ) (B : ℕ → ℕ) (c : ∀ m, Fin (B m) → ℝ)
    (π_star : S → PMF A) (s : S) {k : ℕ} (j : Fin k)
    (t : ApproxTrace S A B k) : ℝ :=
  let t_prev := t.truncate (Nat.le_of_lt j.2)
  let t_curr := t.truncate (Nat.succ_le_of_lt j.2)
  let π_prev := approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_prev
  let π_curr := approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_curr
  let σ_curr := compStateActionDist M πb hErg π_curr
  let A_curr := weightedBellmanMatrix M σ_curr α π_curr
  dotProduct
    ((A_curr ^ (k - j.1))ᵀ *ᵥ (stateSliceIdemMat s *ᵥ (policyProb π_star - policyProb π_curr)))
    (policyQ M π_curr - policyQ M π_prev)

lemma approxBiasC_def (M : FiniteMDP S A) (mir : MirrorMap A)
    (πb π₀ : S → PMF A)
    (hErg : ∀ π' : S → PMF A, (compStateTransitionMatrix M πb π').IsPrimitive)
    (s₀ : S) (α η : ℝ) (B : ℕ → ℕ) (c : ∀ m, Fin (B m) → ℝ)
    (π_star : S → PMF A) (s : S) {k : ℕ} (j : Fin k) (t : ApproxTrace S A B k) :
    approxBiasC M mir πb π₀ hErg s₀ α η B c π_star s j t =
      dotProduct (((weightedBellmanMatrix M (compStateActionDist M πb hErg
          (approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
            (t.truncate (Nat.succ_le_of_lt j.2)))) α
          (approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
            (t.truncate (Nat.succ_le_of_lt j.2)))) ^ (k - j.1))ᵀ *ᵥ
        (stateSliceIdemMat s *ᵥ (policyProb π_star -
          policyProb (approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
            (t.truncate (Nat.succ_le_of_lt j.2))))))
        (policyQ M (approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
            (t.truncate (Nat.succ_le_of_lt j.2))) -
          policyQ M (approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
            (t.truncate (Nat.le_of_lt j.2)))) := by rfl

/-- Approximate TD-PMD bias decomposition term $D_{j+1}^{(k)} = \langle ((A_{j+1})^{k-j})^\top
J_s(\pi_j - \pi_{j+1}), Q^{\pi_j} - Q^j \rangle$ (with index `j : Fin k` for step $j+1$). -/
noncomputable def approxBiasD (M : FiniteMDP S A) (mir : MirrorMap A)
    (πb π₀ : S → PMF A)
    (hErg : ∀ π' : S → PMF A, (compStateTransitionMatrix M πb π').IsPrimitive)
    (s₀ : S) (α η : ℝ) (B : ℕ → ℕ) (c : ∀ m, Fin (B m) → ℝ)
    (s : S) {k : ℕ} (j : Fin k)
    (t : ApproxTrace S A B k) : ℝ :=
  let t_prev := t.truncate (Nat.le_of_lt j.2)
  let t_curr := t.truncate (Nat.succ_le_of_lt j.2)
  let π_prev := approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_prev
  let Q_prev := approxQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_prev
  let π_curr := approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_curr
  let σ_curr := compStateActionDist M πb hErg π_curr
  let A_curr := weightedBellmanMatrix M σ_curr α π_curr
  dotProduct
    ((A_curr ^ (k - j.1))ᵀ *ᵥ (stateSliceIdemMat s *ᵥ (policyProb π_prev - policyProb π_curr)))
    (policyQ M π_prev - Q_prev)

lemma approxBiasD_def (M : FiniteMDP S A) (mir : MirrorMap A)
    (πb π₀ : S → PMF A)
    (hErg : ∀ π' : S → PMF A, (compStateTransitionMatrix M πb π').IsPrimitive)
    (s₀ : S) (α η : ℝ) (B : ℕ → ℕ) (c : ∀ m, Fin (B m) → ℝ)
    (s : S) {k : ℕ} (j : Fin k) (t : ApproxTrace S A B k) :
    approxBiasD M mir πb π₀ hErg s₀ α η B c s j t =
      dotProduct (((weightedBellmanMatrix M (compStateActionDist M πb hErg
          (approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
            (t.truncate (Nat.succ_le_of_lt j.2)))) α
          (approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
            (t.truncate (Nat.succ_le_of_lt j.2)))) ^ (k - j.1))ᵀ *ᵥ
        (stateSliceIdemMat s *ᵥ (policyProb (approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
            (t.truncate (Nat.le_of_lt j.2))) -
          policyProb (approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
            (t.truncate (Nat.succ_le_of_lt j.2))))))
        (policyQ M (approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
            (t.truncate (Nat.le_of_lt j.2))) -
          approxQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
            (t.truncate (Nat.le_of_lt j.2))) := by rfl

/-- Approximate TD-PMD bias decomposition term $E_{j+1}^{(k)} = \langle ((A_{j+1})^{k-j} -
(A_j)^{k-j})^\top J_s(\pi^* - \pi_j), Q^{\pi_j} - Q^j \rangle$ (with index `j : Fin k` for step
$j+1$). -/
noncomputable def approxBiasE (M : FiniteMDP S A) (mir : MirrorMap A)
    (πb π₀ : S → PMF A)
    (hErg : ∀ π' : S → PMF A, (compStateTransitionMatrix M πb π').IsPrimitive)
    (s₀ : S) (α η : ℝ) (B : ℕ → ℕ) (c : ∀ m, Fin (B m) → ℝ)
    (π_star : S → PMF A) (s : S) {k : ℕ} (j : Fin k)
    (t : ApproxTrace S A B k) : ℝ :=
  let t_prev := t.truncate (Nat.le_of_lt j.2)
  let t_curr := t.truncate (Nat.succ_le_of_lt j.2)
  let π_prev := approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_prev
  let Q_prev := approxQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_prev
  let π_curr := approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_curr
  let σ_prev := compStateActionDist M πb hErg π_prev
  let σ_curr := compStateActionDist M πb hErg π_curr
  let A_prev := weightedBellmanMatrix M σ_prev α π_prev
  let A_curr := weightedBellmanMatrix M σ_curr α π_curr
  dotProduct
    (((A_curr ^ (k - j.1) - A_prev ^ (k - j.1)))ᵀ *ᵥ
      (stateSliceIdemMat s *ᵥ (policyProb π_star - policyProb π_prev)))
    (policyQ M π_prev - Q_prev)

lemma approxBiasE_def (M : FiniteMDP S A) (mir : MirrorMap A)
    (πb π₀ : S → PMF A)
    (hErg : ∀ π' : S → PMF A, (compStateTransitionMatrix M πb π').IsPrimitive)
    (s₀ : S) (α η : ℝ) (B : ℕ → ℕ) (c : ∀ m, Fin (B m) → ℝ)
    (π_star : S → PMF A) (s : S) {k : ℕ} (j : Fin k) (t : ApproxTrace S A B k) :
    approxBiasE M mir πb π₀ hErg s₀ α η B c π_star s j t =
      dotProduct (((weightedBellmanMatrix M (compStateActionDist M πb hErg
          (approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
            (t.truncate (Nat.succ_le_of_lt j.2)))) α
          (approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
            (t.truncate (Nat.succ_le_of_lt j.2))) ^ (k - j.1) -
          weightedBellmanMatrix M (compStateActionDist M πb hErg
          (approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
            (t.truncate (Nat.le_of_lt j.2)))) α
          (approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
            (t.truncate (Nat.le_of_lt j.2))) ^ (k - j.1)))ᵀ *ᵥ
        (stateSliceIdemMat s *ᵥ (policyProb π_star -
          policyProb (approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
            (t.truncate (Nat.le_of_lt j.2))))))
        (policyQ M (approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
            (t.truncate (Nat.le_of_lt j.2))) -
          approxQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
            (t.truncate (Nat.le_of_lt j.2))) := by rfl

/-- Approximate TD-PMD stochastic-noise bias term $F_{j+1}^{(k)} =
\langle ((A_{j+1})^{k-j-1})^\top J_s(\pi^* - \pi_{j+1}), \alpha \bar\omega_j \rangle$ (with index
`j : Fin k` for step $j+1$). -/
noncomputable def approxBiasF (M : FiniteMDP S A) (mir : MirrorMap A)
    (πb π₀ : S → PMF A)
    (hErg : ∀ π' : S → PMF A, (compStateTransitionMatrix M πb π').IsPrimitive)
    (s₀ : S) (α η : ℝ) (B : ℕ → ℕ) (c : ∀ m, Fin (B m) → ℝ)
    (π_star : S → PMF A) (s : S) {k : ℕ} (j : Fin k)
    (t : ApproxTrace S A B k) : ℝ :=
  let t_prev := t.truncate (Nat.le_of_lt j.2)
  let t_curr := t.truncate (Nat.succ_le_of_lt j.2)
  let π_curr := approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_curr
  let Q_prev := approxQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_prev
  let σ_curr := compStateActionDist M πb hErg π_curr
  let A_curr := weightedBellmanMatrix M σ_curr α π_curr
  let traj := approxLastTraj t_curr
  dotProduct
    ((A_curr ^ (k - (j.1 + 1)))ᵀ *ᵥ
      (stateSliceIdemMat s *ᵥ (policyProb π_star - policyProb π_curr)))
    (α • approxStochNoise M σ_curr π_curr Q_prev (c j.1) traj)

lemma approxBiasF_def (M : FiniteMDP S A) (mir : MirrorMap A)
    (πb π₀ : S → PMF A)
    (hErg : ∀ π' : S → PMF A, (compStateTransitionMatrix M πb π').IsPrimitive)
    (s₀ : S) (α η : ℝ) (B : ℕ → ℕ) (c : ∀ m, Fin (B m) → ℝ)
    (π_star : S → PMF A) (s : S) {k : ℕ} (j : Fin k) (t : ApproxTrace S A B k) :
    approxBiasF M mir πb π₀ hErg s₀ α η B c π_star s j t =
      dotProduct (((weightedBellmanMatrix M (compStateActionDist M πb hErg
          (approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
            (t.truncate (Nat.succ_le_of_lt j.2)))) α
          (approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
            (t.truncate (Nat.succ_le_of_lt j.2)))) ^ (k - (j.1 + 1)))ᵀ *ᵥ
        (stateSliceIdemMat s *ᵥ (policyProb π_star -
          policyProb (approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
            (t.truncate (Nat.succ_le_of_lt j.2))))))
        (α • approxStochNoise M (compStateActionDist M πb hErg
          (approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
            (t.truncate (Nat.succ_le_of_lt j.2))))
          (approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
            (t.truncate (Nat.succ_le_of_lt j.2)))
          (approxQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
            (t.truncate (Nat.le_of_lt j.2)))
          (c j.1) (approxLastTraj (t.truncate (Nat.succ_le_of_lt j.2)))) := by rfl

/-- Single-step pathwise telescoping identity for the Approximate TD-PMD bias decomposition:
$B_{j+1}^{(k)} - B_j^{(k)} = C_{j+1}^{(k)} + D_{j+1}^{(k)} + E_{j+1}^{(k)} - F_{j+1}^{(k)}$. -/
lemma approx_bias_pathwise_step_eq (M : FiniteMDP S A) (mir : MirrorMap A)
    (πb π₀ : S → PMF A)
    (hErg : ∀ π' : S → PMF A, (compStateTransitionMatrix M πb π').IsPrimitive)
    (s₀ : S) (α η : ℝ) (B : ℕ → ℕ) (c : ∀ m, Fin (B m) → ℝ)
    (π_star : S → PMF A) (s : S) {k : ℕ} (t : ApproxTrace S A B k) (j : Fin k) :
    approxBiasB M mir πb π₀ hErg s₀ α η B c π_star s (Nat.succ_le_of_lt j.2) t -
      approxBiasB M mir πb π₀ hErg s₀ α η B c π_star s (Nat.le_of_lt j.2) t =
      approxBiasC M mir πb π₀ hErg s₀ α η B c π_star s j t +
      approxBiasD M mir πb π₀ hErg s₀ α η B c s j t +
      approxBiasE M mir πb π₀ hErg s₀ α η B c π_star s j t -
      approxBiasF M mir πb π₀ hErg s₀ α η B c π_star s j t := by
  let t_prev := t.truncate (Nat.le_of_lt j.2)
  let t_curr := t.truncate (Nat.succ_le_of_lt j.2)
  let π_prev := approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_prev
  let Q_prev := approxQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_prev
  let π_curr := approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_curr
  let Q_curr := approxQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_curr
  let σ_prev := compStateActionDist M πb hErg π_prev
  let σ_curr := compStateActionDist M πb hErg π_curr
  let A_prev := weightedBellmanMatrix M σ_prev α π_prev
  let A_curr := weightedBellmanMatrix M σ_curr α π_curr
  have hQ_curr_eq : Q_curr =
      weightedBellmanOp M σ_curr α π_curr Q_prev +
        α • approxStochNoise M σ_curr π_curr Q_prev (c j.1) (approxLastTraj t_curr) := by
    cases ht : t_curr with
    | step prev traj sEnd =>
      have hprev : t_prev = prev := by
        dsimp only [t_prev]
        rw [← ApproxTrace.truncate_trans (Nat.le_succ j.1) (Nat.succ_le_of_lt j.2) t]
        change t_curr.truncate (Nat.le_succ j.1) = prev
        rw [ht, ApproxTrace.truncate_step_le (le_refl j.1), ApproxTrace.truncate_refl]
      change approxQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_curr = _
      rw [ht, approxQ_step_eq, approxLastTraj_step, ← hprev]
      exact approxCriticStep_eq_weightedBellmanOp_add_noise M σ_curr α (c j.1) Q_prev π_curr traj
  have hQ_diff : policyQ M π_curr - Q_curr =
      A_curr *ᵥ (policyQ M π_curr - Q_prev) -
        α • approxStochNoise M σ_curr π_curr Q_prev (c j.1) (approxLastTraj t_curr) := by
    rw [hQ_curr_eq]
    have hfix : policyQ M π_curr = weightedBellmanOp M σ_curr α π_curr (policyQ M π_curr) :=
      (approxWeightedBellmanOp_policyQ M πb hErg α π_curr).symm
    have hmat : weightedBellmanOp M σ_curr α π_curr (policyQ M π_curr) -
        weightedBellmanOp M σ_curr α π_curr Q_prev = A_curr *ᵥ (policyQ M π_curr - Q_prev) :=
      weightedBellmanOp_sub_eq_mulVec M σ_curr α π_curr (policyQ M π_curr) Q_prev
    rw [sub_add_eq_sub_sub, ← hmat]
    conv_lhs => lhs; lhs; rw [hfix]
  have hexp : k - (j.1 + 1) + 1 = k - j.1 := by omega
  have hpow : A_curr ^ (k - (j.1 + 1)) * A_curr = A_curr ^ (k - j.1) := by
    rw [← pow_succ, hexp]
  have hB_curr : approxBiasB M mir πb π₀ hErg s₀ α η B c π_star s (Nat.succ_le_of_lt j.2) t =
      dotProduct ((A_curr ^ (k - j.1))ᵀ *ᵥ
          (stateSliceIdemMat s *ᵥ (policyProb π_star - policyProb π_curr)))
        (policyQ M π_curr - Q_prev) -
        approxBiasF M mir πb π₀ hErg s₀ α η B c π_star s j t := by
    rw [approxBiasB_def, approxBiasF_def]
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
      approxBiasB M mir πb π₀ hErg s₀ α η B c π_star s (Nat.le_of_lt j.2) t +
        approxBiasC M mir πb π₀ hErg s₀ α η B c π_star s j t +
        approxBiasD M mir πb π₀ hErg s₀ α η B c s j t +
        approxBiasE M mir πb π₀ hErg s₀ α η B c π_star s j t := by
    rw [approxBiasB_def, approxBiasC_def, approxBiasD_def, approxBiasE_def]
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

/-- Pathwise bias decomposition identity:
$\langle \pi^*(\cdot \mid s) - \pi_k(\cdot \mid s), Q^{\pi_k}(s, \cdot) - Q^k(s, \cdot) \rangle =
B_0^{(k)} + \sum_{j=0}^{k-1} (C_{j+1}^{(k)} + D_{j+1}^{(k)} + E_{j+1}^{(k)} - F_{j+1}^{(k)})$. -/
lemma approx_bias_pathwise_eq (M : FiniteMDP S A) (mir : MirrorMap A)
    (πb π₀ : S → PMF A)
    (hErg : ∀ π' : S → PMF A, (compStateTransitionMatrix M πb π').IsPrimitive)
    (s₀ : S) (α η : ℝ) (B : ℕ → ℕ) (c : ∀ m, Fin (B m) → ℝ)
    (π_star : S → PMF A) (s : S) (k : ℕ) (t : ApproxTrace S A B k) :
    (∑ a : A, ((π_star s a).toReal -
        (approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t s a).toReal) *
        (policyQ M (approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t) (s, a) -
          approxQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t (s, a))) =
      approxBiasB M mir πb π₀ hErg s₀ α η B c π_star s (Nat.zero_le k) t +
        ∑ j : Fin k,
          (approxBiasC M mir πb π₀ hErg s₀ α η B c π_star s j t +
           approxBiasD M mir πb π₀ hErg s₀ α η B c s j t +
           approxBiasE M mir πb π₀ hErg s₀ α η B c π_star s j t -
           approxBiasF M mir πb π₀ hErg s₀ α η B c π_star s j t) := by
  have hBk : approxBiasB M mir πb π₀ hErg s₀ α η B c π_star s (le_refl k) t =
      ∑ a : A, ((π_star s a).toReal -
        (approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t s a).toReal) *
        (policyQ M (approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t) (s, a) -
          approxQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t (s, a)) := by
    rw [approxBiasB_def, Nat.sub_self, pow_zero, Matrix.transpose_one, Matrix.one_mulVec,
      ApproxTrace.truncate_refl, dotProduct_stateSliceIdemMat_mulVec]
    rfl
  have htele :
      approxBiasB M mir πb π₀ hErg s₀ α η B c π_star s (le_refl k) t -
        approxBiasB M mir πb π₀ hErg s₀ α η B c π_star s (Nat.zero_le k) t =
      ∑ j : Fin k,
        (approxBiasB M mir πb π₀ hErg s₀ α η B c π_star s (Nat.succ_le_of_lt j.2) t -
          approxBiasB M mir πb π₀ hErg s₀ α η B c π_star s (Nat.le_of_lt j.2) t) := by
    let f : ℕ → ℝ := fun m ↦
      if hm : m ≤ k then approxBiasB M mir πb π₀ hErg s₀ α η B c π_star s hm t else 0
    have hsum := Finset.sum_range_sub f k
    have hf0 : f 0 = approxBiasB M mir πb π₀ hErg s₀ α η B c π_star s (Nat.zero_le k) t := by
      simp [f]
    have hfk : f k = approxBiasB M mir πb π₀ hErg s₀ α η B c π_star s (le_refl k) t := by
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
      (approxBiasB M mir πb π₀ hErg s₀ α η B c π_star s (Nat.succ_le_of_lt j.2) t -
        approxBiasB M mir πb π₀ hErg s₀ α η B c π_star s (Nat.le_of_lt j.2) t) =
      ∑ j : Fin k,
        (approxBiasC M mir πb π₀ hErg s₀ α η B c π_star s j t +
         approxBiasD M mir πb π₀ hErg s₀ α η B c s j t +
         approxBiasE M mir πb π₀ hErg s₀ α η B c π_star s j t -
         approxBiasF M mir πb π₀ hErg s₀ α η B c π_star s j t) :=
    Finset.sum_congr rfl fun j _ ↦
      approx_bias_pathwise_step_eq M mir πb π₀ hErg s₀ α η B c π_star s t j
  linarith

/-- **Lemma `\label{lem:Approxiamted decomposition of bias}`**: stochastic bias decomposition in
expectation over `approxTracePMF`. -/
theorem approx_bias_decomposition (M : FiniteMDP S A) (mir : MirrorMap A)
    (πb π₀ : S → PMF A)
    (hErg : ∀ π' : S → PMF A, (compStateTransitionMatrix M πb π').IsPrimitive)
    (s₀ : S) (α η : ℝ) (B : ℕ → ℕ) (c : ∀ m, Fin (B m) → ℝ)
    (π_star : S → PMF A) (s : S) (k : ℕ) :
    |expVal (approxTracePMF M mir πb π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c k) (fun t ↦
        ∑ a : A, ((π_star s a).toReal -
          (approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t s a).toReal) *
          (policyQ M (approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t) (s, a) -
            approxQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t (s, a)))| ≤
      |expVal (approxTracePMF M mir πb π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c k) (fun t ↦
        approxBiasB M mir πb π₀ hErg s₀ α η B c π_star s (Nat.zero_le k) t)| +
      ∑ j : Fin k,
        expVal (approxTracePMF M mir πb π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c k) (fun t ↦
          |approxBiasC M mir πb π₀ hErg s₀ α η B c π_star s j t| +
          |approxBiasD M mir πb π₀ hErg s₀ α η B c s j t| +
          |approxBiasE M mir πb π₀ hErg s₀ α η B c π_star s j t|) +
      ∑ j : Fin k,
        |expVal (approxTracePMF M mir πb π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c k) (fun t ↦
          approxBiasF M mir πb π₀ hErg s₀ α η B c π_star s j t)| := by
  let p := approxTracePMF M mir πb π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c k
  have hp := finite_support_approxTracePMF M mir πb π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c k
  have hfun : (fun t ↦ ∑ a : A, ((π_star s a).toReal -
        (approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t s a).toReal) *
        (policyQ M (approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t) (s, a) -
          approxQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t (s, a))) =
      fun t ↦ approxBiasB M mir πb π₀ hErg s₀ α η B c π_star s (Nat.zero_le k) t +
        ∑ j : Fin k,
          ((approxBiasC M mir πb π₀ hErg s₀ α η B c π_star s j t +
            approxBiasD M mir πb π₀ hErg s₀ α η B c s j t +
            approxBiasE M mir πb π₀ hErg s₀ α η B c π_star s j t) -
            approxBiasF M mir πb π₀ hErg s₀ α η B c π_star s j t) := by
    ext t
    exact approx_bias_pathwise_eq M mir πb π₀ hErg s₀ α η B c π_star s k t
  rw [hfun, expVal_add hp, expVal_sum hp]
  have htri1 : |expVal p (fun t ↦
        approxBiasB M mir πb π₀ hErg s₀ α η B c π_star s (Nat.zero_le k) t) +
      ∑ j : Fin k, expVal p (fun t ↦
        (approxBiasC M mir πb π₀ hErg s₀ α η B c π_star s j t +
         approxBiasD M mir πb π₀ hErg s₀ α η B c s j t +
         approxBiasE M mir πb π₀ hErg s₀ α η B c π_star s j t) -
        approxBiasF M mir πb π₀ hErg s₀ α η B c π_star s j t)| ≤
      |expVal p (fun t ↦
        approxBiasB M mir πb π₀ hErg s₀ α η B c π_star s (Nat.zero_le k) t)| +
      ∑ j : Fin k, |expVal p (fun t ↦
        (approxBiasC M mir πb π₀ hErg s₀ α η B c π_star s j t +
         approxBiasD M mir πb π₀ hErg s₀ α η B c s j t +
         approxBiasE M mir πb π₀ hErg s₀ α η B c π_star s j t) -
        approxBiasF M mir πb π₀ hErg s₀ α η B c π_star s j t)| :=
    (abs_add_le _ _).trans (add_le_add_right (Finset.abs_sum_le_sum_abs _ Finset.univ) _)
  have hterm : ∀ j : Fin k,
      |expVal p (fun t ↦
        (approxBiasC M mir πb π₀ hErg s₀ α η B c π_star s j t +
         approxBiasD M mir πb π₀ hErg s₀ α η B c s j t +
         approxBiasE M mir πb π₀ hErg s₀ α η B c π_star s j t) -
        approxBiasF M mir πb π₀ hErg s₀ α η B c π_star s j t)| ≤
      expVal p (fun t ↦
        |approxBiasC M mir πb π₀ hErg s₀ α η B c π_star s j t| +
        |approxBiasD M mir πb π₀ hErg s₀ α η B c s j t| +
        |approxBiasE M mir πb π₀ hErg s₀ α η B c π_star s j t|) +
      |expVal p (fun t ↦
        approxBiasF M mir πb π₀ hErg s₀ α η B c π_star s j t)| := by
    intro j
    rw [expVal_sub hp]
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    refine (abs_expVal_le hp _).trans (expVal_mono_of_le hp fun t ↦ ?_)
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  calc |expVal p (fun t ↦
          approxBiasB M mir πb π₀ hErg s₀ α η B c π_star s (Nat.zero_le k) t) +
        ∑ j : Fin k, expVal p (fun t ↦
          (approxBiasC M mir πb π₀ hErg s₀ α η B c π_star s j t +
           approxBiasD M mir πb π₀ hErg s₀ α η B c s j t +
           approxBiasE M mir πb π₀ hErg s₀ α η B c π_star s j t) -
          approxBiasF M mir πb π₀ hErg s₀ α η B c π_star s j t)|
      ≤ |expVal p (fun t ↦
            approxBiasB M mir πb π₀ hErg s₀ α η B c π_star s (Nat.zero_le k) t)| +
        ∑ j : Fin k, |expVal p (fun t ↦
          (approxBiasC M mir πb π₀ hErg s₀ α η B c π_star s j t +
           approxBiasD M mir πb π₀ hErg s₀ α η B c s j t +
           approxBiasE M mir πb π₀ hErg s₀ α η B c π_star s j t) -
          approxBiasF M mir πb π₀ hErg s₀ α η B c π_star s j t)| := htri1
    _ ≤ |expVal p (fun t ↦
            approxBiasB M mir πb π₀ hErg s₀ α η B c π_star s (Nat.zero_le k) t)| +
        ∑ j : Fin k,
          (expVal p (fun t ↦
            |approxBiasC M mir πb π₀ hErg s₀ α η B c π_star s j t| +
            |approxBiasD M mir πb π₀ hErg s₀ α η B c s j t| +
            |approxBiasE M mir πb π₀ hErg s₀ α η B c π_star s j t|) +
          |expVal p (fun t ↦
            approxBiasF M mir πb π₀ hErg s₀ α η B c π_star s j t)|) := by
          gcongr with j
          exact hterm j
    _ = |expVal p (fun t ↦
            approxBiasB M mir πb π₀ hErg s₀ α η B c π_star s (Nat.zero_le k) t)| +
        ∑ j : Fin k, expVal p (fun t ↦
          |approxBiasC M mir πb π₀ hErg s₀ α η B c π_star s j t| +
          |approxBiasD M mir πb π₀ hErg s₀ α η B c s j t| +
          |approxBiasE M mir πb π₀ hErg s₀ α η B c π_star s j t|) +
        ∑ j : Fin k, |expVal p (fun t ↦
          approxBiasF M mir πb π₀ hErg s₀ α η B c π_star s j t)| := by
          rw [Finset.sum_add_distrib, add_assoc]

/-- **Lemma `\label{lem:approximated-B0kCjkDjk-bounds}` (Part 1, $B_0^{(k)}$)**:
$|B_0^{(k)}| \le \frac{2}{1 - \gamma} (1 - (1-\gamma)\alpha \tilde\sigma)^k$. -/
theorem abs_approxBiasB_zero_le (M : FiniteMDP S A) (mir : MirrorMap A)
    {πb : S → PMF A} (π₀ : S → PMF A)
    (hExp : HasBehaviorExploration πb)
    (hErg : ∀ π' : S → PMF A, (compStateTransitionMatrix M πb π').IsPrimitive)
    (s₀ : S) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (η : ℝ) (B : ℕ → ℕ)
    (c : ∀ m, Fin (B m) → ℝ) (π_star : S → PMF A) (s : S) (k : ℕ)
    (t : ApproxTrace S A B k) :
    |approxBiasB M mir πb π₀ hErg s₀ α η B c π_star s (Nat.zero_le k) t| ≤
      2 * (1 - M.γ)⁻¹ *
        (1 - α * (1 - M.γ) * minCompSAProb M πb hErg) ^ k := by
  let σ₀ := compStateActionDist M πb hErg π₀
  let σ_min := minCompSAProb M πb hErg
  let A₀ := weightedBellmanMatrix M σ₀ α π₀
  have ht0 : t.truncate (Nat.zero_le k) = .init := by
    cases t.truncate (Nat.zero_le k); rfl
  have hπ0 : approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c (t.truncate (Nat.zero_le k)) =
      π₀ := by
    rw [ht0, approxPi_init_eq]
  have hQ0 : approxQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c (t.truncate (Nat.zero_le k)) =
      0 := by
    rw [ht0, approxQ_init_eq]
  have hA0 : matInfNorm A₀ ≤ 1 - α * (1 - M.γ) * σ_min :=
    matInfNorm_approxWeightedBellmanMatrix_le M πb hErg hα0 hα1
      (minCompSAProb_pos M hExp hErg).le π₀ (minCompSAProb_le M πb hErg π₀)
  have hsub0 : k - 0 = k := Nat.sub_zero k
  rw [approxBiasB_def, hπ0, hQ0, hsub0, sub_zero]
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

/-- One-step policy shift bound along an `ApproxTrace` via `\label{lem:policy-shift}` and
`\label{lem:Approximated-TD-AC-PMD:bounded-value}`:
$\|\pi_{j+1} - \pi_j\|_\infty \le \frac{|\mathcal{A}|}{\lambda (1 - \gamma)} \eta$. -/
lemma norm_policyProb_approxPi_succ_sub_le (M : FiniteMDP S A) {mir : MirrorMap A}
    {p : ℝ≥0∞} {lam : ℝ} (hMir : IsStronglyConvexMirrorMap mir p lam)
    (π₀ : S → PMF A) (hπ₀ : ∀ s, pmfToVec (π₀ s) ∈ mir.rintDom)
    (s₀ : S) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {η : ℝ} (hη : 0 ≤ η)
    (B : ℕ → ℕ) (c : ∀ m, Fin (B m) → ℝ)
    (hc0 : ∀ m t, 0 ≤ c m t) (hc1 : ∀ m, ∑ t, c m t = 1)
    {k : ℕ} (j : Fin k) (t : ApproxTrace S A B k) :
    ‖policyProb (approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
        (t.truncate (Nat.succ_le_of_lt j.2))) -
      policyProb (approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
        (t.truncate (Nat.le_of_lt j.2)))‖ ≤
      (Fintype.card A : ℝ) / (lam * (1 - M.γ)) * η := by
  let t_prev := t.truncate (Nat.le_of_lt j.2)
  let π_prev := approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_prev
  let Q_prev := approxQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_prev
  have hπ_succ : approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
      (t.truncate (Nat.succ_le_of_lt j.2)) = policyMirrorStep mir η Q_prev π_prev :=
    approxPi_truncate_succ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c (Nat.succ_le_of_lt j.2) t
  have hπ_rint : ∀ s, pmfToVec (π_prev s) ∈ mir.rintDom :=
    approxPi_mem_rintDom M mir π₀ hπ₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_prev
  have hshift := norm_policyMirrorStep_sub_le hMir hη Q_prev π_prev hπ_rint
  have hQ_mem := approxTrace_Q_mem_Icc M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
    (fun _ ↦ ⟨hα0, hα1⟩) hc0 hc1 t_prev
  have hsup_le :
      Finset.univ.sup' Finset.univ_nonempty (fun s : S ↦ vecL1Norm (fun a ↦ Q_prev (s, a))) ≤
      (Fintype.card A : ℝ) * (1 - M.γ)⁻¹ := by
    refine Finset.sup'_le Finset.univ_nonempty _ fun s _ ↦ ?_
    calc vecL1Norm (fun a ↦ Q_prev (s, a))
        = ∑ a : A, Q_prev (s, a) := by
          rw [vecL1Norm_def]
          exact Finset.sum_congr rfl fun a _ ↦ abs_of_nonneg (hQ_mem (s, a)).1
      _ ≤ ∑ _a : A, (1 - M.γ)⁻¹ := Finset.sum_le_sum fun a _ ↦ (hQ_mem (s, a)).2
      _ = (Fintype.card A : ℝ) * (1 - M.γ)⁻¹ := by simp [Finset.sum_const, nsmul_eq_mul]
  have h1γ : 0 < 1 - M.γ := sub_pos.mpr M.gamma_lt_one
  rw [hπ_succ]
  calc ‖policyProb (policyMirrorStep mir η Q_prev π_prev) - policyProb π_prev‖
      ≤ (Finset.univ.sup' Finset.univ_nonempty (fun s : S ↦ vecL1Norm (fun a ↦ Q_prev (s, a)))) /
          lam * η := hshift
    _ ≤ ((Fintype.card A : ℝ) * (1 - M.γ)⁻¹) / lam * η := by
        gcongr
        exact hMir.lam_pos.le
    _ = (Fintype.card A : ℝ) / (lam * (1 - M.γ)) * η := by
        field_simp [h1γ.ne', hMir.lam_pos.ne']

omit [Nonempty S] in
/-- Critic-error sup-norm bound along an `ApproxTrace` via
`\label{lem:Approximated-TD-AC-PMD:bounded-value}`:
$\|Q^{\pi_m} - Q^m\|_\infty \le (1-\gamma)^{-1}$. -/
lemma norm_policyQ_sub_approxQ_le (M : FiniteMDP S A) (mir : MirrorMap A)
    (π₀ : S → PMF A) (s₀ : S) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (η : ℝ)
    (B : ℕ → ℕ) (c : ∀ m, Fin (B m) → ℝ)
    (hc0 : ∀ m t, 0 ≤ c m t) (hc1 : ∀ m, ∑ t, c m t = 1)
    {m : ℕ} (tm : ApproxTrace S A B m) :
    ‖policyQ M (approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c tm) -
      approxQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c tm‖ ≤ (1 - M.γ)⁻¹ := by
  have h1γ : 0 < 1 - M.γ := sub_pos.mpr M.gamma_lt_one
  have hQ_mem := approxTrace_Q_mem_Icc M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
    (fun _ ↦ ⟨hα0, hα1⟩) hc0 hc1 tm
  rw [pi_norm_le_iff_of_nonneg (inv_nonneg.mpr h1γ.le)]
  intro sa
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  have hp1 := policyQ_nonneg M (approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c tm) sa
  have hp2 := policyQ_le_inv_one_sub M (approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c tm) sa
  constructor <;> linarith [(hQ_mem sa).1, (hQ_mem sa).2]

omit [DecidableEq A] in
private lemma approxContraction_bounds (M : FiniteMDP S A) {πb : S → PMF A}
    (hExp : HasBehaviorExploration πb)
    (hErg : ∀ π' : S → PMF A, (compStateTransitionMatrix M πb π').IsPrimitive)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    let σ_min := minCompSAProb M πb hErg
    let q := 1 - α * (1 - M.γ) * σ_min
    0 < 1 - M.γ ∧ 0 < σ_min ∧ σ_min ≤ 1 ∧ 0 ≤ q ∧ q < 1 := by
  intro σ_min q
  have h1γ : 0 < 1 - M.γ := sub_pos.mpr M.gamma_lt_one
  have hσ_pos : 0 < σ_min := minCompSAProb_pos M hExp hErg
  have hσ_le1 : σ_min ≤ 1 := minCompSAProb_le_one M πb hErg
  have hq0 : 0 ≤ q := by
    have h1 : α * (1 - M.γ) ≤ 1 := by nlinarith [M.gamma_nonneg]
    have h2 : α * (1 - M.γ) * σ_min ≤ 1 * 1 := mul_le_mul h1 hσ_le1 hσ_pos.le zero_le_one
    dsimp [q]; linarith
  have hq1 : q < 1 := by
    have : 0 < α * (1 - M.γ) * σ_min := mul_pos (mul_pos hα0 h1γ) hσ_pos
    dsimp [q]; linarith
  exact ⟨h1γ, hσ_pos, hσ_le1, hq0, hq1⟩

/-- **Lemma `\label{lem:approximated-B0kCjkDjk-bounds}` (Part 2, $C_j^{(k)}$)**:
$\sum_{j=0}^{k-1} |C_{j+1}^{(k)}| \le \frac{2\gamma |\mathcal{A}|^2 \eta}
{\alpha \lambda \tilde\sigma (1-\gamma)^4}$. -/
theorem sum_abs_approxBiasC_le (M : FiniteMDP S A) {mir : MirrorMap A} {p : ℝ≥0∞} {lam : ℝ}
    (hMir : IsStronglyConvexMirrorMap mir p lam) {πb : S → PMF A} (π₀ : S → PMF A)
    (hπ₀ : ∀ s, pmfToVec (π₀ s) ∈ mir.rintDom)
    (hExp : HasBehaviorExploration πb)
    (hErg : ∀ π' : S → PMF A, (compStateTransitionMatrix M πb π').IsPrimitive)
    (s₀ : S) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {η : ℝ} (hη : 0 ≤ η)
    (B : ℕ → ℕ) (c : ∀ m, Fin (B m) → ℝ)
    (hc0 : ∀ m t, 0 ≤ c m t) (hc1 : ∀ m, ∑ t, c m t = 1)
    (π_star : S → PMF A) (s : S) (k : ℕ) (t : ApproxTrace S A B k) :
    ∑ j : Fin k, |approxBiasC M mir πb π₀ hErg s₀ α η B c π_star s j t| ≤
      2 * M.γ * (Fintype.card A : ℝ) ^ 2 * η /
        (α * lam * minCompSAProb M πb hErg * (1 - M.γ) ^ 4) := by
  let σ_min := minCompSAProb M πb hErg
  let q : ℝ := 1 - α * (1 - M.γ) * σ_min
  obtain ⟨h1γ, hσ_pos, _, hq0, hq1⟩ := approxContraction_bounds M hExp hErg hα0 hα1
  have hterm : ∀ j : Fin k,
      |approxBiasC M mir πb π₀ hErg s₀ α η B c π_star s j t| ≤
        (2 * M.γ * (Fintype.card A : ℝ) ^ 2 * η / (lam * (1 - M.γ) ^ 3)) * q ^ (k - 1 - j.1) := by
    intro j
    let t_prev := t.truncate (Nat.le_of_lt j.2)
    let t_curr := t.truncate (Nat.succ_le_of_lt j.2)
    let π_prev := approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_prev
    let π_curr := approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_curr
    let σ_curr := compStateActionDist M πb hErg π_curr
    let A_curr := weightedBellmanMatrix M σ_curr α π_curr
    have hA : matInfNorm A_curr ≤ q :=
      matInfNorm_approxWeightedBellmanMatrix_le M πb hErg hα0.le hα1 hσ_pos.le π_curr
        (minCompSAProb_le M πb hErg π_curr)
    have hpow : matInfNorm (A_curr ^ (k - j.1)) ≤ q ^ (k - j.1) :=
      (matInfNorm_pow_le A_curr (k - j.1)).trans
        (pow_le_pow_left₀ (matInfNorm_nonneg A_curr) hA (k - j.1))
    have hpow_le : q ^ (k - j.1) ≤ q ^ (k - 1 - j.1) := by
      have heq : k - j.1 = (k - 1 - j.1) + 1 := by omega
      rw [heq, pow_succ']
      exact mul_le_of_le_one_left (pow_nonneg hq0 _) hq1.le
    have hLip : ‖policyQ M π_curr - policyQ M π_prev‖ ≤
        M.γ * (Fintype.card A : ℝ) / (1 - M.γ) ^ 2 * ‖policyProb π_curr - policyProb π_prev‖ :=
      norm_policyQ_sub_le M π_curr π_prev
    have hshift := norm_policyProb_approxPi_succ_sub_le M hMir π₀ hπ₀ s₀ hα0.le hα1 hη B c
      hc0 hc1 j t
    have hQdiff : ‖policyQ M π_curr - policyQ M π_prev‖ ≤
        M.γ * (Fintype.card A : ℝ) ^ 2 * η / (lam * (1 - M.γ) ^ 3) := by
      calc ‖policyQ M π_curr - policyQ M π_prev‖
          ≤ M.γ * (Fintype.card A : ℝ) / (1 - M.γ) ^ 2 *
              ‖policyProb π_curr - policyProb π_prev‖ := hLip
        _ ≤ M.γ * (Fintype.card A : ℝ) / (1 - M.γ) ^ 2 *
              ((Fintype.card A : ℝ) / (lam * (1 - M.γ)) * η) := by
            gcongr
            exact div_nonneg (mul_nonneg M.gamma_nonneg (Nat.cast_nonneg _)) (sq_nonneg _)
        _ = M.γ * (Fintype.card A : ℝ) ^ 2 * η / (lam * (1 - M.γ) ^ 3) := by
            field_simp [h1γ.ne', hMir.lam_pos.ne']
    rw [approxBiasC_def]
    calc |dotProduct ((A_curr ^ (k - j.1))ᵀ *ᵥ
            (stateSliceIdemMat s *ᵥ (policyProb π_star - policyProb π_curr)))
            (policyQ M π_curr - policyQ M π_prev)|
        ≤ vecL1Norm ((A_curr ^ (k - j.1))ᵀ *ᵥ
              (stateSliceIdemMat s *ᵥ (policyProb π_star - policyProb π_curr))) *
            ‖policyQ M π_curr - policyQ M π_prev‖ :=
          abs_dotProduct_le_vecL1Norm_mul_norm _ _
      _ ≤ (matInfNorm (A_curr ^ (k - j.1)) *
            vecL1Norm (stateSliceIdemMat s *ᵥ (policyProb π_star - policyProb π_curr))) *
            ‖policyQ M π_curr - policyQ M π_prev‖ :=
          mul_le_mul_of_nonneg_right (vecL1Norm_transpose_mulVec_le _ _) (norm_nonneg _)
      _ ≤ (q ^ (k - 1 - j.1) * 2) *
            (M.γ * (Fintype.card A : ℝ) ^ 2 * η / (lam * (1 - M.γ) ^ 3)) := by
          refine mul_le_mul (mul_le_mul (hpow.trans hpow_le)
            (vecL1Norm_stateSliceIdemMat_mulVec_sub_le_two s π_star π_curr)
            (vecL1Norm_nonneg _) (pow_nonneg hq0 _)) hQdiff (norm_nonneg _)
            (mul_nonneg (pow_nonneg hq0 _) zero_le_two)
      _ = (2 * M.γ * (Fintype.card A : ℝ) ^ 2 * η / (lam * (1 - M.γ) ^ 3)) *
            q ^ (k - 1 - j.1) := by ring
  have hgeom : ∑ j : Fin k, q ^ (k - 1 - j.1) ≤ (α * (1 - M.γ) * σ_min)⁻¹ :=
    sum_fin_pow_reflect_le hq0 hq1 (by dsimp [q]; ring)
  have hpref_nn : 0 ≤ 2 * M.γ * (Fintype.card A : ℝ) ^ 2 * η / (lam * (1 - M.γ) ^ 3) :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two M.gamma_nonneg) (sq_nonneg _)) hη)
      (mul_nonneg hMir.lam_pos.le (pow_nonneg h1γ.le 3))
  calc ∑ j : Fin k, |approxBiasC M mir πb π₀ hErg s₀ α η B c π_star s j t|
      ≤ ∑ j : Fin k, (2 * M.γ * (Fintype.card A : ℝ) ^ 2 * η / (lam * (1 - M.γ) ^ 3)) *
          q ^ (k - 1 - j.1) := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (2 * M.γ * (Fintype.card A : ℝ) ^ 2 * η / (lam * (1 - M.γ) ^ 3)) *
          ∑ j : Fin k, q ^ (k - 1 - j.1) := (Finset.mul_sum ..).symm
    _ ≤ (2 * M.γ * (Fintype.card A : ℝ) ^ 2 * η / (lam * (1 - M.γ) ^ 3)) *
          (α * (1 - M.γ) * σ_min)⁻¹ := mul_le_mul_of_nonneg_left hgeom hpref_nn
    _ = 2 * M.γ * (Fintype.card A : ℝ) ^ 2 * η / (α * lam * σ_min * (1 - M.γ) ^ 4) := by
        field_simp [hα0.ne', hMir.lam_pos.ne', hσ_pos.ne', h1γ.ne']

/-- **Lemma `\label{lem:approximated-B0kCjkDjk-bounds}` (Part 3, $D_j^{(k)}$)**:
$\sum_{j=0}^{k-1} |D_{j+1}^{(k)}| \le \frac{|\mathcal{A}|^2 \eta}
{\alpha \lambda \tilde\sigma (1-\gamma)^3}$. -/
theorem sum_abs_approxBiasD_le (M : FiniteMDP S A) {mir : MirrorMap A} {p : ℝ≥0∞} {lam : ℝ}
    (hMir : IsStronglyConvexMirrorMap mir p lam) {πb : S → PMF A} (π₀ : S → PMF A)
    (hπ₀ : ∀ s, pmfToVec (π₀ s) ∈ mir.rintDom)
    (hExp : HasBehaviorExploration πb)
    (hErg : ∀ π' : S → PMF A, (compStateTransitionMatrix M πb π').IsPrimitive)
    (s₀ : S) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {η : ℝ} (hη : 0 ≤ η)
    (B : ℕ → ℕ) (c : ∀ m, Fin (B m) → ℝ)
    (hc0 : ∀ m t, 0 ≤ c m t) (hc1 : ∀ m, ∑ t, c m t = 1)
    (s : S) (k : ℕ) (t : ApproxTrace S A B k) :
    ∑ j : Fin k, |approxBiasD M mir πb π₀ hErg s₀ α η B c s j t| ≤
      (Fintype.card A : ℝ) ^ 2 * η /
        (α * lam * minCompSAProb M πb hErg * (1 - M.γ) ^ 3) := by
  let σ_min := minCompSAProb M πb hErg
  let q : ℝ := 1 - α * (1 - M.γ) * σ_min
  obtain ⟨h1γ, hσ_pos, _, hq0, hq1⟩ := approxContraction_bounds M hExp hErg hα0 hα1
  have hterm : ∀ j : Fin k,
      |approxBiasD M mir πb π₀ hErg s₀ α η B c s j t| ≤
        ((Fintype.card A : ℝ) ^ 2 * η / (lam * (1 - M.γ) ^ 2)) * q ^ (k - 1 - j.1) := by
    intro j
    let t_prev := t.truncate (Nat.le_of_lt j.2)
    let t_curr := t.truncate (Nat.succ_le_of_lt j.2)
    let π_prev := approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_prev
    let Q_prev := approxQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_prev
    let π_curr := approxPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_curr
    let σ_curr := compStateActionDist M πb hErg π_curr
    let A_curr := weightedBellmanMatrix M σ_curr α π_curr
    have hA : matInfNorm A_curr ≤ q :=
      matInfNorm_approxWeightedBellmanMatrix_le M πb hErg hα0.le hα1 hσ_pos.le π_curr
        (minCompSAProb_le M πb hErg π_curr)
    have hpow : matInfNorm (A_curr ^ (k - j.1)) ≤ q ^ (k - j.1) :=
      (matInfNorm_pow_le A_curr (k - j.1)).trans
        (pow_le_pow_left₀ (matInfNorm_nonneg A_curr) hA (k - j.1))
    have hpow_le : q ^ (k - j.1) ≤ q ^ (k - 1 - j.1) := by
      have heq : k - j.1 = (k - 1 - j.1) + 1 := by omega
      rw [heq, pow_succ']
      exact mul_le_of_le_one_left (pow_nonneg hq0 _) hq1.le
    have hshift : ‖policyProb π_prev - policyProb π_curr‖ ≤
        (Fintype.card A : ℝ) / (lam * (1 - M.γ)) * η := by
      rw [norm_sub_rev]
      exact norm_policyProb_approxPi_succ_sub_le M hMir π₀ hπ₀ s₀ hα0.le hα1 hη B c hc0 hc1 j t
    have hl1 : vecL1Norm (stateSliceIdemMat s *ᵥ (policyProb π_prev - policyProb π_curr)) ≤
        (Fintype.card A : ℝ) ^ 2 * η / (lam * (1 - M.γ)) := by
      calc vecL1Norm (stateSliceIdemMat s *ᵥ (policyProb π_prev - policyProb π_curr))
          ≤ (Fintype.card A : ℝ) * ‖policyProb π_prev - policyProb π_curr‖ :=
            vecL1Norm_stateSliceIdemMat_mulVec_sub_le_card_mul_norm s π_prev π_curr
        _ ≤ (Fintype.card A : ℝ) * ((Fintype.card A : ℝ) / (lam * (1 - M.γ)) * η) :=
            mul_le_mul_of_nonneg_left hshift (Nat.cast_nonneg _)
        _ = (Fintype.card A : ℝ) ^ 2 * η / (lam * (1 - M.γ)) := by ring
    have hQdiff : ‖policyQ M π_prev - Q_prev‖ ≤ (1 - M.γ)⁻¹ :=
      norm_policyQ_sub_approxQ_le M mir π₀ s₀ hα0.le hα1 η B c hc0 hc1 t_prev
    rw [approxBiasD_def]
    calc |dotProduct ((A_curr ^ (k - j.1))ᵀ *ᵥ
            (stateSliceIdemMat s *ᵥ (policyProb π_prev - policyProb π_curr)))
            (policyQ M π_prev - Q_prev)|
        ≤ vecL1Norm ((A_curr ^ (k - j.1))ᵀ *ᵥ
              (stateSliceIdemMat s *ᵥ (policyProb π_prev - policyProb π_curr))) *
            ‖policyQ M π_prev - Q_prev‖ :=
          abs_dotProduct_le_vecL1Norm_mul_norm _ _
      _ ≤ (matInfNorm (A_curr ^ (k - j.1)) *
            vecL1Norm (stateSliceIdemMat s *ᵥ (policyProb π_prev - policyProb π_curr))) *
            ‖policyQ M π_prev - Q_prev‖ :=
          mul_le_mul_of_nonneg_right (vecL1Norm_transpose_mulVec_le _ _) (norm_nonneg _)
      _ ≤ (q ^ (k - 1 - j.1) * ((Fintype.card A : ℝ) ^ 2 * η / (lam * (1 - M.γ)))) *
            (1 - M.γ)⁻¹ := by
          refine mul_le_mul (mul_le_mul (hpow.trans hpow_le) hl1
            (vecL1Norm_nonneg _) (pow_nonneg hq0 _)) hQdiff (norm_nonneg _)
            (mul_nonneg (pow_nonneg hq0 _) (div_nonneg (mul_nonneg (sq_nonneg _) hη)
              (mul_nonneg hMir.lam_pos.le h1γ.le)))
      _ = ((Fintype.card A : ℝ) ^ 2 * η / (lam * (1 - M.γ) ^ 2)) * q ^ (k - 1 - j.1) := by
          field_simp [h1γ.ne', hMir.lam_pos.ne']
  have hgeom : ∑ j : Fin k, q ^ (k - 1 - j.1) ≤ (α * (1 - M.γ) * σ_min)⁻¹ :=
    sum_fin_pow_reflect_le hq0 hq1 (by dsimp [q]; ring)
  have hpref_nn : 0 ≤ (Fintype.card A : ℝ) ^ 2 * η / (lam * (1 - M.γ) ^ 2) :=
    div_nonneg (mul_nonneg (sq_nonneg _) hη) (mul_nonneg hMir.lam_pos.le (sq_nonneg _))
  calc ∑ j : Fin k, |approxBiasD M mir πb π₀ hErg s₀ α η B c s j t|
      ≤ ∑ j : Fin k, ((Fintype.card A : ℝ) ^ 2 * η / (lam * (1 - M.γ) ^ 2)) *
          q ^ (k - 1 - j.1) := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = ((Fintype.card A : ℝ) ^ 2 * η / (lam * (1 - M.γ) ^ 2)) *
          ∑ j : Fin k, q ^ (k - 1 - j.1) := (Finset.mul_sum ..).symm
    _ ≤ ((Fintype.card A : ℝ) ^ 2 * η / (lam * (1 - M.γ) ^ 2)) *
          (α * (1 - M.γ) * σ_min)⁻¹ := mul_le_mul_of_nonneg_left hgeom hpref_nn
    _ = (Fintype.card A : ℝ) ^ 2 * η / (α * lam * σ_min * (1 - M.γ) ^ 3) := by
        field_simp [hα0.ne', hMir.lam_pos.ne', hσ_pos.ne', h1γ.ne']

end ApproxBiasSection

end Papers.arxiv_2512_24056
