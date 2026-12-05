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

public import Papers.arxiv_2512_24056.ExpectedAdaptive

/-!
# Approximate TD-PMD with Adaptive Step Sizes

Formalizes Section 4.2 of *Policy Mirror Descent with Temporal Difference Learning:
Sample Complexity under Online Markov Data* (`arXiv:2512.24056v1`) under standard Lean axioms:

- **Adaptive-step trace semantics**: `approxAdaptiveStateOfTrace`, `approxAdaptiveQ`,
  `approxAdaptivePi`, `approxAdaptiveCurState`, `approxAdaptiveTracePMF`.
- **Linear critic convergence**:
  `approx_linear_critic_convergence_step`, `approx_linear_critic_convergence`.
- **Adaptive-trace stochastic noise bound**:
  `expVal_norm_approxAdaptiveStochNoise_le`.
- **Linear actor convergence**:
  `approx_linear_actor_convergence_step`, `approx_linear_actor_convergence`.
- **Expected critic error bound & adaptive-step-size convergence theorem**:
  `approxAdaptiveXi`, `expVal_norm_optQ_sub_approxAdaptiveQ_le`,
  `approx_td_pmd_adaptive_step_size`.

## Source correspondence

- `manuscript.tex`:
  - Algorithm `\label{alg:Approximated-TD-AC-PMD}` (adaptive policy step sizes):
    `approxAdaptiveStateOfTrace`, `approxAdaptiveTracePMF`.
  - Lemma `\label{lem:Approximated-TD-AC-PMD:linear-critic-convergence}`:
    `approx_linear_critic_convergence_step`, `approx_linear_critic_convergence`.
  - Lemma `\label{lem:Approximated-TD-AC-PMD:error-control-2}` (adaptive-trace form):
    `expVal_norm_approxAdaptiveStochNoise_le`.
  - Lemma `\label{lem:Approximated-TD-AC-PMD:linear-actor-convergence}`:
    `approx_linear_actor_convergence_step`, `approx_linear_actor_convergence`.
  - Theorem `\label{thm:Approximated-TD-AC-PMD:adaptive-step-size}`:
    `approxAdaptiveXi`, `expVal_norm_optQ_sub_approxAdaptiveQ_le`,
    `approx_td_pmd_adaptive_step_size`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_24056

open scoped BigOperators ENNReal Matrix NNReal Topology
open Finset ProbabilityTheory Set

section ApproxAdaptiveTraces

variable {S A : Type*} [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]

/-- Current state `(Q^k, \pi_k, s_0^k)` extracted from an `ApproxTrace` under
**Approximate TD-PMD** with trace-dependent (adaptive)
policy step sizes `η : ∀ {k}, ApproxTrace S A B k → ℝ`. -/
noncomputable def approxAdaptiveStateOfTrace
    (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A) (s₀ : S)
    (α : ℕ → ℝ) (B : ℕ → ℕ) (η : ∀ {k : ℕ}, ApproxTrace S A B k → ℝ)
    (c : ∀ k, Fin (B k) → ℝ) :
    ∀ {k : ℕ}, ApproxTrace S A B k → (S × A → ℝ) × (S → PMF A) × S
  | 0, .init => (0, π₀, s₀)
  | k + 1, .step prev traj sEnd =>
    let st := approxAdaptiveStateOfTrace M mir π₀ s₀ α B η c prev
    let π_next := policyMirrorStep mir (η prev) st.1 st.2.1
    let Q_next := approxCriticStep M (α k) (c k) st.1 traj
    (Q_next, π_next, sEnd)

/-- Critic estimate $Q^k$ at step $k$ of an adaptive-step **Approximate TD-PMD** trace. -/
noncomputable def approxAdaptiveQ
    (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A) (s₀ : S)
    (α : ℕ → ℝ) (B : ℕ → ℕ) (η : ∀ {k : ℕ}, ApproxTrace S A B k → ℝ)
    (c : ∀ k, Fin (B k) → ℝ) {k : ℕ} (t : ApproxTrace S A B k) : S × A → ℝ :=
  (approxAdaptiveStateOfTrace M mir π₀ s₀ α B η c t).1

/-- Policy $\pi_k$ at step $k$ of an adaptive-step **Approximate TD-PMD** trace. -/
noncomputable def approxAdaptivePi
    (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A) (s₀ : S)
    (α : ℕ → ℝ) (B : ℕ → ℕ) (η : ∀ {k : ℕ}, ApproxTrace S A B k → ℝ)
    (c : ∀ k, Fin (B k) → ℝ) {k : ℕ} (t : ApproxTrace S A B k) : S → PMF A :=
  (approxAdaptiveStateOfTrace M mir π₀ s₀ α B η c t).2.1

/-- Current Markov chain state $s_0^k$ at step $k$ of an adaptive-step **Approximate TD-PMD**
trace. -/
noncomputable def approxAdaptiveCurState
    (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A) (s₀ : S)
    (α : ℕ → ℝ) (B : ℕ → ℕ) (η : ∀ {k : ℕ}, ApproxTrace S A B k → ℝ)
    (c : ∀ k, Fin (B k) → ℝ) {k : ℕ} (t : ApproxTrace S A B k) : S :=
  (approxAdaptiveStateOfTrace M mir π₀ s₀ α B η c t).2.2

@[simp]
lemma approxAdaptiveQ_init (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A)
    (s₀ : S) (α : ℕ → ℝ) (B : ℕ → ℕ) (η : ∀ {k : ℕ}, ApproxTrace S A B k → ℝ)
    (c : ∀ k, Fin (B k) → ℝ) :
    approxAdaptiveQ M mir π₀ s₀ α B η c .init = 0 := by rfl

@[simp]
lemma approxAdaptivePi_init (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A)
    (s₀ : S) (α : ℕ → ℝ) (B : ℕ → ℕ) (η : ∀ {k : ℕ}, ApproxTrace S A B k → ℝ)
    (c : ∀ k, Fin (B k) → ℝ) :
    approxAdaptivePi M mir π₀ s₀ α B η c .init = π₀ := by rfl

@[simp]
lemma approxAdaptiveCurState_init (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A)
    (s₀ : S) (α : ℕ → ℝ) (B : ℕ → ℕ) (η : ∀ {k : ℕ}, ApproxTrace S A B k → ℝ)
    (c : ∀ k, Fin (B k) → ℝ) :
    approxAdaptiveCurState M mir π₀ s₀ α B η c .init = s₀ := by rfl

@[simp]
lemma approxAdaptivePi_step (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A)
    (s₀ : S) (α : ℕ → ℝ) (B : ℕ → ℕ) (η : ∀ {k : ℕ}, ApproxTrace S A B k → ℝ)
    (c : ∀ k, Fin (B k) → ℝ) {m : ℕ} (prev : ApproxTrace S A B m)
    (traj : Fin (B m) → S × A × S × A × S) (sEnd : S) :
    approxAdaptivePi M mir π₀ s₀ α B η c (.step prev traj sEnd) =
      policyMirrorStep mir (η prev) (approxAdaptiveQ M mir π₀ s₀ α B η c prev)
        (approxAdaptivePi M mir π₀ s₀ α B η c prev) := by rfl

@[simp]
lemma approxAdaptiveQ_step (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A)
    (s₀ : S) (α : ℕ → ℝ) (B : ℕ → ℕ) (η : ∀ {k : ℕ}, ApproxTrace S A B k → ℝ)
    (c : ∀ k, Fin (B k) → ℝ) {m : ℕ} (prev : ApproxTrace S A B m)
    (traj : Fin (B m) → S × A × S × A × S) (sEnd : S) :
    approxAdaptiveQ M mir π₀ s₀ α B η c (.step prev traj sEnd) =
      approxCriticStep M (α m) (c m) (approxAdaptiveQ M mir π₀ s₀ α B η c prev) traj := by rfl

@[simp]
lemma approxAdaptiveCurState_step (M : FiniteMDP S A) (mir : MirrorMap A)
    (π₀ : S → PMF A) (s₀ : S) (α : ℕ → ℝ) (B : ℕ → ℕ)
    (η : ∀ {k : ℕ}, ApproxTrace S A B k → ℝ) (c : ∀ k, Fin (B k) → ℝ)
    {m : ℕ} (prev : ApproxTrace S A B m) (traj : Fin (B m) → S × A × S × A × S) (sEnd : S) :
    approxAdaptiveCurState M mir π₀ s₀ α B η c (.step prev traj sEnd) = sEnd := by rfl

/-- Distribution of **Approximate TD-PMD** with adaptive
trace-dependent policy step sizes up to step $k$. -/
noncomputable def approxAdaptiveTracePMF
    (M : FiniteMDP S A) (mir : MirrorMap A) (πb π₀ : S → PMF A) (s₀ : S)
    (α : ℕ → ℝ) (B : ℕ → ℕ) (η : ∀ {k : ℕ}, ApproxTrace S A B k → ℝ)
    (c : ∀ k, Fin (B k) → ℝ) :
    (k : ℕ) → PMF (ApproxTrace S A B k)
  | 0 => PMF.pure .init
  | k + 1 =>
    (approxAdaptiveTracePMF M mir πb π₀ s₀ α B η c k).bind fun prev ↦
      let π_next := policyMirrorStep mir (η prev)
        (approxAdaptiveQ M mir π₀ s₀ α B η c prev)
        (approxAdaptivePi M mir π₀ s₀ α B η c prev)
      (approxRollout M πb π_next (approxAdaptiveCurState M mir π₀ s₀ α B η c prev) (B k)).bind
        fun r ↦ PMF.pure (.step prev r.1 r.2)

@[simp]
lemma approxAdaptiveTracePMF_zero
    (M : FiniteMDP S A) (mir : MirrorMap A) (πb π₀ : S → PMF A) (s₀ : S)
    (α : ℕ → ℝ) (B : ℕ → ℕ) (η : ∀ {k : ℕ}, ApproxTrace S A B k → ℝ)
    (c : ∀ k, Fin (B k) → ℝ) :
    approxAdaptiveTracePMF M mir πb π₀ s₀ α B η c 0 = PMF.pure .init := by rfl

/-- One-step recursion for `approxAdaptiveTracePMF` at iteration `k + 1`. -/
lemma approxAdaptiveTracePMF_succ
    (M : FiniteMDP S A) (mir : MirrorMap A) (πb π₀ : S → PMF A) (s₀ : S)
    (α : ℕ → ℝ) (B : ℕ → ℕ) (η : ∀ {k : ℕ}, ApproxTrace S A B k → ℝ)
    (c : ∀ k, Fin (B k) → ℝ) (k : ℕ) :
    approxAdaptiveTracePMF M mir πb π₀ s₀ α B η c (k + 1) =
      (approxAdaptiveTracePMF M mir πb π₀ s₀ α B η c k).bind fun prev ↦
        let π_next := policyMirrorStep mir (η prev)
          (approxAdaptiveQ M mir π₀ s₀ α B η c prev)
          (approxAdaptivePi M mir π₀ s₀ α B η c prev)
        (approxRollout M πb π_next (approxAdaptiveCurState M mir π₀ s₀ α B η c prev) (B k)).bind
          fun r ↦ PMF.pure (.step prev r.1 r.2) := by rfl

/-- Over a finite state-action space, `approxAdaptiveTracePMF` has finite support at every
horizon $k$. -/
lemma finite_support_approxAdaptiveTracePMF [Finite S]
    (M : FiniteMDP S A) (mir : MirrorMap A) (πb π₀ : S → PMF A) (s₀ : S)
    (α : ℕ → ℝ) (B : ℕ → ℕ) (η : ∀ {k : ℕ}, ApproxTrace S A B k → ℝ)
    (c : ∀ k, Fin (B k) → ℝ) (k : ℕ) :
    (approxAdaptiveTracePMF M mir πb π₀ s₀ α B η c k).support.Finite := by
  induction k with
  | zero => exact finite_support_pure _
  | succ k ih =>
    exact finite_support_bind ih fun _ _ ↦
      finite_support_bind (finite_support_of_finite _) fun _ _ ↦ finite_support_pure _

/-- Prefix marginal consistency of `approxAdaptiveTracePMF` under `ApproxTrace.truncate`. -/
lemma map_truncate_approxAdaptiveTracePMF
    (M : FiniteMDP S A) (mir : MirrorMap A) (πb π₀ : S → PMF A) (s₀ : S)
    (α : ℕ → ℝ) (B : ℕ → ℕ) (η : ∀ {k : ℕ}, ApproxTrace S A B k → ℝ)
    (c : ∀ k, Fin (B k) → ℝ) :
    ∀ {k j : ℕ} (hj : j ≤ k),
      (approxAdaptiveTracePMF M mir πb π₀ s₀ α B η c k).map (ApproxTrace.truncate hj) =
        approxAdaptiveTracePMF M mir πb π₀ s₀ α B η c j := by
  intro k
  induction k with
  | zero =>
    intro j hj
    have : j = 0 := Nat.eq_zero_of_le_zero hj
    subst this
    rw [approxAdaptiveTracePMF_zero, PMF.map, PMF.pure_bind]
    rfl
  | succ k ih =>
    intro j hj
    by_cases hjk : j = k + 1
    · subst hjk
      have htr : (ApproxTrace.truncate (le_refl (k + 1)) :
          ApproxTrace S A B (k + 1) → ApproxTrace S A B (k + 1)) = id := by
        ext t
        cases t
        simp [ApproxTrace.truncate_refl]
      rw [htr, PMF.map_id]
    · have hj_le : j ≤ k := by omega
      have htr : ApproxTrace.truncate hj =
          fun t : ApproxTrace S A B (k + 1) ↦ match t with
            | .step prev _ _ => prev.truncate hj_le := by
        ext t
        cases t
        exact ApproxTrace.truncate_step_le hj_le _ _ _
      rw [htr, approxAdaptiveTracePMF_succ, PMF.map_bind]
      have hbind : (approxAdaptiveTracePMF M mir πb π₀ s₀ α B η c k).bind (fun prev ↦
          ((approxRollout M πb
              (policyMirrorStep mir (η prev)
                (approxAdaptiveQ M mir π₀ s₀ α B η c prev)
                (approxAdaptivePi M mir π₀ s₀ α B η c prev))
              (approxAdaptiveCurState M mir π₀ s₀ α B η c prev) (B k)).bind fun r ↦
            PMF.pure (ApproxTrace.step prev r.1 r.2)).map fun t ↦ match t with
              | .step prev _ _ => prev.truncate hj_le) =
          (approxAdaptiveTracePMF M mir πb π₀ s₀ α B η c k).map
            (ApproxTrace.truncate hj_le) := by
        rw [PMF.map]
        congr 1
        funext prev
        rw [PMF.map_bind]
        simp only [PMF.map, PMF.pure_bind, Function.comp_apply, PMF.bind_const]
      rw [hbind, ih hj_le]

/-- Expectation of a prefix-measurable observable under `approxAdaptiveTracePMF` at horizon $k$
agrees with its expectation at the prefix horizon $j \le k$. -/
lemma expVal_approxAdaptiveTracePMF_truncate [Finite S]
    (M : FiniteMDP S A) (mir : MirrorMap A) (πb π₀ : S → PMF A) (s₀ : S)
    (α : ℕ → ℝ) (B : ℕ → ℕ) (η : ∀ {k : ℕ}, ApproxTrace S A B k → ℝ)
    (c : ∀ k, Fin (B k) → ℝ) {k j : ℕ} (hj : j ≤ k) (f : ApproxTrace S A B j → ℝ) :
    expVal (approxAdaptiveTracePMF M mir πb π₀ s₀ α B η c k) (fun t ↦ f (t.truncate hj)) =
      expVal (approxAdaptiveTracePMF M mir πb π₀ s₀ α B η c j) f := by
  rw [← expVal_map (finite_support_approxAdaptiveTracePMF M mir πb π₀ s₀ α B η c k),
    map_truncate_approxAdaptiveTracePMF]

/-- Boundedness of critic iterates $Q^k \in [0, (1 - \gamma)^{-1}]^{|\mathcal{S}||\mathcal{A}|}$
along any adaptive-step `ApproxTrace`. -/
lemma approxAdaptiveTrace_Q_mem_Icc
    (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A) (s₀ : S)
    (α : ℕ → ℝ) (B : ℕ → ℕ) (η : ∀ {k : ℕ}, ApproxTrace S A B k → ℝ)
    (c : ∀ k, Fin (B k) → ℝ)
    (hα : ∀ k, α k ∈ Set.Icc 0 1) (hc0 : ∀ k t, 0 ≤ c k t) (hc1 : ∀ k, ∑ t, c k t = 1) :
    ∀ {k : ℕ} (t : ApproxTrace S A B k) (sa : S × A),
      approxAdaptiveQ M mir π₀ s₀ α B η c t sa ∈ Set.Icc 0 (1 - M.γ)⁻¹ := by
  intro k t
  induction t with
  | init =>
    intro sa
    have h1γ : 0 < 1 - M.γ := sub_pos.mpr M.gamma_lt_one
    exact ⟨le_rfl, inv_nonneg.mpr h1γ.le⟩
  | @step k prev traj sEnd ih =>
    intro sa
    rw [approxAdaptiveQ_step]
    exact approxCriticStep_mem_Icc M (hα k).1 (hα k).2 (c k) (hc0 k) (hc1 k) ih traj sa

/-- Every policy iterate $\pi_k(\cdot \mid s)$ along an adaptive-step `ApproxTrace` lies in
$\mathrm{rint}\,\mathrm{dom}\,h$. -/
lemma approxAdaptivePi_mem_rintDom
    (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A)
    (hπ₀ : ∀ s, pmfToVec (π₀ s) ∈ mir.rintDom) (s₀ : S)
    (α : ℕ → ℝ) (B : ℕ → ℕ) (η : ∀ {k : ℕ}, ApproxTrace S A B k → ℝ)
    (c : ∀ k, Fin (B k) → ℝ) :
    ∀ {k : ℕ} (t : ApproxTrace S A B k) (s : S),
      pmfToVec (approxAdaptivePi M mir π₀ s₀ α B η c t s) ∈ mir.rintDom := by
  intro k t
  induction t with
  | init => exact hπ₀
  | @step m prev traj sEnd _ =>
    intro s
    rw [approxAdaptivePi_step, pmfToVec_policyMirrorStep]
    exact (pmdUpdate_mem_rintDom mir (η prev) _ _).1

/-- When the policy step size depends only on the iteration index $m$,
`approxAdaptiveStateOfTrace` reduces to the deterministic-schedule `approxStateOfTrace`. -/
lemma approxAdaptiveStateOfTrace_const
    (M : FiniteMDP S A) (mir : MirrorMap A) (π₀ : S → PMF A) (s₀ : S)
    (α η : ℕ → ℝ) (B : ℕ → ℕ) (c : ∀ k, Fin (B k) → ℝ) :
    ∀ {k : ℕ} (t : ApproxTrace S A B k),
      approxAdaptiveStateOfTrace M mir π₀ s₀ α B (fun {m} _ ↦ η m) c t =
        approxStateOfTrace M mir π₀ s₀ α η B c t
  | 0, .init => rfl
  | _ + 1, .step prev traj sEnd => by
    have ih := approxAdaptiveStateOfTrace_const M mir π₀ s₀ α η B c prev
    change (let st := approxAdaptiveStateOfTrace M mir π₀ s₀ α B (fun {m} _ ↦ η m) c prev
            let π_next := policyMirrorStep mir (η _) st.1 st.2.1
            let Q_next := approxCriticStep M (α _) (c _) st.1 traj
            (Q_next, π_next, sEnd)) =
           (let st := approxStateOfTrace M mir π₀ s₀ α η B c prev
            let π_next := policyMirrorStep mir (η _) st.1 st.2.1
            let Q_next := approxCriticStep M (α _) (c _) st.1 traj
            (Q_next, π_next, sEnd))
    rw [ih]

/-- When the policy step size depends only on the iteration index $m$, `approxAdaptiveTracePMF`
reduces to `approxTracePMF`. -/
lemma approxAdaptiveTracePMF_const
    (M : FiniteMDP S A) (mir : MirrorMap A) (πb π₀ : S → PMF A) (s₀ : S)
    (α η : ℕ → ℝ) (B : ℕ → ℕ) (c : ∀ k, Fin (B k) → ℝ) (k : ℕ) :
    approxAdaptiveTracePMF M mir πb π₀ s₀ α B (fun {m} _ ↦ η m) c k =
      approxTracePMF M mir πb π₀ s₀ α η B c k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [approxAdaptiveTracePMF_succ, approxTracePMF_succ, ih]
    congr 1
    funext prev
    have hst := approxAdaptiveStateOfTrace_const M mir π₀ s₀ α η B c prev
    have hQ : approxAdaptiveQ M mir π₀ s₀ α B (fun {m} _ ↦ η m) c prev =
        approxQ M mir π₀ s₀ α η B c prev := congrArg Prod.fst hst
    have hPi : approxAdaptivePi M mir π₀ s₀ α B (fun {m} _ ↦ η m) c prev =
        approxPi M mir π₀ s₀ α η B c prev := congrArg (fun p ↦ p.2.1) hst
    have hCur : approxAdaptiveCurState M mir π₀ s₀ α B (fun {m} _ ↦ η m) c prev =
        approxCurState M mir π₀ s₀ α η B c prev := congrArg (fun p ↦ p.2.2) hst
    dsimp only
    rw [hQ, hPi, hCur]

end ApproxAdaptiveTraces

section HorizonDecay

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [DecidableEq S]

/-- Adaptive-step-size horizon decay sum
$\tilde\Xi(t) := \sum_{k=0}^{t-1} [1 - (1-\gamma)\alpha\tilde\sigma]^{t - 1 - k} B_k^{-1/2}$
from `\label{thm:Approximated-TD-AC-PMD:adaptive-step-size}`. -/
noncomputable def approxAdaptiveXi (M : FiniteMDP S A) (πb : S → PMF A)
    (hErg : ∀ π' : S → PMF A, (compStateTransitionMatrix M πb π').IsPrimitive)
    (α : ℝ) (B : ℕ → ℕ) (t : ℕ) : ℝ :=
  ∑ k ∈ Finset.range t,
    (1 - (1 - M.γ) * α * minCompSAProb M πb hErg) ^ (t - 1 - k) * Real.sqrt (B k : ℝ)⁻¹

lemma approxAdaptiveXi_def (M : FiniteMDP S A) (πb : S → PMF A)
    (hErg : ∀ π' : S → PMF A, (compStateTransitionMatrix M πb π').IsPrimitive)
    (α : ℝ) (B : ℕ → ℕ) (t : ℕ) :
    approxAdaptiveXi M πb hErg α B t =
      ∑ k ∈ Finset.range t,
        (1 - (1 - M.γ) * α * minCompSAProb M πb hErg) ^ (t - 1 - k) *
          Real.sqrt (B k : ℝ)⁻¹ := by rfl

/-- `approxAdaptiveXi` coincides with `expectedAdaptiveXi` evaluated at the uniform composed
stationary lower bound $\tilde\sigma = \mathrm{minCompSAProb}$. -/
lemma approxAdaptiveXi_eq_expectedAdaptiveXi (M : FiniteMDP S A) (πb : S → PMF A)
    (hErg : ∀ π' : S → PMF A, (compStateTransitionMatrix M πb π').IsPrimitive)
    (α : ℝ) (B : ℕ → ℕ) (t : ℕ) :
    approxAdaptiveXi M πb hErg α B t =
      expectedAdaptiveXi M α (minCompSAProb M πb hErg) B t := by rfl

@[simp]
lemma approxAdaptiveXi_zero (M : FiniteMDP S A) (πb : S → PMF A)
    (hErg : ∀ π' : S → PMF A, (compStateTransitionMatrix M πb π').IsPrimitive)
    (α : ℝ) (B : ℕ → ℕ) :
    approxAdaptiveXi M πb hErg α B 0 = 0 := by
  simp [approxAdaptiveXi_def]

lemma approxAdaptiveXi_succ (M : FiniteMDP S A) (πb : S → PMF A)
    (hErg : ∀ π' : S → PMF A, (compStateTransitionMatrix M πb π').IsPrimitive)
    (α : ℝ) (B : ℕ → ℕ) (t : ℕ) :
    approxAdaptiveXi M πb hErg α B (t + 1) =
      (1 - (1 - M.γ) * α * minCompSAProb M πb hErg) * approxAdaptiveXi M πb hErg α B t +
        Real.sqrt (B t : ℝ)⁻¹ := by
  rw [approxAdaptiveXi_eq_expectedAdaptiveXi, approxAdaptiveXi_eq_expectedAdaptiveXi]
  exact expectedAdaptiveXi_succ M α (minCompSAProb M πb hErg) B t

end HorizonDecay

section BregmanStepHelper

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S]

private lemma adaptive_step_bregman_bound (mir : MirrorMap A)
    {π_tilde π_prev : S → PMF A} (hπ_prev : ∀ s, pmfToVec (π_prev s) ∈ mir.rintDom)
    {α γ η η_k : ℝ} (hα0 : 0 ≤ α) (hγ0 : 0 ≤ γ) (hη_pos : 0 < η)
    (hη_adap : η * maxBregmanDiv mir π_tilde π_prev ≤ η_k) :
    (0 < η_k ∨ (η_k = 0 ∧ maxBregmanDiv mir π_tilde π_prev = 0)) ∧
      α * γ / η_k * maxBregmanDiv mir π_tilde π_prev ≤ α * γ * η⁻¹ := by
  let D := maxBregmanDiv mir π_tilde π_prev
  have hD_nn : 0 ≤ D := maxBregmanDiv_nonneg mir π_tilde π_prev hπ_prev
  have hcond : 0 < η_k ∨ (η_k = 0 ∧ D = 0) := by
    rcases hD_nn.eq_or_lt with hD0 | hDpos
    · have hη_nn : 0 ≤ η_k := by linarith [mul_nonneg hη_pos.le hD_nn]
      rcases hη_nn.eq_or_lt with h0 | hpos
      · exact Or.inr ⟨h0.symm, hD0.symm⟩
      · exact Or.inl hpos
    · exact Or.inl (lt_of_lt_of_le (mul_pos hη_pos hDpos) hη_adap)
  refine ⟨hcond, ?_⟩
  rcases hcond with hpos | ⟨_, hD0⟩
  · have h1 : D / η_k ≤ η⁻¹ := by
      rw [div_le_iff₀ hpos]
      have hmul := mul_le_mul_of_nonneg_left hη_adap (inv_nonneg.mpr hη_pos.le)
      rw [← mul_assoc, inv_mul_cancel₀ hη_pos.ne', one_mul] at hmul
      linarith
    calc α * γ / η_k * D
        = (α * γ) * (D / η_k) := by ring
      _ ≤ (α * γ) * η⁻¹ := mul_le_mul_of_nonneg_left h1 (mul_nonneg hα0 hγ0)
      _ = α * γ * η⁻¹ := by ring
  · change α * γ / η_k * D ≤ _
    rw [hD0, mul_zero]
    positivity

end BregmanStepHelper

section ApproxAdaptiveConvergence

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
variable [DecidableEq S] [DecidableEq A]

/-- **Linear critic convergence for Approximate TD-PMD (one-step form)**:
for any step $k$ along an `ApproxTrace`,
$\|Q^* - Q^{k+1}\|_\infty \le [1 - (1-\gamma)\alpha\tilde\sigma] \|Q^* - Q^k\|_\infty +
\frac{\alpha\gamma}{\eta_k} \|D^{\tilde\pi_k}_{\pi_k}\|_\infty +
\alpha \|\bar\omega_k\|_\infty$. -/
theorem approx_linear_critic_convergence_step (M : FiniteMDP S A) (mir : MirrorMap A)
    {πb : S → PMF A} (π₀ : S → PMF A) (hπ₀ : ∀ s, pmfToVec (π₀ s) ∈ mir.rintDom)
    (hExp : HasBehaviorExploration πb)
    (hErg : ∀ π' : S → PMF A, (compStateTransitionMatrix M πb π').IsPrimitive)
    (s₀ : S) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (B : ℕ → ℕ) (η : ∀ {k : ℕ}, ApproxTrace S A B k → ℝ) (c : ∀ k, Fin (B k) → ℝ)
    {k : ℕ} (prev : ApproxTrace S A B k) (traj : Fin (B k) → S × A × S × A × S) (sEnd : S)
    (π_tilde : S → PMF A)
    (hGreedy : IsGreedyPolicy (approxAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η c prev) π_tilde)
    (hη : 0 < η prev ∨ (η prev = 0 ∧
      maxBregmanDiv mir π_tilde (approxAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η c prev) = 0)) :
    let π_next := policyMirrorStep mir (η prev)
      (approxAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η c prev)
      (approxAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η c prev)
    ‖optQ M - approxAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η c (.step prev traj sEnd)‖ ≤
      (1 - (1 - M.γ) * α * minCompSAProb M πb hErg) *
          ‖optQ M - approxAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η c prev‖ +
        α * M.γ / η prev *
          maxBregmanDiv mir π_tilde (approxAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η c prev) +
        α * ‖approxStochNoise M (compStateActionDist M πb hErg π_next) π_next
          (approxAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η c prev) (c k) traj‖ := by
  intro π_next
  let Qk := approxAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η c prev
  let πk := approxAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η c prev
  let σ := compStateActionDist M πb hErg π_next
  let σ_min := minCompSAProb M πb hErg
  let ω := approxStochNoise M σ π_next Qk (c k) traj
  let D := maxBregmanDiv mir π_tilde πk
  have hγ0 : 0 ≤ M.γ := M.gamma_nonneg
  have h1γ : 0 < 1 - M.γ := sub_pos.mpr M.gamma_lt_one
  have hπk_rint : ∀ s, pmfToVec (πk s) ∈ mir.rintDom :=
    approxAdaptivePi_mem_rintDom M mir π₀ hπ₀ s₀ (fun _ ↦ α) B η c prev
  have hσ_nn : ∀ sa, 0 ≤ σ sa := (isProbDist_compStateActionDist M πb hErg π_next).nonneg
  have hσ_le : ∀ sa, σ sa ≤ 1 := compStateActionDist_le_one M πb hErg π_next
  have hσ_min_nn : 0 ≤ σ_min := (minCompSAProb_pos M hExp hErg).le
  have hσ_ge : ∀ sa, σ_min ≤ σ sa := minCompSAProb_le M πb hErg π_next
  have hσ_le1 : σ_min ≤ 1 := minCompSAProb_le_one M πb hErg
  have hD_nn : 0 ≤ D := maxBregmanDiv_nonneg mir π_tilde πk hπk_rint
  have hη_nn : 0 ≤ η prev := by
    rcases hη with h | ⟨h0, _⟩
    · exact h.le
    · exact h0.ge
  have hterm_nn : 0 ≤ α * M.γ / η prev * D := by positivity
  have hrhs_nn : 0 ≤ (1 - (1 - M.γ) * α * σ_min) * ‖optQ M - Qk‖ +
      α * M.γ / η prev * D + α * ‖ω‖ := by
    have hfac_nn : 0 ≤ 1 - (1 - M.γ) * α * σ_min := by
      have h1 : (1 - M.γ) * α ≤ 1 := by nlinarith [M.gamma_nonneg]
      have h2 : (1 - M.γ) * α * σ_min ≤ 1 * 1 := mul_le_mul h1 hσ_le1 hσ_min_nn zero_le_one
      linarith
    positivity
  have hQ_eq : approxAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η c (.step prev traj sEnd) =
      weightedBellmanOp M σ α π_next Qk + α • ω := by
    rw [approxAdaptiveQ_step]
    exact approxCriticStep_eq_weightedBellmanOp_add_noise M σ α (c k) Qk π_next traj
  rw [hQ_eq]
  change ‖optQ M - (weightedBellmanOp M σ α π_next Qk + α • ω)‖ ≤
    (1 - (1 - M.γ) * α * σ_min) * ‖optQ M - Qk‖ + α * M.γ / η prev * D + α * ‖ω‖
  rw [pi_norm_le_iff_of_nonneg hrhs_nn]
  intro sa
  rw [Pi.sub_apply, Real.norm_eq_abs, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    weightedBellmanOp_apply]
  have hrew : optQ M sa - (Qk sa + α * σ sa * (bellmanQOp M π_next Qk sa - Qk sa) + α * ω sa) =
      (1 - α * σ sa) * (optQ M sa - Qk sa) +
        α * σ sa * (optQ M sa - bellmanQOp M π_next Qk sa) - α * ω sa := by ring
  rw [hrew]
  have hcoef_nn : 0 ≤ 1 - α * σ sa := by nlinarith [hσ_le sa]
  have hopt_eq : optQ M sa = optBellmanQOp M (optQ M) sa :=
    (congrFun (optBellmanQOp_optQ M) sa).symm
  have hF_up : optQ M sa - bellmanQOp M π_next Qk sa ≤
      (optBellmanQOp M (optQ M) sa - optBellmanQOp M Qk sa) + M.γ / η prev * D := by
    have hge := bellmanQOp_policyMirrorStep_ge M mir πk π_tilde hπk_rint Qk hGreedy hη sa
    change optBellmanQOp M Qk sa - M.γ / η prev * D ≤ bellmanQOp M π_next Qk sa at hge
    rw [hopt_eq]
    linarith
  have hF_lo : optBellmanQOp M (optQ M) sa - optBellmanQOp M Qk sa ≤
      optQ M sa - bellmanQOp M π_next Qk sa := by
    have hle := bellmanQOp_le_optBellmanQOp M π_next Qk sa
    rw [hopt_eq]
    linarith
  have hQ_abs : |optQ M sa - Qk sa| ≤ ‖optQ M - Qk‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (optQ M - Qk) sa
  have hoptF_abs :
      |optBellmanQOp M (optQ M) sa - optBellmanQOp M Qk sa| ≤ M.γ * ‖optQ M - Qk‖ := by
    have h1 : |optBellmanQOp M (optQ M) sa - optBellmanQOp M Qk sa| ≤
        ‖optBellmanQOp M (optQ M) - optBellmanQOp M Qk‖ := by
      simpa [Real.norm_eq_abs] using
        norm_le_pi_norm (optBellmanQOp M (optQ M) - optBellmanQOp M Qk) sa
    exact h1.trans (norm_optBellmanQOp_sub_le M (optQ M) Qk)
  have hω_abs : |ω sa| ≤ ‖ω‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm ω sa
  have hQ1 : (1 - α * σ sa) * (optQ M sa - Qk sa) ≤ (1 - α * σ sa) * ‖optQ M - Qk‖ :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans hQ_abs) hcoef_nn
  have hQ2 : -(1 - α * σ sa) * ‖optQ M - Qk‖ ≤ (1 - α * σ sa) * (optQ M sa - Qk sa) := by
    have h := mul_le_mul_of_nonneg_left (abs_le.mp hQ_abs).1 hcoef_nn
    linarith
  have hF1 : α * σ sa * (optQ M sa - bellmanQOp M π_next Qk sa) ≤
      α * σ sa * (M.γ * ‖optQ M - Qk‖ + M.γ / η prev * D) := by
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hα0 (hσ_nn sa))
    linarith [(le_abs_self _).trans hoptF_abs]
  have hF2 : -(α * σ sa * (M.γ * ‖optQ M - Qk‖)) ≤
      α * σ sa * (optQ M sa - bellmanQOp M π_next Qk sa) := by
    have h1 : -(M.γ * ‖optQ M - Qk‖) ≤ optBellmanQOp M (optQ M) sa - optBellmanQOp M Qk sa := by
      linarith [neg_le_abs (optBellmanQOp M (optQ M) sa - optBellmanQOp M Qk sa), hoptF_abs]
    have h2 := mul_le_mul_of_nonneg_left (h1.trans hF_lo) (mul_nonneg hα0 (hσ_nn sa))
    linarith
  have hω1 : -(α * ω sa) ≤ α * ‖ω‖ := by
    have h := mul_le_mul_of_nonneg_left (abs_le.mp hω_abs).1 hα0
    linarith
  have hω2 : -(α * ‖ω‖) ≤ -(α * ω sa) := by
    have h := mul_le_mul_of_nonneg_left (abs_le.mp hω_abs).2 hα0
    linarith
  have hσD : α * σ sa * (M.γ / η prev * D) ≤ α * M.γ / η prev * D := by
    have h1 : α * σ sa * (M.γ / η prev * D) = σ sa * (α * M.γ / η prev * D) := by ring
    rw [h1]
    exact mul_le_of_le_one_left hterm_nn (hσ_le sa)
  have hsig : (1 - α * σ sa) * ‖optQ M - Qk‖ + α * σ sa * (M.γ * ‖optQ M - Qk‖) ≤
      (1 - (1 - M.γ) * α * σ_min) * ‖optQ M - Qk‖ := by
    have hid : (1 - α * σ sa) * ‖optQ M - Qk‖ + α * σ sa * (M.γ * ‖optQ M - Qk‖) =
        (1 - (1 - M.γ) * α * σ sa) * ‖optQ M - Qk‖ := by ring
    rw [hid]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h1 : (1 - M.γ) * α * σ_min ≤ (1 - M.γ) * α * σ sa :=
      mul_le_mul_of_nonneg_left (hσ_ge sa) (mul_nonneg h1γ.le hα0)
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Linear critic convergence for Approximate TD-PMD (`0 ≤ k ≤ K` truncated-trace form)**. -/
theorem approx_linear_critic_convergence (M : FiniteMDP S A) (mir : MirrorMap A)
    {πb : S → PMF A} (π₀ : S → PMF A) (hπ₀ : ∀ s, pmfToVec (π₀ s) ∈ mir.rintDom)
    (hExp : HasBehaviorExploration πb)
    (hErg : ∀ π' : S → PMF A, (compStateTransitionMatrix M πb π').IsPrimitive)
    (s₀ : S) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (B : ℕ → ℕ) (η : ∀ {k : ℕ}, ApproxTrace S A B k → ℝ) (c : ∀ k, Fin (B k) → ℝ)
    {K : ℕ} (t : ApproxTrace S A B (K + 1)) {k : ℕ} (hk : k ≤ K)
    (π_tilde : S → PMF A)
    (hGreedy : IsGreedyPolicy
      (approxAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η c
        (t.truncate (Nat.le_of_lt (Nat.lt_succ_of_le hk))))
      π_tilde)
    (hη : 0 < η (t.truncate (Nat.le_of_lt (Nat.lt_succ_of_le hk))) ∨
      (η (t.truncate (Nat.le_of_lt (Nat.lt_succ_of_le hk))) = 0 ∧
        maxBregmanDiv mir π_tilde
          (approxAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η c
            (t.truncate (Nat.le_of_lt (Nat.lt_succ_of_le hk)))) = 0)) :
    ∀ prev traj sEnd,
      t.truncate (Nat.succ_le_of_lt (Nat.lt_succ_of_le hk)) = .step prev traj sEnd →
    let π_next := policyMirrorStep mir (η prev)
      (approxAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η c prev)
      (approxAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η c prev)
    ‖optQ M - approxAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η c (.step prev traj sEnd)‖ ≤
      (1 - (1 - M.γ) * α * minCompSAProb M πb hErg) *
          ‖optQ M - approxAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η c prev‖ +
        α * M.γ / η prev *
          maxBregmanDiv mir π_tilde (approxAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η c prev) +
        α * ‖approxStochNoise M (compStateActionDist M πb hErg π_next) π_next
          (approxAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η c prev) (c k) traj‖ := by
  intro prev traj sEnd ht
  have hprev : t.truncate (Nat.le_of_lt (Nat.lt_succ_of_le hk)) = prev := by
    rw [← ApproxTrace.truncate_trans (Nat.le_succ k)
        (Nat.succ_le_of_lt (Nat.lt_succ_of_le hk)) t, ht,
      ApproxTrace.truncate_step_le (le_refl k), ApproxTrace.truncate_refl]
  rw [hprev] at hGreedy hη
  exact approx_linear_critic_convergence_step M mir π₀ hπ₀ hExp hErg s₀ hα0 hα1 B η c
    prev traj sEnd π_tilde hGreedy hη

/-- **Adaptive-trace stochastic noise bound for Approximate TD-PMD**:
under uniform weights $c_t^k = 1 / B_k$,
$\mathbb{E}\|\bar\omega_k\|_\infty \le
\bigl(\frac{4|\mathcal{S}||\mathcal{A}|}{(1-\gamma)^2}(1 + \frac{m}{1-\kappa})\bigr)^{1/2}
B_k^{-1/2}$. -/
theorem expVal_norm_approxAdaptiveStochNoise_le (M : FiniteMDP S A) (mir : MirrorMap A)
    (πb π₀ : S → PMF A) (s₀ : S)
    (α : ℕ → ℝ) (B : ℕ → ℕ) (η : ∀ {k : ℕ}, ApproxTrace S A B k → ℝ)
    (hErg : ∀ π' : S → PMF A, (compStateTransitionMatrix M πb π').IsPrimitive)
    {m κ : ℝ} (hm : 0 < m) (hκ : κ ∈ Set.Ioo (0 : ℝ) 1)
    (hmix : ∀ π' : S → PMF A, ∀ s : S, ∀ t : ℕ,
      tvDistVec (((compStateTransitionMatrix M πb π') ^ t) s)
        (stationaryCompDist M πb hErg π') ≤ m * κ ^ t)
    (hα : ∀ k, α k ∈ Set.Icc 0 1) (hB : ∀ k, 0 < B k) (k : ℕ) :
    expVal (approxAdaptiveTracePMF M mir πb π₀ s₀ α B η (fun j ↦ avgWeight (B j) 1) (k + 1))
      (fun t ↦ match t with
        | .step prev traj _ =>
          let Qk := approxAdaptiveQ M mir π₀ s₀ α B η (fun j ↦ avgWeight (B j) 1) prev
          let πk1 := policyMirrorStep mir (η prev) Qk
            (approxAdaptivePi M mir π₀ s₀ α B η (fun j ↦ avgWeight (B j) 1) prev)
          ‖approxStochNoise M (compStateActionDist M πb hErg πk1) πk1 Qk
            (avgWeight (B k) 1) traj‖) ≤
      Real.sqrt (4 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (1 - M.γ)⁻¹ ^ 2 *
        (1 + m * (1 - κ)⁻¹)) * Real.sqrt (B k : ℝ)⁻¹ := by
  let c := fun j ↦ avgWeight (B j) 1
  have htr := finite_support_approxAdaptiveTracePMF M mir πb π₀ s₀ α B η c k
  have hc0 : ∀ j t, 0 ≤ c j t := fun j t ↦ avgWeight_nonneg zero_le_one t
  have hc1 : ∀ j, ∑ t : Fin (B j), c j t = 1 := fun j ↦ sum_avgWeight_eq_one (hB j) zero_le_one
  rw [approxAdaptiveTracePMF_succ, expVal_bind htr (fun prev _ ↦
    finite_support_bind (finite_support_of_finite _) fun _ _ ↦ finite_support_pure _)]
  refine (expVal_mono_of_le htr fun prev ↦ ?_).trans_eq (expVal_const htr _)
  dsimp only
  rw [expVal_bind (finite_support_of_finite _) (fun _ _ ↦ finite_support_pure _)]
  simp only [expVal_pure]
  have hQk := approxAdaptiveTrace_Q_mem_Icc M mir π₀ s₀ α B η c hα hc0 hc1 prev
  exact expVal_approxRollout_norm_approxStochNoise_le M πb hErg hm hκ hmix (hB k) _ hQk _

/-- **Linear actor convergence for Approximate TD-PMD (one-step form)**:
$\|Q^* - Q^{\pi_{k+1}}\|_\infty \le \frac{1}{\alpha(1-\gamma)\tilde\sigma}
(\|Q^* - Q^{k+1}\|_\infty + \|Q^* - Q^k\|_\infty + \alpha \|\bar\omega_k\|_\infty)$. -/
theorem approx_linear_actor_convergence_step (M : FiniteMDP S A) (mir : MirrorMap A)
    {πb : S → PMF A} (π₀ : S → PMF A)
    (hExp : HasBehaviorExploration πb)
    (hErg : ∀ π' : S → PMF A, (compStateTransitionMatrix M πb π').IsPrimitive)
    (s₀ : S) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (B : ℕ → ℕ) (η : ∀ {k : ℕ}, ApproxTrace S A B k → ℝ) (c : ∀ k, Fin (B k) → ℝ)
    {k : ℕ} (prev : ApproxTrace S A B k) (traj : Fin (B k) → S × A × S × A × S) (sEnd : S) :
    ‖optQ M - policyQ M
        (approxAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η c (.step prev traj sEnd))‖ ≤
      (α * (1 - M.γ) * minCompSAProb M πb hErg)⁻¹ *
        (‖optQ M - approxAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η c (.step prev traj sEnd)‖ +
          ‖optQ M - approxAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η c prev‖ +
          α * ‖approxStochNoise M
            (compStateActionDist M πb hErg
              (approxAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η c (.step prev traj sEnd)))
            (approxAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η c (.step prev traj sEnd))
            (approxAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η c prev) (c k) traj‖) := by
  let πk1 := approxAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η c (.step prev traj sEnd)
  let Qk := approxAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η c prev
  let Qk1 := approxAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η c (.step prev traj sEnd)
  let σ := compStateActionDist M πb hErg πk1
  let σ_min := minCompSAProb M πb hErg
  let ω := approxStochNoise M σ πk1 Qk (c k) traj
  have h1γ : 0 < 1 - M.γ := sub_pos.mpr M.gamma_lt_one
  have hσ_min_pos : 0 < σ_min := minCompSAProb_pos M hExp hErg
  have hσ_le1 : σ_min ≤ 1 := minCompSAProb_le_one M πb hErg
  have hden_pos : 0 < α * (1 - M.γ) * σ_min := mul_pos (mul_pos hα0 h1γ) hσ_min_pos
  have hcontr_le1 : 1 - α * (1 - M.γ) * σ_min ≤ 1 := by linarith
  have hcontr_nn : 0 ≤ 1 - α * (1 - M.γ) * σ_min := by
    have h1 : α * (1 - M.γ) ≤ 1 := by nlinarith [M.gamma_nonneg]
    have h2 : α * (1 - M.γ) * σ_min ≤ 1 * 1 := mul_le_mul h1 hσ_le1 hσ_min_pos.le zero_le_one
    linarith
  have hQ_eq : Qk1 = weightedBellmanOp M σ α πk1 Qk + α • ω := by
    dsimp only [Qk1, Qk, ω, σ]
    rw [approxAdaptiveQ_step]
    exact approxCriticStep_eq_weightedBellmanOp_add_noise M _ α (c k) Qk πk1 traj
  have hdiff_eq : policyQ M πk1 - Qk1 =
      (weightedBellmanOp M σ α πk1 (policyQ M πk1) -
        weightedBellmanOp M σ α πk1 Qk) - α • ω := by
    rw [approxWeightedBellmanOp_policyQ M πb hErg α πk1, hQ_eq]
    ext sa; simp; ring
  have hsub1 : ‖policyQ M πk1 - Qk1‖ ≤
      ‖weightedBellmanOp M σ α πk1 (policyQ M πk1) -
        weightedBellmanOp M σ α πk1 Qk‖ + α * ‖ω‖ := by
    rw [hdiff_eq]
    calc ‖(weightedBellmanOp M σ α πk1 (policyQ M πk1) -
            weightedBellmanOp M σ α πk1 Qk) - α • ω‖
        ≤ ‖weightedBellmanOp M σ α πk1 (policyQ M πk1) -
            weightedBellmanOp M σ α πk1 Qk‖ + ‖α • ω‖ := norm_sub_le _ _
      _ = _ := by rw [norm_smul, Real.norm_of_nonneg hα0.le]
  have hcontr := norm_approxWeightedBellmanOp_sub_le M πb hErg hα0.le hα1 hσ_min_pos.le
    πk1 (minCompSAProb_le M πb hErg πk1) (policyQ M πk1) Qk
  have htri : ‖policyQ M πk1 - Qk‖ ≤ ‖optQ M - policyQ M πk1‖ + ‖optQ M - Qk‖ := by
    calc ‖policyQ M πk1 - Qk‖
        = ‖(optQ M - Qk) - (optQ M - policyQ M πk1)‖ := by congr 1; ext sa; simp; ring
      _ ≤ ‖optQ M - Qk‖ + ‖optQ M - policyQ M πk1‖ := norm_sub_le _ _
      _ = ‖optQ M - policyQ M πk1‖ + ‖optQ M - Qk‖ := add_comm _ _
  have hmain_sub : ‖policyQ M πk1 - Qk1‖ ≤
      (1 - α * (1 - M.γ) * σ_min) * ‖optQ M - policyQ M πk1‖ +
        ‖optQ M - Qk‖ + α * ‖ω‖ := by
    calc ‖policyQ M πk1 - Qk1‖
        ≤ (1 - α * (1 - M.γ) * σ_min) * ‖policyQ M πk1 - Qk‖ + α * ‖ω‖ :=
          hsub1.trans (add_le_add hcontr le_rfl)
      _ ≤ (1 - α * (1 - M.γ) * σ_min) *
            (‖optQ M - policyQ M πk1‖ + ‖optQ M - Qk‖) + α * ‖ω‖ := by
          gcongr
      _ = (1 - α * (1 - M.γ) * σ_min) * ‖optQ M - policyQ M πk1‖ +
            (1 - α * (1 - M.γ) * σ_min) * ‖optQ M - Qk‖ + α * ‖ω‖ := by ring
      _ ≤ (1 - α * (1 - M.γ) * σ_min) * ‖optQ M - policyQ M πk1‖ +
            1 * ‖optQ M - Qk‖ + α * ‖ω‖ := by
          gcongr
      _ = _ := by ring
  have hopt_tri :
      ‖optQ M - policyQ M πk1‖ ≤ ‖optQ M - Qk1‖ + ‖policyQ M πk1 - Qk1‖ := by
    calc ‖optQ M - policyQ M πk1‖
        = ‖(optQ M - Qk1) - (policyQ M πk1 - Qk1)‖ := by congr 1; ext sa; simp
      _ ≤ ‖optQ M - Qk1‖ + ‖policyQ M πk1 - Qk1‖ := norm_sub_le _ _
  have hmul : α * (1 - M.γ) * σ_min * ‖optQ M - policyQ M πk1‖ ≤
      ‖optQ M - Qk1‖ + ‖optQ M - Qk‖ + α * ‖ω‖ := by linarith
  exact (le_inv_mul_iff₀ hden_pos).mpr hmul

/-- **Linear actor convergence for Approximate TD-PMD (`0 ≤ k ≤ K` truncated-trace form)**. -/
theorem approx_linear_actor_convergence (M : FiniteMDP S A) (mir : MirrorMap A)
    {πb : S → PMF A} (π₀ : S → PMF A)
    (hExp : HasBehaviorExploration πb)
    (hErg : ∀ π' : S → PMF A, (compStateTransitionMatrix M πb π').IsPrimitive)
    (s₀ : S) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (B : ℕ → ℕ) (η : ∀ {k : ℕ}, ApproxTrace S A B k → ℝ) (c : ∀ k, Fin (B k) → ℝ)
    {K : ℕ} (t : ApproxTrace S A B (K + 1)) {k : ℕ} (hk : k ≤ K) :
    ∀ prev traj sEnd,
      t.truncate (Nat.succ_le_of_lt (Nat.lt_succ_of_le hk)) = .step prev traj sEnd →
    ‖optQ M - policyQ M
        (approxAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η c (.step prev traj sEnd))‖ ≤
      (α * (1 - M.γ) * minCompSAProb M πb hErg)⁻¹ *
        (‖optQ M - approxAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η c (.step prev traj sEnd)‖ +
          ‖optQ M - approxAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η c prev‖ +
          α * ‖approxStochNoise M
            (compStateActionDist M πb hErg
              (approxAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η c (.step prev traj sEnd)))
            (approxAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η c (.step prev traj sEnd))
            (approxAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η c prev) (c k) traj‖) := by
  intro prev traj sEnd _
  exact approx_linear_actor_convergence_step M mir π₀ hExp hErg s₀ hα0 hα1 B η c prev traj sEnd

/-- **Expected critic error bound for Approximate TD-PMD with adaptive step sizes**:
for every $t \ge 0$,
$\mathbb{E}\|Q^* - Q^t\|_\infty \le [1 - (1-\gamma)\alpha\tilde\sigma]^t (1-\gamma)^{-1} +
\frac{\gamma}{\eta(1-\gamma)\tilde\sigma} + \alpha C_1 \tilde\Xi(t)$. -/
theorem expVal_norm_optQ_sub_approxAdaptiveQ_le (M : FiniteMDP S A) (mir : MirrorMap A)
    {πb : S → PMF A} (π₀ : S → PMF A) (hπ₀ : ∀ s, pmfToVec (π₀ s) ∈ mir.rintDom)
    (hExp : HasBehaviorExploration πb)
    (hErg : ∀ π' : S → PMF A, (compStateTransitionMatrix M πb π').IsPrimitive)
    {m κ : ℝ} (hm : 0 < m) (hκ : κ ∈ Set.Ioo (0 : ℝ) 1)
    (hmix : ∀ π' : S → PMF A, ∀ s : S, ∀ t : ℕ,
      tvDistVec (((compStateTransitionMatrix M πb π') ^ t) s)
        (stationaryCompDist M πb hErg π') ≤ m * κ ^ t)
    (s₀ : S) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (B : ℕ → ℕ) (hB : ∀ k, 0 < B k)
    (η_fn : ∀ {k : ℕ}, ApproxTrace S A B k → ℝ)
    (π_tilde : ∀ {k : ℕ}, ApproxTrace S A B k → S → PMF A)
    (hGreedy : ∀ {k : ℕ} (tr : ApproxTrace S A B k),
      IsGreedyPolicy
        (approxAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn (fun j ↦ avgWeight (B j) 1) tr)
        (π_tilde tr))
    {η : ℝ} (hη_pos : 0 < η)
    (hη_adap : ∀ {k : ℕ} (tr : ApproxTrace S A B k),
      η * maxBregmanDiv mir (π_tilde tr)
        (approxAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η_fn (fun j ↦ avgWeight (B j) 1) tr) ≤
        η_fn tr)
    (t : ℕ) :
    let σ_min := minCompSAProb M πb hErg
    let C₁ := Real.sqrt (4 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (1 - M.γ)⁻¹ ^ 2 *
      (1 + m * (1 - κ)⁻¹))
    expVal (approxAdaptiveTracePMF M mir πb π₀ s₀ (fun _ ↦ α) B η_fn
        (fun j ↦ avgWeight (B j) 1) t)
      (fun tr ↦ ‖optQ M -
        approxAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn (fun j ↦ avgWeight (B j) 1) tr‖) ≤
      (1 - (1 - M.γ) * α * σ_min) ^ t * (1 - M.γ)⁻¹ +
        M.γ / (η * (1 - M.γ) * σ_min) +
        α * C₁ * approxAdaptiveXi M πb hErg α B t := by
  intro σ_min C₁
  let c := fun j ↦ avgWeight (B j) 1
  let q : ℝ := 1 - (1 - M.γ) * α * σ_min
  have hγ0 : 0 ≤ M.γ := M.gamma_nonneg
  have h1γ : 0 < 1 - M.γ := sub_pos.mpr M.gamma_lt_one
  have hσ_pos : 0 < σ_min := minCompSAProb_pos M hExp hErg
  have hσ_le1 : σ_min ≤ 1 := minCompSAProb_le_one M πb hErg
  have hq0 : 0 ≤ q := by
    have h1 : (1 - M.γ) * α ≤ 1 := by nlinarith [M.gamma_nonneg]
    have h2 : (1 - M.γ) * α * σ_min ≤ 1 * 1 := mul_le_mul h1 hσ_le1 hσ_pos.le zero_le_one
    dsimp [q]; linarith
  have hC₁_nn : 0 ≤ C₁ := Real.sqrt_nonneg _
  induction t with
  | zero =>
    rw [approxAdaptiveTracePMF_zero, expVal_pure, approxAdaptiveQ_init, sub_zero, pow_zero,
      one_mul, approxAdaptiveXi_zero, mul_zero, add_zero]
    have h1 : ‖optQ M‖ ≤ (1 - M.γ)⁻¹ := norm_optQ_le M
    have h2 : 0 ≤ M.γ / (η * (1 - M.γ) * σ_min) := by positivity
    linarith
  | succ t ih =>
    let p_t := approxAdaptiveTracePMF M mir πb π₀ s₀ (fun _ ↦ α) B η_fn c t
    let p_t1 := approxAdaptiveTracePMF M mir πb π₀ s₀ (fun _ ↦ α) B η_fn c (t + 1)
    have hp_t1 : p_t1.support.Finite :=
      finite_support_approxAdaptiveTracePMF M mir πb π₀ s₀ (fun _ ↦ α) B η_fn c (t + 1)
    have hstep_pt : ∀ tr : ApproxTrace S A B (t + 1),
        ‖optQ M - approxAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn c tr‖ ≤
          q * ‖optQ M - approxAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn c
                (tr.truncate (Nat.le_succ t))‖ +
            α * M.γ * η⁻¹ +
            α * (match tr with
              | .step prev traj _ =>
                let Qk := approxAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn c prev
                let πk1 := policyMirrorStep mir (η_fn prev) Qk
                  (approxAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η_fn c prev)
                ‖approxStochNoise M (compStateActionDist M πb hErg πk1) πk1 Qk (c t) traj‖) := by
      intro tr
      cases tr with
      | step prev traj sEnd =>
        rw [ApproxTrace.truncate_step_le (le_refl t), ApproxTrace.truncate_refl]
        have ⟨hcond, hD_le⟩ := adaptive_step_bregman_bound mir
          (approxAdaptivePi_mem_rintDom M mir π₀ hπ₀ s₀ (fun _ ↦ α) B η_fn c prev)
          hα0.le M.gamma_nonneg hη_pos (hη_adap prev)
        have hlin := approx_linear_critic_convergence_step M mir π₀ hπ₀ hExp hErg s₀ hα0.le hα1
          B η_fn c prev traj sEnd (π_tilde prev) (hGreedy prev) hcond
        dsimp only at hlin ⊢
        exact hlin.trans (add_le_add (add_le_add le_rfl hD_le) le_rfl)
    have hexp_mono := expVal_mono_of_le hp_t1 hstep_pt
    have hsplit_exp :
        expVal p_t1 (fun tr ↦
            q * ‖optQ M - approxAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn c
                  (tr.truncate (Nat.le_succ t))‖ +
              α * M.γ * η⁻¹ +
              α * (match tr with
                | .step prev traj _ =>
                  let Qk := approxAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn c prev
                  let πk1 := policyMirrorStep mir (η_fn prev) Qk
                    (approxAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η_fn c prev)
                  ‖approxStochNoise M (compStateActionDist M πb hErg πk1) πk1 Qk (c t) traj‖)) =
          q * expVal p_t (fun prev ↦
              ‖optQ M - approxAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn c prev‖) +
            α * M.γ * η⁻¹ +
            α * expVal p_t1 (fun tr ↦ match tr with
              | .step prev traj _ =>
                let Qk := approxAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn c prev
                let πk1 := policyMirrorStep mir (η_fn prev) Qk
                  (approxAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η_fn c prev)
                ‖approxStochNoise M (compStateActionDist M πb hErg πk1) πk1 Qk (c t) traj‖) := by
      rw [expVal_add hp_t1, expVal_add hp_t1, expVal_const hp_t1,
        expVal_mul_left hp_t1, expVal_mul_left hp_t1]
      congr 2
      congr 1
      exact expVal_approxAdaptiveTracePMF_truncate M mir πb π₀ s₀ (fun _ ↦ α) B η_fn c
        (Nat.le_succ t)
        (fun prev ↦ ‖optQ M - approxAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn c prev‖)
    have hnoise := expVal_norm_approxAdaptiveStochNoise_le M mir πb π₀ s₀ (fun _ ↦ α) B η_fn hErg
      hm hκ hmix (fun _ ↦ ⟨hα0.le, hα1⟩) hB t
    have hcomb : expVal p_t1 (fun tr ↦
          ‖optQ M - approxAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn c tr‖) ≤
        q * (q ^ t * (1 - M.γ)⁻¹ + M.γ / (η * (1 - M.γ) * σ_min) +
            α * C₁ * approxAdaptiveXi M πb hErg α B t) +
          α * M.γ * η⁻¹ + α * (C₁ * Real.sqrt (B t : ℝ)⁻¹) := by
      calc expVal p_t1 (fun tr ↦
              ‖optQ M - approxAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn c tr‖)
          ≤ q * expVal p_t (fun prev ↦
                ‖optQ M - approxAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn c prev‖) +
              α * M.γ * η⁻¹ +
              α * expVal p_t1 (fun tr ↦ match tr with
                | .step prev traj _ =>
                  let Qk := approxAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn c prev
                  let πk1 := policyMirrorStep mir (η_fn prev) Qk
                    (approxAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η_fn c prev)
                  ‖approxStochNoise M (compStateActionDist M πb hErg πk1) πk1 Qk (c t) traj‖) :=
            hexp_mono.trans_eq hsplit_exp
        _ ≤ q * (q ^ t * (1 - M.γ)⁻¹ + M.γ / (η * (1 - M.γ) * σ_min) +
              α * C₁ * approxAdaptiveXi M πb hErg α B t) +
            α * M.γ * η⁻¹ + α * (C₁ * Real.sqrt (B t : ℝ)⁻¹) :=
            add_le_add (add_le_add (mul_le_mul_of_nonneg_left ih hq0) le_rfl)
              (mul_le_mul_of_nonneg_left hnoise hα0.le)
    refine hcomb.trans_eq ?_
    have hgeom : q * (M.γ / (η * (1 - M.γ) * σ_min)) + α * M.γ * η⁻¹ =
        M.γ / (η * (1 - M.γ) * σ_min) := by
      dsimp [q]
      field_simp [hη_pos.ne', h1γ.ne', hσ_pos.ne']
      ring
    have hxi :
        q * (α * C₁ * approxAdaptiveXi M πb hErg α B t) + α * (C₁ * Real.sqrt (B t : ℝ)⁻¹) =
          α * C₁ * approxAdaptiveXi M πb hErg α B (t + 1) := by
      rw [approxAdaptiveXi_succ]
      dsimp [q, σ_min]
      ring
    calc q * (q ^ t * (1 - M.γ)⁻¹ + M.γ / (η * (1 - M.γ) * σ_min) +
            α * C₁ * approxAdaptiveXi M πb hErg α B t) +
          α * M.γ * η⁻¹ + α * (C₁ * Real.sqrt (B t : ℝ)⁻¹)
        = (q * q ^ t) * (1 - M.γ)⁻¹ +
            (q * (M.γ / (η * (1 - M.γ) * σ_min)) + α * M.γ * η⁻¹) +
            (q * (α * C₁ * approxAdaptiveXi M πb hErg α B t) +
              α * (C₁ * Real.sqrt (B t : ℝ)⁻¹)) := by ring
      _ = q ^ (t + 1) * (1 - M.γ)⁻¹ + M.γ / (η * (1 - M.γ) * σ_min) +
            α * C₁ * approxAdaptiveXi M πb hErg α B (t + 1) := by
          rw [← pow_succ', hgeom, hxi]

/-- **Adaptive-step-size convergence theorem for Approximate TD-PMD**:
last-iterate policy value error bound for **Approximate TD-PMD** with constant critic step size
$\alpha \in (0, 1]$,
adaptive policy step sizes $\eta_k \ge \eta \|D^{\tilde\pi_k}_{\pi_k}\|_\infty$ ($\eta > 0$),
and uniform weights $c_t^k = 1 / B_k$ for any $K \ge 1$. -/
theorem approx_td_pmd_adaptive_step_size (M : FiniteMDP S A) (mir : MirrorMap A)
    {πb : S → PMF A} (π₀ : S → PMF A) (hπ₀ : ∀ s, pmfToVec (π₀ s) ∈ mir.rintDom)
    (hExp : HasBehaviorExploration πb)
    (hErg : ∀ π' : S → PMF A, (compStateTransitionMatrix M πb π').IsPrimitive)
    {m κ : ℝ} (hm : 0 < m) (hκ : κ ∈ Set.Ioo (0 : ℝ) 1)
    (hmix : ∀ π' : S → PMF A, ∀ s : S, ∀ t : ℕ,
      tvDistVec (((compStateTransitionMatrix M πb π') ^ t) s)
        (stationaryCompDist M πb hErg π') ≤ m * κ ^ t)
    (s₀ : S) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (B : ℕ → ℕ) (hB : ∀ k, 0 < B k)
    (η_fn : ∀ {k : ℕ}, ApproxTrace S A B k → ℝ)
    (π_tilde : ∀ {k : ℕ}, ApproxTrace S A B k → S → PMF A)
    (hGreedy : ∀ {k : ℕ} (tr : ApproxTrace S A B k),
      IsGreedyPolicy
        (approxAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn (fun j ↦ avgWeight (B j) 1) tr)
        (π_tilde tr))
    {η : ℝ} (hη_pos : 0 < η)
    (hη_adap : ∀ {k : ℕ} (tr : ApproxTrace S A B k),
      η * maxBregmanDiv mir (π_tilde tr)
        (approxAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η_fn (fun j ↦ avgWeight (B j) 1) tr) ≤
        η_fn tr)
    {K : ℕ} (hK : 1 ≤ K) :
    let σ_min := minCompSAProb M πb hErg
    let C₁ := Real.sqrt (4 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * (1 - M.γ)⁻¹ ^ 2 *
      (1 + m * (1 - κ)⁻¹))
    expVal (approxAdaptiveTracePMF M mir πb π₀ s₀ (fun _ ↦ α) B η_fn
        (fun j ↦ avgWeight (B j) 1) K)
      (fun tr ↦ ‖optQ M - policyQ M
        (approxAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η_fn (fun j ↦ avgWeight (B j) 1) tr)‖) ≤
      2 / (α * σ_min * (1 - M.γ) ^ 2) * (1 - (1 - M.γ) * α * σ_min) ^ (K - 1) +
        2 * M.γ / (α * η * (1 - M.γ) ^ 2 * σ_min ^ 2) +
        C₁ / (σ_min * (1 - M.γ)) *
          ((B (K - 1) : ℝ)⁻¹.sqrt + approxAdaptiveXi M πb hErg α B K +
            approxAdaptiveXi M πb hErg α B (K - 1)) := by
  intro σ_min C₁
  obtain ⟨K', rfl⟩ := Nat.exists_eq_add_of_le' hK
  simp only [Nat.add_sub_cancel]
  let c := fun j ↦ avgWeight (B j) 1
  let p_K1 := approxAdaptiveTracePMF M mir πb π₀ s₀ (fun _ ↦ α) B η_fn c (K' + 1)
  let p_K := approxAdaptiveTracePMF M mir πb π₀ s₀ (fun _ ↦ α) B η_fn c K'
  have hp_K1 : p_K1.support.Finite :=
    finite_support_approxAdaptiveTracePMF M mir πb π₀ s₀ (fun _ ↦ α) B η_fn c (K' + 1)
  have h1γ : 0 < 1 - M.γ := sub_pos.mpr M.gamma_lt_one
  have hσ_pos : 0 < σ_min := minCompSAProb_pos M hExp hErg
  have hσ_le1 : σ_min ≤ 1 := minCompSAProb_le_one M πb hErg
  have hden_pos : 0 < α * (1 - M.γ) * σ_min := mul_pos (mul_pos hα0 h1γ) hσ_pos
  let q : ℝ := 1 - (1 - M.γ) * α * σ_min
  have hq0 : 0 ≤ q := by
    have h1 : (1 - M.γ) * α ≤ 1 := by nlinarith [M.gamma_nonneg]
    have h2 : (1 - M.γ) * α * σ_min ≤ 1 * 1 := mul_le_mul h1 hσ_le1 hσ_pos.le zero_le_one
    dsimp [q]; linarith
  have hq1 : q ≤ 1 := by
    have : 0 ≤ (1 - M.γ) * α * σ_min := by positivity
    dsimp [q]; linarith
  have hact_pt : ∀ tr : ApproxTrace S A B (K' + 1),
      ‖optQ M - policyQ M (approxAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η_fn c tr)‖ ≤
        (α * (1 - M.γ) * σ_min)⁻¹ *
          (‖optQ M - approxAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn c tr‖ +
            ‖optQ M - approxAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn c
              (tr.truncate (Nat.le_succ K'))‖ +
            α * (match tr with
              | .step prev traj _ =>
                let Qk := approxAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn c prev
                let πk1 := policyMirrorStep mir (η_fn prev) Qk
                  (approxAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η_fn c prev)
                ‖approxStochNoise M (compStateActionDist M πb hErg πk1)
                  πk1 Qk (c K') traj‖)) := by
    intro tr
    cases tr with
    | step prev traj sEnd =>
      rw [ApproxTrace.truncate_step_le (le_refl K'), ApproxTrace.truncate_refl]
      exact approx_linear_actor_convergence_step M mir π₀ hExp hErg s₀ hα0 hα1 B η_fn c
        prev traj sEnd
  have hexp_act : expVal p_K1 (fun tr ↦
        ‖optQ M - policyQ M (approxAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η_fn c tr)‖) ≤
      (α * (1 - M.γ) * σ_min)⁻¹ *
        (expVal p_K1 (fun tr ↦
            ‖optQ M - approxAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn c tr‖) +
          expVal p_K (fun prev ↦
            ‖optQ M - approxAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn c prev‖) +
          α * expVal p_K1 (fun tr ↦ match tr with
            | .step prev traj _ =>
              let Qk := approxAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn c prev
              let πk1 := policyMirrorStep mir (η_fn prev) Qk
                (approxAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η_fn c prev)
              ‖approxStochNoise M (compStateActionDist M πb hErg πk1) πk1 Qk (c K') traj‖)) := by
    refine (expVal_mono_of_le hp_K1 hact_pt).trans_eq ?_
    rw [expVal_mul_left hp_K1, expVal_add hp_K1, expVal_add hp_K1, expVal_mul_left hp_K1]
    congr 2
    congr 1
    exact expVal_approxAdaptiveTracePMF_truncate M mir πb π₀ s₀ (fun _ ↦ α) B η_fn c
      (Nat.le_succ K')
      (fun prev ↦ ‖optQ M - approxAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn c prev‖)
  have hQ_K1 := expVal_norm_optQ_sub_approxAdaptiveQ_le M mir π₀ hπ₀ hExp hErg hm hκ hmix s₀
    hα0 hα1 B hB η_fn π_tilde hGreedy hη_pos hη_adap (K' + 1)
  have hQ_K := expVal_norm_optQ_sub_approxAdaptiveQ_le M mir π₀ hπ₀ hExp hErg hm hκ hmix s₀
    hα0 hα1 B hB η_fn π_tilde hGreedy hη_pos hη_adap K'
  have hnoise := expVal_norm_approxAdaptiveStochNoise_le M mir πb π₀ s₀ (fun _ ↦ α) B η_fn hErg
    hm hκ hmix (fun _ ↦ ⟨hα0.le, hα1⟩) hB K'
  have hpow_le : q ^ (K' + 1) ≤ q ^ K' := by
    rw [pow_succ']
    exact mul_le_of_le_one_left (pow_nonneg hq0 K') hq1
  have hsum_le :
      expVal p_K1 (fun tr ↦
          ‖optQ M - approxAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn c tr‖) +
        expVal p_K (fun prev ↦
          ‖optQ M - approxAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn c prev‖) +
        α * expVal p_K1 (fun tr ↦ match tr with
          | .step prev traj _ =>
            let Qk := approxAdaptiveQ M mir π₀ s₀ (fun _ ↦ α) B η_fn c prev
            let πk1 := policyMirrorStep mir (η_fn prev) Qk
              (approxAdaptivePi M mir π₀ s₀ (fun _ ↦ α) B η_fn c prev)
            ‖approxStochNoise M (compStateActionDist M πb hErg πk1) πk1 Qk (c K') traj‖) ≤
      (2 * q ^ K' * (1 - M.γ)⁻¹ + 2 * (M.γ / (η * (1 - M.γ) * σ_min))) +
        α * C₁ * ((B K' : ℝ)⁻¹.sqrt + approxAdaptiveXi M πb hErg α B (K' + 1) +
          approxAdaptiveXi M πb hErg α B K') := by
    have h1 : q ^ (K' + 1) * (1 - M.γ)⁻¹ ≤ q ^ K' * (1 - M.γ)⁻¹ :=
      mul_le_mul_of_nonneg_right hpow_le (inv_nonneg.mpr h1γ.le)
    have h2 := mul_le_mul_of_nonneg_left hnoise hα0.le
    dsimp only [p_K1, p_K, c, σ_min, C₁] at hQ_K1 hQ_K hnoise ⊢
    linarith
  have hscaled := hexp_act.trans (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hden_pos.le))
  refine hscaled.trans_eq ?_
  dsimp only [q]
  field_simp [hα0.ne', h1γ.ne', hσ_pos.ne', hη_pos.ne']

end ApproxAdaptiveConvergence

end Papers.arxiv_2512_24056
