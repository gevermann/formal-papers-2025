module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riya Sultana, Khushboo Agarwal, and
   Veeraruna Kavitha, "Queue or lounge: strategic design for strategic customers",
   arXiv:2504.19889 (v1, 2025-04-28), https://arxiv.org/abs/2504.19889. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FosterDrift
public import Papers.arxiv_2504_19889.CustomerChoice
public import TauCeti.Probability.Kernel.PMF

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Kernel.Invariance

/-!
# Queue–Lounge Continuous-Time Markov Chain, Stability, and $M/M/1$ Law

Formalization of Section 4 (Introduction and Section 4.1) of Riya Sultana,
Khushboo Agarwal, and Veeraruna Kavitha, *Queue or lounge: strategic design for strategic
customers* (`arXiv:2504.19889v1`):

* Active state space `ActiveState B := {s : ℕ × ℕ // s.2 ≤ B ∧ (s.1 = 0 → s.2 = 0)}`, enforcing
  lounge threshold `l ≤ B` and Assumption `A.1` (an empty queue cannot coexist with an occupied
  lounge).
* Off-diagonal transition rates `queueLoungeRate` (`main.tex` lines 817–843), total exit rate
  bound `queueLoungeUnifRate`, and the genuine uniformized Markov kernel
  `queueLoungeKernel : Kernel (ActiveState B) (ActiveState B)` via `Kernel.ofPMF`.
* Proof of irreducibility (`isIrreducible_queueLoungeKernel`) for all `λ, μ, ν > 0`, `A, B : ℕ`,
  and Foster–Lyapunov positive recurrence (`existsUnique_stationary_queueLoungeKernel`) via
  `ProbabilityTheory.Kernel.existsUnique_invariant_probabilityMeasure_of_foster_real` with linear
  Lyapunov function `V(q, l) = q + l` outside `(0, 0)` when `ρ = λ / μ < 1`.
* Exact $M/M/1$ total-occupancy law (`\eqref{eqn_prob_n_cust}`): for every `n : ℕ`, the
  stationary probability of `q + l = n` equals `ρ ^ n * (1 - ρ)` (`levelMass_stationary_eq`,
  `sum_stationary_level_eq`).

## Main declarations

* `Papers.arxiv_2504_19889.ActiveState`, `Papers.arxiv_2504_19889.ActiveState.zero`:
  active state space under `A.1`.
* `Papers.arxiv_2504_19889.queueLoungeRate`, `Papers.arxiv_2504_19889.queueLoungeUnifRate`,
  `Papers.arxiv_2504_19889.queueLoungeKernel`:
  CTMC rates and uniformized Markov kernel.
* `Papers.arxiv_2504_19889.isIrreducible_queueLoungeKernel`,
  `Papers.arxiv_2504_19889.existsUnique_stationary_queueLoungeKernel`:
  irreducibility and Foster stability.
* `Papers.arxiv_2504_19889.stationaryMeasure`, `Papers.arxiv_2504_19889.levelMass`,
  `Papers.arxiv_2504_19889.stateProb`:
  stationary law, level-occupancy mass, and individual state probabilities.
* `Papers.arxiv_2504_19889.invariant_flux_level_cut`,
  `Papers.arxiv_2504_19889.levelMass_stationary_eq`,
  `Papers.arxiv_2504_19889.sum_stationary_level_eq`:
  M/M/1 total-occupancy law `\eqref{eqn_prob_n_cust}`.

## Source correspondence

* `main.tex` (2025-04-28), Section 4:
  * `\ref{a1}`, `\ref{a2}`: `ActiveState`, stability under `λ < μ`.
  * Section 4 rates (lines 809–843): `queueLoungeRate`, `queueLoungeKernel`.
  * Section 4.1 (lines 876–885), `\eqref{eqn_prob_n_cust}`:
    `existsUnique_stationary_queueLoungeKernel`, `levelMass_stationary_eq`,
    `sum_stationary_level_eq`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace Papers.arxiv_2504_19889

/-! ### 1. Active state space, CTMC rates, and uniformized Markov kernel -/

section StateAndKernel

/-- Active states `(q, l)` with `l ≤ B` satisfying Assumption `A.1` (`q = 0 → l = 0`). -/
abbrev ActiveState (B : ℕ) : Type :=
  {s : ℕ × ℕ // s.2 ≤ B ∧ (s.1 = 0 → s.2 = 0)}

/-- The empty state `(0, 0)` in `ActiveState B`. -/
def ActiveState.zero (B : ℕ) : ActiveState B :=
  ⟨(0, 0), Nat.zero_le B, fun _ ↦ rfl⟩

@[simp, grind =]
theorem ActiveState.zero_val (B : ℕ) : (ActiveState.zero B).1 = (0, 0) := rfl

/-- Total occupancy `q + l` of an active state `(q, l)`. -/
def ActiveState.total {B : ℕ} (s : ActiveState B) : ℕ := s.1.1 + s.1.2

@[simp, grind =]
theorem ActiveState.total_eq {B : ℕ} (s : ActiveState B) : s.total = s.1.1 + s.1.2 := rfl

/-- Construct an active state at queue length `q + 1` and lounge occupancy `l ≤ B`. -/
def ActiveState.mkSucc {B : ℕ} (q l : ℕ) (hl : l ≤ B) : ActiveState B :=
  ⟨(q + 1, l), hl, fun h ↦ absurd h (Nat.succ_ne_zero q)⟩

@[simp, grind =]
theorem ActiveState.mkSucc_val {B : ℕ} (q l : ℕ) (hl : l ≤ B) :
    (ActiveState.mkSucc q l hl).1 = (q + 1, l) := rfl

/-- Assumption `A.1`: when the queue is empty (`q = 0`), the lounge is also empty (`l = 0`). -/
lemma ActiveState.lounge_eq_zero_of_queue_zero {B : ℕ} {s : ActiveState B} (hq : s.1.1 = 0) :
    s.1.2 = 0 := s.2.2 hq

/-- Any active state with total occupancy `0` equals `ActiveState.zero B`. -/
lemma ActiveState.eq_zero_of_total_eq_zero {B : ℕ} {s : ActiveState B} (ht : s.total = 0) :
    s = ActiveState.zero B := by
  ext <;> dsimp only [ActiveState.zero_val, ActiveState.total_eq] at ht ⊢ <;> omega

/-- Every sublevel set `{s : ActiveState B | s.total ≤ n}` is finite. -/
lemma ActiveState.mem_total_finite (B n : ℕ) :
    {s : ActiveState B | s.total ≤ n}.Finite := by
  have hsub : {s : ActiveState B | s.total ≤ n} ⊆
      Subtype.val ⁻¹' ((Set.Iic n) ×ˢ (Set.Iic n)) := fun s hs ↦
    ⟨Nat.le_trans (Nat.le_add_right _ _) hs, Nat.le_trans (Nat.le_add_left _ _) hs⟩
  exact (((Set.finite_le_nat n).prod (Set.finite_le_nat n)).preimage
    Subtype.val_injective.injOn).subset hsub

/-- Neighbor states of `s : ActiveState B` corresponding to arrival, service completion, and
lounge-to-queue transfer. Under Assumption `A.1`, departing from `(1, l)` with `l > 0`
moves a customer immediately from lounge to queue, producing `(1, l - 1)`. -/
def arrivalTarget (A B : ℕ) (s : ActiveState B) : ActiveState B :=
  ⟨if A < s.1.1 ∧ s.1.2 < B then (s.1.1, s.1.2 + 1) else (s.1.1 + 1, s.1.2), by
    split_ifs with h
    · refine ⟨Nat.succ_le_of_lt h.2, fun h0 ↦ ?_⟩
      change s.1.1 = 0 at h0
      omega
    · refine ⟨s.2.1, fun h0 ↦ h0.elim⟩⟩

/-- Service-completion target of `s : ActiveState B` (self-loop at `(0, 0)`). -/
def serviceTarget (B : ℕ) (s : ActiveState B) : ActiveState B :=
  ⟨if s.1.1 = 0 then (0, 0)
   else if 0 < s.1.2 ∧ s.1.1 = 1 then (1, s.1.2 - 1)
   else (s.1.1 - 1, s.1.2), by
    split_ifs with h0 h1
    · exact ⟨Nat.zero_le B, fun _ ↦ rfl⟩
    · exact ⟨Nat.le_trans (Nat.sub_le _ _) s.2.1, fun h ↦ h.elim⟩
    · refine ⟨s.2.1, fun hq ↦ ?_⟩
      change s.1.1 - 1 = 0 at hq
      have hq1 : s.1.1 = 1 := by omega
      by_cases hl0 : s.1.2 = 0
      · exact hl0
      · exact absurd ⟨Nat.pos_of_ne_zero hl0, hq1⟩ h1⟩

/-- Lounge-return target of `s : ActiveState B` (self-loop when `l = 0`). -/
def loungeReturnTarget (B : ℕ) (s : ActiveState B) : ActiveState B :=
  ⟨if 0 < s.1.2 then (s.1.1 + 1, s.1.2 - 1) else s.1, by
    split_ifs with h
    · exact ⟨Nat.le_trans (Nat.sub_le _ _) s.2.1, fun h0 ↦ h0.elim⟩
    · exact s.2⟩

@[simp, grind =]
theorem arrivalTarget_eq {A B : ℕ} (s : ActiveState B) :
    (arrivalTarget A B s).1 =
      if A < s.1.1 ∧ s.1.2 < B then (s.1.1, s.1.2 + 1) else (s.1.1 + 1, s.1.2) := rfl

@[simp, grind =]
theorem serviceTarget_eq {B : ℕ} (s : ActiveState B) :
    (serviceTarget B s).1 =
      if s.1.1 = 0 then (0, 0)
      else if 0 < s.1.2 ∧ s.1.1 = 1 then (1, s.1.2 - 1)
      else (s.1.1 - 1, s.1.2) := rfl

@[simp, grind =]
theorem loungeReturnTarget_eq {B : ℕ} (s : ActiveState B) :
    (loungeReturnTarget B s).1 =
      if 0 < s.1.2 then (s.1.1 + 1, s.1.2 - 1) else s.1 := rfl

/-- Arrival transitions strictly increase total occupancy by `1`. -/
lemma arrivalTarget_total {A B : ℕ} (s : ActiveState B) :
    (arrivalTarget A B s).total = s.total + 1 := by
  dsimp only [ActiveState.total, arrivalTarget_eq]
  split_ifs <;> omega

/-- Service transitions decrease total occupancy by `1` whenever `s ≠ (0, 0)`. -/
lemma serviceTarget_total_of_ne_zero {B : ℕ} {s : ActiveState B} (hs : s ≠ ActiveState.zero B) :
    (serviceTarget B s).total + 1 = s.total := by
  have hq0 : s.1.1 ≠ 0 :=
    fun hq ↦ hs (Subtype.ext (Prod.ext hq (s.lounge_eq_zero_of_queue_zero hq)))
  dsimp only [ActiveState.total, serviceTarget_eq]
  split_ifs with h1 h2 <;> omega

/-- Lounge return transitions preserve total occupancy. -/
lemma loungeReturnTarget_total {B : ℕ} (s : ActiveState B) :
    (loungeReturnTarget B s).total = s.total := by
  dsimp only [ActiveState.total, loungeReturnTarget_eq]
  split_ifs <;> omega

/-- Arrival target of `s` is always distinct from `s`. -/
lemma arrivalTarget_ne_self {A B : ℕ} (s : ActiveState B) : arrivalTarget A B s ≠ s := by
  intro h
  have ht := congrArg ActiveState.total h
  rw [arrivalTarget_total] at ht
  omega

/-- Service target of a nonzero state `s` is distinct from `s`. -/
lemma serviceTarget_ne_self {B : ℕ} {s : ActiveState B} (hs : s ≠ ActiveState.zero B) :
    serviceTarget B s ≠ s := by
  intro h
  have ht := congrArg ActiveState.total h
  have h2 := serviceTarget_total_of_ne_zero hs
  omega

/-- Lounge-return target of a state with positive lounge occupancy (`0 < s.1.2`) is distinct from
`s`. -/
lemma loungeReturnTarget_ne_self {B : ℕ} {s : ActiveState B} (hl : 0 < s.1.2) :
    loungeReturnTarget B s ≠ s := by
  intro h
  have h1 := congrArg (fun x : ActiveState B ↦ x.1.1) h
  dsimp only [loungeReturnTarget_eq] at h1
  rw [ite_eq_left hl] at h1
  omega

/-- Arrival target and service target of `s` are always distinct. -/
lemma arrivalTarget_ne_serviceTarget {A B : ℕ} (s : ActiveState B) :
    arrivalTarget A B s ≠ serviceTarget B s := by
  intro h
  have ht := congrArg ActiveState.total h
  rw [arrivalTarget_total] at ht
  dsimp only [ActiveState.total, serviceTarget_eq] at ht
  split_ifs at ht <;> omega

/-- Arrival target and lounge-return target of `s` are always distinct. -/
lemma arrivalTarget_ne_loungeReturnTarget {A B : ℕ} {s : ActiveState B} :
    arrivalTarget A B s ≠ loungeReturnTarget B s := by
  intro h
  have ht := congrArg ActiveState.total h
  rw [arrivalTarget_total, loungeReturnTarget_total] at ht
  omega

/-- Service target and lounge-return target are distinct whenever `0 < s.1.2`. -/
lemma serviceTarget_ne_loungeReturnTarget {B : ℕ} {s : ActiveState B} (hl : 0 < s.1.2) :
    serviceTarget B s ≠ loungeReturnTarget B s := by
  intro h
  have hs0 : s ≠ ActiveState.zero B := fun hz ↦ by
    have h1 := congrArg (fun x : ActiveState B ↦ x.1.2) hz
    dsimp only [ActiveState.zero_val] at h1
    omega
  have ht := congrArg ActiveState.total h
  have hst := serviceTarget_total_of_ne_zero hs0
  rw [loungeReturnTarget_total] at ht
  omega

/-- Off-diagonal CTMC transition rate `r_{s → t}` on `ActiveState B`, equal to `0` on the
diagonal `s = t`. -/
def queueLoungeRate (A B : ℕ) (lam mu nu : ℝ) (s t : ActiveState B) : ℝ :=
  if s = t then 0
  else
    (if t = arrivalTarget A B s then lam else 0) +
    (if s ≠ ActiveState.zero B ∧ t = serviceTarget B s then mu else 0) +
    (if 0 < s.1.2 ∧ t = loungeReturnTarget B s then (s.1.2 : ℝ) * nu else 0)

/-- Definitional expansion of `QueueLounge.queueLoungeRate`. -/
theorem queueLoungeRate_def (A B : ℕ) (lam mu nu : ℝ) (s t : ActiveState B) :
    queueLoungeRate A B lam mu nu s t =
      if s = t then 0
      else
        (if t = arrivalTarget A B s then lam else 0) +
        (if s ≠ ActiveState.zero B ∧ t = serviceTarget B s then mu else 0) +
        (if 0 < s.1.2 ∧ t = loungeReturnTarget B s then (s.1.2 : ℝ) * nu else 0) := rfl

@[simp, grind =]
theorem queueLoungeRate_self (A B : ℕ) (lam mu nu : ℝ) (s : ActiveState B) :
    queueLoungeRate A B lam mu nu s s = 0 := by
  rw [queueLoungeRate_def, ite_eq_left rfl]

/-- Nonnegativity of `queueLoungeRate` for `0 ≤ λ, μ, ν`. -/
theorem queueLoungeRate_nonneg {A B : ℕ} {lam mu nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hnu : 0 ≤ nu) (s t : ActiveState B) :
    0 ≤ queueLoungeRate A B lam mu nu s t := by
  rw [queueLoungeRate_def]
  split_ifs <;> positivity

@[simp]
theorem queueLoungeRate_arrivalTarget {A B : ℕ} (lam mu nu : ℝ) (s : ActiveState B) :
    queueLoungeRate A B lam mu nu s (arrivalTarget A B s) = lam := by
  rw [queueLoungeRate_def, ite_eq_right (arrivalTarget_ne_self s).symm, ite_eq_left rfl]
  have h1 : ¬ (s ≠ ActiveState.zero B ∧ arrivalTarget A B s = serviceTarget B s) :=
    fun ⟨_, h⟩ ↦ arrivalTarget_ne_serviceTarget s h
  have h2 : ¬ (0 < s.1.2 ∧ arrivalTarget A B s = loungeReturnTarget B s) :=
    fun ⟨_, h⟩ ↦ arrivalTarget_ne_loungeReturnTarget h
  rw [ite_eq_right h1, ite_eq_right h2, add_zero, add_zero]

@[simp]
theorem queueLoungeRate_serviceTarget {A B : ℕ} (lam mu nu : ℝ) {s : ActiveState B}
    (hs : s ≠ ActiveState.zero B) :
    queueLoungeRate A B lam mu nu s (serviceTarget B s) = mu := by
  rw [queueLoungeRate_def, ite_eq_right (serviceTarget_ne_self hs).symm]
  have h1 : serviceTarget B s ≠ arrivalTarget A B s := (arrivalTarget_ne_serviceTarget s).symm
  have h2 : ¬ (0 < s.1.2 ∧ serviceTarget B s = loungeReturnTarget B s) :=
    fun ⟨hl, h⟩ ↦ serviceTarget_ne_loungeReturnTarget hl h
  rw [ite_eq_right h1, ite_eq_left ⟨hs, rfl⟩, ite_eq_right h2, zero_add, add_zero]

@[simp]
theorem queueLoungeRate_loungeReturnTarget {A B : ℕ} (lam mu nu : ℝ) {s : ActiveState B}
    (hl : 0 < s.1.2) :
    queueLoungeRate A B lam mu nu s (loungeReturnTarget B s) = (s.1.2 : ℝ) * nu := by
  rw [queueLoungeRate_def, ite_eq_right (loungeReturnTarget_ne_self hl).symm]
  have h1 : loungeReturnTarget B s ≠ arrivalTarget A B s :=
    (arrivalTarget_ne_loungeReturnTarget (A := A) (s := s)).symm
  have h2 : ¬ (s ≠ ActiveState.zero B ∧ loungeReturnTarget B s = serviceTarget B s) :=
    fun ⟨_, h⟩ ↦ serviceTarget_ne_loungeReturnTarget hl h.symm
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left ⟨hl, rfl⟩, zero_add, zero_add]

/-- Vanishing of `queueLoungeRate` outside the three transition targets of `s`. -/
lemma queueLoungeRate_eq_zero_of_notMem {A B : ℕ} (lam mu nu : ℝ) {s t : ActiveState B}
    (ht1 : t ≠ arrivalTarget A B s)
    (ht2 : t ≠ serviceTarget B s)
    (ht3 : t ≠ loungeReturnTarget B s) :
    queueLoungeRate A B lam mu nu s t = 0 := by
  rw [queueLoungeRate_def]
  by_cases hst : s = t
  · exact ite_eq_left hst
  · rw [ite_eq_right hst]
    have h2 : ¬ (s ≠ ActiveState.zero B ∧ t = serviceTarget B s) := fun h ↦ ht2 h.2
    have h3 : ¬ (0 < s.1.2 ∧ t = loungeReturnTarget B s) := fun h ↦ ht3 h.2
    rw [ite_eq_right ht1, ite_eq_right h2, ite_eq_right h3]
    ring

/-- Support Finset of possible one-step CTMC targets from `s : ActiveState B`. -/
def neighborFinset (A B : ℕ) (s : ActiveState B) : Finset (ActiveState B) :=
  {s, arrivalTarget A B s, serviceTarget B s, loungeReturnTarget B s}

/-- Definitional expansion of `QueueLounge.neighborFinset`. -/
theorem neighborFinset_def (A B : ℕ) (s : ActiveState B) :
    neighborFinset A B s =
      {s, arrivalTarget A B s, serviceTarget B s, loungeReturnTarget B s} := rfl

/-- Every state lies in its own one-step neighbor support `neighborFinset A B s`. -/
lemma mem_neighborFinset_self (A B : ℕ) (s : ActiveState B) :
    s ∈ neighborFinset A B s := by
  simp [neighborFinset_def]

/-- Total departure rate from `s : ActiveState B`: `λ + μ·1_{s ≠ 0} + l·ν`. -/
noncomputable def exitRate {B : ℕ} (lam mu nu : ℝ) (s : ActiveState B) : ℝ :=
  lam + (if s ≠ ActiveState.zero B then mu else 0) +
    (if 0 < s.1.2 then (s.1.2 : ℝ) * nu else 0)

/-- Definitional expansion of `QueueLounge.exitRate`. -/
theorem exitRate_def {B : ℕ} (lam mu nu : ℝ) (s : ActiveState B) :
    exitRate lam mu nu s =
      lam + (if s ≠ ActiveState.zero B then mu else 0) +
        (if 0 < s.1.2 then (s.1.2 : ℝ) * nu else 0) := rfl

/-- Evaluation of `QueueLounge.exitRate`. -/
@[simp, grind =]
theorem exitRate_eq {B : ℕ} (lam mu nu : ℝ) (s : ActiveState B) :
    exitRate lam mu nu s =
      lam + (if s ≠ ActiveState.zero B then mu else 0) +
        (if 0 < s.1.2 then (s.1.2 : ℝ) * nu else 0) := rfl

/-- `exitRate` equals the sum of off-diagonal rates over `neighborFinset A B s`. -/
theorem exitRate_eq_sum_neighborFinset (A B : ℕ) (lam mu nu : ℝ) (s : ActiveState B) :
    ∑ t ∈ neighborFinset A B s, queueLoungeRate A B lam mu nu s t = exitRate lam mu nu s := by
  classical
  have hne : ∀ t, queueLoungeRate A B lam mu nu s t =
      (if t = arrivalTarget A B s then lam else 0) +
      (if s ≠ ActiveState.zero B ∧ t = serviceTarget B s then mu else 0) +
      (if 0 < s.1.2 ∧ t = loungeReturnTarget B s then (s.1.2 : ℝ) * nu else 0) := by
    intro t
    rw [queueLoungeRate_def]
    by_cases hst : s = t
    · subst hst
      have h1 : s ≠ arrivalTarget A B s := (arrivalTarget_ne_self s).symm
      have h2 : ¬ (s ≠ ActiveState.zero B ∧ s = serviceTarget B s) :=
        fun ⟨h0, h⟩ ↦ serviceTarget_ne_self h0 h.symm
      have h3 : ¬ (0 < s.1.2 ∧ s = loungeReturnTarget B s) :=
        fun ⟨hl, h⟩ ↦ loungeReturnTarget_ne_self hl h.symm
      rw [ite_eq_left rfl, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
      ring
    · rw [ite_eq_right hst]
  simp_rw [hne, Finset.sum_add_distrib]
  have ha : arrivalTarget A B s ∈ neighborFinset A B s := by simp [neighborFinset_def]
  have hs : serviceTarget B s ∈ neighborFinset A B s := by simp [neighborFinset_def]
  have hl : loungeReturnTarget B s ∈ neighborFinset A B s := by simp [neighborFinset_def]
  have s1 : (∑ t ∈ neighborFinset A B s, if t = arrivalTarget A B s then lam else 0) = lam := by
    rw [Finset.sum_eq_single (arrivalTarget A B s)]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd ha h
  have s2 : (∑ t ∈ neighborFinset A B s,
      if s ≠ ActiveState.zero B ∧ t = serviceTarget B s then mu else 0) =
      if s ≠ ActiveState.zero B then mu else 0 := by
    by_cases hs0 : s ≠ ActiveState.zero B
    · rw [ite_eq_left hs0, Finset.sum_eq_single (serviceTarget B s)]
      · simp [hs0]
      · intro b _ hb; simp [hb]
      · intro h; exact absurd hs h
    · rw [ite_eq_right hs0]
      exact Finset.sum_eq_zero fun b _ ↦ ite_eq_right fun h ↦ hs0 h.1
  have s3 : (∑ t ∈ neighborFinset A B s,
      if 0 < s.1.2 ∧ t = loungeReturnTarget B s then (s.1.2 : ℝ) * nu else 0) =
      if 0 < s.1.2 then (s.1.2 : ℝ) * nu else 0 := by
    by_cases hl0 : 0 < s.1.2
    · rw [ite_eq_left hl0, Finset.sum_eq_single (loungeReturnTarget B s)]
      · simp [hl0]
      · intro b _ hb; simp [hb]
      · intro h; exact absurd hl h
    · rw [ite_eq_right hl0]
      exact Finset.sum_eq_zero fun b _ ↦ ite_eq_right fun h ↦ hl0 h.1
  rw [s1, s2, s3, exitRate_def]

/-- Strict uniformization rate `γ = λ + μ + B·ν + 1` bounding all exit rates on `ActiveState B`. -/
noncomputable def queueLoungeUnifRate (B : ℕ) (lam mu nu : ℝ) : ℝ :=
  lam + mu + (B : ℝ) * nu + 1

/-- Definitional expansion of `QueueLounge.queueLoungeUnifRate`. -/
theorem queueLoungeUnifRate_def (B : ℕ) (lam mu nu : ℝ) :
    queueLoungeUnifRate B lam mu nu = lam + mu + (B : ℝ) * nu + 1 := rfl

@[simp, grind =]
theorem queueLoungeUnifRate_eq (B : ℕ) (lam mu nu : ℝ) :
    queueLoungeUnifRate B lam mu nu = lam + mu + (B : ℝ) * nu + 1 := rfl

/-- Strict positivity of the uniformization rate `queueLoungeUnifRate` for `0 ≤ λ, μ, ν`. -/
theorem queueLoungeUnifRate_pos {B : ℕ} {lam mu nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hnu : 0 ≤ nu) :
    0 < queueLoungeUnifRate B lam mu nu := by
  rw [queueLoungeUnifRate_eq]
  have : 0 ≤ (B : ℝ) * nu := mul_nonneg (Nat.cast_nonneg B) hnu
  linarith

/-- Uniformization rate bounds every state exit rate by at least `1` for `0 ≤ μ, ν`. -/
theorem exitRate_le_unifRate {B : ℕ} {lam mu nu : ℝ}
    (hmu : 0 ≤ mu) (hnu : 0 ≤ nu) (s : ActiveState B) :
    exitRate lam mu nu s + 1 ≤ queueLoungeUnifRate B lam mu nu := by
  rw [exitRate_eq, queueLoungeUnifRate_eq]
  have h1 : (if s ≠ ActiveState.zero B then mu else 0) ≤ mu := by
    split_ifs <;> linarith
  have h2 : (if 0 < s.1.2 then (s.1.2 : ℝ) * nu else 0) ≤ (B : ℝ) * nu := by
    split_ifs
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr s.2.1) hnu
    · exact mul_nonneg (Nat.cast_nonneg B) hnu
  linarith

/-- One-step uniformized transition weight `p(s, t)` on `ActiveState B`. -/
noncomputable def queueLoungeStepWeight (A B : ℕ) (lam mu nu : ℝ)
    (s t : ActiveState B) : ℝ :=
  let γ := queueLoungeUnifRate B lam mu nu
  if t = s then 1 - exitRate lam mu nu s / γ
  else queueLoungeRate A B lam mu nu s t / γ

/-- Definitional expansion of `QueueLounge.queueLoungeStepWeight`. -/
theorem queueLoungeStepWeight_def (A B : ℕ) (lam mu nu : ℝ) (s t : ActiveState B) :
    queueLoungeStepWeight A B lam mu nu s t =
      if t = s then 1 - exitRate lam mu nu s / queueLoungeUnifRate B lam mu nu
      else queueLoungeRate A B lam mu nu s t / queueLoungeUnifRate B lam mu nu := rfl

/-- Vanishing of `queueLoungeStepWeight` outside `neighborFinset A B s`. -/
theorem queueLoungeStepWeight_eq_zero_of_notMem {A B : ℕ} (lam mu nu : ℝ)
    {s t : ActiveState B} (ht : t ∉ neighborFinset A B s) :
    queueLoungeStepWeight A B lam mu nu s t = 0 := by
  rw [queueLoungeStepWeight_def]
  simp only [neighborFinset_def, Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  rw [ite_eq_right ht.1,
    queueLoungeRate_eq_zero_of_notMem lam mu nu ht.2.1 ht.2.2.1 ht.2.2.2, zero_div]

/-- Nonnegativity of `queueLoungeStepWeight` for `0 ≤ λ, μ, ν`. -/
theorem queueLoungeStepWeight_nonneg {A B : ℕ} {lam mu nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hnu : 0 ≤ nu) (s t : ActiveState B) :
    0 ≤ queueLoungeStepWeight A B lam mu nu s t := by
  rw [queueLoungeStepWeight_def]
  have hγ : 0 < queueLoungeUnifRate B lam mu nu := queueLoungeUnifRate_pos hlam hmu hnu
  split_ifs
  · have hex : exitRate lam mu nu s ≤ queueLoungeUnifRate B lam mu nu := by
      linarith [exitRate_le_unifRate (lam := lam) hmu hnu s]
    exact sub_nonneg.mpr ((div_le_one hγ).mpr hex)
  · exact div_nonneg (queueLoungeRate_nonneg hlam hmu hnu s t) hγ.le

/-- Strict positivity of the lazy self-loop probability
`queueLoungeStepWeight A B lam mu nu s s`. -/
theorem queueLoungeStepWeight_self_pos {A B : ℕ} {lam mu nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hnu : 0 ≤ nu) (s : ActiveState B) :
    0 < queueLoungeStepWeight A B lam mu nu s s := by
  rw [queueLoungeStepWeight_def, ite_eq_left rfl, sub_pos,
    div_lt_one (queueLoungeUnifRate_pos hlam hmu hnu)]
  linarith [exitRate_le_unifRate (lam := lam) hmu hnu s]

/-- One-step weights over `neighborFinset A B s` sum to `1`. -/
theorem sum_neighborFinset_stepWeight {A B : ℕ} {lam mu nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hnu : 0 ≤ nu) (s : ActiveState B) :
    ∑ t ∈ neighborFinset A B s, queueLoungeStepWeight A B lam mu nu s t = 1 := by
  have hγ : queueLoungeUnifRate B lam mu nu ≠ 0 :=
    (queueLoungeUnifRate_pos hlam hmu hnu).ne'
  rw [← Finset.add_sum_erase _ _ (mem_neighborFinset_self A B s), queueLoungeStepWeight_def,
    ite_eq_left rfl]
  have hrest : ∑ t ∈ (neighborFinset A B s).erase s, queueLoungeStepWeight A B lam mu nu s t =
      ∑ t ∈ (neighborFinset A B s).erase s,
        queueLoungeRate A B lam mu nu s t / queueLoungeUnifRate B lam mu nu := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [queueLoungeStepWeight_def, ite_eq_right (Finset.ne_of_mem_erase ht)]
  rw [hrest, ← Finset.sum_div]
  have hsum : ∑ t ∈ (neighborFinset A B s).erase s, queueLoungeRate A B lam mu nu s t =
      exitRate lam mu nu s := by
    have := exitRate_eq_sum_neighborFinset A B lam mu nu s
    rwa [← Finset.add_sum_erase _ _ (mem_neighborFinset_self A B s),
      queueLoungeRate_self, zero_add] at this
  rw [hsum]
  field_simp [hγ]
  ring

/-- Total `ℝ≥0∞` transition mass of `queueLoungeStepWeight` from any state `s` equals `1`. -/
theorem tsum_queueLoungeStepWeight_ennreal {A B : ℕ} {lam mu nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hnu : 0 ≤ nu) (s : ActiveState B) :
    ∑' t : ActiveState B, ENNReal.ofReal (queueLoungeStepWeight A B lam mu nu s t) = 1 := by
  rw [tsum_eq_sum (s := neighborFinset A B s)]
  · rw [← ENNReal.ofReal_sum_of_nonneg
      (fun t _ ↦ queueLoungeStepWeight_nonneg hlam hmu hnu s t),
      sum_neighborFinset_stepWeight hlam hmu hnu s, ENNReal.ofReal_one]
  · intro t ht
    rw [queueLoungeStepWeight_eq_zero_of_notMem lam mu nu ht, ENNReal.ofReal_zero]

/-- Row transition `PMF` of the uniformized queue–lounge Markov chain on `ActiveState B`. -/
noncomputable def queueLoungeRowPMF {A B : ℕ} {lam mu nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hnu : 0 ≤ nu) (s : ActiveState B) :
    PMF (ActiveState B) :=
  ⟨fun t ↦ ENNReal.ofReal (queueLoungeStepWeight A B lam mu nu s t),
    CompleteLattice.summable.hasSum_iff.mpr
      (tsum_queueLoungeStepWeight_ennreal hlam hmu hnu s)⟩

/-- Pointwise evaluation of `QueueLounge.queueLoungeRowPMF`. -/
@[simp, grind =]
theorem queueLoungeRowPMF_apply {A B : ℕ} {lam mu nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hnu : 0 ≤ nu) (s t : ActiveState B) :
    queueLoungeRowPMF (A := A) (B := B) hlam hmu hnu s t =
      ENNReal.ofReal (queueLoungeStepWeight A B lam mu nu s t) := rfl

/-- Uniformized discrete-time Markov kernel of the queue–lounge CTMC on `ActiveState B`. -/
noncomputable def queueLoungeKernel (A B : ℕ) {lam mu nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hnu : 0 ≤ nu) :
    Kernel (ActiveState B) (ActiveState B) :=
  Kernel.ofPMF (queueLoungeRowPMF (A := A) (B := B) hlam hmu hnu)

/-- Definitional expansion of `QueueLounge.queueLoungeKernel`. -/
theorem queueLoungeKernel_def (A B : ℕ) {lam mu nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hnu : 0 ≤ nu) :
    queueLoungeKernel A B hlam hmu hnu =
      Kernel.ofPMF (queueLoungeRowPMF (A := A) (B := B) hlam hmu hnu) := rfl

/-- `IsMarkovKernel` instance for the uniformized queue–lounge kernel `queueLoungeKernel A B`. -/
instance instIsMarkovKernelQueueLoungeKernel (A B : ℕ) {lam mu nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hnu : 0 ≤ nu) :
    IsMarkovKernel (queueLoungeKernel A B hlam hmu hnu) := by
  rw [queueLoungeKernel_def]
  infer_instance

@[simp]
theorem queueLoungeKernel_apply_singleton {A B : ℕ} {lam mu nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hnu : 0 ≤ nu) (s t : ActiveState B) :
    queueLoungeKernel A B hlam hmu hnu s {t} =
      ENNReal.ofReal (queueLoungeStepWeight A B lam mu nu s t) := by
  rw [queueLoungeKernel_def, Kernel.ofPMF_apply_singleton]
  rfl

@[simp]
theorem queueLoungeKernel_real_apply_singleton {A B : ℕ} {lam mu nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hnu : 0 ≤ nu) (s t : ActiveState B) :
    (queueLoungeKernel A B hlam hmu hnu s).real {t} =
      queueLoungeStepWeight A B lam mu nu s t := by
  rw [Measure.real_def, queueLoungeKernel_apply_singleton,
    ENNReal.toReal_ofReal (queueLoungeStepWeight_nonneg hlam hmu hnu s t)]

end StateAndKernel

/-! ### 2. Irreducibility, Foster stability, and M/M/1 total-occupancy law -/

section IrreducibilityAndStability

private lemma queueLoungeKernel_reaches_arrival {A B : ℕ} {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) (s : ActiveState B) :
    (queueLoungeKernel A B hlam.le hmu.le hnu.le).Reaches s (arrivalTarget A B s) := by
  refine Kernel.reaches_of_pos ?_
  rw [queueLoungeKernel_apply_singleton, ENNReal.ofReal_pos, queueLoungeStepWeight_def,
    ite_eq_right (arrivalTarget_ne_self s), queueLoungeRate_arrivalTarget]
  exact div_pos hlam (queueLoungeUnifRate_pos hlam.le hmu.le hnu.le)

private lemma queueLoungeKernel_reaches_service {A B : ℕ} {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) {s : ActiveState B}
    (hs : s ≠ ActiveState.zero B) :
    (queueLoungeKernel A B hlam.le hmu.le hnu.le).Reaches s (serviceTarget B s) := by
  refine Kernel.reaches_of_pos ?_
  rw [queueLoungeKernel_apply_singleton, ENNReal.ofReal_pos, queueLoungeStepWeight_def,
    ite_eq_right (serviceTarget_ne_self hs), queueLoungeRate_serviceTarget (A := A) lam mu nu hs]
  exact div_pos hmu (queueLoungeUnifRate_pos hlam.le hmu.le hnu.le)

private lemma queueLoungeKernel_reaches_loungeReturn {A B : ℕ} {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) {s : ActiveState B}
    (hl : 0 < s.1.2) :
    (queueLoungeKernel A B hlam.le hmu.le hnu.le).Reaches s (loungeReturnTarget B s) := by
  refine Kernel.reaches_of_pos ?_
  rw [queueLoungeKernel_apply_singleton, ENNReal.ofReal_pos, queueLoungeStepWeight_def,
    ite_eq_right (loungeReturnTarget_ne_self hl),
    queueLoungeRate_loungeReturnTarget (A := A) lam mu nu hl]
  exact div_pos (mul_pos (Nat.cast_pos.mpr hl) hnu)
    (queueLoungeUnifRate_pos hlam.le hmu.le hnu.le)

private lemma reaches_zero_of_total {A B : ℕ} {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) (n : ℕ) (s : ActiveState B)
    (hs : s.total = n) :
    (queueLoungeKernel A B hlam.le hmu.le hnu.le).Reaches s (ActiveState.zero B) := by
  induction n generalizing s with
  | zero =>
    rw [s.eq_zero_of_total_eq_zero hs]
    exact Kernel.Reaches.refl _
  | succ k ih =>
    have hs0 : s ≠ ActiveState.zero B := fun hz ↦ by
      rw [hz] at hs
      simp [ActiveState.total] at hs
    have hst : (serviceTarget B s).total = k := by
      have := serviceTarget_total_of_ne_zero hs0
      omega
    exact (queueLoungeKernel_reaches_service hlam hmu hnu hs0).trans (ih _ hst)

private lemma reaches_queue_zero {A B : ℕ} {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) :
    ∀ q ≤ A + 1, (queueLoungeKernel A B hlam.le hmu.le hnu.le).Reaches
      (ActiveState.zero B) (⟨(q, 0), Nat.zero_le B, fun _ ↦ rfl⟩) := by
  intro q hq
  induction q with
  | zero => exact Kernel.Reaches.refl _
  | succ k ih =>
    have hk : k ≤ A := by omega
    have ihk := ih (by omega)
    let sk : ActiveState B := ⟨(k, 0), Nat.zero_le B, fun _ ↦ rfl⟩
    have hstep : arrivalTarget A B sk = ⟨(k + 1, 0), Nat.zero_le B, fun _ ↦ rfl⟩ := by
      ext <;> simp [sk, arrivalTarget_eq, hk.not_gt]
    exact ihk.trans (hstep ▸ queueLoungeKernel_reaches_arrival hlam hmu hnu sk)

private lemma reaches_A_succ_lounge {A B : ℕ} {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) (l : ℕ) (hl : l ≤ B) :
    (queueLoungeKernel A B hlam.le hmu.le hnu.le).Reaches
      (⟨(A + 1, 0), Nat.zero_le B, fun _ ↦ rfl⟩) (ActiveState.mkSucc A l hl) := by
  induction l with
  | zero => exact Kernel.Reaches.refl _
  | succ j ih =>
    have hj : j ≤ B := by omega
    have hstep :
        arrivalTarget A B (ActiveState.mkSucc A j hj) = ActiveState.mkSucc A (j + 1) hl := by
      have hAj : A < A + 1 ∧ j < B := ⟨Nat.lt_succ_self A, by omega⟩
      ext <;> simp [ActiveState.mkSucc, arrivalTarget_eq, hAj]
    exact (ih hj).trans (hstep ▸ queueLoungeKernel_reaches_arrival hlam hmu hnu _)

private lemma reaches_down_queue {A B : ℕ} {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) {l : ℕ} (hl : l ≤ B) (q k : ℕ)
    (hq : 1 ≤ q) (hqk : q ≤ k + 1) :
    (queueLoungeKernel A B hlam.le hmu.le hnu.le).Reaches
      (ActiveState.mkSucc k l hl) (ActiveState.mkSucc (q - 1) l hl) := by
  induction k generalizing q with
  | zero =>
    have hq1 : q = 1 := by omega
    subst hq1
    exact Kernel.Reaches.refl _
  | succ m ih =>
    rcases eq_or_lt_of_le hqk with rfl | hlt
    · simp only [Nat.add_sub_cancel]
      exact Kernel.Reaches.refl _
    · have hne0 : ActiveState.mkSucc (m + 1) l hl ≠ ActiveState.zero B := by
        intro hz
        have h1 := congrArg (fun x : ActiveState B ↦ x.1.1) hz
        simp [ActiveState.mkSucc] at h1
      have hstep : serviceTarget B (ActiveState.mkSucc (m + 1) l hl) =
          ActiveState.mkSucc m l hl := by
        ext <;> simp [ActiveState.mkSucc, serviceTarget_eq]
      exact (queueLoungeKernel_reaches_service hlam hmu hnu hne0).trans
        (hstep ▸ ih q hq (by omega))

private lemma reaches_ge_A_succ_B {A B : ℕ} {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) (k : ℕ) (hk : A ≤ k) :
    (queueLoungeKernel A B hlam.le hmu.le hnu.le).Reaches
      (ActiveState.mkSucc A B le_rfl) (ActiveState.mkSucc k B le_rfl) := by
  induction k, hk using Nat.le_induction with
  | base => exact Kernel.Reaches.refl _
  | succ m hm ih =>
    have hstep : arrivalTarget A B (ActiveState.mkSucc m B le_rfl) =
        ActiveState.mkSucc (m + 1) B le_rfl := by
      ext <;> simp [ActiveState.mkSucc, arrivalTarget_eq]
    exact ih.trans (hstep ▸ queueLoungeKernel_reaches_arrival hlam hmu hnu _)

private lemma reaches_lounge_return_steps {A B : ℕ} {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) (q l k : ℕ) (hlk : l ≤ k) (hkB : k ≤ B) :
    (queueLoungeKernel A B hlam.le hmu.le hnu.le).Reaches
      (ActiveState.mkSucc q k hkB) (ActiveState.mkSucc (q + (k - l)) l (hlk.trans hkB)) := by
  induction k, hlk using Nat.le_induction generalizing q with
  | base =>
    simp only [Nat.sub_self, Nat.add_zero]
    exact Kernel.Reaches.refl _
  | succ m hlm ih =>
    have hmB : m ≤ B := by omega
    have hstep : loungeReturnTarget B (ActiveState.mkSucc q (m + 1) hkB) =
        ActiveState.mkSucc (q + 1) m hmB := by
      ext <;> simp [ActiveState.mkSucc, loungeReturnTarget_eq]
    have hnext := ih (q + 1) hmB
    have heq : q + 1 + (m - l) = q + (m + 1 - l) := by omega
    rw [heq] at hnext
    exact (queueLoungeKernel_reaches_loungeReturn hlam hmu hnu
      (s := ActiveState.mkSucc q (m + 1) hkB)
      (by simp [ActiveState.mkSucc])).trans (hstep ▸ hnext)

private lemma reaches_from_zero {A B : ℕ} {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) (t : ActiveState B) :
    (queueLoungeKernel A B hlam.le hmu.le hnu.le).Reaches (ActiveState.zero B) t := by
  rcases Nat.eq_zero_or_pos t.1.1 with hq0 | hqpos
  · have ht : t = ActiveState.zero B := by
      ext
      · exact hq0
      · exact t.lounge_eq_zero_of_queue_zero hq0
    rw [ht]
    exact Kernel.Reaches.refl _
  · obtain ⟨q', hq'⟩ := Nat.exists_eq_succ_of_ne_zero hqpos.ne'
    have hteq : t = ActiveState.mkSucc q' t.1.2 t.2.1 := by
      ext <;> simp [ActiveState.mkSucc, hq']
    rw [hteq]
    have h0A := reaches_queue_zero (B := B) hlam hmu hnu (A + 1) le_rfl
    by_cases hle : t.1.1 ≤ A + 1
    · have hAl := reaches_A_succ_lounge (A := A) hlam hmu hnu t.1.2 t.2.1
      have hdown := reaches_down_queue (A := A) hlam hmu hnu t.2.1 t.1.1 A hqpos (by omega)
      have heq : t.1.1 - 1 = q' := by omega
      rw [heq] at hdown
      exact h0A.trans (hAl.trans hdown)
    · have hAgt : A + 1 < t.1.1 := by omega
      have hAB := reaches_A_succ_lounge (A := A) hlam hmu hnu B le_rfl
      have hqB := reaches_ge_A_succ_B (A := A) (B := B) hlam hmu hnu q' (by omega)
      have hret := reaches_lounge_return_steps (A := A) hlam hmu hnu q' t.1.2 B t.2.1 le_rfl
      have hdown := reaches_down_queue (A := A) hlam hmu hnu t.2.1 t.1.1 (q' + (B - t.1.2))
        hqpos (by omega)
      have heq : t.1.1 - 1 = q' := by omega
      rw [heq] at hdown
      exact h0A.trans (hAB.trans (hqB.trans (hret.trans hdown)))

/-- The uniformized queue–lounge kernel is `Measure.count`-irreducible for all `λ, μ, ν > 0`
and all integer thresholds `A, B : ℕ`. -/
theorem isIrreducible_queueLoungeKernel (A B : ℕ) {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) :
    (queueLoungeKernel A B hlam.le hmu.le hnu.le).IsIrreducible Measure.count := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  intro s t
  exact (reaches_zero_of_total hlam hmu hnu s.total s rfl).trans (reaches_from_zero hlam hmu hnu t)

/-- Linear Foster–Lyapunov drift calculation on `ActiveState B` for `V(s) = s.total`. -/
theorem queueLoungeKernel_tsum_total {A B : ℕ} {lam mu nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hnu : 0 ≤ nu) (s : ActiveState B) :
    Summable (fun t : ActiveState B ↦
      (queueLoungeKernel A B hlam hmu hnu s).real {t} * (t.total : ℝ)) ∧
      ∑' t : ActiveState B,
        (queueLoungeKernel A B hlam hmu hnu s).real {t} * (t.total : ℝ) =
        (s.total : ℝ) +
          (lam - if s ≠ ActiveState.zero B then mu else 0) / queueLoungeUnifRate B lam mu nu := by
  classical
  have hsup : ∀ t ∉ neighborFinset A B s,
      (queueLoungeKernel A B hlam hmu hnu s).real {t} * (t.total : ℝ) = 0 := by
    intro t ht
    rw [queueLoungeKernel_real_apply_singleton,
      queueLoungeStepWeight_eq_zero_of_notMem lam mu nu ht, zero_mul]
  refine ⟨summable_of_ne_finset_zero hsup, ?_⟩
  rw [tsum_eq_sum (s := neighborFinset A B s) hsup]
  have hprob : ∑ t ∈ neighborFinset A B s,
      (queueLoungeKernel A B hlam hmu hnu s).real {t} = 1 := by
    simp only [queueLoungeKernel_real_apply_singleton]
    exact sum_neighborFinset_stepWeight hlam hmu hnu s
  have hdiff : ∑ t ∈ neighborFinset A B s,
      (queueLoungeKernel A B hlam hmu hnu s).real {t} * ((t.total : ℝ) - (s.total : ℝ)) =
      (lam - if s ≠ ActiveState.zero B then mu else 0) / queueLoungeUnifRate B lam mu nu := by
    have hsplit : ∀ t ∈ neighborFinset A B s,
        (queueLoungeKernel A B hlam hmu hnu s).real {t} * ((t.total : ℝ) - (s.total : ℝ)) =
          (queueLoungeRate A B lam mu nu s t / queueLoungeUnifRate B lam mu nu) *
            ((t.total : ℝ) - (s.total : ℝ)) := by
      intro t _
      rw [queueLoungeKernel_real_apply_singleton, queueLoungeStepWeight_def]
      by_cases hts : t = s
      · subst hts
        simp [queueLoungeRate_self]
      · rw [ite_eq_right hts]
    rw [Finset.sum_congr rfl hsplit]
    have hterm : ∀ t ∈ neighborFinset A B s,
        (queueLoungeRate A B lam mu nu s t / queueLoungeUnifRate B lam mu nu) *
          ((t.total : ℝ) - (s.total : ℝ)) =
        (if t = arrivalTarget A B s then lam / queueLoungeUnifRate B lam mu nu else 0) +
        (if s ≠ ActiveState.zero B ∧ t = serviceTarget B s then
          -(mu / queueLoungeUnifRate B lam mu nu) else 0) := by
      intro t _
      by_cases hts : t = s
      · subst hts
        rw [queueLoungeRate_self, zero_div, zero_mul]
        have ha : t ≠ arrivalTarget A B t := (arrivalTarget_ne_self t).symm
        have hsv : ¬ (t ≠ ActiveState.zero B ∧ t = serviceTarget B t) :=
          fun ⟨h0, h⟩ ↦ serviceTarget_ne_self h0 h.symm
        rw [ite_eq_right ha, ite_eq_right hsv, add_zero]
      · rw [queueLoungeRate_def, ite_eq_right (Ne.symm hts)]
        by_cases ha : t = arrivalTarget A B s
        · subst ha
          have hsv : ¬ (s ≠ ActiveState.zero B ∧ arrivalTarget A B s = serviceTarget B s) :=
            fun ⟨_, h⟩ ↦ arrivalTarget_ne_serviceTarget s h
          have hlr : ¬ (0 < s.1.2 ∧ arrivalTarget A B s = loungeReturnTarget B s) :=
            fun ⟨_, h⟩ ↦ arrivalTarget_ne_loungeReturnTarget h
          have htot : ((arrivalTarget A B s).total : ℝ) - (s.total : ℝ) = 1 := by
            have := arrivalTarget_total (A := A) s
            exact_mod_cast (by omega : ((arrivalTarget A B s).total : ℤ) - (s.total : ℤ) = 1)
          rw [ite_eq_left rfl, ite_eq_right hsv, ite_eq_right hlr, add_zero, add_zero, htot,
            mul_one, ite_eq_left rfl, ite_eq_right hsv, add_zero]
        · rw [ite_eq_right ha, zero_add]
          by_cases hsv : s ≠ ActiveState.zero B ∧ t = serviceTarget B s
          · have hlr : ¬ (0 < s.1.2 ∧ t = loungeReturnTarget B s) := fun ⟨hl, h⟩ ↦
              serviceTarget_ne_loungeReturnTarget hl (hsv.2.symm.trans h)
            have htot : (t.total : ℝ) - (s.total : ℝ) = -1 := by
              have h1 := serviceTarget_total_of_ne_zero hsv.1
              rw [← hsv.2] at h1
              exact_mod_cast (by omega : (t.total : ℤ) - (s.total : ℤ) = -1)
            rw [ite_eq_left hsv, ite_eq_right hlr, add_zero, htot,
              ite_eq_right ha, ite_eq_left hsv, zero_add]
            ring
          · rw [ite_eq_right hsv, zero_add]
            by_cases hlr : 0 < s.1.2 ∧ t = loungeReturnTarget B s
            · have htot : (t.total : ℝ) - (s.total : ℝ) = 0 := by
                have h1 := loungeReturnTarget_total s
                rw [← hlr.2] at h1
                rw [h1, sub_self]
              rw [htot, mul_zero, ite_eq_right ha, ite_eq_right hsv, add_zero]
            · rw [ite_eq_right hlr, zero_div, zero_mul, ite_eq_right ha, ite_eq_right hsv, add_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have ha_mem : arrivalTarget A B s ∈ neighborFinset A B s := by simp [neighborFinset]
    have hs_mem : serviceTarget B s ∈ neighborFinset A B s := by simp [neighborFinset]
    have sum1 : (∑ t ∈ neighborFinset A B s,
        if t = arrivalTarget A B s then lam / queueLoungeUnifRate B lam mu nu else 0) =
        lam / queueLoungeUnifRate B lam mu nu := by
      rw [Finset.sum_eq_single (arrivalTarget A B s)]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd ha_mem h
    have sum2 : (∑ t ∈ neighborFinset A B s,
        if s ≠ ActiveState.zero B ∧ t = serviceTarget B s then
          -(mu / queueLoungeUnifRate B lam mu nu) else 0) =
        -(if s ≠ ActiveState.zero B then mu else 0) / queueLoungeUnifRate B lam mu nu := by
      by_cases hs0 : s ≠ ActiveState.zero B
      · rw [ite_eq_left hs0, Finset.sum_eq_single (serviceTarget B s)]
        · simp [hs0, neg_div]
        · intro b _ hb; simp [hb]
        · intro h; exact absurd hs_mem h
      · rw [ite_eq_right hs0, neg_zero, zero_div]
        exact Finset.sum_eq_zero fun b _ ↦ ite_eq_right fun h ↦ hs0 h.1
    rw [sum1, sum2, ← add_div, sub_eq_add_neg]
  calc ∑ t ∈ neighborFinset A B s,
        (queueLoungeKernel A B hlam hmu hnu s).real {t} * (t.total : ℝ)
      = ∑ t ∈ neighborFinset A B s,
          ((queueLoungeKernel A B hlam hmu hnu s).real {t} * ((t.total : ℝ) - (s.total : ℝ)) +
            (queueLoungeKernel A B hlam hmu hnu s).real {t} * (s.total : ℝ)) := by
          refine Finset.sum_congr rfl fun t _ ↦ by ring
    _ = (∑ t ∈ neighborFinset A B s,
          (queueLoungeKernel A B hlam hmu hnu s).real {t} * ((t.total : ℝ) - (s.total : ℝ))) +
        (∑ t ∈ neighborFinset A B s,
          (queueLoungeKernel A B hlam hmu hnu s).real {t} * (s.total : ℝ)) := Finset.sum_add_distrib
    _ = (lam - if s ≠ ActiveState.zero B then mu else 0) / queueLoungeUnifRate B lam mu nu +
        (∑ t ∈ neighborFinset A B s,
          (queueLoungeKernel A B hlam hmu hnu s).real {t}) * (s.total : ℝ) := by
          rw [hdiff, ← Finset.sum_mul]
    _ = (s.total : ℝ) +
          (lam - if s ≠ ActiveState.zero B then mu else 0) / queueLoungeUnifRate B lam mu nu := by
          rw [hprob, one_mul, add_comm]

/-- Positive recurrence of the uniformized queue–lounge Markov kernel: under `0 < λ < μ` (`ρ < 1`)
and `0 < ν`, `queueLoungeKernel A B` admits a unique invariant probability measure on
`ActiveState B`. -/
theorem existsUnique_stationary_queueLoungeKernel (A B : ℕ) {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) (hlt : lam < mu) :
    ∃! π : Measure (ActiveState B),
      IsProbabilityMeasure π ∧
        (queueLoungeKernel A B hlam.le hmu.le hnu.le).Invariant π := by
  have := isIrreducible_queueLoungeKernel A B hlam hmu hnu
  set γ : ℝ := queueLoungeUnifRate B lam mu nu
  have hγ : 0 < γ := queueLoungeUnifRate_pos hlam.le hmu.le hnu.le
  set ε : ℝ := (mu - lam) / γ
  have hε : 0 < ε := div_pos (sub_pos.mpr hlt) hγ
  refine Kernel.existsUnique_invariant_probabilityMeasure_of_foster_real
    (queueLoungeKernel A B hlam.le hmu.le hnu.le)
    {ActiveState.zero B} (Set.finite_singleton _) (Set.singleton_nonempty _)
    ε hε (fun s ↦ (s.total : ℝ)) (fun s ↦ Nat.cast_nonneg s.total) ?_ ?_
  · intro s hs
    have hs0 : s ≠ ActiveState.zero B := by simpa using hs
    obtain ⟨hsumm, hsum⟩ := queueLoungeKernel_tsum_total (A := A) hlam.le hmu.le hnu.le s
    refine ⟨hsumm, ?_⟩
    rw [hsum, ite_eq_left hs0]
    have halg : ε + ((s.total : ℝ) + (lam - mu) / γ) = (s.total : ℝ) := by
      dsimp only [ε]
      ring
    linarith [halg]
  · intro a _
    exact (queueLoungeKernel_tsum_total (A := A) hlam.le hmu.le hnu.le a).1

/-- The unique stationary probability measure of `queueLoungeKernel A B` under `λ < μ`. -/
noncomputable def stationaryMeasure (A B : ℕ) {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) (hlt : lam < mu) :
    Measure (ActiveState B) :=
  Classical.choose (existsUnique_stationary_queueLoungeKernel A B hlam hmu hnu hlt)

/-- Characterization of `stationaryMeasure` as the invariant probability measure of
`queueLoungeKernel A B`. -/
theorem stationaryMeasure_spec (A B : ℕ) {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) (hlt : lam < mu) :
    IsProbabilityMeasure (stationaryMeasure A B hlam hmu hnu hlt) ∧
      (queueLoungeKernel A B hlam.le hmu.le hnu.le).Invariant
        (stationaryMeasure A B hlam hmu hnu hlt) :=
  (Classical.choose_spec (existsUnique_stationary_queueLoungeKernel A B hlam hmu hnu hlt)).1

/-- Uniqueness of the stationary probability measure `stationaryMeasure A B`. -/
theorem stationaryMeasure_unique (A B : ℕ) {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) (hlt : lam < mu)
    {π : Measure (ActiveState B)} (hprob : IsProbabilityMeasure π)
    (hinv : (queueLoungeKernel A B hlam.le hmu.le hnu.le).Invariant π) :
    π = stationaryMeasure A B hlam hmu hnu hlt :=
  (Classical.choose_spec (existsUnique_stationary_queueLoungeKernel A B hlam hmu hnu hlt)).2
    π ⟨hprob, hinv⟩

/-- `IsProbabilityMeasure` instance for the unique stationary law `stationaryMeasure A B`. -/
instance instIsProbabilityMeasureStationaryMeasure (A B : ℕ) {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) (hlt : lam < mu) :
    IsProbabilityMeasure (stationaryMeasure A B hlam hmu hnu hlt) :=
  (stationaryMeasure_spec A B hlam hmu hnu hlt).1

/-- Total stationary mass at system occupancy `Q + L = n`. -/
noncomputable def levelMass {B : ℕ} (π : Measure (ActiveState B)) (n : ℕ) : ℝ :=
  ∑' s : ActiveState B, if s.total = n then π.real {s} else 0

/-- Definitional expansion of `QueueLounge.levelMass`. -/
theorem levelMass_def {B : ℕ} (π : Measure (ActiveState B)) (n : ℕ) :
    levelMass π n = ∑' s : ActiveState B, if s.total = n then π.real {s} else 0 := rfl

/-- Nonnegativity of total level occupancy mass `levelMass π n`. -/
lemma levelMass_nonneg {B : ℕ} (π : Measure (ActiveState B)) (n : ℕ) :
    0 ≤ levelMass π n := by
  rw [levelMass_def]
  refine tsum_nonneg fun s ↦ by split_ifs <;> positivity

private lemma summable_level_fiber {B : ℕ} (f : ActiveState B → ℝ) (n : ℕ) :
    Summable fun s : {s : ActiveState B // s.total = n} ↦ f s.1 := by
  have hf : ({s : ActiveState B | s.total = n}).Finite :=
    (ActiveState.mem_total_finite B n).subset fun _ hs ↦ le_of_eq hs
  have hfin : Finite {s : ActiveState B // s.total = n} := hf.to_subtype
  exact Summable.of_finite

private lemma tsum_level_fiber_eq {B : ℕ} (f : ActiveState B → ℝ) (n : ℕ) :
    (∑' s : {s : ActiveState B // s.total = n}, f s.1) =
      ∑' s : ActiveState B, if s.total = n then f s else 0 := by
  have hsub : (∑' s : {s : ActiveState B // s.total = n}, f s.1) =
      ∑' s : ActiveState B, ({s : ActiveState B | s.total = n}).indicator f s :=
    tsum_subtype {s : ActiveState B | s.total = n} f
  rw [hsub]
  refine tsum_congr fun s ↦ ?_
  by_cases hs : s.total = n
  · rw [Set.indicator_of_mem hs, ite_eq_left hs]
  · rw [Set.indicator_of_notMem hs, ite_eq_right hs]

/-- Summability of the total level masses `n ↦ levelMass π n` for any finite measure `π`. -/
lemma levelMass_summable {B : ℕ} (π : Measure (ActiveState B)) [IsFiniteMeasure π] :
    Summable (levelMass π) := by
  have hpi_tot : ∑' s : ActiveState B, π {s} ≠ ∞ := by
    have h := Measure.tsum_indicator_apply_singleton π Set.univ MeasurableSet.univ
    simp only [Set.indicator_univ] at h
    rw [h]
    exact measure_ne_top π Set.univ
  have hs_real : Summable fun s : ActiveState B ↦ π.real {s} :=
    ENNReal.summable_toReal hpi_tot
  have hpart := (Equiv.sigmaFiberEquiv (fun s : ActiveState B ↦ s.total)).summable_iff.mpr hs_real
  have hpart' := hpart.sigma' fun n ↦
    summable_level_fiber (fun s : ActiveState B ↦ π.real {s}) n
  refine hpart'.congr fun n ↦ ?_
  rw [levelMass_def]
  exact tsum_level_fiber_eq (fun s : ActiveState B ↦ π.real {s}) n

/-- Normalization `∑' n, levelMass π n = 1` for any probability measure `π` on `ActiveState B`. -/
lemma tsum_levelMass_eq_one {B : ℕ} (π : Measure (ActiveState B)) [IsProbabilityMeasure π] :
    ∑' n : ℕ, levelMass π n = 1 := by
  have hpi_tot : ∑' s : ActiveState B, π {s} = 1 := by
    have h := Measure.tsum_indicator_apply_singleton π Set.univ MeasurableSet.univ
    simp only [Set.indicator_univ, measure_univ] at h
    exact h
  have hpi_ne : ∑' s : ActiveState B, π {s} ≠ ∞ := hpi_tot ▸ ENNReal.one_ne_top
  have hs_real : Summable fun s : ActiveState B ↦ π.real {s} :=
    ENNReal.summable_toReal hpi_ne
  have hts_real : (∑' s : ActiveState B, π.real {s}) =
      ∑' s : ActiveState B, (π {s}).toReal := rfl
  have htsum_real : ∑' s : ActiveState B, π.real {s} = 1 := by
    rw [hts_real, ← ENNReal.ofReal_eq_one,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hs_real]
    refine (tsum_congr fun s ↦ ?_).trans hpi_tot
    exact ENNReal.ofReal_toReal (measure_ne_top π {s})
  have hsig : Summable fun p : (n : ℕ) × {s : ActiveState B // s.total = n} ↦
      π.real {p.2.1} :=
    (Equiv.sigmaFiberEquiv (fun s : ActiveState B ↦ s.total)).summable_iff.mpr hs_real
  have hpart := (Equiv.sigmaFiberEquiv (fun s : ActiveState B ↦ s.total)).tsum_eq
    (fun s ↦ π.real {s})
  have hpart_simp : (∑' p : (n : ℕ) × {s : ActiveState B // s.total = n}, π.real {p.2.1}) =
      ∑' s : ActiveState B, π.real {s} := hpart
  rw [← htsum_real, ← hpart_simp, hsig.tsum_sigma' fun n ↦
    summable_level_fiber (fun s : ActiveState B ↦ π.real {s}) n]
  refine tsum_congr fun n ↦ ?_
  rw [levelMass_def]
  exact (tsum_level_fiber_eq (fun s : ActiveState B ↦ π.real {s}) n).symm

private lemma queueLoungeKernel_real_tsum_one {A B : ℕ} {lam mu nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hnu : 0 ≤ nu) (x : ActiveState B) :
    ∑' y : ActiveState B, (queueLoungeKernel A B hlam hmu hnu x).real {y} = 1 := by
  have h1 : ∑' y : ActiveState B, queueLoungeKernel A B hlam hmu hnu x {y} = 1 := by
    have h := Measure.tsum_indicator_apply_singleton
      (queueLoungeKernel A B hlam hmu hnu x) Set.univ MeasurableSet.univ
    simpa only [Set.indicator_univ, measure_univ] using h
  have hs := ENNReal.summable_toReal (h1 ▸ ENNReal.one_ne_top)
  have hts : (∑' y : ActiveState B, (queueLoungeKernel A B hlam hmu hnu x).real {y}) =
      ∑' y : ActiveState B, (queueLoungeKernel A B hlam hmu hnu x {y}).toReal := rfl
  rw [hts, ← ENNReal.ofReal_eq_one,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hs]
  refine (tsum_congr fun y ↦ ?_).trans h1
  exact ENNReal.ofReal_toReal (measure_ne_top (queueLoungeKernel A B hlam hmu hnu x) {y})

private lemma queueLoungeKernel_levelIndicator_drift_term {A B : ℕ} {lam mu nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hnu : 0 ≤ nu) (n : ℕ) (x y : ActiveState B) :
    (queueLoungeKernel A B hlam hmu hnu x).real {y} *
        ((if y.total ≤ n then (1 : ℝ) else 0) - (if x.total ≤ n then (1 : ℝ) else 0)) =
      (if y = arrivalTarget A B x then
        if x.total = n then -(lam / queueLoungeUnifRate B lam mu nu) else 0
      else 0) +
      (if x ≠ ActiveState.zero B ∧ y = serviceTarget B x then
        if x.total = n + 1 then mu / queueLoungeUnifRate B lam mu nu else 0
      else 0) := by
  let g : ActiveState B → ℝ := fun z ↦ if z.total ≤ n then 1 else 0
  change (queueLoungeKernel A B hlam hmu hnu x).real {y} * (g y - g x) = _
  by_cases hyx : y = x
  · subst hyx
    rw [sub_self, mul_zero]
    have ha : y ≠ arrivalTarget A B y := (arrivalTarget_ne_self y).symm
    have hsv : ¬ (y ≠ ActiveState.zero B ∧ y = serviceTarget B y) :=
      fun ⟨h0, h⟩ ↦ serviceTarget_ne_self h0 h.symm
    rw [ite_eq_right ha, ite_eq_right hsv, add_zero]
  · rw [queueLoungeKernel_real_apply_singleton, queueLoungeStepWeight_def,
      ite_eq_right hyx, queueLoungeRate_def, ite_eq_right (Ne.symm hyx)]
    by_cases ha : y = arrivalTarget A B x
    · subst ha
      have hsv : ¬ (x ≠ ActiveState.zero B ∧ arrivalTarget A B x = serviceTarget B x) :=
        fun ⟨_, h⟩ ↦ arrivalTarget_ne_serviceTarget x h
      have hlr : ¬ (0 < x.1.2 ∧ arrivalTarget A B x = loungeReturnTarget B x) :=
        fun ⟨_, h⟩ ↦ arrivalTarget_ne_loungeReturnTarget h
      rw [ite_eq_left rfl, ite_eq_right hsv, ite_eq_right hlr, add_zero, add_zero]
      have htot := arrivalTarget_total (A := A) x
      rw [ite_eq_left (rfl : arrivalTarget A B x = arrivalTarget A B x),
        ite_eq_right hsv, add_zero]
      by_cases hxn : x.total = n
      · rw [ite_eq_left hxn]
        have h1 : g (arrivalTarget A B x) = 0 := by
          dsimp only [g]; exact ite_eq_right (by omega)
        have h2 : g x = 1 := by
          dsimp only [g]; exact ite_eq_left (by omega)
        rw [h1, h2]; ring
      · rw [ite_eq_right hxn]
        have hsame : g (arrivalTarget A B x) = g x := by
          dsimp only [g]
          by_cases hle : x.total ≤ n
          · rw [ite_eq_left (by omega), ite_eq_left hle]
          · rw [ite_eq_right (by omega), ite_eq_right hle]
        rw [hsame, sub_self, mul_zero]
    · rw [ite_eq_right ha, zero_add]
      by_cases hsv : x ≠ ActiveState.zero B ∧ y = serviceTarget B x
      · have hlr : ¬ (0 < x.1.2 ∧ y = loungeReturnTarget B x) := fun ⟨hl, h⟩ ↦
          serviceTarget_ne_loungeReturnTarget hl (hsv.2.symm.trans h)
        rw [ite_eq_left hsv, ite_eq_right hlr, add_zero]
        have htot := serviceTarget_total_of_ne_zero hsv.1
        rw [← hsv.2] at htot
        rw [ite_eq_right ha, ite_eq_left hsv, zero_add]
        by_cases hxn : x.total = n + 1
        · rw [ite_eq_left hxn]
          have h1 : g y = 1 := by
            dsimp only [g]; exact ite_eq_left (by omega)
          have h2 : g x = 0 := by
            dsimp only [g]; exact ite_eq_right (by omega)
          rw [h1, h2]; ring
        · rw [ite_eq_right hxn]
          have hsame : g y = g x := by
            dsimp only [g]
            by_cases hle : x.total ≤ n
            · rw [ite_eq_left (by omega), ite_eq_left hle]
            · rw [ite_eq_right (by omega), ite_eq_right hle]
          rw [hsame, sub_self, mul_zero]
      · rw [ite_eq_right hsv, zero_add, ite_eq_right ha, ite_eq_right hsv, add_zero]
        by_cases hlr : 0 < x.1.2 ∧ y = loungeReturnTarget B x
        · have htot := loungeReturnTarget_total x
          rw [← hlr.2] at htot
          have hsame : g y = g x := by
            dsimp only [g]; rw [htot]
          rw [hsame, sub_self, mul_zero]
        · rw [ite_eq_right hlr, zero_div, zero_mul]

private lemma queueLoungeKernel_levelIndicator_drift {A B : ℕ} {lam mu nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hnu : 0 ≤ nu) (n : ℕ) (x : ActiveState B) :
    (∑' y : ActiveState B,
        (queueLoungeKernel A B hlam hmu hnu x).real {y} * (if y.total ≤ n then (1 : ℝ) else 0)) -
        (if x.total ≤ n then (1 : ℝ) else 0) =
      if x.total = n then -(lam / queueLoungeUnifRate B lam mu nu)
      else if x.total = n + 1 then mu / queueLoungeUnifRate B lam mu nu
      else 0 := by
  classical
  let κ := queueLoungeKernel A B hlam hmu hnu
  let g : ActiveState B → ℝ := fun z ↦ if z.total ≤ n then 1 else 0
  have hsup1 : ∀ y ∉ neighborFinset A B x, (κ x).real {y} * g y = 0 := by
    intro y hy
    rw [queueLoungeKernel_real_apply_singleton,
      queueLoungeStepWeight_eq_zero_of_notMem lam mu nu hy, zero_mul]
  have hsup2 : ∀ y ∉ neighborFinset A B x, (κ x).real {y} = 0 := by
    intro y hy
    rw [queueLoungeKernel_real_apply_singleton,
      queueLoungeStepWeight_eq_zero_of_notMem lam mu nu hy]
  have hsup : ∀ y ∉ neighborFinset A B x, (κ x).real {y} * (g y - g x) = 0 := by
    intro y hy
    rw [queueLoungeKernel_real_apply_singleton,
      queueLoungeStepWeight_eq_zero_of_notMem lam mu nu hy, zero_mul]
  have hs1 : Summable (fun y : ActiveState B ↦ (κ x).real {y} * g y) :=
    summable_of_ne_finset_zero hsup1
  have hs2 : Summable (fun y : ActiveState B ↦ (κ x).real {y} * g x) :=
    (summable_of_ne_finset_zero hsup2).mul_right (g x)
  have hrewrite : (∑' y : ActiveState B, (κ x).real {y} * g y) - g x =
      ∑ y ∈ neighborFinset A B x, (κ x).real {y} * (g y - g x) := by
    calc (∑' y : ActiveState B, (κ x).real {y} * g y) - g x
        = (∑' y, (κ x).real {y} * g y) - ∑' y, (κ x).real {y} * g x := by
            rw [tsum_mul_right, queueLoungeKernel_real_tsum_one hlam hmu hnu x, one_mul]
      _ = ∑' y, ((κ x).real {y} * g y - (κ x).real {y} * g x) := (hs1.tsum_sub hs2).symm
      _ = ∑' y, (κ x).real {y} * (g y - g x) := tsum_congr fun y ↦ by ring
      _ = ∑ y ∈ neighborFinset A B x, (κ x).real {y} * (g y - g x) := tsum_eq_sum hsup
  change (∑' y : ActiveState B, (κ x).real {y} * g y) - g x = _
  rw [hrewrite, Finset.sum_congr rfl (fun y _ ↦
    queueLoungeKernel_levelIndicator_drift_term hlam hmu hnu n x y), Finset.sum_add_distrib]
  have ha_mem : arrivalTarget A B x ∈ neighborFinset A B x := by simp [neighborFinset_def]
  have hs_mem : serviceTarget B x ∈ neighborFinset A B x := by simp [neighborFinset_def]
  have s1 : (∑ y ∈ neighborFinset A B x,
      if y = arrivalTarget A B x then
        if x.total = n then -(lam / queueLoungeUnifRate B lam mu nu) else 0
      else 0) =
      if x.total = n then -(lam / queueLoungeUnifRate B lam mu nu) else 0 := by
    rw [Finset.sum_eq_single (arrivalTarget A B x)]
    · rw [ite_eq_left rfl]
    · intro b _ hb; exact ite_eq_right hb
    · intro h; exact absurd ha_mem h
  have s2 : (∑ y ∈ neighborFinset A B x,
      if x ≠ ActiveState.zero B ∧ y = serviceTarget B x then
        if x.total = n + 1 then mu / queueLoungeUnifRate B lam mu nu else 0
      else 0) =
      if x.total = n + 1 then mu / queueLoungeUnifRate B lam mu nu else 0 := by
    by_cases hxn1 : x.total = n + 1
    · have hx0 : x ≠ ActiveState.zero B := fun hz ↦ by
        have ht : x.total = 0 := by rw [hz]; simp [ActiveState.total_eq]
        omega
      rw [ite_eq_left hxn1, Finset.sum_eq_single (serviceTarget B x)]
      · simp [hx0]
      · intro b _ hb; simp [hb]
      · intro h; exact absurd hs_mem h
    · rw [ite_eq_right hxn1]
      exact Finset.sum_eq_zero fun b _ ↦ by
        by_cases hcond : x ≠ ActiveState.zero B ∧ b = serviceTarget B x
        · exact ite_eq_left hcond
        · exact ite_eq_right hcond
  rw [s1, s2]
  by_cases hxn : x.total = n
  · have hne1 : x.total ≠ n + 1 := by omega
    rw [ite_eq_left hxn, ite_eq_left hxn, ite_eq_right hne1, add_zero]
  · rw [ite_eq_right hxn, ite_eq_right hxn, zero_add]

/-- Level-cut balance identity `λ · π(Q + L = n) = μ · π(Q + L = n + 1)` obtained from
the bounded invariant drift identity `tsum_sub_eq_zero_of_invariant`. -/
theorem invariant_flux_level_cut {A B : ℕ} {lam mu nu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hnu : 0 ≤ nu)
    {π : Measure (ActiveState B)} [IsProbabilityMeasure π]
    (hinv : (queueLoungeKernel A B hlam hmu hnu).Invariant π) (n : ℕ) :
    lam * levelMass π n = mu * levelMass π (n + 1) := by
  classical
  let κ := queueLoungeKernel A B hlam hmu hnu
  let g : ActiveState B → ℝ := fun x ↦ if x.total ≤ n then 1 else 0
  have hbdd : ∀ x, |g x| ≤ (1 : ℝ) := fun x ↦ by
    dsimp only [g]
    split_ifs <;> norm_num
  have hdrift := Kernel.tsum_sub_eq_zero_of_invariant κ hinv hbdd
  have hpi_tot : ∑' x : ActiveState B, π {x} ≠ ∞ := by
    have h := Measure.tsum_indicator_apply_singleton π Set.univ MeasurableSet.univ
    simp only [Set.indicator_univ] at h
    rw [h]
    exact measure_ne_top π Set.univ
  have hs_real : Summable fun x : ActiveState B ↦ π.real {x} := ENNReal.summable_toReal hpi_tot
  have hsplit_sum : ∀ x : ActiveState B,
      (π {x}).toReal * ((∑' y, (κ x {y}).toReal * g y) - g x) =
        (if x.total = n + 1 then π.real {x} * (mu / queueLoungeUnifRate B lam mu nu) else 0) -
        (if x.total = n then π.real {x} * (lam / queueLoungeUnifRate B lam mu nu) else 0) := by
    intro x
    have hx := queueLoungeKernel_levelIndicator_drift (A := A) hlam hmu hnu n x
    have hcon : (∑' y : ActiveState B, (κ x {y}).toReal * g y) - g x =
        (∑' y : ActiveState B, (κ x).real {y} * g y) - g x := rfl
    rw [hcon, hx, ← Measure.real_def]
    by_cases hxn : x.total = n
    · have hne1 : x.total ≠ n + 1 := by omega
      rw [ite_eq_left hxn, ite_eq_right hne1, ite_eq_left hxn]; ring
    · rw [ite_eq_right hxn]
      by_cases hxn1 : x.total = n + 1
      · rw [ite_eq_left hxn1, ite_eq_left hxn1, ite_eq_right hxn]; ring
      · rw [ite_eq_right hxn1, ite_eq_right hxn1, ite_eq_right hxn]; ring
  have hs1 : Summable (fun x : ActiveState B ↦
      if x.total = n + 1 then π.real {x} * (mu / queueLoungeUnifRate B lam mu nu) else 0) := by
    refine Summable.of_norm_bounded (hs_real.mul_right (mu / queueLoungeUnifRate B lam mu nu))
      fun x ↦ ?_
    have hnn : 0 ≤ mu / queueLoungeUnifRate B lam mu nu :=
      div_nonneg hmu (queueLoungeUnifRate_pos hlam hmu hnu).le
    rw [Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> positivity)]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg ENNReal.toReal_nonneg hnn
  have hs2 : Summable (fun x : ActiveState B ↦
      if x.total = n then π.real {x} * (lam / queueLoungeUnifRate B lam mu nu) else 0) := by
    refine Summable.of_norm_bounded (hs_real.mul_right (lam / queueLoungeUnifRate B lam mu nu))
      fun x ↦ ?_
    have hnn : 0 ≤ lam / queueLoungeUnifRate B lam mu nu :=
      div_nonneg hlam (queueLoungeUnifRate_pos hlam hmu hnu).le
    rw [Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> positivity)]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg ENNReal.toReal_nonneg hnn
  have hsum0 : (∑' x : ActiveState B,
      if x.total = n + 1 then π.real {x} * (mu / queueLoungeUnifRate B lam mu nu) else 0) -
      (∑' x : ActiveState B,
      if x.total = n then π.real {x} * (lam / queueLoungeUnifRate B lam mu nu) else 0) = 0 := by
    rw [← hs1.tsum_sub hs2]
    calc ∑' x : ActiveState B, _ = ∑' x : ActiveState B,
          (π {x}).toReal * ((∑' y, (κ x {y}).toReal * g y) - g x) :=
            tsum_congr fun x ↦ (hsplit_sum x).symm
      _ = 0 := hdrift.2
  have ht1 : (∑' x : ActiveState B,
      if x.total = n + 1 then π.real {x} * (mu / queueLoungeUnifRate B lam mu nu) else 0) =
      levelMass π (n + 1) * (mu / queueLoungeUnifRate B lam mu nu) := by
    rw [levelMass_def, ← tsum_mul_right]
    refine tsum_congr fun x ↦ ?_
    split_ifs <;> ring
  have ht2 : (∑' x : ActiveState B,
      if x.total = n then π.real {x} * (lam / queueLoungeUnifRate B lam mu nu) else 0) =
      levelMass π n * (lam / queueLoungeUnifRate B lam mu nu) := by
    rw [levelMass_def, ← tsum_mul_right]
    refine tsum_congr fun x ↦ ?_
    split_ifs <;> ring
  rw [ht1, ht2] at hsum0
  have hγ : queueLoungeUnifRate B lam mu nu ≠ 0 :=
    (queueLoungeUnifRate_pos hlam hmu hnu).ne'
  have heq : levelMass π (n + 1) * (mu / queueLoungeUnifRate B lam mu nu) =
      levelMass π n * (lam / queueLoungeUnifRate B lam mu nu) := sub_eq_zero.mp hsum0
  have heq' : (mu * levelMass π (n + 1)) / queueLoungeUnifRate B lam mu nu =
      (lam * levelMass π n) / queueLoungeUnifRate B lam mu nu := by
    calc (mu * levelMass π (n + 1)) / queueLoungeUnifRate B lam mu nu
        = levelMass π (n + 1) * (mu / queueLoungeUnifRate B lam mu nu) := by ring
      _ = levelMass π n * (lam / queueLoungeUnifRate B lam mu nu) := heq
      _ = (lam * levelMass π n) / queueLoungeUnifRate B lam mu nu := by ring
  exact ((div_left_inj₀ hγ).mp heq').symm

/-- Exact `M/M/1` total-occupancy law: for `0 < λ < μ`, `0 < ν`, and every system size `n : ℕ`,
the stationary probability of `Q + L = n` in the queue–lounge chain equals `ρ ^ n * (1 - ρ)`,
where `ρ = λ / μ`. -/
theorem levelMass_stationary_eq {A B : ℕ} {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) (hlt : lam < mu) (n : ℕ) :
    levelMass (stationaryMeasure A B hlam hmu hnu hlt) n =
      (loadFactor lam mu) ^ n * (1 - loadFactor lam mu) := by
  let π := stationaryMeasure A B hlam hmu hnu hlt
  have hspec := stationaryMeasure_spec A B hlam hmu hnu hlt
  have hprob : IsProbabilityMeasure π := hspec.1
  have hinv := hspec.2
  have hrel : ∀ k : ℕ, levelMass π k = (loadFactor lam mu) ^ k * levelMass π 0 := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      have hcut := invariant_flux_level_cut hlam.le hmu.le hnu.le hinv m
      have hm1 : levelMass π (m + 1) = loadFactor lam mu * levelMass π m := by
        rw [loadFactor_eq]
        field_simp [hmu.ne']
        linarith [hcut]
      rw [hm1, ih, pow_succ']
      ring
  have hrho_nn : 0 ≤ loadFactor lam mu := div_nonneg hlam.le hmu.le
  have hrho_lt : loadFactor lam mu < 1 := by
    rw [loadFactor_eq, div_lt_one hmu]
    exact hlt
  have hgeom := summable_geometric_of_lt_one hrho_nn hrho_lt
  have hsum_geom : ∑' k : ℕ, (loadFactor lam mu) ^ k * levelMass π 0 =
      (1 - loadFactor lam mu)⁻¹ * levelMass π 0 := by
    rw [tsum_mul_right, tsum_geometric_of_lt_one hrho_nn hrho_lt]
  have htot1 : ∑' k : ℕ, levelMass π k = 1 := tsum_levelMass_eq_one π
  have hpi0 : levelMass π 0 = 1 - loadFactor lam mu := by
    have hcon : (∑' k : ℕ, levelMass π k) =
        ∑' k : ℕ, (loadFactor lam mu) ^ k * levelMass π 0 := tsum_congr hrel
    rw [htot1, hsum_geom] at hcon
    have hne : (1 - loadFactor lam mu) ≠ 0 := sub_ne_zero.mpr hrho_lt.ne'
    have hmul := congrArg (fun x ↦ (1 - loadFactor lam mu) * x) hcon
    rw [mul_one, ← mul_assoc, mul_inv_cancel₀ hne, one_mul] at hmul
    exact hmul.symm
  rw [hrel n, hpi0]

/-- Stationary probability `π_{q, l}` for `q, l : ℕ` (returning `0` if `(q, l) ∉ ActiveState B`). -/
noncomputable def stateProb {B : ℕ} (π : Measure (ActiveState B)) (q l : ℕ) : ℝ :=
  if h : l ≤ B ∧ (q = 0 → l = 0) then π.real {⟨(q, l), h⟩} else 0

/-- Definitional expansion of `QueueLounge.stateProb`. -/
theorem stateProb_def {B : ℕ} (π : Measure (ActiveState B)) (q l : ℕ) :
    stateProb π q l =
      if h : l ≤ B ∧ (q = 0 → l = 0) then π.real {⟨(q, l), h⟩} else 0 := rfl

/-- Evaluation of `stateProb π q l` at an active state `(q, l)` satisfying `A.1` and `l ≤ B`. -/
theorem stateProb_of_valid {B : ℕ} (π : Measure (ActiveState B)) {q l : ℕ}
    (h : l ≤ B ∧ (q = 0 → l = 0)) :
    stateProb π q l = π.real {⟨(q, l), h⟩} := by
  rw [stateProb_def, dite_eq_left h]

@[simp, grind =]
theorem stateProb_of_invalid {B : ℕ} (π : Measure (ActiveState B)) {q l : ℕ}
    (h : ¬ (l ≤ B ∧ (q = 0 → l = 0))) :
    stateProb π q l = 0 := by
  rw [stateProb_def, dite_eq_right h]

/-- Nonnegativity of the stationary state probability `stateProb π q l`. -/
theorem stateProb_nonneg {B : ℕ} (π : Measure (ActiveState B)) (q l : ℕ) :
    0 ≤ stateProb π q l := by
  rw [stateProb_def]
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- Explicit finite sum `∑_{l ≤ B} π_{n - l, l}` equals `levelMass π n`. -/
theorem sum_lounge_stateProb_eq_levelMass {B : ℕ} (π : Measure (ActiveState B)) (n : ℕ) :
    ∑ l ∈ Finset.range (B + 1), (if l ≤ n then stateProb π (n - l) l else 0) =
      levelMass π n := by
  classical
  rw [levelMass_def]
  let lvlSet : Finset (ActiveState B) :=
    (ActiveState.mem_total_finite B n).toFinset.filter (fun s ↦ s.total = n)
  have hmem_lvlSet : ∀ s : ActiveState B, s ∈ lvlSet ↔ s.total = n := fun s ↦ by
    simp only [lvlSet, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.le, h⟩⟩
  have hsup : ∀ s ∉ lvlSet, (if s.total = n then π.real {s} else 0) = 0 := fun s hs ↦
    ite_eq_right ((hmem_lvlSet s).not.mp hs)
  rw [tsum_eq_sum hsup]
  let validLs : Finset ℕ := (Finset.range (B + 1)).filter (fun l ↦ l ≤ n ∧ (n - l = 0 → l = 0))
  have hT_sub : ∑ l ∈ Finset.range (B + 1), (if l ≤ n then stateProb π (n - l) l else 0) =
      ∑ l ∈ validLs, (if l ≤ n then stateProb π (n - l) l else 0) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (B + 1))
      (fun l ↦ l ≤ n ∧ (n - l = 0 → l = 0))]
    have hzero : ∑ l ∈ (Finset.range (B + 1)).filter
        (fun l ↦ ¬ (l ≤ n ∧ (n - l = 0 → l = 0))),
        (if l ≤ n then stateProb π (n - l) l else 0) = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_range] at hl
      by_cases hln : l ≤ n
      · rw [ite_eq_left hln]
        exact stateProb_of_invalid π fun ⟨_, hA1⟩ ↦ hl.2 ⟨hln, hA1⟩
      · exact ite_eq_right hln
    change (∑ l ∈ validLs, if l ≤ n then stateProb π (n - l) l else 0) +
        ∑ l ∈ (Finset.range (B + 1)).filter
          (fun l ↦ ¬ (l ≤ n ∧ (n - l = 0 → l = 0))),
          (if l ≤ n then stateProb π (n - l) l else 0) =
      ∑ l ∈ validLs, if l ≤ n then stateProb π (n - l) l else 0
    rw [hzero, add_zero]
  rw [hT_sub]
  refine Finset.sum_bij'
    (fun l hl ↦
      have hl' : l ≤ B ∧ (n - l = 0 → l = 0) := by
        simp only [validLs, Finset.mem_filter, Finset.mem_range] at hl
        exact ⟨Nat.lt_succ_iff.mp hl.1, hl.2.2⟩
      ⟨(n - l, l), hl'⟩)
    (fun s _ ↦ s.1.2)
    (fun l hl ↦ by
      simp only [validLs, Finset.mem_filter, Finset.mem_range] at hl
      rw [hmem_lvlSet, ActiveState.total_eq]
      exact Nat.sub_add_cancel hl.2.1)
    (fun s hs ↦ by
      rw [hmem_lvlSet, ActiveState.total_eq] at hs
      simp only [validLs, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.lt_succ_of_le s.2.1, Nat.le_add_left s.1.2 s.1.1 |>.trans hs.le,
        fun h0 ↦ s.2.2 ?_⟩
      omega)
    (fun _ _ ↦ rfl)
    (fun s hs ↦ by
      rw [hmem_lvlSet, ActiveState.total_eq] at hs
      ext
      · exact (Nat.eq_sub_of_add_eq hs).symm
      · rfl)
    (fun l hl ↦ by
      simp only [validLs, Finset.mem_filter, Finset.mem_range] at hl
      have hl' : l ≤ B ∧ (n - l = 0 → l = 0) := ⟨Nat.lt_succ_iff.mp hl.1, hl.2.2⟩
      have htot : ActiveState.total (⟨(n - l, l), hl'⟩ : ActiveState B) = n :=
        Nat.sub_add_cancel hl.2.1
      rw [ite_eq_left hl.2.1, ite_eq_left htot, stateProb_of_valid])

/-- Finite-sum `M/M/1` total-occupancy law: for `0 < λ < μ`, `0 < ν`, and every `n : ℕ`,
summing `π_{n - l, l}` over `l ∈ {0, ..., B}` (restricted to `l ≤ n`) yields `ρ ^ n * (1 - ρ)`.
-/
theorem sum_stationary_level_eq {A B : ℕ} {lam mu nu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hnu : 0 < nu) (hlt : lam < mu) (n : ℕ) :
    ∑ l ∈ Finset.range (B + 1),
      (if l ≤ n then stateProb (stationaryMeasure A B hlam hmu hnu hlt) (n - l) l else 0) =
      (loadFactor lam mu) ^ n * (1 - loadFactor lam mu) := by
  rw [sum_lounge_stateProb_eq_levelMass, levelMass_stationary_eq hlam hmu hnu hlt n]

end IrreducibilityAndStability

end Papers.arxiv_2504_19889

end
