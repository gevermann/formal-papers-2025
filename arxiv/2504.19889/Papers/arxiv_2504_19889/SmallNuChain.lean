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

public import Papers.arxiv_2504_19889.QueueLoungeChain

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Kernel.Invariance

/-!
# Small-$\nu$ Approximating Queue–Lounge Markov Chain

Formalization of the `ν = 0` approximating continuous-time Markov chain (`\eqref{eqn_approx1}`–
`\eqref{eqn_approx4}`) from Section 4.3 of Riya Sultana, Khushboo Agarwal, and Veeraruna Kavitha,
*Queue or lounge: strategic design for strategic customers* (`arXiv:2504.19889v1`):

* State space `ApproxState A := {s : ℕ × ℕ // s.1 ≤ A + 1 ∧ (s.1 = 0 → s.2 = 0)}`, enforcing
  the queue-length cap `A + 1` (at `Q > A`, arrivals enter the lounge) and Assumption `A.1`.
* CTMC transitions (`approxArrivalTarget`, `approxServiceTarget`, `approxRate`, `approxExitRate`)
  and uniformized discrete-time Markov kernel `approxKernel` at uniformization rate
  `approxUnifRate lam mu = λ + μ + 1`.
* `Measure.count`-irreducibility (`isIrreducible_approxKernel`), linear Foster–Lyapunov drift
  for `V(s) = s.total` (`approxKernel_tsum_total`), and existence and uniqueness of the
  stationary probability measure `stationaryApproxMeasure` under `0 < λ < μ`.

## Main declarations

* `Papers.arxiv_2504_19889.ApproxState`, `Papers.arxiv_2504_19889.ApproxState.zero`,
  `Papers.arxiv_2504_19889.ApproxState.mkSucc`, `Papers.arxiv_2504_19889.ApproxState.total`:
  approximating state space and constructors.
* `Papers.arxiv_2504_19889.approxArrivalTarget`, `Papers.arxiv_2504_19889.approxServiceTarget`,
  `Papers.arxiv_2504_19889.approxRate`, `Papers.arxiv_2504_19889.approxNeighborFinset`,
  `Papers.arxiv_2504_19889.approxExitRate`, `Papers.arxiv_2504_19889.approxUnifRate`,
  `Papers.arxiv_2504_19889.approxStepWeight`, `Papers.arxiv_2504_19889.approxRowPMF`,
  `Papers.arxiv_2504_19889.approxKernel`, `Papers.arxiv_2504_19889.approxKernel_invariant_iff`:
  CTMC transition rates and uniformized Markov kernel.
* `Papers.arxiv_2504_19889.isIrreducible_approxKernel`,
  `Papers.arxiv_2504_19889.approxKernel_tsum_total`,
  `Papers.arxiv_2504_19889.existsUnique_stationary_approxKernel`,
  `Papers.arxiv_2504_19889.stationaryApproxMeasure`,
  `Papers.arxiv_2504_19889.stationaryApproxMeasure_spec`,
  `Papers.arxiv_2504_19889.stationaryApproxMeasure_unique`:
  irreducibility and Foster–Lyapunov positive recurrence.

## Source correspondence

* `main.tex` (2025-04-28), Section 4.3:
  * `\eqref{eqn_approx1}`–`\eqref{eqn_approx4}`: transition structure of `approxKernel` on
    `ApproxState A`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace Papers.arxiv_2504_19889

/-! ### 1. Approximating state space, CTMC rates, and Markov kernel -/

section ApproxStateAndKernel

/-- State space `S^{(0)}` of the small-`ν` approximating chain with `q ≤ A + 1` and
Assumption `A.1` (`q = 0 → l = 0`). -/
abbrev ApproxState (A : ℕ) : Type :=
  {s : ℕ × ℕ // s.1 ≤ A + 1 ∧ (s.1 = 0 → s.2 = 0)}

/-- The empty state `(0, 0)` in `ApproxState A`. -/
def ApproxState.zero (A : ℕ) : ApproxState A :=
  ⟨(0, 0), Nat.zero_le (A + 1), fun _ ↦ rfl⟩

@[simp, grind =]
theorem ApproxState.zero_val (A : ℕ) : (ApproxState.zero A).1 = (0, 0) := rfl

/-- Total occupancy `q + l` of an approximating state `(q, l)`. -/
def ApproxState.total {A : ℕ} (s : ApproxState A) : ℕ := s.1.1 + s.1.2

@[simp, grind =]
theorem ApproxState.total_eq {A : ℕ} (s : ApproxState A) : s.total = s.1.1 + s.1.2 := rfl

/-- Construct an approximating state at queue length `q + 1` (`q ≤ A`) and lounge occupancy
`l`. -/
def ApproxState.mkSucc {A : ℕ} (q l : ℕ) (hq : q ≤ A) : ApproxState A :=
  ⟨(q + 1, l), Nat.succ_le_succ hq, fun h ↦ absurd h (Nat.succ_ne_zero q)⟩

@[simp, grind =]
theorem ApproxState.mkSucc_val {A : ℕ} (q l : ℕ) (hq : q ≤ A) :
    (ApproxState.mkSucc q l hq).1 = (q + 1, l) := rfl

/-- Assumption `A.1`: when the queue is empty (`q = 0`), the lounge is also empty (`l = 0`). -/
theorem ApproxState.lounge_eq_zero_of_queue_zero {A : ℕ} {s : ApproxState A} (hq : s.1.1 = 0) :
    s.1.2 = 0 := s.2.2 hq

/-- Any approximating state with total occupancy `0` equals `ApproxState.zero A`. -/
theorem ApproxState.eq_zero_of_total_eq_zero {A : ℕ} {s : ApproxState A} (ht : s.total = 0) :
    s = ApproxState.zero A := by
  ext <;> dsimp only [ApproxState.zero_val, ApproxState.total_eq] at ht ⊢ <;> omega

/-- Every sublevel set `{s : ApproxState A | s.total ≤ n}` is finite. -/
theorem ApproxState.mem_total_finite (A n : ℕ) : {s : ApproxState A | s.total ≤ n}.Finite := by
  have hsub : {s : ApproxState A | s.total ≤ n} ⊆
      Subtype.val ⁻¹' ((Set.Iic n) ×ˢ (Set.Iic n)) := fun s hs ↦
    ⟨Nat.le_trans (Nat.le_add_right _ _) hs, Nat.le_trans (Nat.le_add_left _ _) hs⟩
  exact (((Set.finite_le_nat n).prod (Set.finite_le_nat n)).preimage
    Subtype.val_injective.injOn).subset hsub

/-- Arrival target of `s : ApproxState A`: enters the lounge if `A < q`, and joins the queue
otherwise. -/
def approxArrivalTarget (A : ℕ) (s : ApproxState A) : ApproxState A :=
  ⟨if A < s.1.1 then (s.1.1, s.1.2 + 1) else (s.1.1 + 1, s.1.2), by
    split_ifs with h
    · exact ⟨s.2.1, fun h0 ↦ by change s.1.1 = 0 at h0; omega⟩
    · exact ⟨Nat.succ_le_succ (Nat.le_of_not_lt h), fun h0 ↦ h0.elim⟩⟩

/-- Service-completion target of `s : ApproxState A` (self-loop at `(0, 0)`, and moves one
customer from lounge to queue at `(1, l)` with `l > 0`). -/
def approxServiceTarget (A : ℕ) (s : ApproxState A) : ApproxState A :=
  ⟨if s.1.1 = 0 then (0, 0)
   else if 0 < s.1.2 ∧ s.1.1 = 1 then (1, s.1.2 - 1)
   else (s.1.1 - 1, s.1.2), by
    split_ifs with h0 h1
    · exact ⟨Nat.zero_le (A + 1), fun _ ↦ rfl⟩
    · exact ⟨Nat.succ_le_succ (Nat.zero_le A), fun h ↦ h.elim⟩
    · refine ⟨Nat.le_trans (Nat.sub_le _ _) s.2.1, fun hq ↦ ?_⟩
      change s.1.1 - 1 = 0 at hq
      by_cases hl0 : s.1.2 = 0
      · exact hl0
      · exact absurd ⟨Nat.pos_of_ne_zero hl0, by omega⟩ h1⟩

@[simp, grind =]
theorem approxArrivalTarget_eq {A : ℕ} (s : ApproxState A) :
    (approxArrivalTarget A s).1 =
      if A < s.1.1 then (s.1.1, s.1.2 + 1) else (s.1.1 + 1, s.1.2) := rfl

@[simp, grind =]
theorem approxServiceTarget_eq {A : ℕ} (s : ApproxState A) :
    (approxServiceTarget A s).1 =
      if s.1.1 = 0 then (0, 0)
      else if 0 < s.1.2 ∧ s.1.1 = 1 then (1, s.1.2 - 1)
      else (s.1.1 - 1, s.1.2) := rfl

/-- Arrival transitions strictly increase total occupancy by `1`. -/
theorem approxArrivalTarget_total {A : ℕ} (s : ApproxState A) :
    (approxArrivalTarget A s).total = s.total + 1 := by
  dsimp only [ApproxState.total, approxArrivalTarget_eq]; split_ifs <;> omega

/-- Service transitions decrease total occupancy by `1` whenever `s ≠ (0, 0)`. -/
theorem approxServiceTarget_total_of_ne_zero {A : ℕ} {s : ApproxState A}
    (hs : s ≠ ApproxState.zero A) : (approxServiceTarget A s).total + 1 = s.total := by
  have hq0 : s.1.1 ≠ 0 :=
    fun hq ↦ hs (Subtype.ext (Prod.ext hq (s.lounge_eq_zero_of_queue_zero hq)))
  dsimp only [ApproxState.total, approxServiceTarget_eq]; split_ifs <;> omega

/-- Arrival target of `s` is distinct from `s`. -/
theorem approxArrivalTarget_ne_self {A : ℕ} (s : ApproxState A) :
    approxArrivalTarget A s ≠ s := fun h ↦ by
  have ht := congrArg ApproxState.total h; rw [approxArrivalTarget_total] at ht; omega

/-- Service target of a nonzero state `s` is distinct from `s`. -/
theorem approxServiceTarget_ne_self {A : ℕ} {s : ApproxState A} (hs : s ≠ ApproxState.zero A) :
    approxServiceTarget A s ≠ s := fun h ↦ by
  have ht := congrArg ApproxState.total h
  have h2 := approxServiceTarget_total_of_ne_zero hs
  omega

/-- Arrival target and service target of `s` are always distinct. -/
theorem approxArrivalTarget_ne_serviceTarget {A : ℕ} (s : ApproxState A) :
    approxArrivalTarget A s ≠ approxServiceTarget A s := fun h ↦ by
  have ht := congrArg ApproxState.total h
  rw [approxArrivalTarget_total] at ht
  dsimp only [ApproxState.total, approxServiceTarget_eq] at ht
  split_ifs at ht <;> omega

/-- Off-diagonal CTMC transition rate of the approximating system on `ApproxState A`. -/
def approxRate (A : ℕ) (lam mu : ℝ) (s t : ApproxState A) : ℝ :=
  if s = t then 0
  else
    (if t = approxArrivalTarget A s then lam else 0) +
    (if s ≠ ApproxState.zero A ∧ t = approxServiceTarget A s then mu else 0)

/-- Definitional expansion of `QueueLounge.approxRate`. -/
theorem approxRate_def (A : ℕ) (lam mu : ℝ) (s t : ApproxState A) :
    approxRate A lam mu s t =
      if s = t then 0
      else
        (if t = approxArrivalTarget A s then lam else 0) +
        (if s ≠ ApproxState.zero A ∧ t = approxServiceTarget A s then mu else 0) := rfl

@[simp, grind =]
theorem approxRate_self (A : ℕ) (lam mu : ℝ) (s : ApproxState A) :
    approxRate A lam mu s s = 0 := by rw [approxRate_def, ite_eq_left rfl]

/-- Nonnegativity of `approxRate` for `0 ≤ λ, μ`. -/
theorem approxRate_nonneg {A : ℕ} {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (s t : ApproxState A) : 0 ≤ approxRate A lam mu s t := by
  rw [approxRate_def]; split_ifs <;> positivity

@[simp]
theorem approxRate_arrivalTarget {A : ℕ} (lam mu : ℝ) (s : ApproxState A) :
    approxRate A lam mu s (approxArrivalTarget A s) = lam := by
  rw [approxRate_def, ite_eq_right (approxArrivalTarget_ne_self s).symm, ite_eq_left rfl,
    ite_eq_right (fun ⟨_, h⟩ ↦ approxArrivalTarget_ne_serviceTarget s h), add_zero]

@[simp]
theorem approxRate_serviceTarget {A : ℕ} (lam mu : ℝ) {s : ApproxState A}
    (hs : s ≠ ApproxState.zero A) :
    approxRate A lam mu s (approxServiceTarget A s) = mu := by
  rw [approxRate_def, ite_eq_right (approxServiceTarget_ne_self hs).symm,
    ite_eq_right (approxArrivalTarget_ne_serviceTarget s).symm, ite_eq_left ⟨hs, rfl⟩, zero_add]

/-- Vanishing of `approxRate` outside the arrival and service targets. -/
theorem approxRate_eq_zero_of_notMem {A : ℕ} (lam mu : ℝ) {s t : ApproxState A}
    (ht1 : t ≠ approxArrivalTarget A s) (ht2 : t ≠ approxServiceTarget A s) :
    approxRate A lam mu s t = 0 := by
  rw [approxRate_def]
  by_cases hst : s = t
  · exact ite_eq_left hst
  · rw [ite_eq_right hst, ite_eq_right ht1, ite_eq_right (fun h ↦ ht2 h.2), add_zero]

/-- Support `Finset` of possible one-step CTMC targets from `s : ApproxState A`. -/
def approxNeighborFinset (A : ℕ) (s : ApproxState A) : Finset (ApproxState A) :=
  {s, approxArrivalTarget A s, approxServiceTarget A s}

/-- Definitional expansion of `QueueLounge.approxNeighborFinset`. -/
theorem approxNeighborFinset_def (A : ℕ) (s : ApproxState A) :
    approxNeighborFinset A s = {s, approxArrivalTarget A s, approxServiceTarget A s} := rfl

/-- Every state lies in its own one-step neighbor support `approxNeighborFinset A s`. -/
lemma mem_approxNeighborFinset_self (A : ℕ) (s : ApproxState A) :
    s ∈ approxNeighborFinset A s := by simp [approxNeighborFinset_def]

/-- Total departure rate from `s : ApproxState A`: `λ + μ·1_{s ≠ 0}`. -/
noncomputable def approxExitRate {A : ℕ} (lam mu : ℝ) (s : ApproxState A) : ℝ :=
  lam + (if s ≠ ApproxState.zero A then mu else 0)

/-- Definitional expansion of `QueueLounge.approxExitRate`. -/
theorem approxExitRate_def {A : ℕ} (lam mu : ℝ) (s : ApproxState A) :
    approxExitRate lam mu s = lam + (if s ≠ ApproxState.zero A then mu else 0) := rfl

@[simp, grind =]
theorem approxExitRate_eq {A : ℕ} (lam mu : ℝ) (s : ApproxState A) :
    approxExitRate lam mu s = lam + (if s ≠ ApproxState.zero A then mu else 0) := rfl

/-- `approxExitRate` equals the sum of off-diagonal rates over `approxNeighborFinset`. -/
theorem approxExitRate_eq_sum_neighborFinset (A : ℕ) (lam mu : ℝ) (s : ApproxState A) :
    ∑ t ∈ approxNeighborFinset A s, approxRate A lam mu s t = approxExitRate lam mu s := by
  classical
  have hne : ∀ t, approxRate A lam mu s t =
      (if t = approxArrivalTarget A s then lam else 0) +
      (if s ≠ ApproxState.zero A ∧ t = approxServiceTarget A s then mu else 0) := fun t ↦ by
    rw [approxRate_def]
    by_cases hst : s = t
    · subst hst
      rw [ite_eq_left rfl, ite_eq_right (approxArrivalTarget_ne_self s).symm,
        ite_eq_right fun ⟨h0, h⟩ ↦ approxServiceTarget_ne_self h0 h.symm, add_zero]
    · rw [ite_eq_right hst]
  simp_rw [hne, Finset.sum_add_distrib]
  have s1 : (∑ t ∈ approxNeighborFinset A s,
      if t = approxArrivalTarget A s then lam else 0) = lam := by
    rw [Finset.sum_eq_single (approxArrivalTarget A s)]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; simp [approxNeighborFinset_def] at h
  have s2 : (∑ t ∈ approxNeighborFinset A s,
      if s ≠ ApproxState.zero A ∧ t = approxServiceTarget A s then mu else 0) =
      if s ≠ ApproxState.zero A then mu else 0 := by
    by_cases hs0 : s ≠ ApproxState.zero A
    · rw [ite_eq_left hs0, Finset.sum_eq_single (approxServiceTarget A s)]
      · simp [hs0]
      · intro b _ hb; simp [hb]
      · intro h; simp [approxNeighborFinset_def] at h
    · rw [ite_eq_right hs0]
      exact Finset.sum_eq_zero fun b _ ↦ ite_eq_right fun h ↦ hs0 h.1
  rw [s1, s2, approxExitRate_def]

/-- Strict uniformization rate `γ = λ + μ + 1` bounding all exit rates on `ApproxState A`. -/
noncomputable def approxUnifRate (lam mu : ℝ) : ℝ := lam + mu + 1

/-- Definitional expansion of `QueueLounge.approxUnifRate`. -/
theorem approxUnifRate_def (lam mu : ℝ) : approxUnifRate lam mu = lam + mu + 1 := rfl

@[simp, grind =]
theorem approxUnifRate_eq (lam mu : ℝ) : approxUnifRate lam mu = lam + mu + 1 := rfl

/-- Positivity of `approxUnifRate` for `0 ≤ λ, μ`. -/
theorem approxUnifRate_pos {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) :
    0 < approxUnifRate lam mu := by rw [approxUnifRate_eq]; linarith

/-- Uniformization rate dominates every exit rate by at least `1`. -/
theorem approxExitRate_le_unifRate {A : ℕ} {lam mu : ℝ} (hmu : 0 ≤ mu) (s : ApproxState A) :
    approxExitRate lam mu s + 1 ≤ approxUnifRate lam mu := by
  rw [approxExitRate_eq, approxUnifRate_eq]; split_ifs <;> linarith

/-- One-step uniformized transition weight on `ApproxState A`. -/
noncomputable def approxStepWeight (A : ℕ) (lam mu : ℝ) (s t : ApproxState A) : ℝ :=
  if t = s then 1 - approxExitRate lam mu s / approxUnifRate lam mu
  else approxRate A lam mu s t / approxUnifRate lam mu

/-- Definitional expansion of `QueueLounge.approxStepWeight`. -/
theorem approxStepWeight_def (A : ℕ) (lam mu : ℝ) (s t : ApproxState A) :
    approxStepWeight A lam mu s t =
      if t = s then 1 - approxExitRate lam mu s / approxUnifRate lam mu
      else approxRate A lam mu s t / approxUnifRate lam mu := rfl

/-- Vanishing of `approxStepWeight` outside `approxNeighborFinset A s`. -/
theorem approxStepWeight_eq_zero_of_notMem {A : ℕ} (lam mu : ℝ) {s t : ApproxState A}
    (ht : t ∉ approxNeighborFinset A s) : approxStepWeight A lam mu s t = 0 := by
  rw [approxStepWeight_def]
  simp only [approxNeighborFinset_def, Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  rw [ite_eq_right ht.1, approxRate_eq_zero_of_notMem lam mu ht.2.1 ht.2.2, zero_div]

/-- Nonnegativity of `approxStepWeight` for `0 ≤ λ, μ`. -/
theorem approxStepWeight_nonneg {A : ℕ} {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (s t : ApproxState A) : 0 ≤ approxStepWeight A lam mu s t := by
  rw [approxStepWeight_def]
  have hγ := approxUnifRate_pos hlam hmu
  split_ifs
  · have hex : approxExitRate lam mu s ≤ approxUnifRate lam mu := by
      linarith [approxExitRate_le_unifRate (lam := lam) hmu s]
    exact sub_nonneg.mpr ((div_le_one hγ).mpr hex)
  · exact div_nonneg (approxRate_nonneg hlam hmu s t) hγ.le

/-- Strict positivity of the lazy self-loop probability `approxStepWeight A lam mu s s`. -/
theorem approxStepWeight_self_pos {A : ℕ} {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (s : ApproxState A) : 0 < approxStepWeight A lam mu s s := by
  rw [approxStepWeight_def, ite_eq_left rfl, sub_pos, div_lt_one (approxUnifRate_pos hlam hmu)]
  linarith [approxExitRate_le_unifRate (lam := lam) hmu s]

/-- One-step weights over `approxNeighborFinset A s` sum to `1`. -/
theorem sum_neighborFinset_approxStepWeight {A : ℕ} {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (s : ApproxState A) :
    ∑ t ∈ approxNeighborFinset A s, approxStepWeight A lam mu s t = 1 := by
  have hγ : approxUnifRate lam mu ≠ 0 := (approxUnifRate_pos hlam hmu).ne'
  rw [← Finset.add_sum_erase _ _ (mem_approxNeighborFinset_self A s), approxStepWeight_def,
    ite_eq_left rfl]
  have hrest : ∑ t ∈ (approxNeighborFinset A s).erase s, approxStepWeight A lam mu s t =
      (∑ t ∈ (approxNeighborFinset A s).erase s, approxRate A lam mu s t) /
        approxUnifRate lam mu := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [approxStepWeight_def, ite_eq_right (Finset.ne_of_mem_erase ht)]
  have hsum : ∑ t ∈ (approxNeighborFinset A s).erase s, approxRate A lam mu s t =
      approxExitRate lam mu s := by
    have heq := approxExitRate_eq_sum_neighborFinset A lam mu s
    rwa [← Finset.add_sum_erase _ _ (mem_approxNeighborFinset_self A s),
      approxRate_self, zero_add] at heq
  rw [hrest, hsum]
  field_simp [hγ]
  ring

/-- Total `ℝ≥0∞` transition mass of `approxStepWeight` from any state `s` equals `1`. -/
theorem tsum_approxStepWeight_ennreal {A : ℕ} {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (s : ApproxState A) :
    ∑' t : ApproxState A, ENNReal.ofReal (approxStepWeight A lam mu s t) = 1 := by
  rw [tsum_eq_sum (s := approxNeighborFinset A s)]
  · rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ ↦ approxStepWeight_nonneg hlam hmu s t),
      sum_neighborFinset_approxStepWeight hlam hmu s, ENNReal.ofReal_one]
  · intro t ht; rw [approxStepWeight_eq_zero_of_notMem lam mu ht, ENNReal.ofReal_zero]

/-- Row transition `PMF` of the uniformized approximating Markov chain on `ApproxState A`. -/
noncomputable def approxRowPMF {A : ℕ} {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (s : ApproxState A) : PMF (ApproxState A) :=
  ⟨fun t ↦ ENNReal.ofReal (approxStepWeight A lam mu s t),
    CompleteLattice.summable.hasSum_iff.mpr (tsum_approxStepWeight_ennreal hlam hmu s)⟩

@[simp, grind =]
theorem approxRowPMF_apply {A : ℕ} {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (s t : ApproxState A) :
    approxRowPMF (A := A) hlam hmu s t = ENNReal.ofReal (approxStepWeight A lam mu s t) := rfl

/-- Uniformized discrete-time Markov kernel of the small-`ν` approximating chain on
`ApproxState A`. -/
noncomputable def approxKernel (A : ℕ) {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) :
    Kernel (ApproxState A) (ApproxState A) :=
  Kernel.ofPMF (approxRowPMF (A := A) hlam hmu)

/-- Definitional expansion of `QueueLounge.approxKernel`. -/
theorem approxKernel_def (A : ℕ) {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) :
    approxKernel A hlam hmu = Kernel.ofPMF (approxRowPMF (A := A) hlam hmu) := rfl

/-- `IsMarkovKernel` instance for the uniformized approximating kernel `approxKernel A`. -/
instance instIsMarkovKernelApproxKernel (A : ℕ) {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) :
    IsMarkovKernel (approxKernel A hlam hmu) := by
  rw [approxKernel_def]; infer_instance

@[simp]
theorem approxKernel_apply_singleton {A : ℕ} {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (s t : ApproxState A) :
    approxKernel A hlam hmu s {t} = ENNReal.ofReal (approxStepWeight A lam mu s t) := by
  rw [approxKernel_def, Kernel.ofPMF_apply_singleton]; rfl

@[simp]
theorem approxKernel_real_apply_singleton {A : ℕ} {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (s t : ApproxState A) :
    (approxKernel A hlam hmu s).real {t} = approxStepWeight A lam mu s t := by
  rw [Measure.real_def, approxKernel_apply_singleton,
    ENNReal.toReal_ofReal (approxStepWeight_nonneg hlam hmu s t)]

/-- Stationarity criterion for `PMF`-backed measures under `approxKernel`. -/
theorem approxKernel_invariant_iff (A : ℕ) {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (π : PMF (ApproxState A)) :
    (approxKernel A hlam hmu).Invariant π.toMeasure ↔
      ∀ t : ApproxState A, ∑' s : ApproxState A, π s * approxRowPMF hlam hmu s t = π t := by
  rw [approxKernel_def, Kernel.invariant_ofPMF_toMeasure_iff]

end ApproxStateAndKernel

/-! ### 2. Irreducibility and Foster–Lyapunov positive recurrence -/

section IrreducibilityAndStability

private lemma approxKernel_reaches_arrival {A : ℕ} {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (s : ApproxState A) :
    (approxKernel A hlam.le hmu.le).Reaches s (approxArrivalTarget A s) := by
  refine Kernel.reaches_of_pos ?_
  rw [approxKernel_apply_singleton, ENNReal.ofReal_pos, approxStepWeight_def,
    ite_eq_right (approxArrivalTarget_ne_self s), approxRate_arrivalTarget]
  exact div_pos hlam (approxUnifRate_pos hlam.le hmu.le)

private lemma approxKernel_reaches_service {A : ℕ} {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {s : ApproxState A} (hs : s ≠ ApproxState.zero A) :
    (approxKernel A hlam.le hmu.le).Reaches s (approxServiceTarget A s) := by
  refine Kernel.reaches_of_pos ?_
  rw [approxKernel_apply_singleton, ENNReal.ofReal_pos, approxStepWeight_def,
    ite_eq_right (approxServiceTarget_ne_self hs), approxRate_serviceTarget lam mu hs]
  exact div_pos hmu (approxUnifRate_pos hlam.le hmu.le)

private lemma reaches_zero_of_total {A : ℕ} {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (n : ℕ) (s : ApproxState A) (hs : s.total = n) :
    (approxKernel A hlam.le hmu.le).Reaches s (ApproxState.zero A) := by
  induction n generalizing s with
  | zero => rw [s.eq_zero_of_total_eq_zero hs]; exact Kernel.Reaches.refl _
  | succ k ih =>
    have hs0 : s ≠ ApproxState.zero A := fun hz ↦ by rw [hz] at hs; simp [ApproxState.total] at hs
    have htot := approxServiceTarget_total_of_ne_zero hs0
    exact (approxKernel_reaches_service hlam hmu hs0).trans (ih _ (by omega))

private lemma reaches_queue_zero {A : ℕ} {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    ∀ (q : ℕ) (hq : q ≤ A + 1), (approxKernel A hlam.le hmu.le).Reaches
      (ApproxState.zero A) (⟨(q, 0), hq, fun _ ↦ rfl⟩) := by
  intro q hq
  induction q with
  | zero => exact Kernel.Reaches.refl _
  | succ k ih =>
    have hk : k ≤ A := by omega
    let sk : ApproxState A := ⟨(k, 0), by omega, fun _ ↦ rfl⟩
    have hstep : approxArrivalTarget A sk = ⟨(k + 1, 0), hq, fun _ ↦ rfl⟩ := by
      ext <;> simp [sk, approxArrivalTarget_eq, hk.not_gt]
    exact (ih (by omega)).trans (hstep ▸ approxKernel_reaches_arrival hlam hmu sk)

private lemma reaches_A_succ_lounge {A : ℕ} {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (l : ℕ) :
    (approxKernel A hlam.le hmu.le).Reaches
      (ApproxState.mkSucc A 0 le_rfl) (ApproxState.mkSucc A l le_rfl) := by
  induction l with
  | zero => exact Kernel.Reaches.refl _
  | succ j ih =>
    have hstep : approxArrivalTarget A (ApproxState.mkSucc A j le_rfl) =
        ApproxState.mkSucc A (j + 1) le_rfl := by
      ext <;> simp [ApproxState.mkSucc, approxArrivalTarget_eq]
    exact ih.trans (hstep ▸ approxKernel_reaches_arrival hlam hmu _)

private lemma reaches_down_queue {A : ℕ} {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (l q k : ℕ) (hq : 1 ≤ q) (hqk : q ≤ k + 1) (hkA : k ≤ A) :
    (approxKernel A hlam.le hmu.le).Reaches
      (ApproxState.mkSucc k l hkA) (ApproxState.mkSucc (q - 1) l (by omega)) := by
  induction k generalizing q with
  | zero =>
    have hq1 : q = 1 := by omega
    subst hq1; exact Kernel.Reaches.refl _
  | succ m ih =>
    rcases eq_or_lt_of_le hqk with rfl | hlt
    · simp only [Nat.add_sub_cancel]; exact Kernel.Reaches.refl _
    · have hne0 : ApproxState.mkSucc (m + 1) l hkA ≠ ApproxState.zero A := fun hz ↦ by
        have h1 := congrArg (fun x : ApproxState A ↦ x.1.1) hz; simp [ApproxState.mkSucc] at h1
      have hstep : approxServiceTarget A (ApproxState.mkSucc (m + 1) l hkA) =
          ApproxState.mkSucc m l (by omega) := by
        ext <;> simp [ApproxState.mkSucc, approxServiceTarget_eq]
      exact (approxKernel_reaches_service hlam hmu hne0).trans
        (hstep ▸ ih q hq (by omega) (by omega))

private lemma reaches_from_zero {A : ℕ} {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (t : ApproxState A) : (approxKernel A hlam.le hmu.le).Reaches (ApproxState.zero A) t := by
  rcases Nat.eq_zero_or_pos t.1.1 with hq0 | hqpos
  · have ht : t = ApproxState.zero A := by
      ext <;> [exact hq0; exact t.lounge_eq_zero_of_queue_zero hq0]
    rw [ht]; exact Kernel.Reaches.refl _
  · obtain ⟨q', hq'⟩ := Nat.exists_eq_succ_of_ne_zero hqpos.ne'
    have hq'A : q' ≤ A := by have := t.2.1; omega
    have hteq : t = ApproxState.mkSucc q' t.1.2 hq'A := by
      ext <;> simp [ApproxState.mkSucc, hq']
    rw [hteq]
    have h0A : (approxKernel A hlam.le hmu.le).Reaches
        (ApproxState.zero A) (ApproxState.mkSucc A 0 le_rfl) :=
      reaches_queue_zero (A := A) hlam hmu (A + 1) le_rfl
    have hAl := reaches_A_succ_lounge (A := A) hlam hmu t.1.2
    have hdown := reaches_down_queue (A := A) hlam hmu t.1.2 t.1.1 A hqpos
      (by have := t.2.1; omega) le_rfl
    have heq : ApproxState.mkSucc (t.1.1 - 1) t.1.2 (by omega) =
        ApproxState.mkSucc q' t.1.2 hq'A :=
      Subtype.ext (Prod.ext (by simp [ApproxState.mkSucc]; omega) rfl)
    rw [heq] at hdown
    exact h0A.trans (hAl.trans hdown)

/-- The approximating Markov kernel is `Measure.count`-irreducible for all `λ, μ > 0` and
all thresholds `A : ℕ`. -/
theorem isIrreducible_approxKernel (A : ℕ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    (approxKernel A hlam.le hmu.le).IsIrreducible Measure.count := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  intro s t
  exact (reaches_zero_of_total hlam hmu s.total s rfl).trans (reaches_from_zero hlam hmu t)

/-- Linear Foster–Lyapunov drift calculation on `ApproxState A` for `V(s) = s.total`. -/
theorem approxKernel_tsum_total {A : ℕ} {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (s : ApproxState A) :
    Summable (fun t : ApproxState A ↦ (approxKernel A hlam hmu s).real {t} * (t.total : ℝ)) ∧
      ∑' t : ApproxState A, (approxKernel A hlam hmu s).real {t} * (t.total : ℝ) =
        (s.total : ℝ) +
          (lam - if s ≠ ApproxState.zero A then mu else 0) / approxUnifRate lam mu := by
  classical
  have hsup : ∀ t ∉ approxNeighborFinset A s,
      (approxKernel A hlam hmu s).real {t} * (t.total : ℝ) = 0 := fun t ht ↦ by
    rw [approxKernel_real_apply_singleton, approxStepWeight_eq_zero_of_notMem lam mu ht, zero_mul]
  refine ⟨summable_of_ne_finset_zero hsup, ?_⟩
  rw [tsum_eq_sum (s := approxNeighborFinset A s) hsup]
  have hprob : ∑ t ∈ approxNeighborFinset A s, (approxKernel A hlam hmu s).real {t} = 1 := by
    simp only [approxKernel_real_apply_singleton]
    exact sum_neighborFinset_approxStepWeight hlam hmu s
  have hterm : ∀ t ∈ approxNeighborFinset A s,
      (approxKernel A hlam hmu s).real {t} * ((t.total : ℝ) - (s.total : ℝ)) =
        (if t = approxArrivalTarget A s then lam / approxUnifRate lam mu else 0) +
        (if s ≠ ApproxState.zero A ∧ t = approxServiceTarget A s then
          -(mu / approxUnifRate lam mu) else 0) := fun t _ ↦ by
    rw [approxKernel_real_apply_singleton, approxStepWeight_def]
    by_cases hts : t = s
    · subst hts
      rw [ite_eq_left rfl, sub_self, mul_zero,
        ite_eq_right (approxArrivalTarget_ne_self t).symm,
        ite_eq_right fun ⟨h0, h⟩ ↦ approxServiceTarget_ne_self h0 h.symm, add_zero]
    · rw [ite_eq_right hts, approxRate_def, ite_eq_right (Ne.symm hts)]
      by_cases ha : t = approxArrivalTarget A s
      · subst ha
        have hsv : ¬ (s ≠ ApproxState.zero A ∧
            approxArrivalTarget A s = approxServiceTarget A s) :=
          fun ⟨_, h⟩ ↦ approxArrivalTarget_ne_serviceTarget s h
        have htot : ((approxArrivalTarget A s).total : ℝ) - (s.total : ℝ) = 1 := by
          have := approxArrivalTarget_total (A := A) s
          exact_mod_cast (by omega : ((approxArrivalTarget A s).total : ℤ) - (s.total : ℤ) = 1)
        rw [ite_eq_left rfl, ite_eq_right hsv, add_zero, htot, mul_one,
          ite_eq_left rfl, ite_eq_right hsv, add_zero]
      · rw [ite_eq_right ha, zero_add]
        by_cases hsv : s ≠ ApproxState.zero A ∧ t = approxServiceTarget A s
        · have htot : (t.total : ℝ) - (s.total : ℝ) = -1 := by
            have h1 := approxServiceTarget_total_of_ne_zero hsv.1
            rw [← hsv.2] at h1
            exact_mod_cast (by omega : (t.total : ℤ) - (s.total : ℤ) = -1)
          rw [ite_eq_left hsv, htot, ite_eq_right ha, ite_eq_left hsv, zero_add]; ring
        · rw [ite_eq_right hsv, zero_div, zero_mul, ite_eq_right ha, ite_eq_right hsv, add_zero]
  have hdiff : ∑ t ∈ approxNeighborFinset A s,
      (approxKernel A hlam hmu s).real {t} * ((t.total : ℝ) - (s.total : ℝ)) =
      (lam - if s ≠ ApproxState.zero A then mu else 0) / approxUnifRate lam mu := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have sum1 : (∑ t ∈ approxNeighborFinset A s,
        if t = approxArrivalTarget A s then lam / approxUnifRate lam mu else 0) =
        lam / approxUnifRate lam mu := by
      rw [Finset.sum_eq_single (approxArrivalTarget A s)]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; simp [approxNeighborFinset_def] at h
    have sum2 : (∑ t ∈ approxNeighborFinset A s,
        if s ≠ ApproxState.zero A ∧ t = approxServiceTarget A s then
          -(mu / approxUnifRate lam mu) else 0) =
        -(if s ≠ ApproxState.zero A then mu else 0) / approxUnifRate lam mu := by
      by_cases hs0 : s ≠ ApproxState.zero A
      · rw [ite_eq_left hs0, Finset.sum_eq_single (approxServiceTarget A s)]
        · simp [hs0, neg_div]
        · intro b _ hb; simp [hb]
        · intro h; simp [approxNeighborFinset_def] at h
      · rw [ite_eq_right hs0, neg_zero, zero_div]
        exact Finset.sum_eq_zero fun b _ ↦ ite_eq_right fun h ↦ hs0 h.1
    rw [sum1, sum2, ← add_div, sub_eq_add_neg]
  calc ∑ t ∈ approxNeighborFinset A s, (approxKernel A hlam hmu s).real {t} * (t.total : ℝ)
      = ∑ t ∈ approxNeighborFinset A s,
          ((approxKernel A hlam hmu s).real {t} * ((t.total : ℝ) - (s.total : ℝ)) +
            (approxKernel A hlam hmu s).real {t} * (s.total : ℝ)) :=
          Finset.sum_congr rfl fun t _ ↦ by ring
    _ = (lam - if s ≠ ApproxState.zero A then mu else 0) / approxUnifRate lam mu +
        (∑ t ∈ approxNeighborFinset A s, (approxKernel A hlam hmu s).real {t}) * (s.total : ℝ) := by
          rw [Finset.sum_add_distrib, hdiff, ← Finset.sum_mul]
    _ = (s.total : ℝ) +
          (lam - if s ≠ ApproxState.zero A then mu else 0) / approxUnifRate lam mu := by
          rw [hprob, one_mul, add_comm]

/-- Under `0 < λ < μ`, the approximating Markov kernel admits a unique invariant probability
measure on `ApproxState A`. -/
theorem existsUnique_stationary_approxKernel (A : ℕ) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu) :
    ∃! π : Measure (ApproxState A),
      IsProbabilityMeasure π ∧ (approxKernel A hlam.le hmu.le).Invariant π := by
  have := isIrreducible_approxKernel A hlam hmu
  set γ : ℝ := approxUnifRate lam mu
  set ε : ℝ := (mu - lam) / γ
  have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (approxUnifRate_pos hlam.le hmu.le)
  refine Kernel.existsUnique_invariant_probabilityMeasure_of_foster_real
    (approxKernel A hlam.le hmu.le)
    {ApproxState.zero A} (Set.finite_singleton _) (Set.singleton_nonempty _)
    ε hε (fun s ↦ (s.total : ℝ)) (fun s ↦ Nat.cast_nonneg s.total) ?_ ?_
  · intro s hs
    have hs0 : s ≠ ApproxState.zero A := by simpa using hs
    obtain ⟨hsumm, hsum⟩ := approxKernel_tsum_total (A := A) hlam.le hmu.le s
    refine ⟨hsumm, ?_⟩
    rw [hsum, ite_eq_left hs0]
    have halg : ε + ((s.total : ℝ) + (lam - mu) / γ) = (s.total : ℝ) := by
      dsimp only [ε]; ring
    linarith [halg]
  · intro a _; exact (approxKernel_tsum_total (A := A) hlam.le hmu.le a).1

/-- The unique stationary probability measure of `approxKernel A` under `0 < λ < μ`. -/
noncomputable def stationaryApproxMeasure (A : ℕ) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu) : Measure (ApproxState A) :=
  Classical.choose (existsUnique_stationary_approxKernel A hlam hmu hlt)

/-- `stationaryApproxMeasure` is a stationary probability measure of `approxKernel A`. -/
theorem stationaryApproxMeasure_spec (A : ℕ) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu) :
    IsProbabilityMeasure (stationaryApproxMeasure A hlam hmu hlt) ∧
      (approxKernel A hlam.le hmu.le).Invariant (stationaryApproxMeasure A hlam hmu hlt) :=
  (Classical.choose_spec (existsUnique_stationary_approxKernel A hlam hmu hlt)).1

/-- Uniqueness of the stationary probability measure `stationaryApproxMeasure`. -/
theorem stationaryApproxMeasure_unique (A : ℕ) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu)
    {π : Measure (ApproxState A)} (hprob : IsProbabilityMeasure π)
    (hinv : (approxKernel A hlam.le hmu.le).Invariant π) :
    π = stationaryApproxMeasure A hlam hmu hlt :=
  (Classical.choose_spec (existsUnique_stationary_approxKernel A hlam hmu hlt)).2
    π ⟨hprob, hinv⟩

/-- `IsProbabilityMeasure` instance for the unique stationary law `stationaryApproxMeasure`. -/
instance instIsProbabilityMeasureStationaryApproxMeasure (A : ℕ) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu) :
    IsProbabilityMeasure (stationaryApproxMeasure A hlam hmu hlt) :=
  (stationaryApproxMeasure_spec A hlam hmu hlt).1

end IrreducibilityAndStability

end Papers.arxiv_2504_19889

end
