module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Becker, Fabian Frank, "On Minimal
   Achievable Quotas in Multiwinner Voting", arXiv:2510.19620, https://arxiv.org/abs/2510.19620.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19620.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Worst-Case Analysis of Existing Multiwinner Voting Rules

This module formalizes Section 4.2 and Appendix A of Becker and Frank (`arXiv:2510.19620`):
- Formal definitions of the six approval-based multiwinner voting rules from Appendix A
  (`arxiv_v2.tex:1334-1424`): Chamberlin–Courant (`IsCCOutcome`), sequential Chamberlin–Courant
  (`IsSeqCCOutcome`), Proportional Approval Voting (`IsPAVOutcome`), sequential Phragmén
  (`IsSeqPhragmenOutcome`), `α`-Method of Equal Shares (`IsAlphaMESOutcome`), and
  `α`-Greedy Justified Candidate Rule (`IsAlphaGJCROutcome`).
- Example 4.11 (`example1`, `arxiv_v2.tex:459-464`) and Theorem 4.12
  (`theorem:voting_rules_loose`, `arxiv_v2.tex:546-548`): all six rules can produce a committee
  whose additive gap to `α_JR^*(I)` equals `k^2 / (k + 1)^2`.
- Example A.1 (`example1Appendix`, `arxiv_v2.tex:1534-1539`): compiling disproof of the literal
  `mod (k + 1)` support-size claim (`example1Appendix_literal_card_eq`) together with the
  tie-breaking-free repaired `mod (k + 2)` family achieving additive gap `k^2 / ((k + 1)(k + 2))`.
-/

public section

namespace Papers.arxiv_2510_19620

open PaperLib.ApprovalVoting
open scoped BigOperators

private theorem card_filter_fin_lt {n m : ℕ} (h : m ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ i.val < m)).card = m := by
  have hEq : Finset.univ.filter (fun i : Fin n ↦ i.val < m) =
      Finset.univ.image (Fin.castLE h) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff,
      Fin.val_castLE]
    exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hEq, Finset.card_image_of_injective _ (Fin.castLE_injective h), Finset.card_univ,
    Fintype.card_fin]

/-! ### Formal Definitions of Voting Rules (Appendix A, `arxiv_v2.tex:1334-1424`) -/

section VotingRulesDefs

variable {V C : Type*} [Fintype V] [Fintype C]

/-- Prefix committee `{seq i | i < t}` selected before round `t` of a sequential rule. -/
def prefixCommittee {k : ℕ} (seq : Fin k → C) (t : Fin k) [DecidableEq C] : Finset C :=
  (Finset.univ.filter (fun i : Fin k ↦ i.val < t.val)).image seq

/-- Chamberlin–Courant score `CC(W) = |{v ∈ V | A_v ∩ W ≠ ∅}|` (`arxiv_v2.tex:1339-1341`). -/
def ccScore [DecidableEq C] (E : ApprovalElection V C) (W : Finset C) : ℕ :=
  (Finset.univ.filter (fun v ↦ (E.approvals v ∩ W).Nonempty)).card

/-- `W` is a Chamberlin–Courant (CC) winning committee (`arxiv_v2.tex:1337-1341`). -/
def IsCCOutcome [DecidableEq C] (E : ApprovalElection V C) (W : Finset C) : Prop :=
  W.card = E.size ∧ ∀ W' : Finset C, W'.card = E.size → ccScore E W' ≤ ccScore E W

/-- Number of newly covered voters when adding candidate `c` to partial committee `W`. -/
def ccMarginalGain [DecidableEq C] (E : ApprovalElection V C) (W : Finset C) (c : C) : ℕ :=
  (Finset.univ.filter (fun v ↦ E.approvals v ∩ W = ∅ ∧ c ∈ E.approvals v)).card

/-- `W` is a sequential Chamberlin–Courant (seq-CC) winning committee (`arxiv_v2.tex:1342`). -/
def IsSeqCCOutcome [DecidableEq C] (E : ApprovalElection V C) (W : Finset C) : Prop :=
  ∃ seq : Fin E.size → C,
    Function.Injective seq ∧
    W = Finset.univ.image seq ∧
    ∀ t : Fin E.size, ∀ c : C, c ∉ prefixCommittee seq t →
      ccMarginalGain E (prefixCommittee seq t) c ≤
        ccMarginalGain E (prefixCommittee seq t) (seq t)

/-- `t`-th harmonic number `H(t) = ∑_{j=1}^t 1/j` with `H(0) = 0` (`arxiv_v2.tex:1349`). -/
noncomputable def harmonic : ℕ → ℝ
  | 0 => 0
  | t + 1 => harmonic t + 1 / ((t + 1 : ℕ) : ℝ)

theorem harmonic_zero : harmonic 0 = 0 := by simp [harmonic]

theorem harmonic_one : harmonic 1 = 1 := by simp [harmonic]

theorem harmonic_le_nat (t : ℕ) : harmonic t ≤ (t : ℝ) := by
  induction t with
  | zero => simp [harmonic]
  | succ t ih =>
    rw [harmonic, Nat.cast_add, Nat.cast_one]
    have hle : (1 : ℝ) / ((t + 1 : ℕ) : ℝ) ≤ 1 := by
      have hpos : (1 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos t
      exact div_le_one_of_le₀ hpos (by positivity)
    push_cast at hle
    linarith

/-- Proportional Approval Voting score `PAV(W) = ∑_{v ∈ V} H(|A_v ∩ W|)`
(`arxiv_v2.tex:1346-1349`). -/
noncomputable def pavScore [DecidableEq C] (E : ApprovalElection V C) (W : Finset C) : ℝ :=
  ∑ v : V, harmonic (E.approvals v ∩ W).card

/-- `W` is a Proportional Approval Voting (PAV) winning committee (`arxiv_v2.tex:1344-1349`). -/
def IsPAVOutcome [DecidableEq C] (E : ApprovalElection V C) (W : Finset C) : Prop :=
  W.card = E.size ∧ ∀ W' : Finset C, W'.card = E.size → pavScore E W' ≤ pavScore E W

/-- Valid load-minimizing step of sequential Phragmén (`arxiv_v2.tex:1352-1363`):
candidate `c ∉ prevW` and new voter loads `newLoad` redistribute unit load `1` across `N_c`
without decreasing loads, minimizing the new maximum load `max_v newLoad v`. -/
def IsSeqPhragmenStep (E : ApprovalElection V C) (prevW : Finset C)
    (prevLoad : V → ℝ) (c : C) (newLoad : V → ℝ) : Prop :=
  c ∉ prevW ∧
  (∀ v : V, prevLoad v ≤ newLoad v) ∧
  (∀ v : V, c ∉ E.approvals v → newLoad v = prevLoad v) ∧
  (∑ v : V, (newLoad v - prevLoad v) = 1) ∧
  ∃ M : ℝ, (∀ v : V, newLoad v ≤ M) ∧
    ∀ (c' : C) (altLoad : V → ℝ),
      c' ∉ prevW →
      (∀ v : V, prevLoad v ≤ altLoad v) →
      (∀ v : V, c' ∉ E.approvals v → altLoad v = prevLoad v) →
      (∑ v : V, (altLoad v - prevLoad v) = 1) →
      ∃ v : V, M ≤ altLoad v

/-- `W` is a sequential Phragmén winning committee (`arxiv_v2.tex:1352-1363`). -/
def IsSeqPhragmenOutcome [DecidableEq C] (E : ApprovalElection V C) (W : Finset C) : Prop :=
  ∃ (seq : Fin E.size → C) (loads : Fin (E.size + 1) → V → ℝ),
    Function.Injective seq ∧
    W = Finset.univ.image seq ∧
    loads 0 = (fun _ ↦ 0) ∧
    ∀ t : Fin E.size,
      IsSeqPhragmenStep E (prefixCommittee seq t) (loads t.castSucc) (seq t) (loads t.succ)

/-- One round of `MES(b)` (Algorithm 1, `alg:mes`, `arxiv_v2.tex:1371-1391`):
candidate `c ∉ prevW` is affordable (`∑_{v ∈ N_c} budget v ≥ 1`), achieves the minimum price
`q ≥ 0` with `∑_{v ∈ N_c} min (budget v) q ≥ 1` among all affordable candidates, and deducts
`min (budget v) q` from each supporter. -/
def IsMESStep [DecidableEq C] (E : ApprovalElection V C) (prevW : Finset C)
    (budget : V → ℝ) (c : C) (budget' : V → ℝ) : Prop :=
  ∃ q : ℝ, 0 ≤ q ∧
    c ∉ prevW ∧
    1 ≤ ∑ v ∈ E.supporters c, budget v ∧
    1 ≤ ∑ v ∈ E.supporters c, min (budget v) q ∧
    (∀ q' : ℝ, 0 ≤ q' → 1 ≤ ∑ v ∈ E.supporters c, min (budget v) q' → q ≤ q') ∧
    (∀ c' : C, c' ∉ prevW → 1 ≤ ∑ v ∈ E.supporters c', budget v →
      ∀ q' : ℝ, 0 ≤ q' → q' < q → ∑ v ∈ E.supporters c', min (budget v) q' < 1) ∧
    budget' = fun v ↦
      if c ∈ E.approvals v then budget v - min (budget v) q else budget v

/-- `MES(b)` buys at least `k` candidates, stopping at `W` after `k` steps
(`arxiv_v2.tex:1393-1394`). -/
def CanMESBuyK [DecidableEq C] (E : ApprovalElection V C) (b : ℝ) (W : Finset C) : Prop :=
  ∃ (seq : Fin E.size → C) (budgets : Fin (E.size + 1) → V → ℝ),
    Function.Injective seq ∧
    W = Finset.univ.image seq ∧
    budgets 0 = (fun _ ↦ b) ∧
    ∀ t : Fin E.size,
      IsMESStep E (prefixCommittee seq t) (budgets t.castSucc) (seq t) (budgets t.succ)

/-- `W` is an `α`-MES winning committee (`arxiv_v2.tex:1393-1394`): `b` is the minimum
nonnegative voter budget allowing `MES(b)` to purchase at least `k` candidates. -/
def IsAlphaMESOutcome [DecidableEq C] (E : ApprovalElection V C) (W : Finset C) : Prop :=
  ∃ b : ℝ, 0 ≤ b ∧ CanMESBuyK E b W ∧
    ∀ b' : ℝ, 0 ≤ b' → b' < b → ∀ W' : Finset C, ¬ CanMESBuyK E b' W'

/-- One step of `GJCR(α)` (Algorithm 2, `alg:gjcr_w_prices`, `arxiv_v2.tex:1403-1422`):
at the largest level `ℓ ∈ [k]` admitting a candidate `c ∉ prevW` with
`|N(c)| ≥ α · ℓ · (n / k)`, add a candidate `c` maximizing `|N(c)|`. -/
def IsGJCRStep [DecidableEq C] (E : ApprovalElection V C) (α : ℝ) (prevW : Finset C)
    (ℓ : ℕ) (c : C) : Prop :=
  c ∉ prevW ∧
  1 ≤ ℓ ∧ ℓ ≤ E.size ∧
  α * (ℓ : ℝ) * ((Fintype.card V : ℝ) / (E.size : ℝ)) ≤
    ((E.activeSupporters prevW ℓ c).card : ℝ) ∧
  (∀ ℓ' : ℕ, ℓ < ℓ' → ℓ' ≤ E.size → ∀ c' : C, c' ∉ prevW →
    ((E.activeSupporters prevW ℓ' c').card : ℝ) <
      α * (ℓ' : ℝ) * ((Fintype.card V : ℝ) / (E.size : ℝ))) ∧
  (∀ c' : C, c' ∉ prevW →
    (E.activeSupporters prevW ℓ c').card ≤ (E.activeSupporters prevW ℓ c).card)

/-- `GJCR(α)` selects at least `k` candidates, stopping at `W` after `k` steps. -/
def CanGJCRBuyK [DecidableEq C] (E : ApprovalElection V C) (α : ℝ) (W : Finset C) : Prop :=
  ∃ (seq : Fin E.size → C) (ℓs : Fin E.size → ℕ),
    Function.Injective seq ∧
    W = Finset.univ.image seq ∧
    ∀ t : Fin E.size, IsGJCRStep E α (prefixCommittee seq t) (ℓs t) (seq t)

/-- `W` is an `α`-GJCR winning committee (`arxiv_v2.tex:1419-1422`): `α` is the largest quota
factor (minimal relaxation from Hare/Droop) at which `GJCR(α)` selects at least `k` candidates. -/
def IsAlphaGJCROutcome [DecidableEq C] (E : ApprovalElection V C) (W : Finset C) : Prop :=
  ∃ α : ℝ, 0 < α ∧ CanGJCRBuyK E α W ∧
    ∀ α' : ℝ, α < α' → ∀ W' : Finset C, ¬ CanGJCRBuyK E α' W'

end VotingRulesDefs

/-! ### Example 4.11 and Theorem 4.12 (`arxiv_v2.tex:459-564`) -/

section Example1AndTheorem

/-- Candidate set `C = B ∪ D` of Example 4.11 (`example1`, `arxiv_v2.tex:459-464`),
with `B = {b_0, ..., b_k}` and `D = {d_0, ..., d_{k-1}}`. -/
abbrev Example1Cand (k : ℕ) := Fin (k + 1) ⊕ Fin k

/-- Election instance of Example 4.11 (`example1`, `arxiv_v2.tex:459-464`):
`(k + 1)^2` voters arranged in a `(k + 1) × (k + 1)` grid, where `b_i` is approved by row `i`
and `d_j` is approved by column `j` (for `j < k`). -/
def example1Election (k : ℕ) (hk : 0 < k) :
    ApprovalElection (Fin ((k + 1) * (k + 1))) (Example1Cand k) where
  approvals v :=
    let b : Example1Cand k := Sum.inl ⟨v.val / (k + 1), Nat.div_lt_of_lt_mul v.isLt⟩
    if h : v.val % (k + 1) < k then {b, Sum.inr ⟨v.val % (k + 1), h⟩} else {b}
  size := k
  voters_nonempty := ⟨⟨0, by positivity⟩⟩
  size_pos := hk
  size_le := by simp only [Example1Cand, Fintype.card_sum, Fintype.card_fin]; omega

/-- The suboptimal committee `W_B = {b_0, ..., b_{k-1}}` selected by all six rules on Example 1. -/
def example1WB (k : ℕ) : Finset (Example1Cand k) :=
  (Finset.univ.filter (fun i : Fin (k + 1) ↦ i.val < k)).image Sum.inl

/-- The optimal committee `W_D = {d_0, ..., d_{k-1}}` achieving `α_JR^*` on Example 1. -/
def example1WD (k : ℕ) : Finset (Example1Cand k) :=
  Finset.univ.image Sum.inr

private theorem example1_mem_approvals_iff (k : ℕ) (hk : 0 < k)
    (v : Fin ((k + 1) * (k + 1))) :
    (∀ i : Fin (k + 1), Sum.inl i ∈ (example1Election k hk).approvals v ↔
      v.val / (k + 1) = i.val) ∧
    (∀ j : Fin k, Sum.inr j ∈ (example1Election k hk).approvals v ↔
      v.val % (k + 1) = j.val) := by
  constructor
  · intro i
    dsimp only [example1Election]
    split_ifs <;> simp [Fin.ext_iff, eq_comm]
  · intro j
    dsimp only [example1Election]
    split_ifs with h
    · simp [Fin.ext_iff, eq_comm]
    · simp only [Finset.mem_singleton, reduceCtorEq, false_iff]
      intro hEq
      exact h (hEq ▸ j.isLt)

private theorem example1_supporters_card (k : ℕ) (hk : 0 < k) (c : Example1Cand k) :
    ((example1Election k hk).supporters c).card = k + 1 := by
  let e : Fin (k + 1) × Fin (k + 1) ≃ Fin ((k + 1) * (k + 1)) := finProdFinEquiv
  have hbij : ((example1Election k hk).supporters c).card =
      (Finset.univ.filter (fun p : Fin (k + 1) × Fin (k + 1) ↦
        c ∈ (example1Election k hk).approvals (e p))).card := by
    refine Finset.card_bij (fun v _ ↦ e.symm v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, e.apply_symm_apply]
      exact (ApprovalElection.mem_supporters_iff _).mp hv
    · intro v₁ _ v₂ _ h
      exact e.symm.injective h
    · intro p hp
      refine ⟨e p, ?_, e.symm_apply_apply p⟩
      rw [ApprovalElection.mem_supporters_iff]
      exact (Finset.mem_filter.mp hp).2
  rw [hbij]
  have hdiv : ∀ p : Fin (k + 1) × Fin (k + 1),
      (e p).val / (k + 1) = p.1.val ∧ (e p).val % (k + 1) = p.2.val := by
    intro p
    have hval : (e p).val = p.1.val * (k + 1) + p.2.val := by
      simp [e, finProdFinEquiv]; ring
    rw [hval]
    constructor
    · rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos k), Nat.div_eq_of_lt p.2.isLt, add_zero]
    · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  cases c with
  | inl i =>
    have hfilt : Finset.univ.filter (fun p : Fin (k + 1) × Fin (k + 1) ↦
        Sum.inl i ∈ (example1Election k hk).approvals (e p)) =
        Finset.univ.filter (fun p : Fin (k + 1) × Fin (k + 1) ↦ p.1 = i) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        (example1_mem_approvals_iff k hk (e p)).1, (hdiv p).1, Fin.ext_iff]
    rw [hfilt]
    have hprod : Finset.univ.filter (fun p : Fin (k + 1) × Fin (k + 1) ↦ p.1 = i) =
        {i} ×ˢ (Finset.univ : Finset (Fin (k + 1))) := by
      ext ⟨a, b⟩; simp [eq_comm]
    rw [hprod, Finset.card_product, Finset.card_singleton, Finset.card_univ, Fintype.card_fin,
      one_mul]
  | inr j =>
    have hfilt : Finset.univ.filter (fun p : Fin (k + 1) × Fin (k + 1) ↦
        Sum.inr j ∈ (example1Election k hk).approvals (e p)) =
        Finset.univ.filter (fun p : Fin (k + 1) × Fin (k + 1) ↦ p.2.val = j.val) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        (example1_mem_approvals_iff k hk (e p)).2, (hdiv p).2]
    rw [hfilt]
    have hprod : Finset.univ.filter (fun p : Fin (k + 1) × Fin (k + 1) ↦ p.2.val = j.val) =
        (Finset.univ : Finset (Fin (k + 1))) ×ˢ {⟨j.val, Nat.lt_succ_of_lt j.isLt⟩} := by
      ext ⟨a, b⟩; simp [Fin.ext_iff, eq_comm]
    rw [hprod, Finset.card_product, Finset.card_singleton, Finset.card_univ, Fintype.card_fin,
      mul_one]

private theorem example1WB_card (k : ℕ) : (example1WB k).card = k := by
  unfold example1WB
  rw [Finset.card_image_of_injective _ Sum.inl_injective]
  exact card_filter_fin_lt (Nat.le_succ k)

private theorem example1WD_card (k : ℕ) : (example1WD k).card = k := by
  unfold example1WD
  rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]

private theorem example1_alphaValueJR_WB (k : ℕ) (hk : 0 < k) :
    (example1Election k hk).alphaValueJR (example1WB k) = (k : ℝ) / ((k : ℝ) + 1) := by
  rw [ApprovalElection.alphaValueJR_eq_alphaValueJRRat]
  have hmax : (example1Election k hk).maxUncoveredJR (example1WB k) = k + 1 := by
    apply le_antisymm
    · rw [ApprovalElection.maxUncoveredJR_le_iff]
      intro c _
      have hsub : Finset.univ.filter (fun v ↦
          (example1Election k hk).approvals v ∩ example1WB k = ∅ ∧
            c ∈ (example1Election k hk).approvals v) ⊆
          (example1Election k hk).supporters c := by
        intro v hv
        rw [ApprovalElection.mem_supporters_iff]
        exact (Finset.mem_filter.mp hv).2.2
      exact (Finset.card_le_card hsub).trans_eq (example1_supporters_card k hk c)
    · have hnotin : (Sum.inl ⟨k, Nat.lt_succ_self k⟩ : Example1Cand k) ∉ example1WB k := by
        simp [example1WB]
      have hle := (example1Election k hk).le_maxUncoveredJR_of_notMem hnotin
      have heq : Finset.univ.filter (fun v ↦
          (example1Election k hk).approvals v ∩ example1WB k = ∅ ∧
            (Sum.inl ⟨k, Nat.lt_succ_self k⟩ : Example1Cand k) ∈
              (example1Election k hk).approvals v) =
          (example1Election k hk).supporters (Sum.inl ⟨k, Nat.lt_succ_self k⟩) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          ApprovalElection.mem_supporters_iff, and_iff_right_iff_imp]
        intro hmem
        rw [Finset.eq_empty_iff_forall_notMem]
        intro c hc
        rcases Finset.mem_inter.mp hc with ⟨hcA, hcW⟩
        rcases Finset.mem_image.mp hcW with ⟨i, hi, rfl⟩
        have hlt : i.val < k := (Finset.mem_filter.mp hi).2
        have h1 : v.val / (k + 1) = k :=
          ((example1_mem_approvals_iff k hk v).1 ⟨k, Nat.lt_succ_self k⟩).mp hmem
        have h2 : v.val / (k + 1) = i.val :=
          ((example1_mem_approvals_iff k hk v).1 i).mp hcA
        omega
      rw [heq, example1_supporters_card k hk] at hle
      exact hle
  rw [ApprovalElection.alphaValueJRRat_eq, hmax]
  simp only [example1Election, Fintype.card_fin]
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [hk1]

private theorem example1_optAlphaJR (k : ℕ) (hk : 0 < k) :
    (example1Election k hk).optAlphaJR = (k : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 1)) := by
  have hWD : (example1Election k hk).alphaValueJR (example1WD k) =
      (k : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 1)) := by
    rw [ApprovalElection.alphaValueJR_eq_alphaValueJRRat]
    have hmax : (example1Election k hk).maxUncoveredJR (example1WD k) = 1 := by
      apply le_antisymm
      · rw [ApprovalElection.maxUncoveredJR_le_iff]
        intro c hcnot
        cases c with
        | inr j =>
          exfalso; exact hcnot (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        | inl i =>
          have hsub : Finset.univ.filter (fun v ↦
              (example1Election k hk).approvals v ∩ example1WD k = ∅ ∧
                (Sum.inl i : Example1Cand k) ∈ (example1Election k hk).approvals v) ⊆
              {⟨i.val * (k + 1) + k, by
                have := i.isLt; nlinarith⟩} := by
            intro v hv
            rcases (Finset.mem_filter.mp hv).2 with ⟨hemp, hmem⟩
            have hdiv : v.val / (k + 1) = i.val :=
              ((example1_mem_approvals_iff k hk v).1 i).mp hmem
            have hmod : v.val % (k + 1) = k := by
              have hlt : v.val % (k + 1) < k + 1 := Nat.mod_lt _ (Nat.succ_pos k)
              by_contra hne
              have hlt' : v.val % (k + 1) < k := by omega
              let j : Fin k := ⟨v.val % (k + 1), hlt'⟩
              have hj : (Sum.inr j : Example1Cand k) ∈
                  (example1Election k hk).approvals v ∩ example1WD k := by
                refine Finset.mem_inter.mpr ⟨?_, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
                exact ((example1_mem_approvals_iff k hk v).2 j).mpr rfl
              rw [hemp] at hj
              exact Finset.notMem_empty _ hj
            rw [Finset.mem_singleton]
            apply Fin.ext
            have hdecomp := Nat.div_add_mod v.val (k + 1)
            rw [Nat.mul_comm, hdiv, hmod] at hdecomp
            exact hdecomp.symm
          exact (Finset.card_le_card hsub).trans (by simp)
      · let v₀ : Fin ((k + 1) * (k + 1)) := ⟨k, by nlinarith⟩
        have hnotin : (Sum.inl ⟨0, Nat.succ_pos k⟩ : Example1Cand k) ∉ example1WD k := by
          simp [example1WD]
        have hle := (example1Election k hk).le_maxUncoveredJR_of_notMem hnotin
        refine le_trans ?_ hle
        refine Finset.card_pos.mpr ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
        · rw [Finset.eq_empty_iff_forall_notMem]
          intro c hc
          rcases Finset.mem_inter.mp hc with ⟨hcA, hcW⟩
          rcases Finset.mem_image.mp hcW with ⟨j, _, rfl⟩
          have hmod : v₀.val % (k + 1) = j.val :=
            ((example1_mem_approvals_iff k hk v₀).2 j).mp hcA
          have : k % (k + 1) = k := Nat.mod_eq_of_lt (Nat.lt_succ_self k)
          have := j.isLt
          dsimp only [v₀] at hmod
          omega
        · rw [(example1_mem_approvals_iff k hk v₀).1]
          exact Nat.div_eq_of_lt (Nat.lt_succ_self k)
    rw [ApprovalElection.alphaValueJRRat_eq, hmax]
    simp only [example1Election, Fintype.card_fin]
    push_cast; ring
  apply le_antisymm
  · exact hWD ▸ (example1Election k hk).optAlphaJR_le (example1WD_card k)
  · obtain ⟨W, hWcard, hWeq⟩ := (example1Election k hk).exists_committee_alphaValueJR_eq_optAlphaJR
    rw [← hWeq, ApprovalElection.alphaValueJR_eq_alphaValueJRRat]
    have hpos : 1 ≤ (example1Election k hk).maxUncoveredJR W := by
      -- Total voters covered by `W` is at most `k * (k + 1) < (k + 1)^2`, so some voter `v` is
      -- uncovered and approves her row `b_i ∉ W`.
      have hcov_le : (Finset.univ.filter (fun v ↦
          ((example1Election k hk).approvals v ∩ W).Nonempty)).card ≤ k * (k + 1) := by
        have hsub : Finset.univ.filter (fun v ↦
            ((example1Election k hk).approvals v ∩ W).Nonempty) ⊆
            W.biUnion (fun c ↦ (example1Election k hk).supporters c) := by
          intro v hv
          obtain ⟨c, hc⟩ := (Finset.mem_filter.mp hv).2
          rcases Finset.mem_inter.mp hc with ⟨hcA, hcW⟩
          exact Finset.mem_biUnion.mpr ⟨c, hcW, (ApprovalElection.mem_supporters_iff _).mpr hcA⟩
        calc (Finset.univ.filter (fun v ↦
              ((example1Election k hk).approvals v ∩ W).Nonempty)).card
            ≤ (W.biUnion (fun c ↦ (example1Election k hk).supporters c)).card :=
              Finset.card_le_card hsub
          _ ≤ ∑ c ∈ W, ((example1Election k hk).supporters c).card := Finset.card_biUnion_le
          _ = ∑ _c ∈ W, (k + 1) :=
              Finset.sum_congr rfl fun c _ ↦ example1_supporters_card k hk c
          _ = W.card * (k + 1) := by simp
          _ = k * (k + 1) := by rw [hWcard]; rfl
      have hex_uncov : ∃ v : Fin ((k + 1) * (k + 1)),
          (example1Election k hk).approvals v ∩ W = ∅ := by
        by_contra hall
        push Not at hall
        have hEq : Finset.univ.filter (fun v ↦
            ((example1Election k hk).approvals v ∩ W).Nonempty) = Finset.univ := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact hall v
        rw [hEq, Finset.card_univ, Fintype.card_fin] at hcov_le
        nlinarith
      obtain ⟨v, hv⟩ := hex_uncov
      let i : Fin (k + 1) := ⟨v.val / (k + 1), Nat.div_lt_of_lt_mul v.isLt⟩
      have hbi : (Sum.inl i : Example1Cand k) ∈ (example1Election k hk).approvals v :=
        ((example1_mem_approvals_iff k hk v).1 i).mpr rfl
      have hnotin : (Sum.inl i : Example1Cand k) ∉ W := by
        intro hmem
        have : (Sum.inl i : Example1Cand k) ∈ (example1Election k hk).approvals v ∩ W :=
          Finset.mem_inter.mpr ⟨hbi, hmem⟩
        rw [hv] at this
        exact Finset.notMem_empty _ this
      have hle := (example1Election k hk).le_maxUncoveredJR_of_notMem hnotin
      refine le_trans ?_ hle
      exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hbi⟩⟩
    have hpos_real : (1 : ℝ) ≤ ((example1Election k hk).maxUncoveredJR W : ℝ) := by
      exact_mod_cast hpos
    rw [ApprovalElection.alphaValueJRRat_eq]
    have hEsize : (example1Election k hk).size = k := rfl
    rw [hEsize, Fintype.card_fin]
    push_cast
    have hfac : (0 : ℝ) ≤ (k : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 1)) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hpos_real hfac
    linarith

private theorem example1WB_rules (k : ℕ) (hk : 0 < k) :
    let E := example1Election k hk
    let W := example1WB k
    IsCCOutcome E W ∧
    IsSeqCCOutcome E W ∧
    IsPAVOutcome E W ∧
    IsSeqPhragmenOutcome E W ∧
    IsAlphaMESOutcome E W ∧
    IsAlphaGJCROutcome E W := by
  intro E W
  -- Useful sequence `seq i = Sum.inl ⟨i, ...⟩` enumerating `W`.
  have hEsize : E.size = k := rfl
  let seq : Fin E.size → Example1Cand k := fun i ↦ Sum.inl ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
  have hseq_inj : Function.Injective seq := by
    intro i j h
    have h' := Sum.inl.inj h
    exact Fin.ext (by simpa using congrArg Fin.val h')
  have hW_eq : W = Finset.univ.image seq := by
    ext c
    simp only [W, example1WB, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, seq]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i.val, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, i.isLt, rfl⟩
  have hdisj : ∀ (i j : Fin (k + 1)), i ≠ j →
      Disjoint (E.supporters (Sum.inl i)) (E.supporters (Sum.inl j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have h1 := ((example1_mem_approvals_iff k hk v).1 i).mp
      ((ApprovalElection.mem_supporters_iff _).mp hv1)
    have h2 := ((example1_mem_approvals_iff k hk v).1 j).mp
      ((ApprovalElection.mem_supporters_iff _).mp hv2)
    exact hij (Fin.ext (h1.symm.trans h2))
  -- Any voter approves at most 1 candidate in `W`.
  have hcard_inter_WB : ∀ v, (E.approvals v ∩ W).card =
      if v.val / (k + 1) < k then 1 else 0 := by
    intro v
    by_cases hv : v.val / (k + 1) < k
    · have hinter : E.approvals v ∩ W = {Sum.inl ⟨v.val / (k + 1), Nat.lt_succ_of_lt hv⟩} := by
        ext c
        simp only [Finset.mem_inter, Finset.mem_singleton]
        constructor
        · rintro ⟨hcA, hcW⟩
          rcases Finset.mem_image.mp hcW with ⟨i, _, rfl⟩
          have hi := ((example1_mem_approvals_iff k hk v).1 i).mp hcA
          exact congrArg Sum.inl (Fin.ext hi.symm)
        · rintro rfl
          refine ⟨((example1_mem_approvals_iff k hk v).1 _).mpr rfl, ?_⟩
          exact Finset.mem_image.mpr ⟨⟨v.val / (k + 1), Nat.lt_succ_of_lt hv⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
      rw [hinter, Finset.card_singleton, ite_eq_left hv]
    · have hinter : E.approvals v ∩ W = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro c hc
        rcases Finset.mem_inter.mp hc with ⟨hcA, hcW⟩
        rcases Finset.mem_image.mp hcW with ⟨i, hi, rfl⟩
        have h1 := ((example1_mem_approvals_iff k hk v).1 i).mp hcA
        have h2 : i.val < k := (Finset.mem_filter.mp hi).2
        omega
      rw [hinter, Finset.card_empty, ite_eq_right hv]
  have hcc_WB : ccScore E W = k * (k + 1) := by
    unfold ccScore
    have hfilt : Finset.univ.filter (fun v ↦ (E.approvals v ∩ W).Nonempty) =
        W.biUnion (fun c ↦ E.supporters c) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        ApprovalElection.mem_supporters_iff, Finset.Nonempty, Finset.mem_inter]
      exact ⟨fun ⟨c, h1, h2⟩ ↦ ⟨c, h2, h1⟩, fun ⟨c, h1, h2⟩ ↦ ⟨c, h2, h1⟩⟩
    rw [hfilt, Finset.card_biUnion]
    · calc ∑ c ∈ W, (E.supporters c).card = ∑ _c ∈ W, (k + 1) :=
            Finset.sum_congr rfl fun c _ ↦ example1_supporters_card k hk c
        _ = W.card * (k + 1) := by simp
        _ = k * (k + 1) := by rw [example1WB_card]
    · intro c₁ hc₁ c₂ hc₂ hne
      rcases Finset.mem_image.mp hc₁ with ⟨i₁, _, rfl⟩
      rcases Finset.mem_image.mp hc₂ with ⟨i₂, _, rfl⟩
      exact hdisj i₁ i₂ (fun h ↦ hne (congrArg Sum.inl h))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) CC
    refine ⟨example1WB_card k, fun W' hW' ↦ ?_⟩
    rw [hcc_WB]
    have hsub : Finset.univ.filter (fun v ↦ (E.approvals v ∩ W').Nonempty) ⊆
        W'.biUnion (fun c ↦ E.supporters c) := by
      intro v hv
      obtain ⟨c, hc⟩ := (Finset.mem_filter.mp hv).2
      rcases Finset.mem_inter.mp hc with ⟨hcA, hcW⟩
      exact Finset.mem_biUnion.mpr ⟨c, hcW, (ApprovalElection.mem_supporters_iff _).mpr hcA⟩
    calc ccScore E W'
        ≤ (W'.biUnion (fun c ↦ E.supporters c)).card := Finset.card_le_card hsub
      _ ≤ ∑ c ∈ W', (E.supporters c).card := Finset.card_biUnion_le
      _ = ∑ _c ∈ W', (k + 1) := Finset.sum_congr rfl fun c _ ↦ example1_supporters_card k hk c
      _ = W'.card * (k + 1) := by simp
      _ = k * (k + 1) := by rw [hW', hEsize]
  · -- (2) seq-CC
    refine ⟨seq, hseq_inj, hW_eq, fun t c _ ↦ ?_⟩
    have hgain_le : ccMarginalGain E (prefixCommittee seq t) c ≤ k + 1 := by
      have hsub : Finset.univ.filter (fun v ↦
          E.approvals v ∩ prefixCommittee seq t = ∅ ∧ c ∈ E.approvals v) ⊆ E.supporters c := by
        intro v hv
        exact (ApprovalElection.mem_supporters_iff _).mpr (Finset.mem_filter.mp hv).2.2
      exact (Finset.card_le_card hsub).trans_eq (example1_supporters_card k hk c)
    have hgain_eq : ccMarginalGain E (prefixCommittee seq t) (seq t) = k + 1 := by
      have hEq : Finset.univ.filter (fun v ↦
          E.approvals v ∩ prefixCommittee seq t = ∅ ∧ seq t ∈ E.approvals v) =
          E.supporters (seq t) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          ApprovalElection.mem_supporters_iff, and_iff_right_iff_imp]
        intro hmem
        rw [Finset.eq_empty_iff_forall_notMem]
        intro c' hc'
        rcases Finset.mem_inter.mp hc' with ⟨hcA, hcP⟩
        rcases Finset.mem_image.mp hcP with ⟨i, hi, rfl⟩
        have hilt : i.val < t.val := (Finset.mem_filter.mp hi).2
        have h1 := ((example1_mem_approvals_iff k hk v).1 ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩).mp hmem
        have h2 := ((example1_mem_approvals_iff k hk v).1 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).mp hcA
        dsimp only at h1 h2
        omega
      rw [ccMarginalGain, hEq, example1_supporters_card k hk]
    rw [hgain_eq]
    exact hgain_le
  · -- (3) PAV
    refine ⟨example1WB_card k, fun W' hW' ↦ ?_⟩
    have hpav_WB : pavScore E W = (k * (k + 1) : ℕ) := by
      unfold pavScore
      have h1 : ∀ v, harmonic (E.approvals v ∩ W).card =
          if v.val / (k + 1) < k then (1 : ℝ) else 0 := by
        intro v
        rw [hcard_inter_WB v]
        split_ifs <;> simp [harmonic]
      simp_rw [h1]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hEq : Finset.univ.filter (fun v : Fin ((k + 1) * (k + 1)) ↦ v.val / (k + 1) < k) =
          Finset.univ.filter (fun v ↦ (E.approvals v ∩ W).Nonempty) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← Finset.card_pos,
          hcard_inter_WB v]
        split_ifs with h <;> simp [h]
      rw [hEq]
      exact_mod_cast hcc_WB
    have hpav_le : pavScore E W' ≤ (k * (k + 1) : ℕ) := by
      calc pavScore E W' = ∑ v, harmonic (E.approvals v ∩ W').card := rfl
        _ ≤ ∑ v, ((E.approvals v ∩ W').card : ℝ) :=
            Finset.sum_le_sum fun v _ ↦ harmonic_le_nat _
        _ = (∑ v, (E.approvals v ∩ W').card : ℕ) := by push_cast; rfl
        _ = (∑ c ∈ W', (E.supporters c).card : ℕ) := by
            congr 1
            have hswap : ∑ v, (E.approvals v ∩ W').card =
                ∑ v, ∑ c ∈ W', if c ∈ E.approvals v then 1 else 0 := by
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              rw [Finset.sum_ite_mem, Finset.inter_comm]
              simp
            rw [hswap, Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [← Finset.card_filter]
            congr 1
            ext v
            simp [ApprovalElection.mem_supporters_iff]
        _ = (k * (k + 1) : ℕ) := by
            have : ∑ c ∈ W', (E.supporters c).card = k * (k + 1) := by
              calc ∑ c ∈ W', (E.supporters c).card = ∑ _c ∈ W', (k + 1) :=
                    Finset.sum_congr rfl fun c _ ↦ example1_supporters_card k hk c
                _ = W'.card * (k + 1) := by simp
                _ = k * (k + 1) := by rw [hW', hEsize]
            rw [this]
    linarith
  · -- (4) seq-Phragmén
    let loads : Fin (E.size + 1) → Fin ((k + 1) * (k + 1)) → ℝ := fun t v ↦
      if v.val / (k + 1) < t.val then 1 / ((k : ℝ) + 1) else 0
    refine ⟨seq, loads, hseq_inj, hW_eq, ?_, fun t ↦ ?_⟩
    · ext v; simp [loads]
    · have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      refine ⟨?_, ?_, ?_, ?_, 1 / ((k : ℝ) + 1), ?_, ?_⟩
      · intro hmem
        rcases Finset.mem_image.mp hmem with ⟨i, hi, hEq⟩
        have hilt : i.val < t.val := (Finset.mem_filter.mp hi).2
        have hval : i.val = t.val := by simpa using congrArg Fin.val (Sum.inl.inj hEq)
        omega
      · intro v
        dsimp only [loads, Fin.val_castSucc, Fin.val_succ]
        split_ifs with h1 h2
        · exact le_rfl
        · omega
        · positivity
        · exact le_rfl
      · intro v hv
        have hne : v.val / (k + 1) ≠ t.val := by
          intro hEq
          exact hv (((example1_mem_approvals_iff k hk v).1 ⟨t.val,
            Nat.lt_succ_of_lt t.isLt⟩).mpr hEq)
        dsimp only [loads, Fin.val_castSucc, Fin.val_succ]
        have hiff : (v.val / (k + 1) < t.val + 1) ↔ (v.val / (k + 1) < t.val) := by omega
        simp only [hiff]
      · have hdiff : ∀ v, loads t.succ v - loads t.castSucc v =
            if v ∈ E.supporters (seq t) then 1 / ((k : ℝ) + 1) else 0 := by
          intro v
          have hmem_t : seq t ∈ E.approvals v ↔ v.val / (k + 1) = t.val :=
            (example1_mem_approvals_iff k hk v).1 _
          simp only [ApprovalElection.mem_supporters_iff, hmem_t]
          dsimp only [loads, Fin.val_castSucc, Fin.val_succ]
          by_cases hlt : v.val / (k + 1) < t.val
          · have hlt' : v.val / (k + 1) < t.val + 1 := by omega
            have hne : ¬ v.val / (k + 1) = t.val := by omega
            simp [hlt, hlt', hne]
          · by_cases heq : v.val / (k + 1) = t.val
            · simp [heq]
            · have hlt' : ¬ v.val / (k + 1) < t.val + 1 := by omega
              simp [hlt, hlt', heq]
        simp_rw [hdiff]
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
          example1_supporters_card k hk]
        push_cast
        exact mul_one_div_cancel (ne_of_gt hk1pos)
      · intro v
        dsimp only [loads]
        split_ifs <;> [exact le_rfl; positivity]
      · intro c' altLoad _ hge hzero hsum
        -- Since `|N_{c'}| = k + 1`, the sum of `altLoad` over `N_{c'}` is at least `1`, so
        -- some `v ∈ N_{c'}` has `altLoad v ≥ 1 / (k + 1)`.
        by_contra hall
        push Not at hall
        have hsum_le : ∑ v ∈ E.supporters c', (altLoad v - loads t.castSucc v) < 1 := by
          have hlt_each : ∀ v ∈ E.supporters c',
              altLoad v - loads t.castSucc v < 1 / ((k : ℝ) + 1) := by
            intro v _
            have hnonneg : 0 ≤ loads t.castSucc v := by
              dsimp only [loads]; split_ifs <;> positivity
            linarith [hall v]
          have hsum_lt : ∑ v ∈ E.supporters c', (altLoad v - loads t.castSucc v) <
              ∑ _v ∈ E.supporters c', (1 / ((k : ℝ) + 1)) :=
            Finset.sum_lt_sum_of_nonempty
              (Finset.card_pos.mp (by rw [example1_supporters_card k hk]; omega)) hlt_each
          have hconst : ∑ _v ∈ E.supporters c', (1 / ((k : ℝ) + 1)) = 1 := by
            rw [Finset.sum_const, nsmul_eq_mul, example1_supporters_card k hk]
            push_cast
            exact mul_one_div_cancel (ne_of_gt hk1pos)
          linarith
        have hsum_eq : ∑ v ∈ E.supporters c', (altLoad v - loads t.castSucc v) =
            ∑ v : Fin ((k + 1) * (k + 1)), (altLoad v - loads t.castSucc v) := by
          apply Finset.sum_subset (Finset.subset_univ _)
          intro v _ hv
          rw [ApprovalElection.mem_supporters_iff] at hv
          rw [hzero v hv, sub_self]
        linarith
  · -- (5) `α`-MES
    have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    let b₀ : ℝ := 1 / ((k : ℝ) + 1)
    refine ⟨b₀, by positivity, ?_, ?_⟩
    · -- `CanMESBuyK E b₀ W`
      let budgets : Fin (E.size + 1) → Fin ((k + 1) * (k + 1)) → ℝ := fun t v ↦
        if v.val / (k + 1) < t.val then 0 else b₀
      refine ⟨seq, budgets, hseq_inj, hW_eq, ?_, fun t ↦ ?_⟩
      · ext v; simp [budgets]
      · refine ⟨b₀, by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro hmem
          rcases Finset.mem_image.mp hmem with ⟨i, hi, hEq⟩
          have hilt : i.val < t.val := (Finset.mem_filter.mp hi).2
          have hval : i.val = t.val := by simpa using congrArg Fin.val (Sum.inl.inj hEq)
          omega
        · have hsupp_eq : ∀ v ∈ E.supporters (seq t), budgets t.castSucc v = b₀ := by
            intro v hv
            have hdiv := ((example1_mem_approvals_iff k hk v).1 _).mp
              ((ApprovalElection.mem_supporters_iff _).mp hv)
            dsimp only [budgets, Fin.val_castSucc]
            dsimp only at hdiv
            simp only [show ¬ v.val / (k + 1) < t.val by omega, ↓reduceIte]
          rw [Finset.sum_congr rfl hsupp_eq, Finset.sum_const, nsmul_eq_mul,
            example1_supporters_card k hk]
          push_cast
          exact le_of_eq (mul_one_div_cancel (ne_of_gt hk1pos)).symm
        · have hsupp_eq : ∀ v ∈ E.supporters (seq t), min (budgets t.castSucc v) b₀ = b₀ := by
            intro v hv
            have hdiv := ((example1_mem_approvals_iff k hk v).1 _).mp
              ((ApprovalElection.mem_supporters_iff _).mp hv)
            dsimp only [budgets, Fin.val_castSucc]
            dsimp only at hdiv
            simp only [show ¬ v.val / (k + 1) < t.val by omega, ↓reduceIte, min_self]
          rw [Finset.sum_congr rfl hsupp_eq, Finset.sum_const, nsmul_eq_mul,
            example1_supporters_card k hk]
          push_cast
          exact le_of_eq (mul_one_div_cancel (ne_of_gt hk1pos)).symm
        · intro q' _ hq'
          by_contra hlt
          push Not at hlt
          have hsum_lt : ∑ v ∈ E.supporters (seq t), min (budgets t.castSucc v) q' < 1 := by
            have h1 : ∀ v ∈ E.supporters (seq t), min (budgets t.castSucc v) q' < b₀ :=
              fun v _ ↦ lt_of_le_of_lt (min_le_right _ _) hlt
            have h2 := Finset.sum_lt_sum_of_nonempty
              (Finset.card_pos.mp (by rw [example1_supporters_card k hk]; omega)) h1
            have h3 : ∑ _v ∈ E.supporters (seq t), b₀ = 1 := by
              rw [Finset.sum_const, nsmul_eq_mul, example1_supporters_card k hk]
              push_cast
              exact mul_one_div_cancel (ne_of_gt hk1pos)
            linarith
          linarith
        · intro c' _ _ q' _ hq'
          have h1 : ∀ v ∈ E.supporters c', min (budgets t.castSucc v) q' < b₀ :=
            fun v _ ↦ lt_of_le_of_lt (min_le_right _ _) hq'
          have h2 := Finset.sum_lt_sum_of_nonempty
            (Finset.card_pos.mp (by rw [example1_supporters_card k hk]; omega)) h1
          have h3 : ∑ _v ∈ E.supporters c', b₀ = 1 := by
            rw [Finset.sum_const, nsmul_eq_mul, example1_supporters_card k hk]
            push_cast
            exact mul_one_div_cancel (ne_of_gt hk1pos)
          linarith
        · ext v
          have hmem_t : seq t ∈ E.approvals v ↔ v.val / (k + 1) = t.val :=
            (example1_mem_approvals_iff k hk v).1 _
          simp only [hmem_t]
          dsimp only [budgets, Fin.val_castSucc, Fin.val_succ]
          by_cases hlt : v.val / (k + 1) < t.val
          · have hlt' : v.val / (k + 1) < t.val + 1 := by omega
            have hne : ¬ v.val / (k + 1) = t.val := by omega
            simp [hlt, hlt', hne]
          · by_cases heq : v.val / (k + 1) = t.val
            · simp [heq]
            · have hlt' : ¬ v.val / (k + 1) < t.val + 1 := by omega
              simp [hlt, hlt', heq]
    · -- No smaller `b' < 1 / (k + 1)` allows `MES(b')` to buy any candidate (hence not `k`).
      intro b' _ hb' W' ⟨seq', budgets', _, _, hb0, hsteps⟩
      have hstep0 := hsteps ⟨0, E.size_pos⟩
      rcases hstep0 with ⟨_, _, _, haff, _, _, _, _⟩
      change 1 ≤ ∑ v ∈ E.supporters (seq' ⟨0, E.size_pos⟩), budgets' 0 v at haff
      rw [hb0] at haff
      have hsum : ∑ _v ∈ E.supporters (seq' ⟨0, E.size_pos⟩), b' < 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, example1_supporters_card k hk]
        have hlt := mul_lt_mul_of_pos_left hb' hk1pos
        have h1 : ((k : ℝ) + 1) * b₀ = 1 := mul_one_div_cancel (ne_of_gt hk1pos)
        push_cast; linarith
      linarith
  · -- (6) `α`-GJCR
    let α₀ : ℝ := (k : ℝ) / ((k : ℝ) + 1)
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hquota : α₀ * (1 : ℝ) * ((Fintype.card (Fin ((k + 1) * (k + 1))) : ℝ) / (E.size : ℝ)) =
        (k : ℝ) + 1 := by
      simp only [α₀, E, example1Election, Fintype.card_fin]
      push_cast
      field_simp [ne_of_gt hkpos, ne_of_gt hk1pos]
    refine ⟨α₀, by positivity, ?_, ?_⟩
    · -- `CanGJCRBuyK E α₀ W`
      refine ⟨seq, fun _ ↦ 1, hseq_inj, hW_eq, fun t ↦ ?_⟩
      have hact_eq : (E.activeSupporters (prefixCommittee seq t) 1 (seq t)).card = k + 1 := by
        have hEq : E.activeSupporters (prefixCommittee seq t) 1 (seq t) = E.supporters (seq t) := by
          ext v
          rw [E.mem_activeSupporters_iff, E.mem_supporters_iff]
          simp only [Nat.lt_one_iff, Finset.card_eq_zero, and_iff_left_iff_imp]
          intro hmem
          rw [Finset.eq_empty_iff_forall_notMem]
          intro c hc
          rcases Finset.mem_inter.mp hc with ⟨hcA, hcP⟩
          rcases Finset.mem_image.mp hcP with ⟨i, hi, rfl⟩
          have hilt : i.val < t.val := (Finset.mem_filter.mp hi).2
          have h1 := ((example1_mem_approvals_iff k hk v).1
            ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩).mp hmem
          have h2 := ((example1_mem_approvals_iff k hk v).1
            ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).mp hcA
          dsimp only at h1 h2
          omega
        rw [hEq, example1_supporters_card k hk]
      refine ⟨?_, le_rfl, E.size_pos, ?_, ?_, ?_⟩
      · intro hmem
        rcases Finset.mem_image.mp hmem with ⟨i, hi, hEq⟩
        have hilt : i.val < t.val := (Finset.mem_filter.mp hi).2
        have hval : i.val = t.val := by simpa using congrArg Fin.val (Sum.inl.inj hEq)
        omega
      · dsimp only; rw [hact_eq, Nat.cast_one, hquota]; push_cast; exact le_rfl
      · intro ℓ' hℓ' _ c' _
        dsimp only at hℓ'
        have hle_supp : (E.activeSupporters (prefixCommittee seq t) ℓ' c').card ≤ k + 1 :=
          (E.card_activeSupporters_le_supporters _ _ _).trans_eq (example1_supporters_card k hk c')
        have hle_r : ((E.activeSupporters (prefixCommittee seq t) ℓ' c').card : ℝ) ≤
            (k : ℝ) + 1 := by exact_mod_cast hle_supp
        have hℓ'2 : (2 : ℝ) ≤ (ℓ' : ℝ) := by exact_mod_cast (show 2 ≤ ℓ' by omega)
        have hquot_gt : (k : ℝ) + 1 <
            α₀ * (ℓ' : ℝ) * ((Fintype.card (Fin ((k + 1) * (k + 1))) : ℝ) / (E.size : ℝ)) := by
          have hmul : α₀ * (1 : ℝ) * ((Fintype.card (Fin ((k + 1) * (k + 1))) : ℝ) / (E.size : ℝ)) <
              α₀ * (ℓ' : ℝ) * ((Fintype.card (Fin ((k + 1) * (k + 1))) : ℝ) / (E.size : ℝ)) := by
            have h1 : α₀ * (1 : ℝ) < α₀ * (ℓ' : ℝ) := by
              have : (1 : ℝ) < (ℓ' : ℝ) := by linarith
              exact mul_lt_mul_of_pos_left this (by positivity)
            exact mul_lt_mul_of_pos_right h1 E.hareQuota_pos
          linarith
        exact lt_of_le_of_lt hle_r hquot_gt
      · intro c' _
        dsimp only
        rw [hact_eq]
        exact (E.card_activeSupporters_le_supporters _ _ _).trans_eq
          (example1_supporters_card k hk c')
    · -- No `α' > k / (k + 1)` allows `GJCR(α')` to select even 1 candidate.
      intro α' hα' W' ⟨seq', ℓs', _, _, hsteps⟩
      have hstep0 := hsteps ⟨0, E.size_pos⟩
      rcases hstep0 with ⟨_, hℓ1, _, hcard, _, _⟩
      have hle_supp : (E.activeSupporters (prefixCommittee seq' ⟨0, E.size_pos⟩)
          (ℓs' ⟨0, E.size_pos⟩) (seq' ⟨0, E.size_pos⟩)).card ≤ k + 1 :=
        (E.card_activeSupporters_le_supporters _ _ _).trans_eq (example1_supporters_card k hk _)
      have hle_r : ((E.activeSupporters (prefixCommittee seq' ⟨0, E.size_pos⟩)
          (ℓs' ⟨0, E.size_pos⟩) (seq' ⟨0, E.size_pos⟩)).card : ℝ) ≤ (k : ℝ) + 1 := by
        exact_mod_cast hle_supp
      have hℓr : (1 : ℝ) ≤ (ℓs' ⟨0, E.size_pos⟩ : ℝ) := by exact_mod_cast hℓ1
      have hlt_q : (k : ℝ) + 1 <
          α' * (ℓs' ⟨0, E.size_pos⟩ : ℝ) *
            ((Fintype.card (Fin ((k + 1) * (k + 1))) : ℝ) / (E.size : ℝ)) := by
        have h1 : α₀ * (1 : ℝ) < α' * (ℓs' ⟨0, E.size_pos⟩ : ℝ) := by
          have hαpos : (0 : ℝ) < α₀ := by positivity
          nlinarith
        have h2 := mul_lt_mul_of_pos_right h1 E.hareQuota_pos
        linarith
      linarith

/-- Theorem 4.12 (`theorem:voting_rules_loose`, `arxiv_v2.tex:546-548`):
for every committee size `k ≥ 1`, there exists an instance `E` (`example1Election k hk`) and a
committee `W` simultaneously selected by CC, seq-CC, PAV, seq-Phragmén, `α`-MES, and `α`-GJCR
whose additive difference to `α_JR^*(E)` is `k^2 / (k + 1)^2`. -/
theorem theorem_voting_rules_loose (k : ℕ) (hk : 0 < k) :
    let E := example1Election k hk
    let W := example1WB k
    IsCCOutcome E W ∧
    IsSeqCCOutcome E W ∧
    IsPAVOutcome E W ∧
    IsSeqPhragmenOutcome E W ∧
    IsAlphaMESOutcome E W ∧
    IsAlphaGJCROutcome E W ∧
    E.alphaValueJR W - E.optAlphaJR = ((k : ℝ) * (k : ℝ)) / (((k : ℝ) + 1) * ((k : ℝ) + 1)) := by
  refine ⟨(example1WB_rules k hk).1, (example1WB_rules k hk).2.1,
    (example1WB_rules k hk).2.2.1, (example1WB_rules k hk).2.2.2.1,
    (example1WB_rules k hk).2.2.2.2.1, (example1WB_rules k hk).2.2.2.2.2, ?_⟩
  rw [example1_alphaValueJR_WB k hk, example1_optAlphaJR k hk]
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hk1]
  ring

/-! ### Example A.1 (`example1Appendix`, `arxiv_v2.tex:1534-1539`): Literal Disproof and Repair -/

/-- Literal candidate supports of Example A.1 (`arxiv_v2.tex:1537`), which uses
`j mod (k + 1) = i` for `D` on `N = [(k + 1)(k + 2)]`. -/
def example1AppendixLiteral (k : ℕ) (hk : 0 < k) :
    ApprovalElection (Fin ((k + 1) * (k + 2))) (Example1Cand k) where
  approvals v :=
    let b : Example1Cand k :=
      Sum.inl ⟨v.val / (k + 2), Nat.div_lt_of_lt_mul (lt_of_lt_of_eq v.isLt (Nat.mul_comm _ _))⟩
    if h : v.val % (k + 1) < k then {b, Sum.inr ⟨v.val % (k + 1), h⟩} else {b}
  size := k
  voters_nonempty := ⟨⟨0, by positivity⟩⟩
  size_pos := hk
  size_le := by simp only [Example1Cand, Fintype.card_sum, Fintype.card_fin]; omega

private theorem example1AppendixLiteral_mem_approvals_iff (k : ℕ) (hk : 0 < k)
    (v : Fin ((k + 1) * (k + 2))) :
    (∀ i : Fin (k + 1), Sum.inl i ∈ (example1AppendixLiteral k hk).approvals v ↔
      v.val / (k + 2) = i.val) ∧
    (∀ j : Fin k, Sum.inr j ∈ (example1AppendixLiteral k hk).approvals v ↔
      v.val % (k + 1) = j.val) := by
  constructor
  · intro i
    dsimp only [example1AppendixLiteral]
    split_ifs <;> simp [Fin.ext_iff, eq_comm]
  · intro j
    dsimp only [example1AppendixLiteral]
    split_ifs with h
    · simp [Fin.ext_iff, eq_comm]
    · simp only [Finset.mem_singleton, reduceCtorEq, false_iff]
      intro hEq
      exact h (hEq ▸ j.isLt)

/-- Compiling disproof of the support-size claim in Example A.1 (`arxiv_v2.tex:1538`):
under the literal `mod (k + 1)` formula, every candidate in `B` AND every candidate in `D` has
support size `k + 2` (so `|N_{b_i}| = k + 2 ≠ k + 1` and tie-breaking is not eliminated). -/
theorem example1Appendix_literal_card_eq (k : ℕ) (hk : 0 < k) :
    (∀ i : Fin (k + 1), ((example1AppendixLiteral k hk).supporters (Sum.inl i)).card = k + 2) ∧
    (∀ j : Fin k, ((example1AppendixLiteral k hk).supporters (Sum.inr j)).card = k + 2) := by
  constructor
  · intro i
    let e : Fin (k + 1) × Fin (k + 2) ≃ Fin ((k + 1) * (k + 2)) := finProdFinEquiv
    have hbij : ((example1AppendixLiteral k hk).supporters (Sum.inl i)).card =
        (Finset.univ.filter (fun p : Fin (k + 1) × Fin (k + 2) ↦ p.1 = i)).card := by
      refine Finset.card_bij (fun v _ ↦ e.symm v) ?_ ?_ ?_
      · intro v hv
        have hmem := ((example1AppendixLiteral_mem_approvals_iff k hk v).1 i).mp
          ((ApprovalElection.mem_supporters_iff _).mp hv)
        have hval : (e (e.symm v)).val = (e.symm v).1.val * (k + 2) + (e.symm v).2.val := by
          simp [e, finProdFinEquiv]; ring
        rw [e.apply_symm_apply] at hval
        have hdiv : v.val / (k + 2) = (e.symm v).1.val := by
          rw [hval, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (e.symm v).2.isLt,
            add_zero]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (hdiv.symm.trans hmem)⟩
      · intro v₁ _ v₂ _ h; exact e.symm.injective h
      · intro p hp
        refine ⟨e p, ?_, e.symm_apply_apply p⟩
        rw [ApprovalElection.mem_supporters_iff,
          (example1AppendixLiteral_mem_approvals_iff k hk (e p)).1]
        have hp1 : p.1 = i := (Finset.mem_filter.mp hp).2
        have hval : (e p).val = p.1.val * (k + 2) + p.2.val := by
          simp [e, finProdFinEquiv]; ring
        rw [hval, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt p.2.isLt, add_zero,
          hp1]
    rw [hbij]
    have hprod : Finset.univ.filter (fun p : Fin (k + 1) × Fin (k + 2) ↦ p.1 = i) =
        {i} ×ˢ (Finset.univ : Finset (Fin (k + 2))) := by ext ⟨a, b⟩; simp [eq_comm]
    rw [hprod, Finset.card_product, Finset.card_singleton, Finset.card_univ, Fintype.card_fin,
      one_mul]
  · intro j
    let e : Fin (k + 2) × Fin (k + 1) ≃ Fin ((k + 2) * (k + 1)) := finProdFinEquiv
    let eqv : Fin ((k + 1) * (k + 2)) ≃ Fin ((k + 2) * (k + 1)) :=
      finCongr (Nat.mul_comm (k + 1) (k + 2))
    have hbij : ((example1AppendixLiteral k hk).supporters (Sum.inr j)).card =
        (Finset.univ.filter (fun p : Fin (k + 2) × Fin (k + 1) ↦ p.2.val = j.val)).card := by
      refine Finset.card_bij (fun v _ ↦ e.symm (eqv v)) ?_ ?_ ?_
      · intro v hv
        have hmem := ((example1AppendixLiteral_mem_approvals_iff k hk v).2 j).mp
          ((ApprovalElection.mem_supporters_iff _).mp hv)
        have hval : (eqv v).val = (e.symm (eqv v)).1.val * (k + 1) + (e.symm (eqv v)).2.val := by
          have := e.apply_symm_apply (eqv v)
          conv_lhs => rw [← this]
          simp [e, finProdFinEquiv]; ring
        have hv_eq : (eqv v).val = v.val := rfl
        have hmod : v.val % (k + 1) = (e.symm (eqv v)).2.val := by
          rw [← hv_eq, hval, Nat.mul_comm, Nat.mul_add_mod,
            Nat.mod_eq_of_lt (e.symm (eqv v)).2.isLt]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmod.symm.trans hmem⟩
      · intro v₁ _ v₂ _ h; exact eqv.injective (e.symm.injective h)
      · intro p hp
        refine ⟨eqv.symm (e p), ?_, by simp⟩
        rw [ApprovalElection.mem_supporters_iff,
          (example1AppendixLiteral_mem_approvals_iff k hk _).2]
        have hp2 : p.2.val = j.val := (Finset.mem_filter.mp hp).2
        have hval : (eqv.symm (e p)).val = p.1.val * (k + 1) + p.2.val := by
          simp [eqv, e, finProdFinEquiv]; ring
        rw [hval, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt, hp2]
    rw [hbij]
    have hprod : Finset.univ.filter (fun p : Fin (k + 2) × Fin (k + 1) ↦ p.2.val = j.val) =
        (Finset.univ : Finset (Fin (k + 2))) ×ˢ {⟨j.val, Nat.lt_succ_of_lt j.isLt⟩} := by
      ext ⟨a, b⟩; simp [Fin.ext_iff, eq_comm]
    rw [hprod, Finset.card_product, Finset.card_singleton, Finset.card_univ, Fintype.card_fin,
      mul_one]

/-- Repaired tie-breaking-free instance for Example A.1 (`mod (k + 2)` in `N_{d_j}`):
rows `b_i` have support size `k + 2` while columns `d_j` have strictly smaller support size
`k + 1`, eliminating tie-breaking and achieving additive gap `k^2 / ((k + 1)(k + 2))`. -/
def example1AppendixRepaired (k : ℕ) (hk : 0 < k) :
    ApprovalElection (Fin ((k + 1) * (k + 2))) (Example1Cand k) where
  approvals v :=
    let b : Example1Cand k :=
      Sum.inl ⟨v.val / (k + 2), Nat.div_lt_of_lt_mul (lt_of_lt_of_eq v.isLt (Nat.mul_comm _ _))⟩
    if h : v.val % (k + 2) < k then {b, Sum.inr ⟨v.val % (k + 2), h⟩} else {b}
  size := k
  voters_nonempty := ⟨⟨0, by positivity⟩⟩
  size_pos := hk
  size_le := by simp only [Example1Cand, Fintype.card_sum, Fintype.card_fin]; omega

private theorem example1AppendixRepaired_mem_approvals_iff (k : ℕ) (hk : 0 < k)
    (v : Fin ((k + 1) * (k + 2))) :
    (∀ i : Fin (k + 1), Sum.inl i ∈ (example1AppendixRepaired k hk).approvals v ↔
      v.val / (k + 2) = i.val) ∧
    (∀ j : Fin k, Sum.inr j ∈ (example1AppendixRepaired k hk).approvals v ↔
      v.val % (k + 2) = j.val) := by
  constructor
  · intro i
    dsimp only [example1AppendixRepaired]
    split_ifs <;> simp [Fin.ext_iff, eq_comm]
  · intro j
    dsimp only [example1AppendixRepaired]
    split_ifs with h
    · simp [Fin.ext_iff, eq_comm]
    · simp only [Finset.mem_singleton, reduceCtorEq, false_iff]
      intro hEq
      exact h (hEq ▸ j.isLt)

/-- On the repaired `mod (k + 2)` Example A.1, `|N_{b_i}| = k + 2 > k + 1 = |N_{d_j}|`,
`α_JR^{W_B} = k / (k + 1)`, `α_JR^* = 2k / ((k + 1)(k + 2))`, and the additive gap is
`k^2 / ((k + 1)(k + 2))` (matching Footnote 4 of `arxiv_v2.tex:552-553`). -/
theorem example1Appendix_repaired_gap (k : ℕ) (hk : 0 < k) :
    let E := example1AppendixRepaired k hk
    (∀ i : Fin (k + 1), (E.supporters (Sum.inl i)).card = k + 2) ∧
    (∀ j : Fin k, (E.supporters (Sum.inr j)).card = k + 1) ∧
    E.alphaValueJR (example1WB k) = (k : ℝ) / ((k : ℝ) + 1) ∧
    E.alphaValueJR (example1WD k) = (2 * (k : ℝ)) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) ∧
    E.alphaValueJR (example1WB k) - E.alphaValueJR (example1WD k) =
      ((k : ℝ) * (k : ℝ)) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  intro E
  let e : Fin (k + 1) × Fin (k + 2) ≃ Fin ((k + 1) * (k + 2)) := finProdFinEquiv
  have hdiv : ∀ p : Fin (k + 1) × Fin (k + 2),
      (e p).val / (k + 2) = p.1.val ∧ (e p).val % (k + 2) = p.2.val := by
    intro p
    have hval : (e p).val = p.1.val * (k + 2) + p.2.val := by
      simp [e, finProdFinEquiv]; ring
    rw [hval]
    exact ⟨by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt p.2.isLt, add_zero],
      by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]⟩
  have hB : ∀ i : Fin (k + 1), (E.supporters (Sum.inl i)).card = k + 2 := by
    intro i
    have hbij : (E.supporters (Sum.inl i)).card =
        (Finset.univ.filter (fun p : Fin (k + 1) × Fin (k + 2) ↦ p.1 = i)).card := by
      refine Finset.card_bij (fun v _ ↦ e.symm v) ?_ ?_ ?_
      · intro v hv
        have hmem := ((example1AppendixRepaired_mem_approvals_iff k hk v).1 i).mp
          ((ApprovalElection.mem_supporters_iff _).mp hv)
        have h1 := (hdiv (e.symm v)).1
        rw [e.apply_symm_apply] at h1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (h1.symm.trans hmem)⟩
      · intro v₁ _ v₂ _ h; exact e.symm.injective h
      · intro p hp
        refine ⟨e p, ?_, e.symm_apply_apply p⟩
        rw [ApprovalElection.mem_supporters_iff,
          (example1AppendixRepaired_mem_approvals_iff k hk (e p)).1, (hdiv p).1]
        exact congrArg Fin.val (Finset.mem_filter.mp hp).2
    rw [hbij]
    have hprod : Finset.univ.filter (fun p : Fin (k + 1) × Fin (k + 2) ↦ p.1 = i) =
        {i} ×ˢ (Finset.univ : Finset (Fin (k + 2))) := by ext ⟨a, b⟩; simp [eq_comm]
    rw [hprod, Finset.card_product, Finset.card_singleton, Finset.card_univ, Fintype.card_fin,
      one_mul]
  have hD : ∀ j : Fin k, (E.supporters (Sum.inr j)).card = k + 1 := by
    intro j
    have hbij : (E.supporters (Sum.inr j)).card =
        (Finset.univ.filter (fun p : Fin (k + 1) × Fin (k + 2) ↦ p.2.val = j.val)).card := by
      refine Finset.card_bij (fun v _ ↦ e.symm v) ?_ ?_ ?_
      · intro v hv
        have hmem := ((example1AppendixRepaired_mem_approvals_iff k hk v).2 j).mp
          ((ApprovalElection.mem_supporters_iff _).mp hv)
        have h2 := (hdiv (e.symm v)).2
        rw [e.apply_symm_apply] at h2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.symm.trans hmem⟩
      · intro v₁ _ v₂ _ h; exact e.symm.injective h
      · intro p hp
        refine ⟨e p, ?_, e.symm_apply_apply p⟩
        rw [ApprovalElection.mem_supporters_iff,
          (example1AppendixRepaired_mem_approvals_iff k hk (e p)).2, (hdiv p).2]
        exact (Finset.mem_filter.mp hp).2
    rw [hbij]
    have hprod : Finset.univ.filter (fun p : Fin (k + 1) × Fin (k + 2) ↦ p.2.val = j.val) =
        (Finset.univ : Finset (Fin (k + 1))) ×ˢ {⟨j.val, by omega⟩} := by
      ext ⟨a, b⟩; simp [Fin.ext_iff, eq_comm]
    rw [hprod, Finset.card_product, Finset.card_singleton, Finset.card_univ, Fintype.card_fin,
      mul_one]
  have hWB_val : E.alphaValueJR (example1WB k) = (k : ℝ) / ((k : ℝ) + 1) := by
    rw [ApprovalElection.alphaValueJR_eq_alphaValueJRRat]
    have hmax : E.maxUncoveredJR (example1WB k) = k + 2 := by
      apply le_antisymm
      · rw [ApprovalElection.maxUncoveredJR_le_iff]
        intro c _
        have hsub : Finset.univ.filter (fun v ↦
            E.approvals v ∩ example1WB k = ∅ ∧ c ∈ E.approvals v) ⊆ E.supporters c := fun v hv ↦
          (ApprovalElection.mem_supporters_iff _).mpr (Finset.mem_filter.mp hv).2.2
        cases c with
        | inl i => exact (Finset.card_le_card hsub).trans_eq (hB i)
        | inr j => exact ((Finset.card_le_card hsub).trans_eq (hD j)).trans (by omega)
      · have hnotin : (Sum.inl ⟨k, Nat.lt_succ_self k⟩ : Example1Cand k) ∉ example1WB k := by
          simp [example1WB]
        have hle := E.le_maxUncoveredJR_of_notMem hnotin
        have hEq : Finset.univ.filter (fun v ↦
            E.approvals v ∩ example1WB k = ∅ ∧
              (Sum.inl ⟨k, Nat.lt_succ_self k⟩ : Example1Cand k) ∈ E.approvals v) =
            E.supporters (Sum.inl ⟨k, Nat.lt_succ_self k⟩) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            ApprovalElection.mem_supporters_iff, and_iff_right_iff_imp]
          intro hmem
          rw [Finset.eq_empty_iff_forall_notMem]
          intro c hc
          rcases Finset.mem_inter.mp hc with ⟨hcA, hcW⟩
          rcases Finset.mem_image.mp hcW with ⟨i, hi, rfl⟩
          have hlt : i.val < k := (Finset.mem_filter.mp hi).2
          have h1 := ((example1AppendixRepaired_mem_approvals_iff k hk v).1 _).mp hmem
          have h2 := ((example1AppendixRepaired_mem_approvals_iff k hk v).1 i).mp hcA
          dsimp only at h1
          omega
        rw [hEq, hB] at hle
        exact hle
    rw [ApprovalElection.alphaValueJRRat_eq, hmax]
    simp only [E, example1AppendixRepaired, Fintype.card_fin]
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
    push_cast
    field_simp [hk1, hk2]
  have hWD_val : E.alphaValueJR (example1WD k) =
    (2 * (k : ℝ)) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
    rw [ApprovalElection.alphaValueJR_eq_alphaValueJRRat]
    have hmax : E.maxUncoveredJR (example1WD k) = 2 := by
      apply le_antisymm
      · rw [ApprovalElection.maxUncoveredJR_le_iff]
        intro c hcnot
        cases c with
        | inr j => exfalso; exact hcnot (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        | inl i =>
          have hsub : Finset.univ.filter (fun v ↦
              E.approvals v ∩ example1WD k = ∅ ∧ (Sum.inl i : Example1Cand k) ∈ E.approvals v) ⊆
              {⟨i.val * (k + 2) + k, by have := i.isLt; nlinarith⟩,
               ⟨i.val * (k + 2) + (k + 1), by have := i.isLt; nlinarith⟩} := by
            intro v hv
            rcases (Finset.mem_filter.mp hv).2 with ⟨hemp, hmem⟩
            have hdiv := ((example1AppendixRepaired_mem_approvals_iff k hk v).1 i).mp hmem
            have hmod_ge : k ≤ v.val % (k + 2) := by
              by_contra hlt
              push Not at hlt
              let j : Fin k := ⟨v.val % (k + 2), hlt⟩
              have hj : (Sum.inr j : Example1Cand k) ∈ E.approvals v ∩ example1WD k := by
                refine Finset.mem_inter.mpr ⟨?_, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
                exact ((example1AppendixRepaired_mem_approvals_iff k hk v).2 j).mpr rfl
              rw [hemp] at hj
              exact Finset.notMem_empty _ hj
            have hmod_lt : v.val % (k + 2) < k + 2 := Nat.mod_lt _ (by omega)
            have hdecomp := Nat.div_add_mod v.val (k + 2)
            rw [Finset.mem_insert, Finset.mem_singleton]
            by_cases hm : v.val % (k + 2) = k
            · left; apply Fin.ext
              rw [Nat.mul_comm, hdiv, hm] at hdecomp
              exact hdecomp.symm
            · right; apply Fin.ext
              have hm' : v.val % (k + 2) = k + 1 := by omega
              rw [Nat.mul_comm, hdiv, hm'] at hdecomp
              exact hdecomp.symm
          exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
      · have hnotin : (Sum.inl ⟨0, Nat.succ_pos k⟩ : Example1Cand k) ∉ example1WD k := by
          simp [example1WD]
        have hle := E.le_maxUncoveredJR_of_notMem hnotin
        let v₁ : Fin ((k + 1) * (k + 2)) := ⟨k, by nlinarith⟩
        let v₂ : Fin ((k + 1) * (k + 2)) := ⟨k + 1, by nlinarith⟩
        have hpair : ({v₁, v₂} : Finset _) ⊆ Finset.univ.filter (fun v ↦
            E.approvals v ∩ example1WD k = ∅ ∧
              (Sum.inl ⟨0, Nat.succ_pos k⟩ : Example1Cand k) ∈ E.approvals v) := by
          intro v hv
          rw [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
            · rw [Finset.eq_empty_iff_forall_notMem]
              intro c hc
              rcases Finset.mem_inter.mp hc with ⟨hcA, hcW⟩
              rcases Finset.mem_image.mp hcW with ⟨j, _, rfl⟩
              have hmod := ((example1AppendixRepaired_mem_approvals_iff k hk v₁).2 j).mp hcA
              have : k % (k + 2) = k := Nat.mod_eq_of_lt (by omega)
              have := j.isLt
              dsimp only [v₁] at hmod
              omega
            · rw [(example1AppendixRepaired_mem_approvals_iff k hk v₁).1]
              dsimp only [v₁]
              exact Nat.div_eq_of_lt (by omega)
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
            · rw [Finset.eq_empty_iff_forall_notMem]
              intro c hc
              rcases Finset.mem_inter.mp hc with ⟨hcA, hcW⟩
              rcases Finset.mem_image.mp hcW with ⟨j, _, rfl⟩
              have hmod := ((example1AppendixRepaired_mem_approvals_iff k hk v₂).2 j).mp hcA
              have : (k + 1) % (k + 2) = k + 1 := Nat.mod_eq_of_lt (by omega)
              have := j.isLt
              dsimp only [v₂] at hmod
              omega
            · rw [(example1AppendixRepaired_mem_approvals_iff k hk v₂).1]
              dsimp only [v₂]
              exact Nat.div_eq_of_lt (by omega)
        have hv12 : v₁ ≠ v₂ := by
          intro h; have := congrArg Fin.val h; dsimp [v₁, v₂] at this; omega
        have hcard2 : ({v₁, v₂} : Finset _).card = 2 := Finset.card_pair hv12
        exact le_trans (le_of_eq hcard2.symm) ((Finset.card_le_card hpair).trans hle)
    rw [ApprovalElection.alphaValueJRRat_eq, hmax]
    simp only [E, example1AppendixRepaired, Fintype.card_fin]
    push_cast; ring
  refine ⟨hB, hD, hWB_val, hWD_val, ?_⟩
  rw [hWB_val, hWD_val]
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
  field_simp [hk1, hk2]
  ring

end Example1AndTheorem

end Papers.arxiv_2510_19620
