module

/-
Source paper attribution (adapted work):
- Title: Greedy Gossiping
- Author: Kada K. Williams (2025)
- Source: arXiv:2506.17804v1 (https://arxiv.org/abs/2506.17804v1)
- Copyright: Copyright © 2025 Kada K. Williams
- License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  https://creativecommons.org/licenses/by/4.0/legalcode
- Warranty disclaimer: Licensed work is provided "as-is" without warranty of any kind
  (CC BY 4.0 §5).
- Adaptation notice: This file is an AI-generated Lean 4 formalization adapted from the source
  paper.
- Non-endorsement: The author and licensor do not endorse this adaptation or its use.
-/

public import PaperLib.Combinatorics.SimpleGraph.TemporalGossip
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Foundational Definitions, Connected Components, and the Case $0 \le m \le n - 1$

This module formalizes the core definitions and Section 2.2 of Kada K. Williams, *Greedy Gossiping*
(`arXiv:2506.17804v1`):

1. **Valid call sequences and connected components of call graphs**:
   - `Papers.arxiv_2506_17804.IsValidCallSeq`: call schedules consisting of non-diagonal
     two-person calls.
   - `Papers.arxiv_2506_17804.compMap`, `Papers.arxiv_2506_17804.components`,
     `Papers.arxiv_2506_17804.edgeSub`, `Papers.arxiv_2506_17804.edgesIn`: connected
     components of the graph formed by a list of calls, together with the component size bound
     $|C| \le |E_C| + 1 \le |E| + 1$ and the containment `gossipState calls v ⊆ compMap calls v`.
2. **Section 2.2 — The case $0 \le m \le n - 1$**:
   - `Papers.arxiv_2506_17804.stepGossipGain`,
     `Papers.arxiv_2506_17804.stepGossipGain_le_length_add_two`,
     `Papers.arxiv_2506_17804.stepGossipGain_prefix_le`: Lemma 2 (`main.tex:65-67`), showing that
     at most $t + 1$ pieces of news are communicated in call $e_t$.
   - `Papers.arxiv_2506_17804.totalGossip_le_add_sum_Icc`: summing over $t = 1, \dots, m$ yields
     $N \le n + \sum_{t=1}^m (t + 1)$ (`main.tex:73`).

## Main declarations

- `Papers.arxiv_2506_17804.IsValidCallSeq`
- `Papers.arxiv_2506_17804.compMap`, `Papers.arxiv_2506_17804.components`,
  `Papers.arxiv_2506_17804.edgeSub`, `Papers.arxiv_2506_17804.edgesIn`
- `Papers.arxiv_2506_17804.stepGossipGain`,
  `Papers.arxiv_2506_17804.stepGossipGain_le_length_add_two`,
  `Papers.arxiv_2506_17804.stepGossipGain_prefix_le`,
  `Papers.arxiv_2506_17804.totalGossip_le_add_sum_Icc`

## Source correspondence

- `main.tex`, Section 2.1 (lines 53--56) and Section 2.2, Lemma 2
  (lines 65--73).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_17804

open Finset SimpleGraph

variable {V : Type*}

/-! ### Valid Call Sequences -/

/-- A sequence of two-person calls is valid if no call is a self-loop (`¬ e.IsDiag`). -/
def IsValidCallSeq (calls : List (Sym2 V)) : Prop :=
  ∀ e ∈ calls, ¬ e.IsDiag

lemma isValidCallSeq_def (calls : List (Sym2 V)) :
    IsValidCallSeq calls = ∀ e ∈ calls, ¬ e.IsDiag := by rfl

lemma isValidCallSeq_iff (calls : List (Sym2 V)) :
    IsValidCallSeq calls ↔ ∀ e ∈ calls, ¬ e.IsDiag := by rfl

@[simp]
lemma isValidCallSeq_nil : IsValidCallSeq ([] : List (Sym2 V)) := by
  simp [IsValidCallSeq]

@[simp, grind =]
lemma isValidCallSeq_cons_iff {e : Sym2 V} {calls : List (Sym2 V)} :
    IsValidCallSeq (e :: calls) ↔ ¬ e.IsDiag ∧ IsValidCallSeq calls := by
  simp [IsValidCallSeq]

@[simp, grind =]
lemma isValidCallSeq_append_iff {c₁ c₂ : List (Sym2 V)} :
    IsValidCallSeq (c₁ ++ c₂) ↔ IsValidCallSeq c₁ ∧ IsValidCallSeq c₂ := by
  simp [IsValidCallSeq, or_imp, forall_and]

lemma IsValidCallSeq.reverse {calls : List (Sym2 V)} (h : IsValidCallSeq calls) :
    IsValidCallSeq calls.reverse := by
  intro e he
  exact h e (List.mem_reverse.mp he)

lemma IsValidCallSeq.take {calls : List (Sym2 V)} (h : IsValidCallSeq calls) (k : ℕ) :
    IsValidCallSeq (calls.take k) :=
  fun e he ↦ h e (List.mem_of_mem_take he)

lemma IsValidCallSeq.drop {calls : List (Sym2 V)} (h : IsValidCallSeq calls) (k : ℕ) :
    IsValidCallSeq (calls.drop k) :=
  fun e he ↦ h e (List.mem_of_mem_drop he)

lemma IsValidCallSeq.of_perm {c₁ c₂ : List (Sym2 V)} (h : IsValidCallSeq c₁) (hp : c₁.Perm c₂) :
    IsValidCallSeq c₂ :=
  fun e he ↦ h e (hp.mem_iff.mpr he)

lemma IsValidCallSeq.ne_of_getElem_eq {calls : List (Sym2 V)} (h : IsValidCallSeq calls)
    (t : Fin calls.length) {u v : V} (he : calls[t] = s(u, v)) :
    u ≠ v := by
  have hmem : s(u, v) ∈ calls := he ▸ List.getElem_mem t.isLt
  have hnd := h s(u, v) hmem
  simpa [Sym2.mk_isDiag_iff] using hnd

/-! ### Connected Components of Call Graphs -/

section ConnectedComponents

variable [DecidableEq V]

/-- Single-edge component merge step: an edge `e = s(u, v)` merges the component of `u` and the
component of `v`. -/
def compStep (cmap : V → Finset V) (e : Sym2 V) (w : V) : Finset V :=
  Sym2.lift
    ⟨fun u v ↦ if w ∈ cmap u ∪ cmap v then cmap u ∪ cmap v else cmap w,
      fun u v ↦ by simp only [Finset.union_comm]⟩
    e

lemma compStep_def (cmap : V → Finset V) (e : Sym2 V) (w : V) :
    compStep cmap e w =
      Sym2.lift
        ⟨fun u v ↦ if w ∈ cmap u ∪ cmap v then cmap u ∪ cmap v else cmap w,
          fun u v ↦ by simp only [Finset.union_comm]⟩
        e := by rfl

@[simp, grind =]
lemma compStep_mk (cmap : V → Finset V) (u v w : V) :
    compStep cmap s(u, v) w =
      if w ∈ cmap u ∪ cmap v then cmap u ∪ cmap v else cmap w := by rfl

/-- Connected component of `v` in the simple graph formed by the edges in `calls`. -/
def compMap (calls : List (Sym2 V)) : V → Finset V :=
  calls.foldl compStep fun v ↦ {v}

lemma compMap_def (calls : List (Sym2 V)) :
    compMap calls = calls.foldl compStep fun v ↦ {v} := by rfl

@[simp, grind =]
lemma compMap_nil (v : V) : compMap ([] : List (Sym2 V)) v = {v} := by rfl

@[simp, grind =]
lemma compMap_append (calls₁ calls₂ : List (Sym2 V)) :
    compMap (calls₁ ++ calls₂) = calls₂.foldl compStep (compMap calls₁) := by
  simp [compMap, List.foldl_append]

lemma compMap_concat (calls : List (Sym2 V)) (e : Sym2 V) :
    compMap (calls ++ [e]) = compStep (compMap calls) e := by
  simp [compMap]

lemma self_mem_compMap (calls : List (Sym2 V)) (v : V) :
    v ∈ compMap calls v := by
  induction calls using List.reverseRecOn with
  | nil => simp
  | append_singleton calls e ih =>
    induction e using Sym2.ind with
    | _ x y =>
      rw [compMap_concat, compStep_mk]
      split_ifs with h
      · exact h
      · exact ih

lemma compMap_eq_of_mem (calls : List (Sym2 V)) {u v : V} :
    u ∈ compMap calls v ↔ compMap calls u = compMap calls v := by
  induction calls using List.reverseRecOn generalizing u v with
  | nil =>
    simp
  | append_singleton calls e ih =>
    induction e using Sym2.ind with
    | _ x y =>
      simp only [compMap_concat, compStep_mk]
      have hx : u ∈ compMap calls x ↔ compMap calls u = compMap calls x := ih
      have hy : u ∈ compMap calls y ↔ compMap calls u = compMap calls y := ih
      have hxv : v ∈ compMap calls x ↔ compMap calls v = compMap calls x := ih
      have hyv : v ∈ compMap calls y ↔ compMap calls v = compMap calls y := ih
      split_ifs with hv hu hu
      · exact ⟨fun _ ↦ rfl, fun _ ↦ hu⟩
      · simp only [mem_union, not_or] at hu hv ⊢
        constructor
        · rintro (hux | huy)
          · exact absurd hux hu.1
          · exact absurd huy hu.2
        · intro heq
          have hmem : u ∈ compMap calls u := self_mem_compMap calls u
          rw [heq, mem_union] at hmem
          rcases hmem with hux | huy
          · exact absurd hux hu.1
          · exact absurd huy hu.2
      · simp only [mem_union, not_or] at hu hv
        constructor
        · intro huv
          rw [ih] at huv
          rcases hu with hux | huy
          · rw [hx] at hux
            exact absurd (hxv.mpr (huv.symm.trans hux)) hv.1
          · rw [hy] at huy
            exact absurd (hyv.mpr (huv.symm.trans huy)) hv.2
        · intro heq
          have hmem : v ∈ compMap calls v := self_mem_compMap calls v
          rw [← heq, mem_union] at hmem
          rcases hmem with hvx | hvy
          · exact absurd hvx hv.1
          · exact absurd hvy hv.2
      · exact ih

lemma compMap_symm (calls : List (Sym2 V)) {u v : V} (h : u ∈ compMap calls v) :
    v ∈ compMap calls u := by
  rw [compMap_eq_of_mem] at h ⊢
  exact h.symm

lemma compMap_disjoint_of_ne (calls : List (Sym2 V)) {u v : V}
    (h : compMap calls u ≠ compMap calls v) :
    Disjoint (compMap calls u) (compMap calls v) := by
  rw [Finset.disjoint_left]
  intro w hwu hwv
  rw [compMap_eq_of_mem] at hwu hwv
  exact h (hwu.symm.trans hwv)

lemma compMap_eq_of_mem_edge {calls : List (Sym2 V)} {e : Sym2 V} (he : e ∈ calls)
    {u v : V} (hu : u ∈ e) (hv : v ∈ e) :
    compMap calls u = compMap calls v := by
  induction calls using List.reverseRecOn with
  | nil => simp at he
  | append_singleton calls e' ih =>
    rw [List.mem_append, List.mem_singleton] at he
    induction e' using Sym2.ind with
    | _ x y =>
      simp only [compMap_concat, compStep_mk]
      rcases he with he | rfl
      · have heq := ih he
        by_cases h : u ∈ compMap calls x ∪ compMap calls y
        · have hv' : v ∈ compMap calls x ∪ compMap calls y := by
            simp only [mem_union, compMap_eq_of_mem] at h ⊢
            rcases h with hx | hy
            · exact Or.inl (heq.symm.trans hx)
            · exact Or.inr (heq.symm.trans hy)
          simp [h, hv']
        · have hv' : v ∉ compMap calls x ∪ compMap calls y := by
            intro hv_mem
            apply h
            simp only [mem_union, compMap_eq_of_mem] at hv_mem ⊢
            rcases hv_mem with hx | hy
            · exact Or.inl (heq.trans hx)
            · exact Or.inr (heq.trans hy)
          simp [h, hv', heq]
      · simp only [Sym2.mem_iff] at hu hv
        have hu' : u ∈ compMap calls x ∪ compMap calls y := by
          rcases hu with rfl | rfl
          · exact mem_union_left _ (self_mem_compMap calls u)
          · exact mem_union_right _ (self_mem_compMap calls u)
        have hv' : v ∈ compMap calls x ∪ compMap calls y := by
          rcases hv with rfl | rfl
          · exact mem_union_left _ (self_mem_compMap calls v)
          · exact mem_union_right _ (self_mem_compMap calls v)
        simp [hu', hv']

/-- Every item of gossip known by `v` after `calls` belongs to the connected component of `v` in
the call graph of `calls`. -/
theorem gossipState_subset_compMap (calls : List (Sym2 V)) (v : V) :
    gossipState calls v ⊆ compMap calls v := by
  induction calls using List.reverseRecOn generalizing v with
  | nil => simp
  | append_singleton calls e ih =>
    induction e using Sym2.ind with
    | _ x y =>
      rw [gossipState_concat, compMap_concat, gossipStep_mk, compStep_mk]
      split_ifs with h₁ h₂ h₂
      · exact union_subset_union (ih x) (ih y)
      · exfalso
        apply h₂
        rcases h₁ with rfl | rfl
        · exact mem_union_left _ (self_mem_compMap calls v)
        · exact mem_union_right _ (self_mem_compMap calls v)
      · exact (ih v).trans (by
          simp only [mem_union, compMap_eq_of_mem] at h₂
          rcases h₂ with hx | hy
          · rw [hx]; exact subset_union_left
          · rw [hy]; exact subset_union_right)
      · exact ih v

/-- Boolean test checking whether both endpoints of `e : Sym2 V` belong to `S : Finset V`. -/
def edgeSub (e : Sym2 V) (S : Finset V) : Bool :=
  Sym2.lift
    ⟨fun x y ↦ decide (x ∈ S ∧ y ∈ S),
      fun x y ↦ by simp only [and_comm]⟩
    e

lemma edgeSub_def (e : Sym2 V) (S : Finset V) :
    edgeSub e S =
      Sym2.lift
        ⟨fun x y ↦ decide (x ∈ S ∧ y ∈ S),
          fun x y ↦ by simp only [and_comm]⟩
        e := by rfl

@[simp, grind =]
lemma edgeSub_mk (x y : V) (S : Finset V) :
    edgeSub s(x, y) S = decide (x ∈ S ∧ y ∈ S) := by rfl

lemma edgeSub_eq_true_iff (e : Sym2 V) (S : Finset V) :
    edgeSub e S = true ↔ ∀ z ∈ e, z ∈ S := by
  induction e using Sym2.ind with
  | _ x y =>
    simp [edgeSub_mk]

/-- The number of calls in `calls` whose endpoints both lie in `S : Finset V`. -/
def edgesIn (calls : List (Sym2 V)) (S : Finset V) : ℕ :=
  (calls.filter fun e ↦ edgeSub e S).length

lemma edgesIn_def (calls : List (Sym2 V)) (S : Finset V) :
    edgesIn calls S = (calls.filter fun e ↦ edgeSub e S).length := by rfl

@[simp, grind =]
lemma edgesIn_nil (S : Finset V) : edgesIn ([] : List (Sym2 V)) S = 0 := by rfl

@[simp, grind =]
lemma edgesIn_cons (e : Sym2 V) (calls : List (Sym2 V)) (S : Finset V) :
    edgesIn (e :: calls) S = (if edgeSub e S then 1 else 0) + edgesIn calls S := by
  simp only [edgesIn, List.filter_cons]
  split_ifs <;> simp [Nat.add_comm]

lemma edgesIn_append (c₁ c₂ : List (Sym2 V)) (S : Finset V) :
    edgesIn (c₁ ++ c₂) S = edgesIn c₁ S + edgesIn c₂ S := by
  simp [edgesIn]

lemma edgesIn_le_length (calls : List (Sym2 V)) (S : Finset V) :
    edgesIn calls S ≤ calls.length :=
  List.length_filter_le _ _

lemma edgesIn_mono (calls : List (Sym2 V)) {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) :
    edgesIn calls S₁ ≤ edgesIn calls S₂ := by
  induction calls with
  | nil => simp
  | cons e calls ih =>
    induction e using Sym2.ind with
    | _ x y =>
      simp only [edgesIn_cons, edgeSub_mk]
      by_cases h₁ : x ∈ S₁ ∧ y ∈ S₁
      · have h₂ : x ∈ S₂ ∧ y ∈ S₂ := ⟨h h₁.1, h h₁.2⟩
        simp only [decide_eq_true h₁, decide_eq_true h₂, ↓reduceIte]
        omega
      · simp only [decide_eq_false h₁, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> omega

lemma edgesIn_disjoint_add_le (calls : List (Sym2 V)) {S₁ S₂ : Finset V}
    (hdisj : Disjoint S₁ S₂) :
    edgesIn calls S₁ + edgesIn calls S₂ ≤ edgesIn calls (S₁ ∪ S₂) := by
  induction calls with
  | nil => simp
  | cons e calls ih =>
    induction e using Sym2.ind with
    | _ x y =>
      simp only [edgesIn_cons, edgeSub_mk]
      have hnot_both : ¬ ((x ∈ S₁ ∧ y ∈ S₁) ∧ (x ∈ S₂ ∧ y ∈ S₂)) := by
        rintro ⟨⟨hx1, _⟩, ⟨hx2, _⟩⟩
        exact Finset.disjoint_left.mp hdisj hx1 hx2
      by_cases h1 : x ∈ S₁ ∧ y ∈ S₁
      · have h2 : ¬ (x ∈ S₂ ∧ y ∈ S₂) := fun h ↦ hnot_both ⟨h1, h⟩
        have h12 : x ∈ S₁ ∪ S₂ ∧ y ∈ S₁ ∪ S₂ :=
          ⟨mem_union_left _ h1.1, mem_union_left _ h1.2⟩
        simp only [decide_eq_true h1, decide_eq_false h2, decide_eq_true h12,
          Bool.false_eq_true, ↓reduceIte]
        omega
      · by_cases h2 : x ∈ S₂ ∧ y ∈ S₂
        · have h12 : x ∈ S₁ ∪ S₂ ∧ y ∈ S₁ ∪ S₂ :=
            ⟨mem_union_right _ h2.1, mem_union_right _ h2.2⟩
          simp only [decide_eq_false h1, decide_eq_true h2, decide_eq_true h12,
            Bool.false_eq_true, ↓reduceIte]
          omega
        · simp only [decide_eq_false h1, decide_eq_false h2, Bool.false_eq_true, ↓reduceIte]
          split_ifs <;> omega

/-- The cardinality of any connected component `C = compMap calls v` is at most the number of edges
of `calls` contained in `C` plus $1$. -/
theorem card_compMap_le_edgesIn_add_one (calls : List (Sym2 V)) (v : V) :
    (compMap calls v).card ≤ edgesIn calls (compMap calls v) + 1 := by
  induction calls using List.reverseRecOn generalizing v with
  | nil => simp
  | append_singleton calls e ih =>
    induction e using Sym2.ind with
    | _ x y =>
      rw [compMap_concat, compStep_mk]
      split_ifs with h
      · by_cases hxy : compMap calls x = compMap calls y
        · rw [hxy, union_idempotent, edgesIn_append]
          have hmem : x ∈ compMap calls y ∧ y ∈ compMap calls y := by
            refine ⟨?_, self_mem_compMap calls y⟩
            rw [← hxy]
            exact self_mem_compMap calls x
          have he : edgesIn [s(x, y)] (compMap calls y) = 1 := by
            simp [hmem.1, hmem.2]
          have hiy := ih y
          omega
        · have hdisj : Disjoint (compMap calls x) (compMap calls y) :=
            compMap_disjoint_of_ne calls hxy
          rw [card_union_of_disjoint hdisj, edgesIn_append]
          have hmem :
              x ∈ compMap calls x ∪ compMap calls y ∧ y ∈ compMap calls x ∪ compMap calls y :=
            ⟨mem_union_left _ (self_mem_compMap calls x),
              mem_union_right _ (self_mem_compMap calls y)⟩
          have he : edgesIn [s(x, y)] (compMap calls x ∪ compMap calls y) = 1 := by
            simp [hmem.1, hmem.2]
          have hadd := edgesIn_disjoint_add_le calls hdisj
          have hix := ih x
          have hiy := ih y
          omega
      · rw [edgesIn_append]
        have hiv := ih v
        omega

/-- Every connected component of `calls` has at most `calls.length + 1` vertices
(`main.tex:70-71`). -/
theorem card_compMap_le_length_add_one (calls : List (Sym2 V)) (v : V) :
    (compMap calls v).card ≤ calls.length + 1 :=
  (card_compMap_le_edgesIn_add_one calls v).trans
    (Nat.add_le_add_right (edgesIn_le_length calls _) 1)

/-- After `calls`, every participant knows at most `calls.length + 1` items of gossip. -/
theorem card_gossipState_le_length_add_one (calls : List (Sym2 V)) (v : V) :
    (gossipState calls v).card ≤ calls.length + 1 :=
  (card_le_card (gossipState_subset_compMap calls v)).trans
    (card_compMap_le_length_add_one calls v)

/-- The set of connected components of the call graph of `calls` on a finite vertex type `V`. -/
def components [Fintype V] (calls : List (Sym2 V)) : Finset (Finset V) :=
  Finset.univ.image (compMap calls)

lemma components_def [Fintype V] (calls : List (Sym2 V)) :
    components calls = Finset.univ.image (compMap calls) := by rfl

@[simp, grind =]
lemma mem_components_iff [Fintype V] (calls : List (Sym2 V)) (C : Finset V) :
    C ∈ components calls ↔ ∃ v : V, compMap calls v = C := by
  simp [components]

end ConnectedComponents

/-! ### Section 2.2 — Lemma 2 and the Case $0 \le m \le n - 1$ -/

section CaseSmallM

variable [DecidableEq V]

/-- Number of new pieces of gossip learned by the two callers when call `e` occurs from `state`. -/
def stepGossipGain (state : V → Finset V) (e : Sym2 V) : ℕ :=
  Sym2.lift
    ⟨fun u v ↦ (state v \ state u).card + (state u \ state v).card,
      fun u v ↦ by simp only [add_comm]⟩
    e

lemma stepGossipGain_def (state : V → Finset V) (e : Sym2 V) :
    stepGossipGain state e =
      Sym2.lift
        ⟨fun u v ↦ (state v \ state u).card + (state u \ state v).card,
          fun u v ↦ by simp only [add_comm]⟩
        e := by rfl

@[simp, grind =]
lemma stepGossipGain_mk (state : V → Finset V) (u v : V) :
    stepGossipGain state s(u, v) = (state v \ state u).card + (state u \ state v).card := by rfl

lemma stepGossipGain_mk_le_card_union (state : V → Finset V) (u v : V) :
    stepGossipGain state s(u, v) ≤ (state u ∪ state v).card := by
  rw [stepGossipGain_mk]
  have hdisj : Disjoint (state v \ state u) (state u \ state v) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [mem_sdiff] at hx₁ hx₂
    exact hx₁.2 hx₂.1
  rw [← card_union_of_disjoint hdisj]
  refine card_le_card fun x hx ↦ ?_
  simp only [mem_union, mem_sdiff] at hx ⊢
  tauto

/-- When a valid call `e = s(u, v)` ($u \neq v$) occurs from `state`, the total gossip sum across
all vertices increases by exactly `stepGossipGain state e`. -/
theorem totalGossip_append_singleton_eq [Fintype V] (calls : List (Sym2 V)) {e : Sym2 V}
    (he : ¬ e.IsDiag) :
    totalGossip (calls ++ [e]) = totalGossip calls + stepGossipGain (gossipState calls) e := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by
      simpa [Sym2.mk_isDiag_iff] using he
    rw [totalGossip_def, totalGossip_def, gossipState_concat, stepGossipGain_mk]
    simp only [gossipStep_mk]
    have hsplit : ∀ f : V → ℕ,
        (∑ w : V, f w) = f u + f v + ∑ w ∈ (Finset.univ.erase u).erase v, f w := by
      intro f
      have hu : u ∈ (Finset.univ : Finset V) := mem_univ u
      have hv : v ∈ (Finset.univ : Finset V).erase u := by simp [huv.symm]
      rw [← Finset.add_sum_erase Finset.univ f hu,
        ← Finset.add_sum_erase (Finset.univ.erase u) f hv]
      omega
    rw [hsplit (fun w ↦ (if w = u ∨ w = v then gossipState calls u ∪ gossipState calls v
          else gossipState calls w).card),
        hsplit (fun w ↦ (gossipState calls w).card)]
    have hrest :
        (∑ w ∈ (Finset.univ.erase u).erase v,
          (if w = u ∨ w = v then gossipState calls u ∪ gossipState calls v
            else gossipState calls w).card) =
        ∑ w ∈ (Finset.univ.erase u).erase v, (gossipState calls w).card := by
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      simp only [mem_erase] at hw
      have hwu : w ≠ u := hw.2.1
      have hwv : w ≠ v := hw.1
      simp [hwu, hwv]
    rw [hrest]
    simp only [true_or, or_true, ↓reduceIte]
    have hu_card : (gossipState calls u ∪ gossipState calls v).card =
        (gossipState calls u).card + (gossipState calls v \ gossipState calls u).card := by
      rw [← card_union_of_disjoint disjoint_sdiff, union_sdiff_self_eq_union]
    have hv_card : (gossipState calls u ∪ gossipState calls v).card =
        (gossipState calls v).card + (gossipState calls u \ gossipState calls v).card := by
      rw [union_comm, ← card_union_of_disjoint disjoint_sdiff, union_sdiff_self_eq_union]
    omega

/-- **Lemma 2 (`main.tex:65-67`)**: In any call `e` appended to a schedule `prev` of length $t - 1$,
at most $t + 1 = \text{prev.length} + 2$ pieces of news are communicated in call `e` (and at most
$t + 1$ total distinct items of news are known by the participants of `e`). -/
theorem stepGossipGain_le_length_add_two (prev : List (Sym2 V)) (e : Sym2 V) :
    stepGossipGain (gossipState prev) e ≤ prev.length + 2 := by
  induction e using Sym2.ind with
  | _ u v =>
    have h1 : stepGossipGain (gossipState prev) s(u, v) ≤
        (gossipState prev u ∪ gossipState prev v).card :=
      stepGossipGain_mk_le_card_union (gossipState prev) u v
    have h2 : gossipState prev u ∪ gossipState prev v =
        gossipState (prev ++ [s(u, v)]) u := by
      rw [gossipState_concat, gossipStep_mk_left]
    rw [h2] at h1
    have h3 := card_gossipState_le_length_add_one (prev ++ [s(u, v)]) u
    simp only [List.length_append, List.length_singleton] at h3
    exact h1.trans h3

/-- **Lemma 2 indexed form (`main.tex:65-67`)**: At most $t + 1$ pieces of news are communicated
in the $t$-th call $e_t$ (at 0-based index `idx : Fin calls.length`, where $t = \text{idx} + 1$). -/
theorem stepGossipGain_prefix_le (calls : List (Sym2 V)) (idx : Fin calls.length) :
    stepGossipGain (gossipState (calls.take idx)) calls[idx] ≤ (idx : ℕ) + 2 := by
  have h := stepGossipGain_le_length_add_two (calls.take idx) calls[idx]
  simpa [Nat.min_eq_left (le_of_lt idx.isLt)] using h

/-- Summing Lemma 2 over $t = 1, \dots, m$ yields $N \le n + \sum_{t=1}^m (t + 1)$
(`main.tex:73`). -/
theorem totalGossip_le_add_sum_Icc [Fintype V] (calls : List (Sym2 V)) :
    totalGossip calls ≤ Fintype.card V + ∑ t ∈ Finset.Icc 1 calls.length, (t + 1) := by
  induction calls using List.reverseRecOn with
  | nil => simp
  | append_singleton prev e ih =>
    induction e using Sym2.ind with
    | _ u v =>
      simp only [List.length_append, List.length_singleton]
      rw [Finset.sum_Icc_succ_top (by omega)]
      by_cases hdiag : (s(u, v) : Sym2 V).IsDiag
      · rw [Sym2.mk_isDiag_iff] at hdiag
        subst hdiag
        have hsame : totalGossip (prev ++ [s(u, u)]) = totalGossip prev := by
          rw [totalGossip_def, totalGossip_def, gossipState_concat]
          congr 1 with v
          rw [gossipStep_diag]
        rw [hsame]
        omega
      · rw [totalGossip_append_singleton_eq prev hdiag]
        have hstep := stepGossipGain_le_length_add_two prev s(u, v)
        omega

end CaseSmallM

end Papers.arxiv_2506_17804
