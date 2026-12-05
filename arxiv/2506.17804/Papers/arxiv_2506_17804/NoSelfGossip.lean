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

public import Papers.arxiv_2506_17804.SelfGossip

/-!
# Section 2.3 (Part 2) — No Don Hears Her Own Gossip (Lemma 3)

This module formalizes Lemma 3 and the minimal-counterexample reduction from Section 2.3
(`main.tex:77-91`) of Kada K. Williams, *Greedy Gossiping* (`arXiv:2506.17804v1`):

1. **Lemma 3 (Baker–Shostak reduction, `main.tex:77-87`)**:
   - `Papers.arxiv_2506_17804.SimulatesWithout`: proxy-carrier simulation invariant tracking a
     valid call sequence on $V \setminus \{v^*\}$ that preserves all gossip transmissions among
     $V \setminus \{v^*\}$ while a proxy don $c \neq v^*$ holds $(K_t(v^*) \setminus \{v^*\})$.
   - `Papers.arxiv_2506_17804.exists_simulatesWithout_of_hearsOwnGossip`: **Lemma 3
     (`main.tex:77-87`)**, showing that if $v^*$ hears her own gossip in a valid schedule `calls`,
     there is a valid schedule `L` not involving $v^*$ of length at most `calls.length - 2` in
     which all other dons communicate at least as much.
2. **Subtype projection and minimal counterexample reduction (`main.tex:89-91`)**:
   - `Papers.arxiv_2506_17804.exists_subtype_callSeq_of_hearsOwnGossip`: projection of `L` to the
     $n$-don vertex subtype `{u : V // u ≠ v_star}` with total gossip drop at most $2n + 1$.
   - `Papers.arxiv_2506_17804.exists_smaller_counterexample_of_hearsOwnGossip`: deduction that
     any counterexample to Theorem 1 on $n + 1$ dons ($n \ge 2$) in which some don hears her own
     gossip yields a counterexample on $n$ dons with $2$ fewer calls.

## Main declarations

- `Papers.arxiv_2506_17804.SimulatesWithout`,
  `Papers.arxiv_2506_17804.exists_simulatesWithout_of_hearsOwnGossip`,
  `Papers.arxiv_2506_17804.exists_subtype_callSeq_of_hearsOwnGossip`,
  `Papers.arxiv_2506_17804.exists_smaller_counterexample_of_hearsOwnGossip`

## Source correspondence

- `main.tex`, Section 2.3, Lemma 3 (lines 77--91).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_17804

open Finset SimpleGraph

variable {V : Type*}

/-! ### Section 2.3 — Lemma 3 (Baker–Shostak Reduction, `main.tex:77-91`) -/

section BakerShostak

/-- Mapping a call sequence along an injective vertex map preserves `IsValidCallSeq`. -/
lemma isValidCallSeq_map_sym2Map_iff {U : Type*} {f : U → V}
    (hinj : Function.Injective f) (L_sub : List (Sym2 U)) :
    IsValidCallSeq (L_sub.map (Sym2.map f)) ↔ IsValidCallSeq L_sub := by
  simp only [isValidCallSeq_iff, List.mem_map]
  constructor
  · intro h e he
    have hmap := h (Sym2.map f e) ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | _ a b =>
      simpa [Sym2.mk_isDiag_iff, hinj.eq_iff] using hmap
  · rintro h _ ⟨e, he, rfl⟩
    have he_nd := h e he
    induction e using Sym2.ind with
    | _ a b =>
      simpa [Sym2.mk_isDiag_iff, hinj.eq_iff] using he_nd

variable [DecidableEq V]

private lemma erase_union_distrib (s t : Finset V) (a : V) :
    (s ∪ t).erase a = s.erase a ∪ t.erase a := by
  ext x
  simp [and_or_left]

/-- If participant `v_star` does not appear in any call of `calls`, then `v_star` only knows her
own gossip after `calls`. -/
lemma gossipState_eq_singleton_of_forall_not_mem {calls : List (Sym2 V)} {v_star : V}
    (hno : ∀ e ∈ calls, v_star ∉ e) :
    gossipState calls v_star = {v_star} := by
  induction calls using List.reverseRecOn with
  | nil => exact gossipState_nil v_star
  | append_singleton prev e ih =>
    rw [gossipState_concat,
      gossipStep_of_not_mem _ (hno e (List.mem_append_right _ (List.mem_singleton_self e)))]
    exact ih fun e' he' ↦ hno e' (List.mem_append_left _ he')

/-- Proxy-carrier simulation invariant for the Baker–Shostak reduction (`main.tex:81-87`):
`SimulatesWithout v_star calls L c` states that `L` is a valid call schedule not involving `v_star`,
`c ≠ v_star` is the current proxy don for `v_star`, every don `u ≠ v_star` knows in `L` at least
all non-`v_star` gossips that `u` knows in `calls`, and the proxy `c` knows in `L` at least all
non-`v_star` gossips that `v_star` knows in `calls`. -/
def SimulatesWithout (v_star : V) (calls L : List (Sym2 V)) (c : V) : Prop :=
  IsValidCallSeq L ∧
    (∀ e ∈ L, v_star ∉ e) ∧
    c ≠ v_star ∧
    (∀ u, u ≠ v_star → (gossipState calls u).erase v_star ⊆ gossipState L u) ∧
    (gossipState calls v_star).erase v_star ⊆ gossipState L c

lemma simulatesWithout_def (v_star : V) (calls L : List (Sym2 V)) (c : V) :
    SimulatesWithout v_star calls L c =
      (IsValidCallSeq L ∧
        (∀ e ∈ L, v_star ∉ e) ∧
        c ≠ v_star ∧
        (∀ u, u ≠ v_star → (gossipState calls u).erase v_star ⊆ gossipState L u) ∧
        (gossipState calls v_star).erase v_star ⊆ gossipState L c) := by rfl

lemma simulatesWithout_iff (v_star : V) (calls L : List (Sym2 V)) (c : V) :
    SimulatesWithout v_star calls L c ↔
      IsValidCallSeq L ∧
        (∀ e ∈ L, v_star ∉ e) ∧
        c ≠ v_star ∧
        (∀ u, u ≠ v_star → (gossipState calls u).erase v_star ⊆ gossipState L u) ∧
        (gossipState calls v_star).erase v_star ⊆ gossipState L c := by rfl

/-- Sparing the very first call of `v_star`: if `v_star` has not appeared in `calls`, then
`calls` itself simulates `calls ++ [s(v_star, u)]` with proxy `u ≠ v_star`. -/
lemma simulatesWithout_of_forall_not_mem_append {calls : List (Sym2 V)} {v_star u : V}
    (hvalid : IsValidCallSeq calls) (hno : ∀ e ∈ calls, v_star ∉ e) (hu : u ≠ v_star) :
    SimulatesWithout v_star (calls ++ [s(v_star, u)]) calls u := by
  have hv_state : gossipState calls v_star = {v_star} :=
    gossipState_eq_singleton_of_forall_not_mem hno
  refine ⟨hvalid, hno, hu, ?_, ?_⟩
  · intro w hw
    rw [gossipState_concat, gossipStep_mk]
    split_ifs with hmem
    · rcases hmem with h1 | rfl
      · exact absurd h1 hw
      · rw [hv_state]
        intro x hx
        rw [mem_erase, mem_union, mem_singleton] at hx
        exact hx.2.resolve_left hx.1
    · exact erase_subset v_star (gossipState calls w)
  · rw [gossipState_concat, gossipStep_mk]
    simp only [true_or, ↓reduceIte, hv_state]
    intro x hx
    rw [mem_erase, mem_union, mem_singleton] at hx
    exact hx.2.resolve_left hx.1

/-- Keeping a call `s(x, y)` that does not involve `v_star` preserves `SimulatesWithout` with the
same proxy `c`. -/
lemma SimulatesWithout.append_nonincident_keep {v_star : V} {calls L : List (Sym2 V)} {c x y : V}
    (h : SimulatesWithout v_star calls L c) (hxy : x ≠ y) (hx : x ≠ v_star) (hy : y ≠ v_star) :
    SimulatesWithout v_star (calls ++ [s(x, y)]) (L ++ [s(x, y)]) c := by
  rcases h with ⟨hL_valid, hL_no, hc, hsub_u, hsub_v⟩
  have hvalid' : IsValidCallSeq (L ++ [s(x, y)]) := by
    rw [isValidCallSeq_iff] at hL_valid ⊢
    intro e he
    rcases List.mem_append.mp he with heL | he_single
    · exact hL_valid e heL
    · rw [List.mem_singleton] at he_single
      subst he_single
      simpa [Sym2.mk_isDiag_iff] using hxy
  have hno' : ∀ e ∈ L ++ [s(x, y)], v_star ∉ e := by
    intro e he
    rcases List.mem_append.mp he with heL | he_single
    · exact hL_no e heL
    · rw [List.mem_singleton] at he_single
      subst he_single
      simp [hx.symm, hy.symm]
  refine ⟨hvalid', hno', hc, ?_, ?_⟩
  · intro u hu
    rw [gossipState_concat, gossipState_concat, gossipStep_mk, gossipStep_mk]
    split_ifs with hu_xy
    · rw [erase_union_distrib]
      exact union_subset_union (hsub_u x hx) (hsub_u y hy)
    · exact hsub_u u hu
  · have hv_not : v_star ∉ s(x, y) := by simp [hx.symm, hy.symm]
    rw [gossipState_concat, gossipStep_of_not_mem _ hv_not, gossipState_concat]
    exact hsub_v.trans (subset_gossipStep (gossipState L) s(x, y) c)

/-- Keeping a call `s(c, c')` from the current proxy `c` to `c' ≠ v_star` advances the proxy from
`c` to `c'`. -/
lemma SimulatesWithout.append_nonincident_step {v_star : V} {calls L : List (Sym2 V)} {c c' : V}
    (h : SimulatesWithout v_star calls L c) (hcc' : c ≠ c') (hc' : c' ≠ v_star) :
    SimulatesWithout v_star (calls ++ [s(c, c')]) (L ++ [s(c, c')]) c' := by
  have hkeep := h.append_nonincident_keep hcc' h.2.2.1 hc'
  rcases h with ⟨_, _, hc, _, hsub_v⟩
  refine ⟨hkeep.1, hkeep.2.1, hc', hkeep.2.2.2.1, ?_⟩
  have hv_not : v_star ∉ s(c, c') := by simp [hc.symm, hc'.symm]
  rw [gossipState_concat, gossipStep_of_not_mem _ hv_not, gossipState_concat, gossipStep_mk]
  simp only [or_true, ↓reduceIte]
  exact hsub_v.trans subset_union_left

/-- Sparing a call `s(v_star, c)` between `v_star` and her current proxy `c` (`main.tex:86`):
`L` itself simulates `calls ++ [s(v_star, c)]` with the same proxy `c` and zero added calls. -/
lemma SimulatesWithout.append_incident_same {v_star : V} {calls L : List (Sym2 V)} {c : V}
    (h : SimulatesWithout v_star calls L c) :
    SimulatesWithout v_star (calls ++ [s(v_star, c)]) L c := by
  rcases h with ⟨hL_valid, hL_no, hc, hsub_u, hsub_v⟩
  refine ⟨hL_valid, hL_no, hc, ?_, ?_⟩
  · intro u hu
    rw [gossipState_concat, gossipStep_mk]
    split_ifs with hu_vc
    · rcases hu_vc with rfl | rfl
      · exact absurd rfl hu
      · rw [erase_union_distrib]
        exact union_subset hsub_v (hsub_u u hu)
    · exact hsub_u u hu
  · rw [gossipState_concat, gossipStep_mk]
    simp only [true_or, ↓reduceIte, erase_union_distrib]
    exact union_subset hsub_v (hsub_u c hc)

/-- Replacing a call `s(v_star, u)` ($u \neq c$) by `s(c, u)` allows either keeping proxy `c`
(`main.tex:85`) or moving proxy to `u` (`main.tex:82`). -/
lemma SimulatesWithout.append_incident_ne {v_star : V} {calls L : List (Sym2 V)} {c u : V}
    (h : SimulatesWithout v_star calls L c) (hu : u ≠ v_star) (hcu : c ≠ u) :
    SimulatesWithout v_star (calls ++ [s(v_star, u)]) (L ++ [s(c, u)]) c ∧
      SimulatesWithout v_star (calls ++ [s(v_star, u)]) (L ++ [s(c, u)]) u := by
  rcases h with ⟨hL_valid, hL_no, hc, hsub_u, hsub_v⟩
  have hvalid' : IsValidCallSeq (L ++ [s(c, u)]) := by
    rw [isValidCallSeq_iff] at hL_valid ⊢
    intro e he
    rcases List.mem_append.mp he with heL | he_single
    · exact hL_valid e heL
    · rw [List.mem_singleton] at he_single
      subst he_single
      simpa [Sym2.mk_isDiag_iff] using hcu
  have hno' : ∀ e ∈ L ++ [s(c, u)], v_star ∉ e := by
    intro e he
    rcases List.mem_append.mp he with heL | he_single
    · exact hL_no e heL
    · rw [List.mem_singleton] at he_single
      subst he_single
      simp [hc.symm, hu.symm]
  have husers : ∀ w, w ≠ v_star →
      (gossipState (calls ++ [s(v_star, u)]) w).erase v_star ⊆
        gossipState (L ++ [s(c, u)]) w := by
    intro w hw
    rw [gossipState_concat, gossipState_concat]
    by_cases hwu : w = u
    · subst hwu
      rw [gossipStep_mk, gossipStep_mk]
      simp only [or_true, ↓reduceIte, erase_union_distrib]
      exact union_subset_union hsub_v (hsub_u w hw)
    · have hnot : w ∉ s(v_star, u) := by simp [hw, hwu]
      rw [gossipStep_of_not_mem _ hnot]
      exact (hsub_u w hw).trans (subset_gossipStep (gossipState L) s(c, u) w)
  have hv_sub_c :
      (gossipState (calls ++ [s(v_star, u)]) v_star).erase v_star ⊆
        gossipState (L ++ [s(c, u)]) c := by
    rw [gossipState_concat, gossipState_concat, gossipStep_mk, gossipStep_mk]
    simp only [true_or, ↓reduceIte, erase_union_distrib]
    exact union_subset_union hsub_v (hsub_u u hu)
  have hv_sub_u :
      (gossipState (calls ++ [s(v_star, u)]) v_star).erase v_star ⊆
        gossipState (L ++ [s(c, u)]) u := by
    rw [gossipState_concat, gossipState_concat, gossipStep_mk, gossipStep_mk]
    simp only [true_or, or_true, ↓reduceIte, erase_union_distrib]
    exact union_subset_union hsub_v (hsub_u u hu)
  exact ⟨⟨hvalid', hno', hc, husers, hv_sub_c⟩, ⟨hvalid', hno', hu, husers, hv_sub_u⟩⟩

/-- Appending any call `s(v_star, u)` ($u \neq v^*$) can be simulated with at most 1 added call
while moving the proxy to `u`. -/
lemma SimulatesWithout.exists_append_incident_move {v_star : V} {calls L : List (Sym2 V)} {c u : V}
    (h : SimulatesWithout v_star calls L c) (hu : u ≠ v_star) :
    ∃ L', L'.length ≤ L.length + 1 ∧
      SimulatesWithout v_star (calls ++ [s(v_star, u)]) L' u := by
  by_cases hcu : c = u
  · subst hcu
    exact ⟨L, by omega, h.append_incident_same⟩
  · exact ⟨L ++ [s(c, u)], by simp, (h.append_incident_ne hu hcu).2⟩

/-- Appending any single valid call `e` can be simulated with at most 1 added call while keeping the
same proxy `c`. -/
lemma SimulatesWithout.exists_append_single_keep {v_star : V} {calls L : List (Sym2 V)} {c : V}
    (h : SimulatesWithout v_star calls L c) {e : Sym2 V} (he : ¬ e.IsDiag) :
    ∃ L', L'.length ≤ L.length + 1 ∧
      SimulatesWithout v_star (calls ++ [e]) L' c := by
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : x ≠ y := by simpa [Sym2.mk_isDiag_iff] using he
    by_cases hx : x = v_star
    · subst hx
      have hy : y ≠ x := hxy.symm
      by_cases hcy : c = y
      · subst hcy
        exact ⟨L, by omega, h.append_incident_same⟩
      · exact ⟨L ++ [s(c, y)], by simp, (h.append_incident_ne hy hcy).1⟩
    · by_cases hy : y = v_star
      · subst hy
        rw [Sym2.eq_swap]
        by_cases hcx : c = x
        · subst hcx
          exact ⟨L, by omega, h.append_incident_same⟩
        · exact ⟨L ++ [s(c, x)], by simp, (h.append_incident_ne hx hcx).1⟩
      · exact ⟨L ++ [s(x, y)], by simp, h.append_nonincident_keep hxy hx hy⟩

/-- Extending `SimulatesWithout` across any valid call list `xs` while keeping proxy `c`. -/
lemma SimulatesWithout.exists_append_list_keep {v_star : V} {calls L : List (Sym2 V)} {c : V}
    (h : SimulatesWithout v_star calls L c) {xs : List (Sym2 V)} (hxs : IsValidCallSeq xs) :
    ∃ L', L'.length ≤ L.length + xs.length ∧
      SimulatesWithout v_star (calls ++ xs) L' c := by
  induction xs using List.reverseRecOn with
  | nil =>
    exact ⟨L, by simp, by simpa using h⟩
  | append_singleton prev e ih =>
    have hprev : IsValidCallSeq prev := by
      rw [isValidCallSeq_iff] at hxs ⊢
      intro e' he'
      exact hxs e' (List.mem_append_left _ he')
    have he : ¬ e.IsDiag :=
      (isValidCallSeq_iff _).mp hxs e (List.mem_append_right _ (List.mem_singleton_self e))
    rcases ih hprev with ⟨L₁, hL₁_len, hL₁_sim⟩
    rcases hL₁_sim.exists_append_single_keep he with ⟨L₂, hL₂_len, hL₂_sim⟩
    rw [← List.append_assoc]
    exact ⟨L₂, by simp; omega, hL₂_sim⟩

/-- For any valid call schedule `pre`, either `v_star` never participates in `pre`, or `pre` can be
simulated without `v_star` using at most `pre.length - 1` calls (`main.tex:82`). -/
lemma forall_not_mem_or_exists_simulatesWithout {pre : List (Sym2 V)} (hvalid : IsValidCallSeq pre)
    (v_star : V) :
    (∀ e ∈ pre, v_star ∉ e) ∨
      ∃ L c, L.length + 1 ≤ pre.length ∧ SimulatesWithout v_star pre L c := by
  induction pre using List.reverseRecOn with
  | nil =>
    exact Or.inl (by simp)
  | append_singleton init e ih =>
    have hinit : IsValidCallSeq init := by
      rw [isValidCallSeq_iff] at hvalid ⊢
      intro e' he'
      exact hvalid e' (List.mem_append_left _ he')
    have he : ¬ e.IsDiag :=
      (isValidCallSeq_iff _).mp hvalid e (List.mem_append_right _ (List.mem_singleton_self e))
    rcases ih hinit with hno | ⟨L₀, c₀, hlen₀, hsim₀⟩
    · by_cases hve : v_star ∈ e
      · induction e using Sym2.ind with
        | _ x y =>
          have hxy : x ≠ y := by simpa [Sym2.mk_isDiag_iff] using he
          simp only [Sym2.mem_iff] at hve
          rcases hve with rfl | rfl
          · exact Or.inr ⟨init, y, by simp,
              simulatesWithout_of_forall_not_mem_append hinit hno hxy.symm⟩
          · rw [Sym2.eq_swap]
            exact Or.inr ⟨init, x, by simp,
              simulatesWithout_of_forall_not_mem_append hinit hno hxy⟩
      · refine Or.inl fun e' he' ↦ ?_
        rcases List.mem_append.mp he' with he_init | he_single
        · exact hno e' he_init
        · rw [List.mem_singleton] at he_single
          subst he_single
          exact hve
    · rcases hsim₀.exists_append_single_keep he with ⟨L₁, hlen₁, hsim₁⟩
      exact Or.inr ⟨L₁, c₀, by simp; omega, hsim₁⟩

/-- For any valid prefix `pre` followed by a call `s(v_star, w₁)` ($w_1 \neq v^*$), we can simulate
`pre ++ [s(v_star, w₁)]` without `v_star` using at most `pre.length` calls (sparing 1 call) and
leaving the proxy at `w₁`. -/
lemma exists_simulatesWithout_append_incident {pre : List (Sym2 V)} (hvalid : IsValidCallSeq pre)
    {v_star w₁ : V} (hw₁ : w₁ ≠ v_star) :
    ∃ L, L.length ≤ pre.length ∧
      SimulatesWithout v_star (pre ++ [s(v_star, w₁)]) L w₁ := by
  rcases forall_not_mem_or_exists_simulatesWithout hvalid v_star with hno | ⟨L₀, c₀, hlen₀, hsim₀⟩
  · exact ⟨pre, le_refl _, simulatesWithout_of_forall_not_mem_append hvalid hno hw₁⟩
  · rcases hsim₀.exists_append_incident_move hw₁ with ⟨L₁, hlen₁, hsim₁⟩
    exact ⟨L₁, by omega, hsim₁⟩

private lemma take_succ_eq_take_append_drop_append_getElem {α : Type*} (xs : List α)
    {a b : ℕ} (hab : a ≤ b) (hb : b < xs.length) :
    xs.take (b + 1) = xs.take a ++ ((xs.take b).drop a ++ [xs[b]]) := by
  have h1 : xs.take a = (xs.take b).take a := by
    rw [List.take_take, Nat.min_eq_left hab]
  rw [h1, ← List.append_assoc, List.take_append_drop, List.take_add_one,
    List.getElem?_eq_getElem hb, Option.toList_some]

/-- **Lemma 3 (`main.tex:77-87`)**: If `v_star` hears her own gossip in a valid call sequence
`calls`, then there exist a valid call sequence `L` not involving `v_star` and a proxy `c ≠ v_star`
with `L.length + 2 ≤ calls.length` such that `SimulatesWithout v_star calls L c`. -/
theorem exists_simulatesWithout_of_hearsOwnGossip {calls : List (Sym2 V)}
    (hvalid : IsValidCallSeq calls) {v_star : V} (hself : HearsOwnGossip calls v_star) :
    ∃ L c, L.length + 2 ≤ calls.length ∧ SimulatesWithout v_star calls L c := by
  rw [hearsOwnGossip_iff] at hself
  rcases hself with ⟨j, hj, w, t, hw0, hwk, hmono, hne, hedge⟩
  have hcycle : ∀ (r : ℕ) (hr : r ≤ j),
      (∃ L c, L.length + 2 ≤ (t ⟨r, by omega⟩ : ℕ) + 1 ∧
        SimulatesWithout v_star (calls.take ((t ⟨r, by omega⟩ : ℕ) + 1)) L c) ∨
        (w ⟨r + 1, by omega⟩ ≠ v_star ∧
          ∃ L, L.length + 1 ≤ (t ⟨r, by omega⟩ : ℕ) + 1 ∧
            SimulatesWithout v_star
              (calls.take ((t ⟨r, by omega⟩ : ℕ) + 1)) L (w ⟨r + 1, by omega⟩)) := by
    intro r
    induction r with
    | zero =>
      intro hr
      right
      have hw1 : w ⟨1, by omega⟩ ≠ v_star := by
        have h0 := hne 0
        simpa [hw0] using h0.symm
      refine ⟨hw1, ?_⟩
      let t0 : Fin (j + 1) := ⟨0, by omega⟩
      have h0_lt : (t t0 : ℕ) < calls.length := (t t0).isLt
      have htake0 : calls.take ((t t0 : ℕ) + 1) = calls.take (t t0) ++ [calls[t t0]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem h0_lt, Option.toList_some]
        rfl
      have hedge0 : calls[t t0] = s(v_star, w ⟨1, by omega⟩) := by
        have h0 := hedge t0
        have hw0' : w t0.castSucc = v_star := hw0
        have hw1' : w t0.succ = w ⟨1, by omega⟩ := rfl
        rw [h0, hw0', hw1']
      have hvalid_pre : IsValidCallSeq (calls.take (t t0)) := hvalid.take _
      have hlen_pre : (calls.take (t t0)).length = (t t0 : ℕ) :=
        List.length_take_of_le (le_of_lt h0_lt)
      rcases exists_simulatesWithout_append_incident hvalid_pre hw1 with ⟨L, hlen, hsim⟩
      rw [hlen_pre] at hlen
      refine ⟨L, Nat.add_le_add_right hlen 1, ?_⟩
      change SimulatesWithout v_star (calls.take ((t t0 : ℕ) + 1)) L (w ⟨1, by omega⟩)
      rw [htake0, hedge0]
      exact hsim
    | succ r ih =>
      intro hr
      have hr_le : r ≤ j := by omega
      have hlt_t : (t ⟨r, by omega⟩ : ℕ) < (t ⟨r + 1, by omega⟩ : ℕ) := by
        have hlt : (⟨r, by omega⟩ : Fin (j + 1)) < ⟨r + 1, by omega⟩ := by
          rw [Fin.lt_def]; dsimp; omega
        exact Fin.lt_def.mp (hmono hlt)
      have hkr_le : (t ⟨r, by omega⟩ : ℕ) + 1 ≤ (t ⟨r + 1, by omega⟩ : ℕ) := by omega
      have ht1_lt : (t ⟨r + 1, by omega⟩ : ℕ) < calls.length := (t ⟨r + 1, by omega⟩).isLt
      let mid := (calls.take (t ⟨r + 1, by omega⟩)).drop ((t ⟨r, by omega⟩ : ℕ) + 1)
      have hmid_len : mid.length = (t ⟨r + 1, by omega⟩ : ℕ) - ((t ⟨r, by omega⟩ : ℕ) + 1) := by
        simp [mid, List.length_take_of_le (le_of_lt ht1_lt)]
      have hmid_valid : IsValidCallSeq mid := by
        rw [isValidCallSeq_iff]
        intro e he
        exact (isValidCallSeq_iff _).mp (hvalid.take _) e (List.mem_of_mem_drop he)
      have hsplit :
          calls.take ((t ⟨r + 1, by omega⟩ : ℕ) + 1) =
            calls.take ((t ⟨r, by omega⟩ : ℕ) + 1) ++ (mid ++ [calls[t ⟨r + 1, by omega⟩]]) :=
        take_succ_eq_take_append_drop_append_getElem calls hkr_le ht1_lt
      rcases ih hr_le with ⟨L₀, c₀, hlen₀, hsim₀⟩ | ⟨hwr1, L₀, hlen₀, hsim₀⟩
      · left
        have htail_valid : IsValidCallSeq (mid ++ [calls[t ⟨r + 1, by omega⟩]]) := by
          rw [isValidCallSeq_iff]
          intro e he
          rcases List.mem_append.mp he with he_mid | he_last
          · exact (isValidCallSeq_iff _).mp hmid_valid e he_mid
          · rw [List.mem_singleton] at he_last
            subst he_last
            exact (isValidCallSeq_iff _).mp hvalid _ (List.getElem_mem ht1_lt)
        rcases hsim₀.exists_append_list_keep htail_valid with ⟨L₁, hlen₁, hsim₁⟩
        rw [← hsplit] at hsim₁
        refine ⟨L₁, c₀, ?_, hsim₁⟩
        simp only [List.length_append, List.length_singleton, hmid_len] at hlen₁
        omega
      · rcases hsim₀.exists_append_list_keep hmid_valid with ⟨L₁, hlen₁, hsim₁⟩
        have hedge_r1 :
            calls[t ⟨r + 1, by omega⟩] = s(w ⟨r + 1, by omega⟩, w ⟨r + 1 + 1, by omega⟩) :=
          hedge ⟨r + 1, by omega⟩
        have hwr_ne : w ⟨r + 1, by omega⟩ ≠ w ⟨r + 1 + 1, by omega⟩ := hne ⟨r + 1, by omega⟩
        rw [hmid_len] at hlen₁
        by_cases hwr2 : w ⟨r + 1 + 1, by omega⟩ = v_star
        · left
          have hsim₂ :
              SimulatesWithout v_star
                ((calls.take ((t ⟨r, by omega⟩ : ℕ) + 1) ++ mid) ++
                  [calls[t ⟨r + 1, by omega⟩]]) L₁ (w ⟨r + 1, by omega⟩) := by
            rw [hedge_r1, hwr2, Sym2.eq_swap]
            exact hsim₁.append_incident_same
          rw [List.append_assoc, ← hsplit] at hsim₂
          exact ⟨L₁, w ⟨r + 1, by omega⟩, by omega, hsim₂⟩
        · right
          refine ⟨hwr2, L₁ ++ [s(w ⟨r + 1, by omega⟩, w ⟨r + 1 + 1, by omega⟩)], ?_, ?_⟩
          · simp only [List.length_append, List.length_singleton]
            omega
          · rw [hsplit, ← List.append_assoc, hedge_r1]
            exact hsim₁.append_nonincident_step hwr_ne hwr2
  rcases hcycle j (le_refl j) with ⟨L₀, c₀, hlen₀, hsim₀⟩ | ⟨hw_last_ne, _⟩
  · let kj := (t ⟨j, by omega⟩ : ℕ) + 1
    have hkj_le : kj ≤ calls.length := (t ⟨j, by omega⟩).isLt
    have hsuf_valid : IsValidCallSeq (calls.drop kj) := by
      rw [isValidCallSeq_iff]
      intro e he
      exact (isValidCallSeq_iff _).mp hvalid e (List.mem_of_mem_drop he)
    rcases hsim₀.exists_append_list_keep hsuf_valid with ⟨L, hlen, hsim⟩
    rw [List.take_append_drop] at hsim
    have hsuf_len : (calls.drop kj).length = calls.length - kj := List.length_drop
    exact ⟨L, c₀, by omega, hsim⟩
  · exact absurd hwk hw_last_ne

/-- Mapping a call sequence along an injective vertex map commutes with `gossipState`. -/
lemma mem_gossipState_map_sym2Map_iff {U : Type*} [DecidableEq U] {f : U → V}
    (hinj : Function.Injective f) (L_sub : List (Sym2 U)) (x y : U) :
    f x ∈ gossipState (L_sub.map (Sym2.map f)) (f y) ↔ x ∈ gossipState L_sub y := by
  revert y
  induction L_sub using List.reverseRecOn with
  | nil =>
    intro y
    simp [hinj.eq_iff]
  | append_singleton prev e ih =>
    intro y
    induction e using Sym2.ind with
    | _ a b =>
      simp only [List.map_append, List.map_singleton, Sym2.map_mk, gossipState_concat,
        gossipStep_mk, hinj.eq_iff]
      split_ifs with h
      · simp [ih a, ih b]
      · exact ih y

/-- Lifting a valid call sequence `L` not involving `v_star` to the subtype
`{u : V // u ≠ v_star}`. -/
lemma exists_subtype_callSeq_of_simulatesWithout {calls L : List (Sym2 V)} {v_star c : V}
    (hsim : SimulatesWithout v_star calls L c) :
    ∃ L_sub : List (Sym2 {u : V // u ≠ v_star}),
      L_sub.length = L.length ∧
        IsValidCallSeq L_sub ∧
        ∀ x y : {u : V // u ≠ v_star},
          (x : V) ∈ gossipState calls (y : V) → x ∈ gossipState L_sub y := by
  rcases hsim with ⟨hL_valid, hL_no, hc, hsub_u, hsub_v⟩
  have hP : ∀ e ∈ L, ∀ a ∈ e, a ≠ v_star := by
    intro e he a ha h
    exact hL_no e he (h ▸ ha)
  let L_sub : List (Sym2 {u : V // u ≠ v_star}) :=
    L.pmap (fun e he ↦ e.pmap Subtype.mk he) hP
  have hmap : L_sub.map (Sym2.map Subtype.val) = L := by
    dsimp [L_sub]
    clear hL_valid hL_no hsub_u hsub_v
    induction L with
    | nil => rfl
    | cons e rest ih =>
      simp only [List.pmap, List.map_cons, Sym2.pmap_subtype_map_subtypeVal]
      congr 1
      exact ih fun e' he' ↦ hP e' (List.mem_cons_of_mem e he')
  have hinj : Function.Injective (Subtype.val : {u : V // u ≠ v_star} → V) :=
    Subtype.val_injective
  refine ⟨L_sub, List.length_pmap, ?_, ?_⟩
  · rw [← isValidCallSeq_map_sym2Map_iff hinj, hmap]
    exact hL_valid
  · intro x y hxy
    rw [← mem_gossipState_map_sym2Map_iff hinj, hmap]
    exact hsub_u (y : V) y.2 (mem_erase.mpr ⟨x.2, hxy⟩)

private lemma map_univ_subtype_ne [Fintype V] (v_star : V) :
    (Finset.univ : Finset {u : V // u ≠ v_star}).map (Function.Embedding.subtype _) =
      (Finset.univ : Finset V).erase v_star := by
  ext x
  simp

private lemma card_subtype_ne [Fintype V] (v_star : V) :
    Fintype.card {u : V // u ≠ v_star} + 1 = Fintype.card V := by
  have h1 := congrArg Finset.card (map_univ_subtype_ne v_star)
  rw [Finset.card_map, Finset.card_univ] at h1
  rw [h1, Finset.card_erase_add_one (Finset.mem_univ v_star), Finset.card_univ]

/-- **Lemma 3 on the $n$-don subtype (`main.tex:77-90`)**: If `v_star` hears her own gossip in a
valid schedule `calls`, there is a valid schedule `L_sub` on `{u : V // u ≠ v_star}` of length at
most `calls.length - 2` in which every pair of remaining dons communicates at least as much as in
`calls`, and the total gossip drops by at most $2n + 1$. -/
theorem exists_subtype_callSeq_of_hearsOwnGossip [Fintype V] {calls : List (Sym2 V)}
    (hvalid : IsValidCallSeq calls) {v_star : V} (hself : HearsOwnGossip calls v_star) :
    ∃ L_sub : List (Sym2 {u : V // u ≠ v_star}),
      L_sub.length + 2 ≤ calls.length ∧
        IsValidCallSeq L_sub ∧
        (∀ x y : {u : V // u ≠ v_star},
          (x : V) ∈ gossipState calls (y : V) → x ∈ gossipState L_sub y) ∧
        totalGossip calls ≤
          totalGossip L_sub + (2 * Fintype.card {u : V // u ≠ v_star} + 1) := by
  rcases exists_simulatesWithout_of_hearsOwnGossip hvalid hself with ⟨L, c, hlen, hsim⟩
  rcases exists_subtype_callSeq_of_simulatesWithout hsim with ⟨L_sub, hlen_sub, hvalid_sub, hcomm⟩
  refine ⟨L_sub, by omega, hvalid_sub, hcomm, ?_⟩
  let emb : {u : V // u ≠ v_star} ↪ V := Function.Embedding.subtype _
  have hknown_le :
      ∀ y : {u : V // u ≠ v_star}, knownCard calls (y : V) ≤ knownCard L_sub y + 1 := by
    intro y
    have hsub : (gossipState calls (y : V)).erase v_star ⊆ (gossipState L_sub y).map emb := by
      intro x hx
      rw [mem_erase] at hx
      rw [mem_map]
      exact ⟨⟨x, hx.1⟩, hcomm ⟨x, hx.1⟩ y hx.2, rfl⟩
    have hcard_erase :
        ((gossipState calls (y : V)).erase v_star).card ≤ knownCard L_sub y := by
      have h1 := card_le_card hsub
      rw [card_map] at h1
      rwa [knownCard_def]
    have hcard_add :
        knownCard calls (y : V) ≤ ((gossipState calls (y : V)).erase v_star).card + 1 := by
      rw [knownCard_def]
      by_cases hmem : v_star ∈ gossipState calls (y : V)
      · have hins : insert v_star ((gossipState calls (y : V)).erase v_star) =
            gossipState calls (y : V) := insert_erase hmem
        have h2 := card_insert_le v_star ((gossipState calls (y : V)).erase v_star)
        rw [hins] at h2
        exact h2
      · rw [erase_eq_of_notMem hmem]
        omega
    omega
  have hv_le : knownCard calls v_star ≤ Fintype.card {u : V // u ≠ v_star} + 1 := by
    rw [card_subtype_ne v_star]
    exact knownCard_le_card calls v_star
  have hsum_split :
      totalGossip calls =
        knownCard calls v_star + ∑ y : {u : V // u ≠ v_star}, knownCard calls (y : V) := by
    rw [← sum_knownCard_eq_totalGossip, ← Finset.add_sum_erase _ _ (mem_univ v_star)]
    congr 1
    rw [← map_univ_subtype_ne v_star, Finset.sum_map]
    rfl
  have hsum_U :
      ∑ y : {u : V // u ≠ v_star}, knownCard calls (y : V) ≤
        totalGossip L_sub + Fintype.card {u : V // u ≠ v_star} := by
    have h1 :
        ∑ y : {u : V // u ≠ v_star}, knownCard calls (y : V) ≤
          ∑ y : {u : V // u ≠ v_star}, (knownCard L_sub y + 1) :=
      Finset.sum_le_sum fun y _ ↦ hknown_le y
    simp only [Finset.sum_add_distrib, sum_knownCard_eq_totalGossip, Finset.sum_const,
      card_univ, smul_eq_mul, mul_one] at h1
    exact h1
  omega

/-- Padding a valid call sequence of length $\le m$ to exact length $m$ when $|U| \ge 2$ only
increases total gossip knowledge. -/
lemma exists_padded_callSeq_of_le {U : Type*} [Fintype U] [DecidableEq U]
    (hcard : 2 ≤ Fintype.card U) {L : List (Sym2 U)} (hvalid : IsValidCallSeq L)
    {m : ℕ} (hlen : L.length ≤ m) :
    ∃ L' : List (Sym2 U),
      L'.length = m ∧ IsValidCallSeq L' ∧ totalGossip L ≤ totalGossip L' := by
  rcases Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card U) with ⟨x, y, hxy⟩
  let pad := List.replicate (m - L.length) s(x, y)
  refine ⟨L ++ pad, by simp [pad]; omega, ?_, ?_⟩
  · rw [isValidCallSeq_iff] at hvalid ⊢
    intro e he
    rcases List.mem_append.mp he with heL | he_pad
    · exact hvalid e heL
    · have he_eq : e = s(x, y) := List.eq_of_mem_replicate he_pad
      subst he_eq
      simpa [Sym2.mk_isDiag_iff] using hxy
  · rw [totalGossip_def, totalGossip_def]
    exact Finset.sum_le_sum fun u _ ↦ card_le_card (gossipState_subset_append L pad u)

/-- **Minimal counterexample reduction (`main.tex:89-91`)**: If there is a valid call schedule
`calls` of length $m \ge n + 1$ among $n + 1$ dons ($n \ge 2$) with
`totalGossip calls > optimalGossipCount (n + 1) m` in which some don `v_star` hears her own gossip,
then there is a valid call schedule `calls'` of length $m - 2$ among the $n$ dons
`{u : V // u ≠ v_star}` with `totalGossip calls' > optimalGossipCount n (m - 2)`. -/
theorem exists_smaller_counterexample_of_hearsOwnGossip [Fintype V] {n m : ℕ}
    (hn : 2 ≤ n) (hcard : Fintype.card V = n + 1) (hm : n + 1 ≤ m)
    {calls : List (Sym2 V)} (hlen : calls.length = m) (hvalid : IsValidCallSeq calls)
    {v_star : V} (hself : HearsOwnGossip calls v_star)
    (hgt : optimalGossipCount (n + 1) m < totalGossip calls) :
    ∃ calls' : List (Sym2 {u : V // u ≠ v_star}),
      calls'.length = m - 2 ∧
        IsValidCallSeq calls' ∧
        optimalGossipCount n (m - 2) < totalGossip calls' := by
  rcases exists_subtype_callSeq_of_hearsOwnGossip hvalid hself with
    ⟨L_sub, hlen_sub, hvalid_sub, _, htot_le⟩
  have hcard_U : Fintype.card {u : V // u ≠ v_star} = n := by
    have h1 := card_subtype_ne v_star
    omega
  have hcard_U_ge : 2 ≤ Fintype.card {u : V // u ≠ v_star} := by omega
  rcases exists_padded_callSeq_of_le hcard_U_ge hvalid_sub (by omega : L_sub.length ≤ m - 2) with
    ⟨calls', hlen', hvalid', htot_pad⟩
  refine ⟨calls', hlen', hvalid', ?_⟩
  rw [hcard_U] at htot_le
  have hge1 : (n + 1) - 1 ≤ m := by omega
  have hge2 : n - 1 ≤ m - 2 := by omega
  have hsub_eq : 2 * (n + 1) - 2 - m = 2 * n - 2 - (m - 2) := by omega
  have hopt_eq : optimalGossipCount (n + 1) m = optimalGossipCount n (m - 2) + (2 * n + 1) := by
    rw [optimalGossipCount_of_ge_sub_one hge1, optimalGossipCount_of_ge_sub_one hge2, hsub_eq]
    have hsq : (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) := by
      calc (n + 1) ^ 2 = (n + 1) * (n + 1) := sq (n + 1)
      _ = n * n + (2 * n + 1) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        omega
      _ = n ^ 2 + (2 * n + 1) := by rw [← sq n]
    have hsum_le : ∑ j ∈ Finset.Ico 1 (2 * n - 2 - (m - 2)), j ≤ n ^ 2 := by
      have h1 : ∑ j ∈ Finset.Ico 1 (2 * n - 2 - (m - 2)), j ≤
          ∑ _j ∈ Finset.Ico 1 (2 * n - 2 - (m - 2)), n :=
        Finset.sum_le_sum fun j hj ↦ by
          rw [Finset.mem_Ico] at hj
          omega
      simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul] at h1
      have h2 : (2 * n - 2 - (m - 2) - 1) * n ≤ n * n :=
        Nat.mul_le_mul_right n (by omega)
      have hsq_n : n ^ 2 = n * n := sq n
      omega
    omega
  omega

end BakerShostak

end Papers.arxiv_2506_17804
