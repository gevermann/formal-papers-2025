module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Goedgebeur, Jorik Jooken, Michiel
   Provoost, Carol T. Zamfirescu, "On a conjecture of Faudree and Schelp", arXiv:2506.09667,
   https://arxiv.org/abs/2506.09667v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_09667.Families

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases

/-!
# Segment and Local Gadget Splicing Infrastructure for Lemma 2 (`arXiv:2506.09667`)

This helper module provides the list-chain, simple-segment, degree-3 edge-forcing, and `Fin 13`
local gadget splicing infrastructure used in the inductive proof of Lemma 2
for `HGraph k`.

## Main declarations

* `Papers.arxiv_2506_09667.PlanarHam.consecPairs`, `IsEdgeChain`, `Seg`: list-based simple path
  segments and consecutive unordered edge pairs.
* `Papers.arxiv_2506_09667.PlanarHam.hGraph_force_consecPair`, `seg_extract_mid`,
  `consecPairs_around_unique`: degree-3 forcing and subsegment extraction lemmas.
* `Papers.arxiv_2506_09667.PlanarHam.locEquiv`, `locMap`, `locAdj`, `locChain`, `locNodup`,
  `allowedInl`, `assemble_prefix`, `assemble_sandwich`, `replace_block`: local `Fin 13` gadget
  embedding and path-splicing templates.

## Source correspondence

* Section 2.1, proof of Lemma 2 (`\label{lem:HamConnH}`, `revision.tex:353-530`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_09667.PlanarHam

open Finset Function SimpleGraph

/-! ### 1. List-Chain, Segment, and Degree-3 Forcing Infrastructure -/

/-- Unordered consecutive adjacent pairs along a vertex list. -/
@[expose] def consecPairs {α : Type*} : List α → List (Sym2 α)
  | [] | [_] => []
  | a :: b :: rest => s(a, b) :: consecPairs (b :: rest)

/-- Predicate stating that every consecutive pair in `L` is adjacent in `G`. -/
@[expose] def IsEdgeChain {V : Type*} (G : SimpleGraph V) : List V → Prop
  | [] | [_] => True
  | a :: b :: rest => G.Adj a b ∧ IsEdgeChain G (b :: rest)

lemma mem_of_mem_consecPairs {α : Type*} :
    ∀ {L : List α} {u v : α}, s(u, v) ∈ consecPairs L → u ∈ L ∧ v ∈ L
  | [], _, _, h | [_], _, _, h => by simp [consecPairs] at h
  | a :: _ :: _, _, _, h => (List.mem_cons.mp h).elim
      (fun heq ↦ by rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
      fun hr ↦ ⟨List.mem_cons_of_mem a (mem_of_mem_consecPairs hr).1,
        List.mem_cons_of_mem a (mem_of_mem_consecPairs hr).2⟩

lemma consecPairs_append_cons {α : Type*} : ∀ (l₁ : List α) (a b : α) (l₂ : List α),
    consecPairs (l₁ ++ a :: b :: l₂) =
      consecPairs (l₁ ++ [a]) ++ s(a, b) :: consecPairs (b :: l₂)
  | [], _, _, _ | [_], _, _, _ => rfl
  | x :: y :: xs, a, b, l₂ =>
    congrArg (s(x, y) :: ·) (consecPairs_append_cons (y :: xs) a b l₂)

lemma exists_getLast?_of_ne_nil {α : Type*} {L : List α} (h : L ≠ []) :
    ∃ a : α, L.getLast? = some a :=
  ⟨L.getLast h, List.getLast?_eq_some_getLast h⟩

lemma exists_append_singleton_of_getLast? {α : Type*} :
    ∀ {L : List α} {a : α}, L.getLast? = some a → ∃ l₁ : List α, L = l₁ ++ [a]
  | [], _, h => by simp at h
  | [_], _, h =>
    ⟨[], by simp only [List.getLast?_singleton, Option.some.injEq] at h; rw [h]; rfl⟩
  | x :: y :: rest, _, h => by
    obtain ⟨l₁, hl₁⟩ := exists_append_singleton_of_getLast?
      (by rwa [List.getLast?_cons_cons] at h)
    exact ⟨x :: l₁, by simp [hl₁]⟩

lemma exists_cons_of_head? {α : Type*} : ∀ {L : List α} {b : α},
    L.head? = some b → ∃ l₂ : List α, L = b :: l₂
  | [], _, h => by simp at h
  | _ :: rest, _, h => ⟨rest, by simp only [List.head?_cons, Option.some.injEq] at h; rw [h]⟩

private lemma consecPairs_append_of_last_head {α : Type*} {L₁ L₂ : List α} {a b : α}
    (h₁ : L₁.getLast? = some a) (h₂ : L₂.head? = some b) :
    consecPairs (L₁ ++ L₂) = consecPairs L₁ ++ s(a, b) :: consecPairs L₂ := by
  obtain ⟨l₁, rfl⟩ := exists_append_singleton_of_getLast? h₁
  obtain ⟨l₂, rfl⟩ := exists_cons_of_head? h₂
  simpa only [List.append_assoc, List.singleton_append] using consecPairs_append_cons l₁ a b l₂

private lemma mem_consecPairs_reverse {α : Type*} : ∀ {L : List α} {e : Sym2 α},
    e ∈ consecPairs L.reverse ↔ e ∈ consecPairs L
  | [], _ | [_], _ => by simp [consecPairs]
  | a :: b :: rest, _ => by
    rw [List.reverse_cons, consecPairs_append_of_last_head (a := b) (b := a) (by simp) rfl]
    simp only [consecPairs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rw [mem_consecPairs_reverse (L := b :: rest), Sym2.eq_swap (a := b) (b := a)]
    tauto

private lemma mem_consecPairs_append_left {α : Type*} :
    ∀ {A B : List α} {e : Sym2 α}, e ∈ consecPairs A → e ∈ consecPairs (A ++ B)
  | [], _, _, h | [_], _, _, h => by simp [consecPairs] at h
  | a :: b :: rest, B, _, h => by
    simp only [List.cons_append, consecPairs, List.mem_cons] at h ⊢
    exact h.imp_right mem_consecPairs_append_left

lemma mem_consecPairs_append_right {α : Type*} {A B : List α} {e : Sym2 α}
    (h : e ∈ consecPairs B) : e ∈ consecPairs (A ++ B) := by
  rw [← mem_consecPairs_reverse, List.reverse_append]
  exact mem_consecPairs_append_left (mem_consecPairs_reverse.mpr h)

private lemma consecPairs_map {α β : Type*} (f : α → β) : ∀ L : List α,
    consecPairs (L.map f) = (consecPairs L).map (Sym2.map f)
  | [] | [_] => rfl
  | x :: y :: rest => congrArg (s(f x, f y) :: ·) (consecPairs_map f (y :: rest))

private lemma isEdgeChain_iff_consecPairs {V : Type*} {G : SimpleGraph V} : ∀ {L : List V},
    IsEdgeChain G L ↔ ∀ e ∈ consecPairs L, e ∈ G.edgeSet
  | [] | [_] => by simp [IsEdgeChain, consecPairs]
  | _ :: b :: rest => by
    simp only [IsEdgeChain, consecPairs, List.mem_cons, forall_eq_or_imp, mem_edgeSet]
    rw [isEdgeChain_iff_consecPairs (L := b :: rest)]

lemma IsEdgeChain.reverse {V : Type*} {G : SimpleGraph V} {L : List V}
    (h : IsEdgeChain G L) : IsEdgeChain G L.reverse :=
  isEdgeChain_iff_consecPairs.mpr fun e he ↦
    isEdgeChain_iff_consecPairs.mp h e (mem_consecPairs_reverse.mp he)

lemma IsEdgeChain.append {V : Type*} {G : SimpleGraph V} {L₁ L₂ : List V} {a b : V}
    (h₁ : IsEdgeChain G L₁) (h₂ : IsEdgeChain G L₂)
    (hlast : L₁.getLast? = some a) (hhead : L₂.head? = some b) (hadj : G.Adj a b) :
    IsEdgeChain G (L₁ ++ L₂) := by
  rw [isEdgeChain_iff_consecPairs] at h₁ h₂ ⊢
  rw [consecPairs_append_of_last_head hlast hhead]
  intro e he
  simp only [List.mem_append, List.mem_cons] at he
  exact he.elim (h₁ e) fun h ↦ h.elim (fun hr ↦ hr ▸ by simpa using hadj) (h₂ e)

lemma IsEdgeChain.of_sublist {V : Type*} {G : SimpleGraph V} {l₁ P l₂ : List V}
    (h : IsEdgeChain G (l₁ ++ P ++ l₂)) : IsEdgeChain G P :=
  isEdgeChain_iff_consecPairs.mpr fun e he ↦ isEdgeChain_iff_consecPairs.mp h e
    (mem_consecPairs_append_left (mem_consecPairs_append_right he))

/-- A simple path segment in `G` from `u` to `w` represented as a duplicate-free vertex list. -/
@[expose] def Seg {V : Type*} (G : SimpleGraph V) (u w : V) (L : List V) : Prop :=
  L.head? = some u ∧ L.getLast? = some w ∧ IsEdgeChain G L ∧ L.Nodup

private lemma Seg.ne_nil {V : Type*} {G : SimpleGraph V} {u w : V} {L : List V}
    (h : Seg G u w L) : L ≠ [] :=
  fun hnil ↦ by have := h.1; simp [hnil] at this

lemma Seg.reverse {V : Type*} {G : SimpleGraph V} {u w : V} {L : List V}
    (h : Seg G u w L) : Seg G w u L.reverse :=
  ⟨by rw [List.head?_reverse]; exact h.2.1,
   by rw [List.getLast?_reverse]; exact h.1,
   h.2.2.1.reverse, List.nodup_reverse.mpr h.2.2.2⟩

lemma Seg.append {V : Type*} {G : SimpleGraph V} {u v x w : V} {L₁ L₂ : List V}
    (h₁ : Seg G u v L₁) (h₂ : Seg G x w L₂) (hadj : G.Adj v x)
    (hdisj : ∀ z ∈ L₁, z ∉ L₂) : Seg G u w (L₁ ++ L₂) :=
  ⟨by rw [List.head?_append_of_ne_nil _ h₁.ne_nil]; exact h₁.1,
   by rw [List.getLast?_append_of_ne_nil _ h₂.ne_nil]; exact h₂.2.1,
   h₁.2.2.1.append h₂.2.2.1 h₁.2.1 h₂.1 hadj,
   List.nodup_append.mpr ⟨h₁.2.2.2, h₂.2.2.2, fun z₁ hz₁ _ hz₂ heq ↦ hdisj z₁ hz₁ (heq ▸ hz₂)⟩⟩

private lemma seg_of_mid {V : Type*} {G : SimpleGraph V} {u w : V} {l₁ P l₂ : List V}
    (hchain : IsEdgeChain G (l₁ ++ P ++ l₂)) (hnd : (l₁ ++ P ++ l₂).Nodup)
    (hhead : P.head? = some u) (hlast : P.getLast? = some w) : Seg G u w P :=
  ⟨hhead, hlast, hchain.of_sublist, (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.1⟩

private def walkOfEdgeChain {V : Type*} {G : SimpleGraph V} :
    ∀ (a : V) (l : List V), IsEdgeChain G (a :: l) →
      G.Walk a ((a :: l).getLast (List.cons_ne_nil a l))
  | _, [], _ => Walk.nil
  | _, b :: rest, h => (Walk.cons h.1 (walkOfEdgeChain b rest h.2)).copy rfl
      (List.getLast_cons (List.cons_ne_nil b rest)).symm

private lemma support_walkOfEdgeChain {V : Type*} {G : SimpleGraph V} :
    ∀ {a : V} (l : List V) (h : IsEdgeChain G (a :: l)),
      (walkOfEdgeChain a l h).support = a :: l
  | _, [], _ => rfl
  | _, _ :: _, h => by
    simp only [walkOfEdgeChain, Walk.support_copy, Walk.support_cons,
      support_walkOfEdgeChain _ h.2]

lemma Seg.toWalk {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {u w : V} {L : List V} (h : Seg G u w L) (hlen : L.length = Fintype.card V) :
    ∃ p : G.Walk u w, p.IsHamiltonian := by
  obtain ⟨tail, rfl⟩ := exists_cons_of_head? h.1
  have hlast : (u :: tail).getLast (List.cons_ne_nil u tail) = w := by
    have := h.2.1
    rwa [List.getLast?_eq_some_getLast (List.cons_ne_nil u tail), Option.some.injEq] at this
  let p : G.Walk u w := (walkOfEdgeChain u tail h.2.2.1).copy rfl hlast
  have hsupp : p.support = u :: tail :=
    (Walk.support_copy _ _ _).trans (support_walkOfEdgeChain tail h.2.2.1)
  refine ⟨p, Walk.isHamiltonian_iff_isPath_and_length_eq.mpr
    ⟨by rw [Walk.isPath_def, hsupp]; exact h.2.2.2, ?_⟩⟩
  have h1 := p.length_support
  rw [hsupp] at h1
  omega

private lemma isEdgeChain_support {V : Type*} {G : SimpleGraph V} :
    ∀ {u w : V} (p : G.Walk u w), IsEdgeChain G p.support
  | _, _, Walk.nil => trivial
  | _, _, Walk.cons hadj q => by
    have ih := isEdgeChain_support q
    cases q <;> exact ⟨hadj, ih⟩

lemma getLast?_support {V : Type*} {G : SimpleGraph V} :
    ∀ {u w : V} (p : G.Walk u w), p.support.getLast? = some w
  | _, _, Walk.nil => rfl
  | _, _, .cons _ q => (List.getLast?_cons_of_ne_nil q.support_ne_nil).trans (getLast?_support q)

lemma exists_hamSeg_of_ih {k : ℕ} (ih : (HGraph k).IsHamiltonianConnected)
    {u w : HVert k} (huw : u ≠ w) :
    ∃ L : List (HVert k), Seg (HGraph k) u w L ∧ L.length = Fintype.card (HVert k) := by
  classical
  obtain ⟨p, hp⟩ := SimpleGraph.isHamiltonianConnected_iff_walkIsHamiltonian.mp ih u w huw
  exact ⟨p.support,
    ⟨by cases p <;> rfl, getLast?_support p, isEdgeChain_support p, hp.isPath.support_nodup⟩,
    hp.length_support⟩

private lemma exists_prev_next_of_internal {α : Type*} :
    ∀ {L : List α} {x : α}, x ∈ L → L.head? ≠ some x → L.getLast? ≠ some x →
      ∃ l₁ prev next l₂, L = l₁ ++ prev :: x :: next :: l₂
  | [], _, hx, _, _ => by simp at hx
  | [_], _, hx, hhead, _ => (hhead (by simp at hx; simp [hx])).elim
  | a :: b :: rest, x, hx, hhead, hlast => by
    have hx_rest := (List.mem_cons.mp hx).resolve_left (fun h ↦ hhead (by simp [h]))
    by_cases hxb : x = b
    · subst hxb
      rcases rest with _ | ⟨c, rest'⟩
      exacts [(hlast rfl).elim, ⟨[], a, c, rest', rfl⟩]
    · obtain ⟨l₁, prev, next, l₂, heq⟩ := exists_prev_next_of_internal hx_rest
        (by simp [Ne.symm hxb]) (by simpa using hlast)
      exact ⟨a :: l₁, prev, next, l₂, by simp [heq]⟩

lemma internal_neighbors_of_seg {V : Type*} [Fintype V]
    {G : SimpleGraph V} {u w x : V} {L : List V}
    (h : Seg G u w L) (hlen : L.length = Fintype.card V) (hxu : x ≠ u) (hxw : x ≠ w) :
    ∃ prev next : V, prev ≠ next ∧ G.Adj x prev ∧ G.Adj x next ∧
      s(x, prev) ∈ consecPairs L ∧ s(x, next) ∈ consecPairs L := by
  classical
  have huniv : L.toFinset = Finset.univ := Finset.eq_univ_of_card L.toFinset
    (by rw [List.toFinset_card_of_nodup h.2.2.2, hlen])
  obtain ⟨l₁, prev, next, l₂, rfl⟩ := exists_prev_next_of_internal
    (List.mem_toFinset.mp (huniv ▸ Finset.mem_univ x))
    (by rw [h.1]; simp [Ne.symm hxu]) (by rw [h.2.1]; simp [Ne.symm hxw])
  have hnd_r := (List.nodup_cons.mp (List.nodup_append.mp h.2.2.2).2.1).1
  have hp_ne_n : prev ≠ next := fun heq ↦
    hnd_r (List.mem_cons_of_mem x (heq ▸ List.mem_cons_self))
  have hmem1 : s(x, prev) ∈ consecPairs (l₁ ++ prev :: x :: next :: l₂) := by
    rw [Sym2.eq_swap, consecPairs_append_cons l₁ prev x (next :: l₂)]
    exact List.mem_append_right _ List.mem_cons_self
  have hmem2 : s(x, next) ∈ consecPairs (l₁ ++ prev :: x :: next :: l₂) := by
    rw [show l₁ ++ prev :: x :: next :: l₂ = (l₁ ++ [prev]) ++ x :: next :: l₂ by simp,
      consecPairs_append_cons (l₁ ++ [prev]) x next l₂]
    exact List.mem_append_right _ List.mem_cons_self
  have hedges := isEdgeChain_iff_consecPairs.mp h.2.2.1
  exact ⟨prev, next, hp_ne_n, by simpa using hedges _ hmem1, by simpa using hedges _ hmem2,
    hmem1, hmem2⟩

lemma eq_append_of_mem_consecPairs {α : Type*} : ∀ {M : List α} {x y : α},
    s(x, y) ∈ consecPairs M →
      ∃ m₁ a b m₂, M = m₁ ++ a :: b :: m₂ ∧ ((a = x ∧ b = y) ∨ (a = y ∧ b = x))
  | [], _, _, h | [_], _, _, h => by simp [consecPairs] at h
  | u :: v :: rest, _, _, h => (List.mem_cons.mp h).elim
      (fun heq ↦ ⟨[], u, v, rest, rfl, Sym2.eq_iff.mp heq.symm⟩)
      fun hr ↦ let ⟨m₁, a, b, m₂, hm, hp⟩ := eq_append_of_mem_consecPairs hr
        ⟨u :: m₁, a, b, m₂, by simp [hm], hp⟩

lemma head_unique_consecPair {α : Type*} {u next w : α} {rest : List α}
    (hnd : (u :: next :: rest).Nodup) :
    s(u, w) ∈ consecPairs (u :: next :: rest) ↔ w = next := by
  have hun : u ≠ next := fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
  have hu_not : u ∉ next :: rest := (List.nodup_cons.mp hnd).1
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact List.mem_cons_self⟩
  simp only [consecPairs, List.mem_cons, Sym2.eq_iff] at h
  rcases h with (⟨_, rfl⟩ | ⟨h1, _⟩) | hmem
  · rfl
  · exact (hun h1).elim
  · exact (hu_not (mem_of_mem_consecPairs hmem).1).elim

lemma last_unique_consecPair {α : Type*} {v prev w : α} {init : List α}
    (hnd : (init ++ [prev, v]).Nodup) :
    s(v, w) ∈ consecPairs (init ++ [prev, v]) ↔ w = prev := by
  have hrev : (init ++ [prev, v]).reverse = v :: prev :: init.reverse := by simp
  rw [← mem_consecPairs_reverse, hrev]
  exact head_unique_consecPair (hrev ▸ List.nodup_reverse.mpr hnd)

lemma next_of_prefix_consecPair {α : Type*} {p rest : List α} {prev cur nxt : α}
    (hnd : (p ++ prev :: cur :: rest).Nodup) (hne : nxt ≠ prev)
    (hmem : s(cur, nxt) ∈ consecPairs (p ++ prev :: cur :: rest)) :
    ∃ rest', rest = nxt :: rest' := by
  rcases rest with _ | ⟨w, rest'⟩
  · have hnd' : (p ++ [prev, cur]).Nodup := by simpa using hnd
    have hmem' : s(cur, nxt) ∈ consecPairs (p ++ [prev, cur]) := by simpa using hmem
    exact (hne ((last_unique_consecPair hnd').mp hmem')).elim
  · have hcp : consecPairs (p ++ prev :: cur :: w :: rest') =
        consecPairs (p ++ [prev]) ++ s(prev, cur) :: s(cur, w) :: consecPairs (w :: rest') := by
      rw [consecPairs_append_cons p prev cur (w :: rest')]
      rfl
    rw [hcp] at hmem
    have hsplit : (p ++ [prev]) ++ (cur :: w :: rest') = p ++ prev :: cur :: w :: rest' := by simp
    have hnd_sp := List.nodup_append.mp (hsplit ▸ hnd)
    have hcur_not_l : cur ∉ p ++ [prev] := fun hm ↦ hnd_sp.2.2 cur hm cur List.mem_cons_self rfl
    have hcur_not_r : cur ∉ w :: rest' := (List.nodup_cons.mp hnd_sp.2.1).1
    have hcur_ne_w : cur ≠ w := fun h ↦ hcur_not_r (h ▸ List.mem_cons_self)
    have hcur_ne_prev : cur ≠ prev := fun h ↦ hcur_not_l (h ▸ by simp)
    simp only [List.mem_append, List.mem_cons] at hmem
    rcases hmem with hl | heq1 | heq2 | hr
    · exact (hcur_not_l (mem_of_mem_consecPairs hl).1).elim
    · rcases Sym2.eq_iff.mp heq1 with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact (hcur_ne_prev h1).elim
      · exact (hne h2).elim
    · rcases Sym2.eq_iff.mp heq2 with ⟨_, rfl⟩ | ⟨h1, _⟩
      · exact ⟨rest', rfl⟩
      · exact (hcur_ne_w h1).elim
    · exact (hcur_not_r (mem_of_mem_consecPairs hr).1).elim

lemma prev_of_suffix_consecPair {α : Type*} {init s : List α} {prv cur next : α}
    (hnd : (init ++ cur :: next :: s).Nodup) (hne : prv ≠ next)
    (hmem : s(cur, prv) ∈ consecPairs (init ++ cur :: next :: s)) :
    ∃ init', init = init' ++ [prv] := by
  have hrev : (init ++ cur :: next :: s).reverse = s.reverse ++ next :: cur :: init.reverse := by
    simp
  have hmem' : s(cur, prv) ∈ consecPairs (s.reverse ++ next :: cur :: init.reverse) :=
    hrev ▸ mem_consecPairs_reverse.mpr hmem
  obtain ⟨r', hr'⟩ := next_of_prefix_consecPair (hrev ▸ List.nodup_reverse.mpr hnd) hne hmem'
  exact ⟨r'.reverse, by simpa using congrArg List.reverse hr'⟩

lemma consecPairs_around_unique {α : Type*} {L : List α} {m x z : α}
    (hnd : L.Nodup) (hx : s(x, m) ∈ consecPairs L) (hz : s(z, m) ∈ consecPairs L)
    (hxz : x ≠ z) :
    ∃ l₁ l₂ : List α, L = l₁ ++ x :: m :: z :: l₂ ∨ L = l₁ ++ z :: m :: x :: l₂ := by
  obtain ⟨m₁, a, b, m₂, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := eq_append_of_mem_consecPairs hx
  · rw [Sym2.eq_swap] at hz
    obtain ⟨l₂, rfl⟩ := next_of_prefix_consecPair hnd hxz.symm hz
    exact ⟨m₁, l₂, .inl rfl⟩
  · rw [Sym2.eq_swap] at hz
    obtain ⟨l₁, rfl⟩ := prev_of_suffix_consecPair hnd hxz.symm hz
    exact ⟨l₁, m₂, .inr (by simp)⟩

private lemma not_mem_consecPairs_of_block {α : Type*} {l₁ l₂ : List α} {x m z : α}
    (hnd : (l₁ ++ x :: m :: z :: l₂).Nodup) :
    s(x, z) ∉ consecPairs (l₁ ++ x :: m :: z :: l₂) := by
  intro hmem
  have hcp : consecPairs (l₁ ++ x :: m :: z :: l₂) =
      consecPairs (l₁ ++ [x]) ++ s(x, m) :: s(m, z) :: consecPairs (z :: l₂) := by
    rw [consecPairs_append_cons l₁ x m (z :: l₂)]; rfl
  rw [hcp] at hmem
  have hsp : (l₁ ++ [x]) ++ (m :: z :: l₂) = l₁ ++ x :: m :: z :: l₂ := by simp
  have hnd_sp := List.nodup_append.mp (hsp ▸ hnd)
  have hz_not_l : z ∉ l₁ ++ [x] := fun hm ↦
    hnd_sp.2.2 z hm z (List.mem_cons_of_mem m List.mem_cons_self) rfl
  have hx_not_r : x ∉ m :: z :: l₂ := fun hm ↦ hnd_sp.2.2 x (by simp) x hm rfl
  simp only [List.mem_append, List.mem_cons] at hmem
  rcases hmem with hl | heq1 | heq2 | hr
  · exact hz_not_l (mem_of_mem_consecPairs hl).2
  · rcases Sym2.eq_iff.mp heq1 with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact (List.nodup_cons.mp hnd_sp.2.1).1 List.mem_cons_self
    · exact hx_not_r List.mem_cons_self
  · rcases Sym2.eq_iff.mp heq2 with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact hx_not_r List.mem_cons_self
    · exact (List.nodup_cons.mp hnd_sp.2.1).1 List.mem_cons_self
  · exact hx_not_r (List.mem_cons_of_mem m (mem_of_mem_consecPairs hr).1)

lemma not_triangle_consecPairs {α : Type*} {L : List α} {x y z : α}
    (hnd : L.Nodup) (hxy : s(x, y) ∈ consecPairs L) (hyz : s(y, z) ∈ consecPairs L)
    (hxz_mem : s(x, z) ∈ consecPairs L) (hxz : x ≠ z) : False := by
  rw [Sym2.eq_swap (a := y) (b := z)] at hyz
  obtain ⟨l₁, l₂, rfl | rfl⟩ := consecPairs_around_unique hnd hxy hyz hxz
  · exact not_mem_consecPairs_of_block hnd hxz_mem
  · rw [Sym2.eq_swap] at hxz_mem
    exact not_mem_consecPairs_of_block hnd hxz_mem

private lemma eq_of_two_consecPairs_at {α : Type*} {L : List α} {x m z w : α}
    (hnd : L.Nodup) (hx : s(x, m) ∈ consecPairs L) (hz : s(z, m) ∈ consecPairs L)
    (hxz : x ≠ z) (hw : s(w, m) ∈ consecPairs L) : w = x ∨ w = z := by
  have aux : ∀ {l₁ l₂ : List α} {a b : α}, (l₁ ++ a :: m :: b :: l₂).Nodup →
      s(w, m) ∈ consecPairs (l₁ ++ a :: m :: b :: l₂) → w = a ∨ w = b := by
    intro l₁ l₂ a b hnd' hmem
    have hsp := List.nodup_append.mp
      (show ((l₁ ++ [a]) ++ (m :: b :: l₂)).Nodup by simpa using hnd')
    have hm_l : m ∉ l₁ ++ [a] := fun h ↦ hsp.2.2 m h m List.mem_cons_self rfl
    have hm_r : m ∉ b :: l₂ := (List.nodup_cons.mp hsp.2.1).1
    have hcp : consecPairs (l₁ ++ a :: m :: b :: l₂) =
        consecPairs (l₁ ++ [a]) ++ s(a, m) :: s(m, b) :: consecPairs (b :: l₂) := by
      rw [consecPairs_append_cons l₁ a m (b :: l₂)]; rfl
    rw [hcp] at hmem
    simp only [List.mem_append, List.mem_cons] at hmem
    rcases hmem with hl | heq1 | heq2 | hr
    · exact (hm_l (mem_of_mem_consecPairs hl).2).elim
    · rcases Sym2.eq_iff.mp heq1 with ⟨rfl, _⟩ | ⟨_, rfl⟩
      exacts [.inl rfl, (hm_l (by simp)).elim]
    · rcases Sym2.eq_iff.mp heq2 with ⟨_, rfl⟩ | ⟨rfl, _⟩
      exacts [(hm_r List.mem_cons_self).elim, .inr rfl]
    · exact (hm_r (mem_of_mem_consecPairs hr).2).elim
  obtain ⟨l₁, l₂, rfl | rfl⟩ := consecPairs_around_unique hnd hx hz hxz
  · exact aux hnd hw
  · exact (aux hnd hw).symm

lemma not_mem_consecPairs_of_degree2_at {α : Type*} {L : List α} {x m z w : α}
    (hnd : L.Nodup) (hx : s(x, m) ∈ consecPairs L) (hz : s(z, m) ∈ consecPairs L)
    (hxz : x ≠ z) (hwx : w ≠ x) (hwz : w ≠ z) :
    s(w, m) ∉ consecPairs L := fun hw ↦
  (eq_of_two_consecPairs_at hnd hx hz hxz hw).elim hwx hwz

lemma mem_consecPairs_drop_prefix {α : Type*} {x y : α} :
    ∀ {p M : List α}, (∀ a ∈ p, a ≠ x ∧ a ≠ y) →
      s(x, y) ∈ consecPairs (p ++ M) → s(x, y) ∈ consecPairs M
  | [], _, _, h => h
  | a :: [], [], ha, h => by simp [consecPairs] at h
  | a :: [], b :: r, ha, h => by
    simp only [List.singleton_append, consecPairs, List.mem_cons] at h
    rcases h with heq | h'
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact ((ha x List.mem_cons_self).1 rfl).elim
      · exact ((ha y List.mem_cons_self).2 rfl).elim
    · exact h'
  | a :: b :: p', M, ha, h => by
    simp only [List.cons_append, consecPairs, List.mem_cons] at h
    rcases h with heq | h'
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact ((ha x List.mem_cons_self).1 rfl).elim
      · exact ((ha y List.mem_cons_self).2 rfl).elim
    · exact mem_consecPairs_drop_prefix (p := b :: p')
        (fun z hz ↦ ha z (List.mem_cons_of_mem a hz)) h'

lemma nil_of_mem_prefix_getLast? {α : Type*} {p q : List α} {x : α}
    (hnd : (p ++ q).Nodup) (hx : x ∈ p) (hl : (p ++ q).getLast? = some x) : q = [] := by
  rcases q with _ | ⟨y, r⟩
  · rfl
  · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.some.injEq] at hl
    exact absurd (hl ▸ List.getLast_mem (List.cons_ne_nil y r))
      (fun hm ↦ (List.nodup_append.mp hnd).2.2 x hx x hm rfl)

lemma eq_singleton_of_head_consecPair {α : Type*} {u a : α} {rest m₁ q : List α}
    (heq : u :: rest = m₁ ++ a :: q) (hnd : (u :: rest).Nodup)
    (hmem : s(u, a) ∈ consecPairs (u :: rest)) : m₁ = [u] := by
  rcases rest with _ | ⟨b, r⟩
  · simp [consecPairs] at hmem
  · have h1 := (head_unique_consecPair hnd).mp hmem
    subst h1
    rcases m₁ with _ | ⟨x, _ | ⟨y, m₁''⟩⟩
    · simp only [List.nil_append, List.cons.injEq] at heq
      exact absurd (heq.1.symm ▸ List.mem_cons_self) (List.nodup_cons.mp hnd).1
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
      rw [heq.1]
    · simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      exact absurd (List.mem_append_right m₁'' List.mem_cons_self)
        (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1

lemma eq_singleton_of_last_consecPair {α : Type*} {v b : α} {L p m₂ : List α}
    (heq : L = p ++ b :: m₂) (hnd : L.Nodup) (hlast : L.getLast? = some v)
    (hmem : s(v, b) ∈ consecPairs L) : m₂ = [v] := by
  have hrev : L.reverse = m₂.reverse ++ b :: p.reverse := by rw [heq]; simp
  have hhead : L.reverse.head? = some v := by rw [List.head?_reverse]; exact hlast
  obtain ⟨r, hr⟩ := exists_cons_of_head? hhead
  have h1 := eq_singleton_of_head_consecPair (hr ▸ hrev) (hr ▸ List.nodup_reverse.mpr hnd)
    (hr ▸ mem_consecPairs_reverse.mpr hmem)
  simpa using congrArg List.reverse h1

lemma exists_last_prev_of_seg {V : Type*} {G : SimpleGraph V} {u₀ v₀ : V}
    {L : List V} (hseg : Seg G u₀ v₀ L) (h2 : 2 ≤ L.length) :
    ∃ init : List V, ∃ w : V, L = init ++ [w, v₀] ∧ G.Adj v₀ w ∧ s(v₀, w) ∈ consecPairs L := by
  obtain ⟨a, ha⟩ := exists_append_singleton_of_getLast? hseg.2.1
  have ha_ne : a ≠ [] := fun h ↦ by subst h; simp [ha] at h2
  obtain ⟨w, hw⟩ := exists_getLast?_of_ne_nil ha_ne
  obtain ⟨init, hi⟩ := exists_append_singleton_of_getLast? hw
  have hL : L = init ++ [w, v₀] := by rw [ha, hi, List.append_assoc]; rfl
  have hmem : s(v₀, w) ∈ consecPairs L := by
    rw [hL]; exact (last_unique_consecPair (hL ▸ hseg.2.2.2)).mpr rfl
  have hadj : G.Adj v₀ w := by
    simpa using isEdgeChain_iff_consecPairs.mp hseg.2.2.1 _ hmem
  exact ⟨init, w, hL, hadj, hmem⟩

lemma hGraph_force_consecPair {k : ℕ} {u w x y₁ y₂ : HVert k} {L : List (HVert k)}
    (hseg : Seg (HGraph k) u w L) (hlen : L.length = Fintype.card (HVert k))
    (hadj₁ : (HGraph k).Adj x y₁) (hadj₂ : (HGraph k).Adj x y₂)
    (hnot₁ : s(x, y₁) ∉ consecPairs L) (hxu : x ≠ u) (hxw : x ≠ w) (hy : y₁ ≠ y₂) :
    s(x, y₂) ∈ consecPairs L := by
  obtain ⟨p, q, hpq, hadjp, hadjq, hmemp, hmemq⟩ :=
    internal_neighbors_of_seg hseg hlen hxu hxw
  have hpy₁ : p ≠ y₁ := fun h ↦ hnot₁ (h ▸ hmemp)
  have hqy₁ : q ≠ y₁ := fun h ↦ hnot₁ (h ▸ hmemq)
  have hsub : ({p, q, y₁} : Finset (HVert k)) ⊆ (HGraph k).neighborFinset x := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [mem_neighborFinset]
    rcases hz with rfl | rfl | rfl <;> assumption
  have hcard3 : ({p, q, y₁} : Finset (HVert k)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hpq, hpy₁]),
      Finset.card_insert_of_notMem (by simp [hqy₁]), Finset.card_singleton]
  have hdeg : ((HGraph k).neighborFinset x).card = 3 := by
    rw [card_neighborFinset_eq_degree]
    exact isRegularOfDegree_hGraph k x
  have heq : (HGraph k).neighborFinset x = {p, q, y₁} :=
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hy₂_mem : y₂ ∈ ({p, q, y₁} : Finset (HVert k)) := by
    rw [← heq, mem_neighborFinset]
    exact hadj₂
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy₂_mem
  rcases hy₂_mem with rfl | rfl | rfl
  · exact hmemp
  · exact hmemq
  · exact (hy rfl).elim

private lemma isEdgeChain_inl_of_avoid {k : ℕ} {L : List (HVert k)}
    (hchain : IsEdgeChain (HGraph k) L)
    (hAC : s(hA k, hC k) ∉ consecPairs L) (hBC : s(hB k, hC k) ∉ consecPairs L) :
    IsEdgeChain (HGraph (k + 1)) (L.map Sum.inl) := by
  rw [isEdgeChain_iff_consecPairs, consecPairs_map]
  intro e' he'
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Sym2.map_mk, mem_edgeSet, hGraph_succ_adj_inl_inl]
    have hadj : (HGraph k).Adj x y := by
      simpa using isEdgeChain_iff_consecPairs.mp hchain s(x, y) he
    exact ⟨hadj, fun h ↦ hAC (h ▸ he), fun h ↦ hBC (h ▸ he)⟩

private lemma Seg.inl_of_avoid {k : ℕ} {u w : HVert k} {L : List (HVert k)}
    (hseg : Seg (HGraph k) u w L)
    (hAC : s(hA k, hC k) ∉ consecPairs L) (hBC : s(hB k, hC k) ∉ consecPairs L) :
    Seg (HGraph (k + 1)) (.inl u) (.inl w) (L.map Sum.inl) :=
  ⟨by rw [List.head?_map, hseg.1]; rfl,
   by rw [List.getLast?_map, hseg.2.1]; rfl,
   isEdgeChain_inl_of_avoid hseg.2.2.1 hAC hBC,
   hseg.2.2.2.map Sum.inl_injective⟩

lemma Seg.inl_of_notMem_hC {k : ℕ} {u w : HVert k} {L : List (HVert k)}
    (hseg : Seg (HGraph k) u w L) (hC_not : hC k ∉ L) :
    Seg (HGraph (k + 1)) (.inl u) (.inl w) (L.map Sum.inl) :=
  hseg.inl_of_avoid
    (fun hm ↦ hC_not (mem_of_mem_consecPairs hm).2)
    (fun hm ↦ hC_not (mem_of_mem_consecPairs hm).2)

lemma Seg.inl_of_notMem_hAB {k : ℕ} {u w : HVert k} {L : List (HVert k)}
    (hseg : Seg (HGraph k) u w L) (hA_not : hA k ∉ L) (hB_not : hB k ∉ L) :
    Seg (HGraph (k + 1)) (.inl u) (.inl w) (L.map Sum.inl) :=
  hseg.inl_of_avoid
    (fun hm ↦ hA_not (mem_of_mem_consecPairs hm).1)
    (fun hm ↦ hB_not (mem_of_mem_consecPairs hm).1)

lemma seg_extract_mid {k : ℕ} {u₀ v₀ s t : HVert k} {pref P suff : List (HVert k)}
    (hseg : Seg (HGraph k) u₀ v₀ (pref ++ P ++ suff))
    (hs : P.head? = some s) (ht : P.getLast? = some t) :
    Seg (HGraph k) s t P ∧ (∀ z ∈ pref ++ suff, z ∉ P) ∧
      pref.length + P.length + suff.length = (pref ++ P ++ suff).length := by
  have hnd1 := List.nodup_append.mp hseg.2.2.2
  have hnd2 := List.nodup_append.mp hnd1.1
  refine ⟨seg_of_mid hseg.2.2.1 hseg.2.2.2 hs ht, fun z hz hzP ↦ ?_,
    by simp [List.length_append]; omega⟩
  rcases List.mem_append.mp hz with hzp | hzs
  · exact hnd2.2.2 z hzp z hzP rfl
  · exact hnd1.2.2 z (List.mem_append_right _ hzP) z hzs rfl

lemma card_hVert_succ (k : ℕ) :
    Fintype.card (HVert (k + 1)) = Fintype.card (HVert k) + 6 := by
  change Fintype.card (HVert k ⊕ HExtVert) = _
  rw [Fintype.card_sum, card_hExtVert]

lemma hT_ne (k : ℕ) (i j : Fin 7) (hij : i ≠ j := by decide) :
    hTupleMap k i ≠ hTupleMap k j :=
  (hTupleMap_injective_and_adj k).1.ne hij

lemma seg_hTuple (k : ℕ) (l : List (Fin 7)) (a b : Fin 7)
    (ha : l.head? = some a := by rfl) (hb : l.getLast? = some b := by rfl)
    (hc : l.IsChain (fun i j ↦ hGadgetGraph.Adj i j) := by decide)
    (hnd : l.Nodup := by decide) :
    Seg (HGraph k) (hTupleMap k a) (hTupleMap k b) (l.map (hTupleMap k)) := by
  have hchain : ∀ {m : List (Fin 7)}, m.IsChain (fun i j ↦ hGadgetGraph.Adj i j) →
      IsEdgeChain (HGraph k) (m.map (hTupleMap k)) := by
    intro m hm
    induction m with
    | nil => trivial
    | cons x xs ih =>
      cases xs with
      | nil => trivial
      | cons y ys =>
        rw [List.isChain_cons_cons] at hm
        exact ⟨((hTupleMap_injective_and_adj k).2 x y).mpr hm.1, ih hm.2⟩
  exact ⟨by rw [List.head?_map, ha]; rfl, by rw [List.getLast?_map, hb]; rfl,
    hchain hc, hnd.map (hTupleMap_injective_and_adj k).1⟩

/-! ### 2. `Fin 13` Local Gadget Embedding and Splicing Templates -/

/-- Indexing equivalence between `Fin 13` and the 13 local gadget vertices `Fin 7 ⊕ HExtVert`. -/
@[expose] def locEquiv : Fin 13 ≃ Fin 7 ⊕ HExtVert where
  toFun
    | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3
    | 4 => .inl 4 | 5 => .inl 5 | 6 => .inl 6
    | 7 => .inr .ap | 8 => .inr .app | 9 => .inr .bp
    | 10 => .inr .bpp | 11 => .inr .cp | 12 => .inr .cpp
  invFun
    | .inl 0 => 0 | .inl 1 => 1 | .inl 2 => 2 | .inl 3 => 3
    | .inl 4 => 4 | .inl 5 => 5 | .inl 6 => 6
    | .inr .ap => 7 | .inr .app => 8 | .inr .bp => 9
    | .inr .bpp => 10 | .inr .cp => 11 | .inr .cpp => 12
  left_inv i := by revert i; decide
  right_inv x := by
    rcases x with i | y
    · revert i; decide
    · cases y <;> rfl

/-- Embedding of the 13 local gadget vertices into `HVert (k + 1)`. -/
@[expose] def locMap (k : ℕ) (i : Fin 13) : HVert (k + 1) :=
  Sum.map (hTupleMap k) id (locEquiv i)

lemma locMap_injective (k : ℕ) : Function.Injective (locMap k) :=
  ((hTupleMap_injective_and_adj k).1.sumMap Function.injective_id).comp locEquiv.injective

/-- Boolean adjacency table on the 13 local gadget vertices in `HGraph (k + 1)`. -/
@[expose] def locAdj (i j : Fin 13) : Bool :=
  match i.val, j.val with
  | 0, 1 | 1, 0 | 0, 5 | 5, 0 | 5, 6 | 6, 5 | 6, 3 | 3, 6
  | 3, 2 | 2, 3 | 1, 4 | 4, 1 | 3, 4 | 4, 3
  | 0, 7 | 7, 0 | 2, 7 | 7, 2 | 2, 11 | 11, 2 | 1, 9 | 9, 1
  | 7, 8 | 8, 7 | 8, 10 | 10, 8 | 8, 12 | 12, 8 | 9, 10 | 10, 9
  | 9, 11 | 11, 9 | 10, 12 | 12, 10 | 11, 12 | 12, 11 => true
  | _, _ => false

private lemma sym2_eq_of_injective {α β : Type*} {f : α → β} (hf : Function.Injective f)
    (x y a b : α) : s(f x, f y) = s(f a, f b) ↔ s(x, y) = s(a, b) := by
  simp only [Sym2.eq_iff, hf.eq_iff]

lemma locMap_adj_iff (k : ℕ) (i j : Fin 13) :
    (HGraph (k + 1)).Adj (locMap k i) (locMap k j) ↔ locAdj i j = true := by
  have hinj := (hTupleMap_injective_and_adj k).1
  have hadj := (hTupleMap_injective_and_adj k).2
  dsimp only [locMap]
  rcases hi : locEquiv i with x | x <;> rcases hj : locEquiv j with y | y
  · have hA_eq : hA k = hTupleMap k 0 := rfl
    have hB_eq : hB k = hTupleMap k 1 := rfl
    have hC_eq : hC k = hTupleMap k 2 := rfl
    simp only [Sum.map_inl, hGraph_succ_adj_inl_inl, hadj x y, hGadgetGraph_adj,
      hA_eq, hB_eq, hC_eq, ne_eq, sym2_eq_of_injective hinj]
    have hi' : i = locEquiv.symm (.inl x) := by rw [← hi, Equiv.symm_apply_apply]
    have hj' : j = locEquiv.symm (.inl y) := by rw [← hj, Equiv.symm_apply_apply]
    subst hi'; subst hj'
    revert x y; decide
  · have hA_eq : hA k = hTupleMap k 0 := rfl
    have hB_eq : hB k = hTupleMap k 1 := rfl
    have hC_eq : hC k = hTupleMap k 2 := rfl
    simp only [Sum.map_inl, Sum.map_inr, id_eq, hGraph_succ_adj_inl_inr, hCrossProp_iff,
      hA_eq, hB_eq, hC_eq, hinj.eq_iff]
    have hi' : i = locEquiv.symm (.inl x) := by rw [← hi, Equiv.symm_apply_apply]
    have hj' : j = locEquiv.symm (.inr y) := by rw [← hj, Equiv.symm_apply_apply]
    subst hi'; subst hj'
    cases y <;> (revert x; decide)
  · have hA_eq : hA k = hTupleMap k 0 := rfl
    have hB_eq : hB k = hTupleMap k 1 := rfl
    have hC_eq : hC k = hTupleMap k 2 := rfl
    simp only [Sum.map_inr, Sum.map_inl, id_eq, hGraph_succ_adj_inr_inl, hCrossProp_iff,
      hA_eq, hB_eq, hC_eq, hinj.eq_iff]
    have hi' : i = locEquiv.symm (.inr x) := by rw [← hi, Equiv.symm_apply_apply]
    have hj' : j = locEquiv.symm (.inl y) := by rw [← hj, Equiv.symm_apply_apply]
    subst hi'; subst hj'
    cases x <;> (revert y; decide)
  · simp only [Sum.map_inr, id_eq, hGraph_succ_adj_inr_inr]
    have hi' : i = locEquiv.symm (.inr x) := by rw [← hi, Equiv.symm_apply_apply]
    have hj' : j = locEquiv.symm (.inr y) := by rw [← hj, Equiv.symm_apply_apply]
    subst hi'; subst hj'
    cases x <;> cases y <;> decide

/-- Boolean edge-chain checker for `Fin 13` local gadget walks. -/
@[expose] def locChain : List (Fin 13) → Bool
  | [] | [_] => true
  | a :: b :: rest => locAdj a b && locChain (b :: rest)

/-- Boolean duplicate-freeness checker for `Fin 13` vertex lists. -/
@[expose] def locNodup : List (Fin 13) → Bool
  | [] => true
  | a :: rest => !(rest.elem a) && locNodup rest

lemma locNodup_iff : ∀ {L : List (Fin 13)}, locNodup L = true ↔ L.Nodup
  | [] => by simp [locNodup]
  | a :: rest => by
    simp only [locNodup, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      List.elem_iff, List.nodup_cons, locNodup_iff]

private lemma isEdgeChain_locMap (k : ℕ) :
    ∀ {L : List (Fin 13)}, locChain L = true → IsEdgeChain (HGraph (k + 1)) (L.map (locMap k))
  | [], _ | [_], _ => trivial
  | a :: b :: rest, h => by
    simp only [locChain, Bool.and_eq_true] at h
    exact ⟨(locMap_adj_iff k a b).mpr h.1, isEdgeChain_locMap k h.2⟩

private lemma locChain_append_cons : ∀ (l : List (Fin 13)) (a b : Fin 13) (r : List (Fin 13)),
    locChain (l ++ a :: b :: r) = (locChain (l ++ [a]) && locAdj a b && locChain (b :: r))
  | [], _, _, _ => by simp [locChain]
  | [x], a, b, r => by simp [locChain, Bool.and_assoc]
  | x :: y :: xs, a, b, r => by
    change (locAdj x y && locChain ((y :: xs) ++ a :: b :: r)) =
      ((locAdj x y && locChain ((y :: xs) ++ [a])) && locAdj a b && locChain (b :: r))
    rw [locChain_append_cons (y :: xs) a b r]
    simp only [Bool.and_assoc]

lemma seg_locMap (k : ℕ) (l : List (Fin 13)) (a b : Fin 13)
    (ha : l.head? = some a := by rfl) (hb : l.getLast? = some b := by rfl)
    (hc : locChain l = true := by decide) (hnd : locNodup l = true := by decide) :
    Seg (HGraph (k + 1)) (locMap k a) (locMap k b) (l.map (locMap k)) :=
  ⟨by rw [List.head?_map, ha]; rfl,
   by rw [List.getLast?_map, hb]; rfl,
   isEdgeChain_locMap k hc,
   (locNodup_iff.mp hnd).map (locMap_injective k)⟩

/-- Checks that every `HVert k` vertex appearing in `l` lies among the forbidden `Fin 7` indices. -/
@[expose] def allowedInl (l : List (Fin 13)) (forbid : List (Fin 7)) : Bool :=
  l.all fun i ↦ match locEquiv i with | .inl j => forbid.elem j | .inr _ => true

lemma disjoint_locMap_inl (k : ℕ) {l : List (Fin 13)} {forbid : List (Fin 7)}
    {P : List (HVert k)} (hP : ∀ j ∈ forbid, hTupleMap k j ∉ P)
    (hall : allowedInl l forbid = true) :
    ∀ z ∈ l.map (locMap k), z ∉ P.map Sum.inl := by
  intro z hz hzP
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
  obtain ⟨w, hw, heq⟩ := List.mem_map.mp hzP
  have hi_ok := List.all_eq_true.mp hall i hi
  dsimp only [locMap] at heq
  rcases hloc : locEquiv i with j | y
  · rw [hloc] at heq hi_ok
    simp only [Sum.map_inl, Sum.inl.injEq] at heq
    exact hP j (List.mem_of_elem_eq_true hi_ok) (heq ▸ hw)
  · rw [hloc] at heq
    cases heq

lemma assemble_prefix (k : ℕ) {s₀ : Fin 13} {w : HVert (k + 1)}
    {seg' : List (HVert (k + 1))} {forbid : List (Fin 7)} {P : List (HVert k)}
    (hseg : Seg (HGraph (k + 1)) (locMap k s₀) w seg')
    (hmem_seg : ∀ z ∈ seg', z ∈ P.map Sum.inl)
    (hP : ∀ j ∈ forbid, hTupleMap k j ∉ P)
    (pref : List (Fin 13)) (u : Fin 13)
    (hu : pref.head? = some u := by rfl)
    (hch : locChain (pref ++ [s₀]) = true := by decide)
    (hnd : locNodup pref = true := by decide)
    (hall : allowedInl pref forbid = true := by decide) :
    Seg (HGraph (k + 1)) (locMap k u) w (pref.map (locMap k) ++ seg') := by
  have hp_ne : pref ≠ [] := fun h ↦ by simp [h] at hu
  obtain ⟨p_last, hp_last⟩ := exists_getLast?_of_ne_nil hp_ne
  obtain ⟨p_init, rfl⟩ := exists_append_singleton_of_getLast? hp_last
  have hch' : (locChain (p_init ++ [p_last]) && locAdj p_last s₀ && locChain [s₀]) = true := by
    simpa only [List.append_assoc, List.singleton_append,
      locChain_append_cons p_init p_last s₀ []] using hch
  simp only [Bool.and_eq_true] at hch'
  have hseg_p := seg_locMap k (p_init ++ [p_last]) u p_last hu hp_last hch'.1.1 hnd
  have hadj : (HGraph (k + 1)).Adj (locMap k p_last) (locMap k s₀) :=
    (locMap_adj_iff k p_last s₀).mpr hch'.1.2
  have hdisj := disjoint_locMap_inl k hP hall
  exact hseg_p.append hseg hadj (fun z hz hz' ↦ hdisj z hz (hmem_seg z hz'))

lemma assemble_sandwich (k : ℕ) {s₀ s₁ : Fin 13}
    {seg' : List (HVert (k + 1))} {forbid : List (Fin 7)} {P : List (HVert k)}
    (hseg : Seg (HGraph (k + 1)) (locMap k s₀) (locMap k s₁) seg')
    (hmem_seg : ∀ z ∈ seg', z ∈ P.map Sum.inl)
    (hP : ∀ j ∈ forbid, hTupleMap k j ∉ P)
    (pref suff : List (Fin 13)) (u v : Fin 13)
    (hu : pref.head? = some u := by rfl)
    (hv : suff.getLast? = some v := by rfl)
    (hch_p : locChain (pref ++ [s₀]) = true := by decide)
    (hch_s : locChain (s₁ :: suff) = true := by decide)
    (hnd : locNodup (pref ++ suff) = true := by decide)
    (hall : allowedInl (pref ++ suff) forbid = true := by decide) :
    Seg (HGraph (k + 1)) (locMap k u) (locMap k v)
      (pref.map (locMap k) ++ seg' ++ suff.map (locMap k)) := by
  have hnd_ps := List.nodup_append.mp (locNodup_iff.mp hnd)
  have hall_p : allowedInl pref forbid = true :=
    List.all_eq_true.mpr fun i hi ↦ List.all_eq_true.mp hall i (List.mem_append_left _ hi)
  have hall_s : allowedInl suff forbid = true :=
    List.all_eq_true.mpr fun i hi ↦ List.all_eq_true.mp hall i (List.mem_append_right _ hi)
  have hleft := assemble_prefix k hseg hmem_seg hP pref u hu hch_p
    (locNodup_iff.mpr hnd_ps.1) hall_p
  rcases suff with _ | ⟨s_head, s_tail⟩
  · simp at hv
  · simp only [locChain, Bool.and_eq_true] at hch_s
    have hseg_s := seg_locMap k (s_head :: s_tail) s_head v rfl hv hch_s.2
      (locNodup_iff.mpr hnd_ps.2.1)
    have hadj_s : (HGraph (k + 1)).Adj (locMap k s₁) (locMap k s_head) :=
      (locMap_adj_iff k s₁ s_head).mpr hch_s.1
    have hdisj_s := disjoint_locMap_inl k hP hall_s
    refine hleft.append hseg_s hadj_s (fun z hz hz_s ↦ ?_)
    rcases List.mem_append.mp hz with hz_p | hz_seg
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz_p
      obtain ⟨j, hj, heq⟩ := List.mem_map.mp hz_s
      exact hnd_ps.2.2 i hi j hj (locMap_injective k heq.symm)
    · exact hdisj_s z hz_s (hmem_seg z hz_seg)

lemma replace_block {k : ℕ} {u₀ v₀ x y : HVert k} {l₁ sub l₂ : List (HVert k)}
    {R : List (HVert (k + 1))}
    (hseg : Seg (HGraph k) u₀ v₀ (l₁ ++ sub ++ l₂))
    (hx : sub.head? = some x) (hy : sub.getLast? = some y)
    (havoid_l : ∀ e ∈ consecPairs (l₁ ++ [x]), e ≠ s(hA k, hC k) ∧ e ≠ s(hB k, hC k))
    (havoid_r : ∀ e ∈ consecPairs (y :: l₂), e ≠ s(hA k, hC k) ∧ e ≠ s(hB k, hC k))
    (hR : Seg (HGraph (k + 1)) (.inl x) (.inl y) R)
    (hR_inl : ∀ w : HVert k, .inl w ∈ R → w ∈ sub) :
    Seg (HGraph (k + 1)) (.inl u₀) (.inl v₀) (l₁.map Sum.inl ++ R ++ l₂.map Sum.inl) := by
  have hsub_ne : sub ≠ [] := fun h ↦ by simp [h] at hx
  have hnd1 := List.nodup_append.mp hseg.2.2.2
  have hnd2 := List.nodup_append.mp hnd1.1
  have hleft : Seg (HGraph (k + 1)) (.inl u₀) (.inl y) (l₁.map Sum.inl ++ R) := by
    rcases l₁ with _ | ⟨a, l₁'⟩
    · have hu₀ : x = u₀ := by
        have h1 := hseg.1
        rw [List.nil_append, List.head?_append_of_ne_nil _ hsub_ne, hx, Option.some.injEq] at h1
        exact h1
      simpa [hu₀] using hR
    · have hu₀ : a = u₀ := by
        have h1 := hseg.1
        simp only [List.cons_append, List.head?_cons, Option.some.injEq] at h1
        exact h1
      subst hu₀
      obtain ⟨w, hw⟩ := exists_getLast?_of_ne_nil (List.cons_ne_nil a l₁')
      obtain ⟨sub_tail, hsub_eq⟩ := exists_cons_of_head? hx
      have hsub_sp : (a :: l₁') ++ sub ++ l₂ =
          [] ++ ((a :: l₁') ++ [x]) ++ (sub_tail ++ l₂) := by simp [hsub_eq]
      have hchain_lx : IsEdgeChain (HGraph k) ((a :: l₁') ++ [x]) :=
        (hsub_sp ▸ hseg.2.2.1).of_sublist
      have hlift_lx := isEdgeChain_inl_of_avoid hchain_lx
        (fun hm ↦ (havoid_l _ hm).1 rfl) (fun hm ↦ (havoid_l _ hm).2 rfl)
      obtain ⟨l_init, hl_eq⟩ := exists_append_singleton_of_getLast? hw
      have hadj_wx : (HGraph (k + 1)).Adj (.inl w) (.inl x) := by
        have hmem : s((Sum.inl w : HVert (k + 1)), Sum.inl x) ∈
            consecPairs (((a :: l₁') ++ [x]).map (Sum.inl : HVert k → HVert (k + 1))) := by
          rw [consecPairs_map]
          refine List.mem_map.mpr ⟨s(w, x), ?_, rfl⟩
          rw [hl_eq, List.append_assoc]
          exact mem_consecPairs_append_right (by simp [consecPairs])
        simpa using isEdgeChain_iff_consecPairs.mp hlift_lx _ hmem
      have hchain_l : IsEdgeChain (HGraph (k + 1)) ((a :: l₁').map Sum.inl) := by
        have hsp : ((a :: l₁') ++ [x]).map (Sum.inl : HVert k → HVert (k + 1)) =
            [] ++ (a :: l₁').map Sum.inl ++ ([(Sum.inl x : HVert (k + 1))]) := by simp
        exact (hsp ▸ hlift_lx).of_sublist
      have hseg_l : Seg (HGraph (k + 1)) (.inl a) (.inl w) ((a :: l₁').map Sum.inl) :=
        ⟨rfl, by rw [List.getLast?_map, hw]; rfl, hchain_l, hnd2.1.map Sum.inl_injective⟩
      exact hseg_l.append hR hadj_wx (fun _ hz hzR ↦ by
        obtain ⟨z₀, hz₀, rfl⟩ := List.mem_map.mp hz
        exact hnd2.2.2 z₀ hz₀ z₀ (hR_inl z₀ hzR) rfl)
  rcases l₂ with _ | ⟨b, l₂'⟩
  · have hv₀ : y = v₀ := by
      have h2 := hseg.2.1
      rw [List.append_nil, List.getLast?_append_of_ne_nil _ hsub_ne, hy, Option.some.injEq] at h2
      exact h2
    simpa [hv₀] using hleft
  · obtain ⟨w, hw⟩ := exists_getLast?_of_ne_nil (List.cons_ne_nil b l₂')
    have hv₀ : w = v₀ := by
      have h2 := hseg.2.1
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b l₂'), hw, Option.some.injEq] at h2
      exact h2
    subst hv₀
    obtain ⟨sub_init, hsub_eq⟩ := exists_append_singleton_of_getLast? hy
    have hsub_sp : l₁ ++ sub ++ (b :: l₂') =
        (l₁ ++ sub_init) ++ (y :: b :: l₂') ++ [] := by simp [hsub_eq]
    have hchain_yr : IsEdgeChain (HGraph k) (y :: b :: l₂') :=
      (hsub_sp ▸ hseg.2.2.1).of_sublist
    have hlift_yr := isEdgeChain_inl_of_avoid hchain_yr
      (fun hm ↦ (havoid_r _ hm).1 rfl) (fun hm ↦ (havoid_r _ hm).2 rfl)
    have hadj_yb : (HGraph (k + 1)).Adj (.inl y) (.inl b) := hlift_yr.1
    have hseg_r : Seg (HGraph (k + 1)) (.inl b) (.inl w) ((b :: l₂').map Sum.inl) :=
      ⟨rfl, by rw [List.getLast?_map, hw]; rfl, hlift_yr.2, hnd1.2.1.map Sum.inl_injective⟩
    refine hleft.append hseg_r hadj_yb (fun _ hz hzr ↦ ?_)
    obtain ⟨z₀, hz₀, rfl⟩ := List.mem_map.mp hzr
    rcases List.mem_append.mp hz with hzl | hzR
    · obtain ⟨z₁, hz₁, heq⟩ := List.mem_map.mp hzl
      exact hnd1.2.2 z₀ (List.mem_append_left _ (Sum.inl.inj heq ▸ hz₁)) z₀ hz₀ rfl
    · exact hnd1.2.2 z₀ (List.mem_append_right _ (hR_inl z₀ hzR)) z₀ hz₀ rfl


end Papers.arxiv_2506_09667.PlanarHam
