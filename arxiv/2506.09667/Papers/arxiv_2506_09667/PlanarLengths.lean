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

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto

/-!
# Base Case and Forbidden Odd Path Lengths in $H_k$ (`arXiv:2506.09667`)

This module formalizes Lemma 1 and Lemma 3 on the cubic planar graph family $H_k$ of Jan
Goedgebeur, Jorik Jooken, Michiel Provoost, and Carol T. Zamfirescu, *On a conjecture of Faudree
and Schelp* (`arXiv:2506.09667v1`), under standard Lean axioms:

1. **Base case $H_0$**: Hamiltonian-connectedness of `H0Graph` via a
   verified table of 120 explicit Hamiltonian vertex sequences, absence of simple `a`–`c` paths of
   lengths `3`, `5`, `7`, `9` via a sound bounded path search, and the combined statement
   `lemma1_baseCaseH`.
2. **Forbidden odd path lengths in $H_k$**: inductive proof on `k` that
   `HGraph k` has no simple path between the adjacent active vertices `hA k` and `hC k` of any odd
   length in `[3, 9 + 4 * k]`, following the five-case gadget-excursion analysis of the paper.

## Main declarations

* `Papers.arxiv_2506_09667.isHamiltonianConnected_h0Graph`,
  `Papers.arxiv_2506_09667.not_exists_odd_path_h0Graph`,
  `Papers.arxiv_2506_09667.lemma1_baseCaseH`.
* `Papers.arxiv_2506_09667.not_exists_odd_path_hGraph_hA_hC`,
  `Papers.arxiv_2506_09667.not_exists_odd_path_hGraph_hA_hC_of_odd`,
  `Papers.arxiv_2506_09667.exists_adj_not_exists_odd_path_hGraph`.

## Source correspondence

* Section 2.1, Lemma 1 (`\label{lem:baseCaseH}`, `revision.tex:200-203`):
  `isHamiltonianConnected_h0Graph`, `not_exists_odd_path_h0Graph`, `lemma1_baseCaseH`.
* Section 2.1, Lemma 3 (`\label{lem:LengthH}`, `revision.tex:533-561`):
  `not_exists_odd_path_hGraph_hA_hC`, `not_exists_odd_path_hGraph_hA_hC_of_odd`,
  `exists_adj_not_exists_odd_path_hGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_09667

open Finset Function SimpleGraph

/-! ### 1. Lemma 1: Base Case $H_0$ -/

private def h0HamTable : List (List (Fin 16)) :=
  [[0,2,3,12,14,13,11,10,9,15,8,6,5,7,4,1], [0,1,4,7,5,6,8,15,9,10,11,13,14,12,3,2],
   [0,1,4,7,5,6,8,15,14,12,11,13,10,9,2,3], [0,1,3,2,9,10,13,11,12,14,15,8,6,5,7,4],
   [0,2,9,15,14,13,10,11,12,3,1,4,7,8,6,5], [0,1,3,2,9,10,13,11,12,14,15,8,7,4,5,6],
   [0,1,3,2,9,10,13,11,12,14,15,8,6,5,4,7], [0,2,9,15,14,13,10,11,12,3,1,4,7,5,6,8],
   [0,1,4,7,5,6,8,15,14,13,10,11,12,3,2,9], [0,1,4,7,5,6,8,15,9,2,3,12,14,13,11,10],
   [0,1,4,7,5,6,8,15,9,2,3,12,14,13,10,11], [0,1,4,7,5,6,8,15,14,13,11,10,9,2,3,12],
   [0,1,4,7,5,6,8,15,14,12,3,2,9,10,11,13], [0,1,4,7,5,6,8,15,9,2,3,12,11,10,13,14],
   [0,2,9,10,11,13,14,12,3,1,4,7,5,6,8,15], [1,0,6,5,4,7,8,15,9,10,11,13,14,12,3,2],
   [1,0,6,5,4,7,8,15,14,12,11,13,10,9,2,3], [1,0,2,3,12,14,13,11,10,9,15,8,6,5,7,4],
   [1,3,12,11,10,13,14,15,9,2,0,6,8,7,4,5], [1,0,2,3,12,14,13,11,10,9,15,8,7,4,5,6],
   [1,0,2,3,12,14,13,11,10,9,15,8,6,5,4,7], [1,3,12,11,10,13,14,15,9,2,0,6,5,4,7,8],
   [1,0,6,5,4,7,8,15,14,13,10,11,12,3,2,9], [1,0,6,5,4,7,8,15,9,2,3,12,14,13,11,10],
   [1,0,6,5,4,7,8,15,9,2,3,12,14,13,10,11], [1,0,6,5,4,7,8,15,14,13,11,10,9,2,3,12],
   [1,0,6,5,4,7,8,15,14,12,3,2,9,10,11,13], [1,0,6,5,4,7,8,15,9,2,3,12,11,10,13,14],
   [1,3,12,14,13,11,10,9,2,0,6,5,4,7,8,15], [2,0,1,4,7,5,6,8,15,9,10,11,13,14,12,3],
   [2,0,1,3,12,14,13,11,10,9,15,8,6,5,7,4], [2,0,6,8,15,9,10,11,13,14,12,3,1,4,7,5],
   [2,0,1,3,12,14,13,11,10,9,15,8,7,4,5,6], [2,0,1,3,12,14,13,11,10,9,15,8,6,5,4,7],
   [2,0,6,5,7,4,1,3,12,14,13,11,10,9,15,8], [2,0,6,8,7,5,4,1,3,12,11,10,13,14,15,9],
   [2,0,6,8,7,5,4,1,3,12,11,13,14,15,9,10], [2,0,6,8,7,5,4,1,3,12,14,15,9,10,13,11],
   [2,3,1,0,6,5,4,7,8,15,9,10,11,13,14,12], [2,0,6,8,7,5,4,1,3,12,11,10,9,15,14,13],
   [2,0,6,8,7,5,4,1,3,12,11,13,10,9,15,14], [2,0,6,8,7,5,4,1,3,12,14,13,11,10,9,15],
   [3,1,0,2,9,10,13,11,12,14,15,8,6,5,7,4], [3,1,4,7,8,15,14,12,11,13,10,9,2,0,6,5],
   [3,1,0,2,9,10,13,11,12,14,15,8,7,4,5,6], [3,1,0,2,9,10,13,11,12,14,15,8,6,5,4,7],
   [3,1,4,7,5,6,0,2,9,10,13,11,12,14,15,8], [3,2,0,1,4,7,5,6,8,15,14,12,11,13,10,9],
   [3,1,4,5,7,8,6,0,2,9,15,14,12,11,13,10], [3,2,0,1,4,7,5,6,8,15,9,10,13,14,12,11],
   [3,1,4,5,7,8,6,0,2,9,15,14,13,10,11,12], [3,1,4,5,7,8,6,0,2,9,15,14,12,11,10,13],
   [3,2,0,1,4,7,5,6,8,15,9,10,13,11,12,14], [3,1,4,5,7,8,6,0,2,9,10,13,11,12,14,15],
   [4,1,3,12,11,10,13,14,15,9,2,0,6,8,7,5], [4,1,0,2,3,12,14,13,11,10,9,15,8,7,5,6],
   [4,1,0,2,3,12,14,13,11,10,9,15,8,6,5,7], [4,1,3,12,11,10,13,14,15,9,2,0,6,5,7,8],
   [4,1,0,6,5,7,8,15,14,13,10,11,12,3,2,9], [4,1,0,6,5,7,8,15,9,2,3,12,14,13,11,10],
   [4,1,0,6,5,7,8,15,9,2,3,12,14,13,10,11], [4,1,0,6,5,7,8,15,14,13,11,10,9,2,3,12],
   [4,1,0,6,5,7,8,15,14,12,3,2,9,10,11,13], [4,1,0,6,5,7,8,15,9,2,3,12,11,10,13,14],
   [4,1,3,12,14,13,11,10,9,2,0,6,5,7,8,15], [5,4,7,8,15,14,12,11,13,10,9,2,3,1,0,6],
   [5,4,1,3,12,11,10,13,14,15,9,2,0,6,8,7], [5,6,0,2,9,15,14,13,10,11,12,3,1,4,7,8],
   [5,6,0,1,4,7,8,15,14,13,10,11,12,3,2,9], [5,4,7,8,6,0,1,3,2,9,15,14,12,11,13,10],
   [5,6,0,1,4,7,8,15,9,2,3,12,14,13,10,11], [5,4,7,8,6,0,1,3,2,9,15,14,13,10,11,12],
   [5,4,7,8,6,0,1,3,2,9,15,14,12,11,10,13], [5,6,0,1,4,7,8,15,9,2,3,12,11,10,13,14],
   [5,4,7,8,6,0,1,3,2,9,10,13,11,12,14,15], [6,5,4,1,0,2,3,12,14,13,11,10,9,15,8,7],
   [6,0,2,9,15,14,13,10,11,12,3,1,4,5,7,8], [6,0,1,4,5,7,8,15,14,13,10,11,12,3,2,9],
   [6,0,1,4,5,7,8,15,9,2,3,12,14,13,11,10], [6,0,1,4,5,7,8,15,9,2,3,12,14,13,10,11],
   [6,0,1,4,5,7,8,15,14,13,11,10,9,2,3,12], [6,0,1,4,5,7,8,15,14,12,3,2,9,10,11,13],
   [6,0,1,4,5,7,8,15,9,2,3,12,11,10,13,14], [6,0,2,9,10,11,13,14,12,3,1,4,5,7,8,15],
   [7,4,5,6,0,1,3,2,9,10,13,11,12,14,15,8], [7,4,5,6,8,15,14,13,10,11,12,3,1,0,2,9],
   [7,4,5,6,8,15,9,2,0,1,3,12,14,13,11,10], [7,4,5,6,8,15,9,2,0,1,3,12,14,13,10,11],
   [7,4,5,6,8,15,14,13,11,10,9,2,0,1,3,12], [7,4,5,6,8,15,14,12,3,1,0,2,9,10,11,13],
   [7,4,5,6,8,15,9,2,0,1,3,12,11,10,13,14], [7,5,4,1,3,12,14,13,11,10,9,2,0,6,8,15],
   [8,6,5,7,4,1,0,2,3,12,11,10,13,14,15,9], [8,6,5,7,4,1,0,2,3,12,11,13,14,15,9,10],
   [8,6,5,7,4,1,0,2,3,12,14,15,9,10,13,11], [8,7,4,5,6,0,1,3,2,9,15,14,13,10,11,12],
   [8,6,5,7,4,1,0,2,3,12,11,10,9,15,14,13], [8,6,5,7,4,1,0,2,3,12,11,13,10,9,15,14],
   [8,6,5,7,4,1,0,2,3,12,14,13,11,10,9,15], [9,2,3,1,0,6,5,4,7,8,15,14,12,11,13,10],
   [9,10,13,14,15,8,6,5,7,4,1,0,2,3,12,11], [9,2,3,1,0,6,5,4,7,8,15,14,13,10,11,12],
   [9,2,3,1,0,6,5,4,7,8,15,14,12,11,10,13], [9,10,13,11,12,3,2,0,1,4,7,5,6,8,15,14],
   [9,2,0,6,8,7,5,4,1,3,12,11,10,13,14,15], [10,9,15,8,6,5,7,4,1,0,2,3,12,14,13,11],
   [10,9,2,3,1,0,6,5,4,7,8,15,14,13,11,12], [10,9,2,3,1,0,6,5,4,7,8,15,14,12,11,13],
   [10,9,15,8,6,5,7,4,1,0,2,3,12,11,13,14], [10,9,2,0,6,8,7,5,4,1,3,12,11,13,14,15],
   [11,10,13,14,15,9,2,0,6,8,7,5,4,1,3,12], [11,10,9,15,8,6,5,7,4,1,0,2,3,12,14,13],
   [11,12,3,2,0,1,4,7,5,6,8,15,9,10,13,14], [11,10,13,14,12,3,1,4,5,7,8,6,0,2,9,15],
   [12,11,10,9,2,3,1,0,6,5,4,7,8,15,14,13], [12,3,2,0,1,4,7,5,6,8,15,9,10,11,13,14],
   [12,3,1,4,5,7,8,6,0,2,9,10,11,13,14,15], [13,10,11,12,3,1,4,5,7,8,6,0,2,9,15,14],
   [13,11,10,9,2,0,6,8,7,5,4,1,3,12,14,15], [14,12,11,13,10,9,2,3,1,0,6,5,4,7,8,15]]

private def h0PairIdx (u v : Fin 16) : ℕ :=
  u.val * (31 - u.val) / 2 + (v.val - u.val - 1)

private def isH0Chain : List (Fin 16) → Bool
  | [] | [_] => true
  | x :: y :: rest => h0Adj x y && isH0Chain (y :: rest)

private def isH0HamList (u v : Fin 16) (l : List (Fin 16)) : Bool :=
  l.length == 16 && l.head? == some u && l.getLast? == some v &&
    isH0Chain l && (List.finRange 16).all (fun w ↦ l.contains w)

private def checkH0HamRow (u : Fin 16) : Bool :=
  (List.finRange 16).all fun v ↦
    if u.val < v.val then isH0HamList u v (h0HamTable.getD (h0PairIdx u v) []) else true

private lemma checkH0HamRow_all : ∀ u : Fin 16, checkH0HamRow u = true := by decide

private lemma exists_walk_of_isH0Chain :
    ∀ (l : List (Fin 16)) (u v : Fin 16),
      l.head? = some u → l.getLast? = some v → isH0Chain l = true →
      ∃ p : H0Graph.Walk u v, p.support = l
  | [], _, _, hhead, _, _ => by simp at hhead
  | [x], u, v, hhead, hlast, _ => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhead; subst hlast; exact ⟨Walk.nil, rfl⟩
  | x :: y :: rest, u, v, hhead, hlast, hchain => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead; simp only [isH0Chain, Bool.and_eq_true] at hchain
    have hlast' : (y :: rest).getLast? = some v := by
      simpa [List.getLast?_cons_cons] using hlast
    obtain ⟨q, hq⟩ := exists_walk_of_isH0Chain (y :: rest) y v rfl hlast' hchain.2
    exact ⟨Walk.cons ((h0Graph_adj x y).mpr hchain.1) q, by simp [hq]⟩

private lemma exists_ham_walk_h0Graph_of_lt {u v : Fin 16} (huv : u.val < v.val) :
    ∃ p : H0Graph.Walk u v, p.IsPath ∧ ∀ w : Fin 16, w ∈ p.support := by
  have hv := List.all_eq_true.mp (checkH0HamRow_all u) v (List.mem_finRange v)
  simp only [huv, ↓reduceIte, isH0HamList, Bool.and_eq_true, beq_iff_eq] at hv
  obtain ⟨⟨⟨⟨hlen, hhead⟩, hlast⟩, hchain⟩, hall⟩ := hv
  obtain ⟨p, hsupp⟩ :=
    exists_walk_of_isH0Chain (h0HamTable.getD (h0PairIdx u v) []) u v hhead hlast hchain
  have hmem : ∀ w : Fin 16, w ∈ p.support := fun w ↦ by
    rw [hsupp]; exact List.mem_of_elem_eq_true (List.all_eq_true.mp hall w (List.mem_finRange w))
  have hnodup : p.support.Nodup := by
    have hle := Finset.card_le_card (s := (Finset.univ : Finset (Fin 16)))
      (t := p.support.toFinset) (fun w _ ↦ List.mem_toFinset.mpr (hmem w))
    rw [Finset.card_univ, Fintype.card_fin, List.card_toFinset] at hle
    have hps : p.support.length = 16 := by rw [hsupp, hlen]
    exact List.nodup_iff_le_length_dedup.mpr (by omega)
  exact ⟨p, Walk.IsPath.mk' hnodup, hmem⟩

/-- The 16-vertex cubic base graph `H0Graph` is Hamiltonian-connected. -/
theorem isHamiltonianConnected_h0Graph : H0Graph.IsHamiltonianConnected := by
  rw [SimpleGraph.isHamiltonianConnected_iff]
  intro u v huv
  rcases Nat.lt_or_gt_of_ne (fun h ↦ huv (Fin.ext h)) with hlt | hgt
  · exact exists_ham_walk_h0Graph_of_lt hlt
  · obtain ⟨p, hp, hmem⟩ := exists_ham_walk_h0Graph_of_lt hgt
    exact ⟨p.reverse, hp.reverse, fun w ↦ by simpa using hmem w⟩

private def h0Nbrs (u : Fin 16) : List (Fin 16) :=
  match u.val with
  | 0 => [1, 2, 6] | 1 => [0, 3, 4] | 2 => [0, 3, 9] | 3 => [1, 2, 12]
  | 4 => [1, 5, 7] | 5 => [4, 6, 7] | 6 => [0, 5, 8] | 7 => [4, 5, 8]
  | 8 => [6, 7, 15] | 9 => [2, 10, 15] | 10 => [9, 11, 13] | 11 => [10, 12, 13]
  | 12 => [3, 11, 14] | 13 => [10, 11, 14] | 14 => [12, 13, 15] | _ => [8, 9, 14]

private lemma mem_h0Nbrs_of_adj {u v : Fin 16} (h : H0Graph.Adj u v) : v ∈ h0Nbrs u := by
  have hall : ∀ x : Fin 16, (List.finRange 16).all (fun y ↦ !h0Adj x y || (h0Nbrs x).contains y) =
      true := by decide
  have hy := List.all_eq_true.mp (hall u) v (List.mem_finRange v)
  have hadj : h0Adj u v = true := (h0Graph_adj u v).mp h
  simp only [hadj, Bool.not_true, Bool.false_or] at hy
  exact List.mem_of_elem_eq_true hy

private def hasH0SimplePath : ℕ → List (Fin 16) → Fin 16 → Fin 16 → Bool
  | 0, _, u, target => u == target
  | n + 1, vis, u, target =>
    (h0Nbrs u).any fun w ↦ !vis.contains w && hasH0SimplePath n (w :: vis) w target

private lemma hasH0SimplePath_sound :
    ∀ {n : ℕ} {u target : Fin 16} (p : H0Graph.Walk u target) (vis : List (Fin 16)),
      p.IsPath → p.length = n → (∀ x ∈ p.support.tail, x ∉ vis) →
      hasH0SimplePath n vis u target = true
  | 0, _, _, Walk.nil, _, _, _, _ => by simp [hasH0SimplePath]
  | 0, _, _, Walk.cons _ _, _, _, hlen, _ => by simp at hlen
  | _ + 1, _, _, Walk.nil, _, _, hlen, _ => by simp at hlen
  | n + 1, _, _, Walk.cons (v := w) h q, vis, hp, hlen, hdisj => by
    have hp' := (Walk.cons_isPath_iff h q).mp hp
    have hw_not_vis : w ∉ vis := hdisj w (by simp)
    have hq_disj : ∀ x ∈ q.support.tail, x ∉ w :: vis := by
      intro x hx; simp only [List.mem_cons, not_or]
      refine ⟨?_, hdisj x (by simp [List.mem_of_mem_tail hx])⟩
      rintro rfl
      cases q with
      | nil => simp at hx
      | cons _ r => exact (List.nodup_cons.mp hp'.1.support_nodup).1 (by simpa using hx)
    have hrec := hasH0SimplePath_sound q (w :: vis) hp'.1 (by simpa using hlen) hq_disj
    simp only [hasH0SimplePath, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨w, mem_h0Nbrs_of_adj h, ?_, hrec⟩
    cases hmem : vis.contains w
    · rfl
    · exact (hw_not_vis (List.mem_of_elem_eq_true hmem)).elim

private lemma hasH0SimplePath_10_13_false :
    hasH0SimplePath 3 [10] 10 13 = false ∧ hasH0SimplePath 5 [10] 10 13 = false ∧
    hasH0SimplePath 7 [10] 10 13 = false ∧ hasH0SimplePath 9 [10] 10 13 = false := by decide

/-- The base graph `H0Graph` contains no simple path of length `3`, `5`, `7`, or `9` between
vertices `10` (`hA 0`) and `13` (`hC 0`). -/
theorem not_exists_odd_path_h0Graph :
    ∀ ℓ ∈ ({3, 5, 7, 9} : Finset ℕ),
      ¬ ∃ p : H0Graph.Walk 10 13, p.IsPath ∧ p.length = ℓ := by
  intro ℓ hℓ ⟨p, hp, hlen⟩
  have hdisj : ∀ x ∈ p.support.tail, x ∉ ([10] : List (Fin 16)) := by
    intro x hx; simp only [List.mem_singleton]; rintro rfl
    cases p with
    | cons _ r => exact (List.nodup_cons.mp hp.support_nodup).1 (by simpa using hx)
  have htrue := hasH0SimplePath_sound p [10] hp hlen hdisj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
  rcases hℓ with rfl | rfl | rfl | rfl
  · rw [hasH0SimplePath_10_13_false.1] at htrue; cases htrue
  · rw [hasH0SimplePath_10_13_false.2.1] at htrue; cases htrue
  · rw [hasH0SimplePath_10_13_false.2.2.1] at htrue; cases htrue
  · rw [hasH0SimplePath_10_13_false.2.2.2] at htrue; cases htrue

/-- The base graph `H0Graph` is Hamiltonian-connected and admits no simple path of length `3`, `5`,
`7`, or `9` between `hA 0` and `hC 0`. -/
theorem lemma1_baseCaseH :
    H0Graph.IsHamiltonianConnected ∧
      ∀ ℓ ∈ ({3, 5, 7, 9} : Finset ℕ),
        ¬ ∃ p : H0Graph.Walk (hA 0) (hC 0), p.IsPath ∧ p.length = ℓ :=
  ⟨isHamiltonianConnected_h0Graph, not_exists_odd_path_h0Graph⟩

/-! ### 2. Lemma 3: Forbidden Odd Path Lengths in $H_k$ -/

private def hInlAdj (k : ℕ) (x y : HVert k) : Prop :=
  (HGraph (k + 1)).Adj (.inl x) (.inl y)

private lemma hInlAdj_iff (k : ℕ) (x y : HVert k) :
    hInlAdj k x y ↔
      (HGraph k).Adj x y ∧ s(x, y) ≠ s(hA k, hC k) ∧ s(x, y) ≠ s(hB k, hC k) :=
  hGraph_succ_adj_inl_inl k x y

private lemma hTuple_ne (k : ℕ) {i j : Fin 7} (hij : i ≠ j) :
    hTupleMap k i ≠ hTupleMap k j :=
  (hTupleMap_injective_and_adj k).1.ne hij

private lemma hInlAdj_hC_iff (k : ℕ) (y : HVert k) : hInlAdj k (hC k) y ↔ y = hD k := by
  rw [hInlAdj_iff, hGraph_adj_hC_iff]
  have hAD : hD k ≠ hA k := hTuple_ne k (i := 3) (j := 0) (by decide)
  have hBD : hD k ≠ hB k := hTuple_ne k (i := 3) (j := 1) (by decide)
  have hCD : hD k ≠ hC k := hTuple_ne k (i := 3) (j := 2) (by decide)
  constructor
  · rintro ⟨rfl | rfl | rfl, h1, h2⟩
    · exact absurd Sym2.eq_swap h1
    · exact absurd Sym2.eq_swap h2
    · rfl
  · rintro rfl; refine ⟨Or.inr (Or.inr rfl), ?_, ?_⟩
    · intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact hCD h2
      · exact hAD h2
    · intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact hCD h2
      · exact hBD h2

private lemma hInlAdj_hA_iff (k : ℕ) (y : HVert k) : hInlAdj k (hA k) y ↔ y = hB k ∨ y = hF k := by
  rw [hInlAdj_iff, hGraph_adj_hA_iff]
  have hAB : hA k ≠ hB k := hA_ne_hB k
  have hAC : hA k ≠ hC k := (hGraph_adj_hA_hC k).ne
  have hBC : hB k ≠ hC k := (hGraph_adj_hB_hC k).ne
  have hCF : hC k ≠ hF k := hTuple_ne k (i := 2) (j := 5) (by decide)
  constructor
  · rintro ⟨rfl | rfl | rfl, h1, _⟩
    · exact Or.inl rfl
    · exact absurd rfl h1
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · refine ⟨Or.inl rfl, ?_, ?_⟩ <;> intro h <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hBC h2
      · exact hAC h1
      · exact hAB h1
      · exact hAC h1
    · refine ⟨Or.inr (Or.inr rfl), ?_, ?_⟩ <;>
        intro h <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hCF h2.symm
      · exact hAC h1
      · exact hAB h1
      · exact hAC h1

private lemma hInlAdj_hB_iff (k : ℕ) (y : HVert k) : hInlAdj k (hB k) y ↔ y = hA k ∨ y = hE k := by
  rw [hInlAdj_iff, hGraph_adj_hB_iff]
  have hAB : hA k ≠ hB k := hA_ne_hB k
  have hAC : hA k ≠ hC k := (hGraph_adj_hA_hC k).ne
  have hBC : hB k ≠ hC k := (hGraph_adj_hB_hC k).ne
  have hCE : hC k ≠ hE k := hTuple_ne k (i := 2) (j := 4) (by decide)
  constructor
  · rintro ⟨rfl | rfl | rfl, _, h2⟩
    · exact Or.inl rfl
    · exact absurd rfl h2
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · refine ⟨Or.inl rfl, ?_, ?_⟩ <;> intro h <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hAB h1.symm
      · exact hBC h1
      · exact hAC h2
      · exact hBC h1
    · refine ⟨Or.inr (Or.inr rfl), ?_, ?_⟩ <;>
        intro h <;> rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hAB h1.symm
      · exact hBC h1
      · exact hCE h2.symm
      · exact hBC h1

private lemma exists_lift_inl_walk {k : ℕ} {u v : HVert (k + 1)} (p : (HGraph (k + 1)).Walk u v) :
    (∀ z ∈ p.support, ∃ x : HVert k, z = .inl x) →
    ∀ (a b : HVert k), u = .inl a → v = .inl b →
    ∃ q : (HGraph k).Walk a b,
      q.support.map (Sum.inl : HVert k → HVert (k + 1)) = p.support := by
  induction p with
  | nil =>
    intro _ a b ha hb
    have hab : a = b := Sum.inl.inj (ha.symm.trans hb)
    subst hab; exact ⟨Walk.nil, by simp [ha]⟩
  | @cons u w v h r ih =>
    intro hinl a b ha hb; subst ha
    obtain ⟨w', rfl⟩ := hinl w (by simp)
    obtain ⟨q, hq⟩ := ih (fun z hz ↦ hinl z (by simp [hz])) w' b rfl hb
    exact ⟨Walk.cons ((hGraph_succ_adj_inl_inl k a w').mp h).1 q, by simp [hq]⟩

private lemma isPath_and_length_of_map_inl {k : ℕ} {a b : HVert k}
    {p : (HGraph (k + 1)).Walk (.inl a) (.inl b)} {q : (HGraph k).Walk a b}
    (hp : p.IsPath) (hmap : q.support.map (Sum.inl : HVert k → HVert (k + 1)) = p.support) :
    q.IsPath ∧ q.length = p.length := by
  have hnd : (q.support.map (Sum.inl : HVert k → HVert (k + 1))).Nodup := hmap ▸ hp.support_nodup
  have hlen := congrArg List.length hmap
  simp only [List.length_map, Walk.length_support] at hlen
  exact ⟨Walk.IsPath.mk' (List.Nodup.of_map _ hnd), by omega⟩

private lemma not_mem_inl_hC_of_inl_path {k : ℕ} :
    ∀ {u v : HVert (k + 1)} (p : (HGraph (k + 1)).Walk u v),
      p.IsPath → (∀ z ∈ p.support, ∃ x : HVert k, z = .inl x) →
      u ≠ .inl (hC k) → v ≠ .inl (hC k) → (Sum.inl (hC k) : HVert (k + 1)) ∉ p.support
  | _, _, Walk.nil, _, _, hu, _ => by simp [Ne.symm hu]
  | u, _, Walk.cons (v := w) hadj q, hp, hinl, hu, hv => by
    simp only [Walk.support_cons, List.mem_cons, not_or]
    refine ⟨Ne.symm hu, ?_⟩
    have hp' := (Walk.cons_isPath_iff hadj q).mp hp
    by_cases hwc : w = .inl (hC k)
    · subst hwc
      cases q with
      | nil => exact (hv rfl).elim
      | @cons _ w2 _ hadj2 r =>
        obtain ⟨a, rfl⟩ := hinl u (by simp)
        obtain ⟨b, rfl⟩ := hinl w2 (by simp)
        have h1 : a = hD k := (hInlAdj_hC_iff k a).mp hadj.symm
        have h2 : b = hD k := (hInlAdj_hC_iff k b).mp hadj2
        subst h1; subst h2; exact (hp'.2 (by simp)).elim
    · exact not_mem_inl_hC_of_inl_path q hp'.1 (fun z hz ↦ hinl z (by simp [hz])) hwc hv

private lemma not_mem_inl_hA_of_inl_path_avoid_hB {k : ℕ} :
    ∀ {u v : HVert (k + 1)} (p : (HGraph (k + 1)).Walk u v),
      p.IsPath → (∀ z ∈ p.support, ∃ x : HVert k, z = .inl x) →
      (Sum.inl (hB k) : HVert (k + 1)) ∉ p.support →
      u ≠ .inl (hA k) → v ≠ .inl (hA k) → (Sum.inl (hA k) : HVert (k + 1)) ∉ p.support
  | _, _, Walk.nil, _, _, _, hu, _ => by simp [Ne.symm hu]
  | u, _, Walk.cons (v := w) hadj q, hp, hinl, hnoB, hu, hv => by
    simp only [Walk.support_cons, List.mem_cons, not_or]
    refine ⟨Ne.symm hu, ?_⟩
    have hp' := (Walk.cons_isPath_iff hadj q).mp hp
    have hnoB_q : (Sum.inl (hB k) : HVert (k + 1)) ∉ q.support := fun h ↦ hnoB (by simp [h])
    by_cases hwa : w = .inl (hA k)
    · subst hwa
      cases q with
      | nil => exact (hv rfl).elim
      | @cons _ w2 _ hadj2 r =>
        obtain ⟨a, rfl⟩ := hinl u (by simp)
        obtain ⟨b, rfl⟩ := hinl w2 (by simp)
        have haB : a ≠ hB k := by rintro rfl; exact hnoB (by simp)
        have hbB : b ≠ hB k := by rintro rfl; exact hnoB_q (by simp)
        have h1 : a = hF k := ((hInlAdj_hA_iff k a).mp hadj.symm).resolve_left haB
        have h2 : b = hF k := ((hInlAdj_hA_iff k b).mp hadj2).resolve_left hbB
        subst h1; subst h2; exact (hp'.2 (by simp)).elim
    · exact not_mem_inl_hA_of_inl_path_avoid_hB q hp'.1
        (fun z hz ↦ hinl z (by simp [hz])) hnoB_q hwa hv

private def hShellNbrs : Fin 9 → List (Fin 9)
  | 0 => [3] | 1 => [5] | 2 => [3, 7]
  | 3 => [0, 2, 4] | 4 => [3, 6, 8] | 5 => [1, 6, 7]
  | 6 => [4, 5, 8] | 7 => [2, 5, 8] | 8 => [4, 6, 7]

private def hShellVert (k : ℕ) : Fin 9 → HVert (k + 1)
  | 0 => .inl (hA k) | 1 => .inl (hB k) | 2 => .inl (hC k)
  | 3 => .inr .ap | 4 => .inr .app | 5 => .inr .bp
  | 6 => .inr .bpp | 7 => .inr .cp | 8 => .inr .cpp

private def hExtIdx : HExtVert → Fin 9
  | .ap => 3 | .app => 4 | .bp => 5 | .bpp => 6 | .cp => 7 | .cpp => 8

private lemma hShellVert_injective (k : ℕ) : Injective (hShellVert k) := by
  have hAB := hA_ne_hB k
  have hAC := (hGraph_adj_hA_hC k).ne
  have hBC := (hGraph_adj_hB_hC k).ne
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [hShellVert, hAB, hAC, hBC, Ne.symm hAB, Ne.symm hAC,
    Ne.symm hBC] at hij ⊢

private lemma hShell_step {k : ℕ} {u v : HVert (k + 1)} (h : (HGraph (k + 1)).Adj u v)
    (hnot : ¬ ((∃ x, u = .inl x) ∧ (∃ y, v = .inl y))) :
    ∃ i j : Fin 9, u = hShellVert k i ∧ v = hShellVert k j ∧ j ∈ hShellNbrs i := by
  rcases u with x | x <;> rcases v with y | y
  · exact (hnot ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩).elim
  · rw [hGraph_succ_adj_inl_inr, hCrossProp_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, 3, rfl, rfl, by decide⟩
    · exact ⟨2, 3, rfl, rfl, by decide⟩
    · exact ⟨2, 7, rfl, rfl, by decide⟩
    · exact ⟨1, 5, rfl, rfl, by decide⟩
  · rw [hGraph_succ_adj_inr_inl, hCrossProp_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨3, 0, rfl, rfl, by decide⟩
    · exact ⟨3, 2, rfl, rfl, by decide⟩
    · exact ⟨7, 2, rfl, rfl, by decide⟩
    · exact ⟨5, 1, rfl, rfl, by decide⟩
  · rw [hGraph_succ_adj_inr_inr] at h
    refine ⟨hExtIdx x, hExtIdx y, by cases x <;> rfl, by cases y <;> rfl, ?_⟩
    clear hnot; revert x y h; decide

private def isShellPath : List (Fin 9) → Bool
  | [] | [_] => true
  | i :: j :: rest => (hShellNbrs i).contains j && isShellPath (j :: rest)

private lemma lift_shell_path {k : ℕ} :
    ∀ {u v : HVert (k + 1)} (p : (HGraph (k + 1)).Walk u v),
      p.IsPath → (∀ e ∈ p.edges, ∀ x y : HVert k, e ≠ s(.inl x, .inl y)) →
      ∀ i j : Fin 9, u = hShellVert k i → v = hShellVert k j →
      ∃ l : List (Fin 9), l.Nodup ∧ l.head? = some i ∧ l.getLast? = some j ∧
        isShellPath l = true ∧ l.map (hShellVert k) = p.support
  | _, _, Walk.nil, _, _, i, j, hi, hj => by
    have hij : i = j := hShellVert_injective k (hi.symm.trans hj)
    subst hij; exact ⟨[i], by simp, rfl, rfl, rfl, by simp [hi]⟩
  | u, _, Walk.cons (v := w) hadj q, hp, hno, i, j, hi, hj => by
    have hnot : ¬ ((∃ x, u = .inl x) ∧ (∃ y, w = .inl y)) := by
      rintro ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩; exact hno s(.inl x, .inl y) (by simp) x y rfl
    obtain ⟨i', m, hi', hm, hmem⟩ := hShell_step hadj hnot
    have hii' : i = i' := hShellVert_injective k (hi.symm.trans hi')
    subst hii'
    have hp' := (Walk.cons_isPath_iff hadj q).mp hp
    obtain ⟨l, hnd, hhd, hlt, hsp, hmap⟩ :=
      lift_shell_path q hp'.1 (fun e he ↦ hno e (by simp [he])) m j hm hj
    refine ⟨i :: l, ?_, rfl, ?_, ?_, by simp [hi, hmap]⟩
    · refine List.nodup_cons.mpr ⟨fun hi_mem ↦ hp'.2 ?_, hnd⟩
      rw [← hmap, hi]; exact List.mem_map_of_mem hi_mem
    · cases l with
      | nil => simp at hhd
      | cons _ _ => simpa [List.getLast?_cons_cons] using hlt
    · cases l with
      | nil => simp at hhd
      | cons _ _ =>
        simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
        simp only [isShellPath, Bool.and_eq_true, hsp, and_true]
        exact List.elem_eq_true_of_mem hmem

private def enumShellPaths : ℕ → List (Fin 9) → Fin 9 → Fin 9 → List (List (Fin 9))
  | 0, _, i, j => if i == j then [[i]] else []
  | n + 1, vis, i, j =>
    (if i == j then [[i]] else []) ++
      (hShellNbrs i).flatMap fun w ↦
        if vis.contains w then [] else (enumShellPaths n (w :: vis) w j).map (i :: ·)

private lemma mem_enumShellPaths_of_isShellPath :
    ∀ {n : ℕ} {l : List (Fin 9)} {vis : List (Fin 9)} {i j : Fin 9},
      l.length ≤ n + 1 → l.Nodup → l.head? = some i → l.getLast? = some j →
      isShellPath l = true → (∀ x ∈ l.tail, x ∉ vis) → l ∈ enumShellPaths n vis i j
  | 0, l, _, i, j, hlen, _, hhd, hlt, _, _ => by
    cases l with
    | nil => simp at hhd
    | cons a rest =>
      cases rest with
      | nil =>
        simp only [List.head?_cons, Option.some.injEq] at hhd
        simp only [List.getLast?_singleton, Option.some.injEq] at hlt
        subst hhd; subst hlt; simp [enumShellPaths]
      | cons _ _ => simp at hlen
  | n + 1, l, vis, i, j, hlen, hnd, hhd, hlt, hsp, hdisj => by
    cases l with
    | nil => simp at hhd
    | cons a rest =>
      simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlt
        subst hlt; simp [enumShellPaths]
      | cons b rest' =>
        simp only [enumShellPaths, List.mem_append, List.mem_flatMap]; right
        simp only [isShellPath, Bool.and_eq_true] at hsp
        refine ⟨b, List.mem_of_elem_eq_true hsp.1, ?_⟩
        have hb_not_vis : b ∉ vis := hdisj b (by simp)
        have hcb : vis.contains b = false := by
          cases h : vis.contains b
          · rfl
          · exact (hb_not_vis (List.mem_of_elem_eq_true h)).elim
        simp only [hcb, Bool.false_eq_true, ↓reduceIte, List.mem_map]
        have hnd' := List.nodup_cons.mp hnd
        have hdisj' : ∀ x ∈ (b :: rest').tail, x ∉ b :: vis := by
          intro x hx; simp only [List.tail_cons] at hx; simp only [List.mem_cons, not_or]
          exact ⟨fun hxb ↦ (List.nodup_cons.mp hnd'.2).1 (hxb ▸ hx), hdisj x (by simp [hx])⟩
        have hlt' : (b :: rest').getLast? = some j := by
          simpa [List.getLast?_cons_cons] using hlt
        exact ⟨b :: rest',
          mem_enumShellPaths_of_isShellPath (by simpa using hlen) hnd'.2 rfl hlt' hsp.2 hdisj', rfl⟩

private lemma shell_direct_lengths :
    (enumShellPaths 8 [4] 4 8).all (fun l ↦ l.length == 2 || l.length == 3 ||
      l.length == 5 || l.length == 7) = true := by decide

private def checkDisjointShellPair (i j : Fin 3) : Bool :=
  let i9 : Fin 9 := ⟨i.val, by omega⟩; let j9 : Fin 9 := ⟨j.val, by omega⟩
  if i == j then true
  else (enumShellPaths 8 [4] 4 i9).all fun l1 ↦
    (enumShellPaths 8 [j9] j9 8).all fun l2 ↦
      if l1.any (fun x ↦ l2.contains x) then true
      else match i.val, j.val with
        | 0, 1 => l1.length == 3 && l2.length == 4
        | 0, 2 => l1.length == 3 && (l2.length == 3 || l2.length == 5)
        | 1, 0 => l1.length == 4 && l2.length == 5
        | 1, 2 => l1.length == 4 && l2.length == 3
        | 2, 1 => l1.length == 3 && l2.length == 4
        | _, _ => false

private lemma checkDisjointShellPair_all : ∀ i j : Fin 3, checkDisjointShellPair i j = true := by
  decide

private lemma mem_hABC_of_inl_inr {k : ℕ} {x : HVert k} {y : HExtVert}
    (h : (HGraph (k + 1)).Adj (.inl x) (.inr y)) : x = hA k ∨ x = hB k ∨ x = hC k := by
  rw [hGraph_succ_adj_inl_inr, hCrossProp_iff] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto

private lemma shell_vertex_of_hABC {k : ℕ} {x : HVert k}
    (hx : x = hA k ∨ x = hB k ∨ x = hC k) :
    ∃ i : Fin 3, (Sum.inl x : HVert (k + 1)) = hShellVert k ⟨i.val, by omega⟩ := by
  rcases hx with rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

private lemma sym2_inr_ne_inl_inl {α β : Type*} (y : β) (z : α ⊕ β) (a b : α) :
    s(Sum.inr y, z) ≠ s(Sum.inl a, Sum.inl b) := by
  intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1

private lemma sym2_inl_inr_ne_inl_inl {α β : Type*} (x : α) (y : β) (a b : α) :
    s(Sum.inl x, Sum.inr y) ≠ s(Sum.inl a, Sum.inl b) := by
  intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2

private lemma mem_hABC_of_nonnil_shell_to_inl {k : ℕ} {u v : HVert (k + 1)} {x : HVert k}
    (r : (HGraph (k + 1)).Walk u v) (hv : v = .inl x) (hne : ¬ r.Nil)
    (hno : ∀ e ∈ r.edges, ∀ a b : HVert k, e ≠ s(.inl a, .inl b)) :
    x = hA k ∨ x = hB k ∨ x = hC k := by
  induction r with
  | nil => exact (hne Walk.Nil.nil).elim
  | @cons a b c hab r' ih =>
    cases r' with
    | nil =>
      subst hv
      cases a with
      | inl a' => exact (hno s(.inl a', .inl x) (by simp) a' x rfl).elim
      | inr _ => exact mem_hABC_of_inl_inr hab.symm
    | cons _ _ => exact ih hv Walk.not_nil_cons (fun e he ↦ hno e (List.mem_cons_of_mem _ he))

/-- Split a walk at its first `.inl`-to-`.inl` edge; if the walk starts at `.inr`, the entry
vertex `x` lies in `{hA k, hB k, hC k}`. -/
private lemma exists_first_inl_edge {k : ℕ} {u v : HVert (k + 1)} (p : (HGraph (k + 1)).Walk u v) :
    (∃ e ∈ p.edges, ∃ a b : HVert k, e = s(.inl a, .inl b)) →
    ∃ (x : HVert k) (p1 : (HGraph (k + 1)).Walk u (.inl x))
      (p2 : (HGraph (k + 1)).Walk (.inl x) v),
      p1.append p2 = p ∧
      ((∃ y : HExtVert, u = .inr y) → x = hA k ∨ x = hB k ∨ x = hC k) ∧
      (∀ e ∈ p1.edges, ∀ a b : HVert k, e ≠ s(.inl a, .inl b)) ∧
      (∃ (w : HVert k) (h : (HGraph (k + 1)).Adj (.inl x) (.inl w))
        (q : (HGraph (k + 1)).Walk (.inl w) v), p2 = Walk.cons h q) := by
  induction p with
  | nil => rintro ⟨e, he, _⟩; simp at he
  | @cons u w v hadj q ih =>
    intro hex
    cases u with
    | inl a0 =>
      have hno_inr : (∃ y : HExtVert, (Sum.inl a0 : HVert (k + 1)) = Sum.inr y) → False :=
        fun ⟨_, hy⟩ ↦ nomatch hy
      cases w with
      | inl b0 =>
        exact ⟨a0, Walk.nil, Walk.cons hadj q, rfl, fun h ↦ (hno_inr h).elim, by simp,
          ⟨b0, hadj, q, rfl⟩⟩
      | inr y0 =>
        have hex' : ∃ e ∈ q.edges, ∃ a b : HVert k, e = s(.inl a, .inl b) := by
          rcases hex with ⟨e, he, a, b, rfl⟩
          simp only [Walk.edges_cons, List.mem_cons] at he
          exact he.elim (fun h ↦ (sym2_inl_inr_ne_inl_inl a0 y0 a b h.symm).elim)
            (fun hq ↦ ⟨_, hq, a, b, rfl⟩)
        obtain ⟨x, p1, p2, happ, _, hno, hcons⟩ := ih hex'
        refine ⟨x, Walk.cons hadj p1, p2, by simp [happ], fun h ↦ (hno_inr h).elim, ?_, hcons⟩
        intro e he a b hab; simp only [Walk.edges_cons, List.mem_cons] at he
        exact he.elim (fun h ↦ sym2_inl_inr_ne_inl_inl a0 y0 a b (h ▸ hab))
          (fun h ↦ hno e h a b hab)
    | inr y0 =>
      have hex' : ∃ e ∈ q.edges, ∃ a b : HVert k, e = s(.inl a, .inl b) := by
        rcases hex with ⟨e, he, a, b, rfl⟩
        simp only [Walk.edges_cons, List.mem_cons] at he
        exact he.elim (fun h ↦ (sym2_inr_ne_inl_inl y0 w a b h.symm).elim)
          (fun hq ↦ ⟨_, hq, a, b, rfl⟩)
      obtain ⟨x, p1, p2, happ, _, hno, hcons⟩ := ih hex'
      have hno1 : ∀ e ∈ (Walk.cons hadj p1).edges, ∀ a b : HVert k, e ≠ s(.inl a, .inl b) := by
        intro e he a b hab; simp only [Walk.edges_cons, List.mem_cons] at he
        exact he.elim (fun h ↦ sym2_inr_ne_inl_inl y0 w a b (h ▸ hab)) (fun h ↦ hno e h a b hab)
      exact ⟨x, Walk.cons hadj p1, p2, by simp [happ],
        fun _ ↦ mem_hABC_of_nonnil_shell_to_inl (Walk.cons hadj p1) rfl Walk.not_nil_cons hno1,
        hno1, hcons⟩

private lemma exists_first_exit_inl {k : ℕ} {u v : HVert (k + 1)} (p : (HGraph (k + 1)).Walk u v) :
    (∃ x : HVert k, u = .inl x) → (∃ y : HExtVert, v = .inr y) →
    ∃ (x : HVert k) (q : (HGraph (k + 1)).Walk u (.inl x))
      (r : (HGraph (k + 1)).Walk (.inl x) v),
      q.append r = p ∧ (x = hA k ∨ x = hB k ∨ x = hC k) ∧
      (∀ z ∈ q.support, ∃ a : HVert k, z = .inl a) ∧
      (∃ (w : HExtVert) (h : (HGraph (k + 1)).Adj (.inl x) (.inr w))
        (s : (HGraph (k + 1)).Walk (.inr w) v), r = Walk.cons h s) := by
  induction p with
  | nil => rintro ⟨_, hx⟩ ⟨_, hy⟩; cases hx.symm.trans hy
  | @cons u w v hadj q ih =>
    rintro ⟨a, rfl⟩ ⟨y, hy⟩
    cases w with
    | inr w' =>
      exact ⟨a, Walk.nil, Walk.cons hadj q, rfl, mem_hABC_of_inl_inr hadj, by simp,
        ⟨w', hadj, q, rfl⟩⟩
    | inl a' =>
      obtain ⟨x, q1, r, happ, habc, hinl, hexit⟩ := ih ⟨a', rfl⟩ ⟨y, hy⟩
      refine ⟨x, Walk.cons hadj q1, r, by simp [happ], habc, ?_, hexit⟩
      intro z hz; simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact ⟨a, rfl⟩
      · exact hinl z hz'

private lemma append_isPath_parts {V : Type*} {G : SimpleGraph V} {u v w : V}
    {p1 : G.Walk u v} {p2 : G.Walk v w} (h : (p1.append p2).IsPath) :
    p1.IsPath ∧ p2.IsPath ∧ ∀ z ∈ p1.support, z ∈ p2.support → z = v := by
  have hnd := h.support_nodup
  rw [Walk.support_append] at hnd
  have h1 : p1.IsPath := Walk.IsPath.mk' (hnd.sublist (List.sublist_append_left _ _))
  have h2 : p2.IsPath := Walk.IsPath.mk' (by
    cases p2 with
    | nil => simp
    | cons _ r =>
      have hnd' := List.nodup_append.mp hnd
      exact List.nodup_cons.mpr ⟨fun hmem ↦ hnd'.2.2 v p1.end_mem_support v hmem rfl, hnd'.2.1⟩)
  refine ⟨h1, h2, fun z hz1 hz2 ↦ ?_⟩
  cases p2 with
  | nil => simpa using hz2
  | cons _ r =>
    simp only [Walk.support_cons, List.mem_cons] at hz2
    rcases hz2 with rfl | htail
    · rfl
    · exact ((List.nodup_append.mp hnd).2.2 z hz1 z (by simpa using htail) rfl).elim

private lemma no_inl_edge_in_suffix {k : ℕ} {x y : HVert k} (hxy : x ≠ y)
    (hx : x = hA k ∨ x = hB k ∨ x = hC k) (hy : y = hA k ∨ y = hB k ∨ y = hC k)
    {w : HExtVert} (s : (HGraph (k + 1)).Walk (.inr w) (.inr .cpp)) (hs : s.IsPath)
    (hnox : (Sum.inl x : HVert (k + 1)) ∉ s.support)
    (hnoy : (Sum.inl y : HVert (k + 1)) ∉ s.support) :
    ∀ e ∈ s.edges, ∀ a b : HVert k, e ≠ s(.inl a, .inl b) := by
  by_contra hcontra; push Not at hcontra
  obtain ⟨e, he, a, b, rfl⟩ := hcontra
  obtain ⟨z1, s1, s2, hs_eq, hz1_fn, _, ⟨z2, hadj12, s2', rfl⟩⟩ :=
    exists_first_inl_edge s ⟨_, he, a, b, rfl⟩
  have hz1_abc : z1 = hA k ∨ z1 = hB k ∨ z1 = hC k := hz1_fn ⟨w, rfl⟩
  rw [← hs_eq] at hs hnox hnoy
  have hs2 : (Walk.cons hadj12 s2').IsPath := (append_isPath_parts hs).2.1
  have hcons := (Walk.cons_isPath_iff hadj12 s2').mp hs2
  obtain ⟨z3, q, _, hs2'_eq, hz3_abc, _, _⟩ :=
    exists_first_exit_inl s2' ⟨z2, rfl⟩ ⟨.cpp, rfl⟩
  have hz1_ne_z3 : z1 ≠ z3 := fun heq ↦ by
    subst heq
    exact hcons.2 (by
      rw [← hs2'_eq, Walk.support_append]
      exact List.mem_append_left _ q.end_mem_support)
  have hz1_mem : (Sum.inl z1 : HVert (k + 1)) ∈ (s1.append (Walk.cons hadj12 s2')).support := by
    rw [Walk.support_append]; exact List.mem_append_left _ s1.end_mem_support
  have hz3_mem : (Sum.inl z3 : HVert (k + 1)) ∈ (s1.append (Walk.cons hadj12 s2')).support := by
    rw [Walk.support_append, Walk.support_cons, List.tail_cons, ← hs2'_eq, Walk.support_append]
    exact List.mem_append_right _ (List.mem_append_left _ q.end_mem_support)
  have hz1_ne_x : z1 ≠ x := fun h ↦ hnox (h ▸ hz1_mem)
  have hz1_ne_y : z1 ≠ y := fun h ↦ hnoy (h ▸ hz1_mem)
  have hz3_ne_x : z3 ≠ x := fun h ↦ hnox (h ▸ hz3_mem)
  have hz3_ne_y : z3 ≠ y := fun h ↦ hnoy (h ▸ hz3_mem)
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz1_abc with rfl | rfl | rfl <;> rcases hz3_abc with rfl | rfl | rfl <;>
    first | exact hxy rfl | exact hz1_ne_z3 rfl | exact hz1_ne_x rfl | exact hz1_ne_y rfl |
            exact hz3_ne_x rfl | exact hz3_ne_y rfl

private lemma mem_enumShellPaths_of_walk {k : ℕ} {i j : Fin 9}
    {u v : HVert (k + 1)} (p : (HGraph (k + 1)).Walk u v) (hp : p.IsPath)
    (hno : ∀ e ∈ p.edges, ∀ a b : HVert k, e ≠ s(.inl a, .inl b))
    (hu : u = hShellVert k i) (hv : v = hShellVert k j) :
    ∃ l ∈ enumShellPaths 8 [i] i j,
      l.length = p.length + 1 ∧ l.map (hShellVert k) = p.support := by
  obtain ⟨l, hnd, hhd, hlt, hsp, hmap⟩ := lift_shell_path p hp hno i j hu hv
  have hlen9 : l.length ≤ 9 := by simpa [Fintype.card_fin] using hnd.length_le_card
  have hdisj : ∀ x ∈ l.tail, x ∉ ([i] : List (Fin 9)) := by
    intro x hx; simp only [List.mem_singleton]; rintro rfl
    cases l with
    | nil => simp at hhd
    | cons _ _ =>
      simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
      exact (List.nodup_cons.mp hnd).1 (by simpa using hx)
  have hmem := mem_enumShellPaths_of_isShellPath (n := 8) (by omega) hnd hhd hlt hsp hdisj
  have hlen : l.length = p.length + 1 := by
    have h1 := congrArg List.length hmap
    simp only [List.length_map, Walk.length_support] at h1; exact h1
  exact ⟨l, hmem, hlen, hmap⟩

private lemma three_le_length_inl_hA_hC_aux {k : ℕ} {u v : HVert (k + 1)}
    (q : (HGraph (k + 1)).Walk u v) (hu : u = .inl (hA k)) (hv : v = .inl (hC k))
    (hq_inl : ∀ z ∈ q.support, ∃ a : HVert k, z = .inl a) : 3 ≤ q.length := by
  have hAD : hA k ≠ hD k := hTuple_ne k (i := 0) (j := 3) (by decide)
  have hBD : hB k ≠ hD k := hTuple_ne k (i := 1) (j := 3) (by decide)
  have hFD : hF k ≠ hD k := hTuple_ne k (i := 5) (j := 3) (by decide)
  cases q with
  | nil => exact ((hGraph_adj_hA_hC k).ne (Sum.inl.inj (hu.symm.trans hv))).elim
  | @cons _ w1 _ h1 r1 =>
    subst hu
    obtain ⟨w1', rfl⟩ := hq_inl w1 (by simp)
    cases r1 with
    | nil =>
      rw [hv] at h1
      exact (hAD ((hInlAdj_hC_iff k (hA k)).mp h1.symm)).elim
    | @cons _ w2 _ h2 r2 =>
      cases r2 with
      | nil =>
        subst hv
        have h1' : w1' = hB k ∨ w1' = hF k := (hInlAdj_hA_iff k w1').mp h1
        have h2' : w1' = hD k := (hInlAdj_hC_iff k w1').mp h2.symm
        rcases h1' with rfl | rfl
        · exact (hBD h2').elim
        · exact (hFD h2').elim
      | cons _ _ => simp

/-- Any `hInlAdj`-only walk from `.inl (hA k)` to `.inl (hC k)` has length `≥ 3` (since `hC k`'s
unique `.inl`-neighbor `hD k` is distinct from `hA k, hB k, hF k`). -/
private lemma three_le_length_inl_hA_hC {k : ℕ}
    {q : (HGraph (k + 1)).Walk (.inl (hA k)) (.inl (hC k))}
    (hq_inl : ∀ z ∈ q.support, ∃ a : HVert k, z = .inl a) : 3 ≤ q.length :=
  three_le_length_inl_hA_hC_aux q rfl rfl hq_inl

private lemma exists_ac_of_inl_bc_aux {k : ℕ} {u v : HVert (k + 1)}
    (q : (HGraph (k + 1)).Walk u v) (hu : u = .inl (hB k)) (hv : v = .inl (hC k))
    (hq : q.IsPath) (hq_inl : ∀ z ∈ q.support, ∃ a : HVert k, z = .inl a) :
    ∃ p : (HGraph k).Walk (hA k) (hC k), p.IsPath ∧
      ((4 ≤ q.length ∧ p.length + 1 = q.length) ∨ p.length = q.length + 1) := by
  cases q with
  | nil => exact ((hGraph_adj_hB_hC k).ne (Sum.inl.inj (hu.symm.trans hv))).elim
  | @cons _ w0 _ hadj0 q' =>
    subst hu; subst hv
    obtain ⟨w0', rfl⟩ := hq_inl w0 (by simp)
    have hq'_inl : ∀ z ∈ q'.support, ∃ a : HVert k, z = .inl a :=
      fun z hz ↦ hq_inl z (by simp [hz])
    have hq'_path : q'.IsPath := ((Walk.cons_isPath_iff hadj0 q').mp hq).1
    have hnoB : (Sum.inl (hB k) : HVert (k + 1)) ∉ q'.support :=
      ((Walk.cons_isPath_iff hadj0 q').mp hq).2
    rcases (hInlAdj_hB_iff k w0').mp hadj0 with rfl | rfl
    · obtain ⟨qac, hmap⟩ := exists_lift_inl_walk q' hq'_inl (hA k) (hC k) rfl rfl
      obtain ⟨hp, hlen⟩ := isPath_and_length_of_map_inl hq'_path hmap
      have hge3 := three_le_length_inl_hA_hC hq'_inl
      exact ⟨qac, hp, Or.inl ⟨by simp; omega, by simp [hlen]⟩⟩
    · obtain ⟨ql, hmap⟩ := exists_lift_inl_walk (Walk.cons hadj0 q') hq_inl (hB k) (hC k) rfl rfl
      obtain ⟨hql_path, hql_len⟩ := isPath_and_length_of_map_inl hq hmap
      have hnoA_q' : (Sum.inl (hA k) : HVert (k + 1)) ∉ q'.support :=
        not_mem_inl_hA_of_inl_path_avoid_hB q' hq'_path hq'_inl hnoB
          (fun h ↦ hTuple_ne k (i := 4) (j := 0) (by decide) (Sum.inl.inj h))
          (fun h ↦ (hGraph_adj_hA_hC k).ne.symm (Sum.inl.inj h))
      have hnoA : hA k ∉ ql.support := fun hmem ↦ by
        have hmem' : (Sum.inl (hA k) : HVert (k + 1)) ∈ (Walk.cons hadj0 q').support :=
          hmap ▸ List.mem_map_of_mem hmem
        simp only [Walk.support_cons, List.mem_cons, Sum.inl.injEq] at hmem'
        exact hmem'.elim (hA_ne_hB k) hnoA_q'
      exact ⟨Walk.cons (hGraph_adj_hA_hB k) ql,
        (Walk.cons_isPath_iff _ ql).mpr ⟨hql_path, hnoA⟩, Or.inr (by simp [hql_len])⟩

/-- An `.inl`-only simple path `q` from `.inl (hB k)` to `.inl (hC k)` yields an `hA k`–`hC k`
simple path in `HGraph k` of length `q.length - 1` (with `4 ≤ q.length`) or `q.length + 1`. -/
private lemma exists_ac_of_inl_bc {k : ℕ} {q : (HGraph (k + 1)).Walk (.inl (hB k)) (.inl (hC k))}
    (hq : q.IsPath) (hq_inl : ∀ z ∈ q.support, ∃ a : HVert k, z = .inl a) :
    ∃ p : (HGraph k).Walk (hA k) (hC k), p.IsPath ∧
      ((4 ≤ q.length ∧ p.length + 1 = q.length) ∨ p.length = q.length + 1) :=
  exists_ac_of_inl_bc_aux q rfl rfl hq hq_inl

/-- For every `k : ℕ` and every `m ≤ 3 + 2 * k`, `HGraph k` has no simple path between `hA k` and
`hC k` of odd length `2 * m + 3`. -/
theorem not_exists_odd_path_hGraph_hA_hC :
    ∀ (k : ℕ) {m : ℕ}, m ≤ 3 + 2 * k →
      ¬ ∃ p : (HGraph k).Walk (hA k) (hC k), p.IsPath ∧ p.length = 2 * m + 3
  | 0, m, hm, hex => by
    have hmem : 2 * m + 3 ∈ ({3, 5, 7, 9} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    rw [hGraph_zero, hA_zero, hC_zero] at hex
    exact not_exists_odd_path_h0Graph (2 * m + 3) hmem hex
  | k + 1, m, hm, ⟨p, hp, hlen⟩ => by
    have ih : ∀ {n : ℕ}, n ≤ 3 + 2 * k →
        ¬ ∃ q : (HGraph k).Walk (hA k) (hC k), q.IsPath ∧ q.length = 2 * n + 3 :=
      fun {n} hn ↦ not_exists_odd_path_hGraph_hA_hC k hn
    by_cases hinl_e : ∃ e ∈ p.edges, ∃ a b : HVert k, e = s(.inl a, .inl b)
    · obtain ⟨x, p1, p2, hp_eq, hx_fn, hp1_no, ⟨w0, hadj0, p2', rfl⟩⟩ :=
        exists_first_inl_edge p hinl_e
      have hx_abc : x = hA k ∨ x = hB k ∨ x = hC k := hx_fn ⟨.app, rfl⟩
      obtain ⟨y, q', _, hp2'_eq, hy_abc, hq'_inl, ⟨w1, hadj1, s, rfl⟩⟩ :=
        exists_first_exit_inl p2' ⟨w0, rfl⟩ ⟨.cpp, rfl⟩
      let q : (HGraph (k + 1)).Walk (.inl x) (.inl y) := Walk.cons hadj0 q'
      have hdecomp : p1.append (q.append (Walk.cons hadj1 s)) = p := by
        simpa [q, Walk.cons_append, hp2'_eq] using hp_eq
      rw [← hdecomp] at hp hlen
      have hp_part1 := append_isPath_parts hp
      have hp_part2 := append_isPath_parts hp_part1.2.1
      have hp1_path : p1.IsPath := hp_part1.1
      have hq_path : q.IsPath := hp_part2.1
      have hr_path : (Walk.cons hadj1 s).IsPath := hp_part2.2.1
      have hs_path : s.IsPath := ((Walk.cons_isPath_iff hadj1 s).mp hr_path).1
      have hxy : x ≠ y := fun hxy_eq ↦ by
        subst hxy_eq; exact ((Walk.cons_isPath_iff hadj0 q').mp hq_path).2 q'.end_mem_support
      have hq_inl : ∀ z ∈ q.support, ∃ a : HVert k, z = .inl a := by
        intro z hz; simp only [q, Walk.support_cons, List.mem_cons] at hz
        exact hz.elim (fun h ↦ ⟨x, h⟩) (hq'_inl z)
      have hnox : (Sum.inl x : HVert (k + 1)) ∉ s.support := fun hx_s ↦
        hxy (Sum.inl.inj (hp_part2.2.2 (.inl x) q.start_mem_support (by simp [hx_s])))
      have hnoy : (Sum.inl y : HVert (k + 1)) ∉ s.support :=
        ((Walk.cons_isPath_iff hadj1 s).mp hr_path).2
      have hr_no : ∀ e ∈ (Walk.cons hadj1 s).edges, ∀ a b : HVert k, e ≠ s(.inl a, .inl b) := by
        intro e he a b hab; simp only [Walk.edges_cons, List.mem_cons] at he
        rcases he with rfl | hs_e
        · exact sym2_inl_inr_ne_inl_inl y w1 a b hab
        · exact no_inl_edge_in_suffix hxy hx_abc hy_abc s hs_path hnox hnoy e hs_e a b hab
      obtain ⟨i, hi_eq⟩ := shell_vertex_of_hABC hx_abc
      obtain ⟨j, hj_eq⟩ := shell_vertex_of_hABC hy_abc
      have hij : i ≠ j := fun h ↦ by subst h; exact hxy (Sum.inl.inj (hi_eq.trans hj_eq.symm))
      obtain ⟨l1, hl1_mem, hl1_len, hl1_map⟩ :=
        mem_enumShellPaths_of_walk p1 hp1_path hp1_no (i := 4) (j := ⟨i.val, by omega⟩) rfl hi_eq
      obtain ⟨l2, hl2_mem, hl2_len, hl2_map⟩ :=
        mem_enumShellPaths_of_walk (Walk.cons hadj1 s) hr_path hr_no
          (i := ⟨j.val, by omega⟩) (j := 8) hj_eq rfl
      have hl12_disj : l1.any (fun z ↦ l2.contains z) = false := by
        cases h : l1.any (fun z ↦ l2.contains z)
        · rfl
        · exfalso
          obtain ⟨z, hz1, hz2⟩ := List.any_eq_true.mp h
          have hz_p1 : hShellVert k z ∈ p1.support := hl1_map ▸ List.mem_map_of_mem hz1
          have hz_r : hShellVert k z ∈ (Walk.cons hadj1 s).support :=
            hl2_map ▸ List.mem_map_of_mem (List.mem_of_elem_eq_true hz2)
          have hz_qr : hShellVert k z ∈ (q.append (Walk.cons hadj1 s)).support := by
            rw [Walk.support_append]
            have hz_r' := hz_r
            simp only [Walk.support_cons, List.mem_cons] at hz_r'
            rcases hz_r' with heq | htail
            · rw [heq]; exact List.mem_append_left _ q.end_mem_support
            · refine List.mem_append_right _ ?_
              rw [Walk.support_cons, List.tail_cons]; exact htail
          have hzx : hShellVert k z = .inl x := hp_part1.2.2 _ hz_p1 hz_qr
          have hzx_mem : hShellVert k z ∈ q.support := by
            rw [hzx]; exact q.start_mem_support
          have hzy : hShellVert k z = .inl y := hp_part2.2.2 _ hzx_mem hz_r
          exact hxy (Sum.inl.inj (hzx.symm.trans hzy))
      have hchk := checkDisjointShellPair_all i j
      simp only [checkDisjointShellPair, beq_iff_eq, hij, ↓reduceIte] at hchk
      have hpair := List.all_eq_true.mp (List.all_eq_true.mp hchk l1 hl1_mem) l2 hl2_mem
      simp only [hl12_disj, Bool.false_eq_true, ↓reduceIte] at hpair
      have hlen_sum : p1.length + q.length + (Walk.cons hadj1 s).length = 2 * m + 3 := by
        simpa [Walk.length_append, Nat.add_assoc] using hlen
      have hq_pos : 1 ≤ q.length := by simp [q]
      obtain ⟨ql, hql_map⟩ := exists_lift_inl_walk q hq_inl x y rfl rfl
      obtain ⟨hql_path, hql_len⟩ := isPath_and_length_of_map_inl hq_path hql_map
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Bool.and_eq_true, Bool.or_eq_true,
          beq_iff_eq] at hpair hi_eq hj_eq
      · exact hij rfl
      · -- Case 1 (`x = a, y = b`)
        have hxA : x = hA k := Sum.inl.inj hi_eq; have hyB : y = hB k := Sum.inl.inj hj_eq
        subst hxA; subst hyB
        have hnoC : hC k ∉ ql.support := fun hmem ↦
          not_mem_inl_hC_of_inl_path q hq_path hq_inl
            (fun h ↦ (hGraph_adj_hA_hC k).ne (Sum.inl.inj h))
            (fun h ↦ (hGraph_adj_hB_hC k).ne (Sum.inl.inj h))
            (hql_map ▸ List.mem_map_of_mem hmem)
        let qac : (HGraph k).Walk (hA k) (hC k) :=
          ql.append (Walk.cons (hGraph_adj_hB_hC k) Walk.nil)
        have hqac_path : qac.IsPath := Walk.IsPath.mk' (by
          rw [show qac.support = ql.support ++ [hC k] by simp [qac, Walk.support_append]]
          exact List.nodup_append.mpr ⟨hql_path.support_nodup, List.nodup_singleton _,
            fun z hz1 w hw ↦ by
              simp only [List.mem_singleton] at hw; subst hw
              exact fun h ↦ hnoC (h ▸ hz1)⟩)
        exact ih (n := m - 2) (by omega) ⟨qac, hqac_path, by simp [qac]; omega⟩
      · -- Case 2 (`x = a, y = c`)
        have hxA : x = hA k := Sum.inl.inj hi_eq; have hyC : y = hC k := Sum.inl.inj hj_eq
        subst hxA; subst hyC
        have hq_ge3 := three_le_length_inl_hA_hC hq_inl
        rcases hpair.2 with hr3 | hr5
        · exact ih (n := m - 2) (by omega) ⟨ql, hql_path, by omega⟩
        · exact ih (n := m - 3) (by omega) ⟨ql, hql_path, by omega⟩
      · -- Case 3 (`x = b, y = a`)
        have hxB : x = hB k := Sum.inl.inj hi_eq; have hyA : y = hA k := Sum.inl.inj hj_eq
        subst hxB; subst hyA
        have hnoC : hC k ∉ ql.support := fun hmem ↦
          not_mem_inl_hC_of_inl_path q hq_path hq_inl
            (fun h ↦ (hGraph_adj_hB_hC k).ne (Sum.inl.inj h))
            (fun h ↦ (hGraph_adj_hA_hC k).ne (Sum.inl.inj h))
            (hql_map ▸ List.mem_map_of_mem hmem)
        let qca : (HGraph k).Walk (hC k) (hA k) := Walk.cons (hGraph_adj_hB_hC k).symm ql
        have hqca_path : qca.IsPath := (Walk.cons_isPath_iff _ ql).mpr ⟨hql_path, hnoC⟩
        exact ih (n := m - 3) (by omega) ⟨qca.reverse, hqca_path.reverse, by simp [qca]; omega⟩
      · exact hij rfl
      · -- Case 4 (`x = b, y = c`)
        have hxB : x = hB k := Sum.inl.inj hi_eq; have hyC : y = hC k := Sum.inl.inj hj_eq
        subst hxB; subst hyC
        obtain ⟨qac, hqac_path, ⟨hge4, hlen_sub⟩ | hlen_add⟩ := exists_ac_of_inl_bc hq_path hq_inl
        · exact ih (n := m - 3) (by omega) ⟨qac, hqac_path, by omega⟩
        · exact ih (n := m - 2) (by omega) ⟨qac, hqac_path, by omega⟩
      · cases hpair
      · -- Case 5 (`x = c, y = b`)
        have hxC : x = hC k := Sum.inl.inj hi_eq; have hyB : y = hB k := Sum.inl.inj hj_eq
        subst hxC; subst hyB
        have hqr_inl : ∀ z ∈ q.reverse.support, ∃ a : HVert k, z = .inl a := fun z hz ↦
          hq_inl z (by simpa using hz)
        obtain ⟨qac, hqac_path, ⟨hge4, hlen_sub⟩ | hlen_add⟩ :=
          exists_ac_of_inl_bc hq_path.reverse hqr_inl
        · rw [Walk.length_reverse] at hge4 hlen_sub
          exact ih (n := m - 3) (by omega) ⟨qac, hqac_path, by omega⟩
        · rw [Walk.length_reverse] at hlen_add
          exact ih (n := m - 2) (by omega) ⟨qac, hqac_path, by omega⟩
      · exact hij rfl
    · push Not at hinl_e
      obtain ⟨l, hl_mem, hl_len, _⟩ :=
        mem_enumShellPaths_of_walk p hp hinl_e (i := 4) (j := 8) rfl rfl
      have hlen_ok := List.all_eq_true.mp shell_direct_lengths l hl_mem
      simp only [Bool.or_eq_true, beq_iff_eq] at hlen_ok
      omega

/-- For every `k : ℕ` and every odd `ℓ` with `3 ≤ ℓ ≤ 9 + 4 * k`, `HGraph k` has no simple path of
length `ℓ` between `hA k` and `hC k`. -/
theorem not_exists_odd_path_hGraph_hA_hC_of_odd (k : ℕ) {ℓ : ℕ} (hodd : Odd ℓ)
    (h3 : 3 ≤ ℓ) (hle : ℓ ≤ 9 + 4 * k) :
    ¬ ∃ p : (HGraph k).Walk (hA k) (hC k), p.IsPath ∧ p.length = ℓ := by
  obtain ⟨r, rfl⟩ := hodd
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m + 1 := ⟨r - 1, by omega⟩
  exact not_exists_odd_path_hGraph_hA_hC k (m := m) (by omega)

/-- For every `k : ℕ`, `HGraph k` contains two adjacent vertices between which there is no simple
path of any odd length `ℓ` with `3 ≤ ℓ ≤ 9 + 4 * k`. -/
theorem exists_adj_not_exists_odd_path_hGraph (k : ℕ) :
    ∃ u v : HVert k, (HGraph k).Adj u v ∧
      ∀ ℓ : ℕ, Odd ℓ → 3 ≤ ℓ → ℓ ≤ 9 + 4 * k →
        ¬ ∃ p : (HGraph k).Walk u v, p.IsPath ∧ p.length = ℓ :=
  ⟨hA k, hC k, hGraph_adj_hA_hC k, fun _ hodd h3 hle ↦
    not_exists_odd_path_hGraph_hA_hC_of_odd k hodd h3 hle⟩

end Papers.arxiv_2506_09667
