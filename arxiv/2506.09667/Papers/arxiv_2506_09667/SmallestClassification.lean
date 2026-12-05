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

public import Papers.arxiv_2506_09667.SmallestCounterexamples

import Mathlib.Algebra.BigOperators.Fin

/-!
# Classification of Smallest Counterexamples to the Faudree–Schelp Conjecture (`arXiv:2506.09667`)

This module completes the formalization of Proposition 1 and Figure 1
(`\label{fig:smallest}`, `revision.tex:134, 136-138, 177`) of Jan Goedgebeur, Jorik Jooken,
Michiel Provoost, and Carol T. Zamfirescu, *On a conjecture of Faudree and Schelp*
(`arXiv:2506.09667v1`), under standard Lean axioms:

1. **Exact 8-vertex classification**: every 8-vertex counterexample to `FaudreeSchelpConjectureFor`
   is isomorphic to one of the three pairwise non-isomorphic graphs `fig1Graph false false` (12
   edges), `fig1Graph true false` (13 edges), or `fig1Graph true true` (14 edges).
2. **Uniqueness of the 12-edge counterexample**: every counterexample to
   `FaudreeSchelpConjectureFor` with 12 edges has 8 vertices and is isomorphic to the cubic planar
   graph `fig1Graph false false`.

The classification is established via a kernel-checked (`by decide`) branch-and-bound search over
all 8-vertex graphs containing a fixed Hamiltonian path `0 - 1 - ... - 7` and avoiding a simple
`0`–`7` path of length `k ∈ {4, 5, 6}`, pruning on minimum degree `≥ 3` and length-`k` paths, and
certifying every surviving leaf either as non-Hamiltonian-connected (via a missing Hamiltonian path
between a specific pair) or via an explicit isomorphism to `fig1Graph`.

## Main declarations

* `Papers.arxiv_2506_09667.iso_fig1Graph_of_card_eq_eight_not_faudreeSchelpConjectureFor`
* `Papers.arxiv_2506_09667.iso_fig1Graph_false_false_of_card_edgeFinset_eq_twelve`

## Source correspondence

* Section 2, Proposition 1 and Figure 1 (`\label{fig:smallest}`, `revision.tex:134, 136-138, 177`):
  uniqueness of the three 8-vertex counterexamples and of the unique 12-edge counterexample.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_09667

open Finset Function SimpleGraph

/-! ### 1. Compact `Fin 8` Boolean Rows and Adjacency Matrices -/

private structure Row8 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  b6 : Bool
  b7 : Bool

private def Row8.get (r : Row8) : Fin 8 → Bool
  | 0 => r.b0 | 1 => r.b1 | 2 => r.b2 | 3 => r.b3
  | 4 => r.b4 | 5 => r.b5 | 6 => r.b6 | 7 => r.b7

private def Row8.set (r : Row8) (i : Fin 8) (v : Bool) : Row8 :=
  match i with
  | 0 => { r with b0 := v } | 1 => { r with b1 := v }
  | 2 => { r with b2 := v } | 3 => { r with b3 := v }
  | 4 => { r with b4 := v } | 5 => { r with b5 := v }
  | 6 => { r with b6 := v } | 7 => { r with b7 := v }

private def Row8.singleton (i : Fin 8) : Row8 :=
  Row8.set ⟨false, false, false, false, false, false, false, false⟩ i true

private def Row8.count (r : Row8) : ℕ :=
  (if r.b0 then 1 else 0) + (if r.b1 then 1 else 0) +
  (if r.b2 then 1 else 0) + (if r.b3 then 1 else 0) +
  (if r.b4 then 1 else 0) + (if r.b5 then 1 else 0) +
  (if r.b6 then 1 else 0) + (if r.b7 then 1 else 0)

private def Row8.degGe3 (r : Row8) : Bool :=
  Nat.ble 3 r.count

private lemma Row8.get_set_self (r : Row8) (i : Fin 8) (v : Bool) :
    (r.set i v).get i = v := by
  fin_cases i <;> rfl

private lemma Row8.get_set_ne (r : Row8) {i j : Fin 8} (v : Bool) (h : j ≠ i) :
    (r.set i v).get j = r.get j := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | rfl

private lemma Row8.get_singleton_self (i : Fin 8) : (Row8.singleton i).get i = true := by
  fin_cases i <;> rfl

private lemma Row8.get_singleton_ne {i j : Fin 8} (h : j ≠ i) :
    (Row8.singleton i).get j = false := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | rfl

private lemma Row8.count_eq_card (r : Row8) :
    r.count = (Finset.univ.filter fun i : Fin 8 ↦ r.get i = true).card := by
  rcases r with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  rw [Finset.card_filter, Fin.sum_univ_eight]
  rfl

private structure Mat8 where
  r0 : Row8
  r1 : Row8
  r2 : Row8
  r3 : Row8
  r4 : Row8
  r5 : Row8
  r6 : Row8
  r7 : Row8

private def Mat8.row (m : Mat8) : Fin 8 → Row8
  | 0 => m.r0 | 1 => m.r1 | 2 => m.r2 | 3 => m.r3
  | 4 => m.r4 | 5 => m.r5 | 6 => m.r6 | 7 => m.r7

private def Mat8.setRow (m : Mat8) (i : Fin 8) (r : Row8) : Mat8 :=
  match i with
  | 0 => { m with r0 := r } | 1 => { m with r1 := r }
  | 2 => { m with r2 := r } | 3 => { m with r3 := r }
  | 4 => { m with r4 := r } | 5 => { m with r5 := r }
  | 6 => { m with r6 := r } | 7 => { m with r7 := r }

private def Mat8.get (m : Mat8) (u v : Fin 8) : Bool :=
  (m.row u).get v

private def Mat8.setDir (m : Mat8) (u v : Fin 8) (val : Bool) : Mat8 :=
  m.setRow u ((m.row u).set v val)

private def Mat8.setEdge (m : Mat8) (u v : Fin 8) (val : Bool) : Mat8 :=
  (m.setDir u v val).setDir v u val

private lemma Mat8.row_setRow_self (m : Mat8) (i : Fin 8) (r : Row8) :
    (m.setRow i r).row i = r := by
  fin_cases i <;> rfl

private lemma Mat8.row_setRow_ne (m : Mat8) {i j : Fin 8} (r : Row8) (h : j ≠ i) :
    (m.setRow i r).row j = m.row j := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | rfl

private lemma Mat8.get_setDir (m : Mat8) (u v a b : Fin 8) (val : Bool) :
    (m.setDir u v val).get a b = if a = u ∧ b = v then val else m.get a b := by
  by_cases ha : a = u
  · subst ha
    simp only [Mat8.get, Mat8.setDir, Mat8.row_setRow_self, true_and]
    by_cases hb : b = v
    · subst hb; simp [Row8.get_set_self]
    · simp [hb, Row8.get_set_ne _ _ hb]
  · simp [Mat8.get, Mat8.setDir, Mat8.row_setRow_ne _ _ ha, ha]

private lemma Mat8.get_setEdge (m : Mat8) (u v a b : Fin 8) (val : Bool) :
    (m.setEdge u v val).get a b =
      if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then val else m.get a b := by
  simp only [Mat8.setEdge, Mat8.get_setDir]
  split_ifs <;> tauto

private def anyFin8 (f : Fin 8 → Bool) : Bool :=
  f 0 || f 1 || f 2 || f 3 || f 4 || f 5 || f 6 || f 7

private def allFin8 (f : Fin 8 → Bool) : Bool :=
  f 0 && f 1 && f 2 && f 3 && f 4 && f 5 && f 6 && f 7

private lemma anyFin8_eq_true (f : Fin 8 → Bool) :
    anyFin8 f = true ↔ ∃ i : Fin 8, f i = true := by
  constructor
  · intro h
    simp only [anyFin8, Bool.or_eq_true] at h
    rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
    · exact ⟨5, h⟩
    · exact ⟨6, h⟩
    · exact ⟨7, h⟩
  · rintro ⟨i, hi⟩
    fin_cases i <;> simp_all [anyFin8]

private lemma allFin8_eq_true (f : Fin 8 → Bool) :
    allFin8 f = true ↔ ∀ i : Fin 8, f i = true := by
  constructor
  · intro h i
    simp only [allFin8, Bool.and_eq_true] at h
    fin_cases i <;> simp [h]
  · intro h
    simp [allFin8, h]

/-! ### 2. Bounded-Length Simple Path Search and Soundness -/

private lemma support_eq_cons_tail {H : SimpleGraph (Fin 8)} {a b : Fin 8} (p : H.Walk a b) :
    p.support = a :: p.support.tail := by
  cases p <;> rfl

private def hasPathAux (m : Mat8) (target : Fin 8) : ℕ → Fin 8 → Row8 → Bool
  | 0, u, _ => u == target
  | 1, u, vis => m.get u target && !vis.get target
  | k + 2, u, vis =>
    anyFin8 fun w ↦
      m.get u w && !vis.get w && (w != target) &&
        hasPathAux m target (k + 1) w (vis.set w true)

private lemma exists_path_of_hasPathAux {H : SimpleGraph (Fin 8)} {m : Mat8}
    (hle : ∀ a b : Fin 8, m.get a b = true → H.Adj a b) (target : Fin 8) :
    ∀ (k : ℕ) (u : Fin 8) (vis : Row8),
      vis.get u = true →
      hasPathAux m target k u vis = true →
      ∃ p : H.Walk u target, p.IsPath ∧ p.length = k ∧
        ∀ x ∈ p.support.tail, vis.get x = false
  | 0, u, _, _, h => by
    simp only [hasPathAux, beq_iff_eq] at h
    subst h
    exact ⟨Walk.nil, Walk.IsPath.nil, rfl, by simp⟩
  | 1, u, vis, hvisu, h => by
    simp only [hasPathAux, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hadj, hvis⟩ := h
    have hne : u ≠ target := fun heq ↦ by
      subst heq
      rw [hvisu] at hvis
      exact Bool.noConfusion hvis
    refine ⟨Walk.cons (hle u target hadj) Walk.nil, ?_, rfl, ?_⟩
    · rw [Walk.isPath_def]; simp [hne]
    · simp [hvis]
  | k + 2, u, vis, hvisu, h => by
    simp only [hasPathAux, anyFin8_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      bne_iff_ne] at h
    obtain ⟨w, ⟨⟨⟨hadj, hvisw⟩, _⟩, hrec⟩⟩ := h
    obtain ⟨q, hq_path, hq_len, hq_vis⟩ :=
      exists_path_of_hasPathAux hle target (k + 1) w (vis.set w true)
        (Row8.get_set_self vis w true) hrec
    have hq_tail_vis : ∀ x ∈ q.support.tail, vis.get x = false := by
      intro x hx
      have hx' := hq_vis x hx
      by_cases hxw : x = w
      · subst hxw; rw [Row8.get_set_self] at hx'; exact Bool.noConfusion hx'
      · rwa [Row8.get_set_ne vis true hxw] at hx'
    have htail : ∀ x ∈ (Walk.cons (hle u w hadj) q).support.tail, vis.get x = false := by
      intro x hx
      rw [Walk.support_cons, List.tail_cons, support_eq_cons_tail q] at hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hvisw
      · exact hq_tail_vis x hx'
    have hu_not_mem : u ∉ q.support := by
      intro hu
      have hfalse : vis.get u = false := by
        rw [support_eq_cons_tail q] at hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact hvisw
        · exact hq_tail_vis u hu'
      rw [hvisu] at hfalse
      exact Bool.noConfusion hfalse
    refine ⟨Walk.cons (hle u w hadj) q, ?_, by simp [hq_len], htail⟩
    rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
    exact ⟨hu_not_mem, hq_path.support_nodup⟩

private lemma hasPathAux_of_path {H : SimpleGraph (Fin 8)} {m : Mat8}
    (hge : ∀ a b : Fin 8, H.Adj a b → m.get a b = true) (target : Fin 8) :
    ∀ (k : ℕ) (u : Fin 8) (vis : Row8) (p : H.Walk u target),
      p.IsPath → p.length = k →
      (∀ x ∈ p.support.tail, vis.get x = false) →
      hasPathAux m target k u vis = true
  | 0, u, _, Walk.nil, _, _, _ => by simp [hasPathAux]
  | 0, _, _, Walk.cons _ _, _, hlen, _ => by simp at hlen
  | 1, _, _, Walk.nil, _, hlen, _ => by simp at hlen
  | 1, u, vis, Walk.cons hadj Walk.nil, _, _, hvis => by
    simp only [hasPathAux, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨hge u target hadj, hvis target (by simp)⟩
  | 1, _, _, Walk.cons _ (Walk.cons _ _), _, hlen, _ => by simp at hlen
  | k + 2, _, _, Walk.nil, _, hlen, _ => by simp at hlen
  | k + 2, u, vis, @Walk.cons _ _ _ w _ hadj q, hp, hlen, hvis => by
    simp only [hasPathAux, anyFin8_eq_true, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne]
    have hq_len : q.length = k + 1 := by simp at hlen; omega
    have hq_path : q.IsPath := hp.of_cons
    have hw_vis : vis.get w = false :=
      hvis w (by rw [Walk.support_cons, List.tail_cons]; exact q.start_mem_support)
    have hw_ne : w ≠ target := by
      intro heq
      subst heq
      cases q with
      | nil => simp at hq_len
      | cons _ r =>
        have hnd := hq_path.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 r.end_mem_support
    refine ⟨w, ⟨⟨⟨hge u w hadj, hw_vis⟩, hw_ne⟩, ?_⟩⟩
    refine hasPathAux_of_path hge target (k + 1) w (vis.set w true) q hq_path hq_len ?_
    intro x hx
    have hx_ne : x ≠ w := by
      have hnd := hq_path.support_nodup
      rw [support_eq_cons_tail q, List.nodup_cons] at hnd
      exact fun heq ↦ hnd.1 (heq ▸ hx)
    rw [Row8.get_set_ne vis true hx_ne]
    refine hvis x ?_
    rw [Walk.support_cons, List.tail_cons, support_eq_cons_tail q]
    exact List.mem_cons_of_mem w hx

private lemma hasPathAux_of_hamPath {H : SimpleGraph (Fin 8)} {m : Mat8}
    (hge : ∀ a b : Fin 8, H.Adj a b → m.get a b = true)
    {u v : Fin 8} (p : H.Walk u v) (hp : p.IsHamiltonian) :
    hasPathAux m v 7 u (Row8.singleton u) = true := by
  have hlen : p.length = 7 := by
    have hs := hp.length_support
    have hl := p.length_support
    simp only [Fintype.card_fin] at hs
    omega
  refine hasPathAux_of_path hge v 7 u (Row8.singleton u) p hp.isPath hlen ?_
  intro x hx
  have hx_ne : x ≠ u := by
    have hnd := hp.isPath.support_nodup
    rw [support_eq_cons_tail p, List.nodup_cons] at hnd
    exact fun heq ↦ hnd.1 (heq ▸ hx)
  exact Row8.get_singleton_ne hx_ne

/-! ### 3. Witness Table for Figure 1 Isomorphisms and Non-HC Certificate Pairs -/

private def fig1Mat (b₁ b₂ : Bool) : Mat8 where
  r0 := ⟨false, true, true, true, false, false, false, false⟩
  r1 := ⟨true, false, false, false, true, true, false, false⟩
  r2 := ⟨true, false, false, true, false, false, true, b₁⟩
  r3 := ⟨true, false, true, false, false, false, b₂, true⟩
  r4 := ⟨false, true, false, false, false, true, false, true⟩
  r5 := ⟨false, true, false, false, true, false, true, false⟩
  r6 := ⟨false, false, true, b₂, false, true, false, true⟩
  r7 := ⟨false, false, b₁, true, true, false, true, false⟩

private lemma fig1Mat_get (b₁ b₂ : Bool) (u v : Fin 8) :
    (fig1Mat b₁ b₂).get u v = fig1Adj b₁ b₂ u v := by
  revert b₁ b₂ u v; decide

private def witnessPermFun : Fin 6 → Fin 8 → Fin 8
  | 0, 0 => 2 | 0, 1 => 6 | 0, 2 => 7 | 0, 3 => 4 | 0, 4 => 5 | 0, 5 => 1 | 0, 6 => 0 | 0, 7 => 3
  | 1, 0 => 2 | 1, 1 => 7 | 1, 2 => 6 | 1, 3 => 5 | 1, 4 => 4 | 1, 5 => 1 | 1, 6 => 0 | 1, 7 => 3
  | 2, 0 => 3 | 2, 1 => 7 | 2, 2 => 6 | 2, 3 => 5 | 2, 4 => 4 | 2, 5 => 1 | 2, 6 => 0 | 2, 7 => 2
  | 3, 0 => 2 | 3, 1 => 0 | 3, 2 => 1 | 3, 3 => 4 | 3, 4 => 5 | 3, 5 => 6 | 3, 6 => 7 | 3, 7 => 3
  | 4, 0 => 3 | 4, 1 => 0 | 4, 2 => 1 | 4, 3 => 5 | 4, 4 => 4 | 4, 5 => 7 | 4, 6 => 6 | 4, 7 => 2
  | 5, 0 => 3 | 5, 1 => 0 | 5, 2 => 1 | 5, 3 => 4 | 5, 4 => 5 | 5, 5 => 6 | 5, 6 => 7 | 5, 7 => 2

private def witnessPermInv : Fin 6 → Fin 8 → Fin 8
  | 0, 0 => 6 | 0, 1 => 5 | 0, 2 => 0 | 0, 3 => 7 | 0, 4 => 3 | 0, 5 => 4 | 0, 6 => 1 | 0, 7 => 2
  | 1, 0 => 6 | 1, 1 => 5 | 1, 2 => 0 | 1, 3 => 7 | 1, 4 => 4 | 1, 5 => 3 | 1, 6 => 2 | 1, 7 => 1
  | 2, 0 => 6 | 2, 1 => 5 | 2, 2 => 7 | 2, 3 => 0 | 2, 4 => 4 | 2, 5 => 3 | 2, 6 => 2 | 2, 7 => 1
  | 3, 0 => 1 | 3, 1 => 2 | 3, 2 => 0 | 3, 3 => 7 | 3, 4 => 3 | 3, 5 => 4 | 3, 6 => 5 | 3, 7 => 6
  | 4, 0 => 1 | 4, 1 => 2 | 4, 2 => 7 | 4, 3 => 0 | 4, 4 => 4 | 4, 5 => 3 | 4, 6 => 6 | 4, 7 => 5
  | 5, 0 => 1 | 5, 1 => 2 | 5, 2 => 7 | 5, 3 => 0 | 5, 4 => 3 | 5, 5 => 4 | 5, 6 => 5 | 5, 7 => 6

private def witnessPerm (id : Fin 6) : Equiv.Perm (Fin 8) where
  toFun := witnessPermFun id
  invFun := witnessPermInv id
  left_inv := by revert id; decide
  right_inv := by revert id; decide

private def matchesFig1 (m : Mat8) (b₁ b₂ : Bool) (id : Fin 6) : Bool :=
  let fg := fig1Mat b₁ b₂
  allFin8 fun u ↦ allFin8 fun v ↦ m.get u v == fg.get (witnessPermFun id u) (witnessPermFun id v)

private def fig1Witnesses : List (Bool × Bool × Fin 6) :=
  [(false, false, 0), (false, false, 3),
   (true, false, 0), (true, false, 1), (true, false, 2),
   (true, false, 3), (true, false, 4), (true, false, 5),
   (true, true, 0), (true, true, 3)]

private def matchesFig1Table (m : Mat8) : Bool :=
  fig1Witnesses.any fun w ↦ matchesFig1 m w.1 w.2.1 w.2.2

private def notHamConnPairs : List (Fin 8 × Fin 8) :=
  [(1, 5), (1, 6), (2, 6), (0, 3), (2, 5), (1, 4)]

private def isNotHamConn (m : Mat8) : Bool :=
  notHamConnPairs.any fun p ↦ !hasPathAux m p.2 7 p.1 (Row8.singleton p.1)

private lemma notHamConnPairs_ne : ∀ p ∈ notHamConnPairs, p.1 ≠ p.2 := by decide

private lemma fig1Witnesses_flags :
    ∀ w ∈ fig1Witnesses,
      (w.1 = false ∧ w.2.1 = false) ∨
      (w.1 = true ∧ w.2.1 = false) ∨
      (w.1 = true ∧ w.2.1 = true) := by decide

private lemma iso_of_matchesFig1 {H : SimpleGraph (Fin 8)} {m : Mat8}
    (heq : ∀ a b : Fin 8, H.Adj a b ↔ m.get a b = true)
    {b₁ b₂ : Bool} {id : Fin 6} (hm : matchesFig1 m b₁ b₂ id = true) :
    Nonempty (H ≃g fig1Graph b₁ b₂) := by
  simp only [matchesFig1, allFin8_eq_true, beq_iff_eq] at hm
  refine ⟨⟨witnessPerm id, ?_⟩⟩
  intro u v
  rw [fig1Graph_adj, heq u v, ← fig1Mat_get]
  exact (hm u v).symm ▸ Iff.rfl

private lemma iso_fig1_of_matchesFig1Table {H : SimpleGraph (Fin 8)} {m : Mat8}
    (heq : ∀ a b : Fin 8, H.Adj a b ↔ m.get a b = true)
    (hm : matchesFig1Table m = true) :
    Nonempty (H ≃g fig1Graph false false) ∨
    Nonempty (H ≃g fig1Graph true false) ∨
    Nonempty (H ≃g fig1Graph true true) := by
  simp only [matchesFig1Table, List.any_eq_true] at hm
  obtain ⟨⟨b₁, b₂, id⟩, hmem, hmatch⟩ := hm
  rcases fig1Witnesses_flags ⟨b₁, b₂, id⟩ hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl (iso_of_matchesFig1 heq hmatch)
  · exact Or.inr (Or.inl (iso_of_matchesFig1 heq hmatch))
  · exact Or.inr (Or.inr (iso_of_matchesFig1 heq hmatch))

private lemma false_of_isNotHamConn {H : SimpleGraph (Fin 8)} {m : Mat8}
    (hge : ∀ a b : Fin 8, H.Adj a b → m.get a b = true)
    (hHC : H.IsHamiltonianConnected) (hnot : isNotHamConn m = true) : False := by
  simp only [isNotHamConn, List.any_eq_true, Bool.not_eq_true'] at hnot
  obtain ⟨⟨u, v⟩, hmem, hno⟩ := hnot
  have huv : u ≠ v := notHamConnPairs_ne (u, v) hmem
  obtain ⟨p, hp⟩ := SimpleGraph.isHamiltonianConnected_iff_walkIsHamiltonian.mp hHC u v huv
  have hyes := hasPathAux_of_hamPath hge p hp
  rw [hno] at hyes
  exact Bool.noConfusion hyes

/-! ### 4. Reflected Branch-and-Bound Verifier and Soundness -/

private def checkBranch (k : ℕ) (leafOk : Mat8 → Bool) :
    Mat8 → Mat8 → List (Fin 8 × Fin 8) → Bool
  | mn, _, [] => leafOk mn
  | mn, mx, (u, v) :: rest =>
    let mn' := mn.setEdge u v true
    if !(hasPathAux mn' 7 k 0 (Row8.singleton 0) || checkBranch k leafOk mn' mx rest) then
      false
    else
      let mx' := mx.setEdge u v false
      !(mx'.row u).degGe3 || !(mx'.row v).degGe3 || checkBranch k leafOk mn mx' rest

private lemma degGe3_of_isHamiltonianConnected {H : SimpleGraph (Fin 8)}
    (hHC : H.IsHamiltonianConnected) {mx : Mat8}
    (hge : ∀ a b : Fin 8, H.Adj a b → mx.get a b = true) (u : Fin 8) :
    (mx.row u).degGe3 = true := by
  classical
  have h3 : 3 ≤ H.degree u := hHC.three_le_degree (by simp) u
  have hsub :
      H.neighborFinset u ⊆ Finset.univ.filter fun w : Fin 8 ↦ (mx.row u).get w = true := by
    intro w hw
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ w, hge u w ((SimpleGraph.mem_neighborFinset H u w).mp hw)⟩
  have hle := Finset.card_le_card hsub
  rw [SimpleGraph.card_neighborFinset_eq_degree, ← Row8.count_eq_card] at hle
  simp only [Row8.degGe3, Nat.ble_eq]
  omega

private lemma checkBranch_sound {H : SimpleGraph (Fin 8)} {k : ℕ} {leafOk : Mat8 → Bool}
    (hHC : H.IsHamiltonianConnected)
    (hno : ¬ ∃ p : H.Walk 0 7, p.IsPath ∧ p.length = k) :
    ∀ (rem : List (Fin 8 × Fin 8)) (mn mx : Mat8),
      (∀ a b : Fin 8, (mn.get a b = true → H.Adj a b) ∧ (H.Adj a b → mx.get a b = true)) →
      (∀ a b : Fin 8, mn.get a b = mx.get a b ∨ (a, b) ∈ rem ∨ (b, a) ∈ rem) →
      checkBranch k leafOk mn mx rem = true →
      ∃ m : Mat8, (∀ a b : Fin 8, H.Adj a b ↔ m.get a b = true) ∧ leafOk m = true
  | [], mn, mx, hbet, hdec, hchk => by
    refine ⟨mn, fun a b ↦ ⟨fun hadj ↦ ?_, (hbet a b).1⟩, hchk⟩
    have heq : mn.get a b = mx.get a b := by simpa using hdec a b
    rw [heq]; exact (hbet a b).2 hadj
  | (u, v) :: rest, mn, mx, hbet, hdec, hchk => by
    classical
    by_cases hadj : H.Adj u v
    · have hbranch :
          hasPathAux (mn.setEdge u v true) 7 k 0 (Row8.singleton 0) = true ∨
            checkBranch k leafOk (mn.setEdge u v true) mx rest = true := by
        dsimp only [checkBranch] at hchk
        cases h1 : hasPathAux (mn.setEdge u v true) 7 k 0 (Row8.singleton 0) <;>
          cases h2 : checkBranch k leafOk (mn.setEdge u v true) mx rest <;>
          simp_all
      have hbet' : ∀ a b : Fin 8,
          ((mn.setEdge u v true).get a b = true → H.Adj a b) ∧
            (H.Adj a b → mx.get a b = true) := by
        intro a b
        refine ⟨fun h ↦ ?_, (hbet a b).2⟩
        rw [Mat8.get_setEdge] at h
        split_ifs at h with hpair
        · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hadj
          · exact hadj.symm
        · exact (hbet a b).1 h
      rcases hbranch with hpath | hrec
      · exfalso
        obtain ⟨p, hp, hlen, _⟩ :=
          exists_path_of_hasPathAux (fun a b ↦ (hbet' a b).1) 7 k 0 (Row8.singleton 0)
            (Row8.get_singleton_self 0) hpath
        exact hno ⟨p, hp, hlen⟩
      · refine checkBranch_sound hHC hno rest (mn.setEdge u v true) mx hbet' ?_ hrec
        intro a b
        rw [Mat8.get_setEdge]
        split_ifs with hpair
        · left
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ((hbet a b).2 hadj).symm
          · exact ((hbet a b).2 hadj.symm).symm
        · rcases hdec a b with heq | hmem | hmem
          · exact Or.inl heq
          · rcases List.mem_cons.mp hmem with hcons | hrest
            · exact absurd (Or.inl (Prod.mk.inj hcons)) hpair
            · exact Or.inr (Or.inl hrest)
          · rcases List.mem_cons.mp hmem with hcons | hrest
            · have hba := Prod.mk.inj hcons
              exact absurd (Or.inr ⟨hba.2, hba.1⟩) hpair
            · exact Or.inr (Or.inr hrest)
    · have hbranch :
          ((mx.setEdge u v false).row u).degGe3 = false ∨
          ((mx.setEdge u v false).row v).degGe3 = false ∨
          checkBranch k leafOk mn (mx.setEdge u v false) rest = true := by
        dsimp only [checkBranch] at hchk
        cases h1 : hasPathAux (mn.setEdge u v true) 7 k 0 (Row8.singleton 0) <;>
          cases h2 : checkBranch k leafOk (mn.setEdge u v true) mx rest <;>
          simp_all <;> tauto
      have hbet' : ∀ a b : Fin 8,
          (mn.get a b = true → H.Adj a b) ∧
            (H.Adj a b → (mx.setEdge u v false).get a b = true) := by
        intro a b
        refine ⟨(hbet a b).1, fun h ↦ ?_⟩
        rw [Mat8.get_setEdge]
        split_ifs with hpair
        · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (hadj h).elim
          · exact (hadj h.symm).elim
        · exact (hbet a b).2 h
      rcases hbranch with hu3 | hv3 | hrec
      · have := degGe3_of_isHamiltonianConnected hHC (fun a b ↦ (hbet' a b).2) u
        rw [hu3] at this; exact Bool.noConfusion this
      · have := degGe3_of_isHamiltonianConnected hHC (fun a b ↦ (hbet' a b).2) v
        rw [hv3] at this; exact Bool.noConfusion this
      · refine checkBranch_sound hHC hno rest mn (mx.setEdge u v false) hbet' ?_ hrec
        intro a b
        rw [Mat8.get_setEdge]
        split_ifs with hpair
        · left
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · cases hmn : mn.get a b
            · rfl
            · exact (hadj ((hbet a b).1 hmn)).elim
          · cases hmn : mn.get a b
            · rfl
            · exact (hadj ((hbet a b).1 hmn).symm).elim
        · rcases hdec a b with heq | hmem | hmem
          · exact Or.inl heq
          · rcases List.mem_cons.mp hmem with hcons | hrest
            · exact absurd (Or.inl (Prod.mk.inj hcons)) hpair
            · exact Or.inr (Or.inl hrest)
          · rcases List.mem_cons.mp hmem with hcons | hrest
            · have hba := Prod.mk.inj hcons
              exact absurd (Or.inr ⟨hba.2, hba.1⟩) hpair
            · exact Or.inr (Or.inr hrest)

/-! ### 5. Initial Matrices, Ordered Chord Lists, and Kernel Verification -/

private def pathMat8 : Mat8 where
  r0 := ⟨false, true, false, false, false, false, false, false⟩
  r1 := ⟨true, false, true, false, false, false, false, false⟩
  r2 := ⟨false, true, false, true, false, false, false, false⟩
  r3 := ⟨false, false, true, false, true, false, false, false⟩
  r4 := ⟨false, false, false, true, false, true, false, false⟩
  r5 := ⟨false, false, false, false, true, false, true, false⟩
  r6 := ⟨false, false, false, false, false, true, false, true⟩
  r7 := ⟨false, false, false, false, false, false, true, false⟩

private def completeMat8 : Mat8 where
  r0 := ⟨false, true, true, true, true, true, true, true⟩
  r1 := ⟨true, false, true, true, true, true, true, true⟩
  r2 := ⟨true, true, false, true, true, true, true, true⟩
  r3 := ⟨true, true, true, false, true, true, true, true⟩
  r4 := ⟨true, true, true, true, false, true, true, true⟩
  r5 := ⟨true, true, true, true, true, false, true, true⟩
  r6 := ⟨true, true, true, true, true, true, false, true⟩
  r7 := ⟨true, true, true, true, true, true, true, false⟩

private def chords6 : List (Fin 8 × Fin 8) :=
  [(0, 2), (5, 7), (1, 3), (2, 4), (3, 5), (4, 6), (0, 7),
   (0, 3), (0, 4), (0, 5), (0, 6), (1, 7), (2, 7), (3, 7),
   (4, 7), (1, 4), (1, 5), (1, 6), (2, 5), (2, 6), (3, 6)]

private def chords5 : List (Fin 8 × Fin 8) :=
  [(0, 3), (4, 7), (1, 4), (2, 5), (3, 6), (0, 7), (0, 2),
   (0, 4), (0, 5), (0, 6), (1, 7), (2, 7), (3, 7), (5, 7),
   (1, 3), (1, 5), (1, 6), (2, 4), (2, 6), (3, 5), (4, 6)]

private def chords4 : List (Fin 8 × Fin 8) :=
  [(0, 4), (3, 7), (1, 5), (2, 6), (0, 7), (0, 2), (0, 3),
   (0, 5), (0, 6), (1, 7), (2, 7), (4, 7), (5, 7), (1, 3),
   (1, 4), (1, 6), (2, 4), (2, 5), (3, 5), (3, 6), (4, 6)]

private lemma pathMat8_get_iff (a b : Fin 8) :
    pathMat8.get a b = true ↔ a.val + 1 = b.val ∨ b.val + 1 = a.val := by
  revert a b; decide

private lemma completeMat8_get_iff (a b : Fin 8) :
    completeMat8.get a b = true ↔ a ≠ b := by
  revert a b; decide

private lemma decided_chords6 :
    ∀ a b : Fin 8, pathMat8.get a b = completeMat8.get a b ∨
      (a, b) ∈ chords6 ∨ (b, a) ∈ chords6 := by decide

private lemma decided_chords5 :
    ∀ a b : Fin 8, pathMat8.get a b = completeMat8.get a b ∨
      (a, b) ∈ chords5 ∨ (b, a) ∈ chords5 := by decide

private lemma decided_chords4 :
    ∀ a b : Fin 8, pathMat8.get a b = completeMat8.get a b ∨
      (a, b) ∈ chords4 ∨ (b, a) ∈ chords4 := by decide

private lemma verify_k6 :
    checkBranch 6 isNotHamConn pathMat8 completeMat8 chords6 = true := by decide

private lemma verify_k5 :
    checkBranch 5 isNotHamConn pathMat8 completeMat8 chords5 = true := by decide

private lemma verify_k4 :
    checkBranch 4 (fun m ↦ matchesFig1Table m || isNotHamConn m)
      pathMat8 completeMat8 chords4 = true := by decide

/-! ### 6. Main Classification Theorems -/

private lemma exists_hamEquiv_fin8 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsHamiltonianConnected) (hcard : Fintype.card V = 8) {u v : V} (huv : u ≠ v) :
    ∃ e : Fin 8 ≃ V, e 0 = u ∧ e 7 = v ∧
      ∀ i : Fin 7, G.Adj (e i.castSucc) (e i.succ) := by
  classical
  obtain ⟨p, hp⟩ := SimpleGraph.isHamiltonianConnected_iff_walkIsHamiltonian.mp hG u v huv
  have hsupp : p.support.length = 8 := hp.length_support.trans hcard
  have hlen : p.length = 7 := by have := p.length_support; omega
  let e : Fin 8 ≃ V := (finCongr hsupp.symm).trans hp.getVertEquiv
  have he_get : ∀ i : Fin 8, e i = p.getVert i.val := fun _ ↦ rfl
  refine ⟨e, ?_, ?_, fun i ↦ ?_⟩
  · rw [he_get]; exact Walk.getVert_zero p
  · rw [he_get]; change p.getVert 7 = v; rw [← hlen]; exact Walk.getVert_length p
  · rw [he_get, he_get, Fin.val_castSucc, Fin.val_succ]; exact p.adj_getVert_succ (by omega)

private lemma between_pathMat8_completeMat8 {H : SimpleGraph (Fin 8)}
    (hstep : ∀ i : Fin 7, H.Adj i.castSucc i.succ) :
    ∀ a b : Fin 8,
      (pathMat8.get a b = true → H.Adj a b) ∧ (H.Adj a b → completeMat8.get a b = true) := by
  intro a b
  refine ⟨fun hp ↦ ?_, fun hadj ↦ (completeMat8_get_iff a b).mpr hadj.ne⟩
  rcases (pathMat8_get_iff a b).mp hp with h | h
  · have ha_lt : a.val < 7 := by have := b.isLt; omega
    have ha : (⟨a.val, ha_lt⟩ : Fin 7).castSucc = a := Fin.ext rfl
    have hb : (⟨a.val, ha_lt⟩ : Fin 7).succ = b := Fin.ext h
    simpa only [ha, hb] using hstep ⟨a.val, ha_lt⟩
  · have hb_lt : b.val < 7 := by have := a.isLt; omega
    have hb : (⟨b.val, hb_lt⟩ : Fin 7).castSucc = b := Fin.ext rfl
    have ha : (⟨b.val, hb_lt⟩ : Fin 7).succ = a := Fin.ext h
    have hadj : H.Adj b a := by simpa only [hb, ha] using hstep ⟨b.val, hb_lt⟩
    exact hadj.symm

/-- **Proposition 1 and Figure 1 (8-vertex classification)** (`revision.tex:134, 136-138, 177`):
every finite counterexample to `FaudreeSchelpConjectureFor` on `8` vertices is isomorphic to one of
the three pairwise non-isomorphic graphs `fig1Graph false false` (12 edges), `fig1Graph true false`
(13 edges), or `fig1Graph true true` (14 edges). -/
theorem iso_fig1Graph_of_card_eq_eight_not_faudreeSchelpConjectureFor
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcard : Fintype.card V = 8) (h : ¬ FaudreeSchelpConjectureFor G) :
    Nonempty (G ≃g fig1Graph false false) ∨
    Nonempty (G ≃g fig1Graph true false) ∨
    Nonempty (G ≃g fig1Graph true true) := by
  classical
  rw [faudreeSchelpConjectureFor_iff_nat] at h
  push Not at h
  obtain ⟨hHC, k, hk1, hk2, hnotP⟩ := h
  have hk_ne7 : k ≠ 7 := by
    rintro rfl
    have hP8 : HasPathOfOrder G (Fintype.card V) :=
      hasPathOfOrder_card_iff_isHamiltonianConnected.mpr hHC
    rw [hcard] at hP8
    exact hnotP hP8
  rw [hasPathOfOrder_succ_iff] at hnotP
  push Not at hnotP
  obtain ⟨u, v, huv, hnoG⟩ := hnotP
  obtain ⟨e, he0, he7, hstep⟩ := exists_hamEquiv_fin8 hHC hcard huv
  let H : SimpleGraph (Fin 8) := G.comap e
  let isoGH : G ≃g H :=
    { toEquiv := e.symm
      map_rel_iff' := fun {a b} ↦ by simp [H, e.apply_symm_apply] }
  have hHC_H : H.IsHamiltonianConnected := isoGH.isHamiltonianConnected_iff.mp hHC
  have hnoH : ¬ ∃ p : H.Walk 0 7, p.IsPath ∧ p.length = k := by
    rintro ⟨p, hp, hlen⟩
    have he0' : isoGH.symm.toHom 0 = u := he0
    have he7' : isoGH.symm.toHom 7 = v := he7
    refine hnoG ((p.map isoGH.symm.toHom).copy he0' he7') ?_ ?_
    · rw [Walk.isPath_copy]; exact hp.map isoGH.symm.injective
    · simp [hlen]
  have hbet := between_pathMat8_completeMat8 (H := H) hstep
  have liftIso : ∀ {b₁ b₂ : Bool}, Nonempty (H ≃g fig1Graph b₁ b₂) →
      Nonempty (G ≃g fig1Graph b₁ b₂) :=
    fun ⟨ψ⟩ ↦ ⟨isoGH.trans ψ⟩
  rcases (by omega : k = 4 ∨ k = 5 ∨ k = 6) with rfl | rfl | rfl
  · obtain ⟨m, hm_eq, hm_ok⟩ := checkBranch_sound hHC_H hnoH chords4 pathMat8 completeMat8
      hbet decided_chords4 verify_k4
    rcases Bool.or_eq_true_iff.mp hm_ok with hfig | hnhc
    · rcases iso_fig1_of_matchesFig1Table hm_eq hfig with h1 | h2 | h3
      · exact Or.inl (liftIso h1)
      · exact Or.inr (Or.inl (liftIso h2))
      · exact Or.inr (Or.inr (liftIso h3))
    · exact (false_of_isNotHamConn (fun a b hab ↦ (hm_eq a b).mp hab) hHC_H hnhc).elim
  · obtain ⟨m, hm_eq, hm_ok⟩ := checkBranch_sound hHC_H hnoH chords5 pathMat8 completeMat8
      hbet decided_chords5 verify_k5
    exact (false_of_isNotHamConn (fun a b hab ↦ (hm_eq a b).mp hab) hHC_H hm_ok).elim
  · obtain ⟨m, hm_eq, hm_ok⟩ := checkBranch_sound hHC_H hnoH chords6 pathMat8 completeMat8
      hbet decided_chords6 verify_k6
    exact (false_of_isNotHamConn (fun a b hab ↦ (hm_eq a b).mp hab) hHC_H hm_ok).elim

/-- **Proposition 1 and Figure 1 (12-edge uniqueness)** (`revision.tex:136-138, 177`):
every finite counterexample to `FaudreeSchelpConjectureFor` with `12` edges is isomorphic to the
cubic planar 8-vertex graph `fig1Graph false false`. -/
theorem iso_fig1Graph_false_false_of_card_edgeFinset_eq_twelve
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hedges : G.edgeFinset.card = 12) (h : ¬ FaudreeSchelpConjectureFor G) :
    Nonempty (G ≃g fig1Graph false false) := by
  have h8 : 8 ≤ Fintype.card V := eight_le_card_of_not_faudreeSchelpConjectureFor h
  have hHC : G.IsHamiltonianConnected := by
    by_contra hnhc
    exact h (faudreeSchelpConjectureFor_iff_nat.mpr fun hhc ↦ (hnhc hhc).elim)
  have hdeg := hHC.three_mul_card_le_two_mul_card_edgeFinset (by omega)
  have hcard : Fintype.card V = 8 := by omega
  rcases iso_fig1Graph_of_card_eq_eight_not_faudreeSchelpConjectureFor hcard h with
    h0 | h1 | h2
  · exact h0
  · exfalso
    obtain ⟨e⟩ := h1
    have hc := e.card_edgeFinset_eq
    rw [hedges, card_edgeFinset_fig1Graph] at hc
    norm_num at hc
  · exfalso
    obtain ⟨e⟩ := h2
    have hc := e.card_edgeFinset_eq
    rw [hedges, card_edgeFinset_fig1Graph] at hc
    norm_num at hc

end Papers.arxiv_2506_09667
