module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Dupont-Bouillard, "Extended
   formulations for induced tree and path polytopes of chordal graphs", arXiv:2512.08554,
   https://arxiv.org/abs/2512.08554. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import Papers.arxiv_2512_08554.Defs

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import PaperLib.Combinatorics.GraphMinor.Contraction
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Section 2 (Lemma 2.1): Edge Contractions of Chordal Graphs

This module formalizes Lemma 2.1 (`lemma:chordalcontract`, `main.tex:453-455`) of
Alexandre Dupont-Bouillard, *Extended formulations for induced tree and path polytopes of
chordal graphs* (`arXiv:2512.08554`):

## Main results

- `not_isChordal_of_cycle_seq`: an explicit cyclic sequence of `m ≥ 4` distinct vertices forming a
  chordless cycle witnesses `¬ G.IsChordal`.
- `isChordal_contractEdges` (Lemma 2.1, `lemma:chordalcontract`): contracting any subset
  `F ⊆ E(G)` of edges of a chordal graph `G` yields a chordal graph `G / F`.
-/

public section

namespace Papers.arxiv_2512_08554

open Finset SimpleGraph

/-! ### Lemma 2.1: Edge Contractions Preserve Chordality -/

/-- Two vertices in the same equivalence class of `edgeSetSetoid G F` are connected by a walk
inside that equivalence class. -/
private theorem reachable_within_class_of_edgeSetSetoid {V : Type*} {G : SimpleGraph V}
    {F : Set (Sym2 V)} {u v : V} (h : (edgeSetSetoid G F).r u v) :
    (G.induce {x : V | (edgeSetSetoid G F).r u x}).Reachable
      ⟨u, (edgeSetSetoid G F).iseqv.refl u⟩ ⟨v, h⟩ := by
  have hr : ∀ a b, (edgeSetSetoid G F).r a b →
      ∀ (ha : (edgeSetSetoid G F).r u a) (hb : (edgeSetSetoid G F).r u b),
        (G.induce {x : V | (edgeSetSetoid G F).r u x}).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b hab
    rw [edgeSetSetoid_rel_iff] at hab
    induction hab with
    | rel x y hxy =>
      intro hx hy
      exact Adj.reachable hxy.1
    | refl x =>
      intro hx _
      exact Reachable.refl _
    | symm x y _ ih =>
      intro hx hy
      exact (ih hy hx).symm
    | trans x y z hxy hyz ih1 ih2 =>
      intro hx hz
      have hy : (edgeSetSetoid G F).r u y :=
        (edgeSetSetoid G F).iseqv.trans hx (edgeSetSetoid_rel_iff.mpr hxy)
      exact (ih1 hx hy).trans (ih2 hy hz)
  exact hr u v h ((edgeSetSetoid G F).iseqv.refl u) h

/-- Taking a walk up to the first occurrence of its `k`-th vertex has length at most `k`. -/
theorem length_takeUntil_getVert_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) (k : ℕ) :
    (p.takeUntil (p.getVert k) (Walk.getVert_mem_support p k)).length ≤ k := by
  induction p generalizing k with
  | nil => simp
  | @cons a b c h rest ih =>
    cases k with
    | zero => simp [Walk.takeUntil]; rfl
    | succ k' =>
      simp only [Walk.takeUntil]
      split_ifs with hx
      · generalize (Walk.cons h rest).getVert (k' + 1) = z at hx ⊢
        subst hx
        simp
      · simp only [Walk.length_cons]
        exact Nat.succ_le_succ (ih k')

/-- Taking a walk from the last occurrence of its `k`-th vertex to the end has length at most
`p.length - k`. -/
theorem exists_suffix_walk_from_getVert {V : Type*} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) {k : ℕ} (hk : k ≤ p.length) :
    ∃ q : G.Walk (p.getVert k) v, q.length ≤ p.length - k := by
  induction p generalizing k with
  | nil =>
    exact ⟨Walk.nil, by simp⟩
  | @cons a b c h rest ih =>
    cases k with
    | zero => exact ⟨Walk.cons h rest, le_rfl⟩
    | succ k' =>
      simp only [Walk.length_cons] at hk ⊢
      obtain ⟨q, hq⟩ := ih (k := k') (by omega)
      refine ⟨q, by simpa using hq⟩

private theorem walk_getElem_support {V : Type*} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) {k : ℕ} (hk : k < p.support.length) :
    p.support[k]'hk = p.getVert k := by
  induction p generalizing k with
  | nil =>
    cases k with
    | zero => rfl
    | succ k' => simp at hk
  | cons h rest ih =>
    cases k with
    | zero => rfl
    | succ k' => exact ih (by simpa using hk)

/-- Given a finite sequence of vertices `w : Fin m → V` (`m ≥ 4`) whose consecutive pairs are
joined by `G`-edges (cyclically) and NO non-consecutive pairs are adjacent in `G` (an induced
hole), `G` is not chordal. -/
theorem not_isChordal_of_cycle_seq {V : Type*} {G : SimpleGraph V} {m : ℕ} (hm : 4 ≤ m)
    (w : Fin m → V) (hinj : Function.Injective w)
    (hadj : ∀ i : Fin m, G.Adj (w i) (w (i + ⟨1, by omega⟩)))
    (hnonadj : ∀ i j : Fin m, j ≠ i → j ≠ i + ⟨1, by omega⟩ → i ≠ j + ⟨1, by omega⟩ →
      ¬ G.Adj (w i) (w j)) :
    ¬ G.IsChordal := by
  intro hG
  have : NeZero m := ⟨by omega⟩
  have h1eq : (1 : Fin m) = ⟨1, by omega⟩ :=
    Fin.ext (by rw [Fin.val_one' m, Nat.mod_eq_of_lt (by omega : 1 < m)])
  let f : cycleGraph m ↪g G :=
    { toFun := w
      inj' := hinj
      map_rel_iff' := by
        intro i j
        constructor
        · intro hij
          by_contra hnc
          have hne : j ≠ i := fun h ↦ G.loopless.irrefl (w i) (h ▸ hij)
          have hne1 : j ≠ i + ⟨1, by omega⟩ := by
            intro h
            apply hnc
            rw [h, ← h1eq]
            exact TauCeti.cycleGraph_adj_add_one (by omega) i
          have hne2 : i ≠ j + ⟨1, by omega⟩ := by
            intro h
            apply hnc
            rw [h, ← h1eq]
            exact (TauCeti.cycleGraph_adj_add_one (by omega) j).symm
          exact hnonadj i j hne hne1 hne2 hij
        · intro hc
          rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hc with h | h
          · rw [h, h1eq]; exact hadj i
          · rw [h, h1eq]; exact (hadj j).symm }
  have hempty := (SimpleGraph.isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hG) m hm
  exact hempty.false f

/-- **Lemma 2.1** (`lemma:chordalcontract`, `main.tex:453-455`):
If `G` is chordal, then contracting any subset `F ⊆ E(G)` of edges yields a chordal graph
`G / F`. -/
theorem isChordal_contractEdges {V : Type*} {G : SimpleGraph V} (hG : G.IsChordal)
    (F : Set (Sym2 V)) : (contractEdges G F).IsChordal := by
  classical
  rw [SimpleGraph.isChordal_iff_forall_isEmpty_cycleGraph_embedding]
  intro m hm
  refine ⟨fun f ↦ ?_⟩
  have : NeZero m := ⟨by omega⟩
  have h1eq : (1 : Fin m) = ⟨1, by omega⟩ :=
    Fin.ext (by rw [Fin.val_one' m, Nat.mod_eq_of_lt (by omega : 1 < m)])
  let C (i : Fin m) : Set V := {x : V | Quotient.mk (edgeSetSetoid G F) x = f i}
  have hC_disj : ∀ i j : Fin m, i ≠ j → ∀ x ∈ C i, ∀ y ∈ C j, x ≠ y := by
    intro i j hij x hx y hy hxy
    subst hxy
    exact hij (f.injective (hx.symm.trans hy))
  have hC_no_edge : ∀ i j : Fin m, ¬ (cycleGraph m).Adj i j → i ≠ j →
      ∀ x ∈ C i, ∀ y ∈ C j, ¬ G.Adj x y := by
    intro i j hna hij x hx y hy hxy
    have hq : (contractEdges G F).Adj (f i) (f j) := by
      rw [← hx, ← hy, contractEdges_eq, SimpleGraph.quotientGraph_adj_iff]
      exact ⟨fun h ↦ hij (f.injective (hx.symm.trans (h.trans hy))),
        ⟨x, y, hxy, rfl, rfl⟩⟩
    exact hna (f.map_rel_iff.mp hq)
  -- A valid cycle lift through classes `C_0, ..., C_{m-1}`: walks `p_i` inside `C_i` from `b_{i-1}`
  -- to `a_i` with edges `a_i ~ b_i` from `C_i` to `C_{i+1}`.
  let ValidLift (L : ℕ) : Prop :=
    ∃ (a b : Fin m → V) (ha : ∀ i, a i ∈ C i) (hb : ∀ i, b i ∈ C (i + 1)),
      (∀ i, G.Adj (a i) (b i)) ∧
      ∃ p : ∀ i : Fin m, (G.induce (C i)).Walk ⟨b (i - 1), by simpa using hb (i - 1)⟩ ⟨a i, ha i⟩,
        (∑ i : Fin m, (p i).length) = L
  -- Construct an initial valid lift from the edges of `f`
  have hex_lift : ∃ L, ValidLift L := by
    have hedge : ∀ i : Fin m, ∃ x ∈ C i, ∃ y ∈ C (i + 1), G.Adj x y := by
      intro i
      have hq : (contractEdges G F).Adj (f i) (f (i + 1)) :=
        f.map_rel_iff.mpr (TauCeti.cycleGraph_adj_add_one (by omega) i)
      obtain ⟨r₁, hr₁⟩ := Quotient.exists_rep (f i)
      obtain ⟨r₂, hr₂⟩ := Quotient.exists_rep (f (i + 1))
      rw [← hr₁, ← hr₂, contractEdges_eq, SimpleGraph.quotientGraph_adj_iff] at hq
      obtain ⟨_, x, y, hxy, hx, hy⟩ := hq
      exact ⟨x, hx.trans hr₁, y, hy.trans hr₂, hxy⟩
    choose a ha b hb hadj using hedge
    have hwalk : ∀ i : Fin m,
        Nonempty ((G.induce (C i)).Walk ⟨b (i - 1), by simpa using hb (i - 1)⟩ ⟨a i, ha i⟩) := by
      intro i
      have hbi : b (i - 1) ∈ C i := by simpa using hb (i - 1)
      have hrel : (edgeSetSetoid G F).r (b (i - 1)) (a i) :=
        Quotient.exact (hbi.trans (ha i).symm)
      have hreach := reachable_within_class_of_edgeSetSetoid hrel
      obtain ⟨q⟩ := hreach
      let g : G.induce {x | (edgeSetSetoid G F).r (b (i - 1)) x} →g G.induce (C i) :=
        ⟨fun x ↦ ⟨x.1, (Quotient.sound x.2).symm.trans hbi⟩, fun h ↦ h⟩
      exact ⟨q.map g⟩
    let p : ∀ i : Fin m,
        (G.induce (C i)).Walk ⟨b (i - 1), by simpa using hb (i - 1)⟩ ⟨a i, ha i⟩ :=
      fun i ↦ Classical.choice (hwalk i)
    exact ⟨∑ i : Fin m, (p i).length, a, b, ha, hb, hadj, p, rfl⟩
  -- Minimize total length `L = ∑_i (p i).length`
  let Lmin := Nat.find hex_lift
  obtain ⟨a, b, ha, hb, hadj, p, hp_sum⟩ := Nat.find_spec hex_lift
  have hmin : ∀ L', ValidLift L' → Lmin ≤ L' := fun L' hL' ↦ Nat.find_min' hex_lift hL'
  -- Helper: each `p i` is a simple path (cannot be shortened inside `C i`)
  have hp_path : ∀ i : Fin m, (p i).IsPath := by
    intro i
    by_contra hnp
    have hnd : ¬ (p i).support.Nodup := fun h ↦ hnp (Walk.IsPath.mk' h)
    have hdup : ∃ k₁ k₂ : ℕ, k₁ < k₂ ∧ k₂ ≤ (p i).length ∧
        (p i).getVert k₁ = (p i).getVert k₂ := by
      rw [List.nodup_iff_injective_getElem] at hnd
      unfold Function.Injective at hnd
      push Not at hnd
      obtain ⟨idx₁, idx₂, heq, hne⟩ := hnd
      have hlen : (p i).support.length = (p i).length + 1 := Walk.length_support (p i)
      have hv1 : (p i).support[idx₁.val]'idx₁.isLt = (p i).getVert idx₁.val :=
        walk_getElem_support (p i) idx₁.isLt
      have hv2 : (p i).support[idx₂.val]'idx₂.isLt = (p i).getVert idx₂.val :=
        walk_getElem_support (p i) idx₂.isLt
      rw [hv1, hv2] at heq
      have hne_val : idx₁.val ≠ idx₂.val := fun h ↦ hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · exact ⟨idx₁.val, idx₂.val, hlt, by omega, heq⟩
      · exact ⟨idx₂.val, idx₁.val, hgt, by omega, heq.symm⟩
    obtain ⟨k₁, k₂, hk12, hk2, hget_eq⟩ := hdup
    let q1 := (p i).takeUntil ((p i).getVert k₁) (Walk.getVert_mem_support _ k₁)
    obtain ⟨q2, hq2_len⟩ := exists_suffix_walk_from_getVert (p i) hk2
    have hq1_len : q1.length ≤ k₁ := length_takeUntil_getVert_le (p i) k₁
    let q := q1.append (q2.copy hget_eq.symm rfl)
    have hq_lt : q.length < (p i).length := by
      rw [Walk.length_append, Walk.length_copy]
      omega
    let p' : ∀ j : Fin m,
        (G.induce (C j)).Walk ⟨b (j - 1), by simpa using hb (j - 1)⟩ ⟨a j, ha j⟩ :=
      fun j ↦ if h : j = i then h ▸ q else p j
    have hlt_sum : ∑ j : Fin m, (p' j).length < Lmin := by
      dsimp only [Lmin]
      rw [← hp_sum]
      refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, ?_⟩
      · by_cases h : j = i
        · subst h; simp only [p', dite_true]; exact hq_lt.le
        · simp only [p', h, dite_false, le_rfl]
      · simp only [p', dite_true]; exact hq_lt
    exact not_le_of_gt hlt_sum (hmin _ ⟨a, b, ha, hb, hadj, p', rfl⟩)
  -- Helper: no chord inside `p i` (`k₂ - k₁ ≥ 2` → not adjacent)
  have hp_chordless : ∀ (i : Fin m) (k₁ k₂ : ℕ),
      k₁ + 2 ≤ k₂ → k₂ ≤ (p i).length → ¬ G.Adj ((p i).getVert k₁).1 ((p i).getVert k₂).1 := by
    intro i k₁ k₂ hk12 hk2 hchord
    let q1 := (p i).takeUntil ((p i).getVert k₁) (Walk.getVert_mem_support _ k₁)
    obtain ⟨q2, hq2_len⟩ := exists_suffix_walk_from_getVert (p i) hk2
    have hq1_len : q1.length ≤ k₁ := length_takeUntil_getVert_le (p i) k₁
    have hchord_ind : (G.induce (C i)).Adj ((p i).getVert k₁) ((p i).getVert k₂) := hchord
    let q := q1.append (Walk.cons hchord_ind q2)
    have hq_lt : q.length < (p i).length := by
      rw [Walk.length_append, Walk.length_cons]; omega
    let p' : ∀ j : Fin m,
        (G.induce (C j)).Walk ⟨b (j - 1), by simpa using hb (j - 1)⟩ ⟨a j, ha j⟩ :=
      fun j ↦ if h : j = i then h ▸ q else p j
    have hlt_sum : ∑ j : Fin m, (p' j).length < Lmin := by
      dsimp only [Lmin]
      rw [← hp_sum]
      refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, ?_⟩
      · by_cases h : j = i
        · subst h; simp only [p', dite_true]; exact hq_lt.le
        · simp only [p', h, dite_false, le_rfl]
      · simp only [p', dite_true]; exact hq_lt
    exact not_le_of_gt hlt_sum (hmin _ ⟨a, b, ha, hb, hadj, p', rfl⟩)
  -- Helper: no cross-chord between `p i` and `p (i + 1)` other than `(a i, b i)`
  have hp_cross_no_chord : ∀ (i : Fin m) (k₁ k₂ : ℕ),
      k₁ ≤ (p i).length → k₂ ≤ (p (i + 1)).length →
      (k₁ < (p i).length ∨ 0 < k₂) →
      ¬ G.Adj ((p i).getVert k₁).1 ((p (i + 1)).getVert k₂).1 := by
    intro i k₁ k₂ hk₁ hk₂ hstrict hxy
    let x := (p i).getVert k₁
    let y := (p (i + 1)).getVert k₂
    let q1 := (p i).takeUntil x (Walk.getVert_mem_support _ k₁)
    obtain ⟨q2, hq2_len⟩ := exists_suffix_walk_from_getVert (p (i + 1)) hk₂
    have hq1_len : q1.length ≤ k₁ := length_takeUntil_getVert_le (p i) k₁
    have hi_ne : i ≠ i + 1 := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_add, Fin.val_one' m, Nat.mod_eq_of_lt (by omega : 1 < m)] at hv
      by_cases hlt : i.val + 1 < m
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    let a' : Fin m → V := fun j ↦ if j = i then x.1 else a j
    let b' : Fin m → V := fun j ↦ if j = i then y.1 else b j
    have ha' : ∀ j, a' j ∈ C j := fun j ↦ by
      by_cases h : j = i
      · subst h; simp only [a', ite_true]; exact x.2
      · simp only [a', h, ite_false]; exact ha j
    have hb' : ∀ j, b' j ∈ C (j + 1) := fun j ↦ by
      by_cases h : j = i
      · subst h; simp only [b', ite_true]; exact y.2
      · simp only [b', h, ite_false]; exact hb j
    have hadj' : ∀ j, G.Adj (a' j) (b' j) := fun j ↦ by
      by_cases h : j = i
      · subst h; simp only [a', b', ite_true]; exact hxy
      · simp only [a', b', h, ite_false]; exact hadj j
    have hsub_ne : i - 1 ≠ i := fun heq ↦
      hi_ne ((sub_add_cancel i 1).symm.trans (congrArg (· + 1) heq))
    let p' : ∀ j : Fin m,
        (G.induce (C j)).Walk ⟨b' (j - 1), by simpa using hb' (j - 1)⟩ ⟨a' j, ha' j⟩ := fun j ↦
      if hj : j = i then by
        subst hj
        exact q1.copy (Subtype.ext (by simp [b', hsub_ne])) (Subtype.ext (by simp [a']))
      else if hj1 : j = i + 1 then by
        subst hj1
        exact q2.copy (Subtype.ext (by simp [b', y])) (Subtype.ext (by simp [a', hi_ne.symm]))
      else
        have hjm : j - 1 ≠ i := fun h ↦ hj1 ((sub_add_cancel j 1).symm.trans (congrArg (· + 1) h))
        (p j).copy (Subtype.ext (by simp [b', hjm])) (Subtype.ext (by simp [a', hj]))
    have hp'_len : ∀ j : Fin m, (p' j).length =
        if j = i then q1.length else if j = i + 1 then q2.length else (p j).length := by
      intro j
      by_cases hj : j = i
      · subst hj; simp only [p', dite_true, ite_true, Walk.length_copy]; rfl
      · by_cases hj1 : j = i + 1
        · subst hj1
          simp only [p', hj, dite_false, dite_true, ite_false, ite_true, Walk.length_copy]
        · simp only [p', hj, hj1, dite_false, ite_false, Walk.length_copy]
    have hlt_sum : ∑ j : Fin m, (p' j).length < Lmin := by
      dsimp only [Lmin]
      rw [← hp_sum]
      rcases hstrict with h1 | h2
      · refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, ?_⟩
        · rw [hp'_len j]
          split_ifs with hj hj1
          · subst hj; omega
          · subst hj1; omega
          · exact le_rfl
        · rw [hp'_len i]; simp only [ite_true]; omega
      · refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i + 1, Finset.mem_univ (i + 1), ?_⟩
        · rw [hp'_len j]
          split_ifs with hj hj1
          · subst hj; omega
          · subst hj1; omega
          · exact le_rfl
        · rw [hp'_len (i + 1)]; simp only [hi_ne.symm, ite_false, ite_true]; omega
    exact not_le_of_gt hlt_sum (hmin _ ⟨a', b', ha', hb', hadj', p', rfl⟩)
  -- Now flatten `(p i).support` over `i = 0, ..., m - 1` into a list `pairs` of length `m + Lmin`
  let segs : List (List (Fin m × ℕ)) :=
    (List.finRange m).map fun i ↦ (List.range ((p i).length + 1)).map fun k ↦ (i, k)
  let pairs : List (Fin m × ℕ) := segs.flatten
  let vOf (pr : Fin m × ℕ) : V := ((p pr.1).getVert pr.2).1
  let N := pairs.length
  let w : Fin N → V := fun idx ↦ vOf (pairs[idx.val]'idx.isLt)
  -- Helper: properties of entries in `pairs`
  have hvOf_eq : ∀ {i₁ i₂ : Fin m} (_ : i₁ = i₂) (k : ℕ),
      ((p i₁).getVert k).1 = ((p i₂).getVert k).1 := by
    rintro i _ rfl _; rfl
  have hpairs_bound :
      ∀ t : Fin N, (pairs[t.val]'t.isLt).2 ≤ (p (pairs[t.val]'t.isLt).1).length := by
    intro t
    have hmem : pairs[t.val]'t.isLt ∈ segs.flatten := List.getElem_mem t.isLt
    rw [List.mem_flatten] at hmem
    obtain ⟨l, hl, hxl⟩ := hmem
    simp only [segs, List.mem_map, List.mem_finRange, true_and] at hl
    obtain ⟨i, rfl⟩ := hl
    simp only [List.mem_map, List.mem_range] at hxl
    obtain ⟨k, hk, hpr⟩ := hxl
    rw [← hpr]
    dsimp only
    omega
  have hpairs_nodup : pairs.Nodup := by
    rw [List.nodup_flatten]
    refine ⟨?_, ?_⟩
    · intro l hl
      simp only [segs, List.mem_map, List.mem_finRange, true_and] at hl
      obtain ⟨i, rfl⟩ := hl
      exact List.nodup_range.map (fun a b h ↦ by simpa using h)
    · rw [List.pairwise_map]
      refine List.Pairwise.imp ?_ (List.nodup_finRange m)
      intro i j hij
      rw [List.disjoint_iff_ne]
      intro x hx y hy hxy
      simp only [List.mem_map, List.mem_range] at hx hy
      obtain ⟨k₁, _, rfl⟩ := hx
      obtain ⟨k₂, _, rfl⟩ := hy
      exact hij (congrArg Prod.fst hxy)
  have hw_inj : Function.Injective w := by
    intro t₁ t₂ h
    have h1 := hpairs_bound t₁
    have h2 := hpairs_bound t₂
    have hmem1 : vOf (pairs[t₁.val]'t₁.isLt) ∈ C (pairs[t₁.val]'t₁.isLt).1 :=
      ((p (pairs[t₁.val]'t₁.isLt).1).getVert (pairs[t₁.val]'t₁.isLt).2).2
    have hmem2 : vOf (pairs[t₂.val]'t₂.isLt) ∈ C (pairs[t₂.val]'t₂.isLt).1 :=
      ((p (pairs[t₂.val]'t₂.isLt).1).getVert (pairs[t₂.val]'t₂.isLt).2).2
    have hi_eq : (pairs[t₁.val]'t₁.isLt).1 = (pairs[t₂.val]'t₂.isLt).1 := by
      by_contra hne
      exact hC_disj _ _ hne _ hmem1 _ hmem2 h
    have hk_eq : (pairs[t₁.val]'t₁.isLt).2 = (pairs[t₂.val]'t₂.isLt).2 := by
      have h' : ((p (pairs[t₁.val]'t₁.isLt).1).getVert (pairs[t₁.val]'t₁.isLt).2).1 =
          ((p (pairs[t₁.val]'t₁.isLt).1).getVert (pairs[t₂.val]'t₂.isLt).2).1 :=
        h.trans (hvOf_eq hi_eq.symm _)
      exact (hp_path (pairs[t₁.val]'t₁.isLt).1).getVert_injOn
        (by simp only [Set.mem_ofPred_eq]; exact h1)
        (by simp only [Set.mem_ofPred_eq]; rw [hi_eq]; exact h2) (Subtype.ext h')
    have hpr_eq : pairs[t₁.val]'t₁.isLt = pairs[t₂.val]'t₂.isLt := Prod.ext hi_eq hk_eq
    exact (List.nodup_iff_injective_getElem.mp hpairs_nodup) hpr_eq
  -- Characterize consecutive pairs `(t, t + 1)` in `pairs`!
  have hN_eq : N = m + Lmin := by
    change pairs.length = m + Lmin
    rw [List.length_flatten]
    have hmap : segs.map List.length = (List.finRange m).map fun i ↦ (p i).length + 1 := by
      simp [segs]
    rw [hmap]
    have hsum_eq : ((List.finRange m).map fun i ↦ (p i).length + 1).sum =
        ∑ i : Fin m, ((p i).length + 1) := by
      rw [← Fin.sum_univ_def]
    rw [hsum_eq, Finset.sum_add_distrib, hp_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    dsimp only [Lmin]
    omega
  have hN4 : 4 ≤ N := by omega
  have hstep_rel : ∀ t : Fin N,
      let pr₁ := pairs[t.val]'t.isLt
      let pr₂ := pairs[(t + ⟨1, by omega⟩).val]'(t + ⟨1, by omega⟩).isLt
      (pr₂.1 = pr₁.1 ∧ pr₂.2 = pr₁.2 + 1) ∨
      (pr₁.2 = (p pr₁.1).length ∧ pr₂.1 = pr₁.1 + 1 ∧ pr₂.2 = 0) := by
    have htake_finRange : ∀ (r : ℕ) (hr : r < m),
        (List.finRange m).take (r + 1) = (List.finRange m).take r ++ [⟨r, hr⟩] := by
      intro r hr
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), List.getElem_finRange]
      simp
    have hconsec : ∀ idx : ℕ, (h1 : idx < pairs.length) → (h2 : idx + 1 < pairs.length) →
        let pr₁ := pairs[idx]'h1
        let pr₂ := pairs[idx + 1]'h2
        (pr₂.1 = pr₁.1 ∧ pr₂.2 = pr₁.2 + 1) ∨
        (pr₁.2 = (p pr₁.1).length ∧ pr₂.1 = pr₁.1 + 1 ∧ pr₂.2 = 0) := by
      have hchain : pairs.IsChain (fun pr₁ pr₂ ↦
          (pr₂.1 = pr₁.1 ∧ pr₂.2 = pr₁.2 + 1) ∨
          (pr₁.2 = (p pr₁.1).length ∧ pr₂.1 = pr₁.1 + 1 ∧ pr₂.2 = 0)) := by
        let R (pr₁ pr₂ : Fin m × ℕ) : Prop :=
          (pr₂.1 = pr₁.1 ∧ pr₂.2 = pr₁.2 + 1) ∨
          (pr₁.2 = (p pr₁.1).length ∧ pr₂.1 = pr₁.1 + 1 ∧ pr₂.2 = 0)
        have hseg_chain : ∀ (i : Fin m) (d : ℕ),
            ((List.range (d + 1)).map fun k ↦ (i, k)).IsChain R := by
          intro i d
          induction d with
          | zero => simp
          | succ d ih =>
            rw [List.range_succ, List.map_append, List.map_singleton]
            refine List.IsChain.append ih (List.isChain_singleton _) ?_
            intro x hx y hy
            rw [List.getLast?_eq_some_getLast (by simp)] at hx
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx hy
            subst hy
            have hx_eq : x = (i, d) := by
              rw [← hx, List.getLast_eq_getElem]
              simp [List.getElem_map, List.getElem_range]
            rw [hx_eq]
            exact Or.inl ⟨rfl, rfl⟩
        have hpref : ∀ (r : ℕ) (hr : r ≤ m),
            (((List.finRange m).take r).map fun i ↦
              (List.range ((p i).length + 1)).map fun k ↦ (i, k)).flatten.IsChain R := by
          intro r
          induction r with
          | zero => intro _; simp
          | succ r ih =>
            intro hr
            let ir : Fin m := ⟨r, hr⟩
            rw [htake_finRange r hr, List.map_append, List.flatten_append, List.map_singleton,
              List.flatten_singleton]
            refine List.IsChain.append (ih (by omega)) (hseg_chain ir _) ?_
            intro x hx y hy
            have hy_eq : y = (ir, 0) := by
              have hne : ((List.range ((p ir).length + 1)).map fun k ↦ (ir, k)) ≠ [] := by simp
              rw [List.head?_eq_some_head hne] at hy
              simp only [Option.mem_def, Option.some.injEq] at hy
              rw [← hy, List.head_eq_getElem_zero]
              simp
            subst hy_eq
            cases r with
            | zero => simp at hx
            | succ r' =>
              let ir' : Fin m := ⟨r', by omega⟩
              rw [htake_finRange r' (by omega), List.map_append, List.flatten_append,
                List.map_singleton, List.flatten_singleton] at hx
              have hlast_ne :
                  ((List.range ((p ir').length + 1)).map fun k ↦ (ir', k)) ≠ [] := by simp
              rw [List.getLast?_append_of_ne_nil _ hlast_ne,
                List.getLast?_eq_some_getLast hlast_ne, Option.mem_def, Option.some.injEq] at hx
              have hx_eq : x = (ir', (p ir').length) := by
                rw [← hx, List.getLast_eq_getElem]
                simp [List.getElem_map, List.getElem_range]
              rw [hx_eq]
              refine Or.inr ⟨rfl, ?_, rfl⟩
              apply Fin.ext
              simp [ir, ir', Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m),
                Nat.mod_eq_of_lt hr]
        have hfull := hpref m le_rfl
        rw [List.take_of_length_le (by simp)] at hfull
        exact hfull
      intro idx h1 h2
      exact (List.isChain_iff_getElem.mp hchain) idx h2
    intro t
    by_cases hlt : t.val + 1 < N
    · have hval : (t + ⟨1, by omega⟩).val = t.val + 1 := by
        simp [Fin.val_add, Nat.mod_eq_of_lt hlt]
      simpa [hval] using hconsec t.val t.isLt hlt
    · -- Wrap-around case: `t.val = N - 1`, `t + 1 = 0`!
      have ht_last : t.val = N - 1 := by omega
      have hval : (t + ⟨1, by omega⟩).val = 0 := by
        simp [Fin.val_add, ht_last, show N - 1 + 1 = N by omega]
      let i0 : Fin m := ⟨0, by omega⟩
      let ilast : Fin m := ⟨m - 1, by omega⟩
      have h0 : pairs[0]'(by omega) = (i0, 0) := by
        have hfr : ∃ tl, List.finRange m = i0 :: tl := by
          cases hfr : List.finRange m with
          | nil => have := congrArg List.length hfr; simp at this; omega
          | cons hd tl =>
            have hhd : hd = i0 := by
              have hget := congrArg (fun l ↦ l[0]?) hfr
              rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_finRange] at hget
              exact Option.some.inj hget.symm
            exact ⟨tl, by rw [hhd]⟩
        obtain ⟨tl, htl⟩ := hfr
        have hseg0 : ((List.range ((p i0).length + 1)).map fun k ↦ (i0, k)) =
            (i0, 0) :: ((List.range (p i0).length).map fun k ↦ (i0, k + 1)) := by
          rw [List.range_succ_eq_map, List.map_cons, List.map_map]
          rfl
        have hp_cons : pairs = (i0, 0) ::
            (((List.range (p i0).length).map fun k ↦ (i0, k + 1)) ++
              (tl.map fun i ↦ (List.range ((p i).length + 1)).map fun k ↦ (i, k)).flatten) := by
          simp only [pairs, segs, htl, List.map_cons, List.flatten_cons, hseg0, List.cons_append]
        have h0_opt : pairs[0]? = some (i0, 0) := by rw [hp_cons]; rfl
        rw [List.getElem?_eq_getElem (by omega)] at h0_opt
        exact Option.some.inj h0_opt
      have hlast : pairs[N - 1]'(by omega) = (ilast, (p ilast).length) := by
        have hsplit : List.finRange m = (List.finRange m).take (m - 1) ++ [ilast] := by
          have := htake_finRange (m - 1) (by omega)
          rw [show m - 1 + 1 = m by omega, List.take_of_length_le (by simp)] at this
          exact this
        have hne_pairs : pairs ≠ [] := by
          intro h; have := congrArg List.length h; change N = 0 at this; omega
        have hlast_eq : pairs[N - 1]'(by omega) = pairs.getLast hne_pairs := by
          rw [List.getLast_eq_getElem]
        rw [hlast_eq]
        have hseg_ne : ((List.range ((p ilast).length + 1)).map fun k ↦ (ilast, k)) ≠ [] := by simp
        have hgl : pairs.getLast? = some (ilast, (p ilast).length) := by
          have hpairs_eq : pairs =
              ((List.finRange m).take (m - 1) |>.map
                fun i ↦ (List.range ((p i).length + 1)).map fun k ↦ (i, k)).flatten ++
              ((List.range ((p ilast).length + 1)).map fun k ↦ (ilast, k)) := by
            dsimp only [pairs, segs]
            conv_lhs => rw [hsplit]
            rw [List.map_append, List.flatten_append, List.map_singleton, List.flatten_singleton]
          rw [hpairs_eq, List.getLast?_append_of_ne_nil _ hseg_ne,
            List.getLast?_eq_some_getLast hseg_ne, List.getLast_eq_getElem]
          simp [List.getElem_map, List.getElem_range]
        rw [List.getLast?_eq_some_getLast hne_pairs] at hgl
        exact Option.some.inj hgl
      dsimp only
      have ht_eq : pairs[t.val]'t.isLt = (ilast, (p ilast).length) := by
        simpa [ht_last] using hlast
      have ht1_eq : pairs[(t + ⟨1, by omega⟩).val]'(t + ⟨1, by omega⟩).isLt = (i0, 0) := by
        simpa [hval] using h0
      rw [ht_eq, ht1_eq]
      refine Or.inr ⟨rfl, ?_, rfl⟩
      apply Fin.ext
      simp [i0, ilast, Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m),
        show m - 1 + 1 = m by omega]
  -- Apply `not_isChordal_of_cycle_seq` to `w : Fin N → V`!
  refine not_isChordal_of_cycle_seq hN4 w hw_inj ?_ ?_ hG
  · intro t
    rcases hstep_rel t with ⟨hi, hk⟩ | ⟨hend, hi, h0⟩
    · dsimp only [w, vOf]
      have hk₂ : (pairs[(t + ⟨1, by omega⟩).val]'(t + ⟨1, by omega⟩).isLt).2 ≤
          (p (pairs[(t + ⟨1, by omega⟩).val]'(t + ⟨1, by omega⟩).isLt).1).length :=
        hpairs_bound (t + ⟨1, by omega⟩)
      rw [hi, hk]
      have hstep : (G.induce (C (pairs[t.val]'t.isLt).1)).Adj
          ((p (pairs[t.val]'t.isLt).1).getVert (pairs[t.val]'t.isLt).2)
          ((p (pairs[t.val]'t.isLt).1).getVert ((pairs[t.val]'t.isLt).2 + 1)) :=
        Walk.adj_getVert_succ (p (pairs[t.val]'t.isLt).1) (by rw [hi, hk] at hk₂; omega)
      exact hstep
    · dsimp only [w, vOf]
      rw [hend, hi, h0, Walk.getVert_length, Walk.getVert_zero]
      have hsub : ((pairs[t.val]'t.isLt).1 + 1) - 1 = (pairs[t.val]'t.isLt).1 :=
        add_sub_cancel_right _ 1
      simpa [hsub] using hadj (pairs[t.val]'t.isLt).1
  · intro t₁ t₂ hne hne1 hne2 hadj12
    have hbd₁ : (pairs[t₁.val]'t₁.isLt).2 ≤ (p (pairs[t₁.val]'t₁.isLt).1).length := hpairs_bound t₁
    have hbd₂ : (pairs[t₂.val]'t₂.isLt).2 ≤ (p (pairs[t₂.val]'t₂.isLt).1).length := hpairs_bound t₂
    have hnot_consec_same : (pairs[t₁.val]'t₁.isLt).1 = (pairs[t₂.val]'t₂.isLt).1 →
        (pairs[t₁.val]'t₁.isLt).2 + 2 ≤ (pairs[t₂.val]'t₂.isLt).2 ∨
        (pairs[t₂.val]'t₂.isLt).2 + 2 ≤ (pairs[t₁.val]'t₁.isLt).2 := by
      intro hi_eq
      have hne_k : (pairs[t₁.val]'t₁.isLt).2 ≠ (pairs[t₂.val]'t₂.isLt).2 := fun hk ↦
        hne ((List.nodup_iff_injective_getElem.mp hpairs_nodup)
          (Prod.ext hi_eq.symm hk.symm))
      have hne_k1 : (pairs[t₂.val]'t₂.isLt).2 ≠ (pairs[t₁.val]'t₁.isLt).2 + 1 := by
        intro hk
        have hstep := hstep_rel t₁
        have hlt : (pairs[t₁.val]'t₁.isLt).2 < (p (pairs[t₁.val]'t₁.isLt).1).length := by
          rw [← hi_eq] at hbd₂; omega
        rcases hstep with ⟨hs1, hs2⟩ | ⟨hend, _, _⟩
        · have heq_pr : pairs[(t₁ + ⟨1, by omega⟩).val]'(t₁ + ⟨1, by omega⟩).isLt =
              pairs[t₂.val]'t₂.isLt :=
            Prod.ext (hs1.trans hi_eq) (hs2.trans hk.symm)
          exact hne1 ((List.nodup_iff_injective_getElem.mp hpairs_nodup) heq_pr.symm)
        · omega
      have hne_k2 : (pairs[t₁.val]'t₁.isLt).2 ≠ (pairs[t₂.val]'t₂.isLt).2 + 1 := by
        intro hk
        have hstep := hstep_rel t₂
        have hlt : (pairs[t₂.val]'t₂.isLt).2 < (p (pairs[t₂.val]'t₂.isLt).1).length := by
          rw [hi_eq] at hbd₁; omega
        rcases hstep with ⟨hs1, hs2⟩ | ⟨hend, _, _⟩
        · have heq_pr : pairs[(t₂ + ⟨1, by omega⟩).val]'(t₂ + ⟨1, by omega⟩).isLt =
              pairs[t₁.val]'t₁.isLt :=
            Prod.ext (hs1.trans hi_eq.symm) (hs2.trans hk.symm)
          exact hne2 ((List.nodup_iff_injective_getElem.mp hpairs_nodup) heq_pr.symm)
        · omega
      omega
    by_cases hi_eq : (pairs[t₁.val]'t₁.isLt).1 = (pairs[t₂.val]'t₂.isLt).1
    · rcases hnot_consec_same hi_eq with h12 | h21
      · refine hp_chordless (pairs[t₁.val]'t₁.isLt).1 _ _ h12 (by rw [hi_eq]; exact hbd₂) ?_
        rw [hvOf_eq hi_eq (pairs[t₂.val]'t₂.isLt).2]; exact hadj12
      · refine hp_chordless (pairs[t₁.val]'t₁.isLt).1 _ _ h21 hbd₁ ?_
        rw [hvOf_eq hi_eq (pairs[t₂.val]'t₂.isLt).2]; exact hadj12.symm
    · by_cases hcycadj : (cycleGraph m).Adj (pairs[t₁.val]'t₁.isLt).1 (pairs[t₂.val]'t₂.isLt).1
      · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hcycadj with h12 | h21
        · have hstrict : (pairs[t₁.val]'t₁.isLt).2 < (p (pairs[t₁.val]'t₁.isLt).1).length ∨
              0 < (pairs[t₂.val]'t₂.isLt).2 := by
            by_contra hno
            push Not at hno
            have hk1 : (pairs[t₁.val]'t₁.isLt).2 = (p (pairs[t₁.val]'t₁.isLt).1).length := by omega
            have hk2 : (pairs[t₂.val]'t₂.isLt).2 = 0 := by omega
            have hstep := hstep_rel t₁
            rcases hstep with ⟨hs1, hs2⟩ | ⟨_, hs1, hs2⟩
            · have hbd' := hpairs_bound (t₁ + ⟨1, by omega⟩)
              rw [hs1, hs2, hk1] at hbd'; omega
            · have heq_pr : pairs[(t₁ + ⟨1, by omega⟩).val]'(t₁ + ⟨1, by omega⟩).isLt =
                  pairs[t₂.val]'t₂.isLt :=
                Prod.ext (hs1.trans h12.symm) (hs2.trans hk2.symm)
              exact hne1 ((List.nodup_iff_injective_getElem.mp hpairs_nodup) heq_pr.symm)
          refine hp_cross_no_chord _ _ _ hbd₁ (h12 ▸ hbd₂) hstrict ?_
          rw [← hvOf_eq h12]; exact hadj12
        · have hstrict : (pairs[t₂.val]'t₂.isLt).2 < (p (pairs[t₂.val]'t₂.isLt).1).length ∨
              0 < (pairs[t₁.val]'t₁.isLt).2 := by
            by_contra hno
            push Not at hno
            have hk2 : (pairs[t₂.val]'t₂.isLt).2 = (p (pairs[t₂.val]'t₂.isLt).1).length := by omega
            have hk1 : (pairs[t₁.val]'t₁.isLt).2 = 0 := by omega
            have hstep := hstep_rel t₂
            rcases hstep with ⟨hs1, hs2⟩ | ⟨_, hs1, hs2⟩
            · have hbd' := hpairs_bound (t₂ + ⟨1, by omega⟩)
              rw [hs1, hs2, hk2] at hbd'; omega
            · have heq_pr : pairs[(t₂ + ⟨1, by omega⟩).val]'(t₂ + ⟨1, by omega⟩).isLt =
                  pairs[t₁.val]'t₁.isLt :=
                Prod.ext (hs1.trans h21.symm) (hs2.trans hk1.symm)
              exact hne2 ((List.nodup_iff_injective_getElem.mp hpairs_nodup) heq_pr.symm)
          refine hp_cross_no_chord _ _ _ hbd₂ (h21 ▸ hbd₁) hstrict ?_
          rw [← hvOf_eq h21]; exact hadj12.symm
      · exact hC_no_edge _ _ hcycadj hi_eq
          (w t₁) ((p (pairs[t₁.val]'t₁.isLt).1).getVert (pairs[t₁.val]'t₁.isLt).2).2
          (w t₂) ((p (pairs[t₂.val]'t₂.isLt).1).getVert (pairs[t₂.val]'t₂.isLt).2).2 hadj12


end Papers.arxiv_2512_08554
