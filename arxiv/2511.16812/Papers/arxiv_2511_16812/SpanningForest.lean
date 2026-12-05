module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven van den Broek, Marc van Kreveld,
   Wouter Meulemans, Arjen Simons, "Minimizing Vertical Length in Linked Bar Charts",
   arXiv:2511.16812, https://arxiv.org/abs/2511.16812. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2511_16812.LinkTypes
public import Papers.arxiv_2511_16812.NoDL
public import Papers.arxiv_2511_16812.RootedForest

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Maximal Spanning Forest Extension for Theorem 2

Constructs a maximal acyclic spanning forest `F` of `G.dependentGraph` extending the acyclic NADL
subgraph `G.nadlGraph` by greedily adding ADLs that connect distinct connected components, in
`O(n + n m)` time in `TimeM ℕ`:

- `addSingleEdge`, `isAcyclic_addSingleEdge`, `reachable_addSingleEdge_iff`: adding an edge between
  distinct connected components preserves acyclicity and merges exactly those two components.
- `LinkedBarChart.spanningForest`, `LinkedBarChart.extendNadlToForest`: explicit `O(n + n m)`
  greedy spanning-forest builder.
- `LinkedBarChart.extendNadlToForest_time_le`, `LinkedBarChart.extendNadlToForest_spec`: running
  time and full correctness guarantees (`G.nadlGraph ≤ F ≤ G.dependentGraph`, `F.IsAcyclic`,
  same connected components as `G.dependentGraph`, and `O(m)` adjacency list size).
-/

public section

open Cslib.Algorithms.Lean
open SimpleGraph

namespace Papers.arxiv_2511_16812

/-! ### 1. Acyclic Edge Addition -/

/-- Graph obtained from `H` by adding a single undirected edge `{u, v}` (`u ≠ v`). -/
def addSingleEdge {V : Type*} (H : SimpleGraph V) (u v : V) (huv : u ≠ v) : SimpleGraph V where
  Adj a b := H.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)
  symm := ⟨fun _ _ h => h.elim (fun h1 => Or.inl h1.symm)
    (fun h2 => Or.inr (h2.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩)
      (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)))⟩
  loopless := ⟨fun _ h => h.elim (fun h1 => H.ne_of_adj h1 rfl)
    (fun h2 => h2.elim (fun ⟨h1, h2⟩ => huv (h1.symm.trans h2))
      (fun ⟨h1, h2⟩ => huv (h2.symm.trans h1)))⟩

private def walkLiftAddSingleEdge {V : Type*} {H : SimpleGraph V} {u v : V} {huv : u ≠ v}
    {a b : V} (p : (addSingleEdge H u v huv).Walk a b) (hno : s(u, v) ∉ p.edges) :
    H.Walk a b :=
  match p with
  | .nil => .nil
  | .cons (u := x) (v := y) hxy rest =>
    have hne : s(x, y) ≠ s(u, v) := fun heq => by
      apply hno
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
      exact Or.inl heq.symm
    have hxyH : H.Adj x y := by
      rcases hxy with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h
      · exact (hne rfl).elim
      · exact (hne Sym2.eq_swap).elim
    have hno' : s(u, v) ∉ rest.edges := fun hm =>
      hno (by rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_of_mem _ hm)
    .cons hxyH (walkLiftAddSingleEdge rest hno')

private lemma map_walkLiftAddSingleEdge {V : Type*} {H : SimpleGraph V} {u v : V} {huv : u ≠ v}
    {a b : V} (p : (addSingleEdge H u v huv).Walk a b) (hno : s(u, v) ∉ p.edges) :
    (walkLiftAddSingleEdge p hno).map
      (SimpleGraph.Hom.ofLE (show H ≤ addSingleEdge H u v huv from fun _ _ h => Or.inl h)) = p := by
  induction p with
  | nil => rfl
  | @cons x y z hxy rest ih =>
    simp only [walkLiftAddSingleEdge, SimpleGraph.Walk.map_cons]
    congr 1
    exact ih _

private lemma split_walk_nodup_at_edge {V : Type*} {G' : SimpleGraph V} {u v : V} :
    ∀ {a b : V} (p : G'.Walk a b), p.edges.Nodup → s(u, v) ∈ p.edges →
      (∃ (p₁ : G'.Walk a u) (p₂ : G'.Walk v b),
        s(u, v) ∉ p₁.edges ∧ s(u, v) ∉ p₂.edges) ∨
      (∃ (p₁ : G'.Walk a v) (p₂ : G'.Walk u b),
        s(u, v) ∉ p₁.edges ∧ s(u, v) ∉ p₂.edges) := by
  intro a b p hnd hmem
  induction p with
  | nil => simp at hmem
  | @cons x y z hxy rest ih =>
    rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
    rcases hmem with heq | hmem'
    · have hpair := Sym2.eq_iff.1 heq.symm
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨.nil, rest, by simp, hnd.1⟩
      · exact Or.inr ⟨.nil, rest, by simp, by rw [Sym2.eq_swap]; exact hnd.1⟩
    · have hne : s(x, y) ≠ s(u, v) := fun heq => hnd.1 (heq ▸ hmem')
      rcases ih hnd.2 hmem' with ⟨p₁, p₂, h1, h2⟩ | ⟨p₁, p₂, h1, h2⟩
      · refine Or.inl ⟨.cons hxy p₁, p₂, ?_, h2⟩
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
        rintro (h | h)
        · exact hne h.symm
        · exact h1 h
      · refine Or.inr ⟨.cons hxy p₁, p₂, ?_, h2⟩
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
        rintro (h | h)
        · exact hne h.symm
        · exact h1 h

/-- Adding an edge `{u, v}` between two vertices in distinct connected components of an acyclic
graph preserves acyclicity. -/
lemma isAcyclic_addSingleEdge {V : Type*} {H : SimpleGraph V} (hacyc : H.IsAcyclic)
    {u v : V} (huv : u ≠ v) (hnr : ¬ H.Reachable u v) :
    (addSingleEdge H u v huv).IsAcyclic := by
  intro x p hp
  by_cases hmem : s(u, v) ∈ p.edges
  · rcases split_walk_nodup_at_edge p hp.edges_nodup hmem with
        ⟨p₁, p₂, h1, h2⟩ | ⟨p₁, p₂, h1, h2⟩
    · let q : (addSingleEdge H u v huv).Walk v u := p₂.append p₁
      have hq_no : s(u, v) ∉ q.edges := by
        change s(u, v) ∉ (p₂.append p₁).edges
        rw [SimpleGraph.Walk.edges_append, List.mem_append]
        rintro (h | h) <;> [exact h2 h; exact h1 h]
      exact hnr ⟨(walkLiftAddSingleEdge q hq_no).reverse⟩
    · let q : (addSingleEdge H u v huv).Walk u v := p₂.append p₁
      have hq_no : s(u, v) ∉ q.edges := by
        change s(u, v) ∉ (p₂.append p₁).edges
        rw [SimpleGraph.Walk.edges_append, List.mem_append]
        rintro (h | h) <;> [exact h2 h; exact h1 h]
      exact hnr ⟨walkLiftAddSingleEdge q hq_no⟩
  · let pH : H.Walk x x := walkLiftAddSingleEdge p hmem
    have hmap := map_walkLiftAddSingleEdge p hmem
    have hne_nil : pH ≠ .nil := fun h => by
      change walkLiftAddSingleEdge p hmem = .nil at h
      rw [h] at hmap
      exact hp.ne_nil hmap.symm
    have hsupp : pH.support = p.support := by
      have h1 := congrArg SimpleGraph.Walk.support hmap
      rw [SimpleGraph.Walk.support_map] at h1
      simpa using h1
    have hedges : pH.edges = p.edges := by
      have h1 := congrArg SimpleGraph.Walk.edges hmap
      rw [SimpleGraph.Walk.edges_map] at h1
      simpa [Sym2.map_id] using h1
    have hpH : pH.IsCycle := by
      refine ⟨⟨⟨by rw [hedges]; exact hp.edges_nodup⟩, hne_nil⟩, ?_⟩
      have htail : pH.support.tail = p.support.tail := congrArg List.tail hsupp
      rw [htail]
      exact hp.support_nodup
    exact hacyc pH hpH

/-- Reachability characterization after adding a single edge `{u, v}`. -/
lemma reachable_addSingleEdge_iff {V : Type*} {H : SimpleGraph V} {u v : V} (huv : u ≠ v)
    (a b : V) :
    (addSingleEdge H u v huv).Reachable a b ↔
      H.Reachable a b ∨ (H.Reachable a u ∧ H.Reachable v b) ∨
        (H.Reachable a v ∧ H.Reachable u b) := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact Or.inl SimpleGraph.Reachable.rfl
    | @cons x y z hxy _ ih =>
      have hstep : H.Reachable x y ∨ (H.Reachable x u ∧ H.Reachable v y) ∨
          (H.Reachable x v ∧ H.Reachable u y) := by
        rcases hxy with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl h.reachable
        · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.rfl, SimpleGraph.Reachable.rfl⟩)
        · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.rfl, SimpleGraph.Reachable.rfl⟩)
      rcases hstep with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases ih with h3 | ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Or.inl (h1.trans h3)
      · exact Or.inr (Or.inl ⟨h1.trans h3, h4⟩)
      · exact Or.inr (Or.inr ⟨h1.trans h3, h4⟩)
      · exact Or.inr (Or.inl ⟨h1, h2.trans h3⟩)
      · exact Or.inr (Or.inl ⟨h1, h4⟩)
      · exact Or.inl (h1.trans h4)
      · exact Or.inr (Or.inr ⟨h1, h2.trans h3⟩)
      · exact Or.inl (h1.trans h4)
      · exact Or.inr (Or.inr ⟨h1, h4⟩)
  · have hle : H ≤ addSingleEdge H u v huv := fun _ _ h => Or.inl h
    have huv_adj : (addSingleEdge H u v huv).Adj u v := Or.inr (Or.inl ⟨rfl, rfl⟩)
    have huv_r : (addSingleEdge H u v huv).Reachable u v := huv_adj.reachable
    rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact h.mono hle
    · exact (h1.mono hle).trans (huv_r.trans (h2.mono hle))
    · exact (h1.mono hle).trans (huv_r.symm.trans (h2.mono hle))

/-! ### 2. Spanning Forest Extension `extendNadlToForest` in `O(n + n m)` Time -/

namespace LinkedBarChart

variable {n : ℕ} (G : LinkedBarChart n)

/-- The spanning forest determined by `G.nadlGraph` together with the selected ADL flags
`addedAdl : Fin n → Bool` (where `addedAdl i = true` includes edge `{i, i + 1}`). -/
def spanningForest [DecidableRel G.graph.Adj] (addedAdl : Fin n → Bool) : SimpleGraph (Fin n) where
  Adj u v :=
    G.nadlGraph.Adj u v ∨
    (u.val + 1 = v.val ∧ addedAdl u = true) ∨
    (v.val + 1 = u.val ∧ addedAdl v = true)
  symm := ⟨fun _ _ h => h.elim (fun h1 => Or.inl h1.symm)
    (fun h2 => Or.inr (h2.elim Or.inr Or.inl))⟩
  loopless := ⟨fun _ h => h.elim (fun h1 => G.nadlGraph.ne_of_adj h1 rfl)
    (fun h2 => h2.elim (fun ⟨h1, _⟩ => by omega) (fun ⟨h1, _⟩ => by omega))⟩

/-- Adjacency characterization of `spanningForest`. -/
lemma spanningForest_adj_iff [DecidableRel G.graph.Adj] (addedAdl : Fin n → Bool) (u v : Fin n) :
    (G.spanningForest addedAdl).Adj u v ↔
      G.nadlGraph.Adj u v ∨
      (u.val + 1 = v.val ∧ addedAdl u = true) ∨
      (v.val + 1 = u.val ∧ addedAdl v = true) :=
  Iff.rfl

private def filterNadlAndAdl [DecidableRel G.graph.Adj] (aug : AugmentedChart G) (u : Fin n) :
    List (Fin n) → TimeM ℕ (List (Fin n) × Bool)
  | [] => pure ([], false)
  | w :: rest => do
    let (tl, hasA) ← filterNadlAndAdl aug u rest
    let b ← (if u < w then G.lookupLinkType aug u w else G.lookupLinkType aug w u)
    if !b then
      if u.val + 1 = w.val then
        pure (tl, true)
      else if w.val + 1 = u.val then
        pure (tl, hasA)
      else
        pure (w :: tl, hasA)
    else
      pure (tl, hasA)

private lemma filterNadlAndAdl_time [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (u : Fin n) (l : List (Fin n)) :
    (filterNadlAndAdl G aug u l).time = l.length := by
  induction l with
  | nil => simp [filterNadlAndAdl]
  | cons w rest ih =>
    have hlt1 :
        (if u < w then G.lookupLinkType aug u w else G.lookupLinkType aug w u).time = 1 := by
      split_ifs <;> exact G.lookupLinkType_time aug _ _
    simp only [filterNadlAndAdl, TimeM.time_bind, ih, List.length_cons, hlt1]
    split_ifs <;> simp

private lemma filterNadlAndAdl_length_le [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (u : Fin n) (l : List (Fin n)) :
    ((filterNadlAndAdl G aug u l).ret.1).length ≤ l.length := by
  induction l with
  | nil => simp [filterNadlAndAdl]
  | cons w rest ih =>
    simp only [filterNadlAndAdl, TimeM.ret_bind, List.length_cons]
    split_ifs <;> simp <;> omega

private lemma filterNadlAndAdl_spec [DecidableRel G.graph.Adj] {aug : AugmentedChart G}
    (hc : aug.Correct) (u : Fin n) (l : List (Fin n))
    (hl : ∀ w ∈ l, G.graph.Adj u w) :
    (∀ w, w ∈ (filterNadlAndAdl G aug u l).ret.1 ↔ w ∈ l ∧ G.nadlGraph.Adj u w) ∧
    ((filterNadlAndAdl G aug u l).ret.2 = true ↔
      ∃ hi : u.val + 1 < n, ⟨u.val + 1, hi⟩ ∈ l ∧ G.adlGraph.Adj u ⟨u.val + 1, hi⟩) := by
  have hlk := (G.lookup_correct_and_const_time hc).1
  induction l with
  | nil => simp [filterNadlAndAdl]
  | cons x rest ih =>
    have hx_adj : G.graph.Adj u x := hl x List.mem_cons_self
    have hrest : ∀ z ∈ rest, G.graph.Adj u z := fun z hz => hl z (List.mem_cons_of_mem _ hz)
    have ⟨ih1, ih2⟩ := ih hrest
    set b := (if u < x then G.lookupLinkType aug u x else G.lookupLinkType aug x u).ret
    have hdep_x : (!b) = true ↔ G.dependentGraph.Adj u x := by
      rcases lt_trichotomy u x with hlt | heq | hgt
      · have hb_eq : b = (G.lookupLinkType aug u x).ret := by simp only [b, ite_eq_left hlt]
        rw [hb_eq, G.dependentGraph_adj_iff_not_indep hlt]
        have hbi := (hlk u x hlt hx_adj).1
        constructor
        · intro h
          refine ⟨hx_adj, fun hind => ?_⟩
          have ht := hbi.2 hind; rw [ht] at h; simp at h
        · rintro ⟨_, hnd⟩
          cases hb : (G.lookupLinkType aug u x).ret with
          | false => rfl
          | true => exact (hnd (hbi.1 hb)).elim
      · exact (G.graph.ne_of_adj hx_adj heq).elim
      · have hnot : ¬ u < x := lt_asymm hgt
        have hb_eq : b = (G.lookupLinkType aug x u).ret := by simp only [b, ite_eq_right hnot]
        rw [hb_eq, G.dependentGraph.adj_comm, G.dependentGraph_adj_iff_not_indep hgt]
        have hbi := (hlk x u hgt hx_adj.symm).1
        constructor
        · intro h
          refine ⟨hx_adj.symm, fun hind => ?_⟩
          have ht := hbi.2 hind; rw [ht] at h; simp at h
        · rintro ⟨_, hnd⟩
          cases hb : (G.lookupLinkType aug x u).ret with
          | false => rfl
          | true => exact (hnd (hbi.1 hb)).elim
    simp only [filterNadlAndAdl, TimeM.ret_bind]
    by_cases hdx : (!b) = true
    · rw [ite_eq_left hdx]
      have hdep : G.dependentGraph.Adj u x := hdep_x.1 hdx
      by_cases hup : u.val + 1 = x.val
      · rw [ite_eq_left hup, TimeM.ret_pure]
        refine ⟨fun w => ?_, ?_⟩
        · rw [ih1 w, List.mem_cons]
          constructor
          · rintro ⟨hw, hn⟩; exact ⟨Or.inr hw, hn⟩
          · rintro ⟨rfl | hw, hn⟩
            · exact ((G.nadlGraph_adj_iff.1 hn).2 (Or.inl hup)).elim
            · exact ⟨hw, hn⟩
        · simp only [true_iff]
          have hi : u.val + 1 < n := by omega
          have hxeq : (⟨u.val + 1, hi⟩ : Fin n) = x := Fin.ext hup
          refine ⟨hi, hxeq ▸ List.mem_cons_self, G.adlGraph_adj_iff.2 ⟨hxeq ▸ hdep, Or.inl rfl⟩⟩
      · rw [ite_eq_right hup]
        by_cases hdn : x.val + 1 = u.val
        · rw [ite_eq_left hdn, TimeM.ret_pure]
          refine ⟨fun w => ?_, ?_⟩
          · rw [ih1 w, List.mem_cons]
            constructor
            · rintro ⟨hw, hn⟩; exact ⟨Or.inr hw, hn⟩
            · rintro ⟨rfl | hw, hn⟩
              · exact ((G.nadlGraph_adj_iff.1 hn).2 (Or.inr hdn)).elim
              · exact ⟨hw, hn⟩
          · rw [ih2]
            constructor
            · rintro ⟨hi, hm, ha⟩; exact ⟨hi, List.mem_cons_of_mem _ hm, ha⟩
            · rintro ⟨hi, hm, ha⟩
              rcases List.mem_cons.1 hm with heq | hm'
              · have := congrArg Fin.val heq; simp at this; omega
              · exact ⟨hi, hm', ha⟩
        · rw [ite_eq_right hdn, TimeM.ret_pure]
          have hnadl : G.nadlGraph.Adj u x :=
            G.nadlGraph_adj_iff.2 ⟨hdep, fun h => h.elim hup hdn⟩
          refine ⟨fun w => ?_, ?_⟩
          · rw [List.mem_cons, List.mem_cons]
            constructor
            · rintro (rfl | hw)
              · exact ⟨Or.inl rfl, hnadl⟩
              · have ⟨h1, h2⟩ := (ih1 w).1 hw; exact ⟨Or.inr h1, h2⟩
            · rintro ⟨rfl | hw, hn⟩
              · exact Or.inl rfl
              · exact Or.inr ((ih1 w).2 ⟨hw, hn⟩)
          · rw [ih2]
            constructor
            · rintro ⟨hi, hm, ha⟩; exact ⟨hi, List.mem_cons_of_mem _ hm, ha⟩
            · rintro ⟨hi, hm, ha⟩
              rcases List.mem_cons.1 hm with heq | hm'
              · have hval : u.val + 1 = x.val := by
                  have h := congrArg Fin.val heq
                  exact h
                exact (hup hval).elim
              · exact ⟨hi, hm', ha⟩
    · rw [ite_eq_right hdx, TimeM.ret_pure]
      have hndep : ¬ G.dependentGraph.Adj u x := fun h => hdx (hdep_x.2 h)
      refine ⟨fun w => ?_, ?_⟩
      · rw [ih1 w, List.mem_cons]
        constructor
        · rintro ⟨hw, hn⟩; exact ⟨Or.inr hw, hn⟩
        · rintro ⟨rfl | hw, hn⟩
          · exact (hndep (G.nadlGraph_adj_iff.1 hn).1).elim
          · exact ⟨hw, hn⟩
      · rw [ih2]
        constructor
        · rintro ⟨hi, hm, ha⟩; exact ⟨hi, List.mem_cons_of_mem _ hm, ha⟩
        · rintro ⟨hi, hm, ha⟩
          rcases List.mem_cons.1 hm with heq | hm'
          · have hxeq : (⟨u.val + 1, hi⟩ : Fin n) = x := heq
            rw [hxeq] at ha
            exact (hndep (G.adlGraph_adj_iff.1 ha).1).elim
          · exact ⟨hi, hm', ha⟩

private def buildNadlAndAdlLoop [DecidableRel G.graph.Adj] (aug : AugmentedChart G) :
    (k : ℕ) → k ≤ n → TimeM ℕ ((Fin n → List (Fin n)) × (Fin n → Bool))
  | 0, _ => pure (fun _ => [], fun _ => false)
  | k + 1, hk => do
    let (prevAdj, prevAdl) ← buildNadlAndAdlLoop aug k (Nat.le_of_succ_le hk)
    let u : Fin n := ⟨k, hk⟩
    TimeM.tick 1
    let (nbrs, hasA) ← filterNadlAndAdl G aug u (G.leftNeighbors u ++ G.rightNeighbors u)
    pure (fun x => if x = u then nbrs else prevAdj x,
      fun x => if x = u then hasA else prevAdl x)

private lemma buildNadlAndAdlLoop_time [DecidableRel G.graph.Adj] (aug : AugmentedChart G)
    (k : ℕ) (hk : k ≤ n) :
    (buildNadlAndAdlLoop G aug k hk).time =
      k + ∑ j : Fin k, G.graph.degree ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ := by
  induction k with
  | zero => simp [buildNadlAndAdlLoop]
  | succ k ih =>
    simp only [buildNadlAndAdlLoop, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
      ih (Nat.le_of_succ_le hk), filterNadlAndAdl_time, List.length_append,
      G.length_left_add_right, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    omega

private lemma buildNadlAndAdlLoop_spec [DecidableRel G.graph.Adj] {aug : AugmentedChart G}
    (hc : aug.Correct) (k : ℕ) (hk : k ≤ n) (u : Fin n) (hu : u.val < k) :
    (∀ w, w ∈ (buildNadlAndAdlLoop G aug k hk).ret.1 u ↔ G.nadlGraph.Adj u w) ∧
    ((buildNadlAndAdlLoop G aug k hk).ret.1 u).length ≤ G.graph.degree u ∧
    ((buildNadlAndAdlLoop G aug k hk).ret.2 u = true ↔
      ∃ hi : u.val + 1 < n, G.adlGraph.Adj u ⟨u.val + 1, hi⟩) := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [buildNadlAndAdlLoop, TimeM.ret_bind, TimeM.ret_pure]
    by_cases huk : u = ⟨k, hk⟩
    · have hku : (⟨k, hk⟩ : Fin n) = u := huk.symm
      rw [ite_eq_left huk, ite_eq_left huk, hku]
      have hl : ∀ w ∈ G.leftNeighbors u ++ G.rightNeighbors u, G.graph.Adj u w := by
        intro w hw
        rcases List.mem_append.1 hw with h | h
        · exact (G.mem_leftNeighbors.1 h).2.symm
        · exact (G.mem_rightNeighbors.1 h).2
      have ⟨h1, h2⟩ := G.filterNadlAndAdl_spec hc u _ hl
      refine ⟨fun w => ?_, ?_, ?_⟩
      · rw [h1 w]
        constructor
        · exact fun h => h.2
        · intro hnadl
          refine ⟨?_, hnadl⟩
          have hadj : G.graph.Adj u w := G.dependentGraph_le (G.nadlGraph_adj_iff.1 hnadl).1
          rcases lt_trichotomy w u with hlt | heq | hgt
          · exact List.mem_append_left _ (G.mem_leftNeighbors.2 ⟨hlt, hadj.symm⟩)
          · exact (G.graph.ne_of_adj hadj heq.symm).elim
          · exact List.mem_append_right _ (G.mem_rightNeighbors.2 ⟨hgt, hadj⟩)
      · have hlen := filterNadlAndAdl_length_le G aug u (G.leftNeighbors u ++ G.rightNeighbors u)
        rw [List.length_append, G.length_left_add_right] at hlen
        exact hlen
      · rw [h2]
        constructor
        · rintro ⟨hi, _, ha⟩; exact ⟨hi, ha⟩
        · rintro ⟨hi, ha⟩
          refine ⟨hi, ?_, ha⟩
          refine List.mem_append_right _
            (G.mem_rightNeighbors.2 ⟨?_, G.dependentGraph_le (G.adlGraph_adj_iff.1 ha).1⟩)
          change u.val < u.val + 1
          omega
    · rw [ite_eq_right huk, ite_eq_right huk]
      have hult : u.val < k := by
        have hne : u.val ≠ k := fun h => huk (Fin.ext h)
        omega
      exact ih (Nat.le_of_succ_le hk) hult

private def computeCompLoop {m : ℕ} (parent : Fin m → Option (Fin m)) :
    List (Fin m) → (Fin m → Fin m) → TimeM ℕ (Fin m → Fin m)
  | [], comp => pure comp
  | v :: rest, comp => do
    TimeM.tick 1
    let c := match parent v with
      | none => v
      | some p => comp p
    computeCompLoop parent rest (fun x => if x = v then c else comp x)

private lemma computeCompLoop_time {m : ℕ} (parent : Fin m → Option (Fin m))
    (l : List (Fin m)) (comp : Fin m → Fin m) :
    (computeCompLoop parent l comp).time = l.length := by
  induction l generalizing comp with
  | nil => simp [computeCompLoop]
  | cons v rest ih =>
    simp only [computeCompLoop, TimeM.time_bind, TimeM.time_tick, ih, List.length_cons]
    omega

private lemma computeCompLoop_ret {m : ℕ} {H : SimpleGraph (Fin m)} (rf : RootedForest H) :
    ∀ (l : List (Fin m)) (done : Finset (Fin m)) (comp : Fin m → Fin m),
      l.Nodup →
      (∀ v ∈ l, v ∉ done) →
      (∀ v ∈ l, ∀ p, rf.parent v = some p → p ∈ done ∨ (p ∈ l ∧ l.idxOf p < l.idxOf v)) →
      (∀ v ∈ done, rf.parent (comp v) = none ∧ H.Reachable (comp v) v) →
      ∀ v ∈ done ∪ l.toFinset,
        rf.parent ((computeCompLoop rf.parent l comp).ret v) = none ∧
        H.Reachable ((computeCompLoop rf.parent l comp).ret v) v := by
  intro l
  induction l with
  | nil =>
    intro done comp _ _ _ hdone v hv
    simp only [List.toFinset_nil, Finset.union_empty] at hv
    simpa [computeCompLoop] using hdone v hv
  | cons u rest ih =>
    intro done comp hnd hdisj hord hdone v hv
    rw [List.nodup_cons] at hnd
    have hcu :
        rf.parent (match rf.parent u with | none => u | some p => comp p) = none ∧
        H.Reachable (match rf.parent u with | none => u | some p => comp p) u := by
      cases hp : rf.parent u with
      | none => exact ⟨hp, SimpleGraph.Reachable.rfl⟩
      | some p =>
        rcases hord u List.mem_cons_self p hp with hpd | ⟨_, hlt⟩
        · have ⟨h1, h2⟩ := hdone p hpd
          exact ⟨h1, h2.trans (rf.adj_of_parent hp).reachable⟩
        · simp [List.idxOf_cons_self] at hlt
    let comp' : Fin m → Fin m := fun x =>
      if x = u then (match rf.parent u with | none => u | some p => comp p) else comp x
    have hdone' : ∀ x ∈ insert u done, rf.parent (comp' x) = none ∧ H.Reachable (comp' x) x := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hxd
      · simpa [comp'] using hcu
      · have hne : x ≠ u := fun h => hdisj u List.mem_cons_self (h ▸ hxd)
        simpa [comp', hne] using hdone x hxd
    have hdisj' : ∀ w ∈ rest, w ∉ insert u done := by
      intro w hw hmem
      rcases Finset.mem_insert.1 hmem with rfl | hwd
      · exact hnd.1 hw
      · exact hdisj w (List.mem_cons_of_mem _ hw) hwd
    have hord' : ∀ w ∈ rest, ∀ p, rf.parent w = some p →
        p ∈ insert u done ∨ (p ∈ rest ∧ rest.idxOf p < rest.idxOf w) := by
      intro w hw p hp
      rcases hord w (List.mem_cons_of_mem _ hw) p hp with hpd | ⟨hpm, hlt⟩
      · exact Or.inl (Finset.mem_insert_of_mem hpd)
      · rcases List.mem_cons.1 hpm with rfl | hpr
        · exact Or.inl (Finset.mem_insert_self _ _)
        · have hne_p : p ≠ u := fun h => hnd.1 (h ▸ hpr)
          have hne_w : w ≠ u := fun h => hnd.1 (h ▸ hw)
          rw [List.idxOf_cons_ne _ hne_p.symm, List.idxOf_cons_ne _ hne_w.symm] at hlt
          exact Or.inr ⟨hpr, Nat.lt_of_succ_lt_succ hlt⟩
    have hv' : v ∈ insert u done ∪ rest.toFinset := by
      simpa [Finset.insert_union, Finset.union_insert] using hv
    simpa [computeCompLoop, comp'] using ih (insert u done) comp' hnd.2 hdisj' hord' hdone' v hv'

private def relabelCompLoop {m : ℕ} (oldC newC : Fin m) (comp : Fin m → Fin m) :
    (k : ℕ) → k ≤ m → TimeM ℕ (Fin m → Fin m)
  | 0, _ => pure comp
  | k + 1, hk => do
    let prev ← relabelCompLoop oldC newC comp k (Nat.le_of_succ_le hk)
    TimeM.tick 1
    let x : Fin m := ⟨k, hk⟩
    if prev x = oldC then pure (fun y => if y = x then newC else prev y) else pure prev

private lemma relabelCompLoop_time {m : ℕ} (oldC newC : Fin m) (comp : Fin m → Fin m)
    (k : ℕ) (hk : k ≤ m) :
    (relabelCompLoop oldC newC comp k hk).time = k := by
  induction k with
  | zero => simp [relabelCompLoop]
  | succ k ih =>
    simp only [relabelCompLoop, TimeM.time_bind, TimeM.time_tick, ih (Nat.le_of_succ_le hk)]
    split_ifs <;> simp

private lemma relabelCompLoop_ret {m : ℕ} (oldC newC : Fin m) (comp : Fin m → Fin m)
    (k : ℕ) (hk : k ≤ m) (y : Fin m) :
    (relabelCompLoop oldC newC comp k hk).ret y =
      if y.val < k ∧ comp y = oldC then newC else comp y := by
  induction k with
  | zero => simp [relabelCompLoop]
  | succ k ih =>
    set prev := (relabelCompLoop oldC newC comp k (Nat.le_of_succ_le hk)).ret
    have hprev_y : prev y = if y.val < k ∧ comp y = oldC then newC else comp y :=
      ih (Nat.le_of_succ_le hk)
    have hprev_k : prev ⟨k, hk⟩ = comp ⟨k, hk⟩ := by
      have hspec : ∀ (j : ℕ) (hj : j ≤ m) (z : Fin m), j ≤ z.val →
          (relabelCompLoop oldC newC comp j hj).ret z = comp z := by
        intro j
        induction j with
        | zero => intro _ _ _; simp [relabelCompLoop]
        | succ j ihj =>
          intro hj z hzj
          simp only [relabelCompLoop, TimeM.ret_bind]
          have hne : z ≠ ⟨j, hj⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
          split_ifs <;> simp [hne, ihj (Nat.le_of_succ_le hj) z (by omega)]
      exact hspec k (Nat.le_of_succ_le hk) ⟨k, hk⟩ le_rfl
    change (do
      let p ← relabelCompLoop oldC newC comp k (Nat.le_of_succ_le hk)
      TimeM.tick 1
      if p ⟨k, hk⟩ = oldC then
        pure (fun z : Fin m => if z = (⟨k, hk⟩ : Fin m) then newC else p z)
      else pure p).ret y = _
    simp only [TimeM.ret_bind]
    change TimeM.ret (if prev ⟨k, hk⟩ = oldC then
      pure (fun z : Fin m => if z = (⟨k, hk⟩ : Fin m) then newC else prev z)
      else pure prev) y = _
    rw [hprev_k]
    by_cases hyk : y = ⟨k, hk⟩
    · subst hyk
      have hlt_k : (⟨k, hk⟩ : Fin m).val < k + 1 := Nat.lt_succ_self k
      by_cases hc : comp ⟨k, hk⟩ = oldC
      · rw [ite_eq_left hc, TimeM.ret_pure, ite_eq_left rfl, ite_eq_left (And.intro hlt_k hc)]
      · rw [ite_eq_right hc, TimeM.ret_pure, hprev_k, ite_eq_right (fun h => hc h.2)]
    · have hne : y.val ≠ k := fun h => hyk (Fin.ext h)
      have hiff : (y.val < k + 1 ∧ comp y = oldC) ↔ (y.val < k ∧ comp y = oldC) := by
        constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
      by_cases hc : comp ⟨k, hk⟩ = oldC
      · rw [ite_eq_left hc, TimeM.ret_pure, ite_eq_right hyk, hprev_y]
        by_cases hp : y.val < k ∧ comp y = oldC
        · rw [ite_eq_left hp, ite_eq_left (hiff.2 hp)]
        · rw [ite_eq_right hp, ite_eq_right (fun h => hp (hiff.1 h))]
      · rw [ite_eq_right hc, TimeM.ret_pure, hprev_y]
        by_cases hp : y.val < k ∧ comp y = oldC
        · rw [ite_eq_left hp, ite_eq_left (hiff.2 hp)]
        · rw [ite_eq_right hp, ite_eq_right (fun h => hp (hiff.1 h))]

private def greedyAdlLoop (hasAdl : Fin n → Bool) (comp0 : Fin n → Fin n)
    (adj0 : Fin n → List (Fin n)) :
    (k : ℕ) → k ≤ n → TimeM ℕ ((Fin n → Fin n) × (Fin n → Bool) × (Fin n → List (Fin n)))
  | 0, _ => pure (comp0, fun _ => false, adj0)
  | k + 1, hk => do
    let (comp, added, adj) ← greedyAdlLoop hasAdl comp0 adj0 k (Nat.le_of_succ_le hk)
    TimeM.tick 1
    let u : Fin n := ⟨k, hk⟩
    if hnext : k + 1 < n then
      if hasAdl u = true then
        let v : Fin n := ⟨k + 1, hnext⟩
        if comp u ≠ comp v then
          let comp' ← relabelCompLoop (comp v) (comp u) comp n le_rfl
          let added' : Fin n → Bool := fun x => if x = u then true else added x
          let adj' : Fin n → List (Fin n) := fun x =>
            if x = u then v :: adj u else if x = v then u :: adj v else adj x
          pure (comp', added', adj')
        else
          pure (comp, added, adj)
      else
        pure (comp, added, adj)
    else
      pure (comp, added, adj)

private lemma greedyAdlLoop_time_le (hasAdl : Fin n → Bool) (comp0 : Fin n → Fin n)
    (adj0 : Fin n → List (Fin n)) (k : ℕ) (hk : k ≤ n) :
    (greedyAdlLoop hasAdl comp0 adj0 k hk).time ≤
      k + n * (Finset.univ.filter fun j : Fin k =>
        hasAdl ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ = true).card := by
  induction k with
  | zero => simp [greedyAdlLoop]
  | succ k ih =>
    simp only [greedyAdlLoop, TimeM.time_bind, TimeM.time_tick]
    have hih := ih (Nat.le_of_succ_le hk)
    set S_k := Finset.univ.filter (fun j : Fin k =>
      hasAdl ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hk)⟩ = true)
    set S_s := Finset.univ.filter (fun j : Fin (k + 1) =>
      hasAdl ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ = true)
    have hcard_le : S_k.card ≤ S_s.card := by
      refine Finset.card_le_card_of_injOn Fin.castSucc ?_ ?_
      · intro j hj
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        simpa [S_k] using (Finset.mem_filter.1 hj).2
      · intro a _ b _ h; exact Fin.castSucc_injective k h
    have hcard_pos : hasAdl ⟨k, hk⟩ = true → S_k.card + 1 ≤ S_s.card := by
      intro ha
      have hlast : Fin.last k ∈ S_s := Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using ha⟩
      have hsub : S_k.map ⟨Fin.castSucc, Fin.castSucc_injective k⟩ ⊆ S_s.erase (Fin.last k) := by
        intro j hj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
        refine Finset.mem_erase.2 ⟨Fin.castSucc_ne_last i, ?_⟩
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        simpa [S_k] using (Finset.mem_filter.1 hi).2
      have hc := Finset.card_le_card hsub
      rw [Finset.card_map, Finset.card_erase_of_mem hlast] at hc
      have hpos : 1 ≤ S_s.card := Finset.card_pos.2 ⟨Fin.last k, hlast⟩
      omega
    split_ifs with hnext ha hne
    · simp only [TimeM.time_bind, TimeM.time_pure, add_zero, relabelCompLoop_time]
      have hcp := hcard_pos ha
      nlinarith
    · simp only [TimeM.time_pure, add_zero]
      nlinarith
    · simp only [TimeM.time_pure, add_zero]
      nlinarith
    · simp only [TimeM.time_pure, add_zero]
      nlinarith

private lemma greedyAdlLoop_spec [DecidableRel G.graph.Adj]
    (hacyc : G.nadlGraph.IsAcyclic)
    (hasAdl : Fin n → Bool)
    (hhasAdl : ∀ u : Fin n, hasAdl u = true ↔
      ∃ hi : u.val + 1 < n, G.adlGraph.Adj u ⟨u.val + 1, hi⟩)
    (comp0 : Fin n → Fin n)
    (hcomp0 : ∀ a b : Fin n, comp0 a = comp0 b ↔ G.nadlGraph.Reachable a b)
    (adj0 : Fin n → List (Fin n))
    (hadj0 : ∀ u w : Fin n, w ∈ adj0 u ↔ G.nadlGraph.Adj u w)
    (k : ℕ) (hk : k ≤ n) :
    let res := (greedyAdlLoop hasAdl comp0 adj0 k hk).ret
    let F := G.spanningForest res.2.1
    (∀ u : Fin n, res.2.1 u = true → u.val < k ∧ ∃ hi : u.val + 1 < n,
      G.adlGraph.Adj u ⟨u.val + 1, hi⟩) ∧
    (∀ a b : Fin n, res.1 a = res.1 b ↔ F.Reachable a b) ∧
    F.IsAcyclic ∧
    (∀ i : Fin n, i.val < k → ∀ hi : i.val + 1 < n,
      G.adlGraph.Adj i ⟨i.val + 1, hi⟩ → F.Reachable i ⟨i.val + 1, hi⟩) ∧
    (∀ u w : Fin n, w ∈ res.2.2 u ↔ F.Adj u w) ∧
    (∑ u : Fin n, (res.2.2 u).length ≤
      (∑ u : Fin n, (adj0 u).length) +
        2 * (Finset.univ.filter fun j : Fin k =>
          res.2.1 ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ = true).card) := by
  induction k with
  | zero =>
    have hF_eq : G.spanningForest (fun _ => false) = G.nadlGraph := by
      ext u v; simp [spanningForest]
    refine ⟨fun _ h => by simp [greedyAdlLoop] at h, ?_, ?_, fun _ hi => by omega, ?_,
      by simp [greedyAdlLoop]⟩
    · simpa [greedyAdlLoop, hF_eq] using hcomp0
    · simpa [greedyAdlLoop, hF_eq] using hacyc
    · simpa [greedyAdlLoop, hF_eq] using hadj0
  | succ k ih =>
    obtain ⟨hadded, hcomp, hF_ac, hreach, hadj, hlen⟩ := ih (Nat.le_of_succ_le hk)
    set prev := (greedyAdlLoop hasAdl comp0 adj0 k (Nat.le_of_succ_le hk)).ret
    set F_prev := G.spanningForest prev.2.1
    set u : Fin n := ⟨k, hk⟩
    have hstep_noop :
        ∀ (hcov : ∀ hi : k + 1 < n, G.adlGraph.Adj u ⟨k + 1, hi⟩ → F_prev.Reachable u ⟨k + 1, hi⟩),
        (∀ x : Fin n, prev.2.1 x = true → x.val < k + 1 ∧ ∃ hi : x.val + 1 < n,
          G.adlGraph.Adj x ⟨x.val + 1, hi⟩) ∧
        (∀ a b : Fin n, prev.1 a = prev.1 b ↔ F_prev.Reachable a b) ∧
        F_prev.IsAcyclic ∧
        (∀ i : Fin n, i.val < k + 1 → ∀ hi : i.val + 1 < n,
          G.adlGraph.Adj i ⟨i.val + 1, hi⟩ → F_prev.Reachable i ⟨i.val + 1, hi⟩) ∧
        (∀ x w : Fin n, w ∈ prev.2.2 x ↔ F_prev.Adj x w) ∧
        (∑ x : Fin n, (prev.2.2 x).length ≤
          (∑ x : Fin n, (adj0 x).length) +
            2 * (Finset.univ.filter fun j : Fin (k + 1) =>
              prev.2.1 ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ = true).card) := by
      intro hcov
      refine ⟨fun x hx => ⟨Nat.lt_succ_of_lt (hadded x hx).1, (hadded x hx).2⟩, hcomp, hF_ac,
        fun i hi hnext hadl => ?_, hadj, ?_⟩
      · by_cases hik : i.val < k
        · exact hreach i hik hnext hadl
        · have hieq : i = u := Fin.ext (show i.val = k by omega)
          subst hieq
          exact hcov hnext hadl
      · refine hlen.trans ?_
        have hcle : (Finset.univ.filter fun j : Fin k =>
            prev.2.1 ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hk)⟩ = true).card ≤
            (Finset.univ.filter fun j : Fin (k + 1) =>
              prev.2.1 ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ = true).card := by
          refine Finset.card_le_card_of_injOn Fin.castSucc ?_ ?_
          · intro j hj
            refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
            simpa using (Finset.mem_filter.1 hj).2
          · intro a _ b _ h; exact Fin.castSucc_injective k h
        omega
    simp only [greedyAdlLoop, TimeM.ret_bind]
    by_cases hnext : k + 1 < n
    · rw [dite_eq_left hnext]
      by_cases ha : hasAdl u = true
      · rw [ite_eq_left ha]
        set v : Fin n := ⟨k + 1, hnext⟩
        have huv : u ≠ v := fun h => by have := congrArg Fin.val h; simp [u, v] at this
        have hadl_uv : G.adlGraph.Adj u v := by
          obtain ⟨hi, h⟩ := (hhasAdl u).1 ha
          exact h
        by_cases hne : prev.1 u ≠ prev.1 v
        · rw [ite_eq_left hne, TimeM.ret_bind, TimeM.ret_pure]
          set added' : Fin n → Bool := fun x => if x = u then true else prev.2.1 x
          set F' := G.spanningForest added'
          have hF'_eq : F' = addSingleEdge F_prev u v huv := by
            ext a b
            simp only [F', F_prev, added', spanningForest, addSingleEdge]
            constructor
            · rintro (hn | ⟨h1, h2⟩ | ⟨h1, h2⟩)
              · exact Or.inl (Or.inl hn)
              · by_cases hau : a = u
                · have hbv : b = v :=
                    Fin.ext (show b.val = k + 1 by rw [hau] at h1; simp [u] at h1; omega)
                  exact Or.inr (Or.inl ⟨hau, hbv⟩)
                · rw [ite_eq_right hau] at h2
                  exact Or.inl (Or.inr (Or.inl ⟨h1, h2⟩))
              · by_cases hbu : b = u
                · have hav : a = v :=
                    Fin.ext (show a.val = k + 1 by rw [hbu] at h1; simp [u] at h1; omega)
                  exact Or.inr (Or.inr ⟨hav, hbu⟩)
                · rw [ite_eq_right hbu] at h2
                  exact Or.inl (Or.inr (Or.inr ⟨h1, h2⟩))
            · rintro ((hn | ⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact Or.inl hn
              · refine Or.inr (Or.inl ⟨h1, ?_⟩)
                by_cases hau : a = u <;> simp [hau, h2]
              · refine Or.inr (Or.inr ⟨h1, ?_⟩)
                by_cases hbu : b = u <;> simp [hbu, h2]
              · exact Or.inr (Or.inl ⟨by simp [u, v], by simp⟩)
              · exact Or.inr (Or.inr ⟨by simp [u, v], by simp⟩)
          have hnr : ¬ F_prev.Reachable u v := fun hr => hne ((hcomp u v).2 hr)
          have hF'_ac : F'.IsAcyclic := hF'_eq ▸ isAcyclic_addSingleEdge hF_ac huv hnr
          have hcomp' : ∀ a b : Fin n,
              (relabelCompLoop (prev.1 v) (prev.1 u) prev.1 n le_rfl).ret a =
                (relabelCompLoop (prev.1 v) (prev.1 u) prev.1 n le_rfl).ret b ↔
                F'.Reachable a b := by
            intro a b
            rw [relabelCompLoop_ret, relabelCompLoop_ret, hF'_eq,
              reachable_addSingleEdge_iff huv a b]
            have ha_lt : a.val < n := a.isLt
            have hb_lt : b.val < n := b.isLt
            simp only [ha_lt, hb_lt, true_and]
            rw [← hcomp a b, ← hcomp a u, ← hcomp v b, ← hcomp a v, ← hcomp u b]
            by_cases hav : prev.1 a = prev.1 v <;> by_cases hbv : prev.1 b = prev.1 v
            · rw [ite_eq_left hav, ite_eq_left hbv]
              exact ⟨fun _ => Or.inl (hav.trans hbv.symm), fun _ => rfl⟩
            · rw [ite_eq_left hav, ite_eq_right hbv]
              constructor
              · intro h; exact Or.inr (Or.inr ⟨hav, h⟩)
              · rintro (h | ⟨h1, _⟩ | ⟨_, h2⟩)
                · exact (hbv (h.symm.trans hav)).elim
                · exact (hne (h1.symm.trans hav)).elim
                · exact h2
            · rw [ite_eq_right hav, ite_eq_left hbv]
              constructor
              · intro h; exact Or.inr (Or.inl ⟨h, hbv.symm⟩)
              · rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩)
                · exact (hav (h.trans hbv)).elim
                · exact h1
                · exact (hav h1).elim
            · rw [ite_eq_right hav, ite_eq_right hbv]
              constructor
              · intro h; exact Or.inl h
              · rintro (h | ⟨_, h2⟩ | ⟨h1, _⟩)
                · exact h
                · exact (hbv h2.symm).elim
                · exact (hav h1).elim
          have hle_F : F_prev ≤ F' := hF'_eq ▸ fun _ _ h => Or.inl h
          refine ⟨fun x hx => ?_, hcomp', hF'_ac, fun i hi hnext' hadl' => ?_, fun x w => ?_, ?_⟩
          · by_cases hxu : x = u
            · rw [hxu]; exact ⟨Nat.lt_succ_self k, hnext, hadl_uv⟩
            · simp only [added', ite_eq_right hxu] at hx
              exact ⟨Nat.lt_succ_of_lt (hadded x hx).1, (hadded x hx).2⟩
          · by_cases hik : i.val < k
            · exact (hreach i hik hnext' hadl').mono hle_F
            · have hieq : i = u := Fin.ext (show i.val = k by omega)
              have hveq : (⟨i.val + 1, hnext'⟩ : Fin n) = v := Fin.ext (by
                change i.val + 1 = k + 1
                have hi_k : i.val = k := by omega
                omega)
              have hreach_uv : F'.Reachable u v := by
                rw [hF'_eq]
                exact (show (addSingleEdge F_prev u v huv).Adj u v from
                  Or.inr (Or.inl ⟨rfl, rfl⟩)).reachable
              have hreach_iv : F'.Reachable i v := hieq.symm ▸ hreach_uv
              exact hveq.symm ▸ hreach_iv
          · rw [hF'_eq]
            change (w ∈ if x = u then v :: prev.2.2 u
              else if x = v then u :: prev.2.2 v else prev.2.2 x) ↔
              (addSingleEdge F_prev u v huv).Adj x w
            by_cases hxu : x = u
            · rw [ite_eq_left hxu, hxu, List.mem_cons, hadj u w]
              change (w = v ∨ F_prev.Adj u w) ↔ (F_prev.Adj u w ∨ (u = u ∧ w = v) ∨ (u = v ∧ w = u))
              constructor
              · rintro (rfl | h)
                · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
                · exact Or.inl h
              · rintro (h | ⟨_, rfl⟩ | ⟨h1, _⟩)
                · exact Or.inr h
                · exact Or.inl rfl
                · exact (huv h1).elim
            · by_cases hxv : x = v
              · rw [ite_eq_right hxu, ite_eq_left hxv, hxv, List.mem_cons, hadj v w]
                change (w = u ∨ F_prev.Adj v w) ↔
                  (F_prev.Adj v w ∨ (v = u ∧ w = v) ∨ (v = v ∧ w = u))
                constructor
                · rintro (rfl | h)
                  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
                  · exact Or.inl h
                · rintro (h | ⟨h1, _⟩ | ⟨_, rfl⟩)
                  · exact Or.inr h
                  · exact (huv h1.symm).elim
                  · exact Or.inl rfl
              · rw [ite_eq_right hxu, ite_eq_right hxv, hadj x w]
                change F_prev.Adj x w ↔ (F_prev.Adj x w ∨ (x = u ∧ w = v) ∨ (x = v ∧ w = u))
                constructor
                · exact Or.inl
                · rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩)
                  · exact h
                  · exact (hxu h1).elim
                  · exact (hxv h1).elim
          · have hsum_adj :
                ∑ x : Fin n,
                  (if x = u then v :: prev.2.2 u
                    else if x = v then u :: prev.2.2 v else prev.2.2 x).length =
                (∑ x : Fin n, (prev.2.2 x).length) + 2 := by
              have hterm : ∀ x : Fin n,
                  (if x = u then v :: prev.2.2 u
                    else if x = v then u :: prev.2.2 v else prev.2.2 x).length =
                  (prev.2.2 x).length + (if x = u then 1 else 0) + (if x = v then 1 else 0) := by
                intro x
                by_cases hxu : x = u
                · subst hxu; simp [huv]
                · by_cases hxv : x = v
                  · subst hxv; simp [huv.symm]
                  · simp [hxu, hxv]
              simp_rw [hterm, Finset.sum_add_distrib]
              simp
            have hcard_inc :
                (Finset.univ.filter fun j : Fin k =>
                  prev.2.1 ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hk)⟩ = true).card + 1 ≤
                (Finset.univ.filter fun j : Fin (k + 1) =>
                  added' ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ = true).card := by
              set S1 := Finset.univ.filter (fun j : Fin k =>
                prev.2.1 ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hk)⟩ = true)
              set S2 := Finset.univ.filter (fun j : Fin (k + 1) =>
                added' ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ = true)
              have hlast : Fin.last k ∈ S2 := Finset.mem_filter.2 ⟨Finset.mem_univ _, by
                change added' u = true; simp [added']⟩
              have hsub : S1.map ⟨Fin.castSucc, Fin.castSucc_injective k⟩ ⊆
                  S2.erase (Fin.last k) := by
                intro j hj
                obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
                refine Finset.mem_erase.2 ⟨Fin.castSucc_ne_last i, ?_⟩
                refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
                have hne_u : (⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩ : Fin n) ≠ u :=
                  fun h => by have := congrArg Fin.val h; simp [u] at this; omega
                have hp := (Finset.mem_filter.1 hi).2
                change added' ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩ = true
                simp only [added']
                rw [ite_eq_right hne_u]
                exact hp
              have hc := Finset.card_le_card hsub
              rw [Finset.card_map, Finset.card_erase_of_mem hlast] at hc
              have hpos : 1 ≤ S2.card := Finset.card_pos.2 ⟨Fin.last k, hlast⟩
              omega
            change ∑ x : Fin n, (if x = u then v :: prev.2.2 u
              else if x = v then u :: prev.2.2 v else prev.2.2 x).length ≤
              (∑ x : Fin n, (adj0 x).length) +
                2 * (Finset.univ.filter fun j : Fin (k + 1) =>
                  added' ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ = true).card
            rw [hsum_adj]
            omega
        · rw [ite_eq_right hne, TimeM.ret_pure]
          push Not at hne
          exact hstep_noop fun hi _ => (hcomp u ⟨k + 1, hi⟩).1 hne
      · rw [ite_eq_right ha, TimeM.ret_pure]
        exact hstep_noop fun hi hadl => (ha ((hhasAdl u).2 ⟨hi, hadl⟩)).elim
    · rw [dite_eq_right hnext, TimeM.ret_pure]
      exact hstep_noop fun hi _ => (hnext hi).elim

/-- Extends the acyclic NADL forest `G.nadlGraph` to a maximal spanning forest `F` of
`G.dependentGraph` by greedily adding ADLs that connect distinct components, in `O(n + n m)` time.
Returns `(addedAdl, F_adj)`. -/
def extendNadlToForest [DecidableRel G.graph.Adj] (aug : AugmentedChart G) :
    TimeM ℕ ((Fin n → Bool) × (Fin n → List (Fin n))) := do
  let (nadlAdj, hasAdl) ← buildNadlAndAdlLoop G aug n le_rfl
  let (par0, _, po0) ← buildForestData nadlAdj
  let comp0 ← computeCompLoop par0 po0.reverse (fun x => x)
  let (_, added, fAdj) ← greedyAdlLoop hasAdl comp0 nadlAdj n le_rfl
  pure (added, fAdj)

/-- Time bound for `extendNadlToForest`: `O(n + n m)` ticks (`≤ 10 n + 10 m + n m`). -/
theorem extendNadlToForest_time_le [DecidableRel G.graph.Adj] {aug : AugmentedChart G}
    (hc : aug.Correct) :
    (G.extendNadlToForest aug).time ≤ 10 * n + 10 * G.numEdges + n * G.numEdges := by
  unfold extendNadlToForest
  simp only [TimeM.time_bind, TimeM.time_pure, add_zero, buildNadlAndAdlLoop_time]
  set nadlRes := (buildNadlAndAdlLoop G aug n le_rfl).ret
  have hspec := fun u : Fin n => G.buildNadlAndAdlLoop_spec hc n le_rfl u u.isLt
  have hhadj : ∀ u w : Fin n, w ∈ nadlRes.1 u ↔ G.nadlGraph.Adj u w := fun u w => (hspec u).1 w
  have hlen_sum : ∑ u : Fin n, (nadlRes.1 u).length ≤ 2 * G.numEdges := by
    calc
      ∑ u : Fin n, (nadlRes.1 u).length ≤ ∑ u : Fin n, G.graph.degree u :=
        Finset.sum_le_sum fun u _ => (hspec u).2.1
      _ = 2 * G.numEdges := G.sum_degrees_eq_two_mul_numEdges
  have hbfs := buildForestData_time hhadj
  have hpo_len : (buildForestData nadlRes.1).ret.2.2.length ≤ n :=
    buildForestData_postOrder_length_le hhadj
  have hcomp_t : (computeCompLoop (buildForestData nadlRes.1).ret.1
      (buildForestData nadlRes.1).ret.2.2.reverse (fun x => x)).time ≤ n := by
    rw [computeCompLoop_time, List.length_reverse]
    exact hpo_len
  have hcard_adl : (Finset.univ.filter fun j : Fin n => nadlRes.2 j = true).card ≤ G.numEdges := by
    let S := Finset.univ.filter (fun j : Fin n => nadlRes.2 j = true)
    have hinj : ∀ j ∈ S, ∃ hi : j.val + 1 < n, G.graph.Adj j ⟨j.val + 1, hi⟩ := by
      intro j hj
      obtain ⟨hi, ha⟩ := (hspec j).2.2.1 (Finset.mem_filter.1 hj).2
      exact ⟨hi, G.dependentGraph_le (G.adlGraph_adj_iff.1 ha).1⟩
    let edgeFinset : Finset (Sym2 (Fin n)) := G.graph.edgeFinset
    have hmap : S.card ≤ edgeFinset.card := by
      refine Finset.card_le_card_of_injOn
        (fun j : Fin n => if h : j.val + 1 < n then s(j, ⟨j.val + 1, h⟩) else s(j, j)) ?_ ?_
      · intro j hj
        obtain ⟨hi, hadj⟩ := hinj j hj
        dsimp only
        rw [dite_eq_left hi]
        exact G.graph.mem_edgeFinset.2 hadj
      · intro a ha b hb heq
        obtain ⟨hia, _⟩ := hinj a ha
        obtain ⟨hib, _⟩ := hinj b hb
        dsimp only at heq
        rw [dite_eq_left hia, dite_eq_left hib] at heq
        rcases Sym2.eq_iff.1 heq with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact h1
        · have hv1 := congrArg Fin.val h1
          have hv2 := congrArg Fin.val h2
          simp at hv1 hv2
          omega
    rw [G.numEdges_eq_card_edgeFinset]
    exact hmap
  have hgreedy_t := greedyAdlLoop_time_le nadlRes.2
    (computeCompLoop (buildForestData nadlRes.1).ret.1
      (buildForestData nadlRes.1).ret.2.2.reverse (fun x => x)).ret nadlRes.1 n le_rfl
  have hsum_deg : ∑ j : Fin n, G.graph.degree ⟨j.val, lt_of_lt_of_le j.isLt le_rfl⟩ =
      2 * G.numEdges := by
    simp only [Fin.eta]
    exact G.sum_degrees_eq_two_mul_numEdges
  have hflt_eq : (Finset.univ.filter fun j : Fin n =>
      nadlRes.2 ⟨j.val, lt_of_lt_of_le j.isLt le_rfl⟩ = true) =
      Finset.univ.filter fun j : Fin n => nadlRes.2 j = true := by
    ext j; simp
  rw [hflt_eq] at hgreedy_t
  nlinarith

/-- Correctness specification of `extendNadlToForest`: when `G.nadlGraph.IsAcyclic`, the returned
`addedAdl` and `fAdj` define an acyclic spanning forest `F` of `G.dependentGraph` containing
`G.nadlGraph` with `O(m)` adjacency list size. -/
theorem extendNadlToForest_spec [DecidableRel G.graph.Adj] {aug : AugmentedChart G}
    (hc : aug.Correct) (hacyc : G.nadlGraph.IsAcyclic) :
    let res := (G.extendNadlToForest aug).ret
    let F := G.spanningForest res.1
    G.nadlGraph ≤ F ∧
    F ≤ G.dependentGraph ∧
    F.IsAcyclic ∧
    (∀ u v : Fin n, G.dependentGraph.Adj u v → F.Reachable u v) ∧
    (∀ u w : Fin n, w ∈ res.2 u ↔ F.Adj u w) ∧
    (∑ u : Fin n, (res.2 u).length ≤ 4 * G.numEdges) := by
  set nadlRes := (buildNadlAndAdlLoop G aug n le_rfl).ret
  have hspec := fun u : Fin n => G.buildNadlAndAdlLoop_spec hc n le_rfl u u.isLt
  have hhadj : ∀ u w : Fin n, w ∈ nadlRes.1 u ↔ G.nadlGraph.Adj u w := fun u w => (hspec u).1 w
  let rf0 := buildRootedForest hacyc nadlRes.1 hhadj
  have hpar0 : (buildForestData nadlRes.1).ret.1 = rf0.parent :=
    (buildRootedForest_parent hacyc nadlRes.1 hhadj).symm
  have hpo0 : (buildForestData nadlRes.1).ret.2.2 = rf0.postOrder :=
    (buildRootedForest_postOrder hacyc nadlRes.1 hhadj).symm
  set comp0 := (computeCompLoop rf0.parent rf0.postOrder.reverse (fun x => x)).ret
  have hcomp0_root :
      ∀ v : Fin n, rf0.parent (comp0 v) = none ∧ G.nadlGraph.Reachable (comp0 v) v := by
    have hrev_nd : rf0.postOrder.reverse.Nodup := List.nodup_reverse.2 rf0.postOrder_nodup
    have hord : ∀ v ∈ rf0.postOrder.reverse, ∀ p, rf0.parent v = some p →
        p ∈ (∅ : Finset (Fin n)) ∨
          (p ∈ rf0.postOrder.reverse ∧
            rf0.postOrder.reverse.idxOf p < rf0.postOrder.reverse.idxOf v) := by
      intro v _ p hp
      refine Or.inr ⟨List.mem_reverse.2 (rf0.mem_postOrder p), ?_⟩
      have hidx := rf0.idx_lt_of_parent hp
      have hv_mem := rf0.mem_postOrder v
      have hp_mem := rf0.mem_postOrder p
      have hidx_rev : ∀ x ∈ rf0.postOrder,
          rf0.postOrder.reverse.idxOf x = rf0.postOrder.length - 1 - rf0.postOrder.idxOf x := by
        intro x hx
        have hlt_x : rf0.postOrder.idxOf x < rf0.postOrder.length := List.idxOf_lt_length_iff.2 hx
        have hk_lt :
            rf0.postOrder.length - 1 - rf0.postOrder.idxOf x < rf0.postOrder.reverse.length := by
          rw [List.length_reverse]; omega
        have hget :
            rf0.postOrder.reverse[rf0.postOrder.length - 1 - rf0.postOrder.idxOf x]'hk_lt = x := by
          rw [List.getElem_reverse]
          have hi_eq : rf0.postOrder.length - 1 -
              (rf0.postOrder.length - 1 - rf0.postOrder.idxOf x) =
              rf0.postOrder.idxOf x := by omega
          simp only [hi_eq, List.getElem_idxOf]
        have hrev_idx := hrev_nd.idxOf_getElem (rf0.postOrder.length - 1 - rf0.postOrder.idxOf x)
          hk_lt
        rw [hget] at hrev_idx
        exact hrev_idx
      rw [hidx_rev p hp_mem, hidx_rev v hv_mem]
      have hv_lt : rf0.postOrder.idxOf v < rf0.postOrder.length := List.idxOf_lt_length_iff.2 hv_mem
      have hp_lt : rf0.postOrder.idxOf p < rf0.postOrder.length := List.idxOf_lt_length_iff.2 hp_mem
      omega
    have hall := computeCompLoop_ret rf0 rf0.postOrder.reverse ∅ (fun x => x)
      hrev_nd (fun _ _ => Finset.notMem_empty _) hord (fun _ h => by simp at h)
    intro v
    exact hall v (by simp [rf0.mem_postOrder])
  have hcomp0_iff : ∀ a b : Fin n, comp0 a = comp0 b ↔ G.nadlGraph.Reachable a b := by
    intro a b
    have ⟨ha_r, ha_reach⟩ := hcomp0_root a
    have ⟨hb_r, hb_reach⟩ := hcomp0_root b
    constructor
    · intro h
      rw [h] at ha_reach
      exact ha_reach.symm.trans hb_reach
    · intro hr
      have h1 : comp0 a ≤ comp0 b :=
        rf0.root_le_of_reachable ha_r (ha_reach.trans (hr.trans hb_reach.symm))
      have h2 : comp0 b ≤ comp0 a :=
        rf0.root_le_of_reachable hb_r (hb_reach.trans (hr.symm.trans ha_reach.symm))
      exact le_antisymm h1 h2
  have hg := G.greedyAdlLoop_spec hacyc nadlRes.2 (fun u => (hspec u).2.2) comp0 hcomp0_iff
    nadlRes.1 hhadj n le_rfl
  obtain ⟨hadded, _, hF_ac, hreach_adl, hadj_F, hlen_F⟩ := hg
  have hret_eq : (G.extendNadlToForest aug).ret =
      ((greedyAdlLoop nadlRes.2 comp0 nadlRes.1 n le_rfl).ret.2.1,
       (greedyAdlLoop nadlRes.2 comp0 nadlRes.1 n le_rfl).ret.2.2) := by
    simp only [extendNadlToForest, TimeM.ret_bind, TimeM.ret_pure, nadlRes, comp0, hpar0, hpo0]
  dsimp only
  rw [hret_eq]
  set added := (greedyAdlLoop nadlRes.2 comp0 nadlRes.1 n le_rfl).ret.2.1
  set fAdj := (greedyAdlLoop nadlRes.2 comp0 nadlRes.1 n le_rfl).ret.2.2
  set F := G.spanningForest added
  refine ⟨fun _ _ h => Or.inl h, fun u v huv => ?_, hF_ac, fun u v huv => ?_, hadj_F, ?_⟩
  · rcases huv with hn | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (G.nadlGraph_adj_iff.1 hn).1
    · obtain ⟨hi, ha⟩ := (hadded u h2).2
      have hveq : (⟨u.val + 1, hi⟩ : Fin n) = v := Fin.ext h1
      rw [← hveq]
      exact (G.adlGraph_adj_iff.1 ha).1
    · obtain ⟨hi, ha⟩ := (hadded v h2).2
      have hueq : (⟨v.val + 1, hi⟩ : Fin n) = u := Fin.ext h1
      rw [← hueq]
      exact (G.adlGraph_adj_iff.1 ha).1.symm
  · by_cases hcon : u.val + 1 = v.val ∨ v.val + 1 = u.val
    · rcases hcon with h1 | h1
      · have hveq : (⟨u.val + 1, by omega⟩ : Fin n) = v := Fin.ext h1
        rw [← hveq]
        exact hreach_adl u u.isLt (by omega) (G.adlGraph_adj_iff.2 ⟨hveq ▸ huv, Or.inl rfl⟩)
      · have hueq : (⟨v.val + 1, by omega⟩ : Fin n) = u := Fin.ext h1
        rw [← hueq]
        exact (hreach_adl v v.isLt (by omega)
          (G.adlGraph_adj_iff.2 ⟨hueq ▸ huv.symm, Or.inl rfl⟩)).symm
    · exact (show F.Adj u v from Or.inl (G.nadlGraph_adj_iff.2 ⟨huv, hcon⟩)).reachable
  · have hsum0 : ∑ u : Fin n, (nadlRes.1 u).length ≤ 2 * G.numEdges := by
      calc
        ∑ u : Fin n, (nadlRes.1 u).length ≤ ∑ u : Fin n, G.graph.degree u :=
          Finset.sum_le_sum fun u _ => (hspec u).2.1
        _ = 2 * G.numEdges := G.sum_degrees_eq_two_mul_numEdges
    set S := Finset.univ.filter fun j : Fin n => added j = true
    have hcard_added : S.card ≤ G.numEdges := by
      have hinj : ∀ j ∈ S, ∃ hi : j.val + 1 < n, G.graph.Adj j ⟨j.val + 1, hi⟩ := by
        intro j hj
        obtain ⟨hi, ha⟩ := (hadded j (Finset.mem_filter.1 hj).2).2
        exact ⟨hi, G.dependentGraph_le (G.adlGraph_adj_iff.1 ha).1⟩
      have hmap : S.card ≤ G.graph.edgeFinset.card := by
        refine Finset.card_le_card_of_injOn
          (fun j : Fin n => if h : j.val + 1 < n then s(j, ⟨j.val + 1, h⟩) else s(j, j)) ?_ ?_
        · intro j hj
          obtain ⟨hi, hadj⟩ := hinj j hj
          dsimp only
          rw [dite_eq_left hi]
          exact G.graph.mem_edgeFinset.2 hadj
        · intro a ha b hb heq
          obtain ⟨hia, _⟩ := hinj a ha
          obtain ⟨hib, _⟩ := hinj b hb
          dsimp only at heq
          rw [dite_eq_left hia, dite_eq_left hib] at heq
          rcases Sym2.eq_iff.1 heq with ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact h1
          · have hv1 := congrArg Fin.val h1
            have hv2 := congrArg Fin.val h2
            simp at hv1 hv2
            omega
      rw [G.numEdges_eq_card_edgeFinset]
      exact hmap
    change ∑ u : Fin n, (fAdj u).length ≤ 4 * G.numEdges
    omega

end LinkedBarChart

end Papers.arxiv_2511_16812
