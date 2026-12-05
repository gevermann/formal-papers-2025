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

public import PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTree
public import Papers.arxiv_2512_08554.PolyhedralTools

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Section 1: Induced Tree Polytope of Chordal Graphs

This module formalizes Section 1 of Alexandre Dupont-Bouillard, *Extended formulations for
induced tree and path polytopes of chordal graphs* (`arXiv:2512.08554`), covering:

## Main results

- `hilbertBasis_treeCone` (Theorem 1.1, `the:Hilbertbasistree`): the extended incidence vectors
  of induced trees of a chordal graph `G` form a Hilbert basis of `𝒞_T(G)`.
- `hasIDP_inducedTreePolytope` (Corollary 1.2, `the:IDPtree`): the induced tree polytope of a
  chordal graph has the integer decomposition property (IDP).
- `isChordal_iff_isBinaryPolytope_treePolytopeSystem` (Theorem 1.3, `the:inducedPathChordal`):
  a finite graph `G` is chordal if and only if `𝒯(G)` is a binary polytope.
- `inducedTreePolytope_eq_treePolytopeSystem_iff` (Corollary 1.4, part 1): the induced tree
  polytope of `G` equals `𝒯(G)` if and only if `G` is chordal.
- `card_maximalCliquesFinset_le_card_of_isChordal`: every nonempty chordal graph on `n` vertices
  has at most `n` maximal cliques (used for Corollary 1.4, part 2 in `TreeSizeAndRemarks.lean`).
- `exists_ray_mem_pathPolytopeSystem_of_not_isChordal`: reusable non-chordal hole ray construction
  feeding both Section 1 and Section 2.
-/

public section

namespace Papers.arxiv_2512_08554

open Finset SimpleGraph
open scoped Matrix

/-! ### Basic Graph-Theoretic Helpers for Induced Trees and Cliques -/

/-- The Euler linear map `z ↦ x(V) - y(E)` on `ExtVec G`. -/
noncomputable def eulerLinearMap {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ExtVec G →ₗ[ℝ] ℝ where
  toFun := eulerFunctional G
  map_add' := eulerFunctional_add G
  map_smul' c z := by simpa using eulerFunctional_smul G c z

/-- Every induced tree meets any clique in at most `2` vertices (three vertices in a clique
form a triangle). -/
theorem IsInducedTree.inter_clique_le_two {V : Type*} {G : SimpleGraph V} {W : Finset V}
    (hT : IsInducedTree G W) {K : Set V} (hK : G.IsClique K) {a b c : V}
    (haW : a ∈ W) (hbW : b ∈ W) (hcW : c ∈ W) (haK : a ∈ K) (hbK : b ∈ K) (hcK : c ∈ K) :
    a = b ∨ a = c ∨ b = c := by
  by_contra h
  push Not at h
  obtain ⟨hab, hac, hbc⟩ := h
  have h1 : (G.induce (W : Set V)).Adj ⟨a, haW⟩ ⟨b, hbW⟩ := hK haK hbK hab
  have h2 : (G.induce (W : Set V)).Adj ⟨b, hbW⟩ ⟨c, hcW⟩ := hK hbK hcK hbc
  have h3 : (G.induce (W : Set V)).Adj ⟨c, hcW⟩ ⟨a, haW⟩ := hK hcK haK (Ne.symm hac)
  let cyc : (G.induce (W : Set V)).Walk ⟨a, haW⟩ ⟨a, haW⟩ :=
    Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil))
  have hcyc : cyc.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨⟨?_⟩, by simp [cyc], ?_⟩
    · simp [cyc, Subtype.ext_iff, hab, hab.symm, hac, hac.symm, hbc]
    · simp [cyc, Subtype.ext_iff, hab.symm, hac.symm, hbc]
  exact (isInducedTree_iff.mp hT).isAcyclic cyc hcyc

/-- Every induced tree extended incidence vector belongs to `𝒞_T(G)`. -/
theorem extIncidence_mem_treeCone {V : Type*} {G : SimpleGraph V} {W : Finset V}
    (hT : IsInducedTree G W) : extIncidence G W ∈ treeCone G := by
  classical
  rw [mem_treeCone_iff]
  refine ⟨fun v ↦ ?_, fun e ↦ ?_, fun v K hvK hKmax ↦ ?_⟩
  · rcases extIncidence_binary G W (.inl v) with h | h <;> linarith
  · rcases extIncidence_binary G W (.inr e) with h | h <;> linarith
  · by_cases hvW : v ∈ W
    · rw [extIncidence_inl_of_mem G hvW]
      let S : Finset V := K.filter fun u ↦ G.Adj v u ∧ u ∈ W
      have hsum : ∑ u ∈ K, edgeVal (extIncidence G W) v u = (S.card : ℝ) := by
        have h1 : ∑ u ∈ K, edgeVal (extIncidence G W) v u =
            ∑ u ∈ K, if G.Adj v u ∧ u ∈ W then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [edgeVal_extIncidence]
          by_cases h : G.Adj v u ∧ u ∈ W <;> simp [h, hvW]
        rw [h1, Finset.sum_boole]
      rw [hsum]
      have hcard : S.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        obtain ⟨haK, hva, haW⟩ := Finset.mem_filter.mp ha
        obtain ⟨hbK, hvb, hbW⟩ := Finset.mem_filter.mp hb
        have htri := hT.inter_clique_le_two hKmax.prop hvW haW hbW hvK haK hbK
        rcases htri with h1 | h2 | h3
        · exact absurd h1 hva.ne
        · exact absurd h2 hvb.ne
        · exact h3
      exact_mod_cast hcard
    · rw [extIncidence_inl_of_notMem G hvW]
      have h0 : ∑ u ∈ K, edgeVal (extIncidence G W) v u = 0 :=
        Finset.sum_eq_zero fun u _ ↦ edgeVal_extIncidence_of_not (fun h ↦ hvW h.2.1)
      linarith

/-- Any clique inequality `∑_{u ∈ K} y_{vu} ≤ x_v` for an arbitrary (not necessarily maximal)
clique `K` containing `v` holds for every point of `𝒞_T(G)`. -/
theorem sum_edgeVal_le_of_mem_treeCone {V : Type*} [Finite V] {G : SimpleGraph V}
    {z : ExtVec G} (hz : z ∈ treeCone G) {v : V} {K : Finset V} (hvK : v ∈ K)
    (hK : G.IsClique (K : Set V)) : ∑ u ∈ K, edgeVal z v u ≤ z (.inl v) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hzv, hze, hzcl⟩ := mem_treeCone_iff.mp hz
  obtain ⟨M, hMmem, hKM⟩ := SimpleGraph.exists_mem_maximalCliquesFinset_of_isClique hK
  have hMmax : Maximal G.IsClique (M : Set V) :=
    SimpleGraph.maximal_isClique_of_mem_maximalCliquesFinset hMmem
  calc ∑ u ∈ K, edgeVal z v u
      ≤ ∑ u ∈ M, edgeVal z v u :=
        Finset.sum_le_sum_of_subset_of_nonneg hKM fun u _ _ ↦ edgeVal_nonneg hze v u
    _ ≤ z (.inl v) := hzcl v M (hKM hvK) hMmax

/-- Attaching a vertex `v ∉ W` adjacent to a unique vertex `u ∈ W` to an induced tree `W`
produces an induced tree `insert v W`. -/
theorem isInducedTree_insert_of_unique_neighbor {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {W : Finset V} (hT : IsInducedTree G W) {v u : V}
    (hvW : v ∉ W) (huW : u ∈ W) (hvu : G.Adj v u)
    (huniq : ∀ w ∈ W, G.Adj v w → w = u) : IsInducedTree G (insert v W) := by
  classical
  have hconn : (G.induce (insert v W : Finset V)).Connected := by
    refine { preconnected := ?_, nonempty := ⟨⟨v, by simp⟩⟩ }
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    have hreach_u : ∀ x (hx : x ∈ (insert v W : Finset V)),
        (G.induce (insert v W : Finset V)).Reachable ⟨x, hx⟩ ⟨u, Finset.mem_insert_of_mem huW⟩ := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxW
      · exact Adj.reachable hvu
      · obtain ⟨p⟩ := (isInducedTree_iff.mp hT).connected ⟨x, hxW⟩ ⟨u, huW⟩
        let f : G.induce (W : Set V) →g G.induce (insert v W : Finset V) :=
          ⟨fun y ↦ ⟨y.1, Finset.mem_insert_of_mem y.2⟩, fun h ↦ h⟩
        exact ⟨p.map f⟩
    exact (hreach_u a ha).trans (hreach_u b hb).symm
  have hacyc : (G.induce (insert v W : Finset V)).IsAcyclic := by
    intro a c hc
    by_cases hv_supp : (⟨v, Finset.mem_insert_self v W⟩ : (insert v W : Finset V)) ∈ c.support
    · let c' := c.rotate _ hv_supp
      have hc' : c'.IsCycle := hc.rotate hv_supp
      -- In any cycle starting at `v`, `c'.snd` and `c'.reverse.snd` are distinct neighbors of `v`
      have hlen : 3 ≤ c'.length := hc'.three_le_length
      have hne_nil : ¬ c'.Nil := by intro h; rw [Walk.length_eq_zero_iff.mpr h] at hlen; omega
      have hne_nil_rev : ¬ c'.reverse.Nil := by
        intro h
        have hlen0 : c'.reverse.length = 0 := Walk.length_eq_zero_iff.mpr h
        rw [Walk.length_reverse] at hlen0
        omega
      have hadj1 : (G.induce (insert v W : Finset V)).Adj ⟨v, Finset.mem_insert_self v W⟩ c'.snd :=
        c'.adj_snd hne_nil
      have hadj2 :
          (G.induce (insert v W : Finset V)).Adj ⟨v, Finset.mem_insert_self v W⟩ c'.reverse.snd :=
        c'.reverse.adj_snd hne_nil_rev
      have hmem1 : c'.snd.1 ∈ W := by
        rcases Finset.mem_insert.mp c'.snd.2 with h1 | h1
        · exact absurd h1 (G.ne_of_adj hadj1).symm
        · exact h1
      have hmem2 : c'.reverse.snd.1 ∈ W := by
        rcases Finset.mem_insert.mp c'.reverse.snd.2 with h2 | h2
        · exact absurd h2 (G.ne_of_adj hadj2).symm
        · exact h2
      have heq1 : c'.snd.1 = u := huniq c'.snd.1 hmem1 hadj1
      have heq2 : c'.reverse.snd.1 = u := huniq c'.reverse.snd.1 hmem2 hadj2
      have hsnd_eq : c'.snd = c'.reverse.snd := Subtype.ext (heq1.trans heq2.symm)
      -- First edge equals last edge, contradicting `c'.edges.Nodup` (since `c'.length ≥ 3`)
      have hnodup : c'.edges.Nodup := hc'.edges_nodup
      cases hc'_eq : c' with
      | nil => exact absurd Walk.Nil.nil (by rw [hc'_eq] at hne_nil; exact hne_nil)
      | cons hstep rest =>
        rw [hc'_eq] at hsnd_eq hlen hnodup
        simp only [Walk.snd_cons] at hsnd_eq
        have hrest_ne : ¬ rest.Nil := by
          intro h
          have : rest.length = 0 := Walk.length_eq_zero_iff.mpr h
          simp only [Walk.length_cons] at hlen
          omega
        have hfirst_edge : s(⟨v, Finset.mem_insert_self v W⟩, c'.snd) ∈ rest.edges := by
          have hlast_mem :
              s(⟨v, Finset.mem_insert_self v W⟩, rest.reverse.snd) ∈ rest.reverse.edges := by
            cases hrev : rest.reverse with
            | nil =>
              have : rest.reverse.length = 0 := by rw [hrev]; rfl
              rw [Walk.length_reverse] at this
              exact absurd (Walk.length_eq_zero_iff.mp this) hrest_ne
            | cons hst2 q2 =>
              simp [Walk.edges_cons]
          have hrev_snd : (Walk.cons hstep rest).reverse.snd = rest.reverse.snd := by
            rw [Walk.reverse_cons]
            cases hrev : rest.reverse with
            | nil =>
              have : rest.reverse.length = 0 := by rw [hrev]; rfl
              rw [Walk.length_reverse] at this
              exact absurd (Walk.length_eq_zero_iff.mp this) hrest_ne
            | cons hst2 q2 =>
              simp [Walk.cons_append]
          rw [Walk.edges_reverse, List.mem_reverse] at hlast_mem
          rw [← hrev_snd, ← hsnd_eq] at hlast_mem
          simpa [hc'_eq] using hlast_mem
        rw [hc'_eq] at hfirst_edge
        simp only [Walk.snd_cons, Walk.edges_cons, List.nodup_cons] at hfirst_edge hnodup
        exact hnodup.1 hfirst_edge
    · -- `v` does not appear on `c`, so `c` restricts to a cycle in `G[W]`
      have hsub : ∀ x ∈ c.support, x.1 ∈ W := by
        intro x hx
        rcases Finset.mem_insert.mp x.2 with h1 | h1
        · have hx_eq : x = ⟨v, Finset.mem_insert_self v W⟩ := Subtype.ext h1
          exact absurd (hx_eq ▸ hx) hv_supp
        · exact h1
      -- Map via a direct recursion over `c`
      have hlift : ∀ {x y : (insert v W : Finset V)}
          (p : (G.induce (insert v W : Finset V)).Walk x y)
          (hp : ∀ z ∈ p.support, z.1 ∈ W),
          ∃ q : (G.induce (W : Set V)).Walk ⟨x.1, hp x (Walk.start_mem_support p)⟩
              ⟨y.1, hp y (Walk.end_mem_support p)⟩,
            q.support.map (fun z ↦ z.1) = p.support.map (fun z ↦ z.1) ∧
            q.edges.map (Sym2.map Subtype.val) = p.edges.map (Sym2.map Subtype.val) := by
        intro x y p
        induction p with
        | nil =>
          intro hp
          exact ⟨Walk.nil, rfl, rfl⟩
        | @cons x₁ y₁ z₁ hxy rest ih =>
          intro hp
          have hrest : ∀ z ∈ rest.support, z.1 ∈ W :=
            fun z hz ↦ hp z (List.mem_cons_of_mem _ hz)
          obtain ⟨q, hqsupp, hqedges⟩ := ih hrest
          have hxy' : (G.induce (W : Set V)).Adj
              ⟨x₁.1, hp x₁ (Walk.start_mem_support (Walk.cons hxy rest))⟩
              ⟨y₁.1, hrest y₁ (Walk.start_mem_support rest)⟩ := hxy
          refine ⟨Walk.cons hxy' q, ?_, ?_⟩
          · rw [Walk.support_cons, Walk.support_cons, List.map_cons, List.map_cons, hqsupp]
          · simp [Walk.edges_cons, hqedges]
      obtain ⟨q, hqsupp, hqedges⟩ := hlift c hsub
      have hqcyc : q.IsCycle := by
        rw [Walk.isCycle_def]
        refine ⟨⟨?_⟩, ?_, ?_⟩
        · have hnodup : (q.edges.map (Sym2.map Subtype.val)).Nodup := by
            rw [hqedges]
            exact hc.edges_nodup.map (Sym2.map.injective Subtype.val_injective)
          exact List.Nodup.of_map _ hnodup
        · intro hnil
          have hlen1 : q.support.length = 1 := by rw [hnil]; rfl
          have hlen2 : c.support.length = 1 := by
            have := congrArg List.length hqsupp
            simpa [hlen1] using this.symm
          have hclen : c.length = 0 := by
            have := Walk.length_support c; omega
          exact hc.ne_nil (Walk.eq_nil_iff_nil.mpr (Walk.length_eq_zero_iff.mp hclen))
        · have htail : q.support.tail.map Subtype.val = c.support.tail.map Subtype.val := by
            rw [List.map_tail, List.map_tail, hqsupp]
          have hnodup : (q.support.tail.map Subtype.val).Nodup := by
            rw [htail]
            exact hc.support_nodup.map Subtype.val_injective
          exact List.Nodup.of_map _ hnodup
      exact (isInducedTree_iff.mp hT).isAcyclic q hqcyc
  exact isInducedTree_iff.mpr ⟨hconn, hacyc⟩

/-! ### Restriction to `G \ v` and Theorem 1.1 (Hilbert Basis for Induced Trees) -/

/-- Lift a vertex subset of `G \ v` to `G`. -/
@[expose] def liftFinsetDel {V : Type*} (v : V) (W' : Finset {x : V // x ≠ v}) : Finset V :=
  W'.map ⟨Subtype.val, Subtype.val_injective⟩

theorem notMem_liftFinsetDel {V : Type*} (v : V) (W' : Finset {x : V // x ≠ v}) :
    v ∉ liftFinsetDel v W' := by
  simp only [liftFinsetDel, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
  exact fun x _ hx ↦ x.2 hx

theorem mem_liftFinsetDel_iff {V : Type*} {v : V} {W' : Finset {x : V // x ≠ v}} {x : V} :
    x ∈ liftFinsetDel v W' ↔ ∃ h : x ≠ v, ⟨x, h⟩ ∈ W' := by
  simp only [liftFinsetDel, Finset.mem_map, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨⟨_, hy⟩, hyW, h⟩ ↦ h ▸ ⟨hy, hyW⟩, fun ⟨hx, hxW⟩ ↦ ⟨⟨x, hx⟩, hxW, rfl⟩⟩

theorem sum_liftFinsetDel {V α : Type*} [AddCommMonoid α] (v : V)
    (W' : Finset {x : V // x ≠ v}) (f : V → α) :
    ∑ u ∈ liftFinsetDel v W', f u = ∑ u ∈ W', f u.1 :=
  Finset.sum_map W' _ f

/-- Restrict an extended integer vector of `G` to `G \ v`. -/
@[expose] def restrictExtInt {V : Type*} (G : SimpleGraph V) (v : V) (z : ExtIntVec G) :
    ExtIntVec (G.induce {x : V | x ≠ v}) := fun idx ↦
  match idx with
  | .inl x => z (.inl x.1)
  | .inr ⟨e, he⟩ => z (.inr ⟨e.map Subtype.val, Sym2.ind (fun _ _ h ↦ h) e he⟩)

/-- Restrict an extended real vector of `G` to `G \ v`. -/
@[expose] def restrictExt {V : Type*} (G : SimpleGraph V) (v : V) (z : ExtVec G) :
    ExtVec (G.induce {x : V | x ≠ v}) := fun idx ↦
  match idx with
  | .inl x => z (.inl x.1)
  | .inr ⟨e, he⟩ => z (.inr ⟨e.map Subtype.val, Sym2.ind (fun _ _ h ↦ h) e he⟩)

theorem restrictExt_intToReal {V : Type*} (G : SimpleGraph V) (v : V) (z : ExtIntVec G) :
    restrictExt G v (intToReal z) = intToReal (restrictExtInt G v z) :=
  funext fun idx ↦ by cases idx <;> rfl

theorem edgeVal_restrictExt {V : Type*} (G : SimpleGraph V) (v : V) (z : ExtVec G)
    (a b : {x : V // x ≠ v}) :
    edgeVal (restrictExt G v z) a b = edgeVal z a.1 b.1 := by
  by_cases h : G.Adj a.1 b.1
  · have h' : (G.induce {x : V | x ≠ v}).Adj a b := h
    rw [edgeVal_of_adj _ h', edgeVal_of_adj _ h]
    rfl
  · have h' : ¬ (G.induce {x : V | x ≠ v}).Adj a b := h
    rw [edgeVal_of_not_adj _ h', edgeVal_of_not_adj _ h]

theorem restrictExt_mem_treeCone {V : Type*} [Finite V] {G : SimpleGraph V}
    {v : V} {z : ExtVec G} (hz : z ∈ treeCone G) :
    restrictExt G v z ∈ treeCone (G.induce {x : V | x ≠ v}) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hzv, hze, _⟩ := mem_treeCone_iff.mp hz
  rw [mem_treeCone_iff]
  refine ⟨fun x ↦ hzv x.1, fun e ↦ hze _, fun u K' huK' hK'max ↦ ?_⟩
  have hKcl : G.IsClique (liftFinsetDel v K' : Set V) := by
    intro a ha b hb hab
    obtain ⟨ha', haK⟩ := mem_liftFinsetDel_iff.mp ha
    obtain ⟨hb', hbK⟩ := mem_liftFinsetDel_iff.mp hb
    exact hK'max.prop haK hbK (fun h ↦ hab (congrArg Subtype.val h))
  have hsum : ∑ x ∈ K', edgeVal (restrictExt G v z) u x =
      ∑ x ∈ liftFinsetDel v K', edgeVal z u.1 x := by
    rw [liftFinsetDel, Finset.sum_map]
    refine Finset.sum_congr rfl fun x _ ↦ edgeVal_restrictExt G v z u x
  rw [hsum]
  exact sum_edgeVal_le_of_mem_treeCone hz (mem_liftFinsetDel_iff.mpr ⟨u.2, huK'⟩) hKcl

theorem isInducedTree_liftFinsetDel {V : Type*} {G : SimpleGraph V} {v : V}
    {W' : Finset {x : V // x ≠ v}} (hT : IsInducedTree (G.induce {x : V | x ≠ v}) W') :
    IsInducedTree G (liftFinsetDel v W') := by
  let e : (G.induce {x : V | x ≠ v}).induce (W' : Set {x : V // x ≠ v}) ≃g
      G.induce (liftFinsetDel v W' : Set V) :=
    { toFun := fun x ↦ ⟨x.1.1, mem_liftFinsetDel_iff.mpr ⟨x.1.2, x.2⟩⟩
      invFun := fun y ↦
        ⟨⟨y.1, (mem_liftFinsetDel_iff.mp y.2).1⟩, (mem_liftFinsetDel_iff.mp y.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact isInducedTree_iff.mpr ((SimpleGraph.Iso.isTree_iff e).mp (isInducedTree_iff.mp hT))

/-- Helper: integer combination of induced trees weighted by `lam : Finset V → ℕ`. -/
private noncomputable def treeCombInt {V : Type*} [Fintype V] (G : SimpleGraph V)
    (lam : Finset V → ℕ) : ExtIntVec G :=
  ∑ W : Finset V, (lam W : ℤ) • extIncidenceInt G W

private theorem treeCombInt_inl {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (lam : Finset V → ℕ) (x : V) :
    treeCombInt G lam (.inl x) = ∑ W : Finset V, if x ∈ W then (lam W : ℤ) else 0 := by
  simp only [treeCombInt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun W _ ↦ ?_
  rw [extIncidenceInt_inl]
  split_ifs <;> simp

private theorem edgeIntVal_treeCombInt {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (lam : Finset V → ℕ) {a b : V} (hab : G.Adj a b) :
    edgeIntVal (treeCombInt G lam) a b =
      ∑ W : Finset V, if a ∈ W ∧ b ∈ W then (lam W : ℤ) else 0 := by
  rw [edgeIntVal_of_adj _ hab]
  simp only [treeCombInt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun W _ ↦ ?_
  rw [extIncidenceInt_inr]
  by_cases h : a ∈ W ∧ b ∈ W
  · simp [h]
  · simp [h]

private theorem treeCombInt_isIntConeComb {V : Type*} [Fintype V] (G : SimpleGraph V)
    {lam : Finset V → ℕ} (hsupp : ∀ W, 0 < lam W → IsInducedTree G W) :
    IsIntConeComb (inducedTreeIntVectors G) (treeCombInt G lam) := by
  classical
  let sW : Finset (Finset V) := Finset.univ.filter fun W ↦ 0 < lam W
  let s : Finset (ExtIntVec G) := sW.image (extIncidenceInt G)
  have hsub : (s : Set (ExtIntVec G)) ⊆ inducedTreeIntVectors G := by
    intro z hz
    obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    exact mem_inducedTreeIntVectors_iff.mpr ⟨W, hsupp W (Finset.mem_filter.mp hW).2, rfl⟩
  let lam' : ExtIntVec G → ℕ :=
    fun z ↦ ∑ W ∈ sW.filter (fun W ↦ extIncidenceInt G W = z), lam W
  rw [isIntConeComb_iff]
  refine ⟨s, hsub, lam', ?_⟩
  have h1 : treeCombInt G lam = ∑ W ∈ sW, (lam W : ℤ) • extIncidenceInt G W := by
    unfold treeCombInt
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro W _ hWf
    have h0 : lam W = 0 := by
      have : ¬ 0 < lam W := fun h ↦ hWf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      omega
    simp [h0]
  rw [h1]
  have hfiber := Finset.sum_fiberwise_of_maps_to (s := sW) (t := s) (g := extIncidenceInt G)
    (fun W hW ↦ Finset.mem_image_of_mem _ hW) (fun W ↦ (lam W : ℤ) • extIncidenceInt G W)
  rw [← hfiber]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [lam', Nat.cast_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun W hW ↦ ?_
  rw [(Finset.mem_filter.mp hW).2]

/-- Core induction step for Theorem 1.1: every integer point in `𝒞_T(G)` for a chordal graph `G`
is a nonnegative integer combination of induced tree extended incidence vectors. -/
private theorem int_treeCone_isIntConeComb_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n → G.IsChordal →
      ∀ z : ExtIntVec G, intToReal z ∈ treeCone G →
        IsIntConeComb (inducedTreeIntVectors G) z := by
  intro n
  induction n with
  | zero =>
    intro V _ G hcard _ z _
    have hV : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    have hz : z = 0 := by
      funext idx
      cases idx with
      | inl v => exact hV.elim v
      | inr e =>
        have hf : False := by
          rcases e with ⟨e, _⟩
          exact Sym2.ind (fun a _ ↦ hV.elim a) e
        exact hf.elim
    rw [hz]
    exact isIntConeComb_iff.mpr ⟨∅, by simp, fun _ ↦ 0, by simp⟩
  | succ m ih =>
    intro V _ G hcard hG z hzC
    classical
    have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v, hvsimp⟩ := hG.exists_isSimplicial
    let V' := {x : V // x ≠ v}
    let G' : SimpleGraph V' := G.induce {x : V | x ≠ v}
    have hcard' : Fintype.card V' = m := by
      have h1 : Fintype.card {x : V // ¬ x = v} = Fintype.card V - Fintype.card {x : V // x = v} :=
        Fintype.card_subtype_compl (fun x : V ↦ x = v)
      have h0 : Fintype.card {x : V // x = v} = 1 := Fintype.card_unique
      rw [h0, hcard] at h1
      have h2 : Fintype.card V' = Fintype.card {x : V // ¬ x = v} :=
        Fintype.card_congr (Equiv.refl _)
      omega
    have hG' : G'.IsChordal := hG.induce _
    have hz'C : intToReal (restrictExtInt G v z) ∈ treeCone G' := by
      rw [← restrictExt_intToReal]
      exact restrictExt_mem_treeCone hzC
    obtain ⟨s', hs', lam', hsum'⟩ := isIntConeComb_iff.mp (ih G' hcard' hG' _ hz'C)
    -- Lift `s'` to a function `lam₀ : Finset V → ℕ` supported on induced trees avoiding `v`
    have hW_of_z : ∀ w ∈ s', ∃ W' : Finset V', IsInducedTree G' W' ∧ w = extIncidenceInt G' W' :=
      fun w hw ↦ mem_inducedTreeIntVectors_iff.mp (hs' hw)
    let pickW : ExtIntVec G' → Finset V' := fun w ↦
      if h : w ∈ s' then (hW_of_z w h).choose else ∅
    let lam₀ : Finset V → ℕ := fun W ↦
      ∑ w ∈ s'.filter (fun w ↦ liftFinsetDel v (pickW w) = W), lam' w
    -- Properties of valid combinations `(lam)` on `G` with `lam {v} = 0`
    let Valid (lam : Finset V → ℕ) : Prop :=
      (∀ W, 0 < lam W → IsInducedTree G W ∧ W ≠ {v}) ∧
      (∀ idx : ExtIdx G, treeCombInt G lam idx ≤ z idx) ∧
      (∀ x : V, x ≠ v → treeCombInt G lam (.inl x) = z (.inl x)) ∧
      (∀ e : G.edgeSet, v ∉ e.1 → treeCombInt G lam (.inr e) = z (.inr e))
    have hValid₀ : Valid lam₀ := by
      have hlam₀_sum : treeCombInt G lam₀ =
          ∑ w ∈ s', (lam' w : ℤ) • extIncidenceInt G (liftFinsetDel v (pickW w)) := by
        unfold treeCombInt
        have hmaps : ∀ w ∈ s', liftFinsetDel v (pickW w) ∈ (Finset.univ : Finset (Finset V)) :=
          fun _ _ ↦ Finset.mem_univ _
        rw [← Finset.sum_fiberwise_of_maps_to hmaps
          (fun w ↦ (lam' w : ℤ) • extIncidenceInt G (liftFinsetDel v (pickW w)))]
        refine Finset.sum_congr rfl fun W _ ↦ ?_
        simp only [lam₀, Nat.cast_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        rw [(Finset.mem_filter.mp hw).2]
      have hV'eq : ∀ (x : V) (hx : x ≠ v), treeCombInt G lam₀ (.inl x) = z (.inl x) := by
        intro x hx
        have h1 : restrictExtInt G v z (.inl ⟨x, hx⟩) = z (.inl x) := rfl
        rw [← h1, hsum', hlam₀_sum]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        congr 1
        let W₀ := (hW_of_z w hw).choose
        have hspec : IsInducedTree G' W₀ ∧ w = extIncidenceInt G' W₀ := (hW_of_z w hw).choose_spec
        have hpw : pickW w = W₀ := by simp [pickW, hw, W₀]
        rw [hpw, hspec.2, extIncidenceInt_inl, extIncidenceInt_inl]
        have hiff : x ∈ liftFinsetDel v W₀ ↔ ⟨x, hx⟩ ∈ W₀ := by
          rw [mem_liftFinsetDel_iff]
          exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hx, h⟩⟩
        by_cases hmem : ⟨x, hx⟩ ∈ W₀
        · simp [hmem, hiff.mpr hmem]
        · simp [hmem, mt hiff.mp hmem]
      have hE'eq : ∀ e : G.edgeSet, v ∉ e.1 → treeCombInt G lam₀ (.inr e) = z (.inr e) := by
        rintro ⟨e, he⟩ hvne
        induction e using Sym2.ind with
        | _ a b =>
          have ha : a ≠ v := fun h ↦ hvne (h ▸ Sym2.mem_mk_left a b)
          have hb : b ≠ v := fun h ↦ hvne (h ▸ Sym2.mem_mk_right a b)
          let e' : G'.edgeSet := ⟨s(⟨a, ha⟩, ⟨b, hb⟩), he⟩
          have h1 : restrictExtInt G v z (.inr e') = z (.inr ⟨s(a, b), he⟩) := rfl
          rw [← h1, hsum', hlam₀_sum]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          congr 1
          let W₀ := (hW_of_z w hw).choose
          have hspec : IsInducedTree G' W₀ ∧ w = extIncidenceInt G' W₀ := (hW_of_z w hw).choose_spec
          have hpw : pickW w = W₀ := by simp [pickW, hw, W₀]
          rw [hpw, hspec.2]
          have hiff : (∀ x ∈ s(a, b), x ∈ liftFinsetDel v W₀) ↔ (∀ y ∈ e'.1, y ∈ W₀) := by
            simp only [e', Sym2.mem_iff]
            constructor
            · intro h y hy
              rcases hy with rfl | rfl
              · exact (mem_liftFinsetDel_iff.mp (h a (Or.inl rfl))).2
              · exact (mem_liftFinsetDel_iff.mp (h b (Or.inr rfl))).2
            · intro h x hx
              rcases hx with rfl | rfl
              · exact mem_liftFinsetDel_iff.mpr ⟨ha, h ⟨x, ha⟩ (Or.inl rfl)⟩
              · exact mem_liftFinsetDel_iff.mpr ⟨hb, h ⟨x, hb⟩ (Or.inr rfl)⟩
          by_cases hmem : ∀ y ∈ e'.1, y ∈ W₀
          · rw [extIncidenceInt_inr_of_mem G (hiff.mpr hmem), extIncidenceInt_inr_of_mem G' hmem]
          · rw [extIncidenceInt_inr_of_notMem G (mt hiff.mp hmem),
              extIncidenceInt_inr_of_notMem G' hmem]
      refine ⟨?_, ?_, hV'eq, hE'eq⟩
      · intro W hWpos
        have hne : (s'.filter fun w ↦ liftFinsetDel v (pickW w) = W).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          simp [lam₀, hempty] at hWpos
        obtain ⟨w, hw⟩ := hne
        obtain ⟨hws, rfl⟩ := Finset.mem_filter.mp hw
        let W₀ := (hW_of_z w hws).choose
        have hspec : IsInducedTree G' W₀ ∧ w = extIncidenceInt G' W₀ := (hW_of_z w hws).choose_spec
        have hpw : pickW w = W₀ := by simp [pickW, hws, W₀]
        rw [hpw]
        refine ⟨isInducedTree_liftFinsetDel hspec.1, fun heq ↦ ?_⟩
        exact notMem_liftFinsetDel v _ (heq ▸ Finset.mem_singleton_self v)
      · intro idx
        cases idx with
        | inl x =>
          by_cases hx : x = v
          · subst hx
            have h0 : treeCombInt G lam₀ (.inl x) = 0 := by
              rw [hlam₀_sum, Finset.sum_apply]
              refine Finset.sum_eq_zero fun w _ ↦ ?_
              simp [extIncidenceInt_inl_of_notMem G (notMem_liftFinsetDel x _)]
            rw [h0]
            have hz0 : (0 : ℝ) ≤ (z (.inl x) : ℝ) := (mem_treeCone_iff.mp hzC).1 x
            exact_mod_cast hz0
          · exact le_of_eq (hV'eq x hx)
        | inr e =>
          by_cases hve : v ∈ e.1
          · have h0 : treeCombInt G lam₀ (.inr e) = 0 := by
              rw [hlam₀_sum, Finset.sum_apply]
              refine Finset.sum_eq_zero fun w _ ↦ ?_
              have hnot : ¬ ∀ x ∈ e.1, x ∈ liftFinsetDel v (pickW w) :=
                fun h ↦ notMem_liftFinsetDel v _ (h v hve)
              simp [extIncidenceInt_inr_of_notMem G hnot]
            rw [h0]
            have hz0 : (0 : ℝ) ≤ (z (.inr e) : ℝ) := (mem_treeCone_iff.mp hzC).2.1 e
            exact_mod_cast hz0
          · exact le_of_eq (hE'eq e hve)
    -- Define the Manhattan gap `Δ(lam)` on edges incident to `v`
    let gapEdge (lam : Finset V → ℕ) (u : V) : ℤ :=
      edgeIntVal z v u - edgeIntVal (treeCombInt G lam) v u
    let gap (lam : Finset V → ℕ) : ℕ :=
      ∑ u ∈ G.neighborFinset v, (gapEdge lam u).toNat
    have hex_gap : ∃ d : ℕ, ∃ lam, Valid lam ∧ gap lam = d := ⟨gap lam₀, lam₀, hValid₀, rfl⟩
    let dmin := Nat.find hex_gap
    obtain ⟨lam, hValid, hgap_eq⟩ := Nat.find_spec hex_gap
    have hgap_min : ∀ lam', Valid lam' → gap lam ≤ gap lam' := fun lam' hV' ↦ by
      rw [hgap_eq]
      exact Nat.find_min' hex_gap ⟨lam', hV', rfl⟩
    -- Key inequality: `y*(δ(v)) ≤ x*_v` (since `N[v]` is a clique!)
    have hNv_clique : G.IsClique ((insert v (G.neighborFinset v) : Finset V) : Set V) := by
      intro a ha b hb hab
      rw [Finset.coe_insert, Set.mem_insert_iff] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd rfl hab
      · exact (SimpleGraph.mem_neighborFinset G a b).mp hb
      · exact ((SimpleGraph.mem_neighborFinset G b a).mp ha).symm
      · exact hvsimp ((SimpleGraph.mem_neighborFinset G v a).mp ha)
          ((SimpleGraph.mem_neighborFinset G v b).mp hb) hab
    have hyv_le_xv : ∑ u ∈ G.neighborFinset v, edgeIntVal z v u ≤ z (.inl v) := by
      have hreal := sum_edgeVal_le_of_mem_treeCone hzC
        (Finset.mem_insert_self v (G.neighborFinset v)) hNv_clique
      rw [Finset.sum_insert (SimpleGraph.notMem_neighborFinset_self G v),
        edgeVal_of_not_adj _ (G.loopless.irrefl v), zero_add] at hreal
      have hcast : ((∑ u ∈ G.neighborFinset v, edgeIntVal z v u : ℤ) : ℝ) ≤ (z (.inl v) : ℝ) := by
        simpa [edgeVal_intToReal] using hreal
      exact_mod_cast hcast
    -- Every tree `W ≠ {v}` with `v ∈ W` has a UNIQUE neighbor of `v` in `W`
    have htree_v_uniq : ∀ W, IsInducedTree G W → W ≠ {v} → v ∈ W →
        ∃! u, u ∈ G.neighborFinset v ∧ u ∈ W := by
      intro W hTW hWne hvW
      have hex_other : ∃ x ∈ W, x ≠ v := by
        by_contra hno
        push Not at hno
        apply hWne
        ext x
        simp only [Finset.mem_singleton]
        exact ⟨hno x, fun hx ↦ hx ▸ hvW⟩
      obtain ⟨x, hxW, hxv⟩ := hex_other
      obtain ⟨p⟩ := (isInducedTree_iff.mp hTW).connected ⟨v, hvW⟩ ⟨x, hxW⟩
      cases p with
      | nil => exact absurd rfl hxv
      | @cons _ w _ hvw _ =>
        refine ⟨w.1, ⟨(SimpleGraph.mem_neighborFinset G v w.1).mpr hvw, w.2⟩, ?_⟩
        rintro u ⟨huN, huW⟩
        have htri := hTW.inter_clique_le_two hNv_clique hvW w.2 huW
          (Finset.mem_insert_self v _)
          (Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset G v w.1).mpr hvw))
          (Finset.mem_insert_of_mem huN)
        rcases htri with h1 | h2 | h3
        · exact absurd h1 (G.ne_of_adj hvw)
        · exact absurd h2 ((SimpleGraph.mem_neighborFinset G v u).mp huN).ne
        · exact h3.symm
    -- Hence `x'_v = ∑_{u ∈ N(v)} y'_{vu}`
    have hxv'_eq : treeCombInt G lam (.inl v) =
        ∑ u ∈ G.neighborFinset v, edgeIntVal (treeCombInt G lam) v u := by
      rw [treeCombInt_inl]
      have hrhs : ∑ u ∈ G.neighborFinset v, edgeIntVal (treeCombInt G lam) v u =
          ∑ u ∈ G.neighborFinset v, ∑ W : Finset V,
            if v ∈ W ∧ u ∈ W then (lam W : ℤ) else 0 := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        exact edgeIntVal_treeCombInt G lam ((SimpleGraph.mem_neighborFinset G v u).mp hu)
      rw [hrhs, Finset.sum_comm]
      refine Finset.sum_congr rfl fun W _ ↦ ?_
      by_cases hlam0 : lam W = 0
      · simp [hlam0]
      · have hpos : 0 < lam W := Nat.pos_of_ne_zero hlam0
        obtain ⟨hTW, hWne⟩ := hValid.1 W hpos
        by_cases hvW : v ∈ W
        · obtain ⟨u₀, ⟨hu₀N, hu₀W⟩, hu₀uniq⟩ := htree_v_uniq W hTW hWne hvW
          have hsingle : ∑ u ∈ G.neighborFinset v, (if v ∈ W ∧ u ∈ W then (lam W : ℤ) else 0) =
              ∑ u ∈ G.neighborFinset v, if u = u₀ then (lam W : ℤ) else 0 := by
            refine Finset.sum_congr rfl fun u hu ↦ ?_
            by_cases huW : u ∈ W
            · have heq : u = u₀ := hu₀uniq u ⟨hu, huW⟩
              simp [hvW, heq, hu₀W]
            · have hne : u ≠ u₀ := fun h ↦ huW (h ▸ hu₀W)
              simp [hvW, huW, hne]
          rw [hsingle, Finset.sum_ite_eq' _ _ _]
          simp [hvW, hu₀N]
        · simp [hvW]
    -- Step 1: Prove `gapEdge lam u = 0` for every `u ∈ N(v)`
    have hgap_zero : ∀ u ∈ G.neighborFinset v, gapEdge lam u = 0 := by
      intro u huN
      have hvu : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp huN
      have hge0 : 0 ≤ gapEdge lam u := by
        simp only [gapEdge, edgeIntVal_of_adj _ hvu]
        linarith [hValid.2.1 (.inr ⟨s(v, u), hvu⟩)]
      by_contra hne0
      have hpos_gap : 0 < gapEdge lam u := lt_of_le_of_ne hge0 (Ne.symm hne0)
      -- Substep 1a: `Γ^u` must be empty
      have hGammaU_empty : ∀ P : Finset V, 0 < lam P → u ∈ P → v ∉ P →
          ∃ w ∈ P, w ≠ u ∧ G.Adj v w := by
        intro P hlamP huP hvP
        by_contra hno
        push Not at hno
        have hPtree : IsInducedTree G P := (hValid.1 P hlamP).1
        have hPv_tree : IsInducedTree G (insert v P) :=
          isInducedTree_insert_of_unique_neighbor hPtree hvP huP hvu
            fun w hwP hvw ↦ by_contra fun hwu ↦ hno w hwP hwu hvw
        let lam' : Finset V → ℕ := fun W ↦
          if W = P then lam P - 1
          else if W = insert v P then lam (insert v P) + 1
          else lam W
        have hPne : P ≠ insert v P := fun h ↦ hvP (h ▸ Finset.mem_insert_self v P)
        have hcomb_eq : ∀ idx : ExtIdx G,
            treeCombInt G lam' idx = treeCombInt G lam idx +
              (extIncidenceInt G (insert v P) idx - extIncidenceInt G P idx) := by
          intro idx
          simp only [treeCombInt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          have hsub : ∀ W : Finset V,
              (lam' W : ℤ) * extIncidenceInt G W idx - (lam W : ℤ) * extIncidenceInt G W idx =
                (if W = insert v P then extIncidenceInt G (insert v P) idx else 0) -
                (if W = P then extIncidenceInt G P idx else 0) := by
            intro W
            by_cases hWP : W = P
            · subst hWP
              simp only [lam', ite_true, hPne, ite_false]
              have h1 : ((lam W - 1 : ℕ) : ℤ) = (lam W : ℤ) - 1 := by omega
              rw [h1]; ring
            · by_cases hWv : W = insert v P
              · subst hWv
                simp only [lam', hWP, ite_false, ite_true, Nat.cast_add, Nat.cast_one]
                ring
              · simp [lam', hWP, hWv]
          have hsum_diff :
              (∑ W : Finset V, (lam' W : ℤ) * extIncidenceInt G W idx) -
                (∑ W : Finset V, (lam W : ℤ) * extIncidenceInt G W idx) =
                extIncidenceInt G (insert v P) idx - extIncidenceInt G P idx := by
            rw [← Finset.sum_sub_distrib]
            simp_rw [hsub]
            rw [Finset.sum_sub_distrib]
            simp
          linarith
        have hdiff_inl : ∀ x : V,
            extIncidenceInt G (insert v P) (.inl x) - extIncidenceInt G P (.inl x) =
              if x = v then 1 else 0 := by
          intro x
          rw [extIncidenceInt_inl, extIncidenceInt_inl]
          by_cases hxv : x = v
          · subst hxv; simp [hvP]
          · by_cases hxP : x ∈ P <;> simp [hxv, hxP]
        have hdiff_inr : ∀ e : G.edgeSet,
            extIncidenceInt G (insert v P) (.inr e) - extIncidenceInt G P (.inr e) =
              if e.1 = s(v, u) then 1 else 0 := by
          rintro ⟨e, he⟩
          induction e using Sym2.ind with
          | _ a b =>
            by_cases hab : s(a, b) = s(v, u)
            · rw [extIncidenceInt_inr, extIncidenceInt_inr]
              rw [Sym2.eq_iff] at hab
              rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · simp [huP, hvP]
              · simp [huP, hvP, Sym2.eq_swap]
            · have hiff : (∀ x ∈ s(a, b), x ∈ insert v P) ↔ (∀ x ∈ s(a, b), x ∈ P) := by
                constructor
                · intro h x hx
                  have hx' := h x hx
                  rcases Finset.mem_insert.mp hx' with rfl | hxP
                  · rw [Sym2.mem_iff] at hx
                    rcases hx with rfl | rfl
                    · have hbP : b ∈ P := by
                        rcases Finset.mem_insert.mp (h b (Sym2.mem_mk_right x b)) with hbv | hbP
                        · exact absurd hbv (G.ne_of_adj he).symm
                        · exact hbP
                      have hbu : b = u := by
                        by_contra hne; exact hno b hbP hne he
                      exact absurd (by rw [hbu]) hab
                    · have haP : a ∈ P := by
                        rcases Finset.mem_insert.mp (h a (Sym2.mem_mk_left a x)) with hav | haP
                        · exact absurd hav (G.ne_of_adj he)
                        · exact haP
                      have hau : a = u := by
                        by_contra hne; exact hno a haP hne he.symm
                      exact absurd (by rw [hau, Sym2.eq_swap]) hab
                  · exact hxP
                · intro h x hx; exact Finset.mem_insert_of_mem (h x hx)
              simp only [hab, ite_false]
              by_cases hmem : ∀ x ∈ s(a, b), x ∈ P
              · rw [extIncidenceInt_inr_of_mem G (hiff.mpr hmem),
                  extIncidenceInt_inr_of_mem G hmem, sub_self]
              · rw [extIncidenceInt_inr_of_notMem G (mt hiff.mp hmem),
                  extIncidenceInt_inr_of_notMem G hmem, sub_self]
        have hValid' : Valid lam' := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro W hWpos
            by_cases hWP : W = P
            · subst hWP
              have : 0 < lam W := by simp only [lam', ite_true] at hWpos; omega
              exact hValid.1 W this
            · by_cases hWv : W = insert v P
              · subst hWv
                refine ⟨hPv_tree, fun heq ↦ ?_⟩
                have hu_eq : u = v := Finset.mem_singleton.mp (heq ▸ Finset.mem_insert_of_mem huP)
                exact hvu.ne hu_eq.symm
              · simp only [lam', hWP, hWv, ite_false] at hWpos
                exact hValid.1 W hWpos
          · intro idx
            rw [hcomb_eq idx]
            cases idx with
            | inl x =>
              rw [hdiff_inl x]
              by_cases hxv : x = v
              · subst hxv
                simp only [ite_true]
                rw [hxv'_eq]
                have hlt : ∑ w ∈ G.neighborFinset x, edgeIntVal (treeCombInt G lam) x w <
                    ∑ w ∈ G.neighborFinset x, edgeIntVal z x w := by
                  refine Finset.sum_lt_sum (fun w hw ↦ ?_) ⟨u, huN, ?_⟩
                  · have hxw : G.Adj x w := (SimpleGraph.mem_neighborFinset G x w).mp hw
                    rw [edgeIntVal_of_adj _ hxw, edgeIntVal_of_adj _ hxw]
                    exact hValid.2.1 (.inr ⟨s(x, w), hxw⟩)
                  · linarith
                linarith
              · simp only [hxv, ite_false, add_zero]
                exact hValid.2.1 (.inl x)
            | inr e =>
              rw [hdiff_inr e]
              by_cases heq : e.1 = s(v, u)
              · simp only [heq, ite_true]
                have he_eq : e = ⟨s(v, u), hvu⟩ := Subtype.ext heq
                rw [he_eq]
                simp only [gapEdge, edgeIntVal_of_adj _ hvu] at hpos_gap
                linarith
              · simp only [heq, ite_false, add_zero]
                exact hValid.2.1 (.inr e)
          · intro x hx
            rw [hcomb_eq (.inl x), hdiff_inl x]
            simp [hx, hValid.2.2.1 x hx]
          · intro e hve
            rw [hcomb_eq (.inr e), hdiff_inr e]
            have hne : e.1 ≠ s(v, u) := fun h ↦ hve (h ▸ Sym2.mem_mk_left v u)
            simp [hne, hValid.2.2.2 e hve]
        -- `gap lam' < gap lam`, contradicting minimality!
        have hgap_lt : gap lam' < gap lam := by
          refine Finset.sum_lt_sum (fun w hw ↦ ?_) ⟨u, huN, ?_⟩
          · have hvw : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp hw
            have heq : gapEdge lam' w =
                gapEdge lam w - if s(v, w) = s(v, u) then 1 else 0 := by
              simp only [gapEdge, edgeIntVal_of_adj _ hvw, hcomb_eq, hdiff_inr]
              ring
            rw [heq]
            split_ifs <;> omega
          · have heq : gapEdge lam' u = gapEdge lam u - 1 := by
              simp only [gapEdge, edgeIntVal_of_adj _ hvu, hcomb_eq, hdiff_inr, ite_true]
              ring
            rw [heq]
            omega
        exact absurd (hgap_min lam' hValid') (not_le_of_gt hgap_lt)
      -- Substep 1b: Use clique inequality at `u` for `N[v]` to deduce `y*_{uv} ≤ y'_{uv}`
      have hcl_u : ∑ w ∈ insert v (G.neighborFinset v), edgeIntVal z u w ≤ z (.inl u) := by
        have hreal := sum_edgeVal_le_of_mem_treeCone hzC
          (Finset.mem_insert_of_mem huN) hNv_clique
        have hcast : ((∑ w ∈ insert v (G.neighborFinset v), edgeIntVal z u w : ℤ) : ℝ) ≤
            (z (.inl u) : ℝ) := by
          simpa [edgeVal_intToReal] using hreal
        exact_mod_cast hcast
      -- Rewrite LHS of `hcl_u` as `y*_{vu} + ∑_{w ∈ N(v)\{u}} y'_{uw}`
      have hlhs : ∑ w ∈ insert v (G.neighborFinset v), edgeIntVal z u w =
          edgeIntVal z v u +
            ∑ w ∈ (G.neighborFinset v).erase u, edgeIntVal (treeCombInt G lam) u w := by
        rw [Finset.sum_insert (SimpleGraph.notMem_neighborFinset_self G v), edgeIntVal_symm z u v]
        congr 1
        rw [← Finset.sum_erase_add _ _ huN, edgeIntVal_of_not_adj _ (G.loopless.irrefl u), add_zero]
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        obtain ⟨hwu, hwN⟩ := Finset.mem_erase.mp hw
        have huw : G.Adj u w := hvsimp ((SimpleGraph.mem_neighborFinset G v u).mp huN)
          ((SimpleGraph.mem_neighborFinset G v w).mp hwN) (Ne.symm hwu)
        rw [edgeIntVal_of_adj _ huw, edgeIntVal_of_adj _ huw]
        have hvne : v ∉ s(u, w) := by
          intro hmem
          rw [Sym2.mem_iff] at hmem
          rcases hmem with h1 | h2
          · exact hvu.ne h1
          · exact ((SimpleGraph.mem_neighborFinset G v w).mp hwN).ne h2
        exact (hValid.2.2.2 ⟨s(u, w), huw⟩ hvne).symm
      -- Compare `x'_u = z_u` with `y'_{vu} + ∑_{w ∈ N(v)\{u}} y'_{uw}`
      have hxu_eq : z (.inl u) =
          edgeIntVal (treeCombInt G lam) v u +
            ∑ w ∈ (G.neighborFinset v).erase u, edgeIntVal (treeCombInt G lam) u w := by
        rw [← hValid.2.2.1 u hvu.ne.symm, treeCombInt_inl, edgeIntVal_treeCombInt G lam hvu]
        have hrhs : ∑ w ∈ (G.neighborFinset v).erase u, edgeIntVal (treeCombInt G lam) u w =
            ∑ w ∈ (G.neighborFinset v).erase u, ∑ W : Finset V,
              if u ∈ W ∧ w ∈ W then (lam W : ℤ) else 0 := by
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          obtain ⟨hwu, hwN⟩ := Finset.mem_erase.mp hw
          have huw : G.Adj u w := hvsimp ((SimpleGraph.mem_neighborFinset G v u).mp huN)
            ((SimpleGraph.mem_neighborFinset G v w).mp hwN) (Ne.symm hwu)
          exact edgeIntVal_treeCombInt G lam huw
        rw [hrhs, Finset.sum_comm, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun W _ ↦ ?_
        by_cases hlam0 : lam W = 0
        · simp [hlam0]
        · have hpos : 0 < lam W := Nat.pos_of_ne_zero hlam0
          have hTW : IsInducedTree G W := (hValid.1 W hpos).1
          by_cases huW : u ∈ W
          · by_cases hvW : v ∈ W
            · -- `W ∈ Γ^v_u`: no other `w ∈ N(v) \ {u}` can be in `W`
              have hno_w : ∑ w ∈ (G.neighborFinset v).erase u,
                  (if u ∈ W ∧ w ∈ W then (lam W : ℤ) else 0) = 0 := by
                refine Finset.sum_eq_zero fun w hw ↦ ?_
                obtain ⟨hwu, hwN⟩ := Finset.mem_erase.mp hw
                have hwW : w ∉ W := by
                  intro hwW
                  have htri := hTW.inter_clique_le_two hNv_clique hvW huW hwW
                    (Finset.mem_insert_self v _) (Finset.mem_insert_of_mem huN)
                    (Finset.mem_insert_of_mem hwN)
                  rcases htri with h1 | h2 | h3
                  · exact hvu.ne h1
                  · exact ((SimpleGraph.mem_neighborFinset G v w).mp hwN).ne h2
                  · exact hwu h3.symm
                simp [hwW]
              rw [hno_w]
              simp [huW, hvW]
            · -- `W ∈ Γ^u_2`: unique `w₀ ∈ N(v) \ {u}` in `W`
              obtain ⟨w₀, hw₀W, hw₀u, hvw₀⟩ := hGammaU_empty W hpos huW hvW
              have hw₀N : w₀ ∈ (G.neighborFinset v).erase u :=
                Finset.mem_erase.mpr ⟨hw₀u, (SimpleGraph.mem_neighborFinset G v w₀).mpr hvw₀⟩
              have hsingle : ∑ w ∈ (G.neighborFinset v).erase u,
                  (if u ∈ W ∧ w ∈ W then (lam W : ℤ) else 0) =
                  ∑ w ∈ (G.neighborFinset v).erase u, if w = w₀ then (lam W : ℤ) else 0 := by
                refine Finset.sum_congr rfl fun w hw ↦ ?_
                obtain ⟨hwu, hwN⟩ := Finset.mem_erase.mp hw
                by_cases hwW : w ∈ W
                · have heq : w = w₀ := by
                    have htri := hTW.inter_clique_le_two hNv_clique huW hw₀W hwW
                      (Finset.mem_insert_of_mem huN)
                      (Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset G v w₀).mpr hvw₀))
                      (Finset.mem_insert_of_mem hwN)
                    rcases htri with h1 | h2 | h3
                    · exact absurd h1.symm hw₀u
                    · exact absurd h2.symm hwu
                    · exact h3.symm
                  simp [huW, heq, hw₀W]
                · have hne : w ≠ w₀ := fun h ↦ hwW (h ▸ hw₀W)
                  simp [huW, hwW, hne]
              rw [hsingle, Finset.sum_ite_eq' _ _ _]
              simp [huW, hvW, hw₀N]
          · simp [huW]
      linarith
    -- Step 2: Add `(z (.inl v) - x'_v).toNat` copies of `{v}`
    have hxv_le : treeCombInt G lam (.inl v) ≤ z (.inl v) := hValid.2.1 (.inl v)
    let k : ℕ := (z (.inl v) - treeCombInt G lam (.inl v)).toNat
    let lamFinal : Finset V → ℕ := fun W ↦ if W = {v} then k else lam W
    have hlam_v0 : lam {v} = 0 := by
      by_contra hne
      exact (hValid.1 {v} (Nat.pos_of_ne_zero hne)).2 rfl
    have hcomb_final : treeCombInt G lamFinal = z := by
      funext idx
      have hdiff : treeCombInt G lamFinal idx =
          treeCombInt G lam idx + (k : ℤ) * extIncidenceInt G {v} idx := by
        simp only [treeCombInt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hsub : ∀ W : Finset V,
            (lamFinal W : ℤ) * extIncidenceInt G W idx - (lam W : ℤ) * extIncidenceInt G W idx =
              if W = {v} then (k : ℤ) * extIncidenceInt G {v} idx else 0 := by
          intro W
          by_cases hW : W = {v}
          · subst hW; simp [lamFinal, hlam_v0]
          · simp [lamFinal, hW]
        have hsum_diff :
            (∑ W : Finset V, (lamFinal W : ℤ) * extIncidenceInt G W idx) -
              (∑ W : Finset V, (lam W : ℤ) * extIncidenceInt G W idx) =
              (k : ℤ) * extIncidenceInt G {v} idx := by
          rw [← Finset.sum_sub_distrib]
          simp_rw [hsub]
          simp
        linarith
      rw [hdiff]
      cases idx with
      | inl x =>
        rw [extIncidenceInt_inl]
        by_cases hxv : x = v
        · subst hxv
          simp only [Finset.mem_singleton, ite_true, mul_one]
          have hk : (k : ℤ) = z (.inl x) - treeCombInt G lam (.inl x) :=
            Int.toNat_of_nonneg (sub_nonneg.mpr hxv_le)
          linarith
        · simp [hxv, hValid.2.2.1 x hxv]
      | inr e =>
        have hnot : ¬ ∀ x ∈ e.1, x ∈ ({v} : Finset V) := by
          rcases e with ⟨e, he⟩
          induction e using Sym2.ind with
          | _ a b =>
            intro h
            have ha := Finset.mem_singleton.mp (h a (Sym2.mem_mk_left a b))
            have hb := Finset.mem_singleton.mp (h b (Sym2.mem_mk_right a b))
            exact G.ne_of_adj he (ha.trans hb.symm)
        rw [extIncidenceInt_inr_of_notMem G hnot, mul_zero, add_zero]
        by_cases hve : v ∈ e.1
        · rcases e with ⟨e, he⟩
          induction e using Sym2.ind with
          | _ a b =>
            rw [Sym2.mem_iff] at hve
            rcases hve with hva | hvb
            · subst hva
              have hbN : b ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v b).mpr he
              have h0 := hgap_zero b hbN
              simp only [gapEdge, edgeIntVal_of_adj _ he] at h0
              linarith
            · subst hvb
              have haN : a ∈ G.neighborFinset v :=
                (SimpleGraph.mem_neighborFinset G v a).mpr he.symm
              have h0 := hgap_zero a haN
              simp only [gapEdge, edgeIntVal_of_adj _ he.symm] at h0
              have hswap : (⟨s(v, a), he.symm⟩ : G.edgeSet) = ⟨s(a, v), he⟩ :=
                Subtype.ext Sym2.eq_swap
              rw [hswap] at h0
              linarith
        · exact hValid.2.2.2 e hve
    rw [← hcomb_final]
    refine treeCombInt_isIntConeComb G fun W hWpos ↦ ?_
    by_cases hW : W = {v}
    · subst hW; exact isInducedTree_singleton G v
    · simp only [lamFinal, hW, ite_false] at hWpos
      exact (hValid.1 W hWpos).1

/-- Matrix form of `𝒞_T(G)`: `z ∈ treeCone G ↔ 0 ≤ z ∧ A_T *ᵥ z ≤ 0`. -/
private noncomputable def treeConeMatrix {V : Type*} (G : SimpleGraph V) :
    Matrix {p : V × Finset V // p.1 ∈ p.2 ∧ Maximal G.IsClique (p.2 : Set V)} (ExtIdx G) ℤ := by
  classical
  exact Matrix.of fun row idx ↦
    match idx with
    | .inl x => if x = row.1.1 then -1 else 0
    | .inr e => if ∃ u ∈ row.1.2, e.1 = s(row.1.1, u) then 1 else 0

private theorem treeCone_eq_matrix {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    treeCone G = {z : ExtVec G |
      0 ≤ z ∧ (treeConeMatrix G).map (Int.cast : ℤ → ℝ) *ᵥ z ≤ 0} := by
  classical
  ext z
  rw [mem_treeCone_iff, Set.mem_ofPred_eq]
  have hnonneg : (0 ≤ z) ↔ (∀ v : V, 0 ≤ z (.inl v)) ∧ (∀ e : G.edgeSet, 0 ≤ z (.inr e)) := by
    constructor
    · intro h; exact ⟨fun v ↦ h (.inl v), fun e ↦ h (.inr e)⟩
    · rintro ⟨hv, he⟩ (v | e)
      · exact hv v
      · exact he e
  have hrow : ∀ row : {p : V × Finset V // p.1 ∈ p.2 ∧ Maximal G.IsClique (p.2 : Set V)},
      ((treeConeMatrix G).map (Int.cast : ℤ → ℝ) *ᵥ z) row =
        (∑ u ∈ row.1.2, edgeVal z row.1.1 u) - z (.inl row.1.1) := by
    rintro ⟨⟨v, K⟩, hvK, hKmax⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Fintype.sum_sum_type]
    have hv : ∑ x : V, ((treeConeMatrix G ⟨⟨v, K⟩, hvK, hKmax⟩ (.inl x) : ℤ) : ℝ) * z (.inl x) =
        -z (.inl v) := by
      simp [treeConeMatrix]
    have hKsub : ∀ u ∈ K, u ≠ v → G.Adj v u := fun u hu hne ↦ hKmax.prop hvK hu hne.symm
    have he : ∑ e : G.edgeSet,
        ((treeConeMatrix G ⟨⟨v, K⟩, hvK, hKmax⟩ (.inr e) : ℤ) : ℝ) * z (.inr e) =
        ∑ u ∈ K, edgeVal z v u := by
      have h1 : ∀ e : G.edgeSet,
          ((treeConeMatrix G ⟨⟨v, K⟩, hvK, hKmax⟩ (.inr e) : ℤ) : ℝ) * z (.inr e) =
            if ∃ u ∈ K, e.1 = s(v, u) then z (.inr e) else 0 := by
        intro e
        simp only [treeConeMatrix, Matrix.of_apply]
        split_ifs <;> simp
      simp_rw [h1]
      rw [← Finset.sum_filter, ← Finset.sum_erase_add _ _ hvK,
        edgeVal_of_not_adj _ (G.loopless.irrefl v), add_zero]
      symm
      refine Finset.sum_bij (fun u hu ↦
          ⟨s(v, u), hKsub u (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu)⟩) ?_ ?_ ?_ ?_
      · intro u hu
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ⟨u, Finset.mem_of_mem_erase hu, rfl⟩⟩
      · intro u₁ _ u₂ _ h
        have h' : s(v, u₁) = s(v, u₂) := congrArg Subtype.val h
        rw [Sym2.eq_iff] at h'
        rcases h' with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      · rintro ⟨e, he⟩ hmem
        obtain ⟨_, u, huK, rfl⟩ := Finset.mem_filter.mp hmem
        have huv : u ≠ v := (G.ne_of_adj he).symm
        exact ⟨u, Finset.mem_erase.mpr ⟨huv, huK⟩, rfl⟩
      · intro u hu
        exact edgeVal_of_adj z (hKsub u (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu))
    rw [hv, he]
    ring
  constructor
  · rintro ⟨hv, he, hcl⟩
    refine ⟨hnonneg.mpr ⟨hv, he⟩, ?_⟩
    rintro ⟨⟨v, K⟩, hvK, hKmax⟩
    simp only [Pi.zero_apply]
    rw [hrow ⟨⟨v, K⟩, hvK, hKmax⟩]
    dsimp only
    linarith [hcl v K hvK hKmax]
  · rintro ⟨h0, hM⟩
    obtain ⟨hv, he⟩ := hnonneg.mp h0
    refine ⟨hv, he, fun v K hvK hKmax ↦ ?_⟩
    have hle := hM ⟨⟨v, K⟩, hvK, hKmax⟩
    simp only [Pi.zero_apply] at hle
    rw [hrow ⟨⟨v, K⟩, hvK, hKmax⟩] at hle
    dsimp only at hle
    linarith

private theorem intToReal_extIncidenceInt {V : Type*} (G : SimpleGraph V) (W : Finset V) :
    intToReal (extIncidenceInt G W) = extIncidence G W := by
  classical
  funext idx
  cases idx with
  | inl v => rw [intToReal_apply, extIncidenceInt_inl, extIncidence_inl]; split_ifs <;> simp
  | inr e => rw [intToReal_apply, extIncidenceInt_inr, extIncidence_inr]; split_ifs <;> simp

/-- **Theorem 1.1** (`the:Hilbertbasistree`, `main.tex:298-300`):
The extended incidence vectors of induced trees of a chordal graph `G` form a Hilbert basis
of the cone `𝒞_T(G)`. -/
theorem hilbertBasis_treeCone {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.IsChordal) :
    IsHilbertBasisOf (inducedTreeIntVectors G) (treeCone G) := by
  classical
  have := Fintype.ofFinite V
  rw [treeCone_eq_matrix G]
  refine isHilbertBasisOf_nonneg_rationalCone (treeConeMatrix G) (inducedTreeIntVectors G) ?_ ?_
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨W, hW, rfl⟩ := mem_inducedTreeIntVectors_iff.mp hw
    rw [← treeCone_eq_matrix G, intToReal_extIncidenceInt]
    exact extIncidence_mem_treeCone hW
  · intro z hz0 hAz
    refine int_treeCone_isIntConeComb_aux (Fintype.card V) G rfl hG z ?_
    rw [treeCone_eq_matrix G]
    refine ⟨fun i ↦ ?_, fun r ↦ ?_⟩
    · simp only [Pi.zero_apply, intToReal_apply]
      exact_mod_cast hz0 i
    · simp only [Pi.zero_apply]
      have hcast : ((treeConeMatrix G *ᵥ z) r : ℝ) =
          ((treeConeMatrix G).map (Int.cast : ℤ → ℝ) *ᵥ intToReal z) r := by
        simp [Matrix.mulVec, dotProduct, intToReal_apply]
      rw [← hcast]
      have hr : (treeConeMatrix G *ᵥ z) r ≤ 0 := hAz r
      exact_mod_cast hr

/-- **Corollary 1.2** (`the:IDPtree`, `main.tex:361-363`):
The induced tree polytope of a chordal graph has the integer decomposition property (IDP). -/
theorem hasIDP_inducedTreePolytope {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.IsChordal) :
    HasIDP (inducedTreePolytope G) := by
  have : Fintype V := Fintype.ofFinite V
  rw [inducedTreePolytope_eq, inducedTreeVectors_eq]
  refine hasIDP_convexHull_of_hilbertBasis (hilbertBasis_treeCone hG) (eulerLinearMap G) ?_
  intro w hw
  obtain ⟨W, hW, rfl⟩ := mem_inducedTreeIntVectors_iff.mp hw
  rw [intToReal_extIncidenceInt]
  exact eulerFunctional_extIncidence_of_isInducedTree hW

/-! ### Non-Chordal Hole Ray (Shared by Section 1 and Section 2) -/

/-- For any simple graph `G`, `𝒞_P(G) ⊆ 𝒞_T(G)`. -/
theorem pathCone_subset_treeCone {V : Type*} [Fintype V] (G : SimpleGraph V) :
    pathCone G ⊆ treeCone G := by
  classical
  intro z hz
  obtain ⟨hzv, hze, hcl⟩ := mem_pathCone_iff.mp hz
  rw [mem_treeCone_iff]
  refine ⟨hzv, hze, fun v K hvK hKmax ↦ ?_⟩
  let K' : Finset V := K.erase v
  have hK'sub : (K' : Set V) ⊆ G.neighborSet v := by
    intro u hu
    obtain ⟨huv, huK⟩ := Finset.mem_erase.mp hu
    exact hKmax.prop hvK huK huv.symm
  have hK'cl : G.IsClique (K' : Set V) :=
    hKmax.prop.subset (Finset.coe_subset.mpr (Finset.erase_subset v K))
  have hineq := hcl v K' hK'sub hK'cl
  rw [pathInequalityLHS_eq] at hineq
  have hC0 : 0 ≤ ∑ u ∈ commonNeighborsFinset G (insert v (K' : Set V)), edgeVal z v u :=
    Finset.sum_nonneg fun u _ ↦ edgeVal_nonneg hze v u
  have hsum_eq : ∑ u ∈ K, edgeVal z v u = ∑ u ∈ K', edgeVal z v u := by
    rw [← Finset.sum_erase_add _ _ hvK, edgeVal_of_not_adj _ (G.loopless.irrefl v), add_zero]
  linarith

/-- For any non-chordal finite graph `G`, there exists a nonzero vector `r ∈ 𝒞_P(G)` supported
on a hole of `G` with `eulerFunctional G r = 0` and an anchor vertex `v₀` such that
`ξ^{{v₀}} + t • r ∈ 𝒫(G) ⊆ 𝒯(G)` for all `t ≥ 0`. In particular, neither `𝒫(G)` nor `𝒯(G)`
is bounded (nor contained in `[0, 1]^{V ⊕ E(G)}`). -/
theorem exists_ray_mem_pathPolytopeSystem_of_not_isChordal {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hnc : ¬ G.IsChordal) :
    ∃ (v₀ : V) (r : ExtVec G), r ≠ 0 ∧ r (.inl v₀) = 1 ∧
      ∀ t : ℝ, 0 ≤ t → extIncidence G {v₀} + t • r ∈ pathPolytopeSystem G := by
  classical
  rw [SimpleGraph.isChordal_iff_forall_isEmpty_cycleGraph_embedding] at hnc
  push Not at hnc
  obtain ⟨m, hm, ⟨f⟩⟩ := hnc
  have hm0 : 0 < m := by omega
  have : NeZero m := ⟨by omega⟩
  let i₀ : Fin m := ⟨0, hm0⟩
  let H : Finset V := Finset.univ.image f
  let r : ExtVec G := fun idx ↦
    match idx with
    | .inl x => if x ∈ H then 1 else 0
    | .inr e => if ∃ i : Fin m, e.1 = s(f i, f (i + 1)) then 1 else 0
  have hr_ne : r ≠ 0 := by
    intro h
    have h0 := congrFun h (.inl (f i₀))
    have hmem : f i₀ ∈ H := Finset.mem_image_of_mem f (Finset.mem_univ i₀)
    simp [r, hmem] at h0
  have hr_v0 : r (.inl (f i₀)) = 1 := by
    have hmem : f i₀ ∈ H := Finset.mem_image_of_mem f (Finset.mem_univ i₀)
    simp [r, hmem]
  have hfin_add_ne : ∀ (k : ℕ) (_ : 0 < k) (hkm : k < m) (x : Fin m), x + ⟨k, hkm⟩ ≠ x := by
    intro k hk0 hkm x h
    have hv : (x.val + k) % m = x.val := by
      have := congrArg Fin.val h
      simpa [Fin.val_add] using this
    by_cases hlt : x.val + k < m
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have hlt2 : x.val + k - m < m := by omega
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2] at hv
      omega
  have hr_euler : eulerFunctional G r = 0 := by
    rw [eulerFunctional_eq]
    have hv : ∑ v : V, r (.inl v) = (m : ℝ) := by
      have hcardH : H.card = m := by
        rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
      simp [r, hcardH]
    have hcyc_adj : ∀ i : Fin m, G.Adj (f i) (f (i + 1)) := fun i ↦
      f.map_rel_iff.mpr (TauCeti.cycleGraph_adj_add_one (by omega) i)
    have he : ∑ e : G.edgeSet, r (.inr e) = (m : ℝ) := by
      have h1 : ∑ e : G.edgeSet, r (.inr e) =
          ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ ∃ i : Fin m, e.1 = s(f i, f (i + 1))),
            (1 : ℝ) := by
        rw [← Finset.sum_filter]
      rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcardE : (Finset.univ.filter
          (fun e : G.edgeSet ↦ ∃ i : Fin m, e.1 = s(f i, f (i + 1)))).card = m := by
        calc (Finset.univ.filter
              (fun e : G.edgeSet ↦ ∃ i : Fin m, e.1 = s(f i, f (i + 1)))).card
            = (Finset.univ : Finset (Fin m)).card := by
              symm
              refine Finset.card_bij (fun (i : Fin m) _ ↦ ⟨s(f i, f (i + 1)), hcyc_adj i⟩)
                ?_ ?_ ?_
              · intro i _
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, rfl⟩⟩
              · intro i _ j _ heq
                have hpair : s(f i, f (i + 1)) = s(f j, f (j + 1)) := congrArg Subtype.val heq
                rw [Sym2.eq_iff] at hpair
                rcases hpair with ⟨h1, _⟩ | ⟨h1, h2⟩
                · exact f.injective h1
                · exfalso
                  have hi1 : i = j + 1 := f.injective h1
                  have hi2 : i + 1 = j := f.injective h2
                  have hjj : j + ⟨2, by omega⟩ = j := by
                    have h12 : (1 : Fin m) + 1 = ⟨2, by omega⟩ := by
                      apply Fin.ext
                      simp [Fin.val_add,
                        Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt (by omega : 2 < m)]
                    rw [← h12, ← add_assoc, ← hi1, hi2]
                  exact hfin_add_ne 2 (by omega) (by omega) j hjj
              · rintro ⟨e, he⟩ hmem
                obtain ⟨_, i, rfl⟩ := Finset.mem_filter.mp hmem
                exact ⟨i, Finset.mem_univ i, rfl⟩
          _ = m := by simp
      rw [hcardE]
    rw [hv, he, sub_self]
  -- Check that `r ∈ 𝒞_P(G)`
  have hr_mem : r ∈ pathCone G := by
    rw [mem_pathCone_iff]
    refine ⟨fun v ↦ ?_, fun e ↦ ?_, fun w K hKsub hKcl ↦ ?_⟩
    · simp only [r]; split_ifs <;> norm_num
    · simp only [r]; split_ifs <;> norm_num
    · rw [pathInequalityLHS_eq]
      by_cases hwH : w ∈ H
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hwH
        have hrw : r (.inl (f i)) = 1 := by simp [r, hwH]
        rw [hrw, mul_one]
        -- The only edges incident to `f i` with `r = 1` go to `f (i - 1)` and `f (i + 1)`
        have hinc : ∀ u : V, edgeVal r (f i) u =
            if u = f (i - 1) ∨ u = f (i + 1) then 1 else 0 := by
          intro u
          by_cases hadj : G.Adj (f i) u
          · rw [edgeVal_of_adj _ hadj]
            simp only [r]
            have hiff : (∃ j : Fin m, s(f i, u) = s(f j, f (j + 1))) ↔
                u = f (i - 1) ∨ u = f (i + 1) := by
              constructor
              · rintro ⟨j, hj⟩
                rw [Sym2.eq_iff] at hj
                rcases hj with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
                · right; rw [f.injective h1]
                · left
                  have hji : i = j + 1 := f.injective h1
                  rw [hji, add_sub_cancel_right]
              · rintro (rfl | rfl)
                · exact ⟨i - 1, by simp [Sym2.eq_swap]⟩
                · exact ⟨i, rfl⟩
            by_cases hu : u = f (i - 1) ∨ u = f (i + 1)
            · have h1 := hiff.mpr hu
              simp only [hu, h1, ite_true]
            · have h1 := mt hiff.mp hu
              simp only [hu, h1, ite_false]
          · rw [edgeVal_of_not_adj _ hadj]
            have hne : ¬ (u = f (i - 1) ∨ u = f (i + 1)) := by
              rintro (rfl | rfl)
              · have hadj2 : (cycleGraph m).Adj i (i - 1) := by
                  have h := (TauCeti.cycleGraph_adj_add_one (by omega : 3 ≤ m) (i - 1)).symm
                  simpa [sub_add_cancel] using h
                exact hadj (f.map_rel_iff.mpr hadj2)
              · exact hadj (f.map_rel_iff.mpr (TauCeti.cycleGraph_adj_add_one (by omega) i))
            simp only [hne, ite_false]
        -- Crucially, `f (i - 1)` and `f (i + 1)` are non-adjacent in `G` (since `m ≥ 4`)
        have hnot_adj : ¬ G.Adj (f (i - 1)) (f (i + 1)) := by
          intro h
          have hc := f.map_rel_iff.mp h
          rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hc with h1 | h1
          · rw [sub_add_cancel] at h1
            have h1eq : (1 : Fin m) = ⟨1, by omega⟩ :=
              Fin.ext (by rw [Fin.val_one' m, Nat.mod_eq_of_lt (by omega : 1 < m)])
            exact hfin_add_ne 1 (by omega) (by omega) i (h1eq ▸ h1)
          · have h3eq : (i - 1) + ⟨3, by omega⟩ = i - 1 := by
              have h111 : (1 : Fin m) + 1 + 1 = ⟨3, by omega⟩ := by
                apply Fin.ext
                simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m),
                  Nat.mod_eq_of_lt (by omega : 2 < m), Nat.mod_eq_of_lt (by omega : 3 < m)]
              rw [← h111, ← add_assoc, ← add_assoc, sub_add_cancel, ← h1]
            exact hfin_add_ne 3 (by omega) (by omega) (i - 1) h3eq
        have hne_i : i - 1 ≠ i + 1 := by
          intro heq
          have h2eq : (i - 1) + ⟨2, by omega⟩ = i - 1 := by
            have h11 : (1 : Fin m) + 1 = ⟨2, by omega⟩ := by
              apply Fin.ext
              simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m),
                Nat.mod_eq_of_lt (by omega : 2 < m)]
            rw [← h11, ← add_assoc, sub_add_cancel, ← heq]
          exact hfin_add_ne 2 (by omega) (by omega) (i - 1) h2eq
        have hne_nb : f (i - 1) ≠ f (i + 1) := fun h ↦ hne_i (f.injective h)
        -- Helper: sum of `edgeVal r (f i) u` over any `S : Finset V` is `#(S ∩ {f(i-1), f(i+1)})`
        have hsum_S : ∀ S : Finset V, ∑ u ∈ S, edgeVal r (f i) u =
            (if f (i - 1) ∈ S then (1 : ℝ) else 0) + (if f (i + 1) ∈ S then 1 else 0) := by
          intro S
          simp_rw [hinc]
          have hsplit : ∀ u : V, (if u = f (i - 1) ∨ u = f (i + 1) then (1 : ℝ) else 0) =
              (if u = f (i - 1) then 1 else 0) + (if u = f (i + 1) then 1 else 0) := by
            intro u
            by_cases h1 : u = f (i - 1)
            · subst h1; simp [hne_nb]
            · by_cases h2 : u = f (i + 1) <;> simp [h1, h2, hne_i.symm]
          simp_rw [hsplit]
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        rw [hsum_S, hsum_S]
        have hnot_both_K : ¬ (f (i - 1) ∈ K ∧ f (i + 1) ∈ K) := fun ⟨h1, h2⟩ ↦
          hnot_adj (hKcl h1 h2 hne_nb)
        have hnot_K_C1 : f (i - 1) ∈ K → f (i + 1) ∉ commonNeighborsFinset G (insert (f i) K) := by
          intro h1 h2
          rw [mem_commonNeighborsFinset_iff, mem_commonNeighbors_iff] at h2
          exact hnot_adj (h2.2 (f (i - 1)) (Set.mem_insert_of_mem _ h1)).symm
        have hnot_K_C2 : f (i + 1) ∈ K → f (i - 1) ∉ commonNeighborsFinset G (insert (f i) K) := by
          intro h1 h2
          rw [mem_commonNeighborsFinset_iff, mem_commonNeighbors_iff] at h2
          exact hnot_adj (h2.2 (f (i + 1)) (Set.mem_insert_of_mem _ h1))
        have hdisj1 : f (i - 1) ∈ K → f (i - 1) ∉ commonNeighborsFinset G (insert (f i) K) := by
          intro h1 h2
          rw [mem_commonNeighborsFinset_iff, mem_commonNeighbors_iff] at h2
          exact h2.1 (Set.mem_insert_of_mem _ h1)
        have hdisj2 : f (i + 1) ∈ K → f (i + 1) ∉ commonNeighborsFinset G (insert (f i) K) := by
          intro h1 h2
          rw [mem_commonNeighborsFinset_iff, mem_commonNeighbors_iff] at h2
          exact h2.1 (Set.mem_insert_of_mem _ h1)
        by_cases h1 : f (i - 1) ∈ K <;> by_cases h2 : f (i + 1) ∈ K
        · exact absurd ⟨h1, h2⟩ hnot_both_K
        · simp [h1, h2, hdisj1 h1, hnot_K_C1 h1]
        · simp [h1, h2, hdisj2 h2, hnot_K_C2 h2]
        · by_cases c1 : f (i - 1) ∈ commonNeighborsFinset G (insert (f i) K) <;>
          by_cases c2 : f (i + 1) ∈ commonNeighborsFinset G (insert (f i) K) <;>
            (simp only [h1, h2, c1, c2, ite_true, ite_false]; norm_num)
      · -- `w ∉ H`: `r (.inl w) = 0` and all incident edges have `r = 0`
        have hrw : r (.inl w) = 0 := by simp [r, hwH]
        have hzero : ∀ u : V, edgeVal r w u = 0 := by
          intro u
          by_cases hadj : G.Adj w u
          · rw [edgeVal_of_adj _ hadj]
            simp only [r]
            have hno : ¬ ∃ i : Fin m, s(w, u) = s(f i, f (i + 1)) := by
              rintro ⟨i, hi⟩
              rw [Sym2.eq_iff] at hi
              rcases hi with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact hwH (Finset.mem_image_of_mem f (Finset.mem_univ i))
              · exact hwH (Finset.mem_image_of_mem f (Finset.mem_univ (i + 1)))
            simp only [hno, ite_false]
          · exact edgeVal_of_not_adj _ hadj
        simp [hrw, hzero]
  -- Also `ξ^{f i₀} ∈ pathCone G` (trivially: all edges are `0`, `x ≥ 0`)
  have hsing_mem : extIncidence G {f i₀} ∈ pathCone G := by
    rw [mem_pathCone_iff]
    refine ⟨fun v ↦ by rcases extIncidence_binary G {f i₀} (.inl v) with h | h <;> linarith,
      fun e ↦ by rcases extIncidence_binary G {f i₀} (.inr e) with h | h <;> linarith,
      fun w K _ _ ↦ ?_⟩
    rw [pathInequalityLHS_eq]
    have h0 : ∀ u : V, edgeVal (extIncidence G {f i₀}) w u = 0 := fun u ↦
      edgeVal_extIncidence_of_not fun ⟨hadj, hw, hu⟩ ↦
        G.ne_of_adj hadj ((Finset.mem_singleton.mp hw).trans (Finset.mem_singleton.mp hu).symm)
    simp only [h0, Finset.sum_const_zero, mul_zero, add_zero]
    have hx0 : 0 ≤ extIncidence G {f i₀} (.inl w) := by
      rcases extIncidence_binary G {f i₀} (.inl w) with h | h <;> linarith
    linarith
  refine ⟨f i₀, r, hr_ne, hr_v0, fun t ht ↦ ?_⟩
  rw [mem_pathPolytopeSystem_iff]
  refine ⟨?_, ?_⟩
  · rw [mem_pathCone_iff]
    obtain ⟨hv1, he1, hc1⟩ := mem_pathCone_iff.mp hsing_mem
    obtain ⟨hv2, he2, hc2⟩ := mem_pathCone_iff.mp hr_mem
    refine ⟨fun v ↦ add_nonneg (hv1 v) (mul_nonneg ht (hv2 v)),
      fun e ↦ add_nonneg (he1 e) (mul_nonneg ht (he2 e)),
      fun w K hKsub hKcl ↦ ?_⟩
    rw [pathInequalityLHS_eq]
    simp only [edgeVal_add, edgeVal_smul, Finset.sum_add_distrib, ← Finset.mul_sum,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := hc1 w K hKsub hKcl
    have h2 := hc2 w K hKsub hKcl
    rw [pathInequalityLHS_eq] at h1 h2
    nlinarith
  · rw [eulerFunctional_add, eulerFunctional_smul, hr_euler, mul_zero, add_zero]
    exact eulerFunctional_extIncidence_of_isInducedTree (isInducedTree_singleton G (f i₀))

/-! ### Theorem 1.3 and Corollary 1.4 -/

/-- When `G` is chordal, `𝒯(G)` equals the induced tree polytope `conv {ξ^W : W induced tree}`. -/
theorem treePolytopeSystem_eq_inducedTreePolytope {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsChordal) : treePolytopeSystem G = inducedTreePolytope G := by
  have hcone : treeCone G = conicHull (inducedTreeVectors G) := by
    rw [inducedTreeVectors_eq]
    exact (isHilbertBasisOf_iff.mp (hilbertBasis_treeCone hG)).2.1.symm
  rw [inducedTreePolytope_eq]
  ext z
  rw [mem_treePolytopeSystem_iff, hcone]
  have hslice := conicHull_inter_hyperplane_eq_convexHull (inducedTreeVectors G)
    (eulerLinearMap G) (by
      intro v hv
      obtain ⟨W, hW, rfl⟩ := mem_inducedTreeVectors_iff.mp hv
      exact eulerFunctional_extIncidence_of_isInducedTree hW)
  simpa [eulerLinearMap] using (Set.ext_iff.mp hslice z)

/-- **Theorem 1.3** (`the:inducedPathChordal`, `main.tex:408-410`):
A finite graph `G` is chordal if and only if `𝒯(G)` is a binary polytope. -/
theorem isChordal_iff_isBinaryPolytope_treePolytopeSystem {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    G.IsChordal ↔ IsBinaryPolytope (treePolytopeSystem G) := by
  classical
  constructor
  · intro hG
    rw [treePolytopeSystem_eq_inducedTreePolytope hG, inducedTreePolytope_eq]
    refine isBinaryPolytope_convexHull_of_binary ?_
    intro v hv
    obtain ⟨W, _, rfl⟩ := mem_inducedTreeVectors_iff.mp hv
    exact isBinaryVec_iff.mpr (extIncidence_binary G W)
  · intro hbin
    by_contra hnc
    obtain ⟨v₀, r, hr_ne, _, hray⟩ := exists_ray_mem_pathPolytopeSystem_of_not_isChordal hnc
    exact not_isBinaryPolytope_of_ray hr_ne (fun t ht ↦ by
      have h := hray t ht
      rw [mem_pathPolytopeSystem_iff] at h
      exact mem_treePolytopeSystem_iff.mpr ⟨pathCone_subset_treeCone G h.1, h.2⟩) hbin

/-- **Corollary 1.4, part 1** (`main.tex:429-431`):
The induced tree polytope of a finite graph `G` equals `𝒯(G)` if and only if `G` is chordal. -/
theorem inducedTreePolytope_eq_treePolytopeSystem_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    inducedTreePolytope G = treePolytopeSystem G ↔ G.IsChordal := by
  classical
  constructor
  · intro heq
    rw [isChordal_iff_isBinaryPolytope_treePolytopeSystem G, ← heq, inducedTreePolytope_eq]
    refine isBinaryPolytope_convexHull_of_binary ?_
    intro v hv
    obtain ⟨W, _, rfl⟩ := mem_inducedTreeVectors_iff.mp hv
    exact isBinaryVec_iff.mpr (extIncidence_binary G W)
  · intro hG
    exact (treePolytopeSystem_eq_inducedTreePolytope hG).symm

/-! ### Maximal Clique Count in Chordal Graphs -/

/-- A nonempty chordal graph on `n` vertices has at most `n` maximal cliques. -/
theorem card_maximalCliquesFinset_le_card_of_isChordal {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hG : G.IsChordal) :
    G.maximalCliquesFinset.card ≤ Fintype.card V := by
  classical
  obtain ⟨σ, hσ⟩ := (SimpleGraph.isChordal_iff_exists_isPerfectElimination (G := G)).mp hG
  let fwdClique (i : Fin (Fintype.card V)) : Finset V :=
    insert (σ i) (Finset.univ.filter fun u ↦ i < σ.symm u ∧ G.Adj (σ i) u)
  have hsub : G.maximalCliquesFinset ⊆ Finset.univ.image fwdClique := by
    intro K hK
    have hKmax : Maximal G.IsClique (K : Set V) :=
      SimpleGraph.maximal_isClique_of_mem_maximalCliquesFinset hK
    have hKne : K.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      subst hempty
      obtain ⟨v⟩ := ‹Nonempty V›
      have hsub' := hKmax.le_of_ge (SimpleGraph.isClique_singleton v) (by simp)
      exact Finset.notMem_empty v (hsub' (Set.mem_singleton v))
    obtain ⟨u₀, hu₀K, hu₀min⟩ := Finset.exists_min_image K σ.symm hKne
    let i₀ := σ.symm u₀
    have hK_eq : K = fwdClique i₀ := by
      have hK_sub : K ⊆ fwdClique i₀ := by
        intro u huK
        by_cases hu : u = u₀
        · subst hu
          simp [fwdClique, i₀]
        · have hle : i₀ ≤ σ.symm u := hu₀min u huK
          have hne : i₀ ≠ σ.symm u := fun h ↦ hu (σ.symm.injective h.symm)
          have hlt : i₀ < σ.symm u := lt_of_le_of_ne hle hne
          have hadj : G.Adj (σ i₀) u := by
            simpa [i₀] using hKmax.prop hu₀K huK (Ne.symm hu)
          exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hadj⟩)
      have hfwd_cl : G.IsClique (fwdClique i₀ : Set V) := by
        intro a ha b hb hab
        simp only [fwdClique, Finset.coe_insert, Finset.coe_filter, Set.mem_insert_iff,
          Set.mem_ofPred_eq, Finset.mem_univ, true_and] at ha hb
        rcases ha with rfl | ⟨hai, hadja⟩ <;> rcases hb with rfl | ⟨hbi, hadjb⟩
        · exact absurd rfl hab
        · exact hadjb
        · exact hadja.symm
        · have hne' : σ.symm a ≠ σ.symm b := fun h ↦ hab (σ.symm.injective h)
          have := hσ hai hbi hne' (by simpa using hadja) (by simpa using hadjb)
          simpa using this
      exact Finset.coe_injective (Set.Subset.antisymm (Finset.coe_subset.mpr hK_sub)
        (hKmax.le_of_ge hfwd_cl (Finset.coe_subset.mpr hK_sub)))
    exact Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, hK_eq.symm⟩
  calc G.maximalCliquesFinset.card
      ≤ (Finset.univ.image fwdClique).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin (Fintype.card V))).card := Finset.card_image_le
    _ = Fintype.card V := by simp

end Papers.arxiv_2512_08554
