module

/- Source paper attribution (adapted work):
   Adapted from: Zichao Dong, Jun Gao, Hong Liu, "Bipartite Turán problems via graph gluing",
   arXiv:2501.12953, https://arxiv.org/abs/2501.12953 (DOI: https://doi.org/10.1112/blms.70243).
   Copyright © 2025 Zichao Dong, Jun Gao, Hong Liu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2501_12953.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2501_12953.BasicLemmas

/-!
# Key Dense-Bipartite Gluing Lemma and Shared Structural Helpers

This module establishes the acyclicity of single-vertex gluing, shared bipartite and extremal
helper lemmas, and the key dense-bipartite gluing lemma (`\label{lem:key}` and `\label{cl:X}`)
from Section 2 of Zichao Dong, Jun Gao, and Hong Liu, *Bipartite Turán problems via graph gluing*
(`arXiv:2501.12953`).

## Main declarations

- `SimpleGraph.vertexGlue_isAcyclic`: gluing two acyclic simple graphs at a single vertex yields
  an acyclic graph.
- `SimpleGraph.exists_copy_vertexGlue_of_dense_bipartite`: key dense-bipartite gluing lemma
  combining minimum-degree peeling, `1/4`-good bipartitions, and greedy copy extraction.
- Shared bipartite and extremal helpers used by `GluingMain`:
  `SimpleGraph.mapVal`, `SimpleGraph.mem_mapVal_iff`, `SimpleGraph.val_mem_mapVal_iff`,
  `SimpleGraph.card_edgeFinset_between_eq_sum`, `SimpleGraph.card_edgeFinset_le_sq`,
  `SimpleGraph.card_edgeFinset_between_induce_eq`,
  `SimpleGraph.card_edgeFinset_induce_union_eq_between`,
  `SimpleGraph.bipartiteSumEquiv`,
  `SimpleGraph.extremalNumber_two_mul_le_two_mul_bipartiteExtremalNumber`,
  `SimpleGraph.le_two_mul_bipartiteExtremalNumber`,
  `SimpleGraph.extend_bipartite_copy`,
  `SimpleGraph.extremalNumber_mono_left_of_card_le`,
  `SimpleGraph.exists_even_induced_subgraph_ge_half`,
  `SimpleGraph.extremalNumber_vertexGlue_le_of_isAcyclic`.

## Source correspondence

Corresponds to `turan_merge_arxiv.tex` (`arXiv:2501.12953`),
Section 2 (`\label{sec:glue}`, lines 201–320): `\label{lem:key}` and `\label{cl:X}`
(`exists_copy_vertexGlue_of_dense_bipartite`).
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2501_12953

/-! ### 1. Acyclicity of Vertex Gluing -/

section VertexGlueAcyclic

private lemma walk_lift_of_embedding {V W : Type*} {G : SimpleGraph V} {K : SimpleGraph W}
    (e : G ↪g K) {a b : W} (p : K.Walk a b) (hp : ∀ z ∈ p.support, z ∈ Set.range e) :
    ∀ {x y : V} (hx : e x = a) (hy : e y = b),
      ∃ q : G.Walk x y, q.map e.toHom = p.copy hx.symm hy.symm := by
  induction p with
  | nil =>
    intro x y hx hy
    obtain rfl : x = y := e.injective (hx.trans hy.symm)
    subst hx; exact ⟨.nil, rfl⟩
  | @cons a b c hab p' ih =>
    intro x y hx hy
    obtain ⟨b₁, hb₁⟩ := hp b (by simp [Walk.support_cons])
    obtain ⟨q', hq'⟩ := ih (fun z hz ↦ hp z (by simp [Walk.support_cons, hz])) hb₁ hy
    have hadj : G.Adj x b₁ := e.map_rel_iff.mp (by rw [hx, hb₁]; exact hab)
    subst hx hb₁ hy
    exact ⟨Walk.cons hadj q', by simpa [Walk.map_cons] using hq'⟩

private lemma walk_stay_in_set {V : Type*} {G : SimpleGraph V} {S : Set V} {c : V}
    (hstep : ∀ z w, z ∈ S → z ≠ c → G.Adj z w → w ∈ S) {a b : V} (p : G.Walk a b)
    (ha : a ∈ S) (havoid : ∀ w ∈ p.support.dropLast, w ≠ c) : ∀ w ∈ p.support, w ∈ S := by
  induction p with
  | nil => intro w hw; simp only [Walk.support_nil, List.mem_singleton] at hw; exact hw ▸ ha
  | @cons x y z hxy p' ih =>
    have hdrop : (Walk.cons hxy p').support.dropLast = x :: p'.support.dropLast := by
      rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil p')]
    have hy : y ∈ S := hstep x y ha (havoid x (by rw [hdrop]; exact List.mem_cons_self ..)) hxy
    have havoid' : ∀ w ∈ p'.support.dropLast, w ≠ c :=
      fun w hw ↦ havoid w (by rw [hdrop]; exact List.mem_cons_of_mem x hw)
    intro w hw
    rcases List.mem_cons.mp (Walk.support_cons .. ▸ hw) with rfl | hw'
    · exact ha
    · exact ih hy havoid' w hw'

private lemma isCycle_of_map_embedding {V W : Type*} {G : SimpleGraph V} {K : SimpleGraph W}
    (e : G ↪g K) {x : V} {q : G.Walk x x} (hq : (q.map e.toHom).IsCycle) : q.IsCycle :=
  ⟨⟨⟨List.Nodup.of_map _ (Walk.edges_map .. ▸ hq.edges_nodup)⟩,
    fun hnil ↦ hq.ne_nil (by simp [hnil])⟩,
    List.Nodup.of_map _ (List.map_tail .. ▸ Walk.support_map .. ▸ hq.support_nodup)⟩

/-- Gluing two acyclic simple graphs at a single vertex yields an acyclic graph. -/
theorem vertexGlue_isAcyclic {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    {u : V₁} {v : V₂} (h₁ : H₁.IsAcyclic) (h₂ : H₂.IsAcyclic) :
    (vertexGlue H₁ H₂ u v).IsAcyclic := by
  intro x p hp
  let φ := vertexGlueIso H₁ H₂ u v
  let c := gluingInl φ u
  have hc_inr : c = gluingInr φ v := vertexGlue_inl_center_eq_inr_center H₁ H₂ u v
  have hstepL : ∀ z w, z ∈ Set.range (gluingInl φ) → z ≠ c →
      (vertexGlue H₁ H₂ u v).Adj z w → w ∈ Set.range (gluingInl φ) := by
    rintro _ w ⟨a, rfl⟩ hne hadj
    rcases gluingVertex_eq_inl_or_inr φ w with ⟨a', rfl⟩ | ⟨b', rfl⟩
    · exact ⟨a', rfl⟩
    · rcases (vertexGlue_adj_inl_inr a b').mp hadj with ⟨h, _⟩ | ⟨hbv, _⟩
      · exact (hne (congrArg _ h)).elim
      · exact ⟨u, by rw [hbv]; exact hc_inr⟩
  have hstepR : ∀ z w, z ∈ Set.range (gluingInr φ) → z ≠ c →
      (vertexGlue H₁ H₂ u v).Adj z w → w ∈ Set.range (gluingInr φ) := by
    rintro _ w ⟨b, rfl⟩ hne hadj
    rcases gluingVertex_eq_inl_or_inr φ w with ⟨a', rfl⟩ | ⟨b', rfl⟩
    · rcases (vertexGlue_adj_inr_inl b a').mp hadj with ⟨hau, _⟩ | ⟨h, _⟩
      · exact ⟨v, by rw [hau, vertexGlue_inl_center_eq_inr_center]⟩
      · exact (hne (by rw [h, ← hc_inr])).elim
    · exact ⟨b', rfl⟩
  have hcontra : ∀ {z} (q : (vertexGlue H₁ H₂ u v).Walk z z), q.IsCycle →
      (∀ w ∈ q.support, w ∈ Set.range (gluingInl φ)) ∨
      (∀ w ∈ q.support, w ∈ Set.range (gluingInr φ)) → False := by
    intro z q hq hside
    rcases hside with hL | hR
    · obtain ⟨a, rfl⟩ := hL z q.start_mem_support
      obtain ⟨q₁, hq₁⟩ := walk_lift_of_embedding (vertexGlueInlEmb H₁ H₂ u v) q hL rfl rfl
      exact h₁ q₁ (isCycle_of_map_embedding (vertexGlueInlEmb H₁ H₂ u v) (hq₁ ▸ hq))
    · obtain ⟨b, rfl⟩ := hR z q.start_mem_support
      obtain ⟨q₂, hq₂⟩ := walk_lift_of_embedding (vertexGlueInrEmb H₁ H₂ u v) q hR rfl rfl
      exact h₂ q₂ (isCycle_of_map_embedding (vertexGlueInrEmb H₁ H₂ u v) (hq₂ ▸ hq))
  classical
  by_cases hc : c ∈ p.support
  · have hp' : (p.rotate c hc).IsCycle := (Walk.isCycle_rotate hc).mpr hp
    cases hrot : p.rotate c hc with
    | nil => exact hp'.ne_nil hrot
    | @cons _ y _ hcy r =>
      rw [hrot] at hp'
      have hnd : r.support.Nodup := by simpa [Walk.support_cons] using hp'.support_nodup
      have havoid : ∀ w ∈ r.support.dropLast, w ≠ c := fun w hw hwc ↦ by
        subst hwc
        have hconcat := List.dropLast_append_getLast (Walk.support_ne_nil r)
        rw [← hconcat, r.getLast_support, List.nodup_append] at hnd
        exact hnd.2.2 c hw c (List.mem_singleton_self c) rfl
      rcases gluingVertex_eq_inl_or_inr φ y with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact hcontra (.cons hcy r) hp' (Or.inl fun w hw ↦
          (List.mem_cons.mp (Walk.support_cons .. ▸ hw)).elim (fun h ↦ ⟨u, h.symm⟩)
            (walk_stay_in_set hstepL r ⟨a, rfl⟩ havoid w))
      · exact hcontra (.cons hcy r) hp' (Or.inr fun w hw ↦
          (List.mem_cons.mp (Walk.support_cons .. ▸ hw)).elim
            (fun h ↦ ⟨v, hc_inr.symm.trans h.symm⟩)
            (walk_stay_in_set hstepR r ⟨b, rfl⟩ havoid w))
  · have havoid : ∀ w ∈ p.support.dropLast, w ≠ c := fun w hw hwc ↦
      hc (hwc ▸ List.dropLast_subset _ hw)
    rcases gluingVertex_eq_inl_or_inr φ x with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact hcontra p hp (Or.inl (walk_stay_in_set hstepL p ⟨a, rfl⟩ havoid))
    · exact hcontra p hp (Or.inr (walk_stay_in_set hstepR p ⟨b, rfl⟩ havoid))

end VertexGlueAcyclic

/-! ### 2. Shared Bipartite and Extremal Helpers -/

section SharedHelpers

/-- Image of a finset `A : Finset S` under `Subtype.val : S → V`. -/
def mapVal {V : Type*} {S : Finset V} (A : Finset S) : Finset V :=
  A.map ⟨Subtype.val, Subtype.val_injective⟩

/-- Membership characterization for `SimpleGraph.mapVal`. -/
theorem mem_mapVal_iff {V : Type*} {S : Finset V} {A : Finset S} {v : V} :
    v ∈ mapVal A ↔ ∃ h : v ∈ S, (⟨v, h⟩ : S) ∈ A := by
  simp only [mapVal, Finset.mem_map, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨⟨x, hx⟩, hA, hEq⟩ ↦ ⟨hEq ▸ hx, by subst hEq; exact hA⟩,
    fun ⟨hv, hA⟩ ↦ ⟨⟨v, hv⟩, hA, rfl⟩⟩

/-- For `x : S`, `x.1 ∈ mapVal A` iff `x ∈ A`. -/
theorem val_mem_mapVal_iff {V : Type*} {S : Finset V} {A : Finset S} {x : S} :
    x.1 ∈ mapVal A ↔ x ∈ A := by
  simp [mem_mapVal_iff, x.2]

/-- The edge count of `G.between A B` for disjoint finite vertex sets `A` and `B` equals the sum
over `x ∈ B` of `|N_G(x) ∩ A|`. -/
theorem card_edgeFinset_between_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} (hAB : Disjoint A B) :
    (G.between (A : Set V) (B : Set V)).edgeFinset.card =
      ∑ x ∈ B, (G.neighborFinset x ∩ A).card := by
  classical
  rw [← card_sigma]
  refine (card_bij (fun (p : Σ _ : V, V) _ ↦ s(p.2, p.1)) ?_ ?_ ?_).symm
  · rintro ⟨x, a⟩ hp
    rcases mem_sigma.mp hp with ⟨hxB, ha⟩
    rcases mem_inter.mp ha with ⟨haN, haA⟩
    exact mem_edgeFinset.mpr ⟨((G.mem_neighborFinset x a).mp haN).symm, Or.inl ⟨haA, hxB⟩⟩
  · rintro ⟨x₁, a₁⟩ hp₁ ⟨x₂, a₂⟩ hp₂ hEq
    rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (Finset.disjoint_left.mp hAB (mem_inter.mp (mem_sigma.mp hp₁).2).2
        (mem_sigma.mp hp₂).1).elim
  · intro e he
    induction e using Sym2.ind with | _ p q =>
      rcases mem_edgeFinset.mp he with ⟨hpq, ⟨hpA, hqB⟩ | ⟨hpB, hqA⟩⟩
      · exact ⟨⟨q, p⟩, mem_sigma.mpr ⟨hqB, mem_inter.mpr
          ⟨(G.mem_neighborFinset q p).mpr hpq.symm, hpA⟩⟩, rfl⟩
      · exact ⟨⟨p, q⟩, mem_sigma.mpr ⟨hpB, mem_inter.mpr
          ⟨(G.mem_neighborFinset p q).mpr hpq, hqA⟩⟩, Sym2.eq_swap⟩

/-- Trivial quadratic upper bound `|E(G)| ≤ |V(G)|^2` for any finite simple graph `G`. -/
theorem card_edgeFinset_le_sq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.edgeFinset.card ≤ Fintype.card V ^ 2 := by
  have h1 := G.sum_degrees_eq_twice_card_edges
  have h2 : ∑ v : V, G.degree v ≤ ∑ _v : V, Fintype.card V :=
    sum_le_sum fun v _ ↦ (G.degree_lt_card_verts v).le
  rw [sum_const, card_univ, smul_eq_mul, ← sq] at h2; omega

/-- Crossing edge counts between disjoint subsets `A, B` of an induced subgraph `G[S]` coincide
with the crossing edge counts of `G` between `mapVal A` and `mapVal B`. -/
theorem card_edgeFinset_between_induce_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (A B : Finset S)
    (hAB : Disjoint A B) :
    ((G.induce (S : Set V)).between (A : Set S) (B : Set S)).edgeFinset.card =
      (G.between (mapVal A : Set V) (mapVal B : Set V)).edgeFinset.card := by
  classical
  have hAB' : Disjoint (mapVal A) (mapVal B) := Finset.disjoint_left.mpr fun _ hA hB ↦ by
    rcases mem_mapVal_iff.mp hA with ⟨h, hxA⟩
    exact Finset.disjoint_left.mp hAB hxA (mem_mapVal_iff.mp hB).2
  rw [card_edgeFinset_between_eq_sum _ hAB, card_edgeFinset_between_eq_sum _ hAB', mapVal,
    sum_map]
  refine sum_congr rfl fun x _ ↦
    card_bij (fun y _ ↦ y.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  · intro y hy; rcases mem_inter.mp hy with ⟨hyN, hyA⟩
    exact mem_inter.mpr ⟨(G.mem_neighborFinset x.1 y.1).mpr
      (((G.induce (S : Set V)).mem_neighborFinset x y).mp hyN), val_mem_mapVal_iff.mpr hyA⟩
  · intro w hw; rcases mem_inter.mp hw with ⟨hwN, hwA⟩
    rcases mem_mapVal_iff.mp hwA with ⟨hwS, hyA⟩
    exact ⟨⟨w, hwS⟩, mem_inter.mpr ⟨((G.induce (S : Set V)).mem_neighborFinset x ⟨w, hwS⟩).mpr
      ((G.mem_neighborFinset x.1 w).mp hwN), hyA⟩, rfl⟩

private lemma card_edgeFinset_eq_between_of_bipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L R : Finset V}
    (hbip : ∀ x y, G.Adj x y → (x ∈ L ∧ y ∈ R) ∨ (x ∈ R ∧ y ∈ L)) :
    G.edgeFinset.card = (G.between (L : Set V) (R : Set V)).edgeFinset.card := by
  classical
  exact congrArg Finset.card (by
    ext e; induction e using Sym2.ind with | _ x y =>
      simp only [mem_edgeFinset, mem_edgeSet, between_adj, mem_coe]
      exact ⟨fun h ↦ ⟨h, hbip x y h⟩, fun h ↦ h.1⟩)

/-- For a bipartite graph `G` on `(L, R)` and subsets `L' ⊆ L`, `R' ⊆ R`, the induced subgraph
`G[L' ∪ R']` has the same number of edges as `G.between L' R'`. -/
theorem card_edgeFinset_induce_union_eq_between {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L R L' R' : Finset V}
    (hL' : L' ⊆ L) (hR' : R' ⊆ R) (hLR : Disjoint L R)
    (hbip : ∀ x y, G.Adj x y → (x ∈ L ∧ y ∈ R) ∨ (x ∈ R ∧ y ∈ L)) :
    (G.induce ((L' ∪ R' : Finset V) : Set V)).edgeFinset.card =
      (G.between (L' : Set V) (R' : Set V)).edgeFinset.card := by
  classical
  let U : Finset V := L' ∪ R'
  let LU : Finset U := Finset.univ.filter fun x : U ↦ x.1 ∈ L'
  let RU : Finset U := Finset.univ.filter fun x : U ↦ x.1 ∈ R'
  have hdisj : Disjoint LU RU := Finset.disjoint_left.mpr fun _ hxL hxR ↦
    Finset.disjoint_left.mp hLR (hL' (mem_filter.mp hxL).2) (hR' (mem_filter.mp hxR).2)
  have hbipU : ∀ x y : U, (G.induce (U : Set V)).Adj x y →
      (x ∈ LU ∧ y ∈ RU) ∨ (x ∈ RU ∧ y ∈ LU) := fun x y hxy ↦
    (hbip x.1 y.1 hxy).imp
      (fun ⟨hxL, hyR⟩ ↦ ⟨mem_filter.mpr ⟨mem_univ _, (mem_union.mp x.2).resolve_right
          fun h ↦ Finset.disjoint_left.mp hLR hxL (hR' h)⟩,
        mem_filter.mpr ⟨mem_univ _, (mem_union.mp y.2).resolve_left
          fun h ↦ Finset.disjoint_left.mp hLR (hL' h) hyR⟩⟩)
      (fun ⟨hxR, hyL⟩ ↦ ⟨mem_filter.mpr ⟨mem_univ _, (mem_union.mp x.2).resolve_left
          fun h ↦ Finset.disjoint_left.mp hLR (hL' h) hxR⟩,
        mem_filter.mpr ⟨mem_univ _, (mem_union.mp y.2).resolve_right
          fun h ↦ Finset.disjoint_left.mp hLR hyL (hR' h)⟩⟩)
  have hmapL : mapVal LU = L' := by
    ext v; simp only [mem_mapVal_iff, LU, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun hv ↦ ⟨mem_union_left R' hv, hv⟩⟩
  have hmapR : mapVal RU = R' := by
    ext v; simp only [mem_mapVal_iff, RU, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun hv ↦ ⟨mem_union_right L' hv, hv⟩⟩
  rw [card_edgeFinset_eq_between_of_bipartite _ hbipU,
    card_edgeFinset_between_induce_eq G U LU RU hdisj, hmapL, hmapR]

/-- Equivalence between the disjoint sum `L ⊕ R` and the union `L ∪ R` for disjoint finite sets
`L` and `R`. -/
def bipartiteSumEquiv {V : Type*} [DecidableEq V] {L R : Finset V} (hLR : Disjoint L R) :
    (L : Type _) ⊕ (R : Type _) ≃ (L ∪ R : Finset V) where
  toFun := Sum.elim (fun x ↦ ⟨x.1, mem_union_left R x.2⟩)
    (fun y ↦ ⟨y.1, mem_union_right L y.2⟩)
  invFun x := if hx : x.1 ∈ L then Sum.inl ⟨x.1, hx⟩
    else Sum.inr ⟨x.1, (mem_union.mp x.2).resolve_left hx⟩
  left_inv s := by
    rcases s with ⟨x, hx⟩ | ⟨y, hy⟩
    · simp [hx]
    · have hyL : y ∉ L := fun h ↦ Finset.disjoint_left.mp hLR h hy
      simp [hyL]
  right_inv := fun ⟨x, _⟩ ↦ by by_cases h : x ∈ L <;> simp [h]

/-- For every graph `H` and `n : ℕ`, `ex(2 * n, H) ≤ 2 * ex(n, n, H)`. -/
theorem extremalNumber_two_mul_le_two_mul_bipartiteExtremalNumber {W : Type*}
    (H : SimpleGraph W) (n : ℕ) :
    extremalNumber (2 * n) H ≤ 2 * bipartiteExtremalNumber n n H := by
  classical
  rw [← Fintype.card_fin (2 * n), extremalNumber_le_iff]
  intro G _ hfree
  obtain ⟨L, R, hdisj, hunion, hLcard, hcut⟩ := exists_balanced_bipartite_subgraph G
  have hL : L.card = n := by rw [hLcard, Fintype.card_fin]; omega
  have hR : R.card = n := by
    have := card_union_of_disjoint hdisj
    rw [hunion, card_univ, Fintype.card_fin, hL] at this; omega
  let eL : L ≃ Fin n := (Fintype.equivFin L).trans (finCongr (by rw [Fintype.card_coe, hL]))
  let eR : R ≃ Fin n := (Fintype.equivFin R).trans (finCongr (by rw [Fintype.card_coe, hR]))
  let e : (Fin n ⊕ Fin n) ≃ Fin (2 * n) :=
    ((Equiv.sumCongr eL.symm eR.symm).trans (bipartiteSumEquiv hdisj)).trans
      ⟨Subtype.val, fun v ↦ ⟨v, hunion ▸ mem_univ v⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  let Gb := G.between (L : Set (Fin (2 * n))) (R : Set (Fin (2 * n)))
  let K : SimpleGraph (Fin n ⊕ Fin n) := Gb.comap e
  have hK_le : K ≤ completeBipartiteGraph (Fin n) (Fin n) := fun s t hst ↦ by
    rcases s with i | j <;> rcases t with i' | j'
    · exact hst.2.elim (fun h ↦ (Finset.disjoint_left.mp hdisj (eL.symm i').2 h.2).elim)
        (fun h ↦ (Finset.disjoint_left.mp hdisj (eL.symm i).2 h.1).elim)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact hst.2.elim (fun h ↦ (Finset.disjoint_left.mp hdisj h.1 (eR.symm j).2).elim)
        (fun h ↦ (Finset.disjoint_left.mp hdisj h.2 (eR.symm j').2).elim)
  have hiso : K ≃g Gb := { toEquiv := e, map_rel_iff' := Iff.rfl }
  have hKbip := card_edgeFinset_le_bipartiteExtremalNumber hK_le fun hsub ↦
    hfree ((hsub.trans ⟨hiso.toCopy⟩).trans ⟨Copy.ofLE Gb G between_le⟩)
  rw [Fintype.card_fin, hiso.card_edgeFinset_eq] at hKbip
  change G.edgeFinset.card ≤ 2 * Gb.edgeFinset.card at hcut; omega

/-- Every graph `H` with at least two edges satisfies `n ≤ 2 * ex(n, n, H)`. -/
theorem le_two_mul_bipartiteExtremalNumber {W : Type*} (H : SimpleGraph W)
    (hE : 2 ≤ H.edgeSet.ncard) (n : ℕ) : n ≤ 2 * bipartiteExtremalNumber n n H := by
  have := half_le_extremalNumber_of_two_le_card_edgeSet H hE (2 * n)
  have := extremalNumber_two_mul_le_two_mul_bipartiteExtremalNumber H n; omega

private lemma extend_partial_inj_to_finset {W V : Type*} [Fintype W]
    (S : Finset W) (T : Finset V) (f : {w : W // w ∈ S} → V)
    (hfinj : Function.Injective f) (hfT : ∀ w, f w ∈ T) (hcard : Fintype.card W ≤ T.card) :
    ∃ g : W → V, Function.Injective g ∧ (∀ w, g w ∈ T) ∧ ∀ w (hw : w ∈ S), g w = f ⟨w, hw⟩ := by
  classical
  let img : Finset V := Finset.univ.image f
  have himg_sub : img ⊆ T := fun _ hv ↦ by rcases mem_image.mp hv with ⟨w, _, rfl⟩; exact hfT w
  have hle : (Finset.univ \ S).card ≤ (T \ img).card := by
    have h1 := card_sdiff_add_card_eq_card (subset_univ S)
    have h2 := card_sdiff_add_card_eq_card himg_sub
    have h3 : img.card = S.card := by
      rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_coe]
    rw [card_univ] at h1; omega
  let emb : (Finset.univ \ S : Finset W) ↪ (T \ img : Finset V) :=
    ((Fintype.equivFin _).trans (finCongr (Fintype.card_coe _))).toEmbedding.trans
      ((Fin.castLEOrderEmb hle).toEmbedding.trans
        ((finCongr (Fintype.card_coe _)).symm.trans (Fintype.equivFin _).symm).toEmbedding)
  let g : W → V := fun w ↦
    if hw : w ∈ S then f ⟨w, hw⟩ else (emb ⟨w, mem_sdiff.mpr ⟨mem_univ _, hw⟩⟩).1
  refine ⟨g, fun a b hEq ↦ ?_, fun w ↦ ?_, fun w hw ↦ by simp [g, hw]⟩
  · by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp only [g, ha, hb, ↓reduceDIte] at hEq
    · exact congrArg Subtype.val (hfinj hEq)
    · exact ((mem_sdiff.mp (emb _).2).2
        (mem_image.mpr ⟨⟨a, ha⟩, mem_univ _, hEq⟩)).elim
    · exact ((mem_sdiff.mp (emb _).2).2
        (mem_image.mpr ⟨⟨b, hb⟩, mem_univ _, hEq.symm⟩)).elim
    · exact congrArg Subtype.val (emb.injective (Subtype.ext hEq))
  · by_cases hw : w ∈ S <;> simp only [g, hw, ↓reduceDIte]
    · exact hfT ⟨w, hw⟩
    · exact (mem_sdiff.mp (emb _).2).1

/-- Extending a partial bipartite embedding defined on a vertex subset `S` containing all edge
endpoints of `H` to a full copy `Copy H G` sending `A` into `L'` and `B` into `R'`. -/
theorem extend_bipartite_copy {W V : Type*} [Fintype W] [DecidableEq V]
    {H : SimpleGraph W} {A B : Set W} (hBip : H.IsBipartiteWith A B)
    {G : SimpleGraph V} {L' R' : Finset V} (hL'R' : Disjoint L' R')
    (hcardL : Fintype.card W ≤ L'.card) (hcardR : Fintype.card W ≤ R'.card)
    (S : Finset W) (hS_edges : ∀ x y, H.Adj x y → x ∈ S ∧ y ∈ S)
    (f : {w : W // w ∈ S} → V) (hfinj : Function.Injective f)
    (hfadj : ∀ x y, H.Adj x.1 y.1 → G.Adj (f x) (f y))
    (hfL : ∀ x : {w : W // w ∈ S}, x.1 ∉ B → f x ∈ L')
    (hfR : ∀ x : {w : W // w ∈ S}, x.1 ∈ B → f x ∈ R') :
    ∃ g : Copy H G, (∀ x ∈ A, g x ∈ L') ∧ (∀ y ∈ B, g y ∈ R') ∧ (∀ w, g w ∈ L' ∪ R') := by
  classical
  let WL : Finset W := Finset.univ.filter fun w ↦ w ∉ B
  let WR : Finset W := Finset.univ.filter fun w ↦ w ∈ B
  let SL : Finset WL := Finset.univ.filter fun x : WL ↦ x.1 ∈ S
  let SR : Finset WR := Finset.univ.filter fun y : WR ↦ y.1 ∈ S
  obtain ⟨gL, hgLinj, hgLL', hgLeq⟩ := extend_partial_inj_to_finset SL L'
    (fun x ↦ f ⟨x.1.1, (mem_filter.mp x.2).2⟩)
    (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : {w : W // w ∈ S} → W)
      (hfinj h))))
    (fun x ↦ hfL ⟨x.1.1, (mem_filter.mp x.2).2⟩ (mem_filter.mp x.1.2).2)
    (by rw [Fintype.card_coe]; exact (card_le_univ _).trans hcardL)
  obtain ⟨gR, hgRinj, hgRR', hgReq⟩ := extend_partial_inj_to_finset SR R'
    (fun y ↦ f ⟨y.1.1, (mem_filter.mp y.2).2⟩)
    (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : {w : W // w ∈ S} → W)
      (hfinj h))))
    (fun y ↦ hfR ⟨y.1.1, (mem_filter.mp y.2).2⟩ (mem_filter.mp y.1.2).2)
    (by rw [Fintype.card_coe]; exact (card_le_univ _).trans hcardR)
  let gFun : W → V := fun w ↦
    if hw : w ∈ B then gR ⟨w, mem_filter.mpr ⟨mem_univ _, hw⟩⟩
    else gL ⟨w, mem_filter.mpr ⟨mem_univ _, hw⟩⟩
  have hginj : Function.Injective gFun := fun x y hEq ↦ by
    by_cases hx : x ∈ B <;> by_cases hy : y ∈ B <;> simp only [gFun, hx, hy, ↓reduceDIte] at hEq
    · exact congrArg Subtype.val (hgRinj hEq)
    · exact (Finset.disjoint_left.mp hL'R' (hgLL' _) (hEq ▸ hgRR' _)).elim
    · exact (Finset.disjoint_left.mp hL'R' (hgLL' _) (hEq.symm ▸ hgRR' _)).elim
    · exact congrArg Subtype.val (hgLinj hEq)
  have hg_eq : ∀ (w : W) (hw : w ∈ S), gFun w = f ⟨w, hw⟩ := fun w hw ↦ by
    by_cases hwB : w ∈ B <;> simp only [gFun, hwB, ↓reduceDIte]
    · exact hgReq _ (mem_filter.mpr ⟨mem_univ _, hw⟩)
    · exact hgLeq _ (mem_filter.mpr ⟨mem_univ _, hw⟩)
  refine ⟨⟨⟨gFun, fun {x y} hxy ↦ by
      have ⟨hx, hy⟩ := hS_edges x y hxy; rw [hg_eq x hx, hg_eq y hy]; exact hfadj _ _ hxy⟩, hginj⟩,
    fun x hxA ↦ by
      have hxB := Set.disjoint_left.mp hBip.disjoint hxA
      change gFun x ∈ L'; simp only [gFun, hxB, ↓reduceDIte]; exact hgLL' _,
    fun y hyB ↦ by change gFun y ∈ R'; simp only [gFun, hyB, ↓reduceDIte]; exact hgRR' _,
    fun w ↦ by
      change gFun w ∈ L' ∪ R'
      by_cases hwB : w ∈ B <;> simp only [gFun, hwB, ↓reduceDIte]
      · exact mem_union_right L' (hgRR' _)
      · exact mem_union_left R' (hgLL' _)⟩

/-- Monotonicity of `extremalNumber` in the host vertex count once `|V(H)| ≤ m ≤ n`. -/
theorem extremalNumber_mono_left_of_card_le {W : Type*} [Fintype W] (H : SimpleGraph W)
    {m n : ℕ} (hWm : Fintype.card W ≤ m) (hmn : m ≤ n) :
    extremalNumber m H ≤ extremalNumber n H := by
  classical
  rw [← Fintype.card_fin m, extremalNumber_le_iff]; intro G _ hfree
  let G' : SimpleGraph (Fin n) :=
    { Adj := fun i j ↦ ∃ (hi : i.val < m) (hj : j.val < m), G.Adj ⟨i.val, hi⟩ ⟨j.val, hj⟩
      symm := ⟨fun _ _ ⟨hi, hj, h⟩ ↦ ⟨hj, hi, h.symm⟩⟩
      loopless := ⟨fun _ ⟨_, _, h⟩ ↦ G.loopless.irrefl _ h⟩ }
  have hfree' : H.Free G' := by
    rintro ⟨f⟩
    let S : Finset W := Finset.univ.filter fun w ↦ ∃ w', H.Adj w w'
    have hfS : ∀ w : {w : W // w ∈ S}, (f w.1).val < m := fun ⟨_, hw⟩ ↦
      let ⟨_, hww'⟩ := (mem_filter.mp hw).2; (f.toHom.map_adj hww').1
    let f₀ : {w : W // w ∈ S} → Fin m := fun w ↦ ⟨(f w.1).val, hfS w⟩
    obtain ⟨g, hginj, -, hgeq⟩ := extend_partial_inj_to_finset S (Finset.univ : Finset (Fin m))
      f₀ (fun a b h ↦ by
        have hv : (f₀ a).val = (f₀ b).val := congrArg Fin.val h
        exact Subtype.ext (f.injective (Fin.ext hv)))
      (fun _ ↦ mem_univ _) (by simpa using hWm)
    refine hfree ⟨⟨⟨g, fun {a b} hab ↦ ?_⟩, hginj⟩⟩
    rw [hgeq a (mem_filter.mpr ⟨mem_univ _, b, hab⟩),
      hgeq b (mem_filter.mpr ⟨mem_univ _, a, hab.symm⟩)]
    exact (f.toHom.map_adj hab).2.2
  have hcard : G.edgeFinset.card = G'.edgeFinset.card := by
    refine card_bij (fun e _ ↦ e.map (Fin.castLE hmn)) ?_
      (fun _ _ _ _ h ↦ Sym2.map.injective (Fin.castLE_injective hmn) h) ?_
    · intro e he; induction e using Sym2.ind with | _ a b =>
        exact mem_edgeFinset.mpr ⟨a.isLt, b.isLt, mem_edgeFinset.mp he⟩
    · intro e he; induction e using Sym2.ind with | _ a b =>
        obtain ⟨ha, hb, hadj⟩ := mem_edgeFinset.mp he
        exact ⟨s(⟨a.val, ha⟩, ⟨b.val, hb⟩), mem_edgeFinset.mpr hadj, rfl⟩
  rw [hcard]; simpa using card_edgeFinset_le_extremalNumber hfree'

/-- Every graph on `n ≥ 4` vertices contains an induced subgraph on `2 * (n / 2)` vertices with at
least half of its edges (obtained by deleting a minimum-degree vertex when `n` is odd). -/
theorem exists_even_induced_subgraph_ge_half {n : ℕ} (hn : 4 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∃ (S : Finset (Fin n)), S.card = 2 * (n / 2) ∧
      G.edgeFinset.card ≤ 2 * (G.induce (S : Set (Fin n))).edgeFinset.card := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  by_cases heven : n % 2 = 0
  · refine ⟨Finset.univ, by rw [card_univ, Fintype.card_fin]; omega, ?_⟩
    let e : G.induce ((Finset.univ : Finset (Fin n)) : Set (Fin n)) ≃g G :=
      ⟨⟨Subtype.val, fun v ↦ ⟨v, mem_univ v⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
    rw [e.card_edgeFinset_eq]; omega
  · obtain ⟨v₀, _, hv₀⟩ := exists_min_image (Finset.univ : Finset (Fin n))
      (fun v ↦ G.degree v) univ_nonempty
    have hdeg_le : n * G.degree v₀ ≤ 2 * G.edgeFinset.card := by
      calc n * G.degree v₀ = ∑ _v : Fin n, G.degree v₀ := by
            rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ ∑ v : Fin n, G.degree v := sum_le_sum fun v _ ↦ hv₀ v (mem_univ v)
        _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
    have hdeg_half : 2 * G.degree v₀ ≤ G.edgeFinset.card := by nlinarith
    let S : Finset (Fin n) := Finset.univ.erase v₀
    let e : G.induce (S : Set (Fin n)) ≃g G.induce ({v₀}ᶜ : Set (Fin n)) :=
      ⟨⟨fun ⟨x, hx⟩ ↦ ⟨x, (mem_erase.mp hx).1⟩,
        fun ⟨x, hx⟩ ↦ ⟨x, mem_erase.mpr ⟨hx, mem_univ x⟩⟩,
        fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩, Iff.rfl⟩
    have hcard : (G.induce (S : Set (Fin n))).edgeFinset.card = G.edgeFinset.card - G.degree v₀ :=
      by
      rw [e.card_edgeFinset_eq, ← card_edgeFinset_deleteIncidenceSet G v₀,
        ← card_edgeFinset_induce_compl_singleton G v₀]
    exact ⟨S, by rw [card_erase_of_mem (mem_univ v₀), card_univ,
      Fintype.card_fin]; omega, by omega⟩

/-- Linear Turán upper bound for gluing two finite acyclic graphs `H₁` and `H₂`, where `H₁` has
at least two edges. -/
theorem extremalNumber_vertexGlue_le_of_isAcyclic {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (h₁ : H₁.IsAcyclic) (h₂ : H₂.IsAcyclic)
    (hE₁ : 2 ≤ H₁.edgeSet.ncard) (u : W₁) (v : W₂) {n : ℕ} (hn : 2 ≤ n) :
    extremalNumber n (vertexGlue H₁ H₂ u v) ≤
      3 * (Fintype.card W₁ + Fintype.card W₂) * extremalNumber n H₁ := by
  classical
  have : Fintype (GluingVertex (vertexGlueIso H₁ H₂ u v)) :=
    Fintype.ofEquiv _ (gluingVertexEquivSum (vertexGlueIso H₁ H₂ u v)).symm
  have hcard : Fintype.card (GluingVertex (vertexGlueIso H₁ H₂ u v)) ≤
      Fintype.card W₁ + Fintype.card W₂ := by
    rw [card_vertexGlue]; omega
  have h1 := extremalNumber_le_of_isAcyclic (vertexGlue H₁ H₂ u v) (vertexGlue_isAcyclic h₁ h₂) n
  have h2 := half_le_extremalNumber_of_two_le_card_edgeSet H₁ hE₁ n
  have h3 : n ≤ 3 * (n / 2) := by omega
  calc extremalNumber n (vertexGlue H₁ H₂ u v)
      ≤ (Fintype.card W₁ + Fintype.card W₂) * (3 * extremalNumber n H₁) :=
        h1.trans ((Nat.mul_le_mul_right n hcard).trans
          (Nat.mul_le_mul_left _ (h3.trans (Nat.mul_le_mul_left 3 h2))))
    _ = 3 * (Fintype.card W₁ + Fintype.card W₂) * extremalNumber n H₁ := by ring

end SharedHelpers

/-! ### 3. Key Dense-Bipartite Gluing Lemma -/

section KeyGluingLemma

universe u v₁ v₂

private lemma sum_biUnion_le_sum {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℕ) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [biUnion_insert, sum_insert has]
    have := sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f); omega

private def GreedyValid {W₁ : Type v₁} {S : Type u} [DecidableEq S] (H₁ : SimpleGraph W₁)
    (u : W₁) (G₁ : SimpleGraph S) (L₁ R : Finset S) (f : W₁ → S) : Prop :=
  Function.Injective f ∧ (∀ a b, H₁.Adj a b → G₁.Adj (f a) (f b)) ∧ f u ∈ R ∧ ∀ a, f a ∈ L₁ ∪ R

private noncomputable def greedyImgR {W₁ : Type v₁} {S : Type u} [Fintype W₁] [DecidableEq S]
    (R : Finset S) (f : W₁ → S) : Finset S := (Finset.univ.image f) ∩ R

private noncomputable def greedyLowR {W₁ : Type v₁} {S : Type u} [Fintype W₁] [DecidableEq S]
    (u : W₁) (R : Finset S) (d₁ : S → ℕ) (f : W₁ → S) : Finset S :=
  (greedyImgR R f).filter fun x ↦ d₁ x ≤ d₁ (f u)

private lemma exists_greedy_copy_family {W₁ : Type v₁} {S : Type u} [Fintype W₁]
    [DecidableEq S] (H₁ : SimpleGraph W₁) (u : W₁) (G₁ : SimpleGraph S)
    (L₁ R : Finset S) (d₁ : S → ℕ) :
    ∃ (fs : List (W₁ → S)),
      (∀ i : Fin fs.length, GreedyValid H₁ u G₁ L₁ R fs[i]) ∧
      (∀ i j : Fin fs.length, fs[i] u ∈ greedyImgR R fs[j] → i = j) ∧
      (∀ g : W₁ → S, GreedyValid H₁ u G₁ L₁ R g →
        ¬ Disjoint (Finset.univ.image g)
            ((Finset.univ : Finset (Fin fs.length)).biUnion fun i ↦ greedyLowR u R d₁ fs[i])) := by
  classical
  let BOf : List (W₁ → S) → Finset S := fun fs ↦
    (Finset.univ : Finset (Fin fs.length)).biUnion fun i ↦ greedyLowR u R d₁ fs[i]
  let Inv : List (W₁ → S) → Prop := fun fs ↦
    (∀ i : Fin fs.length, GreedyValid H₁ u G₁ L₁ R fs[i]) ∧
    (∀ i j : Fin fs.length, i < j → Disjoint (Finset.univ.image fs[j]) (greedyLowR u R d₁ fs[i])) ∧
    (∀ (i : Fin fs.length) (g : W₁ → S), GreedyValid H₁ u G₁ L₁ R g →
      (∀ m : Fin fs.length, m < i → Disjoint (Finset.univ.image g) (greedyLowR u R d₁ fs[m])) →
      d₁ (g u) ≤ d₁ (fs[i] u))
  have hbuild : ∀ (k : ℕ) (fs : List (W₁ → S)), Inv fs → (R \ BOf fs).card = k →
      ∃ fs' : List (W₁ → S), Inv fs' ∧
        ∀ g : W₁ → S, GreedyValid H₁ u G₁ L₁ R g → ¬ Disjoint (Finset.univ.image g) (BOf fs') := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ih =>
      intro fs hInv hk
      let Vals : Finset ℕ := (R.image d₁).filter fun d ↦
        ∃ g : W₁ → S, GreedyValid H₁ u G₁ L₁ R g ∧ Disjoint (Finset.univ.image g) (BOf fs) ∧
          d₁ (g u) = d
      by_cases hAv : Vals.Nonempty
      · obtain ⟨g, hgVal, hgDisj, hgd⟩ := (mem_filter.mp (max'_mem Vals hAv)).2
        have hgMax : ∀ f : W₁ → S, GreedyValid H₁ u G₁ L₁ R f →
            Disjoint (Finset.univ.image f) (BOf fs) → d₁ (f u) ≤ d₁ (g u) := fun f hfV hfD ↦ by
          rw [hgd]
          exact Finset.le_max' Vals (d₁ (f u)) (mem_filter.mpr
            ⟨mem_image.mpr ⟨f u, hfV.2.2.1, rfl⟩, f, hfV, hfD, rfl⟩)
        let fs' : List (W₁ → S) := fs ++ [g]
        have hlen : fs'.length = fs.length + 1 := by simp [fs']
        have hget_lt : ∀ (i : Fin fs'.length) (hi : i.val < fs.length),
            fs'[i] = fs[(⟨i.val, hi⟩ : Fin fs.length)] := fun i hi ↦ List.getElem_append_left hi
        have hget_eq : ∀ (i : Fin fs'.length), i.val = fs.length → fs'[i] = g := fun i hi ↦ by
          change (fs ++ [g])[i.val] = g; simp [hi]
        have hInv' : Inv fs' := by
          refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun i f hfVal hfDisj ↦ ?_⟩
          · by_cases hi : i.val < fs.length
            · rw [hget_lt i hi]; exact hInv.1 ⟨i.val, hi⟩
            · rw [hget_eq i (by omega)]; exact hgVal
          · have hi : i.val < fs.length := by omega
            rw [hget_lt i hi]
            by_cases hj : j.val < fs.length
            · rw [hget_lt j hj]; exact hInv.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
            · rw [hget_eq j (by omega)]
              exact hgDisj.mono_right (subset_biUnion_of_mem
                (fun idx : Fin fs.length ↦ greedyLowR u R d₁ fs[idx])
                (mem_univ (⟨i.val, hi⟩ : Fin fs.length)))
          · by_cases hi : i.val < fs.length
            · rw [hget_lt i hi]
              refine hInv.2.2 ⟨i.val, hi⟩ f hfVal fun m hm ↦ ?_
              have hm' : (⟨m.val, by omega⟩ : Fin fs'.length) < i := hm
              have hdm := hfDisj ⟨m.val, by omega⟩ hm'
              rwa [hget_lt ⟨m.val, by omega⟩ m.isLt] at hdm
            · rw [hget_eq i (by omega)]
              have hfB : Disjoint (Finset.univ.image f) (BOf fs) := Finset.disjoint_right.mpr
                fun x hxB ↦ by
                  rcases mem_biUnion.mp hxB with ⟨m, _, hxm⟩
                  have hdm := hfDisj ⟨m.val, by omega⟩
                    (show (⟨m.val, by omega⟩ : Fin fs'.length) < i by change m.val < i.val; omega)
                  rw [hget_lt ⟨m.val, by omega⟩ m.isLt] at hdm
                  exact Finset.disjoint_right.mp hdm hxm
              exact hgMax f hfVal hfB
        have hBsub : BOf fs ⊆ BOf fs' := fun x hx ↦ by
          rcases mem_biUnion.mp hx with ⟨m, _, hxm⟩
          refine mem_biUnion.mpr ⟨⟨m.val, by omega⟩, mem_univ _, ?_⟩
          rwa [hget_lt ⟨m.val, by omega⟩ m.isLt]
        have hgu_in : g u ∈ BOf fs' := mem_biUnion.mpr
          ⟨⟨fs.length, by omega⟩, mem_univ _, by
            rw [hget_eq ⟨fs.length, by omega⟩ rfl]
            exact mem_filter.mpr ⟨mem_inter.mpr
              ⟨mem_image.mpr ⟨u, mem_univ _, rfl⟩, hgVal.2.2.1⟩, le_rfl⟩⟩
        have hss : R \ BOf fs' ⊂ R \ BOf fs :=
          (ssubset_iff_of_subset (sdiff_subset_sdiff Subset.rfl hBsub)).mpr
            ⟨g u, mem_sdiff.mpr ⟨hgVal.2.2.1,
              Finset.disjoint_left.mp hgDisj (mem_image.mpr ⟨u, mem_univ _, rfl⟩)⟩,
              fun h ↦ (mem_sdiff.mp h).2 hgu_in⟩
        exact ih (R \ BOf fs').card (by rw [← hk]; exact card_lt_card hss) fs' hInv' rfl
      · exact ⟨fs, hInv, fun g hgVal hgDisj ↦ hAv ⟨d₁ (g u), mem_filter.mpr
          ⟨mem_image.mpr ⟨g u, hgVal.2.2.1, rfl⟩, g, hgVal, hgDisj, rfl⟩⟩⟩
  obtain ⟨fs, hInv, hhalt⟩ :=
    hbuild (R \ BOf []).card [] ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩ rfl
  refine ⟨fs, hInv.1, fun i j hij ↦ ?_, hhalt⟩
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hui : fs[i] u ∈ greedyLowR u R d₁ fs[i] := mem_filter.mpr ⟨mem_inter.mpr
      ⟨mem_image.mpr ⟨u, mem_univ _, rfl⟩, (hInv.1 i).2.2.1⟩, le_rfl⟩
    exact (Finset.disjoint_left.mp (hInv.2.1 i j hlt) (mem_inter.mp hij).1 hui).elim
  · rfl
  · have hnotlow : fs[i] u ∉ greedyLowR u R d₁ fs[j] :=
      Finset.disjoint_left.mp (hInv.2.1 j i hgt) (mem_image.mpr ⟨u, mem_univ _, rfl⟩)
    have hlt_deg : d₁ (fs[j] u) < d₁ (fs[i] u) := by
      by_contra hle; push Not at hle; exact hnotlow (mem_filter.mpr ⟨hij, hle⟩)
    have hle_deg : d₁ (fs[i] u) ≤ d₁ (fs[j] u) :=
      hInv.2.2 j fs[i] (hInv.1 i) fun m hm ↦ hInv.2.1 m i (hm.trans hgt)
    exact (not_le_of_gt hlt_deg hle_deg).elim

private lemma exists_copy_vertexGlue_of_goodPartition {W₁ : Type v₁} {W₂ : Type v₂} {V : Type u}
    [Fintype W₁] [Fintype V] [DecidableEq V]
    (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) (u : W₁) (v : W₂)
    (G : SimpleGraph V) [DecidableRel G.Adj] {L R S : Finset V}
    (hLR : Disjoint L R) (hbip : ∀ x y, G.Adj x y → (x ∈ L ∧ y ∈ R) ∨ (x ∈ R ∧ y ∈ L))
    (hS_edges : G.edgeFinset.card ≤ 2 * (G.induce (S : Set V)).edgeFinset.card)
    {L₁ L₂ : Finset S}
    (hgoodPart : IsEpsGoodPartition (G.induce (S : Set V))
      (Finset.univ.filter fun x : S ↦ x.1 ∈ L) (Finset.univ.filter fun x : S ↦ x.1 ∈ R)
      L₁ L₂ (1 / 4))
    (hsub : ∀ L' R' : Finset V, L' ⊆ L → R' ⊆ R →
      (G.edgeFinset.card : ℝ) / (48 * (Fintype.card W₁ : ℝ)) ≤
        ((G.between (L' : Set V) (R' : Set V)).edgeFinset.card : ℝ) →
      (∃ f₁ : Copy H₁ (G.between (L' : Set V) (R' : Set V)), f₁ u ∈ R' ∧ ∀ x, f₁ x ∈ L' ∪ R') ∧
      (∃ f₂ : Copy H₂ (G.between (L' : Set V) (R' : Set V)), f₂ v ∈ R' ∧ ∀ y, f₂ y ∈ L' ∪ R')) :
    vertexGlue H₁ H₂ u v ⊑ G := by
  classical
  let Gstar : SimpleGraph S := G.induce (S : Set V)
  let Lstar : Finset S := Finset.univ.filter fun x : S ↦ x.1 ∈ L
  let Rstar : Finset S := Finset.univ.filter fun x : S ↦ x.1 ∈ R
  rcases hgoodPart with ⟨hL₁L₂, hL₁L₂_eq, hdegPart⟩
  have hLRstar : Disjoint Lstar Rstar := Finset.disjoint_left.mpr fun _ hxL hxR ↦
    Finset.disjoint_left.mp hLR (mem_filter.mp hxL).2 (mem_filter.mp hxR).2
  have hbipStar : ∀ x y : S, Gstar.Adj x y → (x ∈ Lstar ∧ y ∈ Rstar) ∨ (x ∈ Rstar ∧ y ∈ Lstar) :=
    fun x y hxy ↦ (hbip x.1 y.1 hxy).imp
      (fun ⟨h1, h2⟩ ↦ ⟨mem_filter.mpr ⟨mem_univ _, h1⟩, mem_filter.mpr ⟨mem_univ _, h2⟩⟩)
      (fun ⟨h1, h2⟩ ↦ ⟨mem_filter.mpr ⟨mem_univ _, h1⟩, mem_filter.mpr ⟨mem_univ _, h2⟩⟩)
  have hL₁_sub : L₁ ⊆ Lstar := by dsimp only [Lstar]; rw [← hL₁L₂_eq]; exact subset_union_left
  have hL₂_sub : L₂ ⊆ Lstar := by dsimp only [Lstar]; rw [← hL₁L₂_eq]; exact subset_union_right
  have hL₁R : Disjoint L₁ Rstar := hLRstar.mono_left hL₁_sub
  have hL₂R : Disjoint L₂ Rstar := hLRstar.mono_left hL₂_sub
  let d₁ : S → ℕ := fun x ↦ (Gstar.neighborFinset x ∩ L₁).card
  let d₂ : S → ℕ := fun x ↦ (Gstar.neighborFinset x ∩ L₂).card
  have hd_bounds : ∀ x ∈ Rstar, Gstar.degree x ≤ 4 * d₁ x ∧ d₁ x ≤ 3 * d₂ x := fun x hx ↦ by
    rcases hdegPart x hx with ⟨h1, h2⟩; rw [abs_le] at h1 h2
    have h1a : (Gstar.degree x : ℝ) ≤ 4 * (d₁ x : ℝ) := by dsimp [d₁]; linarith
    have h1b : 4 * (d₁ x : ℝ) ≤ 3 * (Gstar.degree x : ℝ) := by dsimp [d₁]; linarith
    have h2a : (Gstar.degree x : ℝ) ≤ 4 * (d₂ x : ℝ) := by dsimp [d₂]; linarith
    exact ⟨by exact_mod_cast h1a, by exact_mod_cast (by linarith : (d₁ x : ℝ) ≤ 3 * (d₂ x : ℝ))⟩
  let G₁ : SimpleGraph S := Gstar.between (L₁ : Set S) (Rstar : Set S)
  have hG₁_edges : G₁.edgeFinset.card = ∑ x ∈ Rstar, d₁ x :=
    card_edgeFinset_between_eq_sum Gstar hL₁R
  have hGstar_le_4G₁ : Gstar.edgeFinset.card ≤ 4 * G₁.edgeFinset.card := by
    have hGstar_e : Gstar.edgeFinset.card = ∑ x ∈ Rstar, Gstar.degree x := by
      rw [card_edgeFinset_eq_between_of_bipartite Gstar hbipStar,
        card_edgeFinset_between_eq_sum Gstar hLRstar]
      refine sum_congr rfl fun x hx ↦ ?_
      rw [inter_eq_left.mpr fun y hy ↦ (hbipStar x y ((Gstar.mem_neighborFinset x y).mp hy)).elim
        (fun h ↦ (Finset.disjoint_left.mp hLRstar h.1 hx).elim) (fun h ↦ h.2),
          card_neighborFinset_eq_degree]
    rw [hGstar_e, hG₁_edges, mul_sum]; exact sum_le_sum fun x hx ↦ (hd_bounds x hx).1
  obtain ⟨fs, hfsVal, hfsDisj, hfsHalt⟩ := exists_greedy_copy_family H₁ u G₁ L₁ Rstar d₁
  let S' : Finset S :=
    (Finset.univ : Finset (Fin fs.length)).biUnion fun i ↦ greedyLowR u Rstar d₁ fs[i]
  have hS'_sub : S' ⊆ Rstar := fun _ hx ↦ by
    rcases mem_biUnion.mp hx with ⟨_, _, hxi⟩
    exact (mem_inter.mp (mem_filter.mp hxi).1).2
  have hrem_lt : ((Gstar.between (L₁ : Set S)
    ((Rstar \ S' : Finset S) : Set S)).edgeFinset.card : ℝ)
      < (G.edgeFinset.card : ℝ) / (48 * (Fintype.card W₁ : ℝ)) := by
    by_contra hge; push Not at hge
    rw [card_edgeFinset_between_induce_eq G S L₁ (Rstar \ S') (hL₁R.mono_right sdiff_subset)] at hge
    obtain ⟨⟨f₁, hf₁u, hf₁range⟩, _⟩ := hsub (mapVal L₁) (mapVal (Rstar \ S'))
      (fun _ hw ↦ (mem_filter.mp (hL₁_sub (mem_mapVal_iff.mp hw).2)).2)
      (fun _ hw ↦ (mem_filter.mp (Finset.mem_sdiff.mp (mem_mapVal_iff.mp hw).2).1).2) hge
    have hf₁_inS : ∀ a : W₁, f₁ a ∈ S := fun a ↦
      (mem_union.mp (hf₁range a)).elim (fun h ↦ (mem_mapVal_iff.mp h).1) (fun h ↦
        (mem_mapVal_iff.mp h).1)
    let g : W₁ → S := fun a ↦ ⟨f₁ a, hf₁_inS a⟩
    have hg_mem : ∀ a : W₁, g a ∈ L₁ ∨ g a ∈ Rstar \ S' := fun a ↦
      (mem_union.mp (hf₁range a)).elim (fun h ↦ Or.inl (val_mem_mapVal_iff.mp h))
        (fun h ↦ Or.inr (val_mem_mapVal_iff.mp h))
    refine hfsHalt g ⟨fun _ _ h ↦ f₁.injective (congrArg Subtype.val h), fun a b hab ↦ ?_,
      (Finset.mem_sdiff.mp (val_mem_mapVal_iff.mp hf₁u)).1, fun a ↦ (hg_mem a).elim
        (mem_union_left _) (fun h ↦ mem_union_right _ (Finset.mem_sdiff.mp h).1)⟩ ?_
    · exact ⟨(f₁.toHom.map_adj hab).1, (f₁.toHom.map_adj hab).2.imp
        (fun ⟨haL, hbR⟩ ↦ ⟨val_mem_mapVal_iff.mp haL,
          (Finset.mem_sdiff.mp (val_mem_mapVal_iff.mp hbR)).1⟩)
        (fun ⟨haR, hbL⟩ ↦ ⟨(Finset.mem_sdiff.mp (val_mem_mapVal_iff.mp haR)).1,
          val_mem_mapVal_iff.mp hbL⟩)⟩
    · refine Finset.disjoint_left.mpr fun _ hxImg hxS' ↦ ?_
      rcases mem_image.mp hxImg with ⟨a, _, rfl⟩
      exact (hg_mem a).elim (fun h ↦ Finset.disjoint_left.mp hL₁R h (hS'_sub hxS'))
        (fun h ↦ (Finset.mem_sdiff.mp h).2 hxS')
  have hS'_edges : G₁.edgeFinset.card ≤ 2 * (∑ x ∈ S', d₁ x) := by
    have hsplit : ∑ x ∈ Rstar \ S', d₁ x + ∑ x ∈ S', d₁ x = G₁.edgeFinset.card := by
      rw [hG₁_edges, sum_sdiff hS'_sub]
    rw [card_edgeFinset_between_eq_sum Gstar (hL₁R.mono_right sdiff_subset)] at hrem_lt
    have hW1 : (1 : ℝ) ≤ (Fintype.card W₁ : ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨u⟩
    have hG_le : (G.edgeFinset.card : ℝ) ≤ 8 * (G₁.edgeFinset.card : ℝ) := by
      have h1 : (G.edgeFinset.card : ℝ) ≤ 2 * (Gstar.edgeFinset.card : ℝ) := by
        exact_mod_cast hS_edges
      have h2 : (Gstar.edgeFinset.card : ℝ) ≤ 4 * (G₁.edgeFinset.card : ℝ) := by
        exact_mod_cast hGstar_le_4G₁
      linarith
    have hdiv : (G.edgeFinset.card : ℝ) / (48 * (Fintype.card W₁ : ℝ)) ≤
      (G₁.edgeFinset.card : ℝ) / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hsplitR : ((∑ x ∈ Rstar \ S', d₁ x : ℕ) : ℝ) + ((∑ x ∈ S', d₁ x : ℕ) : ℝ) =
        (G₁.edgeFinset.card : ℝ) := by exact_mod_cast hsplit
    exact_mod_cast (by linarith : (G₁.edgeFinset.card : ℝ) ≤ 2 * ((∑ x ∈ S', d₁ x : ℕ) : ℝ))
  let X : Finset S := (Finset.univ : Finset (Fin fs.length)).image fun i ↦ fs[i] u
  have hX_sub : X ⊆ Rstar := fun _ hx ↦ by
    rcases mem_image.mp hx with ⟨i, _, rfl⟩; exact (hfsVal i).2.2.1
  have hu_inj : Function.Injective (fun i : Fin fs.length ↦ fs[i] u) := fun i j hEq ↦ by
    dsimp only at hEq
    exact hfsDisj i j (mem_inter.mpr ⟨mem_image.mpr ⟨u, mem_univ _, hEq.symm⟩,
      hEq ▸ (hfsVal j).2.2.1⟩)
  have hS'_le_X : ∑ x ∈ S', d₁ x ≤ Fintype.card W₁ * ∑ x ∈ X, d₁ x := by
    rw [sum_image (fun i _ j _ h ↦ hu_inj h), mul_sum]
    calc ∑ x ∈ S', d₁ x
        ≤ ∑ i : Fin fs.length, ∑ x ∈ greedyLowR u Rstar d₁ fs[i], d₁ x := sum_biUnion_le_sum _ _ _
      _ ≤ ∑ i : Fin fs.length, (greedyLowR u Rstar d₁ fs[i]).card * d₁ (fs[i] u) :=
          sum_le_sum fun i _ ↦ (sum_le_sum fun x hx ↦ (mem_filter.mp hx).2).trans_eq
            (by rw [sum_const, smul_eq_mul]; rfl)
      _ ≤ ∑ i : Fin fs.length, Fintype.card W₁ * d₁ (fs[i] u) :=
          sum_le_sum fun i _ ↦ Nat.mul_le_mul_right _ <|
            ((card_le_card (filter_subset _ _)).trans
              (card_le_card inter_subset_left)).trans
              (card_image_le.trans (by rw [card_univ]))
  have hX_L2 : G.edgeFinset.card ≤
      48 * Fintype.card W₁ * (Gstar.between (L₂ : Set S) (X : Set S)).edgeFinset.card := by
    have h1 : ∑ x ∈ X, d₁ x ≤ 3 * ∑ x ∈ X, d₂ x := by
      rw [mul_sum]; exact sum_le_sum fun x hx ↦ (hd_bounds x (hX_sub hx)).2
    rw [card_edgeFinset_between_eq_sum Gstar (hL₂R.mono_right hX_sub)]
    calc G.edgeFinset.card ≤ 2 * (4 * (2 * (Fintype.card W₁ * (3 * ∑ x ∈ X, d₂ x)))) :=
          hS_edges.trans (Nat.mul_le_mul_left 2 (hGstar_le_4G₁.trans
            (Nat.mul_le_mul_left 4 (hS'_edges.trans (Nat.mul_le_mul_left 2
              (hS'_le_X.trans (Nat.mul_le_mul_left _ h1)))))))
      _ = 48 * Fintype.card W₁ * ∑ x ∈ X, d₂ x := by ring
  have hL₂X_ge : (G.edgeFinset.card : ℝ) / (48 * (Fintype.card W₁ : ℝ)) ≤
      ((G.between (mapVal L₂ : Set V) (mapVal X : Set V)).edgeFinset.card : ℝ) := by
    have hW₁_pos : (0 : ℝ) < (Fintype.card W₁ : ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨u⟩
    rw [← card_edgeFinset_between_induce_eq G S L₂ X (hL₂R.mono_right hX_sub),
      div_le_iff₀ (by positivity)]
    have : (G.edgeFinset.card : ℝ) ≤
        48 * (Fintype.card W₁ : ℝ) * ((Gstar.between (L₂ : Set S)
          (X : Set S)).edgeFinset.card : ℝ) := by
      exact_mod_cast hX_L2
    linarith
  obtain ⟨_, ⟨f₂, hf₂v, hf₂range⟩⟩ := hsub (mapVal L₂) (mapVal X)
    (fun _ hw ↦ (mem_filter.mp (hL₂_sub (mem_mapVal_iff.mp hw).2)).2)
    (fun _ hw ↦ (mem_filter.mp (hX_sub (mem_mapVal_iff.mp hw).2)).2) hL₂X_ge
  rcases mem_mapVal_iff.mp hf₂v with ⟨hf₂vS, hf₂vX⟩
  rcases mem_image.mp hf₂vX with ⟨t, _, htEq⟩
  let f₁ : Copy H₁ G :=
    ⟨⟨fun a ↦ (fs[t] a).1, fun hab ↦ ((hfsVal t).2.1 _ _ hab).1⟩,
      fun _ _ h ↦ (hfsVal t).1 (Subtype.ext h)⟩
  let f₂' : Copy H₂ G := (Copy.ofLE _ _ between_le).comp f₂
  have huv_eq : f₁ u = f₂' v := congrArg Subtype.val htEq
  refine vertexGlue_copy_of_disjoint_except f₁ f₂' huv_eq fun a b hEq ↦ ?_
  have hnotL₂ : (fs[t] a).1 ∉ mapVal L₂ := fun h ↦
    (mem_union.mp ((hfsVal t).2.2.2 a)).elim
      (fun h1 ↦ Finset.disjoint_left.mp hL₁L₂ h1 (val_mem_mapVal_iff.mp h))
      (fun h1 ↦ Finset.disjoint_left.mp hL₂R (val_mem_mapVal_iff.mp h) h1)
  have hfaX : fs[t] a ∈ X :=
    val_mem_mapVal_iff.mp ((mem_union.mp ((show
      (fs[t] a).1 = f₂ b from hEq) ▸ hf₂range b)).resolve_left hnotL₂)
  rcases mem_image.mp hfaX with ⟨i, _, hiEq⟩
  have hit : i = t := hfsDisj i t (mem_inter.mpr
    ⟨mem_image.mpr ⟨a, mem_univ _, hiEq.symm⟩, hiEq ▸ hX_sub hfaX⟩)
  have hau : a = u := (hfsVal t).1 (by rw [← hiEq, hit])
  exact ⟨hau, f₂'.injective (hEq.symm.trans (by rw [hau, huv_eq]; rfl))⟩

/-- Key dense-bipartite gluing lemma: for any `C, α > 0`, there exists `N` such that every
bipartite graph `G` on `n ≥ N` vertices with bipartition `(L, R)` and at least `C * n ^ (1 + α)`
edges contains `vertexGlue H₁ H₂ u v` whenever every induced bipartite subgraph `G[L', R']` with
at least `e(G) / (48 * |V(H₁)|)` edges contains a copy of `H₁` mapping `u` into `R'` and a copy
of `H₂` mapping `v` into `R'`. -/
theorem exists_copy_vertexGlue_of_dense_bipartite {C α : ℝ} (hC : 0 < C) (hα : 0 < α) :
    ∃ N : ℕ, ∀ {W₁ : Type v₁} {W₂ : Type v₂} {V : Type u}
      [Fintype W₁] [Finite W₂] [Fintype V] [DecidableEq V]
      (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) (u : W₁) (v : W₂)
      (G : SimpleGraph V) [DecidableRel G.Adj] (L R : Finset V),
      Disjoint L R → L ∪ R = Finset.univ →
      (∀ x y, G.Adj x y → (x ∈ L ∧ y ∈ R) ∨ (x ∈ R ∧ y ∈ L)) →
      N ≤ Fintype.card V →
      C * (Fintype.card V : ℝ) ^ (1 + α) ≤ (G.edgeFinset.card : ℝ) →
      (∀ L' R' : Finset V, L' ⊆ L → R' ⊆ R →
        (G.edgeFinset.card : ℝ) / (48 * (Fintype.card W₁ : ℝ)) ≤
          ((G.between (L' : Set V) (R' : Set V)).edgeFinset.card : ℝ) →
        (∃ f₁ : Copy H₁ (G.between (L' : Set V) (R' : Set V)),
            f₁ u ∈ R' ∧ ∀ x, f₁ x ∈ L' ∪ R') ∧
        (∃ f₂ : Copy H₂ (G.between (L' : Set V) (R' : Set V)),
            f₂ v ∈ R' ∧ ∀ y, f₂ y ∈ L' ∪ R')) →
      vertexGlue H₁ H₂ u v ⊑ G := by
  obtain ⟨N₁, hgood⟩ := exists_isEpsGoodPartition.{u}
    (by norm_num : (0 : ℝ) < 1 / 4) (by positivity : (0 : ℝ) < C / 2) hα
  let M₁ : ℕ := max 1 N₁
  refine ⟨max 1 (Nat.ceil ((2 * (M₁ : ℝ) / C) ^ (1 / α))),
    fun {W₁ W₂ V} _ _ _ _ H₁ H₂ u v G _ L R hLR hunion hbip hN hdense hsub ↦ ?_⟩
  classical
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (le_max_left 1 _).trans hN
  have hG_pos : 0 < G.edgeFinset.card := by
    exact_mod_cast lt_of_lt_of_le (by positivity : (0 : ℝ) < C * (Fintype.card V : ℝ) ^
      (1 + α)) hdense
  obtain ⟨S, ⟨x₀, hx₀⟩, hS_edges, hS_deg⟩ :=
    exists_subgraph_card_edgeFinset_ge_half_and_minDegree G hG_pos
  have hdeg_lb : ∀ x : S, (C / 2) * (Fintype.card V : ℝ) ^ α ≤
    ((G.induce (S : Set V)).degree x : ℝ) :=
    fun x ↦ by
      have h1 : (G.edgeFinset.card : ℝ) ≤
        2 * (Fintype.card V : ℝ) * ((G.induce (S : Set V)).degree x : ℝ) := by
        exact_mod_cast hS_deg x
      rw [Real.rpow_add hn_pos, Real.rpow_one] at hdense
      exact le_of_mul_le_mul_left (by linarith) hn_pos
  have hS_card_ge : N₁ ≤ Fintype.card S := by
    have hdx : ((G.induce (S : Set V)).degree ⟨x₀, hx₀⟩ : ℝ) ≤ (Fintype.card S : ℝ) := by
      exact_mod_cast ((G.induce (S : Set V)).degree_lt_card_verts ⟨x₀, hx₀⟩).le
    have hbase_pos : 0 < 2 * (M₁ : ℝ) / C := by
      have : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast le_max_left 1 N₁
      positivity
    have hceil : (2 * (M₁ : ℝ) / C) ^ (1 / α) ≤ (Fintype.card V : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans hN)
    have hrpow := Real.rpow_le_rpow (by positivity) hceil hα.le
    rw [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hα.ne', Real.rpow_one] at hrpow
    have hmul := mul_le_mul_of_nonneg_left hrpow (by positivity : (0 : ℝ) ≤ C / 2)
    rw [show C / 2 * (2 * (M₁ : ℝ) / C) = (M₁ : ℝ) by field_simp] at hmul
    have hM1 : (N₁ : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast le_max_right 1 N₁
    exact_mod_cast (by linarith [hdeg_lb ⟨x₀, hx₀⟩] : (N₁ : ℝ) ≤ (Fintype.card S : ℝ))
  have hS_deg_S : ∀ x : S, (C / 2) * (Fintype.card S : ℝ) ^ α ≤
    ((G.induce (S : Set V)).degree x : ℝ) :=
    fun x ↦ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by rw [Fintype.card_coe]; exact_mod_cast card_le_univ S) hα.le) (by positivity)).trans
        (hdeg_lb x)
  obtain ⟨L₁, L₂, hgoodPart⟩ := hgood (G.induce (S : Set V))
    (Finset.univ.filter fun x : S ↦ x.1 ∈ L) (Finset.univ.filter fun x : S ↦ x.1 ∈ R)
    (Finset.disjoint_left.mpr fun _ hxL hxR ↦
      Finset.disjoint_left.mp hLR (mem_filter.mp hxL).2 (mem_filter.mp hxR).2)
    (by ext x; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
        exact mem_union.mp (hunion ▸ mem_univ x.1))
    (fun x y hxy ↦ (hbip x.1 y.1 hxy).imp
      (fun ⟨h1, h2⟩ ↦ ⟨mem_filter.mpr ⟨mem_univ _, h1⟩, mem_filter.mpr ⟨mem_univ _, h2⟩⟩)
      (fun ⟨h1, h2⟩ ↦ ⟨mem_filter.mpr ⟨mem_univ _, h1⟩, mem_filter.mpr ⟨mem_univ _, h2⟩⟩))
    hS_card_ge hS_deg_S
  exact exists_copy_vertexGlue_of_goodPartition H₁ H₂ u v G hLR hbip hS_edges hgoodPart hsub

end KeyGluingLemma

end Papers.arxiv_2501_12953
