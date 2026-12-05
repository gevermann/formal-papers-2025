module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debanjana Kundu, Katharina Mueller,
   "Understanding ramification of branched {$\mathbb{Z}_p$}-covers", arXiv:2508.15677,
   https://arxiv.org/abs/2508.15677. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15677.SegmentalForests
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring

/-!
# Segmental Spanning Forest Counts for Line Graph Families

Formalization of Section 7.1 ("Line graph with multiple edges": Definition 7.1, Proposition 7.2,
Lemma 7.3) of Debanjana Kundu and Katharina Mueller, "Understanding ramification of branched
`ℤ_p`-covers" (`arXiv:2508.15677`), together with shared counting, cardinality, and reachability
helpers used across Section 7.
-/

public section

namespace Papers.arxiv_2508_15677

open TauCeti
open scoped Graph

/-! ### 0. Shared Counting, Cardinality, and Reachability Helpers -/

section Helpers

/-- A subset of edges `F` of a finite Serre graph `Γ` is a segmental 2-tree spanning forest
separating distinct vertices `v₁ ≠ v₂` if and only if `v₁` and `v₂` are disconnected in
`Γ.toGraph.restrict F`, every vertex reaches either `v₁` or `v₂`, and `F.ncard + 2 = |V(Γ)|`. -/
theorem isSegmentalForest_pair_iff_reach_and_ncard (Γ : SerreGraph) [Finite Γ.V]
    [Finite Γ.Edge] {v₁ v₂ : Γ.V} (hne : v₁ ≠ v₂) (F : Set Γ.Edge) :
    IsSegmentalForest Γ {v₁, v₂} F ↔
      ¬ (Γ.toGraph.restrict F).Reachable v₁ v₂ ∧
        (∀ u, (Γ.toGraph.restrict F).Reachable u v₁ ∨ (Γ.toGraph.restrict F).Reachable u v₂) ∧
        F.ncard + 2 = Nat.card Γ.V := by
  refine ⟨fun h ↦ ⟨((isSegmentalForest_pair_iff Γ hne F).mp h).2.1,
      ((isSegmentalForest_pair_iff Γ hne F).mp h).2.2,
      ((isSegmentalForest_pair_iff_ncard Γ hne F).mp h).2.2⟩,
    fun ⟨hnr, hall, _⟩ ↦ (isSegmentalForest_pair_iff Γ hne F).mpr ⟨?_, hnr, hall⟩⟩
  let H := Γ.toGraph.restrict F
  have hFV : Finite V(H) := by
    rw [Graph.vertexSet_restrict, Γ.vertexSet_toGraph]; exact Set.finite_univ.to_subtype
  have hFE : Finite E(H) := by
    rw [Graph.edgeSet_restrict, Γ.edgeSet_toGraph, Set.univ_inter]
    exact (Set.toFinite F).to_subtype
  have hv1 : v₁ ∈ V(H) := by rw [Graph.vertexSet_restrict, Γ.vertexSet_toGraph]; trivial
  have hv2 : v₂ ∈ V(H) := by rw [Graph.vertexSet_restrict, Γ.vertexSet_toGraph]; trivial
  have hcomp : H.componentCount = 2 := by
    rw [Graph.componentCount_def]
    let e : Bool ≃ H.ConnectedComponent := Equiv.ofBijective
      (fun b ↦ if b then H.connectedComponentOf v₂ hv2 else H.connectedComponentOf v₁ hv1)
      ⟨fun b₁ b₂ hb ↦ by
        cases b₁ <;> cases b₂
        · rfl
        · exact absurd ((Graph.connectedComponentOf_eq_connectedComponentOf_iff hv1 hv2).mp hb) hnr
        · exact absurd
            ((Graph.connectedComponentOf_eq_connectedComponentOf_iff hv1 hv2).mp hb.symm) hnr
        · rfl,
       fun C ↦ by
        obtain ⟨u, hu⟩ := C.property.nonempty
        have huH : u ∈ V(H) := by rw [Graph.vertexSet_restrict, Γ.vertexSet_toGraph]; trivial
        rcases hall u with h1 | h2
        · refine ⟨false, ?_⟩; change H.connectedComponentOf v₁ hv1 = C
          rw [C.eq_connectedComponentOf hu]
          exact (Graph.connectedComponentOf_eq_connectedComponentOf_iff hv1 huH).mpr h1.symm
        · refine ⟨true, ?_⟩; change H.connectedComponentOf v₂ hv2 = C
          rw [C.eq_connectedComponentOf hu]
          exact (Graph.connectedComponentOf_eq_connectedComponentOf_iff hv2 huH).mpr h2.symm⟩
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hcyc := H.ncard_vertexSet_add_cyclomaticNumber
  rw [Graph.vertexSet_restrict, Γ.vertexSet_toGraph, Set.ncard_univ,
    Graph.edgeSet_restrict, Γ.edgeSet_toGraph, Set.univ_inter, hcomp] at hcyc
  exact H.cyclomaticNumber_eq_zero_iff_isForest.mp (by omega)

private theorem mem_spanningTreeSets_iff_forall_reachable_and_ncard (Γ : SerreGraph) [Finite Γ.V]
    [Finite Γ.Edge] (v₀ : Γ.V) (F : Set Γ.Edge) :
    F ∈ Γ.toGraph.spanningTreeSets ↔
      (∀ u, (Γ.toGraph.restrict F).Reachable u v₀) ∧ F.ncard + 1 = Nat.card Γ.V := by
  have hFV : Finite V(Γ.toGraph) := by rw [Γ.vertexSet_toGraph]; exact Set.finite_univ.to_subtype
  have hFE : Finite E(Γ.toGraph) := by rw [Γ.edgeSet_toGraph]; exact Set.finite_univ.to_subtype
  rw [Graph.mem_spanningTreeSets_iff_connected_and_ncard, Γ.edgeSet_toGraph, Γ.vertexSet_toGraph,
    Set.ncard_univ, and_iff_right (Set.subset_univ F), Graph.connected_iff_forall_reachable]
  exact and_congr_left fun _ ↦ ⟨fun ⟨_, h⟩ u ↦ h (by simp) (by simp),
    fun h ↦ ⟨⟨v₀, by simp⟩, fun x y _ _ ↦ (h x).trans (h y).symm⟩⟩

/-- An oriented edge `d` with source `x` and reversed source `y` gives a link between `x` and `y`
in `Γ.toGraph`. -/
theorem isLink_of_edge_eq {Γ : SerreGraph} (d : Γ.E) {x y : Γ.V}
    (hx : Γ.src d = x) (hy : Γ.src (Γ.rev d) = y) :
    Γ.toGraph.IsLink (Γ.edge d) x y := by
  rw [Γ.toGraph_isLink, Γ.edgeEnds_edge, Γ.tgt_def, hx, hy]

/-- Transporting a vertex predicate equivalence across any endpoint presentation of a link. -/
theorem prop_iff_of_isLink {Γ : SerreGraph} (P : Γ.V → Prop) {q : Γ.Edge}
    {x₀ y₀ : Γ.V} (h0 : Γ.toGraph.IsLink q x₀ y₀) (hxy : P x₀ ↔ P y₀)
    {a b : Γ.V} (hl : Γ.toGraph.IsLink q a b) : P a ↔ P b := by
  rcases h0.isLink_iff.mp hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hxy, hxy.symm]

/-- Cut separation lemma: if no edge in `F` crosses the vertex cut `P`, then no vertex satisfying
`P` can reach a vertex not satisfying `P` in `Γ.toGraph.restrict F`. -/
theorem not_reachable_of_cut {Γ : SerreGraph} {F : Set Γ.Edge} (P : Γ.V → Prop)
    (hP : ∀ q ∈ F, ∀ a b, Γ.toGraph.IsLink q a b → (P a ↔ P b))
    {x y : Γ.V} (hx : P x) (hy : ¬ P y) : ¬ (Γ.toGraph.restrict F).Reachable x y := fun hr ↦ by
  obtain ⟨_, ⟨w⟩⟩ := Graph.reachable_def.mp hr
  have aux : ∀ {a b : Γ.V}, (Γ.toGraph.restrict F).Walk a b → (P a ↔ P b) := fun p ↦ by
    induction p with
    | nil => exact Iff.rfl
    | @cons a b _ e he _ ih => exact (hP e he.1 a b he.2).trans ih
  exact hy ((aux w).mp hx)

/-- Stepwise reachability along an indexed chain `mkV a, mkV (a + 1), ..., mkV b` in
`Γ.toGraph.restrict F`. -/
theorem fin_reachable_interval {Γ : SerreGraph} {N : ℕ} (mkV : ∀ i, i < N → Γ.V)
    (F : Set Γ.Edge) {a b : ℕ} (hab : a ≤ b) (hb : b < N)
    (hstep : ∀ i (hi : i + 1 < N), a ≤ i → i < b →
      ∃ q ∈ F, Γ.toGraph.IsLink q (mkV i (by omega)) (mkV (i + 1) hi)) :
    (Γ.toGraph.restrict F).Reachable (mkV a (by omega)) (mkV b hb) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero =>
    exact Graph.Reachable.refl (by rw [Graph.vertexSet_restrict, Γ.vertexSet_toGraph]; trivial)
  | succ d ih =>
    obtain ⟨q, hq, hl⟩ := hstep (a + d) hb (Nat.le_add_right a d) (Nat.lt_succ_self _)
    exact (ih (Nat.le_add_right a d) (by omega) fun i hi h1 h2 ↦ hstep i hi h1 (by omega)).trans
      (Graph.IsLink.reachable ⟨hq, hl⟩)

/-- Cardinality of the half-open interval `{x : Fin N // a ≤ x.1 ∧ x.1 < b}` for `b ≤ N`. -/
theorem fin_card_ico {N : ℕ} (a b : ℕ) (hbN : b ≤ N) :
    Nat.card {x : Fin N // a ≤ x.1 ∧ x.1 < b} = b - a := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Nat.card_Ico a b]
  refine Finset.card_bij (fun x _ ↦ x.1)
    (fun _ hx ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hx).2) (fun _ _ _ _ h ↦ Fin.ext h)
    fun y hy ↦ ⟨⟨y, by have := (Finset.mem_Ico.mp hy).2; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hy⟩, rfl⟩

/-- Cardinality of `{x : Fin N // x.1 < b}` for `b ≤ N`. -/
theorem fin_card_lt {N : ℕ} (b : ℕ) (hbN : b ≤ N) :
    Nat.card {x : Fin N // x.1 < b} = b := by
  let e : {x : Fin N // x.1 < b} ≃ {x : Fin N // 0 ≤ x.1 ∧ x.1 < b} :=
    Equiv.subtypeEquivRight fun _ ↦ ⟨fun h ↦ ⟨Nat.zero_le _, h⟩, fun h ↦ h.2⟩
  rw [Nat.card_congr e, fin_card_ico 0 b hbN, Nat.sub_zero]

/-- Cardinality of `{x : Fin N // a ≤ x.1}`. -/
theorem fin_card_ge {N : ℕ} (a : ℕ) : Nat.card {x : Fin N // a ≤ x.1} = N - a := by
  let e : {x : Fin N // a ≤ x.1} ≃ {x : Fin N // a ≤ x.1 ∧ x.1 < N} :=
    Equiv.subtypeEquivRight fun x ↦ ⟨fun h ↦ ⟨h, x.2⟩, fun h ↦ h.1⟩
  rw [Nat.card_congr e, fin_card_ico a N le_rfl]

/-- Equality of complements in `Set.univ` implies equality of sets. -/
theorem sdiff_eq_of_eq {α : Type*} {s t : Set α}
    (h : (Set.univ \ s : Set α) = Set.univ \ t) : s = t := by
  ext x
  have hx : x ∉ s ↔ x ∉ t := by simpa using congrArg (x ∈ ·) h
  exact not_iff_not.mp hx

private theorem compl_ncard_eq_two {α : Type*} [Finite α] {F : Set α} {N : ℕ}
    (hcard : Nat.card α = N) (hF : F.ncard + 2 = N) :
    ∃ e₁ e₂ : α, e₁ ≠ e₂ ∧ F = Set.univ \ {e₁, e₂} := by
  have h1 := Set.ncard_add_ncard_compl F (Set.toFinite F); rw [hcard] at h1
  obtain ⟨e₁, e₂, hne, hc⟩ := Set.ncard_eq_two.mp (show Fᶜ.ncard = 2 by omega)
  refine ⟨e₁, e₂, hne, ?_⟩; ext q
  have hq := Set.ext_iff.mp hc q; simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_univ,
    true_and] at hq ⊢; tauto

/-- Cardinality identity for `(Set.univ \ s).ncard + 2 = Vcard` on a finite type. -/
theorem ncard_sdiff_eq_add_two {α : Type*} [Finite α] {N Vcard : ℕ}
    (hcard : Nat.card α = N) {s : Set α} (hk : N + 2 = Vcard + s.ncard) :
    (Set.univ \ s).ncard + 2 = Vcard := by
  have hd := Set.ncard_sdiff (s := s) (t := Set.univ) (Set.subset_univ _)
  have hle : s.ncard ≤ (Set.univ : Set α).ncard :=
    Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  rw [Set.ncard_univ, hcard] at hd hle; omega

/-- Equality of two strictly ordered 2-element sets in `Fin N` implies coordinatewise equality. -/
theorem sorted_pair_eq {N : ℕ} {a b c d : Fin N} (hab : a.1 < b.1) (hcd : c.1 < d.1)
    (h : ({a, b} : Set (Fin N)) = {c, d}) : a = c ∧ b = d := by
  have h1 : a = c ∨ a = d := by simpa using h.subset (Or.inl rfl : a ∈ ({a, b} : Set (Fin N)))
  have h2 : b = c ∨ b = d := by simpa using h.subset (Or.inr rfl : b ∈ ({a, b} : Set (Fin N)))
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> first | exact ⟨rfl, rfl⟩ | omega

end Helpers

/-! ### 1. Section 7.1 — Line Graphs with Multiple Edges -/

section LineGraphs

/-- **Definition 7.1 (`arXiv:2508.15677`)**: a finite loopless Serre graph in which exactly two
vertices have a unique adjacent neighbor and every other vertex has two adjacent neighbors. -/
def IsLineGraph (Γ : SerreGraph) : Prop :=
  Finite Γ.V ∧ Finite Γ.E ∧ (∀ e : Γ.E, Γ.src e ≠ Γ.tgt e) ∧
    {v : Γ.V | {w : Γ.V | Γ.toGraph.Adj v w}.ncard = 1}.ncard = 2 ∧
    ∀ v : Γ.V, {w : Γ.V | Γ.toGraph.Adj v w}.ncard = 1 ∨
      {w : Γ.V | Γ.toGraph.Adj v w}.ncard = 2

/-- Unfolding characterization of `IsLineGraph`. -/
theorem IsLineGraph_def (Γ : SerreGraph) :
    IsLineGraph Γ ↔
      Finite Γ.V ∧ Finite Γ.E ∧ (∀ e : Γ.E, Γ.src e ≠ Γ.tgt e) ∧
        {v : Γ.V | {w : Γ.V | Γ.toGraph.Adj v w}.ncard = 1}.ncard = 2 ∧
        ∀ v : Γ.V, {w : Γ.V | Γ.toGraph.Adj v w}.ncard = 1 ∨
          {w : Γ.V | Γ.toGraph.Adj v w}.ncard = 2 := Iff.rfl

/-- Concrete line graph on `k` vertices `0, ..., k - 1` with `m i` parallel undirected edges
between `i` and `i + 1` for each `i : Fin (k - 1)`. -/
@[expose] def multiLineGraph (k : ℕ) (m : Fin (k - 1) → ℕ) : SerreGraph where
  V := Fin k
  E := Σ i : Fin (k - 1), Fin (m i) × Bool
  src e := if e.2.2 then ⟨e.1.1 + 1, by omega⟩ else ⟨e.1.1, by omega⟩
  rev e := ⟨e.1, e.2.1, !e.2.2⟩
  rev_rev e := by rcases e with ⟨i, r, b⟩; cases b <;> rfl
  rev_ne e h := by rcases e with ⟨i, r, b⟩; cases b <;> simp at h

private def mlEdge (k : ℕ) (m : Fin (k - 1) → ℕ) (i : Fin (k - 1)) (r : Fin (m i)) :
    (multiLineGraph k m).Edge :=
  (multiLineGraph k m).edge (⟨i, r, false⟩ : (multiLineGraph k m).E)

private theorem mlEdge_injective (k : ℕ) (m : Fin (k - 1) → ℕ)
    {i₁ i₂ : Fin (k - 1)} {r₁ : Fin (m i₁)} {r₂ : Fin (m i₂)}
    (h : mlEdge k m i₁ r₁ = mlEdge k m i₂ r₂) :
    (⟨i₁, r₁⟩ : Σ i : Fin (k - 1), Fin (m i)) = ⟨i₂, r₂⟩ := by
  rcases ((multiLineGraph k m).edge_eq_iff ⟨i₁, r₁, false⟩ ⟨i₂, r₂, false⟩).mp h with h1 | h2
  · obtain rfl : i₁ = i₂ := congrArg Sigma.fst h1
    exact congrArg (Sigma.mk i₁) (congrArg Prod.fst (eq_of_heq (Sigma.ext_iff.mp h1).2))
  · have hb := congrArg (fun x : (multiLineGraph k m).E ↦ x.2.2) h2
    simp [multiLineGraph] at hb

private theorem mlEdge_surjective (k : ℕ) (m : Fin (k - 1) → ℕ) (q : (multiLineGraph k m).Edge) :
    ∃ (i : Fin (k - 1)) (r : Fin (m i)), mlEdge k m i r = q := by
  obtain ⟨⟨i, r, b⟩, rfl⟩ := (multiLineGraph k m).edge_surjective q
  cases b
  · exact ⟨i, r, rfl⟩
  · exact ⟨i, r, ((multiLineGraph k m).edge_rev (⟨i, r, false⟩ : (multiLineGraph k m).E)).symm⟩

private theorem mlEdge_isLink (k : ℕ) (m : Fin (k - 1) → ℕ) (i : Fin (k - 1)) (r : Fin (m i)) :
    (multiLineGraph k m).toGraph.IsLink (mlEdge k m i r)
      (⟨i.1, by omega⟩ : (multiLineGraph k m).V)
      (⟨i.1 + 1, by omega⟩ : (multiLineGraph k m).V) :=
  isLink_of_edge_eq (Γ := multiLineGraph k m) ⟨i, r, false⟩ rfl rfl

private theorem multiLineGraph_reachable_step (k : ℕ) (m : Fin (k - 1) → ℕ)
    (F : Set (multiLineGraph k m).Edge) {a b : ℕ} (hab : a ≤ b) (hb : b < k)
    (hstep : ∀ j : Fin (k - 1), a ≤ j.1 → j.1 < b → ∃ r : Fin (m j), mlEdge k m j r ∈ F) :
    ((multiLineGraph k m).toGraph.restrict F).Reachable
      (⟨a, by omega⟩ : (multiLineGraph k m).V) (⟨b, hb⟩ : (multiLineGraph k m).V) :=
  fin_reachable_interval (Γ := multiLineGraph k m) (fun i hi ↦ (⟨i, hi⟩ : Fin k)) F hab hb
    fun i hi h1 h2 ↦ let ⟨r, hr⟩ := hstep ⟨i, by omega⟩ h1 h2
      ⟨mlEdge k m ⟨i, by omega⟩ r, hr, mlEdge_isLink k m ⟨i, by omega⟩ r⟩

/-- `multiLineGraph k m` is connected whenever `1 ≤ k` and every multiplicity is positive. -/
theorem multiLineGraph_connected (k : ℕ) (hk : 1 ≤ k) (m : Fin (k - 1) → ℕ)
    (hm : ∀ i, 0 < m i) : (multiLineGraph k m).Connected := by
  rw [← SerreGraph.connected_toGraph_iff, Graph.connected_iff_forall_reachable]
  let v₀ : (multiLineGraph k m).V := (⟨0, by omega⟩ : Fin k)
  refine ⟨⟨v₀, by rw [SerreGraph.vertexSet_toGraph]; trivial⟩, fun x y _ _ ↦ ?_⟩
  have h0 : ∀ u : (multiLineGraph k m).V, (multiLineGraph k m).toGraph.Reachable v₀ u := fun u ↦
    (multiLineGraph_reachable_step k m Set.univ (Nat.zero_le (u : Fin k).1) (u : Fin k).2
      fun j _ _ ↦ ⟨⟨0, hm j⟩, trivial⟩).mono Graph.restrict_le
  exact (h0 x).symm.trans (h0 y)

/-- `multiLineGraph k m` is a line graph in the sense of Definition 7.1 whenever `2 ≤ k` and
every multiplicity `m i` is positive. -/
theorem multiLineGraph_isLineGraph (k : ℕ) (hk : 2 ≤ k) (m : Fin (k - 1) → ℕ)
    (hm : ∀ i, 0 < m i) : IsLineGraph (multiLineGraph k m) := by
  have hadj : ∀ v w : Fin k, (multiLineGraph k m).toGraph.Adj v w ↔
      (v.1 + 1 = w.1 ∨ w.1 + 1 = v.1) := fun v w ↦ by
    refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun h ↦ h.elim
      (fun h ↦ ⟨mlEdge k m ⟨v.1, by omega⟩ ⟨0, hm _⟩,
        (mlEdge_isLink k m ⟨v.1, by omega⟩ ⟨0, hm _⟩).isLink_iff.mpr
          (Or.inl ⟨rfl, Fin.ext h⟩)⟩)
      (fun h ↦ ⟨mlEdge k m ⟨w.1, by omega⟩ ⟨0, hm _⟩,
        (mlEdge_isLink k m ⟨w.1, by omega⟩ ⟨0, hm _⟩).isLink_iff.mpr
          (Or.inr ⟨rfl, Fin.ext h⟩)⟩)⟩
    obtain ⟨i, r, rfl⟩ := mlEdge_surjective k m q
    rcases (mlEdge_isLink k m i r).isLink_iff.mp hq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      have := congrArg Fin.val h1 <;> have := congrArg Fin.val h2 <;> dsimp only at * <;> omega
  have hncard : ∀ v : Fin k, {w : Fin k | (multiLineGraph k m).toGraph.Adj v w}.ncard =
      if v.1 = 0 ∨ v.1 = k - 1 then 1 else 2 := fun v ↦ by
    by_cases h0 : v.1 = 0
    · have hs : {w : Fin k | (multiLineGraph k m).toGraph.Adj v w} = {(⟨1, by omega⟩ : Fin k)} := by
        ext w; simp only [Set.mem_ofPred_eq, hadj, Set.mem_singleton_iff, Fin.ext_iff]
        have := w.2; omega
      simp [h0, hs]
    · by_cases hk1 : v.1 = k - 1
      · have hs : {w : Fin k | (multiLineGraph k m).toGraph.Adj v w} =
            {(⟨k - 2, by omega⟩ : Fin k)} := by
          ext w; simp only [Set.mem_ofPred_eq, hadj, Set.mem_singleton_iff, Fin.ext_iff]
          have := w.2; omega
        simp [hk1, hs]
      · have hs : {w : Fin k | (multiLineGraph k m).toGraph.Adj v w} =
            {(⟨v.1 - 1, by omega⟩ : Fin k), (⟨v.1 + 1, by omega⟩ : Fin k)} := by
          ext w; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
            hadj, Fin.ext_iff]
          have := v.2; have := w.2; omega
        rw [ite_eq_right_iff.mpr (fun h ↦ (not_or.mpr ⟨h0, hk1⟩ h).elim), hs, Set.ncard_pair]
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
  refine ⟨inferInstanceAs (Finite (Fin k)),
    inferInstanceAs (Finite (Σ i : Fin (k - 1), Fin (m i) × Bool)),
    fun e ↦ by
      rw [(multiLineGraph k m).tgt_def e]
      rcases e with ⟨i, r, b⟩; cases b <;> simp [multiLineGraph],
    ?_, fun v ↦ by
      change {w : Fin k | (multiLineGraph k m).toGraph.Adj v w}.ncard = 1 ∨
        {w : Fin k | (multiLineGraph k m).toGraph.Adj v w}.ncard = 2
      rw [hncard v]; split_ifs <;> simp⟩
  have hset : {v : Fin k | {w : Fin k | (multiLineGraph k m).toGraph.Adj v w}.ncard = 1} =
      {(⟨0, by omega⟩ : Fin k), (⟨k - 1, by omega⟩ : Fin k)} := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      hncard v, Fin.ext_iff]
    split_ifs with h <;> simpa using h
  change {v : Fin k | {w : Fin k | (multiLineGraph k m).toGraph.Adj v w}.ncard = 1}.ncard = 2
  rw [hset, Set.ncard_pair]
  intro h; have := congrArg Fin.val h; dsimp only at this; omega

private theorem ml_not_reachable_of_missing_step (k : ℕ) (m : Fin (k - 1) → ℕ)
    (F : Set (multiLineGraph k m).Edge) (i : Fin (k - 1))
    (hmiss : ∀ r : Fin (m i), mlEdge k m i r ∉ F) {x y : (multiLineGraph k m).V}
    (hx : (x : Fin k).1 ≤ i.1) (hy : i.1 < (y : Fin k).1) :
    ¬ ((multiLineGraph k m).toGraph.restrict F).Reachable x y :=
  not_reachable_of_cut (fun v : (multiLineGraph k m).V ↦ (v : Fin k).1 ≤ i.1)
    (fun q hq _ _ hlink ↦ by
      obtain ⟨j, r, rfl⟩ := mlEdge_surjective k m q
      have hjne : j.1 ≠ i.1 := fun h ↦ by obtain rfl : j = i := Fin.ext h; exact hmiss r hq
      exact prop_iff_of_isLink (fun v : (multiLineGraph k m).V ↦ (v : Fin k).1 ≤ i.1)
        (mlEdge_isLink k m j r) (by dsimp only; omega) hlink)
    hx (by omega)

/-- Spanning trees of `multiLineGraph k m` correspond bijectively to choosing one edge copy
`r i : Fin (m i)` at each step `i : Fin (k - 1)`. -/
theorem spanningTreeCount_multiLineGraph (k : ℕ) (hk : 1 ≤ k) (m : Fin (k - 1) → ℕ) :
    (multiLineGraph k m).toGraph.spanningTreeCount = ∏ i : Fin (k - 1), m i := by
  let Γ := multiLineGraph k m
  have hFV : Finite Γ.V := inferInstanceAs (Finite (Fin k))
  have hFE : Finite Γ.E := inferInstanceAs (Finite (Σ i : Fin (k - 1), Fin (m i) × Bool))
  have hFEdge : Finite Γ.Edge := Finite.of_surjective _ Γ.edge_surjective
  let v₀ : Γ.V := (⟨0, by omega⟩ : Fin k)
  let toSet : (∀ i : Fin (k - 1), Fin (m i)) → Set Γ.Edge :=
    fun f ↦ Set.range fun i ↦ mlEdge k m i (f i)
  have hInj : Function.Injective toSet := fun f₁ f₂ h ↦ funext fun i ↦ by
    obtain ⟨j, hj⟩ : mlEdge k m i (f₁ i) ∈ toSet f₂ := h ▸ ⟨i, rfl⟩
    have hp := mlEdge_injective k m hj.symm
    obtain rfl : i = j := (Sigma.ext_iff.mp hp).1
    exact eq_of_heq (Sigma.ext_iff.mp hp).2
  have hMem : ∀ f, toSet f ∈ Γ.toGraph.spanningTreeSets := fun f ↦ by
    rw [mem_spanningTreeSets_iff_forall_reachable_and_ncard Γ v₀]
    refine ⟨fun u ↦ (multiLineGraph_reachable_step k m (toSet f) (Nat.zero_le (u : Fin k).1)
      (u : Fin k).2 fun j _ _ ↦ ⟨f j, j, rfl⟩).symm, ?_⟩
    rw [Set.ncard_range_of_injective fun _ _ h ↦ congrArg Sigma.fst (mlEdge_injective k m h),
      Nat.card_fin]
    change k - 1 + 1 = Nat.card (Fin k); rw [Nat.card_fin]; omega
  have hSurj : ∀ T ∈ Γ.toGraph.spanningTreeSets, ∃ f, toSet f = T := fun T hT ↦ by
    rw [mem_spanningTreeSets_iff_forall_reachable_and_ncard Γ v₀] at hT
    have hex : ∀ i : Fin (k - 1), ∃ r : Fin (m i), mlEdge k m i r ∈ T := fun i ↦ by
      by_contra hnone; push Not at hnone
      exact ml_not_reachable_of_missing_step k m T i hnone (le_refl i.1) (Nat.lt_succ_self i.1)
        ((hT.1 (⟨i.1, by omega⟩ : Fin k)).trans (hT.1 (⟨i.1 + 1, by omega⟩ : Fin k)).symm)
    choose f hf using hex
    refine ⟨f, Set.eq_of_subset_of_ncard_le (by rintro _ ⟨i, rfl⟩; exact hf i) ?_
      (Set.toFinite T)⟩
    have h1 := ((mem_spanningTreeSets_iff_forall_reachable_and_ncard Γ v₀ _).mp (hMem f)).2
    have h2 := hT.2; omega
  have e : (∀ i : Fin (k - 1), Fin (m i)) ≃ Γ.toGraph.spanningTreeSets :=
    Equiv.ofBijective (fun f ↦ ⟨toSet f, hMem f⟩)
      ⟨fun _ _ h ↦ hInj (congrArg Subtype.val h), fun ⟨T, hT⟩ ↦
        let ⟨f, hf⟩ := hSurj T hT; ⟨f, Subtype.ext hf⟩⟩
  rw [Graph.spanningTreeCount_def, ← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_pi]; simp

/-- **Proposition 7.2 (`arXiv:2508.15677`, exact `ℕ` form)**: for a multi-edge line graph on
`k ≥ 2` vertices with end-vertices `0` and `k - 1`, the number of segmental 2-tree spanning
forests equals `∑ i, ∏ j ≠ i, m j`. -/
theorem segmentalForestCount_multiLineGraph (k : ℕ) (hk : 2 ≤ k) (m : Fin (k - 1) → ℕ) :
    segmentalForestCount (multiLineGraph k m) {⟨0, by omega⟩, ⟨k - 1, by omega⟩} =
      ∑ i : Fin (k - 1), ∏ j ∈ Finset.univ.erase i, m j := by
  let Γ := multiLineGraph k m
  have hFV : Finite Γ.V := inferInstanceAs (Finite (Fin k))
  have hFE : Finite Γ.E := inferInstanceAs (Finite (Σ i : Fin (k - 1), Fin (m i) × Bool))
  have hFEdge : Finite Γ.Edge := Finite.of_surjective _ Γ.edge_surjective
  let v₀ : Γ.V := (⟨0, by omega⟩ : Fin k); let v₁ : Γ.V := (⟨k - 1, by omega⟩ : Fin k)
  have hne : v₀ ≠ v₁ := by intro h; have : (0 : ℕ) = k - 1 := congrArg Fin.val h; omega
  let Idx := Σ i : Fin (k - 1), ∀ j : {j : Fin (k - 1) // j ∈ Finset.univ.erase i}, Fin (m j.1)
  let toSet : Idx → Set Γ.Edge :=
    fun p ↦ Set.range fun j : {j : Fin (k - 1) // j ∈ Finset.univ.erase p.1} ↦
      mlEdge k m j.1 (p.2 j)
  have hMem : ∀ p : Idx, IsSegmentalForest Γ {v₀, v₁} (toSet p) := fun p ↦ by
    rw [isSegmentalForest_pair_iff_reach_and_ncard Γ hne]
    have hmiss : ∀ r : Fin (m p.1), mlEdge k m p.1 r ∉ toSet p := by
      rintro r ⟨⟨j, hj⟩, hEq⟩
      exact (Finset.mem_erase.mp hj).1 (congrArg Sigma.fst (mlEdge_injective k m hEq))
    refine ⟨ml_not_reachable_of_missing_step k m (toSet p) p.1 hmiss (Nat.zero_le _) p.1.2,
      fun u ↦ ?_, ?_⟩
    · have hp : ∀ j : Fin (k - 1), j ≠ p.1 → ∃ r : Fin (m j), mlEdge k m j r ∈ toSet p :=
        fun j hj ↦
          let mem := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
          ⟨p.2 ⟨j, mem⟩, ⟨j, mem⟩, rfl⟩
      by_cases hu : (u : Fin k).1 ≤ p.1.1
      · exact Or.inl (multiLineGraph_reachable_step k m (toSet p) (Nat.zero_le _) (u : Fin k).2
          fun j _ hj ↦ hp j (fun h ↦ by subst h; omega)).symm
      · exact Or.inr (multiLineGraph_reachable_step k m (toSet p)
          (show (u : Fin k).1 ≤ k - 1 by have := (u : Fin k).2; omega)
          (show k - 1 < k by omega) fun j hj _ ↦ hp j (fun h ↦ by subst h; omega))
    · have hinj : Function.Injective
          (fun j : {j : Fin (k - 1) // j ∈ Finset.univ.erase p.1} ↦ mlEdge k m j.1 (p.2 j)) :=
        fun _ _ h ↦ Subtype.ext (congrArg Sigma.fst (mlEdge_injective k m h))
      rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_coe,
        Finset.card_erase_of_mem (Finset.mem_univ p.1), Finset.card_fin]
      change k - 1 - 1 + 2 = Nat.card (Fin k); rw [Nat.card_fin]; omega
  have hInj : Function.Injective toSet := fun ⟨i₁, f₁⟩ ⟨i₂, f₂⟩ h ↦ by
    have hi : i₁ = i₂ := by
      by_contra hne_i
      let mem := Finset.mem_erase.mpr ⟨hne_i, Finset.mem_univ i₁⟩
      obtain ⟨⟨j, hj⟩, hjEq⟩ : mlEdge k m i₁ (f₂ ⟨i₁, mem⟩) ∈ toSet ⟨i₁, f₁⟩ :=
        h ▸ ⟨⟨i₁, mem⟩, rfl⟩
      exact (Finset.mem_erase.mp hj).1 (congrArg Sigma.fst (mlEdge_injective k m hjEq))
    subst hi; refine Sigma.ext rfl (heq_of_eq (funext fun j ↦ ?_))
    obtain ⟨j', hj'⟩ : mlEdge k m j.1 (f₁ j) ∈ toSet ⟨i₁, f₂⟩ := h ▸ ⟨j, rfl⟩
    have hp := mlEdge_injective k m hj'.symm
    obtain rfl : j = j' := Subtype.ext (Sigma.ext_iff.mp hp).1
    exact eq_of_heq (Sigma.ext_iff.mp hp).2
  have hSurj : ∀ F ∈ segmentalForestSets Γ {v₀, v₁}, ∃ p, toSet p = F := fun F hF ↦ by
    rw [mem_segmentalForestSets_iff, isSegmentalForest_pair_iff_reach_and_ncard Γ hne] at hF
    obtain ⟨i, hi_miss⟩ : ∃ i : Fin (k - 1), ∀ r : Fin (m i), mlEdge k m i r ∉ F := by
      by_contra hall; push Not at hall
      exact hF.1 (multiLineGraph_reachable_step k m F (Nat.zero_le _) (show k - 1 < k by omega)
        fun j _ _ ↦ hall j)
    have hother : ∀ j : {j : Fin (k - 1) // j ∈ Finset.univ.erase i},
        ∃ r : Fin (m j.1), mlEdge k m j.1 r ∈ F := fun ⟨j, hj⟩ ↦ by
      have hjne' : j.1 ≠ i.1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
      by_contra hnone; push Not at hnone
      by_cases hlt : j.1 < i.1
      · rcases hF.2.1 (⟨j.1 + 1, by omega⟩ : Fin k) with h1 | h2
        · exact ml_not_reachable_of_missing_step k m F j hnone (Nat.zero_le _)
            (Nat.lt_succ_self j.1) h1.symm
        · exact ml_not_reachable_of_missing_step k m F i hi_miss (by dsimp; omega) i.2 h2
      · rcases hF.2.1 (⟨j.1, by omega⟩ : Fin k) with h1 | h2
        · exact ml_not_reachable_of_missing_step k m F i hi_miss (Nat.zero_le _) (by dsimp; omega)
            h1.symm
        · exact ml_not_reachable_of_missing_step k m F j hnone (le_refl j.1) j.2 h2
    choose f hf using hother
    refine ⟨⟨i, f⟩, Set.eq_of_subset_of_ncard_le (by rintro _ ⟨j, rfl⟩; exact hf j) ?_
      (Set.toFinite F)⟩
    have h1 := ((isSegmentalForest_pair_iff_reach_and_ncard Γ hne _).mp (hMem ⟨i, f⟩)).2.2
    have h2 := hF.2.2; omega
  have e : Idx ≃ segmentalForestSets Γ {v₀, v₁} :=
    Equiv.ofBijective (fun p ↦ ⟨toSet p, (mem_segmentalForestSets_iff ..).mpr (hMem p)⟩)
      ⟨fun _ _ h ↦ hInj (congrArg Subtype.val h), fun ⟨F, hF⟩ ↦
        let ⟨p, hp⟩ := hSurj F hF; ⟨p, Subtype.ext hp⟩⟩
  rw [segmentalForestCount_def, ← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.card_pi, Finset.prod_coe_sort (Finset.univ.erase i) (fun j ↦ Nat.card (Fin (m j)))]
  simp

/-- **Proposition 7.2 (`arXiv:2508.15677`, `ℚ` form)**:
`F_2(Γ) = κ(Γ) * ∑ i, 1 / m_i` when every multiplicity `m i` is positive. -/
theorem segmentalForestCount_multiLineGraph_rat (k : ℕ) (hk : 2 ≤ k) (m : Fin (k - 1) → ℕ)
    (hm : ∀ i, 0 < m i) :
    (segmentalForestCount (multiLineGraph k m) {⟨0, by omega⟩, ⟨k - 1, by omega⟩} : ℚ) =
      ((multiLineGraph k m).toGraph.spanningTreeCount : ℚ) *
        ∑ i : Fin (k - 1), (1 : ℚ) / (m i : ℚ) := by
  rw [segmentalForestCount_multiLineGraph k hk m, spanningTreeCount_multiLineGraph k (by omega) m]
  push_cast; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmi : (m i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hm i).ne'
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (m j : ℚ)) (Finset.mem_univ i)]
  field_simp [hmi]

/-- Specialization of `multiLineGraph` to a simple path on `k` vertices (all `1`s). -/
@[expose] def pathGraph (k : ℕ) : SerreGraph := multiLineGraph k (fun _ ↦ 1)

/-- The simple path on `k ≥ 1` vertices has `1` spanning tree. -/
theorem spanningTreeCount_pathGraph (k : ℕ) (hk : 1 ≤ k) :
    (pathGraph k).toGraph.spanningTreeCount = 1 := by
  simp [pathGraph, spanningTreeCount_multiLineGraph k hk]

/-- The simple path on `k ≥ 2` vertices has `k - 1` segmental 2-tree spanning forests separating
its end-vertices. -/
theorem segmentalForestCount_pathGraph (k : ℕ) (hk : 2 ≤ k) :
    segmentalForestCount (pathGraph k) {⟨0, by omega⟩, ⟨k - 1, by omega⟩} = k - 1 := by
  change segmentalForestCount (multiLineGraph k (fun _ ↦ 1))
    {⟨0, by omega⟩, ⟨k - 1, by omega⟩} = _
  rw [segmentalForestCount_multiLineGraph k hk]; simp

/-- Modified line graph `L(k; n, m)` (1-indexed vertices `1, ..., k`): the simple path on `Fin k`
plus one additional undirected edge joining `v_n` (`⟨n - 1, _⟩`) and `v_m` (`⟨m - 1, _⟩`). -/
@[expose] def modifiedLineGraph (k n m : ℕ) (hn : 1 ≤ n) (hnm : n < m) (hm : m ≤ k) :
    SerreGraph where
  V := Fin k
  E := (Fin (k - 1) × Bool) ⊕ Bool
  src
    | .inl (j, false) => ⟨j.1, by omega⟩
    | .inl (j, true) => ⟨j.1 + 1, by omega⟩
    | .inr false => ⟨n - 1, by omega⟩
    | .inr true => ⟨m - 1, by omega⟩
  rev
    | .inl (j, b) => .inl (j, !b)
    | .inr b => .inr (!b)
  rev_rev e := by rcases e with ⟨j, b⟩ | b <;> cases b <;> rfl
  rev_ne e h := by rcases e with ⟨j, b⟩ | b <;> cases b <;> simp at h

private def modLinePathEdge (k n m : ℕ) (hn : 1 ≤ n) (hnm : n < m) (hm : m ≤ k)
    (j : Fin (k - 1)) : (modifiedLineGraph k n m hn hnm hm).Edge :=
  (modifiedLineGraph k n m hn hnm hm).edge (.inl (j, false))

private def modLineChord (k n m : ℕ) (hn : 1 ≤ n) (hnm : n < m) (hm : m ≤ k) :
    (modifiedLineGraph k n m hn hnm hm).Edge :=
  (modifiedLineGraph k n m hn hnm hm).edge (.inr false)

private theorem modLinePathEdge_injective (k n m : ℕ) (hn : 1 ≤ n) (hnm : n < m) (hm : m ≤ k) :
    Function.Injective (modLinePathEdge k n m hn hnm hm) := fun j₁ j₂ h ↦ by
  let Γ := modifiedLineGraph k n m hn hnm hm
  rcases (Γ.edge_eq_iff (.inl (j₁, false)) (.inl (j₂, false))).mp h with h1 | h2
  · exact congrArg Prod.fst (Sum.inl.inj h1)
  · have hb := congrArg (fun x : Γ.E ↦ match x with | .inl (_, b) => b | .inr b => b) h2
    simp [Γ, modifiedLineGraph] at hb

private theorem modLinePathEdge_ne_chord (k n m : ℕ) (hn : 1 ≤ n) (hnm : n < m) (hm : m ≤ k)
    (j : Fin (k - 1)) :
    modLinePathEdge k n m hn hnm hm j ≠ modLineChord k n m hn hnm hm := fun h ↦ by
  rcases ((modifiedLineGraph k n m hn hnm hm).edge_eq_iff
    (.inl (j, false)) (.inr false)).mp h with h1 | h2
  · cases h1
  · cases h2

private theorem modLineEdge_cases (k n m : ℕ) (hn : 1 ≤ n) (hnm : n < m) (hm : m ≤ k)
    (q : (modifiedLineGraph k n m hn hnm hm).Edge) :
    (∃ j : Fin (k - 1), q = modLinePathEdge k n m hn hnm hm j) ∨
      q = modLineChord k n m hn hnm hm := by
  let Γ := modifiedLineGraph k n m hn hnm hm
  obtain ⟨e, rfl⟩ := Γ.edge_surjective q
  rcases e with ⟨j, b⟩ | b <;> cases b
  exacts [Or.inl ⟨j, rfl⟩, Or.inl ⟨j, Γ.edge_rev (.inl (j, false) : Γ.E)⟩,
    Or.inr rfl, Or.inr (Γ.edge_rev (.inr false : Γ.E))]

private theorem modLinePathEdge_isLink (k n m : ℕ) (hn : 1 ≤ n) (hnm : n < m) (hm : m ≤ k)
    (j : Fin (k - 1)) :
    (modifiedLineGraph k n m hn hnm hm).toGraph.IsLink (modLinePathEdge k n m hn hnm hm j)
      (⟨j.1, by omega⟩ : (modifiedLineGraph k n m hn hnm hm).V)
      (⟨j.1 + 1, by omega⟩ : (modifiedLineGraph k n m hn hnm hm).V) :=
  isLink_of_edge_eq (Γ := modifiedLineGraph k n m hn hnm hm) (.inl (j, false)) rfl rfl

private theorem modLineChord_isLink (k n m : ℕ) (hn : 1 ≤ n) (hnm : n < m) (hm : m ≤ k) :
    (modifiedLineGraph k n m hn hnm hm).toGraph.IsLink (modLineChord k n m hn hnm hm)
      (⟨n - 1, by omega⟩ : (modifiedLineGraph k n m hn hnm hm).V)
      (⟨m - 1, by omega⟩ : (modifiedLineGraph k n m hn hnm hm).V) :=
  isLink_of_edge_eq (Γ := modifiedLineGraph k n m hn hnm hm) (.inr false) rfl rfl

private theorem modLine_reachable_interval (k n m : ℕ) (hn : 1 ≤ n) (hnm : n < m) (hm : m ≤ k)
    (F : Set (modifiedLineGraph k n m hn hnm hm).Edge) {a b : ℕ} (hab : a ≤ b) (hb : b < k)
    (hstep : ∀ j : Fin (k - 1), a ≤ j.1 → j.1 < b → modLinePathEdge k n m hn hnm hm j ∈ F) :
    ((modifiedLineGraph k n m hn hnm hm).toGraph.restrict F).Reachable
      (⟨a, by omega⟩ : (modifiedLineGraph k n m hn hnm hm).V)
      (⟨b, hb⟩ : (modifiedLineGraph k n m hn hnm hm).V) :=
  fin_reachable_interval (Γ := modifiedLineGraph k n m hn hnm hm) (fun i hi ↦ (⟨i, hi⟩ : Fin k))
    F hab hb fun i hi h1 h2 ↦
      ⟨modLinePathEdge k n m hn hnm hm ⟨i, by omega⟩, hstep ⟨i, by omega⟩ h1 h2,
        modLinePathEdge_isLink k n m hn hnm hm ⟨i, by omega⟩⟩

private theorem modLine_cut_sep (k n m : ℕ) (hn : 1 ≤ n) (hnm : n < m) (hm : m ≤ k)
    (F : Set (modifiedLineGraph k n m hn hnm hm).Edge) (c : Fin (k - 1))
    (hc : modLinePathEdge k n m hn hnm hm c ∉ F)
    (hch : modLineChord k n m hn hnm hm ∈ F → (n - 1 ≤ c.1 ↔ m - 1 ≤ c.1))
    {x y : (modifiedLineGraph k n m hn hnm hm).V} (hx : (x : Fin k).1 ≤ c.1)
    (hy : c.1 < (y : Fin k).1) :
    ¬ ((modifiedLineGraph k n m hn hnm hm).toGraph.restrict F).Reachable x y :=
  not_reachable_of_cut (fun v : (modifiedLineGraph k n m hn hnm hm).V ↦ (v : Fin k).1 ≤ c.1)
    (fun q hq _ _ hlink ↦ by
      rcases modLineEdge_cases k n m hn hnm hm q with ⟨j, rfl⟩ | rfl
      · have hjne : j.1 ≠ c.1 := fun h ↦ hc (Fin.ext h ▸ hq)
        exact prop_iff_of_isLink
          (fun v : (modifiedLineGraph k n m hn hnm hm).V ↦ (v : Fin k).1 ≤ c.1)
          (modLinePathEdge_isLink k n m hn hnm hm j) (by dsimp only; omega) hlink
      · exact prop_iff_of_isLink
          (fun v : (modifiedLineGraph k n m hn hnm hm).V ↦ (v : Fin k).1 ≤ c.1)
          (modLineChord_isLink k n m hn hnm hm) (hch hq) hlink)
    hx (by omega)

/-- `modifiedLineGraph k n m` is connected for all `1 ≤ n < m ≤ k`. -/
theorem modifiedLineGraph_connected (k n m : ℕ) (hn : 1 ≤ n) (hnm : n < m) (hm : m ≤ k) :
    (modifiedLineGraph k n m hn hnm hm).Connected := by
  rw [← SerreGraph.connected_toGraph_iff, Graph.connected_iff_forall_reachable]
  let v₀ : (modifiedLineGraph k n m hn hnm hm).V := (⟨0, by omega⟩ : Fin k)
  refine ⟨⟨v₀, by rw [SerreGraph.vertexSet_toGraph]; trivial⟩, fun x y _ _ ↦ ?_⟩
  have h0 : ∀ u : (modifiedLineGraph k n m hn hnm hm).V,
      (modifiedLineGraph k n m hn hnm hm).toGraph.Reachable v₀ u := fun u ↦
    (modLine_reachable_interval k n m hn hnm hm Set.univ (Nat.zero_le (u : Fin k).1) (u : Fin k).2
      (fun _ _ _ ↦ trivial)).mono Graph.restrict_le
  exact (h0 x).symm.trans (h0 y)

/-- **Lemma 7.3 (`arXiv:2508.15677`)**: for any `1 ≤ n < m ≤ k`, the modified line graph
`L(k; n, m)` has `(k - m + n) * (m - n + 1) - 1 = (m - n) * (k - m + n) + (k - m + n - 1)`
segmental 2-tree spanning forests separating `v_1` and `v_k`. -/
theorem segmentalForestCount_modifiedLineGraph (k n m : ℕ) (hn : 1 ≤ n) (hnm : n < m)
    (hm : m ≤ k) :
    segmentalForestCount (modifiedLineGraph k n m hn hnm hm) {⟨0, by omega⟩, ⟨k - 1, by omega⟩} =
      (k - m + n) * (m - n + 1) - 1 := by
  let Γ := modifiedLineGraph k n m hn hnm hm
  have hFV : Finite Γ.V := inferInstanceAs (Finite (Fin k))
  have hFE : Finite Γ.E := inferInstanceAs (Finite ((Fin (k - 1) × Bool) ⊕ Bool))
  have hFEdge : Finite Γ.Edge := Finite.of_surjective _ Γ.edge_surjective
  let pEdge := modLinePathEdge k n m hn hnm hm; let chord := modLineChord k n m hn hnm hm
  have hp_inj : Function.Injective pEdge := modLinePathEdge_injective k n m hn hnm hm
  have hp_ne_c : ∀ j, pEdge j ≠ chord := modLinePathEdge_ne_chord k n m hn hnm hm
  let v₀ : Γ.V := (⟨0, by omega⟩ : Fin k); let v₁ : Γ.V := (⟨k - 1, by omega⟩ : Fin k)
  have hne : v₀ ≠ v₁ := by intro h; have : (0 : ℕ) = k - 1 := congrArg Fin.val h; omega
  have hcardE : Nat.card Γ.Edge = k := by
    let eE : (Fin (k - 1) ⊕ Unit) ≃ Γ.Edge := Equiv.ofBijective
      (Sum.elim pEdge (fun _ ↦ chord))
      ⟨fun x y h ↦ by
        rcases x with j₁ | ⟨⟩ <;> rcases y with j₂ | ⟨⟩
        exacts [congrArg Sum.inl (hp_inj h), (hp_ne_c j₁ h).elim,
          (hp_ne_c j₂ h.symm).elim, rfl],
       fun q ↦ (modLineEdge_cases k n m hn hnm hm q).elim
        (fun ⟨j, hj⟩ ↦ ⟨.inl j, hj.symm⟩) (fun hj ↦ ⟨.inr (), hj.symm⟩)⟩
    rw [← Nat.card_congr eE, Nat.card_sum, Nat.card_fin, Nat.card_unique]; omega
  let P₁ := {x : Fin (k - 1) // n - 1 ≤ x.1 ∧ x.1 < m - 1} × {x : Fin (k - 1) // m - 1 ≤ x.1}
  let P₂ := {x : Fin (k - 1) // x.1 < n - 1} × {x : Fin (k - 1) // n - 1 ≤ x.1 ∧ x.1 < m - 1}
  let Idx := Fin (k - 1) ⊕ (P₁ ⊕ P₂)
  let toSet : Idx → Set Γ.Edge
    | .inl a => Set.univ \ {chord, pEdge a}
    | .inr (.inl (a, b)) => Set.univ \ {pEdge a.1, pEdge b.1}
    | .inr (.inr (a, b)) => Set.univ \ {pEdge a.1, pEdge b.1}
  have hseg2 : ∀ {a b : Fin (k - 1)}, a.1 < b.1 → ∀ {c d : ℕ} (hcd : c ≤ d) (hd : d < k),
      (d ≤ a.1 ∨ (a.1 < c ∧ d ≤ b.1) ∨ b.1 < c) →
      (Γ.toGraph.restrict (Set.univ \ {pEdge a, pEdge b})).Reachable
        (⟨c, by omega⟩ : Fin k) (⟨d, hd⟩ : Fin k) := fun {a b} hab {c d} hcd hd hreg ↦
    modLine_reachable_interval k n m hn hnm hm _ hcd hd fun j hj1 hj2 ↦
      ⟨trivial, fun h ↦ h.elim
        (fun he ↦ by obtain rfl := hp_inj he; rcases hreg with h | ⟨h1, h2⟩ | h <;> omega)
        (fun he ↦ by obtain rfl := hp_inj he; rcases hreg with h | ⟨h1, h2⟩ | h <;> omega)⟩
  have hch_of_2 : ∀ a b : Fin (k - 1),
      (Γ.toGraph.restrict (Set.univ \ {pEdge a, pEdge b})).IsLink chord
        (⟨n - 1, by omega⟩ : Fin k) (⟨m - 1, by omega⟩ : Fin k) := fun a b ↦
    ⟨⟨trivial, fun h ↦ h.elim (hp_ne_c a).symm (hp_ne_c b).symm⟩,
      modLineChord_isLink k n m hn hnm hm⟩
  have hVcard : Nat.card Γ.V = k := Nat.card_fin k
  have hnc2 : ∀ x y : Γ.Edge, x ≠ y → (Set.univ \ {x, y} : Set Γ.Edge).ncard + 2 = Nat.card Γ.V :=
    fun x y hxy ↦ ncard_sdiff_eq_add_two hcardE (by rw [Set.ncard_pair hxy, hVcard])
  have hB_iff : ∀ {a b : Fin (k - 1)}, a.1 < b.1 →
      (IsSegmentalForest Γ {v₀, v₁} (Set.univ \ {pEdge a, pEdge b}) ↔
        (n - 1 ≤ a.1 ∧ a.1 < m - 1 ∧ m - 1 ≤ b.1) ∨
        (a.1 < n - 1 ∧ n - 1 ≤ b.1 ∧ b.1 < m - 1)) := fun {a b} hab ↦ by
    let F : Set Γ.Edge := Set.univ \ {pEdge a, pEdge b}
    change IsSegmentalForest Γ {v₀, v₁} F ↔ _
    rw [isSegmentalForest_pair_iff_reach_and_ncard Γ hne]
    refine ⟨fun hF ↦ ?_, fun hcond ↦ ?_⟩
    · by_cases h1 : n - 1 ≤ a.1 ∧ a.1 < m - 1 ∧ m - 1 ≤ b.1
      · exact Or.inl h1
      · by_cases h2 : a.1 < n - 1 ∧ n - 1 ≤ b.1 ∧ b.1 < m - 1
        · exact Or.inr h2
        · exfalso; by_cases hlink : n - 1 ≤ a.1 ∧ b.1 < m - 1
          · exact hF.1 ((hseg2 hab (Nat.zero_le _) (by omega) (Or.inl hlink.1)).trans
              ((hch_of_2 a b).reachable.trans (hseg2 hab (by omega) (show k - 1 < k by omega)
                (Or.inr (Or.inr hlink.2)))))
          · have hs : (n - 1 ≤ a.1 ↔ m - 1 ≤ a.1) ∧ (n - 1 ≤ b.1 ↔ m - 1 ≤ b.1) := by omega
            rcases hF.2.1 (⟨a.1 + 1, by omega⟩ : Fin k) with h0 | h1'
            · exact modLine_cut_sep k n m hn hnm hm F a (fun ⟨_, h⟩ ↦ h (Or.inl rfl))
                (fun _ ↦ hs.1) (Nat.zero_le _) (Nat.lt_succ_self a.1) h0.symm
            · exact modLine_cut_sep k n m hn hnm hm F b (fun ⟨_, h⟩ ↦ h (Or.inr rfl))
                (fun _ ↦ hs.2) (show a.1 + 1 ≤ b.1 by omega) b.2 h1'
    · refine ⟨?_, fun u ↦ ?_, hnc2 (pEdge a) (pEdge b) fun h ↦
          hab.ne (congrArg Fin.val (hp_inj h))⟩
      · rcases hcond with ⟨_, _, _⟩ | ⟨_, _, _⟩
        · exact modLine_cut_sep k n m hn hnm hm F b (fun ⟨_, h⟩ ↦ h (Or.inr rfl))
            (fun _ ↦ by omega) (Nat.zero_le _) b.2
        · exact modLine_cut_sep k n m hn hnm hm F a (fun ⟨_, h⟩ ↦ h (Or.inl rfl))
            (fun _ ↦ by omega) (Nat.zero_le _) a.2
      · by_cases hu1 : (u : Fin k).1 ≤ a.1
        · exact Or.inl (hseg2 hab (Nat.zero_le _) (u : Fin k).2 (Or.inl hu1)).symm
        · by_cases hu2 : (u : Fin k).1 ≤ b.1
          · rcases hcond with ⟨ha1, ha2, hb⟩ | ⟨ha, hb1, hb2⟩
            · have hum : (Γ.toGraph.restrict F).Reachable u (⟨m - 1, by omega⟩ : Fin k) :=
                if hle : (u : Fin k).1 ≤ m - 1 then
                  hseg2 hab hle (by omega) (Or.inr (Or.inl ⟨by omega, hb⟩))
                else (hseg2 hab (by omega) (u : Fin k).2 (Or.inr (Or.inl ⟨by omega, hu2⟩))).symm
              exact Or.inl (hum.trans ((hch_of_2 a b).symm.reachable.trans
                (hseg2 hab (Nat.zero_le _) (by omega) (Or.inl ha1)).symm))
            · have hun : (Γ.toGraph.restrict F).Reachable u (⟨n - 1, by omega⟩ : Fin k) :=
                if hle : (u : Fin k).1 ≤ n - 1 then
                  hseg2 hab hle (by omega) (Or.inr (Or.inl ⟨by omega, hb1⟩))
                else (hseg2 hab (by omega) (u : Fin k).2 (Or.inr (Or.inl ⟨by omega, hu2⟩))).symm
              exact Or.inr (hun.trans ((hch_of_2 a b).reachable.trans
                (hseg2 hab (by omega) (show k - 1 < k by omega) (Or.inr (Or.inr (by omega))))))
          · exact Or.inr (hseg2 hab (show (u : Fin k).1 ≤ k - 1 by have := (u : Fin k).2; omega)
              (show k - 1 < k by omega) (Or.inr (Or.inr (by omega))))
  have hMem : ∀ idx : Idx, IsSegmentalForest Γ {v₀, v₁} (toSet idx) := fun idx ↦ by
    rcases idx with a | ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ | ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    · let F : Set Γ.Edge := Set.univ \ {chord, pEdge a}
      change IsSegmentalForest Γ {v₀, v₁} F
      rw [isSegmentalForest_pair_iff_reach_and_ncard Γ hne]
      refine ⟨modLine_cut_sep k n m hn hnm hm F a (fun ⟨_, h⟩ ↦ h (Or.inr rfl))
          (fun ⟨_, h⟩ ↦ (h (Or.inl rfl)).elim) (Nat.zero_le _) a.2, fun u ↦ ?_,
          hnc2 chord (pEdge a) (hp_ne_c a).symm⟩
      have hfree : ∀ j : Fin (k - 1), j ≠ a → pEdge j ∈ F :=
        fun j hj ↦ ⟨trivial, fun h ↦ h.elim (hp_ne_c j) (fun he ↦ hj (hp_inj he))⟩
      by_cases hu : (u : Fin k).1 ≤ a.1
      · exact Or.inl (modLine_reachable_interval k n m hn hnm hm F (Nat.zero_le _) (u : Fin k).2
          fun j _ hj ↦ hfree j (fun h ↦ by subst h; omega)).symm
      · exact Or.inr (modLine_reachable_interval k n m hn hnm hm F
          (show (u : Fin k).1 ≤ k - 1 by have := (u : Fin k).2; omega)
          (show k - 1 < k by omega) fun j hj _ ↦ hfree j (fun h ↦ by subst h; omega))
    · exact (hB_iff (Nat.lt_of_lt_of_le ha.2 hb)).mpr (Or.inl ⟨ha.1, ha.2, hb⟩)
    · exact (hB_iff (Nat.lt_of_lt_of_le ha hb.1)).mpr (Or.inr ⟨ha, hb.1, hb.2⟩)
  have hInj : Function.Injective toSet := fun x y h ↦ by
    have hpe : ∀ {a b c d : Fin (k - 1)}, a.1 < b.1 → c.1 < d.1 →
        (Set.univ \ {pEdge a, pEdge b} : Set Γ.Edge) = Set.univ \ {pEdge c, pEdge d} →
        a = c ∧ b = d := fun hab hcd heq ↦ by
      refine sorted_pair_eq hab hcd ?_
      ext r; simpa [hp_inj.eq_iff] using congrArg (pEdge r ∈ ·) (sdiff_eq_of_eq heq)
    have hc_not_pe : ∀ (a c d : Fin (k - 1)),
        (Set.univ \ {chord, pEdge a} : Set Γ.Edge) ≠ Set.univ \ {pEdge c, pEdge d} :=
      fun a c d heq ↦ by
        have hm : chord ∈ ({pEdge c, pEdge d} : Set Γ.Edge) :=
          sdiff_eq_of_eq heq ▸ (Or.inl rfl : chord ∈ ({chord, pEdge a} : Set Γ.Edge))
        exact hm.elim (hp_ne_c c).symm (hp_ne_c d).symm
    rcases x with a | ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ | ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ <;>
      rcases y with c | ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ | ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
    · have hm : pEdge a ∈ ({chord, pEdge c} : Set Γ.Edge) :=
        sdiff_eq_of_eq h ▸ (Or.inr rfl : pEdge a ∈ ({chord, pEdge a} : Set Γ.Edge))
      exact congrArg Sum.inl (hp_inj (hm.resolve_left (hp_ne_c a)))
    · exact (hc_not_pe a c d h).elim
    · exact (hc_not_pe a c d h).elim
    · exact (hc_not_pe c a b h.symm).elim
    · obtain ⟨h1, h2⟩ := hpe (Nat.lt_of_lt_of_le ha.2 hb) (Nat.lt_of_lt_of_le hc.2 hd) h
      subst h1 h2; rfl
    · obtain ⟨h1, _⟩ := hpe (Nat.lt_of_lt_of_le ha.2 hb) (Nat.lt_of_lt_of_le hc hd.1) h
      have := congrArg Fin.val h1; omega
    · exact (hc_not_pe c a b h.symm).elim
    · obtain ⟨h1, _⟩ := hpe (Nat.lt_of_lt_of_le ha hb.1) (Nat.lt_of_lt_of_le hc.2 hd) h
      have := congrArg Fin.val h1; omega
    · obtain ⟨h1, h2⟩ := hpe (Nat.lt_of_lt_of_le ha hb.1) (Nat.lt_of_lt_of_le hc hd.1) h
      subst h1 h2; rfl
  have hSurj : ∀ F ∈ segmentalForestSets Γ {v₀, v₁}, ∃ idx, toSet idx = F := fun F hF ↦ by
    rw [mem_segmentalForestSets_iff] at hF
    have hF' := (isSegmentalForest_pair_iff_reach_and_ncard Γ hne F).mp hF
    obtain ⟨e₁, e₂, he₁₂, hF_eq⟩ := compl_ncard_eq_two hcardE (hVcard ▸ hF'.2.2)
    rcases modLineEdge_cases k n m hn hnm hm e₁ with ⟨a, rfl⟩ | rfl <;>
      rcases modLineEdge_cases k n m hn hnm hm e₂ with ⟨b, rfl⟩ | rfl
    · have hab_ne : a ≠ b := fun h ↦ he₁₂ (by rw [h])
      wlog hab_lt : a.1 < b.1 generalizing a b
      · exact this b a he₁₂.symm (by rwa [Set.pair_comm]) hab_ne.symm (by omega)
      subst hF_eq
      rcases (hB_iff hab_lt).mp hF with ⟨ha1, ha2, hb⟩ | ⟨ha, hb1, hb2⟩
      · exact ⟨.inr (.inl (⟨a, ha1, ha2⟩, ⟨b, hb⟩)), rfl⟩
      · exact ⟨.inr (.inr (⟨a, ha⟩, ⟨b, hb1, hb2⟩)), rfl⟩
    · exact ⟨.inl a, by rw [hF_eq, Set.pair_comm]⟩
    · exact ⟨.inl b, hF_eq.symm⟩
    · exact absurd rfl he₁₂
  have e : Idx ≃ segmentalForestSets Γ {v₀, v₁} :=
    Equiv.ofBijective (fun idx ↦ ⟨toSet idx, (mem_segmentalForestSets_iff ..).mpr (hMem idx)⟩)
      ⟨fun _ _ h ↦ hInj (congrArg Subtype.val h), fun ⟨F, hF⟩ ↦
        let ⟨idx, hidx⟩ := hSurj F hF; ⟨idx, Subtype.ext hidx⟩⟩
  change segmentalForestCount Γ {v₀, v₁} = _
  rw [segmentalForestCount_def, ← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_sum,
    Nat.card_sum, Nat.card_fin, Nat.card_prod, Nat.card_prod,
    fin_card_ico (n - 1) (m - 1) (by omega), fin_card_ge (m - 1),
    fin_card_lt (n - 1) (by omega),
    show m - 1 - (n - 1) = m - n by omega, show k - 1 - (m - 1) = k - m by omega]
  have hpos : 1 ≤ (k - m + n) * (m - n + 1) := Nat.mul_pos (by omega) (by omega)
  zify [hpos, show m ≤ k by omega, show n ≤ m by omega, show 1 ≤ k by omega, show 1 ≤ n by omega]
  ring

/-- Algebraic identity matching the first displayed form of Lemma 7.3 (`arXiv:2508.15677`). -/
theorem segmentalForestCount_modifiedLineGraph_eq_add (k n m : ℕ) (hn : 1 ≤ n) (hnm : n < m)
    (hm : m ≤ k) :
    segmentalForestCount (modifiedLineGraph k n m hn hnm hm) {⟨0, by omega⟩, ⟨k - 1, by omega⟩} =
      (m - n) * (k - m + n) + (k - m + n - 1) := by
  rw [segmentalForestCount_modifiedLineGraph k n m hn hnm hm]
  have hpos : 1 ≤ (k - m + n) * (m - n + 1) := Nat.mul_pos (by omega) (by omega)
  zify [hpos, show m ≤ k by omega, show n ≤ m by omega, show 1 ≤ k - m + n by omega]; ring

end LineGraphs

end Papers.arxiv_2508_15677
