module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthekeyan Chandrasekaran, Chandra
   Chekuri, Shubhang Kulkarni, "Hypergraph Splitting-Off via Element-Connectivity Preserving
   Reductions", arXiv:2508.18637, https://arxiv.org/abs/2508.18637. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Cut
public import PaperLib.Combinatorics.Hypergraph.MultiHypergraph
public import Papers.arxiv_2508_18637.ElementConnectivity

import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

/-!
# Hypergraph Connectivity, Menger's Theorem (Lemma 1.3), and h-Splitting-Off (Definition 1.1)

This module formalizes:
- Hyperedge-connectivity `λ_H(u, v)` on `MultiHypergraph V E`.
- The exact bridge `λ_H(u, v) = κ'_{(G_H, V)}(u, v)` with element-connectivity on the bipartite
  incidence graph `H.leviGraph` (used in Lemma 2.1 Steps 1 and 6).
- **Lemma 1.3 (`lem:hyperedge-connectivity`)**: `λ_H(u, v)` equals the maximum number of pairwise
  hyperedge-disjoint `(u, v)`-paths in `H`.
- **Definition 1.1 (`defn:splitting-off`)**: merge almost-disjoint hyperedges at `s`, trim
  hyperedge at `s`, `h`-splitting-off operation, and complete `h`-splitting-off at `s`.

## Main definitions

- `Papers.arxiv_2508_18637.hyperedgeConn`: hyperedge-connectivity `λ_H(u, v)`.
- `Papers.arxiv_2508_18637.leviTerminals`: terminal set `V` in `H.leviGraph`.
- `Papers.arxiv_2508_18637.Hyperwalk`, `Papers.arxiv_2508_18637.HasHyperedgeDisjointPaths`:
  hypergraph walks/paths and pairwise hyperedge-disjoint `(u, v)`-paths.
- `Papers.arxiv_2508_18637.mergeAlmostDisjoint`, `Papers.arxiv_2508_18637.trimHyperedge`,
  `Papers.arxiv_2508_18637.IsMergeAlmostDisjointAt`,
  `Papers.arxiv_2508_18637.IsTrimHyperedgeAt`,
  `Papers.arxiv_2508_18637.HSplittingOffStep`,
  `Papers.arxiv_2508_18637.IsCompleteHSplittingOff`: Definition 1.1 (`defn:splitting-off`).

## Main results

- `Papers.arxiv_2508_18637.hyperedgeConn_eq_elemConn_leviGraph`:
  `λ_H(u, v) = κ'_{(G_H, V)}(u, v)` for distinct vertices `u, v ∈ H.verts`.
- `Papers.arxiv_2508_18637.hasHyperedgeDisjointPaths_iff_le_hyperedgeConn`:
  Lemma 1.3 (`lem:hyperedge-connectivity`).

## References

- K. Bérczi, K. Chandrasekaran, T. Király, S. Kulkarni, *Splitting-off in hypergraphs*, 2023.
- K. Chandrasekaran, C. Chekuri, S. Kulkarni, *Hypergraph Splitting-Off via
  Element-Connectivity Preserving Reductions*, arXiv:2508.18637 (2025), Section 1.2,
  Lemma 1.3 and Definition 1.1.
-/

public section

namespace Papers.arxiv_2508_18637

open Finset

section HyperedgeConnectivity

variable {V E : Type*}

/-- Hyperedge-connectivity `λ_H(u, v)`: the minimum number `|δ_H(S)|` of hyperedges crossing a
subset `S ⊆ H.verts` with `u ∈ S` and `v ∉ S`. -/
noncomputable def hyperedgeConn (H : MultiHypergraph V E) (u v : V) : ℕ :=
  sInf { k : ℕ | ∃ S : Finset V, S ⊆ H.verts ∧ u ∈ S ∧ v ∉ S ∧ H.cutCard S = k }

theorem hyperedgeConn_le_cutCard {H : MultiHypergraph V E} {u v : V} {S : Finset V}
    (hS : S ⊆ H.verts) (hu : u ∈ S) (hv : v ∉ S) :
    hyperedgeConn H u v ≤ H.cutCard S :=
  Nat.sInf_le ⟨S, hS, hu, hv, rfl⟩

theorem exists_cutCard_eq_hyperedgeConn (H : MultiHypergraph V E) {u v : V}
    (hu : u ∈ H.verts) (huv : u ≠ v) :
    ∃ S : Finset V, S ⊆ H.verts ∧ u ∈ S ∧ v ∉ S ∧ H.cutCard S = hyperedgeConn H u v := by
  have hne : { k : ℕ | ∃ S : Finset V, S ⊆ H.verts ∧ u ∈ S ∧ v ∉ S ∧ H.cutCard S = k }.Nonempty :=
    ⟨H.cutCard {u}, {u}, Finset.singleton_subset_iff.2 hu, Finset.mem_singleton_self u,
      by simp [huv.symm], rfl⟩
  exact Nat.sInf_mem hne

theorem hyperedgeConn_comm (H : MultiHypergraph V E) {u v : V}
    (hu : u ∈ H.verts) (hv : v ∈ H.verts) :
    hyperedgeConn H u v = hyperedgeConn H v u := by
  classical
  have hset :
      { k : ℕ | ∃ S : Finset V, S ⊆ H.verts ∧ u ∈ S ∧ v ∉ S ∧ H.cutCard S = k } =
      { k : ℕ | ∃ S : Finset V, S ⊆ H.verts ∧ v ∈ S ∧ u ∉ S ∧ H.cutCard S = k } := by
    ext k
    constructor
    · rintro ⟨S, hS, huS, hvS, rfl⟩
      exact ⟨H.verts \ S, Finset.sdiff_subset, Finset.mem_sdiff.2 ⟨hv, hvS⟩,
        fun h ↦ (Finset.mem_sdiff.1 h).2 huS, H.cutCard_sdiff_verts S⟩
    · rintro ⟨S, hS, hvS, huS, rfl⟩
      exact ⟨H.verts \ S, Finset.sdiff_subset, Finset.mem_sdiff.2 ⟨hu, huS⟩,
        fun h ↦ (Finset.mem_sdiff.1 h).2 hvS, H.cutCard_sdiff_verts S⟩
  simp [hyperedgeConn, hset]

/-- The terminal vertex set `U_V = {Sum.inl v | v ∈ H.verts}` inside `H.leviGraph`. -/
noncomputable def leviTerminals (H : MultiHypergraph V E) : Finset (H.verts ⊕ H.edges) := by
  classical
  exact Finset.univ.image Sum.inl

theorem mem_leviTerminals_iff (H : MultiHypergraph V E) (x : H.verts ⊕ H.edges) :
    x ∈ leviTerminals H ↔ ∃ v : H.verts, x = Sum.inl v := by
  classical
  simp [leviTerminals, eq_comm]

theorem inl_mem_leviTerminals (H : MultiHypergraph V E) (v : H.verts) :
    Sum.inl v ∈ leviTerminals H :=
  (mem_leviTerminals_iff H _).2 ⟨v, rfl⟩

theorem inr_notMem_leviTerminals (H : MultiHypergraph V E) (e : H.edges) :
    Sum.inr e ∉ leviTerminals H := by
  rw [mem_leviTerminals_iff]
  rintro ⟨_, h⟩
  cases h

/-- **Incidence-graph element-connectivity identity** (Lemma 2.1 Steps 1 and 6):
for any hypergraph `H` and distinct vertices `u, v ∈ H.verts`,
`λ_H(u, v) = κ'_{(G_H, V)}(u, v)`. -/
theorem hyperedgeConn_eq_elemConn_leviGraph (H : MultiHypergraph V E)
    {u v : H.verts} (huv : (u : V) ≠ (v : V)) :
    hyperedgeConn H u.1 v.1 =
      elemConn H.leviGraph (leviTerminals H) (Sum.inl u) (Sum.inl v) := by
  classical
  have huv' : (Sum.inl u : H.verts ⊕ H.edges) ≠ Sum.inl v := fun h ↦
    huv (congrArg Subtype.val (Sum.inl.inj h))
  refine le_antisymm ?_ ?_
  · -- `λ_H(u, v) ≤ κ'_{(G_H, V)}(u, v)`: project an optimal element-cut to a hyperedge set `X_E`.
    obtain ⟨X, F, hcut, hcard⟩ :=
      exists_isElemCut_card_eq_elemConn H.leviGraph (leviTerminals H) huv'
    let X_v : Finset E :=
      (Finset.univ.filter fun e : H.edges ↦ (Sum.inr e : H.verts ⊕ H.edges) ∈ X).image Subtype.val
    let extractEdge (ed : Sym2 (H.verts ⊕ H.edges)) : Option E :=
      if h : ∃ e : H.edges, Sum.inr e ∈ ed then some h.choose.1 else none
    let X_f : Finset E := F.biUnion fun ed ↦
      match extractEdge ed with
      | some e => {e}
      | none => ∅
    let X_E : Finset E := X_v ∪ X_f
    have hXv_card : #X_v ≤ #X := by
      refine Finset.card_le_card_of_injOn (fun e ↦ by
          by_cases h : e ∈ H.edges
          · exact (Sum.inr ⟨e, h⟩ : H.verts ⊕ H.edges)
          · exact Sum.inl u) (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ heq ↦ ?_)
      · obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he'
        simpa [e'.2] using he'
      · obtain ⟨e₁', _, rfl⟩ := Finset.mem_image.1 he₁
        obtain ⟨e₂', _, rfl⟩ := Finset.mem_image.1 he₂
        simp only [e₁'.2, e₂'.2, ↓reduceDIte] at heq
        exact congrArg Subtype.val (Sum.inr.inj heq)
    have hXf_card : #X_f ≤ #F := by
      calc #X_f ≤ ∑ ed ∈ F, #(match extractEdge ed with | some e => ({e} : Finset E) | none => ∅) :=
            Finset.card_biUnion_le
        _ ≤ ∑ _ed ∈ F, 1 := Finset.sum_le_sum fun ed _ ↦ by
            cases extractEdge ed <;> simp
        _ = #F := by simp
    have hXE_card : #X_E ≤ #X + #F :=
      (Finset.card_union_le X_v X_f).trans (add_le_add hXv_card hXf_card)
    -- Every hyperedge `e` incident to an edge in `F` lies in `X_E`.
    have hmem_Xf : ∀ (w : H.verts) (e : H.edges),
        s(Sum.inl w, Sum.inr e) ∈ F → e.1 ∈ X_E := by
      intro w e hed
      apply Finset.mem_union_right
      refine Finset.mem_biUnion.2 ⟨s(Sum.inl w, Sum.inr e), hed, ?_⟩
      have hex : ∃ e' : H.edges, Sum.inr e' ∈ s(Sum.inl w, Sum.inr e) :=
        ⟨e, Sym2.mem_mk_right _ _⟩
      have hch : hex.choose = e := by
        have hm := hex.choose_spec
        rw [Sym2.mem_iff] at hm
        rcases hm with h1 | h2
        · cases h1
        · exact Sum.inr.inj h2
      simp only [extractEdge, hex, ↓reduceDIte, hch, Finset.mem_singleton]
    -- Show `v.1` is NOT reachable from `u.1` in `H.deleteEdges X_E`.
    let H' := H.deleteEdges X_E
    have hnot_reach : ¬ H'.VertReachable u.1 v.1 := by
      intro hreach
      -- Lift `Relation.ReflTransGen H'.Adj` to a walk in `H.leviGraph` avoiding `X` and `F`.
      have hlift : ∀ {a b : V}, Relation.ReflTransGen H'.Adj a b →
          ∀ (ha : a ∈ H.verts) (hb : b ∈ H.verts),
          ∃ p : H.leviGraph.Walk (Sum.inl ⟨a, ha⟩) (Sum.inl ⟨b, hb⟩),
            (∀ x ∈ p.support, x ∉ X) ∧ (∀ ed ∈ p.edges, ed ∉ F) := by
        intro a b hr
        induction hr with
        | refl =>
          intro ha hb
          have haX : (Sum.inl ⟨a, ha⟩ : H.verts ⊕ H.edges) ∉ X :=
            Finset.disjoint_right.1 hcut.1 (inl_mem_leviTerminals H ⟨a, ha⟩)
          exact ⟨.nil, by simp [haX], by simp⟩
        | @tail x y _ hadj ih =>
          intro ha hy
          rcases hadj with ⟨e, heH', hxinc, hyinc⟩
          rcases MultiHypergraph.mem_deleteEdges_edges_iff.1 heH' with ⟨heH, henotXE⟩
          rw [MultiHypergraph.deleteEdges_inc_of_notMem henotXE] at hxinc hyinc
          have hxV : x ∈ H.verts := H.inc_subset_verts heH hxinc
          obtain ⟨p, hpX, hpF⟩ := ih ha hxV
          let e' : H.edges := ⟨e, heH⟩
          have hadj1 : H.leviGraph.Adj (Sum.inl ⟨x, hxV⟩) (Sum.inr e') :=
            (H.leviGraph_adj_inl_inr ⟨x, hxV⟩ e').2 hxinc
          have hadj2 : H.leviGraph.Adj (Sum.inr e') (Sum.inl ⟨y, hy⟩) :=
            (H.leviGraph_adj_inr_inl e' ⟨y, hy⟩).2 hyinc
          have henotX : (Sum.inr e' : H.verts ⊕ H.edges) ∉ X := fun h ↦ by
            apply henotXE
            apply Finset.mem_union_left
            exact Finset.mem_image.2 ⟨e', Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩
          have hyX : (Sum.inl ⟨y, hy⟩ : H.verts ⊕ H.edges) ∉ X :=
            Finset.disjoint_right.1 hcut.1 (inl_mem_leviTerminals H ⟨y, hy⟩)
          have hed1 : s(Sum.inl ⟨x, hxV⟩, Sum.inr e') ∉ F :=
            fun h ↦ henotXE (hmem_Xf ⟨x, hxV⟩ e' h)
          have hed2 : s(Sum.inr e', Sum.inl ⟨y, hy⟩) ∉ F := fun h ↦
            henotXE (hmem_Xf ⟨y, hy⟩ e' (Sym2.eq_swap ▸ h))
          let step : H.leviGraph.Walk (Sum.inl ⟨x, hxV⟩) (Sum.inl ⟨y, hy⟩) :=
            SimpleGraph.Walk.cons hadj1 (SimpleGraph.Walk.cons hadj2 .nil)
          refine ⟨p.append step, fun z hz ↦ ?_, fun ed hed ↦ ?_⟩
          · rw [SimpleGraph.Walk.mem_support_append_iff] at hz
            rcases hz with h1 | h2
            · exact hpX z h1
            · simp only [step, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                List.mem_cons, List.not_mem_nil, or_false] at h2
              rcases h2 with rfl | rfl | rfl
              · exact Finset.disjoint_right.1 hcut.1 (inl_mem_leviTerminals H _)
              · exact henotX
              · exact hyX
          · rw [SimpleGraph.Walk.edges_append, List.mem_append] at hed
            rcases hed with h1 | h2
            · exact hpF ed h1
            · simp only [step, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
                List.mem_cons, List.not_mem_nil, or_false] at h2
              rcases h2 with rfl | rfl
              · exact hed1
              · exact hed2
      obtain ⟨p, hpX, hpF⟩ := hlift hreach.2.2 u.2 v.2
      rcases hcut.2.2 p with ⟨x, hx, hxX⟩ | ⟨ed, hed, hedF⟩
      · exact hpX x hx hxX
      · exact hpF ed hed hedF
    -- The component `S = H'.componentOf u.1` separates `u.1` from `v.1` with `cutEdges ⊆ X_E`.
    let S := H'.componentOf u.1
    have hSsub : S ⊆ H.verts := (H'.componentOf_subset_verts u.1).trans (by simp [H'])
    have huS : u.1 ∈ S := H'.mem_componentOf_self (by simp [H', u.2])
    have hvS : v.1 ∉ S := fun h ↦ hnot_reach (MultiHypergraph.mem_componentOf_iff.1 h)
    have hcut_sub : H.cutEdges S ⊆ X_E := by
      intro e he
      rcases MultiHypergraph.mem_cutEdges_iff.1 he with ⟨heH, ⟨a, hae, haS⟩, ⟨b, hbe, hbS⟩⟩
      by_contra henotXE
      have heH' : e ∈ H'.edges := MultiHypergraph.mem_deleteEdges_edges_iff.2 ⟨heH, henotXE⟩
      have hreach_ua : H'.VertReachable u.1 a := MultiHypergraph.mem_componentOf_iff.1 haS
      have hreach_ab : H'.VertReachable a b :=
        MultiHypergraph.VertReachable.of_mem_inc heH'
          (by rwa [MultiHypergraph.deleteEdges_inc_of_notMem henotXE])
          (by rwa [MultiHypergraph.deleteEdges_inc_of_notMem henotXE])
      exact hbS (MultiHypergraph.mem_componentOf_iff.2 (hreach_ua.trans hreach_ab))
    have hle1 := hyperedgeConn_le_cutCard hSsub huS hvS
    have hle2 : H.cutCard S ≤ #X_E := Finset.card_le_card hcut_sub
    omega
  · -- `κ'_{(G_H, V)}(u, v) ≤ λ_H(u, v)`: any vertex cut `S` gives a pure non-terminal cut in `G_H`.
    obtain ⟨S, hSsub, huS, hvS, hScard⟩ := exists_cutCard_eq_hyperedgeConn H u.2 huv
    let X : Finset (H.verts ⊕ H.edges) :=
      (Finset.univ.filter fun e : H.edges ↦ e.1 ∈ H.cutEdges S).image Sum.inr
    have hcut : IsElemCut H.leviGraph (leviTerminals H) (Sum.inl u) (Sum.inl v) X ∅ := by
      refine ⟨?_, by simp, fun p ↦ Or.inl ?_⟩
      · rw [Finset.disjoint_left]
        intro z hzX hzT
        obtain ⟨e, _, rfl⟩ := Finset.mem_image.1 hzX
        exact inr_notMem_leviTerminals H e hzT
      · by_contra h
        push Not at h
        have hstay : ∀ {x y : H.verts ⊕ H.edges} (q : H.leviGraph.Walk x y),
            (∀ z ∈ q.support, z ∉ X) →
            (∀ a : H.verts, x = Sum.inl a → a.1 ∈ S) →
            (∀ e : H.edges, x = Sum.inr e → ∃ a ∈ H.inc e.1, a ∈ S) →
            (∀ b : H.verts, y = Sum.inl b → b.1 ∈ S) := by
          intro x y q
          induction q with
          | nil => intro _ h1 _ b hb; exact h1 b hb
          | cons hadj rest ih =>
            rename_i x₁ x₂ x₃
            intro hqX h1 h2 b hb
            refine ih (fun z hz ↦ hqX z (List.mem_cons_of_mem _ hz)) ?_ ?_ b hb
            · intro a ha
              subst ha
              cases x₁ with
              | inl w => exact (H.not_leviGraph_adj_inl_inl w a hadj).elim
              | inr e =>
                have hae : a.1 ∈ H.inc e.1 := (H.leviGraph_adj_inr_inl e a).1 hadj
                obtain ⟨w, hwe, hwS⟩ := h2 e rfl
                by_contra haS
                apply hqX (Sum.inr e) List.mem_cons_self
                exact Finset.mem_image.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _,
                  MultiHypergraph.mem_cutEdges_iff.2 ⟨e.2, ⟨w, hwe, hwS⟩, ⟨a.1, hae, haS⟩⟩⟩, rfl⟩
            · intro e he
              subst he
              cases x₁ with
              | inr e' => exact (H.not_leviGraph_adj_inr_inr e' e hadj).elim
              | inl w =>
                exact ⟨w.1, (H.leviGraph_adj_inl_inr w e).1 hadj, h1 w rfl⟩
        exact hvS (hstay p h (fun a ha ↦ (congrArg Subtype.val (Sum.inl.inj ha)) ▸ huS)
          (fun _ h' ↦ by cases h') v rfl)
    have hXcard : #X = H.cutCard S := by
      rw [H.cutCard_def]
      have h1 : #X = #(Finset.univ.filter fun e : H.edges ↦ e.1 ∈ H.cutEdges S) :=
        Finset.card_image_of_injective _ Sum.inr_injective
      rw [h1]
      refine Finset.card_nbij Subtype.val (fun e he ↦ (Finset.mem_filter.1 he).2)
        (fun _ _ _ _ heq ↦ Subtype.ext heq) fun e he ↦ ?_
      have heH : e ∈ H.edges := H.cutEdges_subset_edges S he
      exact ⟨⟨e, heH⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩, rfl⟩
    have hle := elemConn_le_of_isElemCut hcut
    simp only [Finset.card_empty, add_zero, hXcard, hScard] at hle
    exact hle

/-- A hypergraph walk from `u` to `v` in `H`: alternating sequence `u₁ = u, e₁, u₂, ..., u_k = v`
with `u_i, u_{i+1} ∈ H.inc e_i`. -/
inductive Hyperwalk (H : MultiHypergraph V E) : V → V → Type _
  | nil {u : V} (hu : u ∈ H.verts) : Hyperwalk H u u
  | cons {u w v : V} (e : E) (he : e ∈ H.edges)
      (hu : u ∈ H.inc e) (hw : w ∈ H.inc e) (p : Hyperwalk H w v) : Hyperwalk H u v

/-- The list of hyperedges traversed by a hypergraph walk. -/
@[expose] def Hyperwalk.edges {H : MultiHypergraph V E} : ∀ {u v : V}, Hyperwalk H u v → List E
  | _, _, .nil _ => []
  | _, _, .cons e _ _ _ p => e :: p.edges

/-- The list of vertices visited by a hypergraph walk. -/
@[expose] def Hyperwalk.verts {H : MultiHypergraph V E} : ∀ {u v : V}, Hyperwalk H u v → List V
  | u, _, .nil _ => [u]
  | u, _, .cons _ _ _ _ p => u :: p.verts

/-- A hypergraph walk is a simple *path* if it repeats neither vertices nor hyperedges. -/
@[expose] def Hyperwalk.IsPath {H : MultiHypergraph V E} {u v : V} (p : Hyperwalk H u v) : Prop :=
  p.verts.Nodup ∧ p.edges.Nodup

theorem Hyperwalk.edges_nil {H : MultiHypergraph V E} {u : V} (hu : u ∈ H.verts) :
    (Hyperwalk.nil hu).edges = [] := rfl

theorem Hyperwalk.edges_cons {H : MultiHypergraph V E} {u w v : V} (e : E) (he : e ∈ H.edges)
    (hu : u ∈ H.inc e) (hw : w ∈ H.inc e) (p : Hyperwalk H w v) :
    (Hyperwalk.cons e he hu hw p).edges = e :: p.edges := rfl

theorem Hyperwalk.verts_nil {H : MultiHypergraph V E} {u : V} (hu : u ∈ H.verts) :
    (Hyperwalk.nil hu).verts = [u] := rfl

theorem Hyperwalk.verts_cons {H : MultiHypergraph V E} {u w v : V} (e : E) (he : e ∈ H.edges)
    (hu : u ∈ H.inc e) (hw : w ∈ H.inc e) (p : Hyperwalk H w v) :
    (Hyperwalk.cons e he hu hw p).verts = u :: p.verts := rfl

theorem Hyperwalk.isPath_iff {H : MultiHypergraph V E} {u v : V} (p : Hyperwalk H u v) :
    p.IsPath ↔ p.verts.Nodup ∧ p.edges.Nodup := Iff.rfl

/-- There exist `k` pairwise hyperedge-disjoint simple `(u, v)`-paths in `H`. -/
@[expose] def HasHyperedgeDisjointPaths (H : MultiHypergraph V E) (u v : V) (k : ℕ) : Prop :=
  ∃ P : Fin k → Hyperwalk H u v, (∀ i, (P i).IsPath) ∧
    Pairwise fun i j ↦ (P i).edges.Disjoint (P j).edges

/-- Every hyperwalk from `u ∈ S` to `v ∉ S` uses a hyperedge in `H.cutEdges S`. -/
private lemma Hyperwalk.exists_mem_edges_cutEdges {H : MultiHypergraph V E} {u v : V}
    (p : Hyperwalk H u v) {S : Finset V} (hu : u ∈ S) (hv : v ∉ S) :
    ∃ e ∈ p.edges, e ∈ H.cutEdges S := by
  induction p with
  | nil => exact (hv hu).elim
  | cons e he hua hwa rest ih =>
    rename_i a w b
    by_cases hw : w ∈ S
    · obtain ⟨e', he', hcut⟩ := ih hw hv
      exact ⟨e', List.mem_cons_of_mem _ he', hcut⟩
    · exact ⟨e, List.mem_cons_self,
        MultiHypergraph.mem_cutEdges_iff.2 ⟨he, ⟨a, hua, hu⟩, ⟨w, hwa, hw⟩⟩⟩

/-- Convert a walk in `H.leviGraph` between vertex-nodes into a `Hyperwalk` in `H`. -/
private def leviWalkToHyperwalk {H : MultiHypergraph V E} :
    ∀ {u v : H.verts} (p : H.leviGraph.Walk (Sum.inl u) (Sum.inl v)),
      { q : Hyperwalk H u.1 v.1 //
        (∀ x ∈ q.verts, ∃ h : x ∈ H.verts, Sum.inl ⟨x, h⟩ ∈ p.support) ∧
        (∀ e ∈ q.edges, ∃ h : e ∈ H.edges, Sum.inr ⟨e, h⟩ ∈ p.support) ∧
        (p.IsPath → q.IsPath) }
  | u, _, .nil =>
    ⟨Hyperwalk.nil u.2,
      by intro x hx; simp only [Hyperwalk.verts, List.mem_singleton] at hx; subst hx
         exact ⟨u.2, List.mem_cons_self⟩,
      by simp [Hyperwalk.edges],
      fun _ ↦ ⟨List.nodup_singleton _, List.nodup_nil⟩⟩
  | u, v, .cons (v := Sum.inl w) hadj1 _ =>
      (H.not_leviGraph_adj_inl_inl u w hadj1).elim
  | u, v, .cons (v := Sum.inr e) hadj1 (.cons (v := Sum.inr e') hadj2 _) =>
      (H.not_leviGraph_adj_inr_inr e e' hadj2).elim
  | u, v, .cons (v := Sum.inr e) hadj1 (.cons (v := Sum.inl w) hadj2 rest2) => by
      have hq := leviWalkToHyperwalk rest2
      have hu_inc : u.1 ∈ H.inc e.1 := (H.leviGraph_adj_inl_inr u e).1 hadj1
      have hw_inc : w.1 ∈ H.inc e.1 := (H.leviGraph_adj_inr_inl e w).1 hadj2
      refine ⟨Hyperwalk.cons e.1 e.2 hu_inc hw_inc hq.1, ?_, ?_, ?_⟩
      · intro x hx
        simp only [Hyperwalk.verts, List.mem_cons] at hx
        rcases hx with rfl | hxr
        · exact ⟨u.2, List.mem_cons_self⟩
        · obtain ⟨hxV, hmem⟩ := hq.2.1 x hxr
          exact ⟨hxV, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem)⟩
      · intro ed hed
        simp only [Hyperwalk.edges, List.mem_cons] at hed
        rcases hed with rfl | hedr
        · exact ⟨e.2, List.mem_cons_of_mem _ List.mem_cons_self⟩
        · obtain ⟨heH, hmem⟩ := hq.2.2.1 ed hedr
          exact ⟨heH, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem)⟩
      · intro hp
        have hnd : (Sum.inl u :: Sum.inr e :: rest2.support).Nodup :=
          (SimpleGraph.Walk.isPath_def _).1 hp
        rw [List.nodup_cons, List.nodup_cons] at hnd
        have hrest_path : rest2.IsPath := (SimpleGraph.Walk.isPath_def _).2 hnd.2.2
        have hqpath := hq.2.2.2 hrest_path
        refine ⟨List.nodup_cons.2 ⟨fun hu_mem ↦ ?_, hqpath.1⟩,
          List.nodup_cons.2 ⟨fun he_mem ↦ ?_, hqpath.2⟩⟩
        · obtain ⟨_, hsup⟩ := hq.2.1 u.1 hu_mem
          exact hnd.1 (List.mem_cons_of_mem _ hsup)
        · obtain ⟨_, hsup⟩ := hq.2.2.1 e.1 he_mem
          exact hnd.2.1 hsup
termination_by _ _ p => p.length
decreasing_by simp

/-- **Lemma 1.3 (`lem:hyperedge-connectivity`).** For any hypergraph `H = (V, E)` and distinct
vertices `u, v ∈ H.verts`, there exist `k` pairwise hyperedge-disjoint simple `(u, v)`-paths in
`H` if and only if `k ≤ λ_H(u, v)`. -/
theorem hasHyperedgeDisjointPaths_iff_le_hyperedgeConn (H : MultiHypergraph V E)
    {u v : V} (hu : u ∈ H.verts) (hv : v ∈ H.verts) (huv : u ≠ v) (k : ℕ) :
    HasHyperedgeDisjointPaths H u v k ↔ k ≤ hyperedgeConn H u v := by
  classical
  constructor
  · rintro ⟨P, _, hdisj⟩
    obtain ⟨S, _, huS, hvS, hScard⟩ := exists_cutCard_eq_hyperedgeConn H hu huv
    rw [← hScard, H.cutCard_def]
    choose g hgP hgCut using fun i : Fin k ↦ (P i).exists_mem_edges_cutEdges huS hvS
    have hle := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin k)))
      g (fun i _ ↦ hgCut i) fun i _ j _ hij ↦ by
      by_contra hne
      exact hdisj hne (hgP i) (hij ▸ hgP j)
    simpa using hle
  · intro hk
    let u' : H.verts := ⟨u, hu⟩
    let v' : H.verts := ⟨v, hv⟩
    rw [hyperedgeConn_eq_elemConn_leviGraph H (u := u') (v := v') huv] at hk
    have hne' : (Sum.inl u' : H.verts ⊕ H.edges) ≠ Sum.inl v' :=
      fun h ↦ huv (congrArg Subtype.val (Sum.inl.inj h))
    obtain ⟨P, hPpath, hPdisj⟩ :=
      (hasElemDisjointPaths_iff_le_elemConn H.leviGraph (leviTerminals H)
        (inl_mem_leviTerminals H u') (inl_mem_leviTerminals H v') hne' k).2 hk
    refine ⟨fun i ↦ (leviWalkToHyperwalk (P i)).1,
      fun i ↦ (leviWalkToHyperwalk (P i)).2.2.2 (hPpath i), fun i j hij e hei hej ↦ ?_⟩
    obtain ⟨heH, hsupi⟩ := (leviWalkToHyperwalk (P i)).2.2.1 e hei
    obtain ⟨_, hsupj⟩ := (leviWalkToHyperwalk (P j)).2.2.1 e hej
    exact inr_notMem_leviTerminals H ⟨e, heH⟩ ((hPdisj hij).1 _ hsupi hsupj)

end HyperedgeConnectivity

/-! ### Definition 1.1: Hypergraph Splitting-Off Operations -/

section SplittingOffDef

variable {V E : Type*}

/-- Replace two hyperedges `e, f` in `H` by their union `H.inc e ∪ H.inc f` (stored at index `e`,
deleting index `f`). -/
noncomputable def mergeAlmostDisjoint (H : MultiHypergraph V E) (e f : E) :
    MultiHypergraph V E := by
  classical
  exact
    { verts := H.verts
      edges := H.edges.erase f
      inc := fun g ↦
        if g = f then ∅
        else if g = e ∧ e ∈ H.edges then H.inc e ∪ H.inc f
        else H.inc g
      inc_subset_verts := fun g hg ↦ by
        rcases Finset.mem_erase.1 hg with ⟨hgf, hgH⟩
        simp only [hgf, ↓reduceIte]
        split_ifs with hge
        · by_cases hf : f ∈ H.edges
          · exact Finset.union_subset (H.inc_subset_verts hge.2) (H.inc_subset_verts hf)
          · rw [H.inc_eq_empty_of_notMem hf, Finset.union_empty]
            exact H.inc_subset_verts hge.2
        · exact H.inc_subset_verts hgH
      inc_eq_empty_of_notMem := fun g hg ↦ by
        by_cases hgf : g = f
        · simp [hgf]
        · have hgnot : g ∉ H.edges := fun h ↦ hg (Finset.mem_erase.2 ⟨hgf, h⟩)
          simp only [hgf, ↓reduceIte]
          split_ifs with hge
          · exact False.elim (hgnot (hge.1 ▸ hge.2))
          · exact H.inc_eq_empty_of_notMem hgnot }

/-- Delete vertex `s` from hyperedge `e` in `H` (`E := E - e + (e - s)`). -/
noncomputable def trimHyperedge (H : MultiHypergraph V E) (s : V) (e : E) :
    MultiHypergraph V E := by
  classical
  exact
    { verts := H.verts
      edges := H.edges
      inc := fun g ↦ if g = e then (H.inc e).erase s else H.inc g
      inc_subset_verts := fun g hg ↦ by
        split_ifs with hge
        · exact (Finset.erase_subset s (H.inc e)).trans (H.inc_subset_verts (hge ▸ hg))
        · exact H.inc_subset_verts hg
      inc_eq_empty_of_notMem := fun g hg ↦ by
        split_ifs with hge
        · rw [hge] at hg
          rw [H.inc_eq_empty_of_notMem hg, Finset.erase_empty]
        · exact H.inc_eq_empty_of_notMem hg }

/-- **Definition 1.1(1)**: a *merge almost-disjoint hyperedges at `s`* operation picks two distinct
hyperedges `e, f ∈ δ_H(s)` with `e ∩ f = {s}` and replaces them by their union `e ∪ f`. -/
@[expose] def IsMergeAlmostDisjointAt (H : MultiHypergraph V E) (s : V)
    (H' : MultiHypergraph V E) : Prop :=
  ∃ e f : E, e ≠ f ∧ e ∈ H.cutEdges {s} ∧ f ∈ H.cutEdges {s} ∧
    (∀ v : V, v ∈ H.inc e ∧ v ∈ H.inc f ↔ v = s) ∧
    H' = mergeAlmostDisjoint H e f

/-- **Definition 1.1(2)**: a *trim hyperedge at `s`* operation picks `e ∈ δ_H(s)` and deletes `s`
from `e`. -/
@[expose] def IsTrimHyperedgeAt (H : MultiHypergraph V E) (s : V) (H' : MultiHypergraph V E) :
    Prop :=
  ∃ e : E, e ∈ H.cutEdges {s} ∧ H' = trimHyperedge H s e

/-- **Definition 1.1(3)**: an *`h`-splitting-off operation at `s`* is either a merge
almost-disjoint hyperedges at `s` operation or a trim hyperedge at `s` operation. -/
@[expose] def HSplittingOffStep (s : V) (H H' : MultiHypergraph V E) : Prop :=
  IsMergeAlmostDisjointAt H s H' ∨ IsTrimHyperedgeAt H s H'

/-- **Definition 1.1(4)**: `H*` is a *complete `h`-splitting-off at `s` from `H`* if
`d_{H*}(s) = 0` and `H*` is obtained from `H` by repeatedly applying `h`-splitting-off operations
at `s`. -/
@[expose] def IsCompleteHSplittingOff (H : MultiHypergraph V E) (s : V)
    (Hstar : MultiHypergraph V E) : Prop :=
  Hstar.degree s = 0 ∧ Relation.ReflTransGen (HSplittingOffStep s) H Hstar

@[simp]
theorem mergeAlmostDisjoint_verts (H : MultiHypergraph V E) (e f : E) :
    (mergeAlmostDisjoint H e f).verts = H.verts := by
  rfl

theorem mergeAlmostDisjoint_edges [DecidableEq E] (H : MultiHypergraph V E) (e f : E) :
    (mergeAlmostDisjoint H e f).edges = H.edges.erase f := by
  classical
  ext g
  simp [mergeAlmostDisjoint]

theorem mergeAlmostDisjoint_inc_left [DecidableEq V] (H : MultiHypergraph V E) {e f : E}
    (hne : e ≠ f) (he : e ∈ H.edges) :
    (mergeAlmostDisjoint H e f).inc e = H.inc e ∪ H.inc f := by
  classical
  ext v
  simp [mergeAlmostDisjoint, hne, he]

theorem mergeAlmostDisjoint_inc_right (H : MultiHypergraph V E) (e f : E) :
    (mergeAlmostDisjoint H e f).inc f = ∅ := by
  classical
  simp [mergeAlmostDisjoint]

theorem mergeAlmostDisjoint_inc_of_ne (H : MultiHypergraph V E) {e f g : E}
    (hge : g ≠ e) (hgf : g ≠ f) :
    (mergeAlmostDisjoint H e f).inc g = H.inc g := by
  classical
  simp [mergeAlmostDisjoint, hge, hgf]

@[simp]
theorem trimHyperedge_verts (H : MultiHypergraph V E) (s : V) (e : E) :
    (trimHyperedge H s e).verts = H.verts := by
  rfl

@[simp]
theorem trimHyperedge_edges (H : MultiHypergraph V E) (s : V) (e : E) :
    (trimHyperedge H s e).edges = H.edges := by
  rfl

theorem trimHyperedge_inc_self [DecidableEq V] (H : MultiHypergraph V E) (s : V) (e : E) :
    (trimHyperedge H s e).inc e = (H.inc e).erase s := by
  classical
  ext v
  simp [trimHyperedge]

theorem trimHyperedge_inc_of_ne (H : MultiHypergraph V E) (s : V) {e g : E} (hge : g ≠ e) :
    (trimHyperedge H s e).inc g = H.inc g := by
  classical
  simp [trimHyperedge, hge]

end SplittingOffDef

end Papers.arxiv_2508_18637
