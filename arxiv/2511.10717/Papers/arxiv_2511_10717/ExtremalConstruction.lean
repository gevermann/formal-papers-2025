module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Samuel Schneider, Torsten Ueckerdt,
"Number of Edges in 3-Connected Graphs with Cyclic Neighborhoods", arXiv:2511.10717 (v1),
https://arxiv.org/abs/2511.10717. Original paper copyright (c) 2025 Samuel Schneider,
Torsten Ueckerdt, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2511_10717.CliqueReplacement
public import Papers.arxiv_2511_10717.EdgeLowerBound

import Mathlib.Tactic.Linarith

/-!
# Prism Blowups and Extremal 3-Connected Graphs with Cyclic Neighborhoods

This module completes the formalization under standard Lean axioms of `\label{thm:lower_bound}` from
Samuel Schneider and Torsten Ueckerdt, *Number of Edges in 3-Connected Graphs with Cyclic
Neighborhoods* (`arXiv:2511.10717v1`).

We establish `3`-vertex-connectivity and `3`-regularity of the prism graphs
`prismGraph t = cycleGraph t □ ⊤` for `t ≥ 3`, construct `3`-vertex-connected extremal graphs with
cyclic open neighborhoods and `(15 / 8) * n` edges of arbitrarily large order via
`cliqueReplacement (prismGraph t)`, construct the `8`-vertex (`doubleK4MatchingGraph`) and
`16`-vertex (`exists_k4_blowup_fin16`) extremal graphs, and prove the exact characterization that an
`n`-vertex `3`-vertex-connected simple graph with cyclic open neighborhoods and `(15 / 8) * n` edges
exists if and only if `8 ∣ n ∧ 0 < n` (both on `Fin n` and on any finite vertex type `V`).

## Main declarations

All declarations reside in `namespace Papers.arxiv_2511_10717`:

- **Cartesian-product connectivity lift and prism graphs $C_t \mathbin{\square} K_2$**:
  - `isVertexConnected_three_boxProd_completeGraph_fin2`, `isVertexConnected_two_cycleGraph`
  - `prismGraph`, `prismGraph_def`, `prismGraph_adj`, `instDecidableRelPrismGraphAdj`,
    `isVertexConnected_three_prismGraph`, `isRegularOfDegree_three_prismGraph`
- **Extremal families and exact order characterization**:
  - `exists_prism_blowup_fin`,
    `exists_infinite_isVertexConnected_three_edge_ncard_eq_fifteen_eighths`
  - `doubleK4MatchingGraph`, `doubleK4MatchingGraph_adj_def`, `doubleK4MatchingGraph_adj`,
    `instDecidableRelDoubleK4MatchingGraphAdj`,
    `isVertexConnected_three_doubleK4MatchingGraph`,
    `exists_isCycle_neighborSet_doubleK4MatchingGraph`,
    `ncard_edgeSet_doubleK4MatchingGraph`,
    `witness_doubleK4MatchingGraph_distinct_degThreeSet`
  - `exists_k4_blowup_fin16`,
    `exists_isVertexConnected_three_edge_ncard_eq_fifteen_eighths_iff`,
    `exists_isVertexConnected_three_edge_ncard_eq_fifteen_eighths_of_natCard_iff`

## Source correspondence

- `\label{thm:lower_bound}` and its prism-blowup proof (`main.tex`,
  lines 148–170 of `arXiv:2511.10717v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_10717

open SimpleGraph

/-! ### 1. Isomorphism transfer and triangle helpers -/

private lemma isCycle_three_ext {V : Type*} {G : SimpleGraph V} {v₀ v₁ v₂ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h20 : G.Adj v₂ v₀) :
    (Walk.cons h01 (Walk.cons h12 (Walk.cons h20 Walk.nil))).IsCycle := by
  rw [Walk.cons_isCycle_iff]
  refine ⟨?_, ?_⟩
  · rw [Walk.isPath_def]
    simp [h12.ne, h01.ne', h20.ne]
  · simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
      not_or, Sym2.eq_iff]
    refine ⟨?_, ?_⟩ <;> grind [G.ne_of_adj h01, G.ne_of_adj h12, G.ne_of_adj h20]

private lemma exists_cycle_of_three_neighbors_ext {V : Type*} {G : SimpleGraph V} {v : V}
    (a b c : V) (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    ∃ (u : G.neighborSet v) (w : (G.induce (G.neighborSet v)).Walk u u), w.IsCycle :=
  ⟨⟨a, hva⟩, _, isCycle_three_ext (v₁ := ⟨b, hvb⟩) (v₂ := ⟨c, hvc⟩) hab hbc hca⟩

private def isoInduceNeighborSetOfEq {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) {v₁ : V₁} {v₂ : V₂} (hv : e v₁ = v₂) :
    G₁.induce (G₁.neighborSet v₁) ≃g G₂.induce (G₂.neighborSet v₂) where
  toFun x := ⟨e x.1, hv ▸ e.map_adj_iff.mpr x.2⟩
  invFun y := ⟨e.symm y.1, e.map_adj_iff.mp (by
    have hy : G₂.Adj v₂ y.1 := y.2
    rw [hv, e.apply_symm_apply]
    exact hy)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' := e.map_adj_iff

private lemma forall_exists_isCycle_neighborSet_of_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂)
    (hcyc : ∀ v : V₁, ∃ (u : G₁.neighborSet v)
      (c : (G₁.induce (G₁.neighborSet v)).Walk u u), c.IsCycle) :
    ∀ v : V₂, ∃ (u : G₂.neighborSet v)
      (c : (G₂.induce (G₂.neighborSet v)).Walk u u), c.IsCycle := by
  intro v
  obtain ⟨u, c, hc⟩ := hcyc (e.symm v)
  let f := isoInduceNeighborSetOfEq e (e.apply_symm_apply v)
  exact ⟨f u, c.map f.toHom, hc.map f.injective⟩

private lemma ncard_edgeSet_eq_of_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) : G₂.edgeSet.ncard = G₁.edgeSet.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr e.mapEdgeSet).symm

/-! ### 2. The prism family `C_t □ K_2` -/

section PrismFamily

/-- Taking the box product of a `2`-vertex-connected graph with `K_2` yields a
`3`-vertex-connected graph, with no finiteness assumption on the base vertex type. -/
theorem isVertexConnected_three_boxProd_completeGraph_fin2 {α : Type*} {G₀ : SimpleGraph α}
    (hG₀ : G₀.IsVertexConnected 2) :
    (G₀ □ (⊤ : SimpleGraph (Fin 2))).IsVertexConnected 3 := by
  have ⟨hcard₀, hpre₀⟩ := isVertexConnected_iff.mp hG₀
  have h3 : (3 : ℕ∞) ≤ ENat.card α := by
    norm_num at hcard₀
    exact hcard₀
  let P := G₀ □ (⊤ : SimpleGraph (Fin 2))
  refine isVertexConnected_iff.mpr ⟨?_, fun S hS ↦ ?_⟩
  · rw [ENat.card_prod]
    have hcard2 : ENat.card (Fin 2) = 2 := by simp
    rw [hcard2]
    calc (3 : ℕ∞) + 1 = 4 := by norm_num
      _ ≤ 3 * 2 := by norm_num
      _ ≤ ENat.card α * 2 := by gcongr
  · let slice (i : Fin 2) : Set α := {a : α | (a, i) ∈ S}
    have hsum : (slice 0).encard + (slice 1).encard = S.encard := by
      let S₀ : Set (α × Fin 2) := (fun a : α ↦ (a, (0 : Fin 2))) '' slice 0
      let S₁ : Set (α × Fin 2) := (fun a : α ↦ (a, (1 : Fin 2))) '' slice 1
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      have hdisj : Disjoint S₀ S₁ := by
        rw [Set.disjoint_left]
        rintro _ ⟨a, -, rfl⟩ ⟨b, -, hab⟩
        exact h01 (congrArg Prod.snd hab).symm
      have hunion : S₀ ∪ S₁ = S := by
        ext ⟨a, i⟩
        fin_cases i <;> simp [S₀, S₁, slice]
      have hinj (i : Fin 2) : Function.Injective (fun a : α ↦ (a, i)) :=
        fun _ _ h ↦ congrArg Prod.fst h
      rw [← hunion, Set.encard_union_eq hdisj, (hinj 0).encard_image, (hinj 1).encard_image]
    have hlayer {i : Fin 2} (hi : (slice i).encard < 2) {a b : α}
        (ha : (a, i) ∉ S) (hb : (b, i) ∉ S) :
        (P.induce Sᶜ).Reachable ⟨(a, i), ha⟩ ⟨(b, i), hb⟩ := by
      have hreach := hpre₀ hi ⟨a, ha⟩ ⟨b, hb⟩
      let φ : G₀.induce (slice i)ᶜ →g P.induce Sᶜ :=
        { toFun x := ⟨(x.1, i), x.2⟩
          map_rel' h := boxProd_adj_left.mpr h }
      exact hreach.map φ
    cases h0e : (slice 0).encard with
    | top =>
      rw [← hsum, h0e, top_add] at hS
      exact (not_top_lt hS).elim
    | coe n₀ =>
      cases h1e : (slice 1).encard with
      | top =>
        rw [← hsum, h1e, add_top] at hS
        exact (not_top_lt hS).elim
      | coe n₁ =>
        have hn_lt : n₀ + n₁ < 3 := by
          have hSnat : ((n₀ + n₁ : ℕ) : ℕ∞) < (3 : ℕ) := by
            simpa [← hsum, h0e, h1e] using hS
          exact Nat.cast_lt.mp hSnat
        by_cases hboth : n₀ ≤ 1 ∧ n₁ ≤ 1
        · have hunion_lt : (slice 0 ∪ slice 1).encard < (Set.univ : Set α).encard := by
            calc (slice 0 ∪ slice 1).encard
                ≤ (slice 0).encard + (slice 1).encard := Set.encard_union_le _ _
              _ = S.encard := hsum
              _ < 3 := hS
              _ ≤ ENat.card α := h3
              _ = (Set.univ : Set α).encard := (Set.encard_univ α).symm
          obtain ⟨z, hz⟩ := Set.nonempty_compl.mpr fun heq ↦
            hunion_lt.ne (congrArg Set.encard heq)
          rw [Set.mem_compl_iff, Set.mem_union, not_or] at hz
          let z₀ : ↥Sᶜ := ⟨(z, 0), hz.1⟩
          let z₁ : ↥Sᶜ := ⟨(z, 1), hz.2⟩
          have hrung : (P.induce Sᶜ).Adj z₀ z₁ :=
            boxProd_adj_right.mpr (by decide)
          have hl0 : (slice 0).encard < 2 := by
            rw [h0e]
            exact_mod_cast (by omega : n₀ < 2)
          have hl1 : (slice 1).encard < 2 := by
            rw [h1e]
            exact_mod_cast (by omega : n₁ < 2)
          have hto_z₀ (x : ↥Sᶜ) : (P.induce Sᶜ).Reachable x z₀ := by
            rcases x with ⟨⟨a, i⟩, ha⟩
            fin_cases i
            · exact hlayer hl0 ha hz.1
            · exact (hlayer hl1 ha hz.2).trans hrung.symm.reachable
          exact fun x y ↦ (hto_z₀ x).trans (hto_z₀ y).symm
        · have hex_empty : ∃ j : Fin 2, slice j = ∅ := by
            have hzero : n₀ = 0 ∨ n₁ = 0 := by omega
            rcases hzero with rfl | rfl
            · exact ⟨0, Set.encard_eq_zero.mp h0e⟩
            · exact ⟨1, Set.encard_eq_zero.mp h1e⟩
          obtain ⟨j, hj⟩ := hex_empty
          have hj_lt : (slice j).encard < 2 := by simp [hj]
          have hnotS (a : α) : (a, j) ∉ S := by
            change a ∉ slice j
            simp [hj]
          have hto_j (x : ↥Sᶜ) : (P.induce Sᶜ).Reachable x ⟨(x.1.1, j), hnotS x.1.1⟩ := by
            rcases x with ⟨⟨a, i⟩, ha⟩
            by_cases hij : i = j
            · subst hij
              exact .rfl
            · exact Adj.reachable (boxProd_adj_right.mpr (by simpa using hij))
          intro x y
          exact (hto_j x).trans
            ((hlayer hj_lt (hnotS x.1.1) (hnotS y.1.1)).trans (hto_j y).symm)

/-- For `t ≥ 3`, the cycle graph `cycleGraph t` is `2`-vertex-connected. -/
theorem isVertexConnected_two_cycleGraph {t : ℕ} (ht : 3 ≤ t) :
    (cycleGraph t).IsVertexConnected 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 3 := ⟨t - 3, by omega⟩
  let K := (cycleGraph.cycle m).toSubgraph
  have hK : K.coe.IsVertexConnected 2 :=
    (cycleGraph.isCycle_cycle (n := m)).isVertexConnected_two_toSubgraph
  let e : K.verts ≃ Fin (m + 3) :=
    { toFun x := x.1
      invFun u := ⟨u, (Walk.mem_verts_toSubgraph _).mpr (cycleGraph.mem_support_cycle u)⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  let iso : K.coe.comap e.symm ≃g K.coe := ⟨e.symm, Iff.rfl⟩
  have hcomap : (K.coe.comap e.symm).IsVertexConnected 2 :=
    (iso.isVertexConnected_iff).mp hK
  exact hcomap.mono fun u v huv ↦ K.adj_sub huv

/-- The `t`-prism graph `C_t □ K_2` on `Fin t × Fin 2`. -/
def prismGraph (t : ℕ) : SimpleGraph (Fin t × Fin 2) :=
  cycleGraph t □ (⊤ : SimpleGraph (Fin 2))

/-- Explicit definition of `prismGraph t` as the box product `cycleGraph t □ ⊤`. -/
theorem prismGraph_def (t : ℕ) :
    prismGraph t = cycleGraph t □ (⊤ : SimpleGraph (Fin 2)) := by
  rfl

/-- Simp characterization of adjacency in `prismGraph t`. -/
@[simp]
theorem prismGraph_adj {t : ℕ} {x y : Fin t × Fin 2} :
    (prismGraph t).Adj x y ↔
      (cycleGraph t).Adj x.1 y.1 ∧ x.2 = y.2 ∨ x.2 ≠ y.2 ∧ x.1 = y.1 := by
  simp [prismGraph]

/-- Adjacency in `prismGraph t` is decidable. -/
instance instDecidableRelPrismGraphAdj (t : ℕ) : DecidableRel (prismGraph t).Adj := fun x y ↦
  decidable_of_iff
    ((cycleGraph t).Adj x.1 y.1 ∧ x.2 = y.2 ∨ x.2 ≠ y.2 ∧ x.1 = y.1)
    prismGraph_adj.symm

/-- For `t ≥ 3`, the prism graph `prismGraph t` is `3`-vertex-connected. -/
theorem isVertexConnected_three_prismGraph {t : ℕ} (ht : 3 ≤ t) :
    (prismGraph t).IsVertexConnected 3 := by
  rw [prismGraph_def]
  exact isVertexConnected_three_boxProd_completeGraph_fin2 (isVertexConnected_two_cycleGraph ht)

/-- For `t ≥ 3`, the prism graph `prismGraph t` is `3`-regular. -/
theorem isRegularOfDegree_three_prismGraph {t : ℕ} (ht : 3 ≤ t) :
    (prismGraph t).IsRegularOfDegree 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 3 := ⟨t - 3, by omega⟩
  intro x
  have hdeg : (prismGraph (m + 3)).degree x =
      (cycleGraph (m + 3) □ (⊤ : SimpleGraph (Fin 2))).degree x := by
    rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree,
      Set.fintypeCard_eq_ncard, Set.fintypeCard_eq_ncard, prismGraph_def]
  rw [hdeg, degree_boxProd, cycleGraph_degree_three_le, complete_graph_degree]
  simp

end PrismFamily

/-! ### 3. Extremal blow-up families and exact characterization of extremal orders -/

section ExtremalOrders

private lemma exists_fin_of_natCard_eq {V : Type*} [Finite V] {G₀ : SimpleGraph V} {n : ℕ}
    (hcard : Nat.card V = n) (hconn : G₀.IsVertexConnected 3)
    (hcyc : ∀ v : V, ∃ (u : G₀.neighborSet v)
      (c : (G₀.induce (G₀.neighborSet v)).Walk u u), c.IsCycle)
    (hedge : (G₀.edgeSet.ncard : ℚ) = (15 / 8 : ℚ) * (n : ℚ)) :
    ∃ G : SimpleGraph (Fin n),
      G.IsVertexConnected 3 ∧
      (∀ v : Fin n, ∃ (u : G.neighborSet v)
        (c : (G.induce (G.neighborSet v)).Walk u u), c.IsCycle) ∧
      (G.edgeSet.ncard : ℚ) = (15 / 8 : ℚ) * (n : ℚ) := by
  let e : V ≃ Fin n := Finite.equivFinOfCardEq hcard
  let G : SimpleGraph (Fin n) := G₀.comap e.symm
  let iso : G₀ ≃g G :=
    { toEquiv := e
      map_rel_iff' := by simp [G] }
  refine ⟨G, (iso.isVertexConnected_iff).mpr hconn,
    forall_exists_isCycle_neighborSet_of_iso iso hcyc, ?_⟩
  rw [ncard_edgeSet_eq_of_iso iso, hedge]

/-- For every `t ≥ 3`, blowing up each vertex of `prismGraph t` into a `4`-clique yields a
`3`-vertex-connected graph on `Fin (8 * t)` whose open neighborhoods all contain cycles and whose
edge count is `(15 / 8) * (8 * t)`. -/
theorem exists_prism_blowup_fin {t : ℕ} (ht : 3 ≤ t) :
    ∃ G : SimpleGraph (Fin (8 * t)),
      G.IsVertexConnected 3 ∧
      (∀ v : Fin (8 * t), ∃ (u : G.neighborSet v)
        (c : (G.induce (G.neighborSet v)).Walk u u), c.IsCycle) ∧
      (G.edgeSet.ncard : ℚ) = (15 / 8 : ℚ) * (8 * t : ℚ) := by
  obtain ⟨hconn, hcyc, hcard, hedge⟩ :=
    isVertexConnected_three_and_edge_eq_cliqueReplacement
      (isVertexConnected_three_prismGraph ht)
      (isRegularOfDegree_three_prismGraph ht)
  have hcardW : Nat.card (Fin t × Fin 2) = 2 * t := by
    rw [Nat.card_prod]
    simp [mul_comm]
  have hcard8 : Nat.card (Σ w : Fin t × Fin 2, Option ((prismGraph t).neighborSet w)) = 8 * t := by
    omega
  have hedge' : ((cliqueReplacement (prismGraph t)).edgeSet.ncard : ℚ) =
      (15 / 8 : ℚ) * ((8 * t : ℕ) : ℚ) := by
    rw [hcard8] at hedge
    exact hedge
  obtain ⟨G, hGconn, hGcyc, hGedge⟩ := exists_fin_of_natCard_eq hcard8 hconn hcyc hedge'
  exact ⟨G, hGconn, hGcyc, by push_cast at hGedge; exact hGedge⟩

/-- For every bound `N`, there exists `n ≥ N` and a `3`-vertex-connected graph on `Fin n` with
cyclic open neighborhoods and `(15 / 8) * n` edges. -/
theorem exists_infinite_isVertexConnected_three_edge_ncard_eq_fifteen_eighths :
    ∀ N : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      N ≤ n ∧
      G.IsVertexConnected 3 ∧
      (∀ v : Fin n, ∃ (u : G.neighborSet v)
        (c : (G.induce (G.neighborSet v)).Walk u u), c.IsCycle) ∧
      (G.edgeSet.ncard : ℚ) = (15 / 8 : ℚ) * (n : ℚ) := by
  intro N
  let t := max 3 N
  obtain ⟨G, hconn, hcyc, hedge⟩ := exists_prism_blowup_fin (t := t) (le_max_left 3 N)
  refine ⟨8 * t, G, by omega, hconn, hcyc, ?_⟩
  push_cast
  exact hedge

/-- The `8`-vertex, `15`-edge graph consisting of two vertex-disjoint `4`-cliques on
`{0, 1, 2, 3}` and `{4, 5, 6, 7}` joined by the three matching edges `{0, 4}`, `{1, 5}`, and
`{2, 6}`. -/
def doubleK4MatchingGraph : SimpleGraph (Fin 8) where
  Adj u v :=
    u ≠ v ∧ ((u.val < 4 ∧ v.val < 4) ∨ (4 ≤ u.val ∧ 4 ≤ v.val) ∨
      (u.val < 3 ∧ v.val = u.val + 4) ∨ (v.val < 3 ∧ u.val = v.val + 4))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by omega⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Explicit characterization of adjacency in `doubleK4MatchingGraph`. -/
theorem doubleK4MatchingGraph_adj_def (u v : Fin 8) :
    doubleK4MatchingGraph.Adj u v ↔
      u ≠ v ∧ ((u.val < 4 ∧ v.val < 4) ∨ (4 ≤ u.val ∧ 4 ≤ v.val) ∨
        (u.val < 3 ∧ v.val = u.val + 4) ∨ (v.val < 3 ∧ u.val = v.val + 4)) :=
  Iff.rfl

/-- Simp characterization of adjacency in `doubleK4MatchingGraph`. -/
@[simp]
theorem doubleK4MatchingGraph_adj {u v : Fin 8} :
    doubleK4MatchingGraph.Adj u v ↔
      u ≠ v ∧ ((u.val < 4 ∧ v.val < 4) ∨ (4 ≤ u.val ∧ 4 ≤ v.val) ∨
        (u.val < 3 ∧ v.val = u.val + 4) ∨ (v.val < 3 ∧ u.val = v.val + 4)) :=
  Iff.rfl

/-- Adjacency in `doubleK4MatchingGraph` is decidable. -/
instance instDecidableRelDoubleK4MatchingGraphAdj :
    DecidableRel doubleK4MatchingGraph.Adj := fun u v ↦
  decidable_of_iff
    (u ≠ v ∧ ((u.val < 4 ∧ v.val < 4) ∨ (4 ≤ u.val ∧ 4 ≤ v.val) ∨
      (u.val < 3 ∧ v.val = u.val + 4) ∨ (v.val < 3 ∧ u.val = v.val + 4)))
    doubleK4MatchingGraph_adj.symm

/-- `doubleK4MatchingGraph` is `3`-vertex-connected. -/
theorem isVertexConnected_three_doubleK4MatchingGraph :
    doubleK4MatchingGraph.IsVertexConnected 3 := by
  refine isVertexConnected_iff.mpr ⟨by simp; norm_num, fun S hS ↦ ?_⟩
  have hex_rung : ∃ i : Fin 3,
      (⟨i.val, by omega⟩ : Fin 8) ∉ S ∧ (⟨i.val + 4, by omega⟩ : Fin 8) ∉ S := by
    classical
    by_contra! hall
    let pick (i : Fin 3) : ↥S :=
      if h : (⟨i.val, by omega⟩ : Fin 8) ∈ S then ⟨⟨i.val, by omega⟩, h⟩
      else ⟨⟨i.val + 4, by omega⟩, hall i h⟩
    have hinj : Function.Injective pick := by
      intro i j hij
      have hval : (pick i).1.val = (pick j).1.val := congrArg (fun x : ↥S ↦ x.1.val) hij
      simp only [pick] at hval
      split_ifs at hval <;> (simp only at hval; exact Fin.ext (by omega))
    have hle : (3 : ℕ∞) ≤ S.encard := by
      have hcard : ENat.card (Fin 3) = 3 := by simp
      rw [← hcard, ← Set.encard_univ (α := Fin 3), ← hinj.encard_image Set.univ,
        ← ENat.card_coe_set_eq S]
      exact Set.encard_le_card
    exact hS.not_ge hle
  obtain ⟨i, hiL, hiR⟩ := hex_rung
  let rL : ↥Sᶜ := ⟨⟨i.val, by omega⟩, hiL⟩
  let rR : ↥Sᶜ := ⟨⟨i.val + 4, by omega⟩, hiR⟩
  have hrL_val : rL.1.val = i.val := rfl
  have hrR_val : rR.1.val = i.val + 4 := rfl
  have hrung : (doubleK4MatchingGraph.induce Sᶜ).Adj rL rR := by
    change doubleK4MatchingGraph.Adj rL.1 rR.1
    rw [doubleK4MatchingGraph_adj]
    refine ⟨Fin.ne_of_val_ne (by omega), ?_⟩
    exact .inr (.inr (.inl ⟨i.isLt, rfl⟩))
  have hto_rL (x : ↥Sᶜ) : (doubleK4MatchingGraph.induce Sᶜ).Reachable x rL := by
    by_cases hx : x.1.val < 4
    · by_cases heq : x = rL
      · subst heq
        exact .rfl
      · have hne : x.1 ≠ rL.1 := fun h ↦ heq (Subtype.ext h)
        have hadj : (doubleK4MatchingGraph.induce Sᶜ).Adj x rL := by
          change doubleK4MatchingGraph.Adj x.1 rL.1
          rw [doubleK4MatchingGraph_adj]
          exact ⟨hne, .inl ⟨hx, by omega⟩⟩
        exact hadj.reachable
    · have hxR : (doubleK4MatchingGraph.induce Sᶜ).Reachable x rR := by
        by_cases heq : x = rR
        · subst heq
          exact .rfl
        · have hne : x.1 ≠ rR.1 := fun h ↦ heq (Subtype.ext h)
          have hadj : (doubleK4MatchingGraph.induce Sᶜ).Adj x rR := by
            change doubleK4MatchingGraph.Adj x.1 rR.1
            rw [doubleK4MatchingGraph_adj]
            exact ⟨hne, .inr (.inl ⟨by omega, by omega⟩)⟩
          exact hadj.reachable
      exact hxR.trans hrung.symm.reachable
  exact fun x y ↦ (hto_rL x).trans (hto_rL y).symm

/-- Every open neighborhood in `doubleK4MatchingGraph` induces a subgraph containing a cycle. -/
theorem exists_isCycle_neighborSet_doubleK4MatchingGraph (v : Fin 8) :
    ∃ (u : doubleK4MatchingGraph.neighborSet v)
      (c : (doubleK4MatchingGraph.induce (doubleK4MatchingGraph.neighborSet v)).Walk u u),
      c.IsCycle := by
  fin_cases v
  · exact exists_cycle_of_three_neighbors_ext 1 2 3
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact exists_cycle_of_three_neighbors_ext 0 2 3
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact exists_cycle_of_three_neighbors_ext 0 1 3
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact exists_cycle_of_three_neighbors_ext 0 1 2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact exists_cycle_of_three_neighbors_ext 5 6 7
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact exists_cycle_of_three_neighbors_ext 4 6 7
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact exists_cycle_of_three_neighbors_ext 4 5 7
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact exists_cycle_of_three_neighbors_ext 4 5 6
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `doubleK4MatchingGraph` has `15` edges. -/
theorem ncard_edgeSet_doubleK4MatchingGraph :
    doubleK4MatchingGraph.edgeSet.ncard = 15 := by
  have hsum := doubleK4MatchingGraph.sum_degrees_eq_twice_card_edges
  have hdeg : (∑ v : Fin 8, doubleK4MatchingGraph.degree v) = 30 := by decide
  have hefin : doubleK4MatchingGraph.edgeSet.ncard = doubleK4MatchingGraph.edgeFinset.card := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
  omega

/-- Joint non-vacuity witness on `doubleK4MatchingGraph : SimpleGraph (Fin 8)` satisfying all
hypotheses of the distinct-neighborhood double-counting theorems
(`three_le_ncard_neighborSet_diff_degThreeSet`, `three_add_ncard_inter_degThreeSet_le`,
`three_mul_natCard_add_three_mul_degThree_le_two_mul_edges`,
`fifteen_mul_natCard_le_eight_mul_edges_of_injOn`, and `ncard_edgeSet_ge_fifteen_eighths_natCard`):
`doubleK4MatchingGraph` is `3`-vertex-connected on `8 ≥ 6` vertices, every open neighborhood
contains a cycle, `degThreeSet doubleK4MatchingGraph = {3, 7}` is independent with distinct
neighborhoods, and `0 ∈ degAtLeastFourSet doubleK4MatchingGraph`. -/
theorem witness_doubleK4MatchingGraph_distinct_degThreeSet :
    doubleK4MatchingGraph.IsVertexConnected 3 ∧
    (∀ w : Fin 8,
      ¬ (doubleK4MatchingGraph.induce (doubleK4MatchingGraph.neighborSet w)).IsAcyclic) ∧
    doubleK4MatchingGraph.IsIndepSet (degThreeSet doubleK4MatchingGraph) ∧
    Set.InjOn doubleK4MatchingGraph.neighborSet (degThreeSet doubleK4MatchingGraph) ∧
    (0 : Fin 8) ∈ degAtLeastFourSet doubleK4MatchingGraph ∧
    (3 : Fin 8) ∈ degThreeSet doubleK4MatchingGraph ∧
    6 ≤ Nat.card (Fin 8) := by
  have hcyc : ∀ w : Fin 8,
      ¬ (doubleK4MatchingGraph.induce (doubleK4MatchingGraph.neighborSet w)).IsAcyclic :=
    fun w ↦
      not_isAcyclic_iff_exists_isCycle.mpr (exists_isCycle_neighborSet_doubleK4MatchingGraph w)
  have hdeg_eq (u : Fin 8) :
      (doubleK4MatchingGraph.neighborSet u).ncard = doubleK4MatchingGraph.degree u := by
    rw [← Set.fintypeCard_eq_ncard, card_neighborSet_eq_degree]
  have hmem37 : ∀ x : Fin 8, x ∈ degThreeSet doubleK4MatchingGraph → x = 3 ∨ x = 7 := by
    intro x hx
    rw [mem_degThreeSet_iff, hdeg_eq] at hx
    fin_cases x <;> first | exact .inl rfl | exact .inr rfl | (exfalso; revert hx; decide)
  refine ⟨isVertexConnected_three_doubleK4MatchingGraph, hcyc,
    isIndepSet_degThreeSet_of_five_le_natCard isVertexConnected_three_doubleK4MatchingGraph hcyc
      (by simp), ?_, ?_, ?_, by simp⟩
  · intro u hu v hv hN
    have h0 : (0 : Fin 8) ∈ doubleK4MatchingGraph.neighborSet 3 := by decide
    have h0' : (0 : Fin 8) ∉ doubleK4MatchingGraph.neighborSet 7 := by decide
    rcases hmem37 u hu with rfl | rfl <;> rcases hmem37 v hv with rfl | rfl
    · rfl
    · exact (h0' (hN ▸ h0)).elim
    · exact (h0' (hN.symm ▸ h0)).elim
    · rfl
  · rw [mem_degAtLeastFourSet_iff, hdeg_eq]
    decide
  · rw [mem_degThreeSet_iff, hdeg_eq]
    decide

/-- Blowing up each vertex of `K_4` into a `4`-clique yields an extremal `16`-vertex graph on
`Fin 16`. -/
theorem exists_k4_blowup_fin16 :
    ∃ G : SimpleGraph (Fin 16),
      G.IsVertexConnected 3 ∧
      (∀ v : Fin 16, ∃ (u : G.neighborSet v)
        (c : (G.induce (G.neighborSet v)).Walk u u), c.IsCycle) ∧
      (G.edgeSet.ncard : ℚ) = (15 / 8 : ℚ) * (16 : ℚ) := by
  have hconnK4 : (⊤ : SimpleGraph (Fin 4)).IsVertexConnected 3 := by
    simp
    norm_num
  have hregK4 : (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 := fun v ↦ by
    simp
  obtain ⟨hconn, hcyc, hcard, hedge⟩ :=
    isVertexConnected_three_and_edge_eq_cliqueReplacement hconnK4 hregK4
  have hcard16 :
      Nat.card (Σ w : Fin 4, Option ((⊤ : SimpleGraph (Fin 4)).neighborSet w)) = 16 := by
    simpa using hcard
  have hedge' : ((cliqueReplacement (⊤ : SimpleGraph (Fin 4))).edgeSet.ncard : ℚ) =
      (15 / 8 : ℚ) * ((16 : ℕ) : ℚ) := by
    rw [hcard16] at hedge
    exact hedge
  obtain ⟨G, hGconn, hGcyc, hGedge⟩ := exists_fin_of_natCard_eq hcard16 hconn hcyc hedge'
  exact ⟨G, hGconn, hGcyc, by norm_num at hGedge ⊢; exact hGedge⟩

/-- A finite vertex order `n` admits a `3`-vertex-connected simple graph on `Fin n` with cyclic
open neighborhoods and `(15 / 8) * n` edges if and only if `8 ∣ n` and `0 < n`. -/
theorem exists_isVertexConnected_three_edge_ncard_eq_fifteen_eighths_iff (n : ℕ) :
    (∃ G : SimpleGraph (Fin n),
      G.IsVertexConnected 3 ∧
      (∀ v : Fin n, ∃ (u : G.neighborSet v)
        (c : (G.induce (G.neighborSet v)).Walk u u), c.IsCycle) ∧
      (G.edgeSet.ncard : ℚ) = (15 / 8 : ℚ) * (n : ℚ)) ↔
      8 ∣ n ∧ 0 < n := by
  constructor
  · rintro ⟨G, hconn, -, hedge⟩
    have hn : 4 ≤ n := by
      simpa using hconn.add_one_le_natCard
    have h8q : ((8 * G.edgeSet.ncard : ℕ) : ℚ) = ((15 * n : ℕ) : ℚ) := by
      push_cast
      linarith
    have h8 : 8 * G.edgeSet.ncard = 15 * n := Nat.cast_injective h8q
    exact ⟨by omega, by omega⟩
  · rintro ⟨⟨t, rfl⟩, hpos⟩
    have ht_pos : 1 ≤ t := by omega
    rcases lt_trichotomy t 2 with ht1 | rfl | ht3
    · have ht_eq : t = 1 := by omega
      subst ht_eq
      change ∃ G : SimpleGraph (Fin 8), _
      refine ⟨doubleK4MatchingGraph, isVertexConnected_three_doubleK4MatchingGraph,
        exists_isCycle_neighborSet_doubleK4MatchingGraph, ?_⟩
      rw [ncard_edgeSet_doubleK4MatchingGraph]
      norm_num
    · exact exists_k4_blowup_fin16
    · obtain ⟨G, hconn, hcyc, hedge⟩ := exists_prism_blowup_fin (t := t) (by omega)
      refine ⟨G, hconn, hcyc, ?_⟩
      push_cast
      exact hedge

/-- Universe-polymorphic characterization on any finite vertex type `V`: there exists a
`3`-vertex-connected simple graph on `V` whose open neighborhoods each contain a cycle and whose
edge count equals `(15 / 8) * Nat.card V` if and only if `8 ∣ Nat.card V` and `0 < Nat.card V`. -/
theorem exists_isVertexConnected_three_edge_ncard_eq_fifteen_eighths_of_natCard_iff
    (V : Type*) [Finite V] :
    (∃ G : SimpleGraph V,
      G.IsVertexConnected 3 ∧
      (∀ v : V, ∃ (u : G.neighborSet v)
        (c : (G.induce (G.neighborSet v)).Walk u u), c.IsCycle) ∧
      (G.edgeSet.ncard : ℚ) = (15 / 8 : ℚ) * (Nat.card V : ℚ)) ↔
      8 ∣ Nat.card V ∧ 0 < Nat.card V := by
  rw [← exists_isVertexConnected_three_edge_ncard_eq_fifteen_eighths_iff (Nat.card V)]
  let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  constructor
  · rintro ⟨G, hconn, hcyc, hedge⟩
    exact exists_fin_of_natCard_eq rfl hconn hcyc hedge
  · rintro ⟨G₀, hconn, hcyc, hedge⟩
    let G : SimpleGraph V := G₀.comap e
    let iso : G₀ ≃g G :=
      { toEquiv := e.symm
        map_rel_iff' := by simp [G] }
    refine ⟨G, (iso.isVertexConnected_iff).mpr hconn,
      forall_exists_isCycle_neighborSet_of_iso iso hcyc, ?_⟩
    rw [ncard_edgeSet_eq_of_iso iso, hedge]

end ExtremalOrders

end Papers.arxiv_2511_10717
