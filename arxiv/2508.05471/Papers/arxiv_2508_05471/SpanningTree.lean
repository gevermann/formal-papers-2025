module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingyang Zhao, Mingyu Xiao, "An Improved
   Approximation Algorithm for the Capacitated Arc Routing Problem", arXiv:2508.05471,
   https://arxiv.org/abs/2508.05471. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Kruskal.SimpleGraph
public import Papers.arxiv_2508_05471.Shortcutting
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith

/-!
# Constrained Minimum Spanning Trees and Tour Decomposition (Lemma 5)

This module constructs minimum-cost spanning trees containing the customer edge set `E*` via
`CslibFrontier.Algorithms.Lean.Kruskal` and `CslibFrontier.Algorithms.Lean.Kruskal.SimpleGraph`,
and proves Lemma 5 of Jingyang Zhao and Mingyu Xiao,
*An Improved Approximation Algorithm for the Capacitated Arc Routing Problem* (`arXiv:2508.05471`).

## Main definitions

* `Papers.arxiv_2508_05471.CARPInstance.vEquiv`: canonical indexing
  `Option V ≃ Fin (Fintype.card (Option V))`.
* `Papers.arxiv_2508_05471.CARPInstance.customerWeightedEdges`, `mstExtraEdges`, `mstAllEdges`:
  the forced customer edges `E*`, Kruskal's optimal completion `E'`, and the constrained MST
  `T* = E* ∪ E'`.
* `Papers.arxiv_2508_05471.CARPInstance.constrainedMST`: the resulting `SimpleGraph (Option V)`
  spanning tree.

## Main results

* `CARPInstance.mstAllEdges_isAcyclic`, `CARPInstance.mstAllEdges_connected`,
  `CARPInstance.totalWeight_mstAllEdges_eq_mstCost`, `CARPInstance.totalWeight_mstExtraEdges_eq`:
  correctness and global optimality of the Kruskal constrained MST construction.
* `CARPInstance.delta_eq_sum_canonical`, `CARPInstance.customersCost_eq_sum_canonical`,
  `CARPInstance.mstCost_le_sum_mstTourCost`: **Lemma 5**, showing
  `δ(E*) = ∑_{T ∈ 𝒯*} δ(E*_T)`, `c(E*) = ∑_{T ∈ 𝒯*} c(E*_T)`, and `MST ≤ ∑_{T ∈ 𝒯*} MST_T`.
-/

public section

namespace Papers.arxiv_2508_05471

open Cslib.Algorithms.Lean.Kruskal Cslib.DataStructure.DisjointSet Finset

namespace CARPInstance

variable {V : Type*} [Fintype V] [DecidableEq V] (I : CARPInstance V)

/-! ### Indexed complete graph and forced customer edges -/

/-- Canonical enumeration of `V ∪ {v₀}` as `Fin (Fintype.card (Option V))`. -/
noncomputable def vEquiv (_ : CARPInstance V) : Option V ≃ Fin (Fintype.card (Option V)) :=
  Fintype.equivFin (Option V)

/-- Symmetric edge weight on `Sym2 (Fin (Fintype.card (Option V)))` transported from `I.sym2Cost`.
-/
noncomputable def wFin : Sym2 (Fin (Fintype.card (Option V))) → ℝ :=
  fun e => I.sym2Cost (e.map I.vEquiv.symm)

/-- Nonnegativity of `I.wFin`. -/
theorem wFin_nonneg (e : Sym2 (Fin (Fintype.card (Option V)))) : 0 ≤ I.wFin e :=
  I.sym2Cost_nonneg _

/-- Evaluation of `I.wFin` on a pair `s(u, v)` equals `I.cost (I.vEquiv.symm u) (I.vEquiv.symm v)`.
-/
theorem wFin_mk (u v : Fin (Fintype.card (Option V))) :
    I.wFin s(u, v) = I.cost (I.vEquiv.symm u) (I.vEquiv.symm v) := by
  rw [wFin]
  change I.sym2Cost s(I.vEquiv.symm u, I.vEquiv.symm v) = _
  rw [sym2Cost_mk]

/-- All undirected edges of the complete graph `⊤` on `Fin (Fintype.card (Option V))`, weighted by
`I.wFin`. -/
noncomputable def allWeightedEdges : List (WeightedEdge (Fintype.card (Option V)) ℝ) :=
  graphEdges (⊤ : SimpleGraph (Fin (Fintype.card (Option V)))) I.wFin

/-- Every edge of `I.allWeightedEdges` has weight `I.wFin e.sym2`. -/
theorem allWeightedEdges_weight {e : WeightedEdge (Fintype.card (Option V)) ℝ}
    (he : e ∈ I.allWeightedEdges) : e.weight = I.wFin e.sym2 := by
  unfold allWeightedEdges graphEdges at he
  rw [List.mem_flatMap] at he
  obtain ⟨u, _, he⟩ := he
  rw [List.mem_map] at he
  obtain ⟨v, _, rfl⟩ := he
  rfl

/-- Customer edges `E*` represented as `WeightedEdge`s on `Fin (Fintype.card (Option V))`. -/
noncomputable def customerWeightedEdges : List (WeightedEdge (Fintype.card (Option V)) ℝ) :=
  I.customers.toList.map fun e =>
    ⟨I.vEquiv (some e.out.1), I.vEquiv (some e.out.2), I.edgeCost e⟩

/-- Explicit list representation of `I.customerWeightedEdges`. -/
theorem customerWeightedEdges_eq :
    I.customerWeightedEdges = I.customers.toList.map fun e =>
      ⟨I.vEquiv (some e.out.1), I.vEquiv (some e.out.2), I.edgeCost e⟩ := by
  rfl

/-- Every edge in `customerWeightedEdges` has weight equal to `I.wFin e.sym2`. -/
theorem customerWeightedEdges_weight {e : WeightedEdge (Fintype.card (Option V)) ℝ}
    (he : e ∈ I.customerWeightedEdges) : e.weight = I.wFin e.sym2 := by
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp he
  have hout : s(c.out.1, c.out.2) = c := Quot.out_eq c
  rw [wFin, WeightedEdge.sym2_eq]
  change I.edgeCost c = I.sym2Cost s(I.vEquiv.symm (I.vEquiv (some c.out.1)),
    I.vEquiv.symm (I.vEquiv (some c.out.2)))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, sym2Cost_mk, ← edgeCost_mk, hout]

/-- Total weight of `customerWeightedEdges` equals `I.customersCost I.customers`. -/
theorem totalWeight_customerWeightedEdges :
    totalWeight I.customerWeightedEdges = I.customersCost I.customers := by
  rw [totalWeight, customerWeightedEdges, List.map_map, I.customersCost_eq_sum]
  have hcomp : ((WeightedEdge.weight) ∘ fun e : Sym2 V =>
      (⟨I.vEquiv (some e.out.1), I.vEquiv (some e.out.2), I.edgeCost e⟩ :
        WeightedEdge (Fintype.card (Option V)) ℝ)) = I.edgeCost := rfl
  rw [hcomp]
  have hnod : I.customers.toList.Nodup := Finset.nodup_toList I.customers
  have hsum : ∀ (L : List (Sym2 V)), L.Nodup →
      (L.map I.edgeCost).sum = ∑ e ∈ L.toFinset, I.edgeCost e := by
    intro L hL
    induction L with
    | nil => simp
    | cons e rest ih =>
      rw [List.nodup_cons] at hL
      rw [List.map_cons, List.sum_cons, List.toFinset_cons,
        Finset.sum_insert (by simpa [List.mem_toFinset] using hL.1), ih hL.2]
  rw [hsum _ hnod]
  have htf : I.customers.toList.toFinset = I.customers := by ext x; simp
  rw [htf]

/-- Map of `WeightedEdge.sym2` on `customerWeightedEdges` matches `I.customers` transported by
`some` and `vEquiv`. -/
theorem mem_map_sym2_customerWeightedEdges {e : Sym2 (Fin (Fintype.card (Option V)))} :
    e ∈ I.customerWeightedEdges.map WeightedEdge.sym2 ↔
      ∃ c ∈ I.customers, e = (c.map some).map I.vEquiv := by
  simp only [customerWeightedEdges, List.map_map, List.mem_map, Finset.mem_toList]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c, hc, ?_⟩
    have hout : s(c.out.1, c.out.2) = c := Quot.out_eq c
    change s(I.vEquiv (some c.out.1), I.vEquiv (some c.out.2)) = (c.map some).map I.vEquiv
    conv_rhs => rw [← hout]
    rfl
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c, hc, ?_⟩
    have hout : s(c.out.1, c.out.2) = c := Quot.out_eq c
    change s(I.vEquiv (some c.out.1), I.vEquiv (some c.out.2)) = (c.map some).map I.vEquiv
    conv_rhs => rw [← hout]
    rfl

/-- Vertex-disjoint customer edges form an acyclic edge list (`IsAcyclic`). -/
theorem customerWeightedEdges_isAcyclic : IsAcyclic I.customerWeightedEdges := by
  have hnod_sym2 : (I.customerWeightedEdges.map WeightedEdge.sym2).Nodup := by
    rw [customerWeightedEdges, List.map_map]
    refine (Finset.nodup_toList I.customers).map ?_
    intro e₁ e₂ heq
    simp only [Function.comp_apply, WeightedEdge.sym2_eq] at heq
    have hinj : Function.Injective (fun v : V => I.vEquiv (some v)) :=
      I.vEquiv.injective.comp (Option.some_injective V)
    have h1 : s(e₁.out.1, e₁.out.2) = s(e₂.out.1, e₂.out.2) := by
      have hm : s(e₁.out.1, e₁.out.2).map (fun v => I.vEquiv (some v)) =
          s(e₂.out.1, e₂.out.2).map (fun v => I.vEquiv (some v)) := heq
      exact Sym2.map.injective hinj hm
    rw [← Quot.out_eq e₁, ← Quot.out_eq e₂]
    exact h1
  have hno_loop : ∀ e ∈ I.customerWeightedEdges, e.u ≠ e.v := by
    intro e he
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
    intro hEq
    have h1 : c.out.1 = c.out.2 := Option.some.inj (I.vEquiv.injective hEq)
    have hdiag : c.IsDiag := by
      have hout : s(c.out.1, c.out.2) = c := Quot.out_eq c
      rw [← hout, h1]
      exact Sym2.mk_isDiag_iff.mpr rfl
    exact I.customers_loopless c (Finset.mem_toList.mp hc) hdiag
  -- Every vertex in `toSimpleGraph I.customerWeightedEdges` has degree ≤ 1, hence it is acyclic!
  rw [isAcyclic_iff_toSimpleGraph]
  refine ⟨?_, hnod_sym2, hno_loop⟩
  -- A graph where each vertex has at most one neighbor has no cycles (`SimpleGraph.IsAcyclic`)!
  intro v p hp
  have hdeg1 : ∀ x y z : Fin (Fintype.card (Option V)),
      (toSimpleGraph I.customerWeightedEdges).Adj x y →
      (toSimpleGraph I.customerWeightedEdges).Adj x z → y = z := by
    intro x y z hxy hxz
    rw [toSimpleGraph_adj] at hxy hxz
    obtain ⟨c₁, hc₁, h1⟩ := I.mem_map_sym2_customerWeightedEdges.mp hxy.1
    obtain ⟨c₂, hc₂, h2⟩ := I.mem_map_sym2_customerWeightedEdges.mp hxz.1
    have hmap_eq : ∀ {a b : Fin (Fintype.card (Option V))} {c : Sym2 V},
        s(a, b) = (c.map some).map I.vEquiv →
        ∃ u w : V, a = I.vEquiv (some u) ∧ b = I.vEquiv (some w) ∧ s(u, w) = c := by
      intro a b c h
      induction c using Sym2.ind with
      | _ u w =>
        change s(a, b) = s(I.vEquiv (some u), I.vEquiv (some w)) at h
        rw [Sym2.eq_iff] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨u, w, rfl, rfl, rfl⟩
        · exact ⟨w, u, rfl, rfl, Sym2.eq_swap⟩
    obtain ⟨u₁, w₁, hx1, hy1, hc1⟩ := hmap_eq h1
    obtain ⟨u₂, w₂, hx2, hz2, hc2⟩ := hmap_eq h2
    have hu : u₁ = u₂ := Option.some.inj (I.vEquiv.injective (hx1.symm.trans hx2))
    subst hu
    have hceq : c₁ = c₂ :=
      (I.eq_customerEdge_of_mem hc₁ (hc1 ▸ Sym2.mem_mk_left _ _)).trans
        (I.eq_customerEdge_of_mem hc₂ (hc2 ▸ Sym2.mem_mk_left _ _)).symm
    have hww : w₁ = w₂ := Sym2.congr_right.mp (hc1.trans (hceq.trans hc2.symm))
    rw [hy1, hz2, hww]
  cases p with
  | nil => exact hp.ne_nil rfl
  | cons h₁ p₁ =>
    cases p₁ with
    | nil => exact (toSimpleGraph I.customerWeightedEdges).loopless.irrefl v h₁
    | cons h₂ p₂ =>
      rename_i u w
      have hvw : v = w := hdeg1 u v w h₁.symm h₂
      have hnd : (SimpleGraph.Walk.cons h₁ (SimpleGraph.Walk.cons h₂ p₂)).edges.Nodup :=
        hp.edges_nodup
      rw [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
      exact hnd.1 (List.mem_cons.mpr (Or.inl (by rw [hvw, Sym2.eq_swap])))

/-- A list of edges `A ++ B` is acyclic whenever `A` is acyclic and `B` is acyclic relative to
`edgePartition A`. -/
theorem isAcyclic_append_of_isAcyclicFrom {n : ℕ} {W : Type}
    {A B : List (WeightedEdge n W)} (hA : IsAcyclic A)
    (hB : IsAcyclicFrom (edgePartition A) B) :
    IsAcyclic (A ++ B) := by
  unfold IsAcyclic at hA ⊢
  unfold IsAcyclicFrom at hA hB ⊢
  rw [edgePartitionFrom_append, List.length_append]
  change (edgePartitionFrom (edgePartition A) B).numComponents + (A.length + B.length) =
    (Partition.discrete n).numComponents
  have h1 : (edgePartitionFrom (edgePartition A) B).numComponents + B.length =
      (edgePartition A).numComponents := hB
  have h2 : (edgePartition A).numComponents + A.length =
      (Partition.discrete n).numComponents := hA
  omega

/-- Conversely, if `A ++ B` is acyclic and `A` is acyclic, then `B` is acyclic relative to
`edgePartition A`. -/
theorem isAcyclicFrom_of_isAcyclic_append {n : ℕ} {W : Type}
    {A B : List (WeightedEdge n W)} (hA : IsAcyclic A) (hAB : IsAcyclic (A ++ B)) :
    IsAcyclicFrom (edgePartition A) B := by
  unfold IsAcyclic at hA hAB
  unfold IsAcyclicFrom at hA hAB ⊢
  rw [edgePartitionFrom_append, List.length_append] at hAB
  change (edgePartitionFrom (edgePartition A) B).numComponents + (A.length + B.length) =
    (Partition.discrete n).numComponents at hAB
  have h2 : (edgePartition A).numComponents + A.length =
      (Partition.discrete n).numComponents := hA
  omega

/-- Greedy Kruskal completion `E'` starting from `edgePartition E*` on `allWeightedEdges`. -/
noncomputable def mstExtraEdges : List (WeightedEdge (Fintype.card (Option V)) ℝ) :=
  let _ := Classical.decRel (α := ℝ) (· ≤ ·)
  kruskalScan (edgePartition I.customerWeightedEdges) (sortEdges I.allWeightedEdges)

/-- Full constrained MST edge list `T* = E* ++ E'`. -/
noncomputable def mstAllEdges : List (WeightedEdge (Fintype.card (Option V)) ℝ) :=
  I.customerWeightedEdges ++ I.mstExtraEdges

/-- `I.mstAllEdges` decomposes as `I.customerWeightedEdges ++ I.mstExtraEdges`. -/
theorem mstAllEdges_eq : I.mstAllEdges = I.customerWeightedEdges ++ I.mstExtraEdges := by
  rfl

/-- `I.mstExtraEdges` is a sublist of `sortEdges I.allWeightedEdges`. -/
theorem mstExtraEdges_sublist_sortEdges :
    I.mstExtraEdges.Sublist (@sortEdges _ ℝ _ (Classical.decRel _) I.allWeightedEdges) :=
  kruskalScan_sublist _ _

/-- All edges in `allWeightedEdges` connect `Fin (Fintype.card (Option V))` into `1` component. -/
theorem numComponents_allWeightedEdges :
    (edgePartition I.allWeightedEdges).numComponents = 1 := by
  rw [numComponents_edgePartition_eq_one_iff_connected, allWeightedEdges, toSimpleGraph_graphEdges]
  have : Nonempty (Fin (Fintype.card (Option V))) := ⟨I.vEquiv none⟩
  exact SimpleGraph.connected_top

/-- Any partition coarsened by `allWeightedEdges` has `numComponents = 1`. -/
theorem numComponents_edgePartitionFrom_allWeightedEdges
    (p : Partition (Fintype.card (Option V))) :
    (edgePartitionFrom p I.allWeightedEdges).numComponents = 1 := by
  have hn : 0 < Fintype.card (Option V) := Fintype.card_pos_iff.mpr ⟨none⟩
  have hpos := Partition.numComponents_pos hn (edgePartitionFrom p I.allWeightedEdges)
  have hall : ∀ x y : Fin (Fintype.card (Option V)),
      (edgePartitionFrom p I.allWeightedEdges).rel x y = true := by
    intro x y
    rw [rel_edgePartitionFrom_iff_eqvGen]
    have h1 : (edgePartition I.allWeightedEdges).rel x y = true := by
      rw [rel_edgePartition_iff_reachable, allWeightedEdges, toSimpleGraph_graphEdges]
      exact SimpleGraph.connected_top x y
    rw [rel_edgePartition_iff_eqvGen] at h1
    exact Relation.EqvGen.mono (fun _ _ h => Or.inr h) _ _ h1
  have hcomp : (edgePartitionFrom p I.allWeightedEdges).components =
      {(edgePartitionFrom p I.allWeightedEdges).classOf (I.vEquiv none)} := by
    ext c
    simp only [Partition.mem_components, Finset.mem_singleton]
    exact ⟨fun ⟨x, hx⟩ => hx ▸ Partition.classOf_eq_iff.mpr (hall x (I.vEquiv none)),
      fun h => ⟨I.vEquiv none, h.symm⟩⟩
  rw [Partition.numComponents, hcomp, Finset.card_singleton]

/-- Every edge in `mstExtraEdges` has weight `I.wFin e.sym2`. -/
theorem mstExtraEdges_weight {e : WeightedEdge (Fintype.card (Option V)) ℝ}
    (he : e ∈ I.mstExtraEdges) : e.weight = I.wFin e.sym2 := by
  classical
  have hsub : e ∈ I.allWeightedEdges := by
    have h1 := (kruskalScan_sublist (edgePartition I.customerWeightedEdges)
      (@sortEdges _ ℝ _ (Classical.decRel _) I.allWeightedEdges)).subset he
    exact (@sortEdges_perm _ ℝ _ (Classical.decRel _) I.allWeightedEdges).subset h1
  -- All edges of `graphEdges G w` have weight `w e.sym2`.
  have hmem_ge : ∀ {G : SimpleGraph (Fin (Fintype.card (Option V)))} [DecidableRel G.Adj]
      {f : WeightedEdge (Fintype.card (Option V)) ℝ},
      f ∈ graphEdges G I.wFin → f.weight = I.wFin f.sym2 := by
    intro G _ f hf
    -- `graphEdges G w` is built by `List.flatMap` of `⟨u, v, w s(u, v)⟩`.
    unfold graphEdges at hf
    rw [List.mem_flatMap] at hf
    obtain ⟨u, _, hf⟩ := hf
    rw [List.mem_map] at hf
    obtain ⟨v, _, rfl⟩ := hf
    rfl
  exact hmem_ge hsub

/-- Every edge in `mstAllEdges` has weight `I.wFin e.sym2`. -/
theorem mstAllEdges_weight {e : WeightedEdge (Fintype.card (Option V)) ℝ}
    (he : e ∈ I.mstAllEdges) : e.weight = I.wFin e.sym2 := by
  rcases List.mem_append.mp he with h1 | h2
  · exact I.customerWeightedEdges_weight h1
  · exact I.mstExtraEdges_weight h2

/-- `mstAllEdges` is acyclic. -/
theorem mstAllEdges_isAcyclic : IsAcyclic I.mstAllEdges :=
  isAcyclic_append_of_isAcyclicFrom I.customerWeightedEdges_isAcyclic
    (kruskalScan_isAcyclicFrom _ _)

/-- `mstAllEdges` connects all vertices into `1` component. -/
theorem mstAllEdges_numComponents : (edgePartition I.mstAllEdges).numComponents = 1 := by
  have h1 : edgePartition I.mstAllEdges =
      edgePartitionFrom (edgePartition I.customerWeightedEdges) I.allWeightedEdges := by
    rw [mstAllEdges, edgePartition, edgePartitionFrom_append, ← edgePartition]
    rw [mstExtraEdges, edgePartitionFrom_kruskalScan]
    exact Perm.edgePartitionFrom_eq
      (@sortEdges_perm _ ℝ _ (Classical.decRel _) I.allWeightedEdges) _
  rw [h1]
  exact I.numComponents_edgePartitionFrom_allWeightedEdges _

/-- The `SimpleGraph (Option V)` obtained by transporting `toSimpleGraph I.mstAllEdges` along
`I.vEquiv`. -/
noncomputable def constrainedMST : SimpleGraph (Option V) :=
  (toSimpleGraph I.mstAllEdges).comap I.vEquiv

/-- `I.constrainedMST` is a spanning tree of `G` containing all customer edges `E*`. -/
theorem constrainedMST_isConstrainedSpanningTree :
    I.IsConstrainedSpanningTree I.constrainedMST := by
  have hfin_tree : (toSimpleGraph I.mstAllEdges).IsTree :=
    ⟨(numComponents_edgePartition_eq_one_iff_connected _).mp I.mstAllEdges_numComponents,
      I.mstAllEdges_isAcyclic.toSimpleGraph_isAcyclic⟩
  let iso : I.constrainedMST ≃g toSimpleGraph I.mstAllEdges :=
    { toEquiv := I.vEquiv
      map_rel_iff' := Iff.rfl }
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact SimpleGraph.Connected.mk fun x y => by
      obtain ⟨w⟩ := hfin_tree.connected (I.vEquiv x) (I.vEquiv y)
      exact ⟨w.map iso.symm.toHom |>.copy
        (I.vEquiv.symm_apply_apply x) (I.vEquiv.symm_apply_apply y)⟩
  · intro x p hp
    have hmap : (p.map iso.toHom).IsCycle := hp.map iso.injective
    exact hfin_tree.isAcyclic (p.map iso.toHom) hmap
  · intro e he
    induction e using Sym2.ind with
    | _ u w =>
      change I.constrainedMST.Adj (some u) (some w)
      change (toSimpleGraph I.mstAllEdges).Adj (I.vEquiv (some u)) (I.vEquiv (some w))
      rw [toSimpleGraph_adj]
      refine ⟨?_, fun hEq => ?_⟩
      · rw [mstAllEdges, List.map_append]
        apply List.mem_append_left
        exact I.mem_map_sym2_customerWeightedEdges.mpr ⟨s(u, w), he, rfl⟩
      · have huw : u = w := Option.some.inj (I.vEquiv.injective hEq)
        exact I.customers_loopless s(u, w) he (Sym2.mk_isDiag_iff.mpr huw)

/-- The `edgeWeightSum` of `I.constrainedMST` equals `totalWeight I.mstAllEdges`. -/
theorem edgeWeightSum_constrainedMST :
    I.constrainedMST.edgeWeightSum I.sym2Cost = totalWeight I.mstAllEdges := by
  classical
  let iso : I.constrainedMST ≃g toSimpleGraph I.mstAllEdges :=
    { toEquiv := I.vEquiv
      map_rel_iff' := Iff.rfl }
  rw [I.constrainedMST.edgeWeightSum_eq_sum_edgeFinset]
  rw [← I.mstAllEdges_isAcyclic.sum_edgeFinset_toSimpleGraph I.wFin
    (fun e he => I.mstAllEdges_weight he)]
  refine Finset.sum_bij (fun e _ => e.map I.vEquiv) ?_ ?_ ?_ ?_
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    induction e using Sym2.ind with
    | _ x y => exact he
  · intro e₁ _ e₂ _ heq
    exact Sym2.map.injective I.vEquiv.injective heq
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    refine ⟨e.map I.vEquiv.symm, ?_, ?_⟩
    · rw [SimpleGraph.mem_edgeFinset]
      induction e using Sym2.ind with
      | _ x y =>
        change (toSimpleGraph I.mstAllEdges).Adj (I.vEquiv (I.vEquiv.symm x))
          (I.vEquiv (I.vEquiv.symm y))
        simpa using he
    · rw [Sym2.map_map]
      simp
  · intro e _
    rw [wFin, Sym2.map_map]
    simp

/-- Helper: given any connected simple graph `G` on `Option V` containing all edges of `E*`,
the constrained MST cost `totalWeight I.mstAllEdges` is at most `G.edgeWeightSum I.sym2Cost`. -/
theorem totalWeight_mstAllEdges_le_of_connected {G : SimpleGraph (Option V)}
    (hconn : G.Connected) (hE : ∀ e ∈ I.customers, e.map some ∈ G.edgeSet) :
    totalWeight I.mstAllEdges ≤ G.edgeWeightSum I.sym2Cost := by
  classical
  -- Transport `G` along `vEquiv` to `Gfin : SimpleGraph (Fin n)`.
  let Gfin : SimpleGraph (Fin (Fintype.card (Option V))) := G.comap I.vEquiv.symm
  let Cfin : SimpleGraph (Fin (Fintype.card (Option V))) := toSimpleGraph I.customerWeightedEdges
  have hCG : Cfin ≤ Gfin := by
    intro x y hxy
    rw [toSimpleGraph_adj] at hxy
    obtain ⟨c, hc, hce⟩ := I.mem_map_sym2_customerWeightedEdges.mp hxy.1
    change G.Adj (I.vEquiv.symm x) (I.vEquiv.symm y)
    have hmem : s(I.vEquiv.symm x, I.vEquiv.symm y) = c.map some := by
      have hm := congrArg (Sym2.map I.vEquiv.symm) hce
      rw [Sym2.map_map] at hm
      simpa [Function.comp_def] using hm
    have hset : s(I.vEquiv.symm x, I.vEquiv.symm y) ∈ G.edgeSet := hmem ▸ hE c hc
    exact hset
  -- Let `Gextra := Gfin \ Cfin` (all edges of `Gfin` outside `E*`).
  let Gextra : SimpleGraph (Fin (Fintype.card (Option V))) := Gfin \ Cfin
  let pC := edgePartition I.customerWeightedEdges
  let K := kruskalScan pC (graphEdges Gextra I.wFin)
  have hGconn : Gfin.Connected := by
    refine SimpleGraph.Connected.mk fun x y => ?_
    obtain ⟨w⟩ := hconn (I.vEquiv.symm x) (I.vEquiv.symm y)
    let iso : G ≃g Gfin := { toEquiv := I.vEquiv, map_rel_iff' := by intro a b; simp [Gfin] }
    exact ⟨(w.map iso.toHom).copy (by simp [iso]) (by simp [iso])⟩
  have hK_part : edgePartitionFrom pC K =
      edgePartitionFrom pC (@sortEdges _ ℝ _ (Classical.decRel _) I.allWeightedEdges) := by
    have h1 : (edgePartitionFrom pC K).numComponents = 1 := by
      rw [edgePartitionFrom_kruskalScan]
      have h2 : edgePartitionFrom pC (graphEdges Gextra I.wFin) =
          edgePartition (I.customerWeightedEdges ++ graphEdges Gextra I.wFin) := by
        rw [edgePartition, edgePartitionFrom_append]
        rfl
      rw [h2, numComponents_edgePartition_eq_one_iff_connected, toSimpleGraph_append,
        toSimpleGraph_graphEdges]
      have hsup : Cfin ⊔ Gextra = Gfin := by
        ext x y
        change Cfin.Adj x y ∨ (Gfin.Adj x y ∧ ¬ Cfin.Adj x y) ↔ Gfin.Adj x y
        exact ⟨fun h => h.elim (fun hc => hCG hc) And.left,
          fun hg => by by_cases hc : Cfin.Adj x y <;> simp [hc, hg]⟩
      rw [hsup]
      exact hGconn
    have h2 : (edgePartitionFrom pC
        (@sortEdges _ ℝ _ (Classical.decRel _) I.allWeightedEdges)).numComponents = 1 := by
      rw [Perm.edgePartitionFrom_eq (@sortEdges_perm _ ℝ _ (Classical.decRel _) I.allWeightedEdges)]
      exact I.numComponents_edgePartitionFrom_allWeightedEdges pC
    have hall : ∀ q : Partition (Fintype.card (Option V)), q.numComponents = 1 →
        ∀ x y, q.rel x y = true := fun q hq x y =>
      Partition.classOf_eq_iff.mp (Finset.card_le_one_iff.mp hq.le
        (q.classOf_mem_components x) (q.classOf_mem_components y))
    ext x y
    rw [hall _ h1 x y, hall _ h2 x y]
  have hK_sub : K.Subperm (@sortEdges _ ℝ _ (Classical.decRel _) I.allWeightedEdges) := by
    have h1 : K.Subperm (graphEdges Gextra I.wFin) := (kruskalScan_sublist pC _).subperm
    have h2 : (graphEdges Gextra I.wFin).Subperm I.allWeightedEdges :=
      graphEdges_subperm_of_le (le_top : Gextra ≤ ⊤) I.wFin
    exact (h1.trans h2).trans
      (@sortEdges_perm _ ℝ _ (Classical.decRel _) I.allWeightedEdges).symm.subperm
  have hK_sf : IsSpanningForestFrom pC
      (@sortEdges _ ℝ _ (Classical.decRel _) I.allWeightedEdges) K :=
    ⟨hK_sub, kruskalScan_isAcyclicFrom pC _, hK_part⟩
  have hopt : totalWeight I.mstExtraEdges ≤ totalWeight K :=
    totalWeight_kruskalScan_le pC
      (@sortEdges_sorted _ ℝ _ I.allWeightedEdges) hK_sf
  have hK_le_extra : totalWeight K ≤ totalWeight (graphEdges Gextra I.wFin) := by
    refine Sublist.totalWeight_le (kruskalScan_sublist pC _) fun e he => ?_
    unfold graphEdges at he
    rw [List.mem_flatMap] at he
    obtain ⟨u, _, he⟩ := he
    rw [List.mem_map] at he
    obtain ⟨v, _, rfl⟩ := he
    exact I.wFin_nonneg _
  have hsum_Gfin : totalWeight I.customerWeightedEdges + totalWeight (graphEdges Gextra I.wFin) =
      ∑ z ∈ Gfin.edgeFinset, I.wFin z := by
    rw [← I.customerWeightedEdges_isAcyclic.sum_edgeFinset_toSimpleGraph I.wFin
      (fun e he => I.customerWeightedEdges_weight he), totalWeight_graphEdges]
    have hdisj : Disjoint Cfin.edgeFinset Gextra.edgeFinset := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rw [SimpleGraph.mem_edgeFinset] at hz1 hz2
      induction z using Sym2.ind with
      | _ x y => exact hz2.2 hz1
    have hunion : Cfin.edgeFinset ∪ Gextra.edgeFinset = Gfin.edgeFinset := by
      ext z
      simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset]
      induction z using Sym2.ind with
      | _ x y =>
        change Cfin.Adj x y ∨ (Gfin.Adj x y ∧ ¬ Cfin.Adj x y) ↔ Gfin.Adj x y
        exact ⟨fun h => h.elim (fun hc => hCG hc) And.left,
          fun hg => by by_cases hc : Cfin.Adj x y <;> simp [hc, hg]⟩
    rw [← Finset.sum_union hdisj, hunion]
  have hG_eq : ∑ z ∈ Gfin.edgeFinset, I.wFin z = G.edgeWeightSum I.sym2Cost := by
    rw [G.edgeWeightSum_eq_sum_edgeFinset]
    refine Finset.sum_bij (fun e _ => e.map I.vEquiv.symm) ?_ ?_ ?_ ?_
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      induction e using Sym2.ind with
      | _ x y => exact he
    · intro e₁ _ e₂ _ heq
      exact Sym2.map.injective I.vEquiv.symm.injective heq
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      refine ⟨e.map I.vEquiv, ?_, ?_⟩
      · rw [SimpleGraph.mem_edgeFinset]
        induction e using Sym2.ind with
        | _ x y =>
          change G.Adj (I.vEquiv.symm (I.vEquiv x)) (I.vEquiv.symm (I.vEquiv y))
          simpa using he
      · rw [Sym2.map_map]
        simp
    · intro e _
      rfl
  rw [mstAllEdges, totalWeight_append]
  linarith

/-- Global optimality of `I.mstAllEdges`: its total weight equals `I.mstCost`. -/
theorem totalWeight_mstAllEdges_eq_mstCost : totalWeight I.mstAllEdges = I.mstCost := by
  refine le_antisymm ?_ ?_
  · refine I.le_mstCost I.constrainedMST_isConstrainedSpanningTree fun T hT => ?_
    exact I.totalWeight_mstAllEdges_le_of_connected hT.isTree.connected hT.contains
  · rw [← I.edgeWeightSum_constrainedMST]
    exact I.mstCost_le I.constrainedMST_isConstrainedSpanningTree

/-- Exact cost of the Kruskal completion edges `E'`: `c(E') = MST - c(E*)`. -/
theorem totalWeight_mstExtraEdges_eq :
    totalWeight I.mstExtraEdges = I.mstCost - I.customersCost I.customers := by
  have h1 := I.totalWeight_mstAllEdges_eq_mstCost
  rw [mstAllEdges, totalWeight_append, I.totalWeight_customerWeightedEdges] at h1
  linarith

/-- `c(E*) ≤ MST`. -/
theorem customersCost_le_mstCost : I.customersCost I.customers ≤ I.mstCost := by
  have h := I.totalWeight_mstExtraEdges_eq
  have hnn : 0 ≤ totalWeight I.mstExtraEdges := by
    rw [totalWeight]
    apply List.sum_nonneg
    intro r hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    rw [I.mstExtraEdges_weight he]
    exact I.wFin_nonneg _
  linarith

/-! ### Lemma 5: decomposition of `δ(E*)`, `c(E*)`, and `MST` across `𝒯*` -/

/-- For any canonical CARP solution `seqs`, `δ(E*) = ∑_{T ∈ seqs} δ(E*_T)`. -/
theorem delta_eq_sum_canonical {seqs : List (List (V × V))} (hsol : I.IsCanonicalSolution seqs) :
    I.delta I.customers = (seqs.map fun s => I.delta (tourEdgeSet s)).sum := by
  have hvalid := hsol.isValid
  have hpair := hvalid.pairwise_disjoint
  rw [List.pairwise_map] at hpair
  have hsum : ∀ L : List (List (V × V)),
      (∀ s ∈ L, I.IsCanonicalTour s) →
      L.Pairwise (fun s₁ s₂ => Disjoint (I.tourCustomers (tourOfPairs s₁))
        (I.tourCustomers (tourOfPairs s₂))) →
      I.delta (L.foldr (fun s acc => tourEdgeSet s ∪ acc) ∅) =
        (L.map fun s => I.delta (tourEdgeSet s)).sum := by
    intro L
    induction L with
    | nil => intro _ _; simp
    | cons s rest ih =>
      intro hcan hpw
      rw [List.pairwise_cons] at hpw
      have hdisj : Disjoint (tourEdgeSet s)
          (rest.foldr (fun t acc => tourEdgeSet t ∪ acc) ∅) := by
        have hpw1 := hpw.1
        have hcs := hcan s List.mem_cons_self
        have hcr : ∀ t ∈ rest, I.IsCanonicalTour t := fun t ht => hcan t (List.mem_cons_of_mem _ ht)
        clear ih hpw hcan
        induction rest with
        | nil => simp
        | cons t rs ih' =>
          simp only [List.foldr_cons]
          refine Finset.disjoint_union_right.mpr ⟨?_, ih'
            (fun u hu => hpw1 u (List.mem_cons_of_mem _ hu))
            (fun u hu => hcr u (List.mem_cons_of_mem _ hu))⟩
          have hd := hpw1 t List.mem_cons_self
          rwa [I.tourCustomers_tourOfPairs hcs,
            I.tourCustomers_tourOfPairs (hcr t List.mem_cons_self)] at hd
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      rw [I.delta_union hdisj,
        ih (fun t ht => hcan t (List.mem_cons_of_mem _ ht)) hpw.2]
  have hunion : seqs.foldr (fun s acc => tourEdgeSet s ∪ acc) ∅ = I.customers := by
    ext e
    constructor
    · intro he
      have hsub : ∀ L : List (List (V × V)), (∀ s ∈ L, I.IsCanonicalTour s) →
          L.foldr (fun s acc => tourEdgeSet s ∪ acc) ∅ ⊆ I.customers := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons s rest ih =>
          intro hcan
          refine Finset.union_subset ?_ (ih fun t ht => hcan t (List.mem_cons_of_mem _ ht))
          rw [← I.tourCustomers_tourOfPairs (hcan s List.mem_cons_self)]
          exact I.tourCustomers_subset _
      exact hsub seqs (fun s hs => (hsol.all_canonical s hs).2) he
    · intro he
      obtain ⟨T, hT, heT⟩ := hvalid.covers_all e he
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hT
      rw [I.tourCustomers_tourOfPairs (hsol.all_canonical s hs).2] at heT
      have hmem : ∀ L : List (List (V × V)), s ∈ L →
          e ∈ L.foldr (fun t acc => tourEdgeSet t ∪ acc) ∅ := by
        intro L hL
        induction L with
        | nil => cases hL
        | cons t rest ih =>
          simp only [List.foldr_cons, Finset.mem_union]
          rcases List.mem_cons.mp hL with rfl | hrest
          · exact Or.inl heT
          · exact Or.inr (ih hrest)
      exact hmem seqs hs
  rw [← hunion]
  exact hsum seqs (fun s hs => (hsol.all_canonical s hs).2) hpair

/-- For any canonical CARP solution `seqs`, `c(E*) = ∑_{T ∈ seqs} c(E*_T)`. -/
theorem customersCost_eq_sum_canonical {seqs : List (List (V × V))}
    (hsol : I.IsCanonicalSolution seqs) :
    I.customersCost I.customers = (seqs.map fun s => I.customersCost (tourEdgeSet s)).sum := by
  have hvalid := hsol.isValid
  have hpair := hvalid.pairwise_disjoint
  rw [List.pairwise_map] at hpair
  have hsum : ∀ L : List (List (V × V)),
      (∀ s ∈ L, I.IsCanonicalTour s) →
      L.Pairwise (fun s₁ s₂ => Disjoint (I.tourCustomers (tourOfPairs s₁))
        (I.tourCustomers (tourOfPairs s₂))) →
      I.customersCost (L.foldr (fun s acc => tourEdgeSet s ∪ acc) ∅) =
        (L.map fun s => I.customersCost (tourEdgeSet s)).sum := by
    intro L
    induction L with
    | nil => intro _ _; simp
    | cons s rest ih =>
      intro hcan hpw
      rw [List.pairwise_cons] at hpw
      have hdisj : Disjoint (tourEdgeSet s)
          (rest.foldr (fun t acc => tourEdgeSet t ∪ acc) ∅) := by
        have hpw1 := hpw.1
        have hcs := hcan s List.mem_cons_self
        have hcr : ∀ t ∈ rest, I.IsCanonicalTour t := fun t ht => hcan t (List.mem_cons_of_mem _ ht)
        clear ih hpw hcan
        induction rest with
        | nil => simp
        | cons t rs ih' =>
          simp only [List.foldr_cons]
          refine Finset.disjoint_union_right.mpr ⟨?_, ih'
            (fun u hu => hpw1 u (List.mem_cons_of_mem _ hu))
            (fun u hu => hcr u (List.mem_cons_of_mem _ hu))⟩
          have hd := hpw1 t List.mem_cons_self
          rwa [I.tourCustomers_tourOfPairs hcs,
            I.tourCustomers_tourOfPairs (hcr t List.mem_cons_self)] at hd
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      rw [I.customersCost_union hdisj,
        ih (fun t ht => hcan t (List.mem_cons_of_mem _ ht)) hpw.2]
  have hunion : seqs.foldr (fun s acc => tourEdgeSet s ∪ acc) ∅ = I.customers := by
    ext e
    constructor
    · intro he
      have hsub : ∀ L : List (List (V × V)), (∀ s ∈ L, I.IsCanonicalTour s) →
          L.foldr (fun s acc => tourEdgeSet s ∪ acc) ∅ ⊆ I.customers := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons s rest ih =>
          intro hcan
          refine Finset.union_subset ?_ (ih fun t ht => hcan t (List.mem_cons_of_mem _ ht))
          rw [← I.tourCustomers_tourOfPairs (hcan s List.mem_cons_self)]
          exact I.tourCustomers_subset _
      exact hsub seqs (fun s hs => (hsol.all_canonical s hs).2) he
    · intro he
      obtain ⟨T, hT, heT⟩ := hvalid.covers_all e he
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hT
      rw [I.tourCustomers_tourOfPairs (hsol.all_canonical s hs).2] at heT
      have hmem : ∀ L : List (List (V × V)), s ∈ L →
          e ∈ L.foldr (fun t acc => tourEdgeSet t ∪ acc) ∅ := by
        intro L hL
        induction L with
        | nil => cases hL
        | cons t rest ih =>
          simp only [List.foldr_cons, Finset.mem_union]
          rcases List.mem_cons.mp hL with rfl | hrest
          · exact Or.inl heT
          · exact Or.inr (ih hrest)
      exact hmem seqs hs
  rw [← hunion]
  exact hsum seqs (fun s hs => (hsol.all_canonical s hs).2) hpair

/-- Path-graph tree lemma: given a nonempty duplicate-free list `verts` whose elements are exactly
those of `U : Finset (Option V)`, the path graph with edges `verts.consecutivePairs` is a spanning
tree of `U` whose `edgeWeightSum` equals `walkCost I.cost verts`. -/
theorem pathGraph_isTree_and_weight {U : Finset (Option V)} {verts : List (Option V)}
    (hne : 0 < verts.length) (hnod : verts.Nodup)
    (hmem : ∀ x : Option V, x ∈ verts ↔ x ∈ U) :
    ∃ P : SimpleGraph U, P.IsTree ∧
      (∀ u v : U, P.Adj u v ↔ (u.1, v.1) ∈ verts.consecutivePairs ∨
        (v.1, u.1) ∈ verts.consecutivePairs) ∧
      P.edgeWeightSum (I.subSym2Cost U) = walkCost I.cost verts := by
  classical
  let P : SimpleGraph U :=
    { Adj := fun x y => (x.1, y.1) ∈ verts.consecutivePairs ∨ (y.1, x.1) ∈ verts.consecutivePairs
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun x h => by
        have hself : (x.1, x.1) ∈ verts.consecutivePairs := h.elim id id
        have hno : ∀ l : List (Option V), l.Nodup → ∀ a, (a, a) ∉ l.consecutivePairs := by
          intro l hl a
          induction l with
          | nil => simp
          | cons b rest ih =>
            rw [List.nodup_cons] at hl
            cases rest with
            | nil => simp
            | cons c cs =>
              rw [List.consecutivePairs_cons_cons, List.mem_cons, Prod.mk.injEq]
              rintro (⟨rfl, rfl⟩ | htail)
              · exact hl.1 List.mem_cons_self
              · exact ih hl.2 htail
        exact hno verts hnod x.1 hself⟩ }
  have hidx_get : ∀ (l : List (Option V)), l.Nodup → ∀ (i : ℕ) (hi : i < l.length),
      l.idxOf l[i] = i := by
    intro l hl
    induction l with
    | nil => intro i hi; simp at hi
    | cons a rest ih =>
      intro i hi
      rw [List.nodup_cons] at hl
      cases i with
      | zero => simp
      | succ j =>
        have hj : j < rest.length := by simpa using hi
        have hne' : a ≠ rest[j]'hj := fun heq => hl.1 (heq ▸ List.getElem_mem hj)
        simp only [List.getElem_cons_succ, List.idxOf_cons_ne _ hne', ih hl.2 j hj]
  let eU : U ≃ Fin verts.length :=
    { toFun := fun x => ⟨verts.idxOf x.1, List.idxOf_lt_length_iff.mpr ((hmem x.1).mpr x.2)⟩
      invFun := fun i => ⟨verts[i.1], (hmem _).mp (List.getElem_mem i.2)⟩
      left_inv := fun x => Subtype.ext (List.getElem_idxOf _)
      right_inv := fun i => Fin.ext (hidx_get verts hnod i.1 i.2) }
  have hP_adj_iff : ∀ u v : U,
      P.Adj u v ↔ (eU u).1 + 1 = (eU v).1 ∨ (eU v).1 + 1 = (eU u).1 := by
    have hcp_iff : ∀ (l : List (Option V)), l.Nodup → ∀ (a b : Option V),
        (a, b) ∈ l.consecutivePairs ↔
          ∃ (i : ℕ) (hi : i + 1 < l.length), l[i] = a ∧ l[i + 1] = b := by
      intro l hl a b
      constructor
      · intro h
        induction l with
        | nil => simp at h
        | cons x xs ih =>
          rw [List.nodup_cons] at hl
          cases xs with
          | nil => simp at h
          | cons y ys =>
            rw [List.consecutivePairs_cons_cons, List.mem_cons, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩ | htail
            · exact ⟨0, by simp, rfl, rfl⟩
            · obtain ⟨i, hi, h1, h2⟩ := ih hl.2 htail
              exact ⟨i + 1, by simpa using hi, h1, h2⟩
      · rintro ⟨i, hi, rfl, rfl⟩
        exact List.getElem_mem_consecutivePairs l i hi
    intro u v
    change (u.1, v.1) ∈ verts.consecutivePairs ∨ (v.1, u.1) ∈ verts.consecutivePairs ↔ _
    rw [hcp_iff verts hnod u.1 v.1, hcp_iff verts hnod v.1 u.1]
    constructor
    · rintro (⟨i, hi, h1, h2⟩ | ⟨i, hi, h1, h2⟩)
      · left
        have hi1 : (eU u).1 = i := by
          simp only [eU, Equiv.coe_fn_mk, ← h1]
          exact hidx_get verts hnod i (by omega)
        have hi2 : (eU v).1 = i + 1 := by
          simp only [eU, Equiv.coe_fn_mk, ← h2]
          exact hidx_get verts hnod (i + 1) hi
        omega
      · right
        have hi1 : (eU v).1 = i := by
          simp only [eU, Equiv.coe_fn_mk, ← h1]
          exact hidx_get verts hnod i (by omega)
        have hi2 : (eU u).1 = i + 1 := by
          simp only [eU, Equiv.coe_fn_mk, ← h2]
          exact hidx_get verts hnod (i + 1) hi
        omega
    · rintro (h | h)
      · left
        refine ⟨(eU u).1, by omega, List.getElem_idxOf _, ?_⟩
        have hv : verts[(eU v).1] = v.1 := List.getElem_idxOf _
        simpa only [← h] using hv
      · right
        refine ⟨(eU v).1, by omega, List.getElem_idxOf _, ?_⟩
        have hu : verts[(eU u).1] = u.1 := List.getElem_idxOf _
        simpa only [← h] using hu
  let pathEdges : List (WeightedEdge verts.length ℕ) :=
    (List.range (verts.length - 1)).attach.map fun ⟨i, hi⟩ =>
      ⟨⟨i, by have := List.mem_range.mp hi; omega⟩,
       ⟨i + 1, by have := List.mem_range.mp hi; omega⟩, 0⟩
  have hP_iso : P ≃g toSimpleGraph pathEdges :=
    { toEquiv := eU
      map_rel_iff' := by
        intro u v
        rw [toSimpleGraph_adj, hP_adj_iff]
        constructor
        · rintro ⟨hmem', _⟩
          obtain ⟨e, he, hsym⟩ := List.mem_map.mp hmem'
          obtain ⟨⟨i, _⟩, _, rfl⟩ := List.mem_map.mp he
          simp only [WeightedEdge.sym2_eq, Sym2.eq_iff, Fin.ext_iff] at hsym
          exact hsym.imp (fun h => by omega) (fun h => by omega)
        · intro h
          refine ⟨?_, fun heq => by have := congrArg Fin.val heq; omega⟩
          rcases h with h | h
          · refine List.mem_map.mpr ⟨⟨⟨(eU u).1, (eU u).2⟩, ⟨(eU u).1 + 1, by omega⟩, 0⟩, ?_, ?_⟩
            · refine List.mem_map.mpr ⟨⟨(eU u).1, List.mem_range.mpr (by omega)⟩,
                List.mem_attach _ _, rfl⟩
            · rw [WeightedEdge.sym2_eq]
              have hfin : (⟨(eU u).1 + 1, by omega⟩ : Fin verts.length) = eU v := Fin.ext h
              rw [hfin]
          · refine List.mem_map.mpr ⟨⟨⟨(eU v).1, (eU v).2⟩, ⟨(eU v).1 + 1, by omega⟩, 0⟩, ?_, ?_⟩
            · refine List.mem_map.mpr ⟨⟨(eU v).1, List.mem_range.mpr (by omega)⟩,
                List.mem_attach _ _, rfl⟩
            · rw [WeightedEdge.sym2_eq, Sym2.eq_swap]
              have hfin : (⟨(eU v).1 + 1, by omega⟩ : Fin verts.length) = eU u := Fin.ext h
              rw [hfin] }
  have hpath_conn : (toSimpleGraph pathEdges).Connected := by
    have : Nonempty (Fin verts.length) := ⟨⟨0, hne⟩⟩
    refine SimpleGraph.Connected.mk fun a b => ?_
    have hreach0 : ∀ k : ℕ, (hk : k < verts.length) →
        (toSimpleGraph pathEdges).Reachable ⟨0, hne⟩ ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ k ih =>
        intro hk
        refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
        rw [toSimpleGraph_adj]
        refine ⟨List.mem_map.mpr ⟨⟨⟨k, by omega⟩, ⟨k + 1, hk⟩, 0⟩, ?_, rfl⟩,
          by simp [Fin.ext_iff]⟩
        exact List.mem_map.mpr ⟨⟨k, List.mem_range.mpr (by omega)⟩, List.mem_attach _ _, rfl⟩
    exact (hreach0 a.1 a.2).symm.trans (hreach0 b.1 b.2)
  have hpath_acyc : IsAcyclic pathEdges := by
    unfold IsAcyclic IsAcyclicFrom
    have hcomp : (edgePartition pathEdges).numComponents = 1 :=
      (numComponents_edgePartition_eq_one_iff_connected _).mpr hpath_conn
    have hlen : pathEdges.length = verts.length - 1 := by simp [pathEdges]
    change (edgePartition pathEdges).numComponents + pathEdges.length =
      (Partition.discrete verts.length).numComponents
    rw [hcomp, hlen, Partition.numComponents_discrete]
    omega
  have htree_fin : (toSimpleGraph pathEdges).IsTree :=
    ⟨hpath_conn, hpath_acyc.toSimpleGraph_isAcyclic⟩
  have hU_ne : Nonempty U := ⟨eU.symm ⟨0, hne⟩⟩
  have hP_tree : P.IsTree :=
    ⟨SimpleGraph.Connected.mk fun x y => by
        obtain ⟨w⟩ := htree_fin.connected (hP_iso x) (hP_iso y)
        exact ⟨(w.map hP_iso.symm.toHom).copy (by simp) (by simp)⟩,
      fun x p hp => htree_fin.isAcyclic (p.map hP_iso.toHom) (hp.map hP_iso.injective)⟩
  have hweight : P.edgeWeightSum (I.subSym2Cost U) = walkCost I.cost verts := by
    rw [P.edgeWeightSum_eq_sum_edgeFinset, walkCost_eq_sum]
    have hsum_cp : (verts.consecutivePairs.map fun e => I.cost e.1 e.2).sum =
        ∑ i : Fin (verts.length - 1), I.cost verts[i.1] verts[i.1 + 1] := by
      have haux : ∀ L : List (Option V),
          (L.consecutivePairs.map fun e => I.cost e.1 e.2).sum =
            ∑ i ∈ Finset.range (L.length - 1),
              I.cost (L.getD i none) (L.getD (i + 1) none) := by
        intro L
        induction L with
        | nil => simp
        | cons a rest ih =>
          cases rest with
          | nil => simp
          | cons b bs =>
            rw [List.consecutivePairs_cons_cons, List.map_cons, List.sum_cons, ih]
            have hlen : (a :: b :: bs).length - 1 = ((b :: bs).length - 1) + 1 := by simp
            rw [hlen, Finset.sum_range_succ', add_comm (I.cost a b)]
            rfl
      rw [haux verts, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
      rfl
    rw [hsum_cp]
    symm
    refine Finset.sum_bij (fun (i : Fin (verts.length - 1)) _ =>
        s(eU.symm ⟨i.1, by omega⟩, eU.symm ⟨i.1 + 1, by omega⟩)) ?_ ?_ ?_ ?_
    · intro i _
      rw [SimpleGraph.mem_edgeFinset]
      change P.Adj _ _
      rw [hP_adj_iff]
      left
      simp
    · intro i₁ _ i₂ _ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := congrArg (fun x => (eU x).1) h1
        simp only [Equiv.apply_symm_apply] at this
        exact Fin.ext this
      · have hA := congrArg (fun x => (eU x).1) h1
        have hB := congrArg (fun x => (eU x).1) h2
        simp only [Equiv.apply_symm_apply] at hA hB
        omega
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        have hadj := (hP_adj_iff u v).mp he
        rcases hadj with h | h
        · refine ⟨⟨(eU u).1, by omega⟩, Finset.mem_univ _, ?_⟩
          have hv : (⟨(eU u).1 + 1, by omega⟩ : Fin verts.length) = eU v := Fin.ext h
          rw [hv, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        · refine ⟨⟨(eU v).1, by omega⟩, Finset.mem_univ _, ?_⟩
          have hu : (⟨(eU v).1 + 1, by omega⟩ : Fin verts.length) = eU u := Fin.ext h
          rw [hu, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Sym2.eq_swap]
    · intro i _
      rw [I.subSym2Cost_mk]
      rfl
  exact ⟨P, hP_tree, fun _ _ => Iff.rfl, hweight⟩

/-- Every nonempty canonical tour `seq` admits a constrained spanning tree of `G[V_T]` containing
`E*_T` (for example, deleting the final depot edge from the cycle `tourOfPairs seq`). -/
theorem exists_constrainedSubtree_of_canonical {seq : List (V × V)} (hcan : I.IsCanonicalTour seq) :
    ∃ T : SimpleGraph (tourVertices seq),
      IsConstrainedSubtree (tourVertices seq) (tourEdgeSet seq) T ∧
      T.edgeWeightSum (I.subSym2Cost (tourVertices seq)) = I.mstTourCost seq := by
  classical
  let verts : List (Option V) := none :: seq.flatMap (fun p => [some p.1, some p.2])
  have hverts_nodup : verts.Nodup := by
    rw [List.nodup_cons]
    refine ⟨by simp [List.mem_flatMap], ?_⟩
    have hmap : ∀ L : List (V × V), L.flatMap (fun p => [some p.1, some p.2]) =
        (L.flatMap fun p => [p.1, p.2]).map some := by
      intro L
      induction L with
      | nil => rfl
      | cons p rest ih => simp [List.flatMap_cons, ih]
    rw [hmap seq]
    exact hcan.nodup_vertices.map (Option.some_injective V)
  have hverts_mem : ∀ x : Option V, x ∈ verts ↔ x ∈ tourVertices seq := by
    intro x
    rw [mem_tourVertices_iff]
    simp [verts]
  obtain ⟨P, hP_tree, hP_adj, _⟩ :=
    I.pathGraph_isTree_and_weight (by simp [verts]) hverts_nodup hverts_mem
  have hP_sub : IsConstrainedSubtree (tourVertices seq) (tourEdgeSet seq) P := by
    refine ⟨hP_tree, fun e he u v huv => ?_⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    obtain ⟨A, B, rfl⟩ := List.append_of_mem hp
    have hpair_mem : (some p.1, some p.2) ∈ verts.consecutivePairs := by
      have hsplit : verts =
          (none :: A.flatMap (fun q => [some q.1, some q.2])) ++
            some p.1 :: some p.2 :: B.flatMap (fun q => [some q.1, some q.2]) := by
        simp [verts, List.flatMap_append]
      rw [hsplit]
      have hmem_cp : ∀ (X : List (Option V)) (a b : Option V) (Y : List (Option V)),
          (a, b) ∈ (X ++ a :: b :: Y).consecutivePairs := by
        intro X a b Y
        induction X with
        | nil => simp
        | cons z zs ih =>
          cases zs with
          | nil => simp
          | cons z' zs' =>
            simp only [List.cons_append, List.consecutivePairs_cons_cons, List.mem_cons]
            exact Or.inr ih
      exact hmem_cp _ _ _ _
    rw [hP_adj]
    change s(u.1, v.1) = s(some p.1, some p.2) at huv
    rw [Sym2.eq_iff] at huv
    rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (by rw [h1, h2]; exact hpair_mem)
    · exact Or.inr (by rw [h1, h2]; exact hpair_mem)
  -- Since `SimpleGraph (tourVertices seq)` is finite, the minimum is attained!
  let S : Finset (SimpleGraph (tourVertices seq)) :=
    Finset.univ.filter fun T => IsConstrainedSubtree (tourVertices seq) (tourEdgeSet seq) T
  have hSne : S.Nonempty := ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_univ P, hP_sub⟩⟩
  obtain ⟨T₀, hT₀_mem, hT₀_min⟩ :=
    S.exists_min_image (fun T => T.edgeWeightSum (I.subSym2Cost (tourVertices seq))) hSne
  have hT₀ : IsConstrainedSubtree (tourVertices seq) (tourEdgeSet seq) T₀ :=
    (Finset.mem_filter.mp hT₀_mem).2
  refine ⟨T₀, hT₀, le_antisymm ?_ (I.mstTourCost_le hT₀)⟩
  exact I.le_mstTourCost hT₀ fun T hT =>
    hT₀_min T (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT⟩)

/-- **Lemma 5 (part 2)**: for any canonical CARP solution `seqs`,
`MST ≤ ∑_{T ∈ seqs} MST_T`. -/
theorem mstCost_le_sum_mstTourCost {seqs : List (List (V × V))}
    (hsol : I.IsCanonicalSolution seqs) :
    I.mstCost ≤ (seqs.map I.mstTourCost).sum := by
  classical
  -- Choose an optimal constrained subtree `S_s` for each `s ∈ seqs`.
  have hchoose : ∀ s : List (V × V), s ∈ seqs →
      ∃ T : SimpleGraph (tourVertices s),
        IsConstrainedSubtree (tourVertices s) (tourEdgeSet s) T ∧
        T.edgeWeightSum (I.subSym2Cost (tourVertices s)) = I.mstTourCost s :=
    fun s hs => I.exists_constrainedSubtree_of_canonical (hsol.all_canonical s hs).2
  let treeOf (s : List (V × V)) : SimpleGraph (Option V) :=
    if hs : s ∈ seqs then
      { Adj := fun x y => ∃ (hx : x ∈ tourVertices s) (hy : y ∈ tourVertices s),
          (hchoose s hs).choose.Adj ⟨x, hx⟩ ⟨y, hy⟩
        symm := ⟨fun x y h => by
          obtain ⟨hx, hy, hadj⟩ := h
          exact ⟨hy, hx, hadj.symm⟩⟩
        loopless := ⟨fun x h => by
          obtain ⟨hx, _, hadj⟩ := h
          exact (hchoose s hs).choose.loopless.irrefl ⟨x, hx⟩ hadj⟩ }
    else ⊥
  let G : SimpleGraph (Option V) := seqs.foldr (fun s acc => treeOf s ⊔ acc) ⊥
  have htreeOf_cost : ∀ s (hs : s ∈ seqs),
      (treeOf s).edgeWeightSum I.sym2Cost = I.mstTourCost s := by
    intro s hs
    let T := (hchoose s hs).choose
    have hT_eq : T.edgeWeightSum (I.subSym2Cost (tourVertices s)) = I.mstTourCost s :=
      (hchoose s hs).choose_spec.2
    rw [← hT_eq, (treeOf s).edgeWeightSum_eq_sum_edgeFinset, T.edgeWeightSum_eq_sum_edgeFinset]
    symm
    refine Finset.sum_bij (fun e _ => e.map Subtype.val) ?_ ?_ ?_ ?_
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      induction e using Sym2.ind with
      | _ x y =>
        simp only [treeOf, dite_eq_left hs]
        exact ⟨x.2, y.2, he⟩
    · intro e₁ _ e₂ _ heq
      exact Sym2.map.injective Subtype.val_injective heq
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ x y =>
        have h1 : (treeOf s).Adj x y := he
        simp only [treeOf, dite_eq_left hs] at h1
        obtain ⟨hx, hy, hadj⟩ := h1
        exact ⟨s(⟨x, hx⟩, ⟨y, hy⟩), SimpleGraph.mem_edgeFinset.mpr hadj, rfl⟩
    · intro e _
      exact I.subSym2Cost_map (tourVertices s) e
  have htreeOf_le : ∀ s ∈ seqs, treeOf s ≤ G := by
    have hle : ∀ L : List (List (V × V)), ∀ s ∈ L,
        treeOf s ≤ L.foldr (fun t acc => treeOf t ⊔ acc) ⊥ := by
      intro L
      induction L with
      | nil => intro _ hs; cases hs
      | cons t rest ih =>
        intro s hs
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hs with rfl | hrest
        · exact le_sup_left
        · exact (ih s hrest).trans le_sup_right
    exact hle seqs
  have hG_conn : G.Connected := by
    refine SimpleGraph.Connected.mk fun x y => ?_
    have hto_none : ∀ z : Option V, G.Reachable z none := by
      intro z
      cases z with
      | none => exact SimpleGraph.Reachable.refl none
      | some v =>
        obtain ⟨T, hT, heT⟩ := hsol.isValid.covers_all (I.customerEdge v) (I.customerEdge_mem v)
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hT
        have hcs := (hsol.all_canonical s hs).2
        rw [I.tourCustomers_tourOfPairs hcs, mem_tourEdgeSet_iff] at heT
        obtain ⟨p, hp, hpe⟩ := List.mem_map.mp heT
        have hv_mem : some v ∈ tourVertices s := by
          have hv_in : v ∈ s(p.1, p.2) := hpe.symm ▸ I.mem_customerEdge v
          rcases Sym2.mem_iff.mp hv_in with rfl | rfl
          · exact (mem_tourVertices_of_mem hp).1
          · exact (mem_tourVertices_of_mem hp).2
        let Ts := (hchoose s hs).choose
        have hTs_conn : Ts.Connected := (hchoose s hs).choose_spec.1.isTree.connected
        obtain ⟨w⟩ := hTs_conn ⟨some v, hv_mem⟩ ⟨none, none_mem_tourVertices s⟩
        let hom : Ts →g treeOf s :=
          { toFun := Subtype.val
            map_rel' := by
              intro a b hab
              simp only [treeOf, dite_eq_left hs]
              exact ⟨a.2, b.2, hab⟩ }
        have hreach_s : (treeOf s).Reachable (some v) none := ⟨w.map hom⟩
        exact hreach_s.mono (htreeOf_le s hs)
    exact (hto_none x).trans (hto_none y).symm
  have hG_E : ∀ e ∈ I.customers, e.map some ∈ G.edgeSet := by
    intro e he
    obtain ⟨T, hT, heT⟩ := hsol.isValid.covers_all e he
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hT
    have hcs := (hsol.all_canonical s hs).2
    rw [I.tourCustomers_tourOfPairs hcs, mem_tourEdgeSet_iff] at heT
    obtain ⟨p, hp, hpe⟩ := List.mem_map.mp heT
    have hpm := mem_tourVertices_of_mem hp
    have hT_cont := (hchoose s hs).choose_spec.1.contains
    have hadj_s : (treeOf s).Adj (some p.1) (some p.2) := by
      simp only [treeOf, dite_eq_left hs]
      exact ⟨hpm.1, hpm.2, hT_cont e (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, hpe⟩))
        ⟨some p.1, hpm.1⟩ ⟨some p.2, hpm.2⟩ (by rw [← hpe]; rfl)⟩
    have hadj_G : G.Adj (some p.1) (some p.2) := htreeOf_le s hs hadj_s
    rw [← hpe]
    exact hadj_G
  have hG_cost : G.edgeWeightSum I.sym2Cost ≤ (seqs.map I.mstTourCost).sum := by
    have hfold : ∀ L : List (List (V × V)), (∀ s ∈ L, s ∈ seqs) →
        (L.foldr (fun s acc => treeOf s ⊔ acc) ⊥).edgeWeightSum I.sym2Cost ≤
          (L.map I.mstTourCost).sum := by
      intro L hL
      induction L with
      | nil =>
        simp only [List.foldr_nil, List.map_nil, List.sum_nil]
        rw [(⊥ : SimpleGraph (Option V)).edgeWeightSum_eq_sum_edgeFinset]
        simp
      | cons s rest ih =>
        simp only [List.foldr_cons, List.map_cons, List.sum_cons]
        have hsup_le : ∀ (A B : SimpleGraph (Option V)),
            (A ⊔ B).edgeWeightSum I.sym2Cost ≤
              A.edgeWeightSum I.sym2Cost + B.edgeWeightSum I.sym2Cost := by
          intro A B
          rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset,
            SimpleGraph.edgeWeightSum_eq_sum_edgeFinset,
            SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
          have hsub : (A ⊔ B).edgeFinset ⊆ A.edgeFinset ∪ B.edgeFinset := by
            intro e he
            rw [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset]
            rw [SimpleGraph.mem_edgeFinset] at he
            induction e using Sym2.ind with
            | _ x y => exact he
          have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => I.sym2Cost_nonneg e
          have h2 : ∑ e ∈ A.edgeFinset ∪ B.edgeFinset, I.sym2Cost e +
              ∑ e ∈ A.edgeFinset ∩ B.edgeFinset, I.sym2Cost e =
              ∑ e ∈ A.edgeFinset, I.sym2Cost e + ∑ e ∈ B.edgeFinset, I.sym2Cost e :=
            Finset.sum_union_inter
          have h3 : 0 ≤ ∑ e ∈ A.edgeFinset ∩ B.edgeFinset, I.sym2Cost e :=
            Finset.sum_nonneg fun e _ => I.sym2Cost_nonneg e
          linarith
        have h1 := hsup_le (treeOf s) (rest.foldr (fun t acc => treeOf t ⊔ acc) ⊥)
        rw [htreeOf_cost s (hL s List.mem_cons_self)] at h1
        linarith [ih fun t ht => hL t (List.mem_cons_of_mem _ ht)]
    exact hfold seqs fun _ hs => hs
  rw [← I.totalWeight_mstAllEdges_eq_mstCost]
  exact (I.totalWeight_mstAllEdges_le_of_connected hG_conn hG_E).trans hG_cost

end CARPInstance

end Papers.arxiv_2508_05471
