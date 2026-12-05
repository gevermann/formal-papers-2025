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

public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2511_10717.Defs

import Mathlib.Tactic.NormNum

/-!
# Degree-3 Reductions and Small Exceptional Graphs

This module formalizes the degree-partition sets $V_3$ and $V_{\ge 4}$, the small-order boundary
graphs $K_4$ ($n = 4$) and $K_5 - e$ ($n = 5$, constructed via `SimpleGraph.deleteEdges`), the
adjacent degree-$3$ separator analysis, and the twin degree-$3$ vertex-deletion reduction from the
proof of `\label{thm:upper_bound}` in Samuel Schneider and Torsten Ueckerdt, *Number of Edges in
3-Connected Graphs with Cyclic Neighborhoods* (`arXiv:2511.10717v1`), under standard Lean axioms.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2511_10717`:

- **Small exceptional graphs $K_4$ and $K_5 - e$**:
  - `k5MinusEdge`, `k5MinusEdge_adj`, `k5MinusEdge_adj_def`, `instDecidableRelK5MinusEdgeAdj`
  - `isVertexConnected_three_completeGraph_fin4`,
    `not_isAcyclic_neighborSet_completeGraph_fin4`,
    `exists_isCycle_neighborSet_completeGraph_fin4`,
    `ncard_edgeSet_completeGraph_fin4`, `counterexample_completeGraph_fin4`
  - `isVertexConnected_three_k5MinusEdge`, `not_isAcyclic_neighborSet_k5MinusEdge`,
    `exists_isCycle_neighborSet_k5MinusEdge`, `ncard_edgeSet_k5MinusEdge`,
    `counterexample_k5MinusEdge`, `not_forall_ncard_edgeSet_ge_fifteen_eighths`
- **Degree-partition vertex sets**:
  - `degThreeSet`, `degThreeSet_def`, `mem_degThreeSet_iff`
  - `degAtLeastFourSet`, `degAtLeastFourSet_def`, `mem_degAtLeastFourSet_iff`,
    `disjoint_degThreeSet_degAtLeastFourSet`, `degThreeSet_union_degAtLeastFourSet_eq_univ`
- **Adjacent degree-`3` analysis and $n = 4$ characterization**:
  - `ncard_inter_neighborSet_eq_two_of_adj_degThreeSet`,
    `exists_isVertexSep_inter_neighborSet_of_adj_degThreeSet`
  - `twoK4SharedEdge`, `twoK4SharedEdge_adj_def`, `twoK4SharedEdge_adj`,
    `instDecidableRelTwoK4SharedEdgeAdj`, `witness_adj_degThreeSet_sep_fin6`
  - `iso_completeGraph_fin4_of_natCard_eq_four`, `iso_completeGraph_fin4_of_adj_degThreeSet`,
    `isIndepSet_degThreeSet_of_five_le_natCard`
- **Twin degree-`3` reduction and $n = 5$ characterization**:
  - `five_le_natCard_of_eq_neighborSet_degThreeSet`,
    `isVertexConnected_three_induce_compl_singleton_of_eq_neighborSet`,
    `not_isAcyclic_neighborSet_induce_compl_singleton_of_eq_neighborSet`,
    `ncard_edgeSet_eq_induce_compl_singleton_add_three`,
    `iso_k5MinusEdge_of_natCard_eq_five_of_eq_neighborSet`,
    `witness_twin_degThreeSet_k5MinusEdge`

## Source correspondence

- Proof of `\label{thm:upper_bound}`, degree partition, independence of $V_3$, and twin
  degree-$3$ vertex deletion, in `main.tex`
  (lines 91–123 of `arXiv:2511.10717v1`).

## Formalization Notes

In `arXiv:2511.10717v1`, the edge lower bound $|E(G)| \ge \frac{15}{8} n$ in
`\label{thm:upper_bound}` (`main.tex`, lines 85–88) omits the hypothesis $n \ge 6$ (or exclusion of
two small graphs):

1. On $n = 4$ vertices, the complete graph $K_4$ (`⊤ : SimpleGraph (Fin 4)`) is
   $3$-vertex-connected and every open neighborhood induces $K_3$, yet
   $|E(K_4)| = 6 < \frac{15}{8} \cdot 4 = \frac{15}{2}$
   (`counterexample_completeGraph_fin4`,
   `not_forall_ncard_edgeSet_ge_fifteen_eighths`). When two degree-$3$ vertices $u, v$ are
   adjacent in $K_4$, $N(u) \cap N(v)$ has size $2$, while $K_4 - (N(u) \cap N(v)) \cong K_2$
   remains connected (`iso_completeGraph_fin4_of_adj_degThreeSet`).
2. On $n = 5$ vertices, $K_5 - e$ (`k5MinusEdge`) is $3$-vertex-connected and every open
   neighborhood contains a triangle, yet
   $|E(K_5 - e)| = 9 < \frac{15}{8} \cdot 5 = \frac{75}{8}$
   (`counterexample_k5MinusEdge`). Deleting one of the two degree-$3$ twins reduces $K_5 - e$ to
   the $n = 4$ exception $K_4$ (`iso_k5MinusEdge_of_natCard_eq_five_of_eq_neighborSet`).

See `README.md#formalization-notes` for full details.
-/

public section

namespace Papers.arxiv_2511_10717

open SimpleGraph

/-! ### 1. Small exceptional graphs $K_4$ and $K_5 - e$ -/

private lemma preconnected_induce_of_universal_vertex {V : Type*} {G : SimpleGraph V}
    {T : Set V} {c : V} (hc : c ∈ T) (hdom : ∀ x ∈ T, c ≠ x → G.Adj c x) :
    (G.induce T).Preconnected := by
  have hreach : ∀ x : T, (G.induce T).Reachable ⟨c, hc⟩ x := by
    intro x
    obtain rfl | hne := eq_or_ne (⟨c, hc⟩ : T) x
    · exact .rfl
    · exact Adj.reachable (hdom x.1 x.2 (Subtype.ext_iff.ne.mp hne))
  exact fun x y ↦ (hreach x).symm.trans (hreach y)

private lemma not_isAcyclic_of_triangle_verts {W : Type*} {H : SimpleGraph W}
    {a b c : W} (hab : H.Adj a b) (hbc : H.Adj b c) (hca : H.Adj c a) :
    ¬ H.IsAcyclic := by
  rw [not_isAcyclic_iff_exists_isCycle]
  refine ⟨a, .cons hab (.cons hbc (.cons hca .nil)), ?_⟩
  rw [Walk.cons_isCycle_iff]
  refine ⟨?_, ?_⟩
  · rw [Walk.isPath_def]
    simp [hbc.ne, hab.ne.symm, hca.ne]
  · simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
      Sym2.eq_iff]
    have h1 : a ≠ b := hab.ne
    have h2 : b ≠ c := hbc.ne
    have h3 : c ≠ a := hca.ne
    grind

private lemma not_isAcyclic_induce_of_triangle {V : Type*} {G : SimpleGraph V} {S : Set V}
    {a b c : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    ¬ (G.induce S).IsAcyclic :=
  not_isAcyclic_of_triangle_verts (H := G.induce S)
    (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) (c := ⟨c, hc⟩) hab hbc hca

/-- The `5`-vertex graph $K_5 - e$ obtained from the complete graph on `Fin 5` via
`SimpleGraph.deleteEdges` by deleting the single edge `s(0, 1)` (so `{2, 3, 4}` forms the central
triangle). -/
def k5MinusEdge : SimpleGraph (Fin 5) :=
  (⊤ : SimpleGraph (Fin 5)).deleteEdges {s(0, 1)}

/-- Adjacency characterization in `k5MinusEdge`. -/
@[simp]
theorem k5MinusEdge_adj {x y : Fin 5} :
    k5MinusEdge.Adj x y ↔ x ≠ y ∧ ¬ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)) := by
  simp only [k5MinusEdge, deleteEdges_adj, top_adj, Set.mem_singleton_iff, Sym2.eq_iff]

/-- Definitional expansion of adjacency in `k5MinusEdge`. -/
lemma k5MinusEdge_adj_def (x y : Fin 5) :
    k5MinusEdge.Adj x y = (x ≠ y ∧ ¬ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0))) :=
  propext k5MinusEdge_adj

/-- Adjacency in `k5MinusEdge` is decidable. -/
instance instDecidableRelK5MinusEdgeAdj : DecidableRel k5MinusEdge.Adj :=
  fun x y ↦ decidable_of_iff (x ≠ y ∧ ¬ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0))) k5MinusEdge_adj.symm

/-- The complete graph on `4` vertices (`⊤ : SimpleGraph (Fin 4)`) is `3`-vertex-connected. -/
theorem isVertexConnected_three_completeGraph_fin4 :
    (⊤ : SimpleGraph (Fin 4)).IsVertexConnected 3 := by
  rw [isVertexConnected_top_iff, ENat.card_eq_coe_fintype_card]
  decide

/-- Every open neighborhood in the complete graph on `4` vertices induces a non-acyclic subgraph. -/
theorem not_isAcyclic_neighborSet_completeGraph_fin4 (v : Fin 4) :
    ¬ ((⊤ : SimpleGraph (Fin 4)).induce ((⊤ : SimpleGraph (Fin 4)).neighborSet v)).IsAcyclic := by
  fin_cases v
  · exact not_isAcyclic_induce_of_triangle (a := 1) (b := 2) (c := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact not_isAcyclic_induce_of_triangle (a := 0) (b := 2) (c := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact not_isAcyclic_induce_of_triangle (a := 0) (b := 1) (c := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact not_isAcyclic_induce_of_triangle (a := 0) (b := 1) (c := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Every open neighborhood in the complete graph on `4` vertices contains a simple cycle. -/
theorem exists_isCycle_neighborSet_completeGraph_fin4 (v : Fin 4) :
    ∃ (u : (⊤ : SimpleGraph (Fin 4)).neighborSet v)
      (c : ((⊤ : SimpleGraph (Fin 4)).induce
        ((⊤ : SimpleGraph (Fin 4)).neighborSet v)).Walk u u), c.IsCycle :=
  not_isAcyclic_iff_exists_isCycle.mp (not_isAcyclic_neighborSet_completeGraph_fin4 v)

/-- The complete graph on `4` vertices has `6` edges. -/
theorem ncard_edgeSet_completeGraph_fin4 :
    (⊤ : SimpleGraph (Fin 4)).edgeSet.ncard = 6 := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset]
  decide

/-- The complete graph $K_4$ on `Fin 4` is `3`-vertex-connected and every open neighborhood
contains a cycle, while $|E(K_4)| = 6 < \frac{15}{8} |V(K_4)|$. -/
theorem counterexample_completeGraph_fin4 :
    (⊤ : SimpleGraph (Fin 4)).IsVertexConnected 3 ∧
      (∀ v : Fin 4, ∃ (u : (⊤ : SimpleGraph (Fin 4)).neighborSet v)
        (c : ((⊤ : SimpleGraph (Fin 4)).induce
          ((⊤ : SimpleGraph (Fin 4)).neighborSet v)).Walk u u), c.IsCycle) ∧
      (((⊤ : SimpleGraph (Fin 4)).edgeSet.ncard : ℚ) <
        (15 / 8 : ℚ) * (Nat.card (Fin 4) : ℚ)) := by
  refine ⟨isVertexConnected_three_completeGraph_fin4,
    exists_isCycle_neighborSet_completeGraph_fin4, ?_⟩
  rw [ncard_edgeSet_completeGraph_fin4, Nat.card_fin]
  norm_num

/-- The `5`-vertex graph `k5MinusEdge` ($K_5 - e$) is `3`-vertex-connected. -/
theorem isVertexConnected_three_k5MinusEdge : k5MinusEdge.IsVertexConnected 3 := by
  refine isVertexConnected_iff.mpr ⟨?_, fun s hs ↦ ?_⟩
  · rw [ENat.card_eq_coe_fintype_card]
    decide
  · have hex : ∃ c ∈ ({(2 : Fin 5), 3, 4} : Set (Fin 5)), c ∈ sᶜ := by
      by_contra! hsub
      have hsub' : ({(2 : Fin 5), 3, 4} : Set (Fin 5)) ⊆ s :=
        fun c hc ↦ Set.notMem_compl_iff.mp (hsub c hc)
      have h3 : (3 : ℕ∞) ≤ ({(2 : Fin 5), 3, 4} : Set (Fin 5)).encard := by
        rw [(Set.toFinite _).encard_eq_coe]
        have hnc : ({(2 : Fin 5), 3, 4} : Set (Fin 5)).ncard = 3 := by
          rw [Set.ncard_insert_of_notMem (by decide), Set.ncard_pair (by decide)]
        exact_mod_cast hnc.ge
      exact (h3.trans (Set.encard_le_encard hsub')).not_gt hs
    obtain ⟨c, hc_mem, hcs⟩ := hex
    refine preconnected_induce_of_universal_vertex hcs fun x _ hne ↦ ?_
    rcases hc_mem with rfl | rfl | rfl <;> fin_cases x <;> simp_all

/-- Every open neighborhood in `k5MinusEdge` ($K_5 - e$) induces a non-acyclic subgraph. -/
theorem not_isAcyclic_neighborSet_k5MinusEdge (v : Fin 5) :
    ¬ (k5MinusEdge.induce (k5MinusEdge.neighborSet v)).IsAcyclic := by
  fin_cases v
  · exact not_isAcyclic_induce_of_triangle (a := 2) (b := 3) (c := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact not_isAcyclic_induce_of_triangle (a := 2) (b := 3) (c := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact not_isAcyclic_induce_of_triangle (a := 0) (b := 3) (c := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact not_isAcyclic_induce_of_triangle (a := 0) (b := 2) (c := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact not_isAcyclic_induce_of_triangle (a := 0) (b := 2) (c := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Every open neighborhood in `k5MinusEdge` ($K_5 - e$) contains a simple cycle. -/
theorem exists_isCycle_neighborSet_k5MinusEdge (v : Fin 5) :
    ∃ (u : k5MinusEdge.neighborSet v)
      (c : (k5MinusEdge.induce (k5MinusEdge.neighborSet v)).Walk u u), c.IsCycle :=
  not_isAcyclic_iff_exists_isCycle.mp (not_isAcyclic_neighborSet_k5MinusEdge v)

/-- The `5`-vertex graph `k5MinusEdge` ($K_5 - e$) has `9` edges. -/
theorem ncard_edgeSet_k5MinusEdge : k5MinusEdge.edgeSet.ncard = 9 := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset]
  decide

/-- The `5`-vertex graph $K_5 - e$ (`k5MinusEdge`) is `3`-vertex-connected and every open
neighborhood contains a cycle, while $|E(K_5 - e)| = 9 < \frac{15}{8} |V(K_5 - e)|$. -/
theorem counterexample_k5MinusEdge :
    k5MinusEdge.IsVertexConnected 3 ∧
      (∀ v : Fin 5, ∃ (u : k5MinusEdge.neighborSet v)
        (c : (k5MinusEdge.induce (k5MinusEdge.neighborSet v)).Walk u u), c.IsCycle) ∧
      ((k5MinusEdge.edgeSet.ncard : ℚ) < (15 / 8 : ℚ) * (Nat.card (Fin 5) : ℚ)) := by
  refine ⟨isVertexConnected_three_k5MinusEdge, exists_isCycle_neighborSet_k5MinusEdge, ?_⟩
  rw [ncard_edgeSet_k5MinusEdge, Nat.card_fin]
  norm_num

/-- The unquantified lower bound $|E(G)| \ge \frac{15}{8} |V(G)|$ fails for finite
`3`-vertex-connected graphs with cyclic open neighborhoods (refuted by $K_4$ on `Fin 4`). -/
theorem not_forall_ncard_edgeSet_ge_fifteen_eighths :
    ¬ (∀ {V : Type} [Finite V] (G : SimpleGraph V),
      G.IsVertexConnected 3 →
      (∀ v : V, ∃ (u : G.neighborSet v)
        (c : (G.induce (G.neighborSet v)).Walk u u), c.IsCycle) →
      (15 / 8 : ℚ) * (Nat.card V : ℚ) ≤ (G.edgeSet.ncard : ℚ)) := by
  intro h
  obtain ⟨hconn, hcyc, hlt⟩ := counterexample_completeGraph_fin4
  exact not_le_of_gt hlt (h (⊤ : SimpleGraph (Fin 4)) hconn hcyc)

/-! ### 2. Degree-partition vertex sets -/

/-- The subset $V_3 \subseteq V$ of vertices of `G` whose open neighborhood has cardinality `3`. -/
def degThreeSet {V : Type*} (G : SimpleGraph V) : Set V :=
  {v : V | (G.neighborSet v).ncard = 3}

/-- Definitional expansion of `degThreeSet`. -/
lemma degThreeSet_def {V : Type*} (G : SimpleGraph V) :
    degThreeSet G = {v : V | (G.neighborSet v).ncard = 3} := by rfl

/-- Membership characterization for `degThreeSet`. -/
@[simp]
theorem mem_degThreeSet_iff {V : Type*} {G : SimpleGraph V} {v : V} :
    v ∈ degThreeSet G ↔ (G.neighborSet v).ncard = 3 :=
  Iff.rfl

/-- The subset $V_{\ge 4} \subseteq V$ of vertices of `G` whose open neighborhood has cardinality
at least `4`. -/
def degAtLeastFourSet {V : Type*} (G : SimpleGraph V) : Set V :=
  {v : V | 4 ≤ (G.neighborSet v).ncard}

/-- Definitional expansion of `degAtLeastFourSet`. -/
lemma degAtLeastFourSet_def {V : Type*} (G : SimpleGraph V) :
    degAtLeastFourSet G = {v : V | 4 ≤ (G.neighborSet v).ncard} := by rfl

/-- Membership characterization for `degAtLeastFourSet`. -/
@[simp]
theorem mem_degAtLeastFourSet_iff {V : Type*} {G : SimpleGraph V} {v : V} :
    v ∈ degAtLeastFourSet G ↔ 4 ≤ (G.neighborSet v).ncard :=
  Iff.rfl

/-- The vertex subsets `degThreeSet G` and `degAtLeastFourSet G` are disjoint. -/
theorem disjoint_degThreeSet_degAtLeastFourSet {V : Type*} (G : SimpleGraph V) :
    Disjoint (degThreeSet G) (degAtLeastFourSet G) := by
  refine Set.disjoint_left.mpr fun v hv3 hv4 ↦ ?_
  rw [mem_degThreeSet_iff] at hv3
  rw [mem_degAtLeastFourSet_iff] at hv4
  omega

/-- In a `3`-vertex-connected finite simple graph, `degThreeSet G` and `degAtLeastFourSet G`
exhaust all vertices. -/
theorem degThreeSet_union_degAtLeastFourSet_eq_univ {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.IsVertexConnected 3) :
    degThreeSet G ∪ degAtLeastFourSet G = Set.univ := by
  ext v
  simp only [Set.mem_union, mem_degThreeSet_iff, mem_degAtLeastFourSet_iff, Set.mem_univ,
    iff_true]
  have h3 := three_le_ncard_neighborSet_of_isVertexConnected_three hconn v
  omega

/-! ### 3. Adjacent degree-`3` vertices, size-`2` separators, and $K_4$ characterization -/

private lemma neighborSet_eq_insert_inter_of_adj_degThreeSet {V : Type*} [Finite V]
    {G : SimpleGraph V} {u v : V}
    (hcyc : ∀ w : V, ¬ (G.induce (G.neighborSet w)).IsAcyclic)
    (hu : u ∈ degThreeSet G) (hv : v ∈ degThreeSet G) (huv : G.Adj u v) :
    (G.neighborSet u ∩ G.neighborSet v).ncard = 2 ∧
      G.neighborSet u = insert v (G.neighborSet u ∩ G.neighborSet v) ∧
      G.neighborSet v = insert u (G.neighborSet u ∩ G.neighborSet v) := by
  have hu_card : (G.neighborSet u).ncard = 3 := mem_degThreeSet_iff.mp hu
  have hv_card : (G.neighborSet v).ncard = 3 := mem_degThreeSet_iff.mp hv
  have hclq_u : G.IsClique (G.neighborSet u) :=
    isClique_neighborSet_of_ncard_eq_three hu_card (hcyc u)
  have hvNu : v ∈ G.neighborSet u := huv
  have hinter_eq : G.neighborSet u ∩ G.neighborSet v = G.neighborSet u \ {v} := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hzu, hzv⟩ ↦ ⟨hzu, fun h ↦ G.loopless.irrefl v (h ▸ hzv)⟩,
      fun ⟨hzu, hzv⟩ ↦ ⟨hzu, hclq_u hvNu hzu (Ne.symm hzv)⟩⟩
  let S : Set V := G.neighborSet u ∩ G.neighborSet v
  have hNu : G.neighborSet u = insert v S := by
    rw [show S = G.neighborSet u \ {v} from hinter_eq]
    ext z
    by_cases hzv : z = v <;> simp [hzv, hvNu]
  have hv_not_S : v ∉ S := fun hvS ↦ G.loopless.irrefl v hvS.2
  have hS_ncard : S.ncard = 2 := by
    have h1 : (insert v S).ncard = S.ncard + 1 := Set.ncard_insert_of_notMem hv_not_S
    rw [← hNu] at h1
    omega
  have hu_not_S : u ∉ S := fun huS ↦ G.loopless.irrefl u huS.1
  have hins_sub_Nv : insert u S ⊆ G.neighborSet v :=
    Set.insert_subset huv.symm Set.inter_subset_right
  have hins_ncard : (insert u S).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem hu_not_S, hS_ncard]
  have hNv : G.neighborSet v = insert u S :=
    (Set.eq_of_subset_of_ncard_le hins_sub_Nv (by omega)).symm
  exact ⟨hS_ncard, hNu, hNv⟩

private lemma walk_induce_compl_mem_pair {V : Type*} {G : SimpleGraph V} {u v : V} {S : Set V}
    (hNu : G.neighborSet u = insert v S) (hNv : G.neighborSet v = insert u S) :
    ∀ {x y : ↑(Sᶜ : Set V)}, (G.induce Sᶜ).Walk x y →
      x.1 ∈ ({u, v} : Set V) → y.1 ∈ ({u, v} : Set V)
  | _, _, .nil, hx => hx
  | x, _, .cons (v := z) hadj q, hx => by
    have hadjG : G.Adj x.1 z.1 := hadj
    have hz : z.1 ∈ ({u, v} : Set V) := by
      rcases hx with rfl | rfl
      · have hmem : z.1 ∈ insert v S := hNu ▸ hadjG
        rcases Set.mem_insert_iff.mp hmem with rfl | hzS
        · exact .inr rfl
        · exact (z.2 hzS).elim
      · have hmem : z.1 ∈ insert u S := hNv ▸ hadjG
        rcases Set.mem_insert_iff.mp hmem with rfl | hzS
        · exact .inl rfl
        · exact (z.2 hzS).elim
    exact walk_induce_compl_mem_pair hNu hNv q hz

/-- In a finite graph whose open neighborhoods are non-acyclic, if two degree-`3` vertices `u` and
`v` are adjacent, then their shared neighborhood `G.neighborSet u ∩ G.neighborSet v` has
cardinality `2`. -/
theorem ncard_inter_neighborSet_eq_two_of_adj_degThreeSet {V : Type*} [Finite V]
    {G : SimpleGraph V} {u v : V}
    (hcyc : ∀ w : V, ¬ (G.induce (G.neighborSet w)).IsAcyclic)
    (hu : u ∈ degThreeSet G) (hv : v ∈ degThreeSet G) (huv : G.Adj u v) :
    (G.neighborSet u ∩ G.neighborSet v).ncard = 2 :=
  (neighborSet_eq_insert_inter_of_adj_degThreeSet hcyc hu hv huv).1

/-- In a finite graph on at least `5` vertices whose open neighborhoods are non-acyclic, if two
degree-`3` vertices `u` and `v` are adjacent, then `G.neighborSet u ∩ G.neighborSet v` is a
vertex separator of cardinality `2`. -/
theorem exists_isVertexSep_inter_neighborSet_of_adj_degThreeSet {V : Type*} [Finite V]
    {G : SimpleGraph V} {u v : V}
    (hcyc : ∀ w : V, ¬ (G.induce (G.neighborSet w)).IsAcyclic)
    (hcard : 5 ≤ Nat.card V)
    (hu : u ∈ degThreeSet G) (hv : v ∈ degThreeSet G) (huv : G.Adj u v) :
    (G.neighborSet u ∩ G.neighborSet v).ncard = 2 ∧
      ∃ w : V, G.IsVertexSep u w (G.neighborSet u ∩ G.neighborSet v) := by
  obtain ⟨hS_ncard, hNu, hNv⟩ := neighborSet_eq_insert_inter_of_adj_degThreeSet hcyc hu hv huv
  let S : Set V := G.neighborSet u ∩ G.neighborSet v
  have hu_not_S : u ∉ S := fun huS ↦ G.loopless.irrefl u huS.1
  have hdisj : Disjoint ({u, v} : Set V) S := by
    refine Set.disjoint_left.mpr fun x hx hxS ↦ ?_
    rcases hx with rfl | rfl
    · exact hu_not_S hxS
    · exact G.loopless.irrefl x hxS.2
  have hunion_card : (({u, v} : Set V) ∪ S).ncard = 4 := by
    rw [Set.ncard_union_eq hdisj, Set.ncard_pair huv.ne, hS_ncard]
  have hne_univ : ({u, v} : Set V) ∪ S ≠ Set.univ := fun heq ↦ by
    rw [heq, Set.ncard_univ] at hunion_card
    omega
  obtain ⟨w, hw⟩ := (Set.ne_univ_iff_exists_notMem _).mp hne_univ
  simp only [Set.mem_union, not_or] at hw
  refine ⟨hS_ncard, w, ?_⟩
  rw [isVertexSep_iff_not_reachable_induce_compl]
  refine ⟨hu_not_S, hw.2, fun ⟨p⟩ ↦ ?_⟩
  exact hw.1 (walk_induce_compl_mem_pair hNu hNv p (.inl rfl))

/-- The `6`-vertex graph consisting of two copies of $K_4$ on `{0, 1, 2, 3}` and `{2, 3, 4, 5}`
sharing the single edge `{2, 3}`: vertices `0, 1` and `4, 5` have degree `3`, every open
neighborhood contains a triangle, and `{2, 3} = N(0) ∩ N(1)` is a size-`2` separator. -/
def twoK4SharedEdge : SimpleGraph (Fin 6) where
  Adj x y := x ≠ y ∧ ((x.val < 4 ∧ y.val < 4) ∨ (2 ≤ x.val ∧ 2 ≤ y.val))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by omega⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Simp characterization of adjacency in `twoK4SharedEdge`. -/
@[simp]
theorem twoK4SharedEdge_adj {x y : Fin 6} :
    twoK4SharedEdge.Adj x y ↔ x ≠ y ∧ ((x.val < 4 ∧ y.val < 4) ∨ (2 ≤ x.val ∧ 2 ≤ y.val)) :=
  Iff.rfl

/-- Definitional expansion of adjacency in `twoK4SharedEdge`. -/
lemma twoK4SharedEdge_adj_def (x y : Fin 6) :
    twoK4SharedEdge.Adj x y = (x ≠ y ∧ ((x.val < 4 ∧ y.val < 4) ∨ (2 ≤ x.val ∧ 2 ≤ y.val))) :=
  propext twoK4SharedEdge_adj

/-- Adjacency in `twoK4SharedEdge` is decidable. -/
instance instDecidableRelTwoK4SharedEdgeAdj : DecidableRel twoK4SharedEdge.Adj := fun x y ↦
  decidable_of_iff
    (x ≠ y ∧ ((x.val < 4 ∧ y.val < 4) ∨ (2 ≤ x.val ∧ 2 ≤ y.val)))
    twoK4SharedEdge_adj.symm

/-- Non-vacuity witness on `twoK4SharedEdge : SimpleGraph (Fin 6)` satisfying all hypotheses of
`ncard_inter_neighborSet_eq_two_of_adj_degThreeSet` and
`exists_isVertexSep_inter_neighborSet_of_adj_degThreeSet`: every open neighborhood contains a
triangle, `5 ≤ Nat.card (Fin 6)`, and `0, 1 ∈ degThreeSet twoK4SharedEdge` are adjacent. -/
theorem witness_adj_degThreeSet_sep_fin6 :
    (∀ w : Fin 6,
      ¬ (twoK4SharedEdge.induce (twoK4SharedEdge.neighborSet w)).IsAcyclic) ∧
    5 ≤ Nat.card (Fin 6) ∧
    (0 : Fin 6) ∈ degThreeSet twoK4SharedEdge ∧
    (1 : Fin 6) ∈ degThreeSet twoK4SharedEdge ∧
    twoK4SharedEdge.Adj 0 1 := by
  refine ⟨fun w ↦ ?_, by simp, ?_, ?_, by decide⟩
  · fin_cases w
    · exact not_isAcyclic_induce_of_triangle (a := 1) (b := 2) (c := 3)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact not_isAcyclic_induce_of_triangle (a := 0) (b := 2) (c := 3)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact not_isAcyclic_induce_of_triangle (a := 0) (b := 1) (c := 3)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact not_isAcyclic_induce_of_triangle (a := 0) (b := 1) (c := 2)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact not_isAcyclic_induce_of_triangle (a := 2) (b := 3) (c := 5)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact not_isAcyclic_induce_of_triangle (a := 2) (b := 3) (c := 4)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [mem_degThreeSet_iff, ← Set.fintypeCard_eq_ncard, card_neighborSet_eq_degree]
    decide
  · rw [mem_degThreeSet_iff, ← Set.fintypeCard_eq_ncard, card_neighborSet_eq_degree]
    decide

/-- Any `3`-vertex-connected simple graph on `4` vertices is isomorphic to the complete graph
`⊤ : SimpleGraph (Fin 4)`. -/
theorem iso_completeGraph_fin4_of_natCard_eq_four {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.IsVertexConnected 3) (hcard : Nat.card V = 4) :
    Nonempty (G ≃g (⊤ : SimpleGraph (Fin 4))) := by
  have htop : G = ⊤ := by
    ext x y
    simp only [top_adj]
    refine ⟨Adj.ne, fun hxy ↦ ?_⟩
    have hsub : G.neighborSet x ⊆ ({x}ᶜ : Set V) :=
      fun z hz hzx ↦ G.loopless.irrefl x (hzx ▸ hz)
    have huniv : insert x ({x}ᶜ : Set V) = Set.univ := by
      ext z
      by_cases hzx : z = x <;> simp [hzx]
    have hcompl_card : ({x}ᶜ : Set V).ncard = 3 := by
      have h1 : (insert x ({x}ᶜ : Set V)).ncard = ({x}ᶜ : Set V).ncard + 1 :=
        Set.ncard_insert_of_notMem (by simp)
      rw [huniv, Set.ncard_univ, hcard] at h1
      omega
    have h3 : 3 ≤ (G.neighborSet x).ncard :=
      three_le_ncard_neighborSet_of_isVertexConnected_three hconn x
    have heq : G.neighborSet x = ({x}ᶜ : Set V) :=
      Set.eq_of_subset_of_ncard_le hsub (by omega)
    have hy : y ∈ ({x}ᶜ : Set V) := Set.mem_compl_singleton_iff.mpr hxy.symm
    rwa [← heq, mem_neighborSet] at hy
  cases nonempty_fintype V
  rw [Nat.card_eq_fintype_card] at hcard
  let e : V ≃ Fin 4 := Fintype.equivFinOfCardEq hcard
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro a b
  rw [htop]
  simp [e.injective.eq_iff]

/-- In a finite `3`-vertex-connected graph `G` whose open neighborhoods are all non-acyclic, if two
degree-`3` vertices `u` and `v` are adjacent, then `G` has `4` vertices and is isomorphic to
`⊤ : SimpleGraph (Fin 4)`. -/
theorem iso_completeGraph_fin4_of_adj_degThreeSet {V : Type*} [Finite V] {G : SimpleGraph V}
    {u v : V} (hconn : G.IsVertexConnected 3)
    (hcyc : ∀ w : V, ¬ (G.induce (G.neighborSet w)).IsAcyclic)
    (hu : u ∈ degThreeSet G) (hv : v ∈ degThreeSet G) (huv : G.Adj u v) :
    Nat.card V = 4 ∧ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 4))) := by
  have h4_le : 4 ≤ Nat.card V := hconn.add_one_le_natCard
  have hnot5 : ¬ (5 ≤ Nat.card V) := by
    intro h5
    obtain ⟨hS_ncard, w, hsep⟩ :=
      exists_isVertexSep_inter_neighborSet_of_adj_degThreeSet hcyc h5 hu hv huv
    let S : Set V := G.neighborSet u ∩ G.neighborSet v
    have hS_encard : S.encard < 3 := by
      rw [← (Set.toFinite S).cast_ncard_eq, hS_ncard]
      decide
    have hpre : (G.induce Sᶜ).Preconnected := (isVertexConnected_iff.mp hconn).2 hS_encard
    obtain ⟨huS, hwS, hnreach⟩ := isVertexSep_iff_not_reachable_induce_compl.mp hsep
    exact hnreach (hpre ⟨u, huS⟩ ⟨w, hwS⟩)
  have hcard4 : Nat.card V = 4 := by omega
  exact ⟨hcard4, iso_completeGraph_fin4_of_natCard_eq_four hconn hcard4⟩

/-- In any finite `3`-vertex-connected simple graph on at least `5` vertices whose open
neighborhoods are all non-acyclic, `degThreeSet G` is an independent set. -/
theorem isIndepSet_degThreeSet_of_five_le_natCard {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.IsVertexConnected 3)
    (hcyc : ∀ w : V, ¬ (G.induce (G.neighborSet w)).IsAcyclic)
    (hcard : 5 ≤ Nat.card V) :
    G.IsIndepSet (degThreeSet G) := by
  rw [isIndepSet_iff]
  intro u hu v hv _ hadj
  have h4 := (iso_completeGraph_fin4_of_adj_degThreeSet hconn hcyc hu hv hadj).1
  omega

/-! ### 4. Twin degree-`3` vertices and $K_5 - e$ characterization -/

/-- If two distinct vertices `u ≠ v` share the same open neighborhood and `u` has degree `3`, then
`V` has at least `5` vertices. -/
theorem five_le_natCard_of_eq_neighborSet_degThreeSet {V : Type*} [Finite V] {G : SimpleGraph V}
    {u v : V} (hu : u ∈ degThreeSet G) (huv : u ≠ v) (hN : G.neighborSet u = G.neighborSet v) :
    5 ≤ Nat.card V := by
  have hu_not : u ∉ G.neighborSet u := by simp
  have hv_not : v ∉ G.neighborSet u := by simp [hN]
  have hdisj : Disjoint ({u, v} : Set V) (G.neighborSet u) := by
    refine Set.disjoint_left.mpr fun x hx hxN ↦ ?_
    rcases hx with rfl | rfl
    · exact hu_not hxN
    · exact hv_not hxN
  have hncard : (({u, v} : Set V) ∪ G.neighborSet u).ncard = 5 := by
    rw [Set.ncard_union_eq hdisj, Set.ncard_pair huv, mem_degThreeSet_iff.mp hu]
  have hle : (({u, v} : Set V) ∪ G.neighborSet u).ncard ≤ (Set.univ : Set V).ncard :=
    Set.ncard_le_ncard (Set.subset_univ _)
  rw [Set.ncard_univ] at hle
  omega

/-- If two distinct vertices `u ≠ v` share the same `3`-element non-acyclic neighborhood in a
`3`-vertex-connected finite graph `G`, then `G - u` (`G.induce {u}ᶜ`) remains
`3`-vertex-connected. -/
theorem isVertexConnected_three_induce_compl_singleton_of_eq_neighborSet {V : Type*} [Finite V]
    {G : SimpleGraph V} {u v : V} (hconn : G.IsVertexConnected 3)
    (hcyc : ∀ w : V, ¬ (G.induce (G.neighborSet w)).IsAcyclic)
    (hu : u ∈ degThreeSet G) (huv : u ≠ v) (hN : G.neighborSet u = G.neighborSet v) :
    (G.induce ({u}ᶜ : Set V)).IsVertexConnected 3 := by
  have h5 : 5 ≤ Nat.card V := five_le_natCard_of_eq_neighborSet_degThreeSet hu huv hN
  have hcard : (3 : ℕ∞) + 2 ≤ ENat.card V := by
    rw [ENat.card_eq_coe_natCard]
    exact_mod_cast h5
  have hclq : G.IsClique (G.neighborSet u) :=
    isClique_neighborSet_of_ncard_eq_three (mem_degThreeSet_iff.mp hu) (hcyc u)
  exact isVertexConnected_induce_compl_singleton_of_isClique_neighborSet hconn hcard hclq

/-- If two distinct vertices `u ≠ v` share the same `3`-element neighborhood in a finite graph `G`
whose open neighborhoods are all non-acyclic, then every open neighborhood in `G - u`
(`G.induce {u}ᶜ`) remains non-acyclic. -/
theorem not_isAcyclic_neighborSet_induce_compl_singleton_of_eq_neighborSet {V : Type*} [Finite V]
    {G : SimpleGraph V} {u v : V} (hcyc : ∀ w : V, ¬ (G.induce (G.neighborSet w)).IsAcyclic)
    (hu : u ∈ degThreeSet G) (huv : u ≠ v) (hN : G.neighborSet u = G.neighborSet v) :
    ∀ w : ↑({u}ᶜ : Set V),
      ¬ ((G.induce ({u}ᶜ : Set V)).induce
        ((G.induce ({u}ᶜ : Set V)).neighborSet w)).IsAcyclic := by
  intro w
  let G' := G.induce ({u}ᶜ : Set V)
  by_cases hadj : G.Adj u w.1
  · have hu3 : (G.neighborSet u).ncard = 3 := mem_degThreeSet_iff.mp hu
    have hclq : G.IsClique (G.neighborSet u) :=
      isClique_neighborSet_of_ncard_eq_three hu3 (hcyc u)
    have hwNu : w.1 ∈ G.neighborSet u := hadj
    have hdiff_ncard : (G.neighborSet u \ {w.1}).ncard = 2 := by
      have h1 := Set.ncard_sdiff_singleton_add_one hwNu
      omega
    obtain ⟨y, z, hyz, hyz_eq⟩ := Set.ncard_eq_two.mp hdiff_ncard
    have hy_mem : y ∈ G.neighborSet u \ {w.1} := hyz_eq ▸ Set.mem_insert y {z}
    have hz_mem : z ∈ G.neighborSet u \ {w.1} :=
      hyz_eq ▸ Set.mem_insert_of_mem y (Set.mem_singleton z)
    have hv_u : v ∈ ({u}ᶜ : Set V) := Set.mem_compl_singleton_iff.mpr huv.symm
    have hy_u : y ∈ ({u}ᶜ : Set V) :=
      Set.mem_compl_singleton_iff.mpr (G.adj_symm hy_mem.1).ne
    have hz_u : z ∈ ({u}ᶜ : Set V) :=
      Set.mem_compl_singleton_iff.mpr (G.adj_symm hz_mem.1).ne
    have hw_v : (⟨v, hv_u⟩ : ↑({u}ᶜ : Set V)) ∈ G'.neighborSet w := by
      have hwNv : w.1 ∈ G.neighborSet v := hN ▸ hwNu
      exact hwNv.symm
    have hw_y : (⟨y, hy_u⟩ : ↑({u}ᶜ : Set V)) ∈ G'.neighborSet w :=
      hclq hwNu hy_mem.1 (Ne.symm hy_mem.2)
    have hw_z : (⟨z, hz_u⟩ : ↑({u}ᶜ : Set V)) ∈ G'.neighborSet w :=
      hclq hwNu hz_mem.1 (Ne.symm hz_mem.2)
    have hvy : G.Adj v y := by
      have hyNv : y ∈ G.neighborSet v := hN ▸ hy_mem.1
      rwa [mem_neighborSet] at hyNv
    have hvz : G.Adj v z := by
      have hzNv : z ∈ G.neighborSet v := hN ▸ hz_mem.1
      rwa [mem_neighborSet] at hzNv
    have hyz_adj : G.Adj y z := hclq hy_mem.1 hz_mem.1 hyz
    exact not_isAcyclic_of_triangle_verts
      (H := G'.induce (G'.neighborSet w))
      (a := ⟨⟨v, hv_u⟩, hw_v⟩) (b := ⟨⟨y, hy_u⟩, hw_y⟩) (c := ⟨⟨z, hz_u⟩, hw_z⟩)
      hvy hyz_adj hvz.symm
  · intro hacyc
    let emb : G.induce (G.neighborSet w.1) ↪g G'.induce (G'.neighborSet w) :=
      { toFun := fun x ↦
          ⟨⟨x.1, Set.mem_compl_singleton_iff.mpr fun hxu ↦ by
            have hwx : G.Adj w.1 x.1 := x.2
            rw [hxu] at hwx
            exact hadj hwx.symm⟩, x.2⟩
        inj' := fun x y hxy ↦ Subtype.ext (congrArg (fun q ↦ q.1.1) hxy)
        map_rel_iff' := Iff.rfl }
    exact hcyc w.1 (hacyc.embedding emb)

/-- Deleting a degree-`3` vertex `u` from a finite simple graph decreases the number of edges by
`3`. -/
theorem ncard_edgeSet_eq_induce_compl_singleton_add_three {V : Type*} [Finite V]
    {G : SimpleGraph V} {u : V} (hu : u ∈ degThreeSet G) :
    G.edgeSet.ncard = (G.induce ({u}ᶜ : Set V)).edgeSet.ncard + 3 := by
  let E₁ : Set (Sym2 V) :=
    Sym2.map (Subtype.val : ({u}ᶜ : Set V) → V) '' (G.induce ({u}ᶜ : Set V)).edgeSet
  let E₂ : Set (Sym2 V) := (fun w : V ↦ s(u, w)) '' G.neighborSet u
  have hunion : G.edgeSet = E₁ ∪ E₂ := by
    ext e
    induction e with | h a b =>
    simp only [mem_edgeSet, Set.mem_union, E₁, E₂, Set.mem_image]
    constructor
    · intro hab
      by_cases hau : a = u
      · subst hau
        exact .inr ⟨b, hab, rfl⟩
      · by_cases hbu : b = u
        · subst hbu
          exact .inr ⟨a, hab.symm, Sym2.eq_swap⟩
        · have ha' : a ∈ ({u}ᶜ : Set V) := Set.mem_compl_singleton_iff.mpr hau
          have hb' : b ∈ ({u}ᶜ : Set V) := Set.mem_compl_singleton_iff.mpr hbu
          exact .inl ⟨s(⟨a, ha'⟩, ⟨b, hb'⟩), hab, rfl⟩
    · rintro (⟨e', he', heq⟩ | ⟨w, hw, heq⟩)
      · induction e' with | h x y =>
        have hxy : G.Adj x.1 y.1 := he'
        have hs : s(x.1, y.1) ∈ G.edgeSet := hxy
        have heq' : s(x.1, y.1) = s(a, b) := heq
        rw [← mem_edgeSet, ← heq']
        exact hs
      · have huw : s(u, w) ∈ G.edgeSet := hw
        rw [← mem_edgeSet, ← heq]
        exact huw
  have hdisj : Disjoint E₁ E₂ := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨e', _, rfl⟩ ⟨w, _, heq⟩
    induction e' with | h x y =>
    have heq' : s(u, w) = s(x.1, y.1) := heq
    have hu_mem : u ∈ (s(x.1, y.1) : Sym2 V) := by
      rw [← heq']
      exact Sym2.mem_mk_left u w
    rcases Sym2.mem_iff.mp hu_mem with hux | huy
    · exact Set.mem_compl_singleton_iff.mp x.2 hux.symm
    · exact Set.mem_compl_singleton_iff.mp y.2 huy.symm
  have hinj₁ : Function.Injective (Sym2.map (Subtype.val : ({u}ᶜ : Set V) → V)) :=
    Sym2.map.injective Subtype.val_injective
  have hinj₂ : Function.Injective (fun w : V ↦ s(u, w)) := by
    intro w₁ w₂ heq
    rcases Sym2.eq_iff.mp heq with ⟨-, hw⟩ | ⟨huw₂, hw₁u⟩
    · exact hw
    · exact hw₁u.trans huw₂
  rw [hunion, Set.ncard_union_eq hdisj, Set.ncard_image_of_injective _ hinj₁,
    Set.ncard_image_of_injective _ hinj₂, mem_degThreeSet_iff.mp hu]

/-- On `5` vertices, if all open neighborhoods of `G` are non-acyclic and two distinct vertices
`u ≠ v` with `u ∈ degThreeSet G` satisfy `G.neighborSet u = G.neighborSet v`, then `G` is
isomorphic to `k5MinusEdge` ($K_5 - e$). -/
theorem iso_k5MinusEdge_of_natCard_eq_five_of_eq_neighborSet {V : Type*} [Finite V]
    {G : SimpleGraph V} {u v : V} (hcyc : ∀ w : V, ¬ (G.induce (G.neighborSet w)).IsAcyclic)
    (hcard : Nat.card V = 5) (hu : u ∈ degThreeSet G) (huv : u ≠ v)
    (hN : G.neighborSet u = G.neighborSet v) :
    Nonempty (G ≃g k5MinusEdge) := by
  have hu3 : (G.neighborSet u).ncard = 3 := mem_degThreeSet_iff.mp hu
  have hclq : G.IsClique (G.neighborSet u) :=
    isClique_neighborSet_of_ncard_eq_three hu3 (hcyc u)
  have hu_not : u ∉ G.neighborSet u := by simp
  have hv_not : v ∉ G.neighborSet u := by simp [hN]
  have hdisj : Disjoint ({u, v} : Set V) (G.neighborSet u) := by
    refine Set.disjoint_left.mpr fun x hx hxN ↦ ?_
    rcases hx with rfl | rfl
    · exact hu_not hxN
    · exact hv_not hxN
  cases nonempty_fintype V
  cases nonempty_fintype (G.neighborSet u)
  have hN_card : Fintype.card (G.neighborSet u) = 3 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hu3]
  let eN : Fin 3 ≃ G.neighborSet u := (Fintype.equivFinOfCardEq hN_card).symm
  let φ : Fin 5 → V
    | 0 => u
    | 1 => v
    | 2 => (eN 0).1
    | 3 => (eN 1).1
    | 4 => (eN 2).1
  have hu_ne_N : ∀ k : Fin 3, u ≠ (eN k).1 := fun k h ↦ by
    have hx : (eN k).1 ∈ G.neighborSet u := (eN k).2
    rw [← h] at hx
    exact hu_not hx
  have hv_ne_N : ∀ k : Fin 3, v ≠ (eN k).1 := fun k h ↦ by
    have hx : (eN k).1 ∈ G.neighborSet u := (eN k).2
    rw [← h] at hx
    exact hv_not hx
  have hN_ne : ∀ k l : Fin 3, k ≠ l → (eN k).1 ≠ (eN l).1 :=
    fun k l hkl h ↦ hkl (eN.injective (Subtype.ext h))
  have hφ_inj : Function.Injective φ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [φ] at hij
    · rfl
    · exact (huv hij).elim
    · exact (hu_ne_N 0 hij).elim
    · exact (hu_ne_N 1 hij).elim
    · exact (hu_ne_N 2 hij).elim
    · exact (huv hij.symm).elim
    · rfl
    · exact (hv_ne_N 0 hij).elim
    · exact (hv_ne_N 1 hij).elim
    · exact (hv_ne_N 2 hij).elim
    · exact (hu_ne_N 0 hij.symm).elim
    · exact (hv_ne_N 0 hij.symm).elim
    · rfl
    · exact (hN_ne 0 1 (by decide) hij).elim
    · exact (hN_ne 0 2 (by decide) hij).elim
    · exact (hu_ne_N 1 hij.symm).elim
    · exact (hv_ne_N 1 hij.symm).elim
    · exact (hN_ne 1 0 (by decide) hij).elim
    · rfl
    · exact (hN_ne 1 2 (by decide) hij).elim
    · exact (hu_ne_N 2 hij.symm).elim
    · exact (hv_ne_N 2 hij.symm).elim
    · exact (hN_ne 2 0 (by decide) hij).elim
    · exact (hN_ne 2 1 (by decide) hij).elim
    · rfl
  have hcard_eq : Fintype.card (Fin 5) = Fintype.card V := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard]
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard_eq⟩
  let iso : k5MinusEdge ≃g G :=
    { toEquiv := Equiv.ofBijective φ hφ_bij
      map_rel_iff' := by
        intro i j
        simp only [Equiv.ofBijective_apply, k5MinusEdge_adj]
        have hnadj_uv : ¬ G.Adj u v := hv_not
        have hnadj_vu : ¬ G.Adj v u := fun h ↦ hv_not h.symm
        have huN : ∀ k : Fin 3, G.Adj u (eN k).1 := fun k ↦ (eN k).2
        have hvN : ∀ k : Fin 3, G.Adj v (eN k).1 := fun k ↦ by
          have hk : (eN k).1 ∈ G.neighborSet v := hN ▸ (eN k).2
          rwa [mem_neighborSet] at hk
        have hNN : ∀ k l : Fin 3, k ≠ l → G.Adj (eN k).1 (eN l).1 := fun k l hkl ↦
          hclq (eN k).2 (eN l).2 (hN_ne k l hkl)
        fin_cases i <;> fin_cases j <;> dsimp only [φ]
        · simp
        · simp [hnadj_uv]
        · simpa using huN 0
        · simpa using huN 1
        · simpa using huN 2
        · simp [hnadj_vu]
        · simp
        · simpa using hvN 0
        · simpa using hvN 1
        · simpa using hvN 2
        · simpa using (huN 0).symm
        · simpa using (hvN 0).symm
        · simp
        · simpa using hNN 0 1 (by decide)
        · simpa using hNN 0 2 (by decide)
        · simpa using (huN 1).symm
        · simpa using (hvN 1).symm
        · simpa using hNN 1 0 (by decide)
        · simp
        · simpa using hNN 1 2 (by decide)
        · simpa using (huN 2).symm
        · simpa using (hvN 2).symm
        · simpa using hNN 2 0 (by decide)
        · simpa using hNN 2 1 (by decide)
        · simp }
  exact ⟨iso.symm⟩

/-- Non-vacuity witness on `k5MinusEdge : SimpleGraph (Fin 5)` satisfying all hypotheses of the
twin degree-`3` reduction and $n = 5$ characterization theorems
(`five_le_natCard_of_eq_neighborSet_degThreeSet`,
`isVertexConnected_three_induce_compl_singleton_of_eq_neighborSet`,
`not_isAcyclic_neighborSet_induce_compl_singleton_of_eq_neighborSet`,
`ncard_edgeSet_eq_induce_compl_singleton_add_three`, and
`iso_k5MinusEdge_of_natCard_eq_five_of_eq_neighborSet`). -/
theorem witness_twin_degThreeSet_k5MinusEdge :
    k5MinusEdge.IsVertexConnected 3 ∧
    (∀ w : Fin 5, ¬ (k5MinusEdge.induce (k5MinusEdge.neighborSet w)).IsAcyclic) ∧
    Nat.card (Fin 5) = 5 ∧
    (0 : Fin 5) ∈ degThreeSet k5MinusEdge ∧
    (0 : Fin 5) ≠ 1 ∧
    k5MinusEdge.neighborSet 0 = k5MinusEdge.neighborSet 1 := by
  refine ⟨isVertexConnected_three_k5MinusEdge, not_isAcyclic_neighborSet_k5MinusEdge,
    Nat.card_fin 5, ?_, by decide, ?_⟩
  · rw [mem_degThreeSet_iff, ← Set.fintypeCard_eq_ncard, card_neighborSet_eq_degree]
    decide
  · ext x
    fin_cases x <;> decide

end Papers.arxiv_2511_10717
