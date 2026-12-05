module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Ma, Junqing Cai, "Fan's condition for
   completely independent spanning trees", arXiv:2502.11522v1, https://arxiv.org/abs/2502.11522v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Fin.VecNotation
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Menger

/-!
# Completely Independent Spanning Trees, CIST-Partitions, and Degree-Sum Invariants

This module formalizes the foundational definitions and structural APIs for completely independent
spanning trees (CISTs), Araki's $k$-CIST-partitions, bipartite cut subgraphs, two-part
CIST-partition constructors, the non-adjacent and distance-two minimum degree-sum invariants
$\sigma_2(G)$ and $\mu_2(G)$, and the wedge-of-cliques sharpness family in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2502_11522.AreCISTs`, `Papers.arxiv_2502_11522.HasCISTs`:
  Hasunuma's $k$ completely independent spanning trees in a simple graph $G$, together with
  unrestricted endpoint equivalence, permutation invariance, monotonicity, isomorphism transport,
  and pairwise edge-set disjointness.
* `Papers.arxiv_2502_11522.bipartiteCutGraph`, `Papers.arxiv_2502_11522.IsVertexPartition`,
  `Papers.arxiv_2502_11522.IsCISTPartition`, `Papers.arxiv_2502_11522.HasCISTPartition`:
  bipartite cut subgraphs $B(V_i, V_j, G)$ and Araki's $k$-CIST-partitions, including equivalence
  with existence of a cycle in each bipartite cut component, monotonicity, and isomorphism
  invariance.
* `Papers.arxiv_2502_11522.twoPart`,
  `Papers.arxiv_2502_11522.isCISTPartition_twoPart_of_forall_reachable_cycle`,
  `Papers.arxiv_2502_11522.isCISTPartition_twoPart_of_connected_of_exists_cycle`,
  `Papers.arxiv_2502_11522.isCISTPartition_twoPart_of_two_blocks`,
  `Papers.arxiv_2502_11522.exists_fourCycle_bipartiteCutGraph`,
  `Papers.arxiv_2502_11522.exists_sixCycle_bipartiteCutGraph`,
  `Papers.arxiv_2502_11522.hasCISTPartition_top_two`:
  two-part ($k = 2$) CIST-partition criteria, 4-cycle and 6-cycle constructors in $B(V_1, V_2, G)$,
  and the complete-graph 2-CIST-partition for $|V(G)| \ge 4$.
* `Papers.arxiv_2502_11522.sigmaTwo`, `Papers.arxiv_2502_11522.muTwo`:
  extended-natural degree-sum invariants $\sigma_2(G)$ and $\mu_2(G)$, lower-bound
  characterizations, completeness characterizations, $\sigma_2(G) \le \mu_2(G)$, and distance-two
  characterizations.
* `Papers.arxiv_2502_11522.wedgeComplete`:
  the graph obtained from two disjoint cliques $K_s$ and $K_t$ by adding a universal apex vertex.

## Source correspondence

* Section 1 (Preliminaries, Definitions 1.1–1.2, Remark 1.1(2)) of Jie Ma and Junqing Cai,
  *Fan's condition for completely independent spanning trees*, `arXiv:2502.11522v1`.

## Formalization Notes

None.
-/

@[expose] public section

open Function Set SimpleGraph

namespace Papers.arxiv_2502_11522

/-! ### Completely independent spanning trees -/

/-- A family `T : Fin k → SimpleGraph V` of subgraphs of `G` forms `k` *completely independent
spanning trees* (CISTs) in `G` if each `T i` is a spanning tree of `G` and, for every pair of
distinct vertices `u ≠ v` and distinct indices `i ≠ j`, the paths from `u` to `v` in `T i` and
`T j` are edge-disjoint and internally vertex-disjoint in `G`. -/
def AreCISTs {V : Type*} (G : SimpleGraph V) {k : ℕ} (T : Fin k → SimpleGraph V) : Prop :=
  ∃ hT : ∀ i, T i ≤ G ∧ (T i).IsTree,
    ∀ ⦃u v : V⦄, u ≠ v → ∀ ⦃i j : Fin k⦄, i ≠ j →
      ∀ (p : (T i).Walk u v) (q : (T j).Walk u v),
        p.IsPath → q.IsPath →
          p.edges.Disjoint q.edges ∧ (p.mapLe (hT i).1).InternallyDisjoint (q.mapLe (hT j).1)

theorem areCISTs_def {V : Type*} {G : SimpleGraph V} {k : ℕ} {T : Fin k → SimpleGraph V} :
    AreCISTs G T ↔
      ∃ hT : ∀ i, T i ≤ G ∧ (T i).IsTree,
        ∀ ⦃u v : V⦄, u ≠ v → ∀ ⦃i j : Fin k⦄, i ≠ j →
          ∀ (p : (T i).Walk u v) (q : (T j).Walk u v),
            p.IsPath → q.IsPath →
              p.edges.Disjoint q.edges ∧
                (p.mapLe (hT i).1).InternallyDisjoint (q.mapLe (hT j).1) :=
  Iff.rfl

/-- Unbundled support-level characterization of `AreCISTs`, independent of the ambient supergraph
`G` in the disjointness clause. -/
theorem areCISTs_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} {T : Fin k → SimpleGraph V} :
    AreCISTs G T ↔
      (∀ i, T i ≤ G ∧ (T i).IsTree) ∧
        ∀ ⦃u v : V⦄, u ≠ v → ∀ ⦃i j : Fin k⦄, i ≠ j →
          ∀ (p : (T i).Walk u v) (q : (T j).Walk u v),
            p.IsPath → q.IsPath →
              p.edges.Disjoint q.edges ∧ ∀ w ∈ p.support, w ∈ q.support → w = u ∨ w = v := by
  constructor
  · rintro ⟨hT, hdisj⟩
    refine ⟨hT, fun u v huv i j hij p q hp hq => ?_⟩
    obtain ⟨hedges, hint⟩ := hdisj huv hij p q hp hq
    rw [Walk.internallyDisjoint_def] at hint
    refine ⟨hedges, fun w hwp hwq => hint w ?_ ?_⟩
    · simpa using hwp
    · simpa using hwq
  · rintro ⟨hT, hdisj⟩
    refine ⟨hT, fun u v huv i j hij p q hp hq => ?_⟩
    obtain ⟨hedges, hint⟩ := hdisj huv hij p q hp hq
    refine ⟨hedges, Walk.internallyDisjoint_def.mpr fun w hwp hwq => hint w ?_ ?_⟩
    · simpa using hwp
    · simpa using hwq

/-- Characterizes `AreCISTs` without the `u ≠ v` guard, since any path from `u` to `u` is trivial
and therefore automatically edge-disjoint and internally vertex-disjoint from every walk. -/
theorem areCISTs_iff_forall_vertices {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {T : Fin k → SimpleGraph V} :
    AreCISTs G T ↔
      ∃ hT : ∀ i, T i ≤ G ∧ (T i).IsTree,
        ∀ (u v : V) ⦃i j : Fin k⦄, i ≠ j →
          ∀ (p : (T i).Walk u v) (q : (T j).Walk u v),
            p.IsPath → q.IsPath →
              p.edges.Disjoint q.edges ∧
                (p.mapLe (hT i).1).InternallyDisjoint (q.mapLe (hT j).1) := by
  refine ⟨fun ⟨hT, hdisj⟩ => ⟨hT, fun u v i j hij p q hp hq => ?_⟩,
    fun ⟨hT, hdisj⟩ => ⟨hT, fun u v _ i j hij p q hp hq => hdisj u v hij p q hp hq⟩⟩
  rcases eq_or_ne u v with rfl | huv
  · cases Walk.isPath_iff_nil.mp hp
    cases Walk.isPath_iff_nil.mp hq
    exact ⟨by simp, Walk.internallyDisjoint_def.mpr fun w hw _ => Or.inl (by simpa using hw)⟩
  · exact hdisj huv hij p q hp hq

theorem AreCISTs.le {V : Type*} {G : SimpleGraph V} {k : ℕ} {T : Fin k → SimpleGraph V}
    (h : AreCISTs G T) (i : Fin k) : T i ≤ G :=
  (h.1 i).1

theorem AreCISTs.isTree {V : Type*} {G : SimpleGraph V} {k : ℕ} {T : Fin k → SimpleGraph V}
    (h : AreCISTs G T) (i : Fin k) : (T i).IsTree :=
  (h.1 i).2

theorem AreCISTs.edges_disjoint {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {T : Fin k → SimpleGraph V} (h : AreCISTs G T) {u v : V} (huv : u ≠ v)
    {i j : Fin k} (hij : i ≠ j) {p : (T i).Walk u v} {q : (T j).Walk u v}
    (hp : p.IsPath) (hq : q.IsPath) :
    p.edges.Disjoint q.edges :=
  (h.2 huv hij p q hp hq).1

theorem AreCISTs.internallyDisjoint {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {T : Fin k → SimpleGraph V} (h : AreCISTs G T) {u v : V} (huv : u ≠ v)
    {i j : Fin k} (hij : i ≠ j) {p : (T i).Walk u v} {q : (T j).Walk u v}
    (hp : p.IsPath) (hq : q.IsPath) :
    (p.mapLe (h.le i)).InternallyDisjoint (q.mapLe (h.le j)) :=
  (h.2 huv hij p q hp hq).2

theorem AreCISTs.mono {V : Type*} {G G' : SimpleGraph V} {k : ℕ} {T : Fin k → SimpleGraph V}
    (hle : G ≤ G') (h : AreCISTs G T) : AreCISTs G' T := by
  rw [areCISTs_iff] at h ⊢
  exact ⟨fun i => ⟨(h.1 i).1.trans hle, (h.1 i).2⟩, h.2⟩

theorem AreCISTs.comp_equiv {V : Type*} {G : SimpleGraph V} {k k' : ℕ}
    {T : Fin k → SimpleGraph V} (e : Fin k' ≃ Fin k) (h : AreCISTs G T) :
    AreCISTs G (T ∘ e) := by
  rw [areCISTs_iff] at h ⊢
  exact ⟨fun i => h.1 (e i),
    fun _ _ huv _ _ hij p q hp hq => h.2 huv (e.injective.ne hij) p q hp hq⟩

/-- Graph isomorphisms transport families of completely independent spanning trees. -/
theorem AreCISTs.iso {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (φ : G ≃g G') {k : ℕ} {T : Fin k → SimpleGraph V} (h : AreCISTs G T) :
    AreCISTs G' (fun i => (T i).map φ.toEquiv.toEmbedding) := by
  rw [areCISTs_iff] at h ⊢
  let isoT : ∀ i, T i ≃g (T i).map φ.toEquiv.toEmbedding := fun i =>
    { toEquiv := φ.toEquiv
      map_rel_iff' := by
        intro a b
        exact map_adj_apply (f := φ.toEquiv.toEmbedding) }
  refine ⟨fun i => ⟨?_, (isoT i).isTree_iff.mp (h.1 i).2⟩, ?_⟩
  · rintro w₁ w₂ ⟨_, u₁, u₂, hadj, rfl, rfl⟩
    exact φ.map_rel_iff.mpr ((h.1 i).1 hadj)
  · intro w₁ w₂ hw i j hij p q hp hq
    let ψi := (isoT i).symm
    let ψj := (isoT j).symm
    have hw' : φ.symm w₁ ≠ φ.symm w₂ := φ.symm.injective.ne hw
    let p' : (T i).Walk (φ.symm w₁) (φ.symm w₂) := p.map ψi.toHom
    let q' : (T j).Walk (φ.symm w₁) (φ.symm w₂) := q.map ψj.toHom
    have hp' : p'.IsPath := hp.map (f := ψi.toHom) ψi.injective
    have hq' : q'.IsPath := hq.map (f := ψj.toHom) ψj.injective
    obtain ⟨hedges, hint⟩ := h.2 hw' hij p' q' hp' hq'
    refine ⟨List.disjoint_left.mpr fun e hep heq => ?_, ?_⟩
    · have hep' : Sym2.map ψi e ∈ p'.edges := by
        change Sym2.map ψi e ∈ (p.map ψi.toHom).edges
        rw [Walk.edges_map]
        exact List.mem_map_of_mem hep
      have heq' : Sym2.map ψi e ∈ q'.edges := by
        change Sym2.map ψj e ∈ (q.map ψj.toHom).edges
        rw [Walk.edges_map]
        exact List.mem_map_of_mem heq
      exact List.disjoint_left.mp hedges hep' heq'
    · intro z hzp hzq
      have hxp : ψi z ∈ p'.support := by
        change ψi z ∈ (p.map ψi.toHom).support
        rw [Walk.support_map]
        exact List.mem_map_of_mem hzp
      have hxq : ψi z ∈ q'.support := by
        change ψj z ∈ (q.map ψj.toHom).support
        rw [Walk.support_map]
        exact List.mem_map_of_mem hzq
      rcases hint _ hxp hxq with h₁ | h₂
      · exact Or.inl (φ.symm.injective h₁)
      · exact Or.inr (φ.symm.injective h₂)

/-- Distinct trees in a CIST family have disjoint edge sets. -/
theorem AreCISTs.pairwise_disjoint_edgeSet {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {T : Fin k → SimpleGraph V} (h : AreCISTs G T) :
    Pairwise fun i j => Disjoint (T i).edgeSet (T j).edgeSet := by
  intro i j hij
  rw [Set.disjoint_left]
  intro e hei hej
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeSet] at hei hej
    have huv : u ≠ v := (T i).ne_of_adj hei
    have hedges := h.edges_disjoint huv hij hei.isPath_toWalk hej.isPath_toWalk
    exact List.disjoint_left.mp hedges (List.Mem.head _) (List.Mem.head _)

/-- A simple graph `G` has `k` completely independent spanning trees if there exists a `k`-tuple of
subgraphs satisfying `AreCISTs G T`. -/
def HasCISTs {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ T : Fin k → SimpleGraph V, AreCISTs G T

theorem hasCISTs_def {V : Type*} {G : SimpleGraph V} {k : ℕ} :
    HasCISTs G k ↔ ∃ T : Fin k → SimpleGraph V, AreCISTs G T :=
  Iff.rfl

theorem HasCISTs.mono {V : Type*} {G G' : SimpleGraph V} {k : ℕ}
    (hle : G ≤ G') (h : HasCISTs G k) : HasCISTs G' k :=
  let ⟨T, hT⟩ := h
  ⟨T, hT.mono hle⟩

theorem HasCISTs.iso {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (φ : G ≃g G') {k : ℕ} (h : HasCISTs G k) : HasCISTs G' k := by
  obtain ⟨_, hT⟩ := h
  exact ⟨_, hT.iso φ⟩

theorem HasCISTs.iso_iff {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (φ : G ≃g G') {k : ℕ} : HasCISTs G k ↔ HasCISTs G' k :=
  ⟨fun h => h.iso φ, fun h => h.iso φ.symm⟩

@[simp]
theorem hasCISTs_zero {V : Type*} (G : SimpleGraph V) : HasCISTs G 0 :=
  ⟨Fin.elim0, fun i => i.elim0, fun _ _ _ i => i.elim0⟩

theorem HasCISTs.connected_of_pos {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hk : 0 < k) (h : HasCISTs G k) : G.Connected := by
  obtain ⟨T, hT⟩ := h
  exact (hT.isTree ⟨0, hk⟩).connected.mono (hT.le ⟨0, hk⟩)

@[simp, grind =]
theorem hasCISTs_one_iff_connected {V : Type*} {G : SimpleGraph V} :
    HasCISTs G 1 ↔ G.Connected := by
  refine ⟨fun h => h.connected_of_pos Nat.one_pos, fun hG => ?_⟩
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  exact ⟨fun _ => T, fun _ => ⟨hTG, hT⟩, fun _ _ _ i j hij => (hij (Subsingleton.elim i j)).elim⟩

theorem HasCISTs.le_of_le {V : Type*} {G : SimpleGraph V} {k l : ℕ}
    (hkl : l ≤ k) (h : HasCISTs G k) : HasCISTs G l := by
  obtain ⟨T, hT⟩ := h
  refine ⟨fun i => T (Fin.castLE hkl i), fun i => hT.1 (Fin.castLE hkl i), ?_⟩
  intro u v huv i j hij p q hp hq
  exact hT.2 huv ((Fin.castLE_injective hkl).ne hij) p q hp hq

/-! ### Bipartite cut subgraphs and `k`-CIST-partitions -/

/-- For vertex subsets `A, B : Set V` of a graph `G`, `bipartiteCutGraph G A B` is the bipartite
subgraph $B(A, B, G)$ on vertex set `↥(A ∪ B)` whose edges are the edges of `G` with one endpoint
in `A` and the other endpoint in `B`. -/
def bipartiteCutGraph {V : Type*} (G : SimpleGraph V) (A B : Set V) : SimpleGraph ↥(A ∪ B) where
  Adj x y := G.Adj x.1 y.1 ∧ ((x.1 ∈ A ∧ y.1 ∈ B) ∨ (x.1 ∈ B ∧ y.1 ∈ A))
  symm := ⟨fun _ _ ⟨hadj, hmem⟩ =>
    ⟨hadj.symm, hmem.elim (fun h => .inr ⟨h.2, h.1⟩) (fun h => .inl ⟨h.2, h.1⟩)⟩⟩
  loopless := ⟨fun x ⟨hadj, _⟩ => G.loopless.irrefl x.1 hadj⟩

theorem bipartiteCutGraph_def {V : Type*} (G : SimpleGraph V) (A B : Set V) :
    (bipartiteCutGraph G A B).Adj =
      fun x y => G.Adj x.1 y.1 ∧ ((x.1 ∈ A ∧ y.1 ∈ B) ∨ (x.1 ∈ B ∧ y.1 ∈ A)) :=
  rfl

@[simp, grind =]
theorem bipartiteCutGraph_adj {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (x y : ↥(A ∪ B)) :
    (bipartiteCutGraph G A B).Adj x y ↔
      G.Adj x.1 y.1 ∧ ((x.1 ∈ A ∧ y.1 ∈ B) ∨ (x.1 ∈ B ∧ y.1 ∈ A)) :=
  Iff.rfl

theorem bipartiteCutGraph_le_induce {V : Type*} (G : SimpleGraph V) (A B : Set V) :
    bipartiteCutGraph G A B ≤ G.induce (A ∪ B) :=
  fun _ _ h => h.1

theorem bipartiteCutGraph_mono {V : Type*} {G G' : SimpleGraph V} (hle : G ≤ G')
    (A B : Set V) :
    bipartiteCutGraph G A B ≤ bipartiteCutGraph G' A B :=
  fun _ _ ⟨hadj, hmem⟩ => ⟨hle hadj, hmem⟩

/-- Canonical graph isomorphism between `bipartiteCutGraph G A B` and `bipartiteCutGraph G B A`. -/
def bipartiteCutGraphComm {V : Type*} (G : SimpleGraph V) (A B : Set V) :
    bipartiteCutGraph G A B ≃g bipartiteCutGraph G B A where
  toEquiv :=
    { toFun := fun x => ⟨x.1, (Set.union_comm A B) ▸ x.2⟩
      invFun := fun x => ⟨x.1, (Set.union_comm B A) ▸ x.2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  map_rel_iff' := by
    intro x y
    simp [bipartiteCutGraph_adj, or_comm]

/-- Canonical inclusion homomorphism from `bipartiteCutGraph G A' B'` to `bipartiteCutGraph G A B`
when `A' ⊆ A` and `B' ⊆ B`. -/
def bipartiteCutGraphInclusion {V : Type*} (G : SimpleGraph V) {A' B' A B : Set V}
    (hA : A' ⊆ A) (hB : B' ⊆ B) :
    bipartiteCutGraph G A' B' →g bipartiteCutGraph G A B where
  toFun x := ⟨x.1, x.2.elim (fun h => .inl (hA h)) (fun h => .inr (hB h))⟩
  map_rel' := by
    rintro x y ⟨hadj, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
    · exact ⟨hadj, .inl ⟨hA hx, hB hy⟩⟩
    · exact ⟨hadj, .inr ⟨hB hx, hA hy⟩⟩

theorem bipartiteCutGraphInclusion_injective {V : Type*} (G : SimpleGraph V)
    {A' B' A B : Set V} (hA : A' ⊆ A) (hB : B' ⊆ B) :
    Function.Injective (bipartiteCutGraphInclusion G hA hB) := by
  intro x y h
  exact Subtype.ext (congrArg (fun z : ↥(A ∪ B) => z.1) h)

/-- A family `P : Fin k → Set V` is a pairwise disjoint cover of `V`. Nonemptiness of each part in
a $k$-CIST-partition follows automatically from connectedness of `G.induce (P i)`. -/
def IsVertexPartition {V : Type*} {k : ℕ} (P : Fin k → Set V) : Prop :=
  Pairwise (Disjoint on P) ∧ (⋃ i, P i) = Set.univ

theorem isVertexPartition_def {V : Type*} {k : ℕ} {P : Fin k → Set V} :
    IsVertexPartition P ↔ Pairwise (Disjoint on P) ∧ (⋃ i, P i) = Set.univ :=
  Iff.rfl

/-- Araki's `k`-CIST-partition of `G`: a `k`-partition `(V_1, …, V_k)` of `V` such that each
induced subgraph `G[V_i]` is connected (hence nonempty) and for all `i ≠ j`, the bipartite cut
subgraph `B(V_i, V_j, G)` has no tree component. -/
def IsCISTPartition {V : Type*} (G : SimpleGraph V) {k : ℕ} (P : Fin k → Set V) : Prop :=
  IsVertexPartition P ∧
    (∀ i, (G.induce (P i)).Connected) ∧
    ∀ ⦃i j : Fin k⦄, i ≠ j →
      ∀ (C : (bipartiteCutGraph G (P i) (P j)).ConnectedComponent), ¬ C.toSimpleGraph.IsTree

theorem isCISTPartition_def {V : Type*} {G : SimpleGraph V} {k : ℕ} {P : Fin k → Set V} :
    IsCISTPartition G P ↔
      IsVertexPartition P ∧
        (∀ i, (G.induce (P i)).Connected) ∧
        ∀ ⦃i j : Fin k⦄, i ≠ j →
          ∀ (C : (bipartiteCutGraph G (P i) (P j)).ConnectedComponent),
            ¬ C.toSimpleGraph.IsTree :=
  Iff.rfl

theorem IsCISTPartition.isVertexPartition {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P : Fin k → Set V} (h : IsCISTPartition G P) : IsVertexPartition P :=
  h.1

theorem IsCISTPartition.pairwise_disjoint {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P : Fin k → Set V} (h : IsCISTPartition G P) : Pairwise (Disjoint on P) :=
  h.1.1

theorem IsCISTPartition.iUnion_eq_univ {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P : Fin k → Set V} (h : IsCISTPartition G P) : (⋃ i, P i) = Set.univ :=
  h.1.2

theorem IsCISTPartition.connected_induce {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P : Fin k → Set V} (h : IsCISTPartition G P) (i : Fin k) :
    (G.induce (P i)).Connected :=
  h.2.1 i

theorem IsCISTPartition.nonempty_part {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P : Fin k → Set V} (h : IsCISTPartition G P) (i : Fin k) : (P i).Nonempty :=
  Set.nonempty_coe_sort.mp (h.connected_induce i).nonempty

/-- Because every connected component `C.toSimpleGraph` is connected, saying `C.toSimpleGraph` is
not a tree is equivalent to saying `C.toSimpleGraph` contains a cycle. -/
theorem not_isTree_toSimpleGraph_iff_exists_isCycle {W : Type*} {H : SimpleGraph W}
    (C : H.ConnectedComponent) :
    ¬ C.toSimpleGraph.IsTree ↔ ∃ (u : C) (c : C.toSimpleGraph.Walk u u), c.IsCycle := by
  rw [isTree_iff, not_and, not_isAcyclic_iff_exists_isCycle]
  exact ⟨fun h => h C.connected_toSimpleGraph, fun h _ => h⟩

/-- Equivalent formulation of `IsCISTPartition`: each connected component of `B(P i, P j, G)` for
`i ≠ j` contains a cycle. -/
theorem isCISTPartition_iff_exists_isCycle {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P : Fin k → Set V} :
    IsCISTPartition G P ↔
      IsVertexPartition P ∧
        (∀ i, (G.induce (P i)).Connected) ∧
        ∀ ⦃i j : Fin k⦄, i ≠ j →
          ∀ (C : (bipartiteCutGraph G (P i) (P j)).ConnectedComponent),
            ∃ (u : C) (c : C.toSimpleGraph.Walk u u), c.IsCycle := by
  simp_rw [isCISTPartition_def, not_isTree_toSimpleGraph_iff_exists_isCycle]

private lemma walk_support_subset_supp {W : Type*} {H : SimpleGraph W}
    {C : H.ConnectedComponent} {u v : W} (hu : u ∈ C.supp) (p : H.Walk u v) :
    ∀ z ∈ p.support, z ∈ C.supp := by
  induction p with
  | nil =>
    intro z hz
    rw [Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ hu
  | cons hadj q ih =>
    intro z hz
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hu
    · exact ih (C.mem_supp_of_adj_mem_supp hu hadj) z hz

/-- Equivalent vertexwise cycle-reachability formulation: a connected component of a graph `H`
contains a cycle if and only if every vertex in that component can reach a cycle in `H`. -/
theorem forall_connectedComponent_not_isTree_iff_forall_reachable_cycle {W : Type*}
    {H : SimpleGraph W} :
    (∀ C : H.ConnectedComponent, ¬ C.toSimpleGraph.IsTree) ↔
      ∀ x : W, ∃ (u : W) (c : H.Walk u u), H.Reachable x u ∧ c.IsCycle := by
  simp_rw [not_isTree_toSimpleGraph_iff_exists_isCycle]
  constructor
  · intro h x
    obtain ⟨⟨u, hu⟩, c, hc⟩ := h (H.connectedComponentMk x)
    have hxu : H.Reachable x u := ConnectedComponent.exact hu.symm
    have hinj : Function.Injective (H.connectedComponentMk x).toSimpleGraph_hom :=
      fun _ _ h => Subtype.ext h
    exact ⟨u, c.map (H.connectedComponentMk x).toSimpleGraph_hom, hxu, hc.map hinj⟩
  · intro h C
    obtain ⟨x, rfl⟩ := C.exists_rep
    obtain ⟨u, c, hxu, hc⟩ := h x
    let K := H.connectedComponentMk x
    have hu : u ∈ K.supp := ConnectedComponent.sound hxu.symm
    have hsupp : ∀ z ∈ c.support, z ∈ K.supp := walk_support_subset_supp hu c
    let c₀ : (H.induce K.supp).Walk ⟨u, hsupp u c.start_mem_support⟩
        ⟨u, hsupp u c.end_mem_support⟩ :=
      c.induce K.supp hsupp
    have hinj : Function.Injective (Embedding.induce (G := H) K.supp).toHom :=
      Subtype.val_injective
    have hc₀ : c₀.IsCycle := by
      rw [← Walk.isCycle_map_iff_of_injective hinj, Walk.map_induce]
      exact hc
    exact ⟨⟨u, hu⟩, c₀, hc₀⟩

theorem IsCISTPartition.mono {V : Type*} {G G' : SimpleGraph V} {k : ℕ} {P : Fin k → Set V}
    (hle : G ≤ G') (h : IsCISTPartition G P) : IsCISTPartition G' P := by
  refine ⟨h.1, fun i => (h.2.1 i).mono (comap_monotone _ hle), fun i j hij => ?_⟩
  rw [forall_connectedComponent_not_isTree_iff_forall_reachable_cycle]
  have hprev :=
    (forall_connectedComponent_not_isTree_iff_forall_reachable_cycle).mp (h.2.2 hij)
  intro x
  obtain ⟨u, c, hxu, hc⟩ := hprev x
  have hb : bipartiteCutGraph G (P i) (P j) ≤ bipartiteCutGraph G' (P i) (P j) :=
    bipartiteCutGraph_mono hle (P i) (P j)
  exact ⟨u, c.mapLe hb, hxu.mono hb, hc.map (fun _ _ h' => h')⟩

theorem IsCISTPartition.comp_equiv {V : Type*} {G : SimpleGraph V} {k k' : ℕ}
    {P : Fin k → Set V} (e : Fin k' ≃ Fin k) (h : IsCISTPartition G P) :
    IsCISTPartition G (P ∘ e) := by
  refine ⟨⟨fun i j hij => h.1.1 (e.injective.ne hij), ?_⟩,
    fun i => h.2.1 (e i), fun i j hij => h.2.2 (e.injective.ne hij)⟩
  ext v
  simp only [Set.mem_iUnion, Function.comp_apply, Set.mem_univ, iff_true]
  have hv : v ∈ ⋃ j, P j := by rw [h.1.2]; trivial
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hv
  exact ⟨e.symm j, by simpa using hj⟩

theorem IsCISTPartition.iso {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (φ : G ≃g G') {k : ℕ} {P : Fin k → Set V} (h : IsCISTPartition G P) :
    IsCISTPartition G' (fun i => φ '' P i) := by
  refine ⟨⟨fun i j hij => Set.disjoint_left.mpr ?_, ?_⟩, fun i => ?_, fun i j hij => ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
    exact Set.disjoint_left.mp (h.1.1 hij) hu (φ.injective hvu ▸ hv)
  · ext w
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
    have hw : φ.symm w ∈ ⋃ i, P i := by rw [h.1.2]; trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hw
    exact ⟨i, φ.symm w, hi, φ.apply_symm_apply w⟩
  · let eSub : ↥(P i) ≃ ↥(φ '' P i) := φ.toEquiv.image (P i)
    let isoInd : G.induce (P i) ≃g G'.induce (φ '' P i) :=
      { toEquiv := eSub
        map_rel_iff' := by
          intro x y
          exact φ.map_rel_iff }
    exact isoInd.connected_iff.mp (h.2.1 i)
  · let eBip : ↥(P i ∪ P j) ≃ ↥(φ '' P i ∪ φ '' P j) :=
      { toFun := fun x => ⟨φ x.1, x.2.elim
          (fun hx => Set.mem_union_left _ ⟨x.1, hx, rfl⟩)
          (fun hx => Set.mem_union_right _ ⟨x.1, hx, rfl⟩)⟩
        invFun := fun y => ⟨φ.symm y.1, y.2.elim
          (fun ⟨u, hu, huy⟩ => Set.mem_union_left _
            (by have : u = φ.symm y.1 := φ.injective (huy.trans (φ.apply_symm_apply y.1).symm)
                exact this ▸ hu))
          (fun ⟨u, hu, huy⟩ => Set.mem_union_right _
            (by have : u = φ.symm y.1 := φ.injective (huy.trans (φ.apply_symm_apply y.1).symm)
                exact this ▸ hu))⟩
        left_inv := fun x => Subtype.ext (φ.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (φ.apply_symm_apply y.1) }
    let isoBip : bipartiteCutGraph G (P i) (P j) ≃g
        bipartiteCutGraph G' (φ '' P i) (φ '' P j) :=
      { toEquiv := eBip
        map_rel_iff' := by
          intro x y
          simp only [bipartiteCutGraph_adj, Equiv.coe_fn_mk, φ.map_rel_iff,
            φ.injective.mem_set_image, eBip] }
    rw [forall_connectedComponent_not_isTree_iff_forall_reachable_cycle]
    have hprev :=
      (forall_connectedComponent_not_isTree_iff_forall_reachable_cycle).mp (h.2.2 hij)
    intro y
    obtain ⟨u, c, hxu, hc⟩ := hprev (isoBip.symm y)
    refine ⟨isoBip u, c.map isoBip.toHom, ?_, hc.map isoBip.injective⟩
    simpa using hxu.map isoBip.toHom

/-- A simple graph `G` admits a `k`-CIST-partition if there exists `P : Fin k → Set V` satisfying
`IsCISTPartition G P`. -/
def HasCISTPartition {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ P : Fin k → Set V, IsCISTPartition G P

theorem hasCISTPartition_def {V : Type*} {G : SimpleGraph V} {k : ℕ} :
    HasCISTPartition G k ↔ ∃ P : Fin k → Set V, IsCISTPartition G P :=
  Iff.rfl

theorem HasCISTPartition.mono {V : Type*} {G G' : SimpleGraph V} {k : ℕ}
    (hle : G ≤ G') (h : HasCISTPartition G k) : HasCISTPartition G' k :=
  let ⟨P, hP⟩ := h
  ⟨P, hP.mono hle⟩

theorem HasCISTPartition.iso {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (φ : G ≃g G') {k : ℕ} (h : HasCISTPartition G k) : HasCISTPartition G' k := by
  obtain ⟨_, hP⟩ := h
  exact ⟨_, hP.iso φ⟩

theorem HasCISTPartition.iso_iff {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (φ : G ≃g G') {k : ℕ} : HasCISTPartition G k ↔ HasCISTPartition G' k :=
  ⟨fun h => h.iso φ, fun h => h.iso φ.symm⟩

/-! ### Two-part (`k = 2`) CIST-partition constructors and cycle helpers -/

/-- Canonical two-part family `(V₁, V₂)` indexed by `Fin 2`. -/
def twoPart {V : Type*} (V₁ V₂ : Set V) : Fin 2 → Set V :=
  ![V₁, V₂]

@[simp, grind =]
theorem twoPart_zero {V : Type*} (V₁ V₂ : Set V) : twoPart V₁ V₂ 0 = V₁ :=
  Matrix.cons_val_zero V₁ ![V₂]

@[simp, grind =]
theorem twoPart_one {V : Type*} (V₁ V₂ : Set V) : twoPart V₁ V₂ 1 = V₂ :=
  Matrix.cons_val_one V₁ ![V₂]

theorem isVertexPartition_twoPart {V : Type*} {V₁ V₂ : Set V}
    (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = Set.univ) :
    IsVertexPartition (twoPart V₁ V₂) := by
  refine ⟨fun i j hij => ?_, ?_⟩
  · fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simpa [Function.onFun, twoPart] using hdisj
    · simpa [Function.onFun, twoPart] using hdisj.symm
    · exact (hij rfl).elim
  · ext v
    simp only [Set.mem_iUnion, Fin.exists_fin_two, twoPart_zero, twoPart_one, ← Set.mem_union,
      huniv, Set.mem_univ]

/-- General cycle-reachability criterion for a 2-CIST-partition `(V₁, V₂)`: if `V₁` and `V₂` are
disjoint with union `Set.univ`, `G[V₁]` and `G[V₂]` are connected, and every vertex of
`bipartiteCutGraph G V₁ V₂` can reach some cycle in `bipartiteCutGraph G V₁ V₂`, then
`IsCISTPartition G (twoPart V₁ V₂)`. -/
theorem isCISTPartition_twoPart_of_forall_reachable_cycle {V : Type*} {G : SimpleGraph V}
    {V₁ V₂ : Set V} (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = Set.univ)
    (hconn₁ : (G.induce V₁).Connected) (hconn₂ : (G.induce V₂).Connected)
    (hcyc : ∀ z : ↥(V₁ ∪ V₂), ∃ (u : ↥(V₁ ∪ V₂)) (c : (bipartiteCutGraph G V₁ V₂).Walk u u),
      (bipartiteCutGraph G V₁ V₂).Reachable z u ∧ c.IsCycle) :
    IsCISTPartition G (twoPart V₁ V₂) := by
  refine ⟨isVertexPartition_twoPart hdisj huniv, fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i
    · simpa [twoPart] using hconn₁
    · simpa [twoPart] using hconn₂
  · fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change ∀ (C : (bipartiteCutGraph G (twoPart V₁ V₂ 0) (twoPart V₁ V₂ 1)).ConnectedComponent),
        ¬ C.toSimpleGraph.IsTree
      rw [twoPart_zero, twoPart_one]
      exact forall_connectedComponent_not_isTree_iff_forall_reachable_cycle.mpr hcyc
    · change ∀ (C : (bipartiteCutGraph G (twoPart V₁ V₂ 1) (twoPart V₁ V₂ 0)).ConnectedComponent),
        ¬ C.toSimpleGraph.IsTree
      rw [twoPart_one, twoPart_zero,
        forall_connectedComponent_not_isTree_iff_forall_reachable_cycle]
      intro z
      let φ := bipartiteCutGraphComm G V₁ V₂
      obtain ⟨u, c, hzu, hc⟩ := hcyc (φ.symm z)
      refine ⟨φ u, c.map φ.toHom, ?_, hc.map φ.injective⟩
      simpa using hzu.map φ.toHom
    · exact (hij rfl).elim

/-- Single-component criterion for a 2-CIST-partition: if `G[V₁]`, `G[V₂]`, and `B(V₁, V₂, G)` are
connected and `B(V₁, V₂, G)` has a cycle, then `IsCISTPartition G (twoPart V₁ V₂)`. -/
theorem isCISTPartition_twoPart_of_connected_of_exists_cycle {V : Type*} {G : SimpleGraph V}
    {V₁ V₂ : Set V} (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = Set.univ)
    (hconn₁ : (G.induce V₁).Connected) (hconn₂ : (G.induce V₂).Connected)
    (hconnB : (bipartiteCutGraph G V₁ V₂).Connected)
    (hcyc : ∃ (u : ↥(V₁ ∪ V₂)) (c : (bipartiteCutGraph G V₁ V₂).Walk u u), c.IsCycle) :
    IsCISTPartition G (twoPart V₁ V₂) := by
  obtain ⟨u, c, hc⟩ := hcyc
  exact isCISTPartition_twoPart_of_forall_reachable_cycle hdisj huniv hconn₁ hconn₂
    fun z => ⟨u, c, hconnB z u, hc⟩

theorem hasCISTPartition_two_of_connected_of_exists_cycle {V : Type*} {G : SimpleGraph V}
    {V₁ V₂ : Set V} (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = Set.univ)
    (hconn₁ : (G.induce V₁).Connected) (hconn₂ : (G.induce V₂).Connected)
    (hconnB : (bipartiteCutGraph G V₁ V₂).Connected)
    (hcyc : ∃ (u : ↥(V₁ ∪ V₂)) (c : (bipartiteCutGraph G V₁ V₂).Walk u u), c.IsCycle) :
    HasCISTPartition G 2 :=
  ⟨twoPart V₁ V₂,
    isCISTPartition_twoPart_of_connected_of_exists_cycle hdisj huniv hconn₁ hconn₂ hconnB hcyc⟩

/-- Two-block covering criterion for a 2-CIST-partition: if `A₁, A₂ ⊆ V₁` and `B₁, B₂ ⊆ V₂`
satisfy `(A₁ ∪ B₁) ∪ (A₂ ∪ B₂) = V₁ ∪ V₂`, and both `B(A₁, B₁, G)` and `B(A₂, B₂, G)` are
connected and contain cycles, then `IsCISTPartition G (twoPart V₁ V₂)`. -/
theorem isCISTPartition_twoPart_of_two_blocks {V : Type*} {G : SimpleGraph V}
    {V₁ V₂ A₁ B₁ A₂ B₂ : Set V} (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = Set.univ)
    (hconn₁ : (G.induce V₁).Connected) (hconn₂ : (G.induce V₂).Connected)
    (hA₁ : A₁ ⊆ V₁) (hB₁ : B₁ ⊆ V₂) (hA₂ : A₂ ⊆ V₁) (hB₂ : B₂ ⊆ V₂)
    (hcover : V₁ ∪ V₂ ⊆ (A₁ ∪ B₁) ∪ (A₂ ∪ B₂))
    (hconnB₁ : (bipartiteCutGraph G A₁ B₁).Connected)
    (hcyc₁ : ∃ (u : ↥(A₁ ∪ B₁)) (c : (bipartiteCutGraph G A₁ B₁).Walk u u), c.IsCycle)
    (hconnB₂ : (bipartiteCutGraph G A₂ B₂).Connected)
    (hcyc₂ : ∃ (u : ↥(A₂ ∪ B₂)) (c : (bipartiteCutGraph G A₂ B₂).Walk u u), c.IsCycle) :
    IsCISTPartition G (twoPart V₁ V₂) := by
  refine isCISTPartition_twoPart_of_forall_reachable_cycle hdisj huniv hconn₁ hconn₂ fun z => ?_
  rcases hcover z.2 with hz₁ | hz₂
  · obtain ⟨u, c, hc⟩ := hcyc₁
    let ι₁ := bipartiteCutGraphInclusion G hA₁ hB₁
    have hinj₁ := bipartiteCutGraphInclusion_injective G hA₁ hB₁
    refine ⟨ι₁ u, c.map ι₁, ?_, hc.map hinj₁⟩
    exact (hconnB₁ ⟨z.1, hz₁⟩ u).map ι₁
  · obtain ⟨u, c, hc⟩ := hcyc₂
    let ι₂ := bipartiteCutGraphInclusion G hA₂ hB₂
    have hinj₂ := bipartiteCutGraphInclusion_injective G hA₂ hB₂
    refine ⟨ι₂ u, c.map ι₂, ?_, hc.map hinj₂⟩
    exact (hconnB₂ ⟨z.1, hz₂⟩ u).map ι₂

theorem hasCISTPartition_two_of_two_blocks {V : Type*} {G : SimpleGraph V}
    {V₁ V₂ A₁ B₁ A₂ B₂ : Set V} (hdisj : Disjoint V₁ V₂) (huniv : V₁ ∪ V₂ = Set.univ)
    (hconn₁ : (G.induce V₁).Connected) (hconn₂ : (G.induce V₂).Connected)
    (hA₁ : A₁ ⊆ V₁) (hB₁ : B₁ ⊆ V₂) (hA₂ : A₂ ⊆ V₁) (hB₂ : B₂ ⊆ V₂)
    (hcover : V₁ ∪ V₂ ⊆ (A₁ ∪ B₁) ∪ (A₂ ∪ B₂))
    (hconnB₁ : (bipartiteCutGraph G A₁ B₁).Connected)
    (hcyc₁ : ∃ (u : ↥(A₁ ∪ B₁)) (c : (bipartiteCutGraph G A₁ B₁).Walk u u), c.IsCycle)
    (hconnB₂ : (bipartiteCutGraph G A₂ B₂).Connected)
    (hcyc₂ : ∃ (u : ↥(A₂ ∪ B₂)) (c : (bipartiteCutGraph G A₂ B₂).Walk u u), c.IsCycle) :
    HasCISTPartition G 2 :=
  ⟨twoPart V₁ V₂, isCISTPartition_twoPart_of_two_blocks hdisj huniv hconn₁ hconn₂
    hA₁ hB₁ hA₂ hB₂ hcover hconnB₁ hcyc₁ hconnB₂ hcyc₂⟩

/-- Constructs a 4-cycle $x_1 y_1 x_2 y_2 x_1$ in `bipartiteCutGraph G A B` from distinct vertices
`x₁ ≠ x₂` in `A` and `y₁ ≠ y₂` in `B` with alternating edges in `G`. -/
theorem exists_fourCycle_bipartiteCutGraph {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (hdisj : Disjoint A B) {x₁ x₂ y₁ y₂ : V}
    (hx₁ : x₁ ∈ A) (hx₂ : x₂ ∈ A) (hx : x₁ ≠ x₂)
    (hy₁ : y₁ ∈ B) (hy₂ : y₂ ∈ B) (hy : y₁ ≠ y₂)
    (h₁ : G.Adj x₁ y₁) (h₂ : G.Adj y₁ x₂) (h₃ : G.Adj x₂ y₂) (h₄ : G.Adj y₂ x₁) :
    ∃ c : (bipartiteCutGraph G A B).Walk
      ⟨x₁, Set.mem_union_left B hx₁⟩ ⟨x₁, Set.mem_union_left B hx₁⟩, c.IsCycle := by
  let a₁ : ↥(A ∪ B) := ⟨x₁, Set.mem_union_left B hx₁⟩
  let b₁ : ↥(A ∪ B) := ⟨y₁, Set.mem_union_right A hy₁⟩
  let a₂ : ↥(A ∪ B) := ⟨x₂, Set.mem_union_left B hx₂⟩
  let b₂ : ↥(A ∪ B) := ⟨y₂, Set.mem_union_right A hy₂⟩
  have e₁ : (bipartiteCutGraph G A B).Adj a₁ b₁ := ⟨h₁, .inl ⟨hx₁, hy₁⟩⟩
  have e₂ : (bipartiteCutGraph G A B).Adj b₁ a₂ := ⟨h₂, .inr ⟨hy₁, hx₂⟩⟩
  have e₃ : (bipartiteCutGraph G A B).Adj a₂ b₂ := ⟨h₃, .inl ⟨hx₂, hy₂⟩⟩
  have e₄ : (bipartiteCutGraph G A B).Adj b₂ a₁ := ⟨h₄, .inr ⟨hy₂, hx₁⟩⟩
  have ne_ab : ∀ {u v : V}, u ∈ A → v ∈ B → u ≠ v :=
    fun hu hv h => Set.disjoint_left.mp hdisj hu (h ▸ hv)
  refine ⟨.cons e₁ (.cons e₂ (.cons e₃ (.cons e₄ .nil))), ?_⟩
  rw [Walk.cons_isCycle_iff]
  refine ⟨Walk.IsPath.mk' ?_, ?_⟩
  · simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, Subtype.mk.injEq, not_or, a₁, b₁, a₂, b₂]
    exact ⟨⟨(ne_ab hx₂ hy₁).symm, hy, (ne_ab hx₁ hy₁).symm⟩,
      ⟨ne_ab hx₂ hy₂, hx.symm⟩, ⟨ne_ab hx₁ hy₂ |>.symm, not_false, List.nodup_nil⟩⟩
  · simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
      Sym2.eq_iff, Subtype.mk.injEq, not_or, a₁, b₁, a₂, b₂]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact fun ⟨h, _⟩ => (ne_ab hx₁ hy₁ h).elim
    · exact fun ⟨h, _⟩ => (hx h).elim
    · exact fun ⟨h, _⟩ => (hx h).elim
    · exact fun ⟨_, h⟩ => (ne_ab hx₂ hy₁ h.symm).elim
    · exact fun ⟨h, _⟩ => (ne_ab hx₁ hy₂ h).elim
    · exact fun ⟨_, h⟩ => (hy h).elim

/-- Constructs a 6-cycle $x_1 y_1 x_2 y_2 x_3 y_3 x_1$ in `bipartiteCutGraph G A B` from three
pairwise distinct vertices in `A` and three pairwise distinct vertices in `B` with alternating
edges in `G`. -/
theorem exists_sixCycle_bipartiteCutGraph {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (hdisj : Disjoint A B) {x₁ x₂ x₃ y₁ y₂ y₃ : V}
    (hx₁ : x₁ ∈ A) (hx₂ : x₂ ∈ A) (hx₃ : x₃ ∈ A)
    (hx₁₂ : x₁ ≠ x₂) (hx₁₃ : x₁ ≠ x₃) (hx₂₃ : x₂ ≠ x₃)
    (hy₁ : y₁ ∈ B) (hy₂ : y₂ ∈ B) (hy₃ : y₃ ∈ B)
    (hy₁₂ : y₁ ≠ y₂) (hy₁₃ : y₁ ≠ y₃) (hy₂₃ : y₂ ≠ y₃)
    (h₁ : G.Adj x₁ y₁) (h₂ : G.Adj y₁ x₂) (h₃ : G.Adj x₂ y₂)
    (h₄ : G.Adj y₂ x₃) (h₅ : G.Adj x₃ y₃) (h₆ : G.Adj y₃ x₁) :
    ∃ c : (bipartiteCutGraph G A B).Walk
      ⟨x₁, Set.mem_union_left B hx₁⟩ ⟨x₁, Set.mem_union_left B hx₁⟩, c.IsCycle := by
  let a₁ : ↥(A ∪ B) := ⟨x₁, Set.mem_union_left B hx₁⟩
  let b₁ : ↥(A ∪ B) := ⟨y₁, Set.mem_union_right A hy₁⟩
  let a₂ : ↥(A ∪ B) := ⟨x₂, Set.mem_union_left B hx₂⟩
  let b₂ : ↥(A ∪ B) := ⟨y₂, Set.mem_union_right A hy₂⟩
  let a₃ : ↥(A ∪ B) := ⟨x₃, Set.mem_union_left B hx₃⟩
  let b₃ : ↥(A ∪ B) := ⟨y₃, Set.mem_union_right A hy₃⟩
  have e₁ : (bipartiteCutGraph G A B).Adj a₁ b₁ := ⟨h₁, .inl ⟨hx₁, hy₁⟩⟩
  have e₂ : (bipartiteCutGraph G A B).Adj b₁ a₂ := ⟨h₂, .inr ⟨hy₁, hx₂⟩⟩
  have e₃ : (bipartiteCutGraph G A B).Adj a₂ b₂ := ⟨h₃, .inl ⟨hx₂, hy₂⟩⟩
  have e₄ : (bipartiteCutGraph G A B).Adj b₂ a₃ := ⟨h₄, .inr ⟨hy₂, hx₃⟩⟩
  have e₅ : (bipartiteCutGraph G A B).Adj a₃ b₃ := ⟨h₅, .inl ⟨hx₃, hy₃⟩⟩
  have e₆ : (bipartiteCutGraph G A B).Adj b₃ a₁ := ⟨h₆, .inr ⟨hy₃, hx₁⟩⟩
  have ne_ab : ∀ {u v : V}, u ∈ A → v ∈ B → u ≠ v :=
    fun hu hv h => Set.disjoint_left.mp hdisj hu (h ▸ hv)
  refine ⟨.cons e₁ (.cons e₂ (.cons e₃ (.cons e₄ (.cons e₅ (.cons e₆ .nil))))), ?_⟩
  rw [Walk.cons_isCycle_iff]
  refine ⟨Walk.IsPath.mk' ?_, ?_⟩
  · simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, Subtype.mk.injEq, not_or, a₁, b₁, a₂, b₂, a₃, b₃]
    exact ⟨⟨(ne_ab hx₂ hy₁).symm, hy₁₂, (ne_ab hx₃ hy₁).symm, hy₁₃, (ne_ab hx₁ hy₁).symm⟩,
      ⟨ne_ab hx₂ hy₂, hx₂₃, ne_ab hx₂ hy₃, hx₁₂.symm⟩,
      ⟨(ne_ab hx₃ hy₂).symm, hy₂₃, (ne_ab hx₁ hy₂).symm⟩,
      ⟨ne_ab hx₃ hy₃, hx₁₃.symm⟩,
      ⟨(ne_ab hx₁ hy₃).symm, not_false, List.nodup_nil⟩⟩
  · simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
      Sym2.eq_iff, Subtype.mk.injEq, not_or, a₁, b₁, a₂, b₂, a₃, b₃]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact fun ⟨h, _⟩ => (ne_ab hx₁ hy₁ h).elim
    · exact fun ⟨h, _⟩ => (hx₁₂ h).elim
    · exact fun ⟨h, _⟩ => (hx₁₂ h).elim
    · exact fun ⟨_, h⟩ => (ne_ab hx₂ hy₁ h.symm).elim
    · exact fun ⟨h, _⟩ => (ne_ab hx₁ hy₂ h).elim
    · exact fun ⟨h, _⟩ => (hx₁₃ h).elim
    · exact fun ⟨h, _⟩ => (hx₁₃ h).elim
    · exact fun ⟨_, h⟩ => (ne_ab hx₃ hy₁ h.symm).elim
    · exact fun ⟨h, _⟩ => (ne_ab hx₁ hy₃ h).elim
    · exact fun ⟨_, h⟩ => (hy₁₃ h).elim

/-- Every complete graph on at least 4 vertices admits a 2-CIST-partition. -/
theorem hasCISTPartition_top_two {V : Type*} [Fintype V] (hn : 4 ≤ Fintype.card V) :
    HasCISTPartition (⊤ : SimpleGraph V) 2 := by
  classical
  have huniv_card : 2 ≤ (Finset.univ : Finset V).card := by
    rw [Finset.card_univ]
    omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq huniv_card
  obtain ⟨x₁, x₂, hx₁₂, rfl⟩ := Finset.card_eq_two.mp hScard
  let V₁ : Set V := ({x₁, x₂} : Finset V)
  let V₂ : Set V := V₁ᶜ
  have hTcard : 2 ≤ ((Finset.univ : Finset V) \ {x₁, x₂}).card := by
    rw [Finset.card_sdiff_of_subset hSsub, Finset.card_univ, Finset.card_pair hx₁₂]
    omega
  obtain ⟨T, hTsub, hTcard2⟩ := Finset.exists_subset_card_eq hTcard
  obtain ⟨y₁, y₂, hy₁₂, rfl⟩ := Finset.card_eq_two.mp hTcard2
  have hy₁V₂ : y₁ ∈ V₂ := by
    have := hTsub (Finset.mem_insert_self y₁ {y₂})
    simpa [V₂, V₁] using this
  have hy₂V₂ : y₂ ∈ V₂ := by
    have := hTsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y₂))
    simpa [V₂, V₁] using this
  have hx₁V₁ : x₁ ∈ V₁ := by simp [V₁]
  have hx₂V₁ : x₂ ∈ V₁ := by simp [V₁]
  have hdisj : Disjoint V₁ V₂ := disjoint_compl_right
  have huniv : V₁ ∪ V₂ = Set.univ := Set.union_compl_self V₁
  have hconn₁ : ((⊤ : SimpleGraph V).induce V₁).Connected := by
    rw [induce_top]
    have : Nonempty ↥V₁ := ⟨⟨x₁, hx₁V₁⟩⟩
    exact connected_top
  have hconn₂ : ((⊤ : SimpleGraph V).induce V₂).Connected := by
    rw [induce_top]
    have : Nonempty ↥V₂ := ⟨⟨y₁, hy₁V₂⟩⟩
    exact connected_top
  have ne_ab : ∀ {u v : V}, u ∈ V₁ → v ∈ V₂ → u ≠ v :=
    fun hu hv h => Set.disjoint_left.mp hdisj hu (h ▸ hv)
  have hconnB : (bipartiteCutGraph (⊤ : SimpleGraph V) V₁ V₂).Connected := by
    refine (connected_iff_exists_forall_reachable _).mpr
      ⟨⟨x₁, Set.mem_union_left V₂ hx₁V₁⟩, fun z => ?_⟩
    rcases z with ⟨z, hz⟩
    rcases (Set.mem_union z V₁ V₂).mp hz with hz₁ | hz₂
    · rcases eq_or_ne z x₁ with rfl | _
      · exact Reachable.refl _
      · have e₁ : (bipartiteCutGraph (⊤ : SimpleGraph V) V₁ V₂).Adj
            ⟨x₁, Set.mem_union_left V₂ hx₁V₁⟩ ⟨y₁, Set.mem_union_right V₁ hy₁V₂⟩ :=
          ⟨ne_ab hx₁V₁ hy₁V₂, .inl ⟨hx₁V₁, hy₁V₂⟩⟩
        have e₂ : (bipartiteCutGraph (⊤ : SimpleGraph V) V₁ V₂).Adj
            ⟨y₁, Set.mem_union_right V₁ hy₁V₂⟩ ⟨z, hz⟩ :=
          ⟨(ne_ab hz₁ hy₁V₂).symm, .inr ⟨hy₁V₂, hz₁⟩⟩
        exact e₁.reachable.trans e₂.reachable
    · have e₁ : (bipartiteCutGraph (⊤ : SimpleGraph V) V₁ V₂).Adj
          ⟨x₁, Set.mem_union_left V₂ hx₁V₁⟩ ⟨z, hz⟩ :=
        ⟨ne_ab hx₁V₁ hz₂, .inl ⟨hx₁V₁, hz₂⟩⟩
      exact e₁.reachable
  obtain ⟨c, hc⟩ := exists_fourCycle_bipartiteCutGraph (G := ⊤) hdisj
    hx₁V₁ hx₂V₁ hx₁₂ hy₁V₂ hy₂V₂ hy₁₂
    (ne_ab hx₁V₁ hy₁V₂)
    (ne_ab hx₂V₁ hy₁V₂).symm
    (ne_ab hx₂V₁ hy₂V₂)
    (ne_ab hx₁V₁ hy₂V₂).symm
  exact hasCISTPartition_two_of_connected_of_exists_cycle hdisj huniv hconn₁ hconn₂ hconnB
    ⟨⟨x₁, Set.mem_union_left V₂ hx₁V₁⟩, c, hc⟩

/-! ### Degree-sum invariants $\sigma_2(G)$ and $\mu_2(G)$ -/

/-- Minimum degree sum $\sigma_2(G) \in \mathbb{N}_\infty$ over all pairs of distinct non-adjacent
vertices in `G`, taking the value `⊤` ($+\infty$) when `G` is complete. -/
noncomputable def sigmaTwo {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ℕ∞ :=
  ⨅ (u : V) (v : V) (_ : u ≠ v) (_ : ¬ G.Adj u v), ((G.degree u + G.degree v : ℕ) : ℕ∞)

theorem sigmaTwo_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    sigmaTwo G =
      ⨅ (u : V) (v : V) (_ : u ≠ v) (_ : ¬ G.Adj u v), ((G.degree u + G.degree v : ℕ) : ℕ∞) :=
  rfl

/-- Minimum degree sum $\mu_2(G) \in \mathbb{N}_\infty$ over all pairs of vertices at distance `2`
in `G`, taking the value `⊤` ($+\infty$) when no distance-`2` pair exists. -/
noncomputable def muTwo {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ℕ∞ :=
  ⨅ (u : V) (v : V) (_ : G.edist u v = 2), ((G.degree u + G.degree v : ℕ) : ℕ∞)

theorem muTwo_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    muTwo G = ⨅ (u : V) (v : V) (_ : G.edist u v = 2), ((G.degree u + G.degree v : ℕ) : ℕ∞) :=
  rfl

@[simp, grind =]
theorem le_sigmaTwo_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} :
    (k : ℕ∞) ≤ sigmaTwo G ↔ ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → k ≤ G.degree u + G.degree v := by
  simp only [sigmaTwo, le_iInf_iff]
  norm_cast

@[simp, grind =]
theorem le_muTwo_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} :
    (k : ℕ∞) ≤ muTwo G ↔ ∀ ⦃u v : V⦄, G.edist u v = 2 → k ≤ G.degree u + G.degree v := by
  simp only [muTwo, le_iInf_iff]
  norm_cast

/-- Distance-two characterization in terms of an explicit common neighbor. -/
theorem edist_eq_two_iff_exists_common_neighbor {V : Type*} {G : SimpleGraph V} {u v : V} :
    G.edist u v = 2 ↔ u ≠ v ∧ ¬ G.Adj u v ∧ ∃ w, G.Adj u w ∧ G.Adj w v := by
  rw [G.edist_eq_two_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  simp only [Set.Nonempty, mem_commonNeighbors, adj_comm (G := G) (u := v)]

theorem sigmaTwo_le_muTwo {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    sigmaTwo G ≤ muTwo G := by
  refine le_iInf₂ fun u v => le_iInf fun huv => ?_
  obtain ⟨hne, hnadj, _⟩ := G.edist_eq_two_iff.mp huv
  exact iInf₂_le_of_le u v (iInf₂_le hne hnadj)

@[simp, grind =]
theorem sigmaTwo_eq_top_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] :
    sigmaTwo G = ⊤ ↔ G = ⊤ := by
  simp only [sigmaTwo, iInf_eq_top, ENat.natCast_ne_top, imp_false, not_not]
  refine ⟨fun h => ?_, fun h u v hne => by subst h; exact hne⟩
  ext u v
  exact ⟨fun hadj => G.ne_of_adj hadj, fun hne => h u v hne⟩

theorem muTwo_eq_top_of_eq_top {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G = ⊤) : muTwo G = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← sigmaTwo_eq_top_iff.mpr hG]
  exact sigmaTwo_le_muTwo G

/-- Every connected non-complete graph contains a pair of vertices at distance `2`. -/
theorem exists_edist_eq_two_of_connected_of_ne_top {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (hne : G ≠ ⊤) : ∃ u v : V, G.edist u v = 2 := by
  have hex : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
    by_contra! hall
    apply hne
    ext u v
    exact ⟨fun h => G.ne_of_adj h, fun h => hall u v h⟩
  obtain ⟨u, v, huv, hnadj⟩ := hex
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_edist u v
  cases p with
  | nil => exact (huv rfl).elim
  | @cons _ w _ hadj₁ q₁ =>
    cases q₁ with
    | nil => exact (hnadj hadj₁).elim
    | @cons _ z _ hadj₂ q₂ =>
      refine ⟨u, z, G.edist_eq_two_iff.mpr ⟨?_, ?_, w, hadj₁, hadj₂.symm⟩⟩
      · rintro rfl
        have hle : G.edist u v ≤ q₂.length := q₂.edist_le
        rw [← hp] at hle
        have hle' : (Walk.cons hadj₁ (Walk.cons hadj₂ q₂)).length ≤ q₂.length :=
          Nat.cast_le.mp hle
        simp at hle'
      · intro hadj_uz
        have hle : G.edist u v ≤ (Walk.cons hadj_uz q₂).length :=
          (Walk.cons hadj_uz q₂).edist_le
        rw [← hp] at hle
        have hle' :
            (Walk.cons hadj₁ (Walk.cons hadj₂ q₂)).length ≤ (Walk.cons hadj_uz q₂).length :=
          Nat.cast_le.mp hle
        simp at hle'

theorem muTwo_eq_top_iff_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) :
    muTwo G = ⊤ ↔ G = ⊤ := by
  refine ⟨fun h => ?_, muTwo_eq_top_of_eq_top⟩
  by_contra hne
  obtain ⟨u, v, huv⟩ := exists_edist_eq_two_of_connected_of_ne_top hconn hne
  simp only [muTwo, iInf_eq_top, ENat.natCast_ne_top] at h
  exact h u v huv

theorem sigmaTwo_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {G' : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel G'.Adj] (φ : G ≃g G') :
    sigmaTwo G = sigmaTwo G' := by
  apply le_antisymm
  · refine le_iInf₂ fun w₁ w₂ => le_iInf₂ fun hne hnadj => ?_
    have hne' : φ.symm w₁ ≠ φ.symm w₂ := φ.symm.injective.ne hne
    have hnadj' : ¬ G.Adj (φ.symm w₁) (φ.symm w₂) := by
      simpa [φ.symm.map_rel_iff] using hnadj
    refine (iInf₂_le_of_le (φ.symm w₁) (φ.symm w₂) (iInf₂_le hne' hnadj')).trans ?_
    simp [φ.symm.degree_eq]
  · refine le_iInf₂ fun u₁ u₂ => le_iInf₂ fun hne hnadj => ?_
    have hne' : φ u₁ ≠ φ u₂ := φ.injective.ne hne
    have hnadj' : ¬ G'.Adj (φ u₁) (φ u₂) := by
      simpa [φ.map_rel_iff] using hnadj
    refine (iInf₂_le_of_le (φ u₁) (φ u₂) (iInf₂_le hne' hnadj')).trans ?_
    simp [φ.degree_eq]

theorem muTwo_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {G' : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel G'.Adj] (φ : G ≃g G') :
    muTwo G = muTwo G' := by
  apply le_antisymm
  · refine le_iInf₂ fun w₁ w₂ => le_iInf fun hd => ?_
    have hd' : G.edist (φ.symm w₁) (φ.symm w₂) = 2 := by
      rw [← φ.edist_eq, φ.apply_symm_apply, φ.apply_symm_apply, hd]
    refine (iInf₂_le_of_le (φ.symm w₁) (φ.symm w₂) (iInf_le _ hd')).trans ?_
    simp [φ.symm.degree_eq]
  · refine le_iInf₂ fun u₁ u₂ => le_iInf fun hd => ?_
    have hd' : G'.edist (φ u₁) (φ u₂) = 2 := by rw [φ.edist_eq, hd]
    refine (iInf₂_le_of_le (φ u₁) (φ u₂) (iInf_le _ hd')).trans ?_
    simp [φ.degree_eq]

/-! ### Wedge of complete graphs (`wedgeComplete`) -/

/-- The graph obtained from two disjoint cliques $K_s$ and $K_t$ by adding a universal apex vertex
`Sum.inl ()` adjacent to every vertex of $K_s \cup K_t$. -/
def wedgeComplete (s t : ℕ) : SimpleGraph (Unit ⊕ Fin s ⊕ Fin t) where
  Adj u v :=
    match u, v with
    | .inl _, .inl _ => False
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
    | .inr (.inl i), .inr (.inl j) => i ≠ j
    | .inr (.inl _), .inr (.inr _) => False
    | .inr (.inr _), .inr (.inl _) => False
    | .inr (.inr i), .inr (.inr j) => i ≠ j
  symm := ⟨fun u v => by
    rcases u with _ | (_ | _) <;> rcases v with _ | (_ | _) <;> simp [ne_comm]⟩
  loopless := ⟨by rintro (_ | (_ | _)) <;> simp⟩

theorem wedgeComplete_def (s t : ℕ) :
    (wedgeComplete s t).Adj =
      fun u v =>
        match u, v with
        | .inl _, .inl _ => False
        | .inl _, .inr _ => True
        | .inr _, .inl _ => True
        | .inr (.inl i), .inr (.inl j) => i ≠ j
        | .inr (.inl _), .inr (.inr _) => False
        | .inr (.inr _), .inr (.inl _) => False
        | .inr (.inr i), .inr (.inr j) => i ≠ j :=
  rfl

theorem wedgeComplete_adj_inl_inl (s t : ℕ) (u v : Unit) :
    ¬ (wedgeComplete s t).Adj (.inl u) (.inl v) :=
  id

@[simp]
theorem wedgeComplete_adj_inl_inr (s t : ℕ) (u : Unit) (v : Fin s ⊕ Fin t) :
    (wedgeComplete s t).Adj (.inl u) (.inr v) :=
  trivial

@[simp]
theorem wedgeComplete_adj_inr_inl (s t : ℕ) (u : Fin s ⊕ Fin t) (v : Unit) :
    (wedgeComplete s t).Adj (.inr u) (.inl v) :=
  trivial

@[simp, grind =]
theorem wedgeComplete_adj_left_left (s t : ℕ) (i j : Fin s) :
    (wedgeComplete s t).Adj (.inr (.inl i)) (.inr (.inl j)) ↔ i ≠ j :=
  Iff.rfl

@[simp]
theorem wedgeComplete_adj_left_right (s t : ℕ) (i : Fin s) (j : Fin t) :
    ¬ (wedgeComplete s t).Adj (.inr (.inl i)) (.inr (.inr j)) :=
  id

@[simp]
theorem wedgeComplete_adj_right_left (s t : ℕ) (i : Fin t) (j : Fin s) :
    ¬ (wedgeComplete s t).Adj (.inr (.inr i)) (.inr (.inl j)) :=
  id

@[simp, grind =]
theorem wedgeComplete_adj_right_right (s t : ℕ) (i j : Fin t) :
    (wedgeComplete s t).Adj (.inr (.inr i)) (.inr (.inr j)) ↔ i ≠ j :=
  Iff.rfl

theorem wedgeComplete_adj (s t : ℕ) (u v : Unit ⊕ Fin s ⊕ Fin t) :
    (wedgeComplete s t).Adj u v ↔
      (∃ a b, u = .inl a ∧ v = .inr b) ∨
      (∃ a b, u = .inr a ∧ v = .inl b) ∨
      (∃ i j : Fin s, i ≠ j ∧ u = .inr (.inl i) ∧ v = .inr (.inl j)) ∨
      (∃ i j : Fin t, i ≠ j ∧ u = .inr (.inr i) ∧ v = .inr (.inr j)) := by
  rcases u with ⟨⟩ | (i | i) <;> rcases v with ⟨⟩ | (j | j) <;> simp [wedgeComplete]

instance instDecidableRelWedgeCompleteAdj (s t : ℕ) :
    DecidableRel (wedgeComplete s t).Adj := by
  intro u v
  rcases u with ⟨⟩ | (i | i) <;> rcases v with ⟨⟩ | (j | j) <;>
    dsimp [wedgeComplete] <;> infer_instance

end Papers.arxiv_2502_11522
