module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangshuai Dong, Tingzeng Wu, HongJian Lai,
   "Hook immanantal equalities for linear combination matrices of (di)graphs and their
   applications", arXiv:2508.17743v1, https://arxiv.org/abs/2508.17743v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphCurvature.SimpleCycle
public import Papers.arxiv_2508_17743.GraphMatrices

/-!
# Undirected Simple Cycle Vertex Sets, Edge Deletions, and Permutation-Cycle Fibers

This module bridges unoriented simple cycles `SimpleGraph.SimpleCycle` with permutation cycles in
`Equiv.Perm V`, establishing the vertex-set API `simpleCycleVerts`, the edge-deletion bijection
across `G.deleteEdges {s(u, v)}` (`deleteEdgeSimpleCycleEquiv` and
`sum_allSimpleCycles_through_eq_deleteEdges_add`), and the exact 2-to-1 fiber correspondence
between `permCyclesThrough G v S` and unoriented simple cycles passing through `v` disjoint from
`S` (`sum_permCyclesThrough_eq_two_mul_sum_simpleCycles`).

## Main declarations

- **Vertex sets of unoriented simple cycles**:
  `simpleCycleVerts`, `simpleCycleVerts_def`, `mem_simpleCycleVerts_iff`,
  `mem_simpleCycleVerts_of_mem_edges`, `simpleCycleVerts_ofWalk_eq_toFinset`,
  `card_simpleCycleVerts_eq_length`, and `three_le_card_simpleCycleVerts`.
- **Edge deletion on simple cycles**:
  `isSimpleCycleEdgeSet_deleteEdges`, `isSimpleCycleEdgeSet_of_deleteEdges`,
  `deleteEdgeSimpleCycleEquiv`, `sum_allSimpleCycles_through_eq_deleteEdges_add`, and
  `sum_allSimpleCycles_through_disjoint_eq_deleteEdges`.
- **Permutation cycles and exact 2-to-1 cycle fiber**:
  `isSimpleCycleEdgeSet_image_perm`, `simpleCycleOfPerm`, `permCyclesThrough`,
  `permCyclesThrough_def`, `mem_permCyclesThrough_iff`, `inv_mem_permCyclesThrough`,
  `inv_ne_self_of_mem_permCyclesThrough`, `exists_pair_permCyclesThrough_eq_edges`,
  `sum_permCyclesThrough_eq_two_mul_sum_simpleCycles`, and `exists_permCyclesThrough_nontrivial`.

## Source correspondence

Corresponds to the undirected cycle enumeration and edge-deletion splitting infrastructure in
Section 3 (`\label{thm1.1}`,
`\label{equ3.6}`–`\label{equ3.8}`) of `arXiv:2508.17743v1` under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2508_17743

open SimpleGraph

/-! ### Vertex Sets of Unoriented Simple Cycles -/

section Verts

variable {V : Type*} {G : SimpleGraph V}

/-- Finite vertex set of an unoriented simple cycle `γ`, formed by taking the union of endpoints
of all edges in `γ.edges`. -/
def simpleCycleVerts [DecidableEq V] (γ : G.SimpleCycle) : Finset V :=
  γ.edges.biUnion Sym2.toFinset

/-- Definitional unfolding of `simpleCycleVerts`. -/
theorem simpleCycleVerts_def [DecidableEq V] (γ : G.SimpleCycle) :
    simpleCycleVerts γ = γ.edges.biUnion Sym2.toFinset := by
  rfl

/-- A vertex belongs to `simpleCycleVerts γ` if and only if it lies in some edge of `γ`. -/
@[simp, grind =]
theorem mem_simpleCycleVerts_iff [DecidableEq V] (γ : G.SimpleCycle) (v : V) :
    v ∈ simpleCycleVerts γ ↔ ∃ e ∈ γ.edges, v ∈ e := by
  rw [simpleCycleVerts_def, Finset.mem_biUnion]
  simp only [Sym2.mem_toFinset]

/-- Any vertex incident to an edge of `γ` belongs to `simpleCycleVerts γ`. -/
theorem mem_simpleCycleVerts_of_mem_edges [DecidableEq V] {γ : G.SimpleCycle} {e : Sym2 V}
    {v : V} (he : e ∈ γ.edges) (hv : v ∈ e) : v ∈ simpleCycleVerts γ :=
  (mem_simpleCycleVerts_iff γ v).mpr ⟨e, he, hv⟩

/-- For a closed cycle walk `c`, the vertex set of `SimpleCycle.ofWalk c hc` equals
`c.support.toFinset`. -/
theorem simpleCycleVerts_ofWalk_eq_toFinset [DecidableEq V] {u : V} (c : G.Walk u u)
    (hc : c.IsCycle) :
    simpleCycleVerts (SimpleCycle.ofWalk c hc) = c.support.toFinset := by
  ext v
  rw [mem_simpleCycleVerts_iff, List.mem_toFinset,
    Walk.mem_support_iff_exists_mem_edges_of_not_nil hc.not_nil]
  simp only [SimpleCycle.mem_edges_ofWalk_iff]

/-- The number of vertices of an unoriented simple cycle equals its length. -/
@[simp, grind =]
theorem card_simpleCycleVerts_eq_length [DecidableEq V] (γ : G.SimpleCycle) :
    (simpleCycleVerts γ).card = γ.length := by
  obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  rw [simpleCycleVerts_ofWalk_eq_toFinset, SimpleCycle.length_ofWalk]
  have hcons : u :: c.support.tail = c.support := by
    conv_rhs => rw [← List.cons_head_tail c.support_ne_nil, c.head_support]
  rw [← hcons, List.toFinset_cons,
    Finset.insert_eq_of_mem (List.mem_toFinset.mpr (c.end_mem_tail_support hc.not_nil)),
    List.toFinset_card_of_nodup hc.support_nodup, List.length_tail, c.length_support,
    Nat.add_sub_cancel]

/-- Every unoriented simple cycle has at least three vertices. -/
theorem three_le_card_simpleCycleVerts [DecidableEq V] (γ : G.SimpleCycle) :
    3 ≤ (simpleCycleVerts γ).card := by
  rw [card_simpleCycleVerts_eq_length]
  exact γ.three_le_length

end Verts

/-! ### Edge-Deletion Bijection and Cycle-Sum Splitting -/

section DeleteEdgeEquiv

variable {V : Type*}

/-- The edge set of a simple cycle of `G` avoiding `e` is a simple-cycle edge set in
`G.deleteEdges {e}`. -/
theorem isSimpleCycleEdgeSet_deleteEdges {G : SimpleGraph V} {e : Sym2 V}
    {γ : G.SimpleCycle} (he : e ∉ γ.edges) :
    (G.deleteEdges {e}).IsSimpleCycleEdgeSet γ.edges := by
  obtain ⟨u, w, hw, rfl⟩ := γ.exists_ofWalk_eq
  have hnot : e ∉ w.edges := fun h ↦ he ((SimpleCycle.mem_edges_ofWalk_iff w hw e).mpr h)
  refine ⟨u, w.toDeleteEdge e hnot, hw.toDeleteEdges G {e} _, fun x ↦ ?_⟩
  rw [SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_transfer]

/-- Every simple cycle of `G.deleteEdges {e}` has edge set avoiding `e` that is also a
simple-cycle edge set in `G`. -/
theorem isSimpleCycleEdgeSet_of_deleteEdges {G : SimpleGraph V} {e : Sym2 V}
    (γ' : (G.deleteEdges {e}).SimpleCycle) :
    G.IsSimpleCycleEdgeSet γ'.edges ∧ e ∉ γ'.edges := by
  have hnot : e ∉ γ'.edges := fun he ↦ by
    have hmem := γ'.edges_subset_edgeSet he
    rw [edgeSet_deleteEdges] at hmem
    exact hmem.2 (Set.mem_singleton e)
  refine ⟨?_, hnot⟩
  obtain ⟨u, w', hw', rfl⟩ := γ'.exists_ofWalk_eq
  refine ⟨u, w'.mapLe (G.deleteEdges_le {e}), hw'.mapLe (G.deleteEdges_le {e}), fun x ↦ ?_⟩
  rw [SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_mapLe_eq_edges]

/-- Canonical equivalence between unoriented simple cycles of `G` avoiding an edge `e` and
unoriented simple cycles of `G.deleteEdges {e}`, preserving edge sets, vertex sets, and
lengths. -/
def deleteEdgeSimpleCycleEquiv (G : SimpleGraph V) (e : Sym2 V) :
    {γ : G.SimpleCycle // e ∉ γ.edges} ≃ (G.deleteEdges {e}).SimpleCycle where
  toFun γ := ⟨γ.1.edges, isSimpleCycleEdgeSet_deleteEdges γ.2⟩
  invFun γ' := ⟨⟨γ'.edges, (isSimpleCycleEdgeSet_of_deleteEdges γ').1⟩,
    (isSimpleCycleEdgeSet_of_deleteEdges γ').2⟩
  left_inv _ := Subtype.ext <| SimpleCycle.ext rfl
  right_inv _ := SimpleCycle.ext rfl

/-- Deleting an edge preserves the edge set of an avoiding simple cycle. -/
@[simp, grind =]
theorem edges_deleteEdgeSimpleCycleEquiv (G : SimpleGraph V) (e : Sym2 V)
    (γ : {γ : G.SimpleCycle // e ∉ γ.edges}) :
    (deleteEdgeSimpleCycleEquiv G e γ).edges = γ.1.edges := by
  rfl

/-- Lifting a simple cycle from `G.deleteEdges {e}` to `G` preserves its edge set. -/
@[simp, grind =]
theorem edges_deleteEdgeSimpleCycleEquiv_symm (G : SimpleGraph V) (e : Sym2 V)
    (γ' : (G.deleteEdges {e}).SimpleCycle) :
    ((deleteEdgeSimpleCycleEquiv G e).symm γ').1.edges = γ'.edges := by
  rfl

/-- Deleting an edge preserves the vertex set of an avoiding simple cycle. -/
@[simp, grind =]
theorem simpleCycleVerts_deleteEdgeSimpleCycleEquiv [DecidableEq V] (G : SimpleGraph V)
    (e : Sym2 V) (γ : {γ : G.SimpleCycle // e ∉ γ.edges}) :
    simpleCycleVerts (deleteEdgeSimpleCycleEquiv G e γ) = simpleCycleVerts γ.1 := by
  rw [simpleCycleVerts_def, simpleCycleVerts_def, edges_deleteEdgeSimpleCycleEquiv]

/-- Lifting a simple cycle from `G.deleteEdges {e}` to `G` preserves its vertex set. -/
@[simp, grind =]
theorem simpleCycleVerts_deleteEdgeSimpleCycleEquiv_symm [DecidableEq V] (G : SimpleGraph V)
    (e : Sym2 V) (γ' : (G.deleteEdges {e}).SimpleCycle) :
    simpleCycleVerts ((deleteEdgeSimpleCycleEquiv G e).symm γ').1 = simpleCycleVerts γ' := by
  rw [simpleCycleVerts_def, simpleCycleVerts_def, edges_deleteEdgeSimpleCycleEquiv_symm]

/-- Deleting an edge preserves the length of an avoiding simple cycle. -/
@[simp, grind =]
theorem length_deleteEdgeSimpleCycleEquiv (G : SimpleGraph V) (e : Sym2 V)
    (γ : {γ : G.SimpleCycle // e ∉ γ.edges}) :
    (deleteEdgeSimpleCycleEquiv G e γ).length = γ.1.length := by
  rw [SimpleCycle.length_def, SimpleCycle.length_def, edges_deleteEdgeSimpleCycleEquiv]

/-- Lifting a simple cycle from `G.deleteEdges {e}` to `G` preserves its length. -/
@[simp, grind =]
theorem length_deleteEdgeSimpleCycleEquiv_symm (G : SimpleGraph V) (e : Sym2 V)
    (γ' : (G.deleteEdges {e}).SimpleCycle) :
    ((deleteEdgeSimpleCycleEquiv G e).symm γ').1.length = γ'.length := by
  rw [SimpleCycle.length_def, SimpleCycle.length_def, edges_deleteEdgeSimpleCycleEquiv_symm]

private theorem sum_allSimpleCycles_filter_not_mem_eq_deleteEdges (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] (e : Sym2 V) (P : Finset (Sym2 V) → Finset V → ℕ → Prop)
    [DecidablePred fun γ : G.SimpleCycle ↦ e ∉ γ.edges ∧ P γ.edges (simpleCycleVerts γ) γ.length]
    [DecidablePred fun γ' : (G.deleteEdges {e}).SimpleCycle ↦
      P γ'.edges (simpleCycleVerts γ') γ'.length]
    {M : Type*} [AddCommMonoid M] (f : Finset (Sym2 V) → Finset V → ℕ → M) :
    ∑ γ ∈ G.allSimpleCycles.filter
        (fun γ ↦ e ∉ γ.edges ∧ P γ.edges (simpleCycleVerts γ) γ.length),
        f γ.edges (simpleCycleVerts γ) γ.length =
      ∑ γ' ∈ (G.deleteEdges {e}).allSimpleCycles.filter
          (fun γ' ↦ P γ'.edges (simpleCycleVerts γ') γ'.length),
        f γ'.edges (simpleCycleVerts γ') γ'.length := by
  refine Finset.sum_bij
    (fun γ hγ ↦ deleteEdgeSimpleCycleEquiv G e ⟨γ, (Finset.mem_filter.mp hγ).2.1⟩)
    (fun γ hγ ↦ ?_) (fun γ₁ hγ₁ γ₂ hγ₂ heq ↦ ?_) (fun γ' hγ' ↦ ?_) (fun γ hγ ↦ ?_)
  · simp only [Finset.mem_filter, mem_allSimpleCycles, true_and,
      edges_deleteEdgeSimpleCycleEquiv, simpleCycleVerts_deleteEdgeSimpleCycleEquiv,
      length_deleteEdgeSimpleCycleEquiv] at hγ ⊢
    exact hγ.2
  · have := (deleteEdgeSimpleCycleEquiv G e).injective heq
    exact congrArg Subtype.val this
  · refine ⟨((deleteEdgeSimpleCycleEquiv G e).symm γ').1, ?_, ?_⟩
    · have hnot : e ∉ ((deleteEdgeSimpleCycleEquiv G e).symm γ').1.edges :=
        ((deleteEdgeSimpleCycleEquiv G e).symm γ').2
      simp only [Finset.mem_filter, mem_allSimpleCycles, true_and,
        edges_deleteEdgeSimpleCycleEquiv_symm, simpleCycleVerts_deleteEdgeSimpleCycleEquiv_symm,
        length_deleteEdgeSimpleCycleEquiv_symm] at hγ' ⊢
      exact ⟨hnot, hγ'⟩
    · simp
  · simp

/-- Splitting sums over unoriented simple cycles passing through `v` along membership of the edge
`s(u, v)`: cycles through `v` partition into cycles of `G.deleteEdges {s(u, v)}` through `v` and
cycles of `G` containing `s(u, v)`. -/
theorem sum_allSimpleCycles_through_eq_deleteEdges_add (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] (u v : V) {M : Type*} [AddCommMonoid M]
    (f : Finset (Sym2 V) → Finset V → ℕ → M) :
    ∑ γ ∈ G.allSimpleCycles.filter (fun γ ↦ v ∈ simpleCycleVerts γ),
        f γ.edges (simpleCycleVerts γ) γ.length =
      (∑ γ ∈ (G.deleteEdges {s(u, v)}).allSimpleCycles.filter (fun γ ↦ v ∈ simpleCycleVerts γ),
        f γ.edges (simpleCycleVerts γ) γ.length) +
        ∑ γ ∈ G.allSimpleCycles.filter (fun γ ↦ s(u, v) ∈ γ.edges),
          f γ.edges (simpleCycleVerts γ) γ.length := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (G.allSimpleCycles.filter fun γ ↦ v ∈ simpleCycleVerts γ) (fun γ ↦ s(u, v) ∈ γ.edges)
    (fun γ ↦ f γ.edges (simpleCycleVerts γ) γ.length)
  rw [← hsplit, add_comm]
  congr 1
  · have hfilt :
        (G.allSimpleCycles.filter (fun γ ↦ v ∈ simpleCycleVerts γ)).filter
            (fun γ ↦ s(u, v) ∉ γ.edges) =
          G.allSimpleCycles.filter (fun γ ↦ s(u, v) ∉ γ.edges ∧ v ∈ simpleCycleVerts γ) := by
      ext γ
      simp only [Finset.mem_filter, mem_allSimpleCycles, true_and]
      tauto
    rw [hfilt]
    exact sum_allSimpleCycles_filter_not_mem_eq_deleteEdges G s(u, v)
      (fun _ verts _ ↦ v ∈ verts) f
  · congr 1
    ext γ
    simp only [Finset.mem_filter, mem_allSimpleCycles, true_and, and_iff_right_iff_imp]
    intro he
    exact mem_simpleCycleVerts_of_mem_edges he (Sym2.mem_mk_right u v)

/-- If `u ∈ S`, deleting `s(u, v)` leaves the sum over unoriented simple cycles passing through
`v` and disjoint from `S` unchanged. -/
theorem sum_allSimpleCycles_through_disjoint_eq_deleteEdges (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] {u v : V} {S : Finset V} (hu : u ∈ S) {M : Type*} [AddCommMonoid M]
    (f : Finset (Sym2 V) → Finset V → ℕ → M) :
    ∑ γ ∈ G.allSimpleCycles.filter
        (fun γ ↦ v ∈ simpleCycleVerts γ ∧ Disjoint (simpleCycleVerts γ) S),
        f γ.edges (simpleCycleVerts γ) γ.length =
      ∑ γ ∈ (G.deleteEdges {s(u, v)}).allSimpleCycles.filter
          (fun γ ↦ v ∈ simpleCycleVerts γ ∧ Disjoint (simpleCycleVerts γ) S),
        f γ.edges (simpleCycleVerts γ) γ.length := by
  classical
  have hfilt :
      G.allSimpleCycles.filter
          (fun γ ↦ v ∈ simpleCycleVerts γ ∧ Disjoint (simpleCycleVerts γ) S) =
        G.allSimpleCycles.filter
          (fun γ ↦ s(u, v) ∉ γ.edges ∧
            (v ∈ simpleCycleVerts γ ∧ Disjoint (simpleCycleVerts γ) S)) := by
    ext γ
    simp only [Finset.mem_filter, mem_allSimpleCycles, true_and]
    refine ⟨fun h ↦ ⟨fun he ↦ ?_, h⟩, And.right⟩
    exact Finset.disjoint_left.mp h.2
      (mem_simpleCycleVerts_of_mem_edges he (Sym2.mem_mk_left u v)) hu
  rw [hfilt]
  exact sum_allSimpleCycles_filter_not_mem_eq_deleteEdges G s(u, v)
    (fun _ verts _ ↦ v ∈ verts ∧ Disjoint verts S) f

end DeleteEdgeEquiv

/-! ### Permutation Cycles and Exact 2-to-1 Simple-Cycle Fiber -/

section PermToCycle

variable {V : Type*} {G : SimpleGraph V}

private theorem perm_toList_length_eq [Fintype V] [DecidableEq V] {c : Equiv.Perm V}
    (hc : c.IsCycle) {a : V} (ha : a ∈ c.support) :
    (c.toList a).length = c.support.card := by
  rw [Equiv.Perm.length_toList, hc.cycleOf_eq (Equiv.Perm.mem_support.mp ha)]

private theorem perm_pow_card_support_eq_one [Fintype V] [DecidableEq V] {c : Equiv.Perm V}
    (hc : c.IsCycle) : c ^ c.support.card = 1 := by
  rw [← hc.orderOf, pow_orderOf_eq_one]

private theorem perm_toList_isChain_adj [Fintype V] [DecidableEq V] {c : Equiv.Perm V}
    (hc : c.IsCycle) (hadj : ∀ x ∈ c.support, G.Adj x (c x)) {a : V} (ha : a ∈ c.support) :
    (c.toList a ++ [a]).IsChain G.Adj := by
  rw [List.isChain_iff_getElem]
  intro i hi
  have hl_len : (c.toList a).length = c.support.card := perm_toList_length_eq hc ha
  have hi_lt : i < (c.toList a).length := by simpa using hi
  rw [List.getElem_append_left hi_lt, Equiv.Perm.getElem_toList c a i hi_lt]
  have hmem : (c ^ i) a ∈ c.support := Equiv.Perm.pow_apply_mem_support.mpr ha
  by_cases hi1 : i + 1 < (c.toList a).length
  · rw [List.getElem_append_left hi1, Equiv.Perm.getElem_toList c a (i + 1) hi1, pow_succ',
      Equiv.Perm.coe_mul, Function.comp_apply]
    exact hadj _ hmem
  · have hieq : i + 1 = c.support.card := by omega
    have hlast : (c.toList a ++ [a])[i + 1]'hi = a := by
      rw [List.getElem_append_right (by omega)]
      simp
    have hnext : c ((c ^ i) a) = a := by
      rw [← Function.comp_apply (f := c), ← Equiv.Perm.coe_mul, ← pow_succ', hieq,
        perm_pow_card_support_eq_one hc, Equiv.Perm.coe_one, id_eq]
    have hstep : (c.toList a ++ [a])[i + 1]'hi = c ((c ^ i) a) := hlast.trans hnext.symm
    rw [hstep]
    exact hadj _ hmem

private noncomputable def permWalk [Fintype V] [DecidableEq V] {c : Equiv.Perm V}
    (hc : c.IsCycle) (hadj : ∀ x ∈ c.support, G.Adj x (c x)) {a : V} (ha : a ∈ c.support) :
    G.Walk a a :=
  have hne : c.toList a ++ [a] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  have hl_ne : c.toList a ≠ [] := fun h ↦ by
    have hpos := Equiv.Perm.length_toList_pos_of_mem_support c a ha
    simp [h] at hpos
  have hhead : (c.toList a ++ [a]).head hne = a := by
    rw [List.head_append_of_ne_nil hl_ne, List.head_eq_getElem_zero,
      Equiv.Perm.toList_getElem_zero c a ha]
  have hlast : (c.toList a ++ [a]).getLast hne = a := List.getLast_append_singleton (c.toList a)
  (Walk.ofSupport (c.toList a ++ [a]) hne (perm_toList_isChain_adj hc hadj ha)).copy hhead hlast

private theorem permWalk_support [Fintype V] [DecidableEq V] {c : Equiv.Perm V}
    (hc : c.IsCycle) (hadj : ∀ x ∈ c.support, G.Adj x (c x)) {a : V} (ha : a ∈ c.support) :
    (permWalk hc hadj ha).support = c.toList a ++ [a] := by
  simp [permWalk, Walk.support_copy, Walk.support_ofSupport]

private theorem permWalk_length [Fintype V] [DecidableEq V] {c : Equiv.Perm V}
    (hc : c.IsCycle) (hadj : ∀ x ∈ c.support, G.Adj x (c x)) {a : V} (ha : a ∈ c.support) :
    (permWalk hc hadj ha).length = c.support.card := by
  have hlen := (permWalk hc hadj ha).length_support
  rw [permWalk_support, List.length_append, List.length_singleton, perm_toList_length_eq hc ha]
    at hlen
  omega

private theorem permWalk_isCycle [Fintype V] [DecidableEq V] {c : Equiv.Perm V}
    (hc : c.IsCycle) (hcard : 3 ≤ c.support.card) (hadj : ∀ x ∈ c.support, G.Adj x (c x))
    {a : V} (ha : a ∈ c.support) :
    (permWalk hc hadj ha).IsCycle := by
  rw [Walk.isCycle_iff_isPath_dropLast_and_le_length]
  have hlen : (permWalk hc hadj ha).length = c.support.card := permWalk_length hc hadj ha
  have hnot : ¬ (permWalk hc hadj ha).Nil :=
    Walk.not_nil_iff_lt_length.mpr (by omega)
  refine ⟨?_, by omega⟩
  rw [Walk.isPath_def, Walk.support_dropLast hnot, permWalk_support, List.dropLast_concat]
  exact c.nodup_toList a

private theorem perm_pow_mod_card_support [Fintype V] [DecidableEq V] {c : Equiv.Perm V}
    (hc : c.IsCycle) (k : ℕ) : c ^ (k % c.support.card) = c ^ k := by
  have hmod : c.support.card * (k / c.support.card) + k % c.support.card = k :=
    Nat.div_add_mod k c.support.card
  conv_rhs => rw [← hmod, pow_add, pow_mul, perm_pow_card_support_eq_one hc, one_pow, one_mul]

private theorem mem_edges_permWalk_iff [Fintype V] [DecidableEq V] {c : Equiv.Perm V}
    (hc : c.IsCycle) (hadj : ∀ x ∈ c.support, G.Adj x (c x)) {a : V} (ha : a ∈ c.support)
    (e : Sym2 V) :
    e ∈ (permWalk hc hadj ha).edges ↔ e ∈ c.support.image (fun x ↦ s(x, c x)) := by
  let w := permWalk hc hadj ha
  have hw_len : w.length = c.support.card := permWalk_length hc hadj ha
  have hl_len : (c.toList a).length = c.support.card := perm_toList_length_eq hc ha
  have hw_elen : w.edges.length = c.support.card := by rw [Walk.length_edges, hw_len]
  have hget : ∀ i : ℕ, (hi : i < c.support.card) →
      w.edges[i]'(hw_elen ▸ hi) = s((c ^ i) a, c ((c ^ i) a)) := by
    intro i hi
    have hi_e : i < w.edges.length := hw_elen ▸ hi
    rw [Walk.getElem_edges hi_e]
    have hvi : w.getVert i = (c ^ i) a := by
      rw [Walk.getVert_eq_support_getElem _ (by omega)]
      simp only [w, permWalk_support,
        List.getElem_append_left (by omega : i < (c.toList a).length)]
      exact Equiv.Perm.getElem_toList c a i (by omega)
    have hvi1 : w.getVert (i + 1) = c ((c ^ i) a) := by
      rw [Walk.getVert_eq_support_getElem _ (by omega)]
      simp only [w, permWalk_support]
      by_cases hi1 : i + 1 < (c.toList a).length
      · rw [List.getElem_append_left hi1, Equiv.Perm.getElem_toList c a (i + 1) hi1, pow_succ',
          Equiv.Perm.coe_mul, Function.comp_apply]
      · have hieq : i + 1 = c.support.card := by omega
        rw [List.getElem_append_right (by omega)]
        simp only [List.getElem_singleton]
        rw [← Function.comp_apply (f := c), ← Equiv.Perm.coe_mul, ← pow_succ', hieq,
          perm_pow_card_support_eq_one hc, Equiv.Perm.coe_one, id_eq]
    rw [hvi, hvi1]
  rw [List.mem_iff_getElem, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi' : i < c.support.card := hw_elen ▸ hi
    exact ⟨(c ^ i) a, Equiv.Perm.pow_apply_mem_support.mpr ha, (hget i hi').symm⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨k, hk⟩ :=
      hc.exists_pow_eq (Equiv.Perm.mem_support.mp ha) (Equiv.Perm.mem_support.mp hx)
    have hpos : 0 < c.support.card := Finset.card_pos.mpr ⟨a, ha⟩
    let i := k % c.support.card
    have hi : i < c.support.card := Nat.mod_lt k hpos
    refine ⟨i, hw_elen ▸ hi, ?_⟩
    rw [hget i hi, show (c ^ i) a = x by simpa [i, perm_pow_mod_card_support hc k] using hk]

/-- The unordered edge set `c.support.image (fun x ↦ s(x, c x))` of any permutation cycle `c` of
length at least `3` whose steps are edges of `G` satisfies `G.IsSimpleCycleEdgeSet`. -/
theorem isSimpleCycleEdgeSet_image_perm [Fintype V] [DecidableEq V] {c : Equiv.Perm V}
    (hc : c.IsCycle) (hcard : 3 ≤ c.support.card) (hadj : ∀ x ∈ c.support, G.Adj x (c x)) :
    G.IsSimpleCycleEdgeSet (c.support.image fun x ↦ s(x, c x)) := by
  obtain ⟨a, ha⟩ := hc.nonempty_support
  exact ⟨a, permWalk hc hadj ha, permWalk_isCycle hc hcard hadj ha,
    fun e ↦ (mem_edges_permWalk_iff hc hadj ha e).symm⟩

/-- Unoriented `G.SimpleCycle` induced by a permutation cycle `c : Equiv.Perm V` of length at
least `3` whose steps are edges of `G`. -/
def simpleCycleOfPerm [Fintype V] [DecidableEq V] {c : Equiv.Perm V}
    (hc : c.IsCycle) (hcard : 3 ≤ c.support.card)
    (hadj : ∀ x ∈ c.support, G.Adj x (c x)) : G.SimpleCycle :=
  ⟨c.support.image fun x ↦ s(x, c x), isSimpleCycleEdgeSet_image_perm hc hcard hadj⟩

/-- The edge set of `simpleCycleOfPerm` is `c.support.image (fun x ↦ s(x, c x))`. -/
@[simp, grind =]
theorem edges_simpleCycleOfPerm [Fintype V] [DecidableEq V] {c : Equiv.Perm V}
    (hc : c.IsCycle) (hcard : 3 ≤ c.support.card) (hadj : ∀ x ∈ c.support, G.Adj x (c x)) :
    (simpleCycleOfPerm hc hcard hadj).edges = c.support.image fun x ↦ s(x, c x) := by
  rfl

/-- The vertex set of `simpleCycleOfPerm` equals `c.support`. -/
@[simp, grind =]
theorem simpleCycleVerts_simpleCycleOfPerm [Fintype V] [DecidableEq V] {c : Equiv.Perm V}
    (hc : c.IsCycle) (hcard : 3 ≤ c.support.card) (hadj : ∀ x ∈ c.support, G.Adj x (c x)) :
    simpleCycleVerts (simpleCycleOfPerm hc hcard hadj) = c.support := by
  ext x
  rw [mem_simpleCycleVerts_iff, edges_simpleCycleOfPerm]
  constructor
  · rintro ⟨e, he, hxe⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he
    rcases Sym2.mem_iff.mp hxe with rfl | rfl
    · exact hy
    · exact Equiv.Perm.apply_mem_support.mpr hy
  · intro hx
    exact ⟨s(x, c x), Finset.mem_image_of_mem _ hx, Sym2.mem_mk_left x (c x)⟩

/-- The length of `simpleCycleOfPerm` equals `c.support.card`. -/
@[simp, grind =]
theorem length_simpleCycleOfPerm [Fintype V] [DecidableEq V] {c : Equiv.Perm V}
    (hc : c.IsCycle) (hcard : 3 ≤ c.support.card) (hadj : ∀ x ∈ c.support, G.Adj x (c x)) :
    (simpleCycleOfPerm hc hcard hadj).length = c.support.card := by
  rw [← card_simpleCycleVerts_eq_length, simpleCycleVerts_simpleCycleOfPerm]

private theorem inv_mem_support_of_mem_support [Fintype V] [DecidableEq V] {c : Equiv.Perm V}
    {x : V} (hx : x ∈ c.support) : c⁻¹ x ∈ c.support := by
  rw [← Equiv.Perm.support_inv c, Equiv.Perm.apply_mem_support, Equiv.Perm.support_inv c]
  exact hx

private theorem perm_apply_inv_self (c : Equiv.Perm V) (x : V) : c (c⁻¹ x) = x := by
  rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

private theorem perm_inv_apply_self (c : Equiv.Perm V) (x : V) : c⁻¹ (c x) = x := by
  rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]

private theorem image_perm_inv_eq [Fintype V] [DecidableEq V] (c : Equiv.Perm V) :
    c⁻¹.support.image (fun x ↦ s(x, c⁻¹ x)) = c.support.image fun x ↦ s(x, c x) := by
  ext e
  simp only [Finset.mem_image, Equiv.Perm.support_inv]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨c⁻¹ x, inv_mem_support_of_mem_support hx, ?_⟩
    rw [perm_apply_inv_self, Sym2.eq_swap]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨c x, Equiv.Perm.apply_mem_support.mpr hx, ?_⟩
    rw [perm_inv_apply_self, Sym2.eq_swap]

/-- Inverting a permutation cycle preserves the unoriented simple cycle `simpleCycleOfPerm`. -/
theorem simpleCycleOfPerm_inv [Fintype V] [DecidableEq V] {c : Equiv.Perm V}
    (hc : c.IsCycle) (hcard : 3 ≤ c.support.card) (hadj : ∀ x ∈ c.support, G.Adj x (c x))
    (hadj_inv : ∀ x ∈ c⁻¹.support, G.Adj x (c⁻¹ x)) :
    simpleCycleOfPerm hc.inv (by simpa using hcard) hadj_inv =
      simpleCycleOfPerm hc hcard hadj := by
  ext e
  simp only [edges_simpleCycleOfPerm, image_perm_inv_eq]

end PermToCycle

section PermCyclesThrough

variable {V : Type*}

/-- Finite set of all permutation cycles `c : Equiv.Perm V` of length at least `3` whose support
contains `v`, is disjoint from `S`, and whose every step `x ↦ c x` is an edge of `G`. -/
noncomputable def permCyclesThrough (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (v : V) (S : Finset V) : Finset (Equiv.Perm V) :=
  @Finset.filter (Equiv.Perm V)
    (fun c ↦ c.IsCycle ∧ 3 ≤ c.support.card ∧ v ∈ c.support ∧ Disjoint c.support S ∧
      ∀ x ∈ c.support, G.Adj x (c x))
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `permCyclesThrough`. -/
theorem permCyclesThrough_def (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (v : V) (S : Finset V)
    [DecidablePred fun c : Equiv.Perm V ↦
      c.IsCycle ∧ 3 ≤ c.support.card ∧ v ∈ c.support ∧ Disjoint c.support S ∧
        ∀ x ∈ c.support, G.Adj x (c x)] :
    permCyclesThrough G v S =
      Finset.univ.filter fun c : Equiv.Perm V ↦
        c.IsCycle ∧ 3 ≤ c.support.card ∧ v ∈ c.support ∧ Disjoint c.support S ∧
          ∀ x ∈ c.support, G.Adj x (c x) :=
  Finset.filter_congr_decidable _ _ _

/-- Membership characterization for `permCyclesThrough`. -/
@[simp, grind =]
theorem mem_permCyclesThrough_iff (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (v : V) (S : Finset V) (c : Equiv.Perm V) :
    c ∈ permCyclesThrough G v S ↔
      c.IsCycle ∧ 3 ≤ c.support.card ∧ v ∈ c.support ∧ Disjoint c.support S ∧
        ∀ x ∈ c.support, G.Adj x (c x) := by
  classical
  rw [permCyclesThrough_def]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- `permCyclesThrough` is closed under inversion `c ↦ c⁻¹`. -/
theorem inv_mem_permCyclesThrough {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    {v : V} {S : Finset V} {c : Equiv.Perm V} (hc : c ∈ permCyclesThrough G v S) :
    c⁻¹ ∈ permCyclesThrough G v S := by
  rw [mem_permCyclesThrough_iff] at hc ⊢
  rcases hc with ⟨hcyc, hcard, hv, hS, hadj⟩
  refine ⟨hcyc.inv, by simpa using hcard, by simpa using hv, by simpa using hS, fun x hx ↦ ?_⟩
  rw [Equiv.Perm.support_inv] at hx
  have hmem : c⁻¹ x ∈ c.support := by
    rw [← Equiv.Perm.support_inv c, Equiv.Perm.apply_mem_support, Equiv.Perm.support_inv c]
    exact hx
  have h := hadj (c⁻¹ x) hmem
  have hinv : c (c⁻¹ x) = x := by
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
  rw [hinv] at h
  exact h.symm

/-- Every permutation cycle in `permCyclesThrough G v S` satisfies `c⁻¹ ≠ c`, since
`3 ≤ c.support.card`. -/
theorem inv_ne_self_of_mem_permCyclesThrough {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    {v : V} {S : Finset V} {c : Equiv.Perm V} (hc : c ∈ permCyclesThrough G v S) :
    c⁻¹ ≠ c := by
  rcases (mem_permCyclesThrough_iff G v S c).mp hc with ⟨hcyc, hcard, _⟩
  intro hinv
  have hsq : c ^ 2 = 1 := by
    rw [sq]
    conv_lhs => arg 1; rw [← hinv]
    exact inv_mul_cancel c
  have hdvd : orderOf c ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
  have hle : orderOf c ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  rw [hcyc.orderOf] at hle
  omega

private theorem walk_dropLast_isRotated_tail {G : SimpleGraph V} {u : V} (w : G.Walk u u) :
    w.support.dropLast ~r w.support.tail :=
  List.IsRotated.dropLast_tail w.support_ne_nil (by simp)

private theorem walk_reverse_dropLast_isRotated_dropLast_reverse {G : SimpleGraph V} {u : V}
    (w : G.Walk u u) :
    w.reverse.support.dropLast ~r w.support.dropLast.reverse := by
  refine (walk_dropLast_isRotated_tail w.reverse).trans ?_
  rw [Walk.support_reverse, List.tail_reverse]

private theorem dropLast_support_length_eq {G : SimpleGraph V} {u : V} (w : G.Walk u u) :
    w.support.dropLast.length = w.length := by
  have h1 : w.support.dropLast.length + 1 = w.support.length := by
    conv_rhs => rw [← w.dropLast_support_concat, List.length_append, List.length_singleton]
  rw [w.length_support] at h1
  omega

private theorem dropLast_support_getElem_eq_getVert {G : SimpleGraph V} {u : V} (w : G.Walk u u)
    {i : ℕ} (hi : i < w.support.dropLast.length) :
    w.support.dropLast[i]'hi = w.getVert i := by
  have hlen := dropLast_support_length_eq w
  rw [Walk.getVert_eq_support_getElem w (by omega)]
  have hcat := w.dropLast_support_concat
  have heq : (w.support.dropLast ++ [u])[i]'(by simp; omega) = w.support[i]'(by simp; omega) :=
    List.getElem_of_eq hcat _
  rw [← heq, List.getElem_append_left hi]

private theorem formPerm_dropLast_getElem [DecidableEq V] {G : SimpleGraph V} {u : V}
    {w : G.Walk u u} (hw : w.IsCycle) {i : ℕ} (hi : i < w.support.dropLast.length) :
    w.support.dropLast.formPerm (w.support.dropLast[i]'hi) = w.getVert (i + 1) := by
  let l := w.support.dropLast
  have hi_l : i < l.length := hi
  have hl_nodup : l.Nodup :=
    (w.tail_support_perm_dropLast_support).nodup_iff.mp hw.support_nodup
  have hl_len : l.length = w.length := dropLast_support_length_eq w
  rw [List.formPerm_apply_getElem l hl_nodup i hi_l]
  by_cases hi1 : i + 1 < l.length
  · have hmod : (i + 1) % l.length = i + 1 := Nat.mod_eq_of_lt hi1
    simp only [hmod]
    exact dropLast_support_getElem_eq_getVert w hi1
  · have hieq : i + 1 = w.length := by omega
    have hmod : (i + 1) % l.length = 0 := by rw [hieq, ← hl_len, Nat.mod_self]
    simp only [hmod]
    rw [dropLast_support_getElem_eq_getVert w (by omega), Walk.getVert_zero]
    exact w.getVert_length.symm.trans (congrArg w.getVert hieq.symm)

/-- Every unoriented simple cycle `γ` passing through `v` and disjoint from `S` has exact fiber
`{c, c⁻¹}` of cardinality `2` in `permCyclesThrough G v S`. -/
theorem exists_pair_permCyclesThrough_eq_edges [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {v : V} {S : Finset V} {γ : G.SimpleCycle} (hv : v ∈ simpleCycleVerts γ)
    (hS : Disjoint (simpleCycleVerts γ) S) :
    ∃ c ∈ permCyclesThrough G v S, c⁻¹ ≠ c ∧
      (permCyclesThrough G v S).filter
          (fun c' ↦ c'.support.image (fun x ↦ s(x, c' x)) = γ.edges) =
        {c, c⁻¹} := by
  classical
  obtain ⟨u, w, hw, hw_eq⟩ := γ.exists_ofWalk_eq
  let l := w.support.dropLast
  let c := l.formPerm
  have hl_nodup : l.Nodup :=
    (w.tail_support_perm_dropLast_support).nodup_iff.mp hw.support_nodup
  have hcat : l ++ [u] = w.support := w.dropLast_support_concat
  have hl_len : l.length = w.length := dropLast_support_length_eq w
  have hw_three : 3 ≤ w.length := hw.three_le_length
  have hl_ne_sing : ∀ x : V, l ≠ [x] := fun x hx ↦ by
    have := congrArg List.length hx
    simp only [List.length_singleton] at this
    omega
  have hc_cyc : c.IsCycle := List.isCycle_formPerm hl_nodup (by omega)
  have hu_mem_l : u ∈ l :=
    (w.tail_support_perm_dropLast_support).mem_iff.mp (w.end_mem_tail_support hw.not_nil)
  have hl_toFinset : l.toFinset = w.support.toFinset := by
    ext x
    rw [← hcat, List.mem_toFinset, List.mem_toFinset, List.mem_append, List.mem_singleton]
    exact ⟨Or.inl, fun h ↦ h.elim id fun hxu ↦ hxu ▸ hu_mem_l⟩
  have hc_supp : c.support = simpleCycleVerts γ := by
    rw [List.support_formPerm_of_nodup l hl_nodup hl_ne_sing, hl_toFinset, ← hw_eq,
      simpleCycleVerts_ofWalk_eq_toFinset]
  have hc_adj : ∀ x ∈ c.support, G.Adj x (c x) := by
    intro x hx
    rw [List.support_formPerm_of_nodup l hl_nodup hl_ne_sing, List.mem_toFinset] at hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rw [formPerm_dropLast_getElem hw hi, dropLast_support_getElem_eq_getVert w hi]
    exact w.adj_getVert_succ (by omega)
  have hc_mem : c ∈ permCyclesThrough G v S := by
    rw [mem_permCyclesThrough_iff]
    exact ⟨hc_cyc, hc_supp ▸ three_le_card_simpleCycleVerts γ, hc_supp ▸ hv, hc_supp ▸ hS, hc_adj⟩
  have hc_edges : c.support.image (fun x ↦ s(x, c x)) = γ.edges := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [Finset.mem_image, ← hw_eq, SimpleCycle.mem_edges_ofWalk_iff,
        Walk.mk_mem_edges_iff_exists]
      constructor
      · rintro ⟨x, hx, he⟩
        rw [List.support_formPerm_of_nodup l hl_nodup hl_ne_sing, List.mem_toFinset] at hx
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        refine ⟨i, by omega, ?_⟩
        rw [← dropLast_support_getElem_eq_getVert w hi, ← formPerm_dropLast_getElem hw hi]
        exact he
      · rintro ⟨i, hi, he⟩
        have hi_l : i < l.length := by omega
        refine ⟨l[i]'hi_l, ?_, ?_⟩
        · rw [List.support_formPerm_of_nodup l hl_nodup hl_ne_sing, List.mem_toFinset]
          exact List.getElem_mem hi_l
        · rw [formPerm_dropLast_getElem hw hi_l, dropLast_support_getElem_eq_getVert w hi_l]
          exact he
  have hcinv_mem : c⁻¹ ∈ permCyclesThrough G v S := inv_mem_permCyclesThrough hc_mem
  have hcinv_edges : c⁻¹.support.image (fun x ↦ s(x, c⁻¹ x)) = γ.edges := by
    rw [image_perm_inv_eq, hc_edges]
  refine ⟨c, hc_mem, inv_ne_self_of_mem_permCyclesThrough hc_mem, ?_⟩
  ext c'
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hc', hce'⟩ ↦ ?_, ?_⟩
  · rcases (mem_permCyclesThrough_iff G v S c').mp hc' with ⟨hc'_cyc, hc'_card, hv', _, hc'_adj⟩
    let w' := permWalk hc'_cyc hc'_adj hv'
    have hw'_cyc : w'.IsCycle := permWalk_isCycle hc'_cyc hc'_card hc'_adj hv'
    have hofWalk_eq : SimpleCycle.ofWalk w hw = SimpleCycle.ofWalk w' hw'_cyc := by
      rw [hw_eq]
      ext e
      rw [SimpleCycle.mem_edges_ofWalk_iff, mem_edges_permWalk_iff, hce']
    obtain ⟨hv_w, hw'_eq | hw'_eq⟩ :=
      (SimpleCycle.ofWalk_eq_ofWalk_iff w hw w' hw'_cyc).mp hofWalk_eq
    · have hrot : l ~r w'.support.dropLast := by
        refine (walk_dropLast_isRotated_tail w).trans ?_
        refine (w.support_rotate v hv_w).symm.trans ?_
        rw [← hw'_eq]
        exact (walk_dropLast_isRotated_tail w').symm
      have hc'_form : w'.support.dropLast.formPerm = c' := by
        rw [permWalk_support, List.dropLast_concat, Equiv.Perm.formPerm_toList,
          hc'_cyc.cycleOf_eq (Equiv.Perm.mem_support.mp hv')]
      exact Or.inl (hc'_form.symm.trans (List.formPerm_eq_of_isRotated hl_nodup hrot).symm)
    · have hrot_base : l ~r (w.rotate v hv_w).support.dropLast :=
        (walk_dropLast_isRotated_tail w).trans <|
          (w.support_rotate v hv_w).symm.trans (walk_dropLast_isRotated_tail _).symm
      have hrot : l.reverse ~r w'.support.dropLast := by
        refine hrot_base.reverse.trans ?_
        rw [hw'_eq]
        exact (walk_reverse_dropLast_isRotated_dropLast_reverse (w.rotate v hv_w)).symm
      have hc'_form : w'.support.dropLast.formPerm = c' := by
        rw [permWalk_support, List.dropLast_concat, Equiv.Perm.formPerm_toList,
          hc'_cyc.cycleOf_eq (Equiv.Perm.mem_support.mp hv')]
      have hrev_form : l.reverse.formPerm = c⁻¹ := List.formPerm_reverse l
      exact Or.inr (hc'_form.symm.trans
        ((List.formPerm_eq_of_isRotated (List.nodup_reverse.mpr hl_nodup) hrot).symm.trans
          hrev_form))
  · rintro (rfl | rfl)
    · exact ⟨hc_mem, hc_edges⟩
    · exact ⟨hcinv_mem, hcinv_edges⟩

/-- Expresses any additive sum over permutation cycles `c ∈ permCyclesThrough G v S` as twice the
sum over unoriented simple cycles `γ` passing through `v` and disjoint from `S`. -/
theorem sum_permCyclesThrough_eq_two_mul_sum_simpleCycles (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] (v : V) (S : Finset V) {M : Type*} [AddCommMonoid M]
    (f : Finset V → ℕ → M) :
    ∑ c ∈ permCyclesThrough G v S, f c.support c.support.card =
      2 • ∑ γ ∈ G.allSimpleCycles.filter
          (fun γ ↦ v ∈ simpleCycleVerts γ ∧ Disjoint (simpleCycleVerts γ) S),
        f (simpleCycleVerts γ) γ.length := by
  classical
  let t : Finset G.SimpleCycle :=
    G.allSimpleCycles.filter fun γ ↦ v ∈ simpleCycleVerts γ ∧ Disjoint (simpleCycleVerts γ) S
  let g : Equiv.Perm V → Finset (Sym2 V) := fun c ↦ c.support.image fun x ↦ s(x, c x)
  have hmaps : Set.MapsTo g (permCyclesThrough G v S : Set (Equiv.Perm V))
      (t.image SimpleCycle.edges : Set (Finset (Sym2 V))) := by
    intro c hc
    rcases (mem_permCyclesThrough_iff G v S c).mp hc with ⟨hcyc, hcard, hv, hS, hadj⟩
    have hγ : simpleCycleOfPerm hcyc hcard hadj ∈ t := by
      simp only [t, Finset.mem_filter, mem_allSimpleCycles, true_and]
      rw [simpleCycleVerts_simpleCycleOfPerm]
      exact ⟨hv, hS⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨simpleCycleOfPerm hcyc hcard hadj, hγ, edges_simpleCycleOfPerm hcyc hcard hadj⟩)
  rw [← Finset.sum_fiberwise_of_maps_to
    (fun c hc ↦ Finset.mem_coe.mp (hmaps (Finset.mem_coe.mpr hc)))]
  rw [Finset.sum_image (fun γ₁ _ γ₂ _ h ↦ SimpleCycle.ext h), Finset.smul_sum]
  refine Finset.sum_congr rfl fun γ hγ ↦ ?_
  have hγ' := Finset.mem_filter.mp hγ
  obtain ⟨c, _, hne, hfib⟩ := exists_pair_permCyclesThrough_eq_edges G hγ'.2.1 hγ'.2.2
  have hconst : ∀ c' ∈ (permCyclesThrough G v S).filter (fun c' ↦ g c' = γ.edges),
      f c'.support c'.support.card = f (simpleCycleVerts γ) γ.length := by
    intro c' hc'
    rcases Finset.mem_filter.mp hc' with ⟨hc'_mem, hc'_edges⟩
    rcases (mem_permCyclesThrough_iff G v S c').mp hc'_mem with ⟨hcyc, hcard, _, _, hadj⟩
    have hγ_eq : simpleCycleOfPerm hcyc hcard hadj = γ := by
      ext e
      dsimp only [g] at hc'_edges
      rw [edges_simpleCycleOfPerm, hc'_edges]
    have hsupp : c'.support = simpleCycleVerts γ := by
      rw [← simpleCycleVerts_simpleCycleOfPerm hcyc hcard hadj, hγ_eq]
    have hlen : c'.support.card = γ.length := by
      rw [← length_simpleCycleOfPerm hcyc hcard hadj, hγ_eq]
    rw [hlen, hsupp]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, hfib, Finset.card_pair hne.symm]

/-- Positive non-vacuity witness: the 3-cycle graph `cycleGraph 3` has a permutation cycle in
`permCyclesThrough` through `0` with nontrivial fiber `{c, c⁻¹}` of size `2`. -/
theorem exists_permCyclesThrough_nontrivial :
    ∃ (G : SimpleGraph (Fin 3)) (v : Fin 3) (S : Finset (Fin 3)) (c : Equiv.Perm (Fin 3)),
      c ∈ permCyclesThrough G v S ∧ c⁻¹ ≠ c := by
  let c : Equiv.Perm (Fin 3) := ([0, 1, 2] : List (Fin 3)).formPerm
  have hnodup : ([0, 1, 2] : List (Fin 3)).Nodup := by decide
  have hcyc : c.IsCycle := List.isCycle_formPerm hnodup (by decide)
  have hsupp : c.support = Finset.univ := by
    rw [List.support_formPerm_of_nodup [0, 1, 2] hnodup (by decide)]
    ext x; fin_cases x <;> decide
  have hcard : 3 ≤ c.support.card := by rw [hsupp]; decide
  have hadj : ∀ x ∈ c.support, (cycleGraph 3).Adj x (c x) := by
    intro x _
    fin_cases x <;> decide
  have hmem : c ∈ permCyclesThrough (cycleGraph 3) 0 ∅ :=
    (mem_permCyclesThrough_iff (cycleGraph 3) 0 ∅ c).mpr
      ⟨hcyc, hcard, hsupp ▸ Finset.mem_univ 0, Finset.disjoint_empty_right _, hadj⟩
  exact ⟨cycleGraph 3, 0, ∅, c, hmem, inv_ne_self_of_mem_permCyclesThrough hmem⟩

end PermCyclesThrough

end Papers.arxiv_2508_17743
