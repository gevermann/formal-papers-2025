module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naveed Ahmed Azam, Seemab Hayat,
   "Enumeration of Tree-like Multigraphs with a Given Number of Vertices, Self-loops and
   Multiple Edges", arXiv:2510.22302 (v1), https://arxiv.org/abs/2510.22302. Original paper
   copyright (c) 2025 the author(s), licensed under Creative Commons Attribution 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22302.CanonicalOrder

/-!
# Section 3.1 Canonical Ordered Trees and Recursive Isomorphism Classification

This module formalizes the recursive canonical ordered-tree representation from Section 3.1
(*Canonical representation*, lines 95–104) of Naveed Ahmed Azam and Seemab Hayat, *"Enumeration of
Tree-like Multigraphs with a Given Number of Vertices, Self-loops and Multiple Edges"*
(`arXiv:2510.22302v1`), inside `namespace Papers.arxiv_2510_22302`:

1. **Prefix-free encoding and total order on `OrderedTree`**:
   `OrderedTree.encode` with mutual prefix-injectivity (`OrderedTree.encode_injective`), inducing
   `OrderedTree.instLinearOrder` via `LinearOrder.lift'`, plus tree invariants
   (`OrderedTree.vertexCount`, `OrderedTree.totalSelfLoops`, `OrderedTree.totalMultEdges`,
   `OrderedTree.rootSelfLoops`) and the canonical child-branch sorting key
   `OrderedTree.branchKey`.
2. **Canonical recursive ordered tree representation (`rootedToOrderedTree`, `toOrderedTree`)**:
   sorting root-child branches in non-increasing order of `(v(P_v), s(P_v), e(P_v), e(uv), s(v))`
   with recursive `OrderedTree` tie-breaking, isomorphism invariance
   (`RootedTreeMultigraph.Iso.rootedToOrderedTree_eq`), lift `IsoClass.toOrderedTree`, strict
   injectivity (`IsoClass.toOrderedTree_injective`), scoped `IsoClass.instLinearOrder`,
   consistency with `IsCanonicallyOrderedAt`, and separation of the `tieBreakMultigraphFin9`
   branches (`tieBreak_descendant_orderedTree_ne`).
-/

public section

namespace Papers.arxiv_2510_22302

open SimpleGraph

universe u v

/-! ### 1. Prefix-Free Encoding, Linear Order, and Invariants on `OrderedTree` -/

namespace OrderedTree

/-- Prefix-free encoding of an `OrderedTree` as a list of natural numbers, representing each node
`.node s cs` by `(s + 1) :: encodeList cs ++ [0]`. -/
def encode : OrderedTree → List ℕ
  | .node s cs =>
      (s + 1) :: (cs.attach.map fun p ↦ (p.1.1 + 1) :: encode p.1.2).flatten ++ [0]
termination_by t => sizeOf t
decreasing_by
  have h1 := List.sizeOf_lt_of_mem p.2
  have h2 : sizeOf p.1.2 < sizeOf p.1 := by
    rcases p with ⟨⟨_, _⟩, _⟩; simp only [Prod.mk.sizeOf_spec]; omega
  simp only [OrderedTree.node.sizeOf_spec]; omega

/-- Auxiliary encoding of a child-branch list `(k, t)` as `(k + 1) :: encode t ++ ...`. -/
def encodeList : List (ℕ × OrderedTree) → List ℕ
  | [] => []
  | (k, t) :: rest => (k + 1) :: encode t ++ encodeList rest

private lemma flatten_attach_encode_eq (cs : List (ℕ × OrderedTree)) :
    (cs.attach.map fun p ↦ (p.1.1 + 1) :: encode p.1.2).flatten = encodeList cs := by
  induction cs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, t⟩
    simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def,
      List.flatten_cons, encodeList, List.cons_append]
    exact congrArg ((k + 1) :: encode t ++ ·) ih

@[simp] theorem encode_node (s : ℕ) (cs : List (ℕ × OrderedTree)) :
    encode (.node s cs) = (s + 1) :: encodeList cs ++ [0] := by
  rw [encode, flatten_attach_encode_eq]

private lemma encode_append_inj_aux : ∀ n : ℕ,
    (∀ (t₁ t₂ : OrderedTree) (r₁ r₂ : List ℕ), sizeOf t₁ ≤ n →
      encode t₁ ++ r₁ = encode t₂ ++ r₂ → t₁ = t₂ ∧ r₁ = r₂) ∧
    (∀ (cs₁ cs₂ : List (ℕ × OrderedTree)) (r₁ r₂ : List ℕ), sizeOf cs₁ ≤ n →
      encodeList cs₁ ++ 0 :: r₁ = encodeList cs₂ ++ 0 :: r₂ → cs₁ = cs₂ ∧ r₁ = r₂) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    refine ⟨?_, ?_⟩
    · intro t₁ t₂ r₁ r₂ hle heq
      cases t₁ with
      | node s₁ cs₁ =>
        cases t₂ with
        | node s₂ cs₂ =>
          simp only [encode_node, List.append_assoc, List.cons_append] at heq
          obtain ⟨hs, htail⟩ := List.cons.inj heq
          have hs_eq : s₁ = s₂ := Nat.succ.inj hs
          have hsz : sizeOf cs₁ < sizeOf (OrderedTree.node s₁ cs₁) := by
            simp only [OrderedTree.node.sizeOf_spec]; omega
          obtain ⟨hcs, hr⟩ := (ih (sizeOf cs₁) (lt_of_lt_of_le hsz hle)).2 cs₁ cs₂ r₁ r₂
            le_rfl htail
          exact ⟨by rw [hs_eq, hcs], hr⟩
    · intro cs₁ cs₂ r₁ r₂ hle heq
      cases cs₁ with
      | nil =>
        cases cs₂ with
        | nil =>
          simp only [encodeList, List.nil_append] at heq
          exact ⟨rfl, (List.cons.inj heq).2⟩
        | cons p₂ rest₂ =>
          rcases p₂ with ⟨k₂, t₂⟩
          simp only [encodeList, List.nil_append, List.cons_append] at heq
          exact absurd (List.cons.inj heq).1 (Nat.zero_ne_add_one k₂)
      | cons p₁ rest₁ =>
        rcases p₁ with ⟨k₁, t₁⟩
        cases cs₂ with
        | nil =>
          simp only [encodeList, List.nil_append, List.cons_append] at heq
          exact absurd (List.cons.inj heq).1 (Nat.add_one_ne_zero k₁)
        | cons p₂ rest₂ =>
          rcases p₂ with ⟨k₂, t₂⟩
          simp only [encodeList, List.append_assoc, List.cons_append] at heq
          obtain ⟨hk, htail⟩ := List.cons.inj heq
          have hk_eq : k₁ = k₂ := Nat.succ.inj hk
          have hsz_t : sizeOf t₁ < sizeOf ((k₁, t₁) :: rest₁) := by
            simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec]; omega
          have hsz_r : sizeOf rest₁ < sizeOf ((k₁, t₁) :: rest₁) := by
            simp only [List.cons.sizeOf_spec]; omega
          obtain ⟨ht, hrest_eq⟩ := (ih (sizeOf t₁) (lt_of_lt_of_le hsz_t hle)).1 t₁ t₂
            (encodeList rest₁ ++ 0 :: r₁) (encodeList rest₂ ++ 0 :: r₂) le_rfl htail
          obtain ⟨hrest, hr⟩ := (ih (sizeOf rest₁) (lt_of_lt_of_le hsz_r hle)).2 rest₁ rest₂
            r₁ r₂ le_rfl hrest_eq
          exact ⟨by rw [hk_eq, ht, hrest], hr⟩

/-- `OrderedTree.encode` is injective. -/
theorem encode_injective : Function.Injective encode := by
  intro t₁ t₂ h
  exact ((encode_append_inj_aux (sizeOf t₁)).1 t₁ t₂ [] [] le_rfl
    (by simpa only [List.append_nil] using h)).1

/-- Canonical total linear order on `OrderedTree` induced by `OrderedTree.encode`. -/
noncomputable instance instLinearOrder : LinearOrder OrderedTree :=
  let inst := LinearOrder.lift' encode encode_injective
  let : LT OrderedTree := inst.toLT
  let : DecidableLT OrderedTree := inst.toDecidableLT
  { inst with
    toDecidableEq := inferInstance
    compare := fun a b ↦ compareOfLessAndEq a b
    compare_eq_compareOfLessAndEq := fun _ _ ↦ rfl }

private lemma sum_attach_map {α : Type*} (l : List α) (f : α → ℕ) :
    (l.attach.map fun a ↦ f a.1).sum = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l => simp [List.attach_cons, List.map_map, Function.comp_def]

/-- Vertex count $v(T)$ of an `OrderedTree`. -/
def vertexCount : OrderedTree → ℕ
  | .node _ cs => 1 + (cs.attach.map fun p ↦ vertexCount p.1.2).sum
termination_by t => sizeOf t
decreasing_by
  have h1 := List.sizeOf_lt_of_mem p.2
  have h2 : sizeOf p.1.2 < sizeOf p.1 := by
    rcases p with ⟨⟨_, _⟩, _⟩; simp only [Prod.mk.sizeOf_spec]; omega
  simp only [OrderedTree.node.sizeOf_spec]; omega

/-- Sum of vertex counts over a child-branch list. -/
def vertexCountList : List (ℕ × OrderedTree) → ℕ
  | [] => 0
  | (_, t) :: rest => vertexCount t + vertexCountList rest

/-- Total self-loop count $s(T)$ of an `OrderedTree`. -/
def totalSelfLoops : OrderedTree → ℕ
  | .node s cs => s + (cs.attach.map fun p ↦ totalSelfLoops p.1.2).sum
termination_by t => sizeOf t
decreasing_by
  have h1 := List.sizeOf_lt_of_mem p.2
  have h2 : sizeOf p.1.2 < sizeOf p.1 := by
    rcases p with ⟨⟨_, _⟩, _⟩; simp only [Prod.mk.sizeOf_spec]; omega
  simp only [OrderedTree.node.sizeOf_spec]; omega

/-- Sum of total self-loops over a child-branch list. -/
def totalSelfLoopsList : List (ℕ × OrderedTree) → ℕ
  | [] => 0
  | (_, t) :: rest => totalSelfLoops t + totalSelfLoopsList rest

/-- Total additional multiple-edge count $e(T)$ of an `OrderedTree`. -/
def totalMultEdges : OrderedTree → ℕ
  | .node _ cs => (cs.attach.map fun p ↦ p.1.1 + totalMultEdges p.1.2).sum
termination_by t => sizeOf t
decreasing_by
  have h1 := List.sizeOf_lt_of_mem p.2
  have h2 : sizeOf p.1.2 < sizeOf p.1 := by
    rcases p with ⟨⟨_, _⟩, _⟩; simp only [Prod.mk.sizeOf_spec]; omega
  simp only [OrderedTree.node.sizeOf_spec]; omega

/-- Sum of root-to-child and descendant multiple edges over a child-branch list. -/
def totalMultEdgesList : List (ℕ × OrderedTree) → ℕ
  | [] => 0
  | (k, t) :: rest => k + totalMultEdges t + totalMultEdgesList rest

/-- Root self-loop count $s(r_T)$ of an `OrderedTree`. -/
def rootSelfLoops : OrderedTree → ℕ
  | .node s _ => s

@[simp] theorem rootSelfLoops_node (s : ℕ) (cs : List (ℕ × OrderedTree)) :
    (OrderedTree.node s cs).rootSelfLoops = s := by
  unfold rootSelfLoops; rfl

theorem vertexCountList_eq_sum (cs : List (ℕ × OrderedTree)) :
    vertexCountList cs = (cs.map fun p ↦ p.2.vertexCount).sum := by
  induction cs with
  | nil => simp [vertexCountList]
  | cons p rest ih => rcases p with ⟨_, t⟩; simp [vertexCountList, ih]

theorem totalSelfLoopsList_eq_sum (cs : List (ℕ × OrderedTree)) :
    totalSelfLoopsList cs = (cs.map fun p ↦ p.2.totalSelfLoops).sum := by
  induction cs with
  | nil => simp [totalSelfLoopsList]
  | cons p rest ih => rcases p with ⟨_, t⟩; simp [totalSelfLoopsList, ih]

theorem totalMultEdgesList_eq_sum (cs : List (ℕ × OrderedTree)) :
    totalMultEdgesList cs = (cs.map fun p ↦ p.1 + p.2.totalMultEdges).sum := by
  induction cs with
  | nil => simp [totalMultEdgesList]
  | cons p rest ih =>
    rcases p with ⟨k, t⟩
    simp only [totalMultEdgesList, List.map_cons, List.sum_cons, ih, add_assoc]

@[simp] theorem vertexCount_node (s : ℕ) (cs : List (ℕ × OrderedTree)) :
    (OrderedTree.node s cs).vertexCount = 1 + (cs.map fun p ↦ p.2.vertexCount).sum := by
  rw [vertexCount, sum_attach_map cs (fun p ↦ p.2.vertexCount)]

@[simp] theorem totalSelfLoops_node (s : ℕ) (cs : List (ℕ × OrderedTree)) :
    (OrderedTree.node s cs).totalSelfLoops = s + (cs.map fun p ↦ p.2.totalSelfLoops).sum := by
  rw [totalSelfLoops, sum_attach_map cs (fun p ↦ p.2.totalSelfLoops)]

@[simp] theorem totalMultEdges_node (s : ℕ) (cs : List (ℕ × OrderedTree)) :
    (OrderedTree.node s cs).totalMultEdges = (cs.map fun p ↦ p.1 + p.2.totalMultEdges).sum := by
  rw [totalMultEdges, sum_attach_map cs (fun p ↦ p.1 + p.2.totalMultEdges)]

/-- Canonical sorting key `(signature, t)` of a child branch `(k, t) : ℕ × OrderedTree`: first the
5-component Section 3.1 criteria (a)–(d) signature `(v(t), s(t), e(t), k, s(r_t))`, and then `t`
itself for recursive canonical tie-breaking. -/
noncomputable def branchKey (p : ℕ × OrderedTree) : ChildSignature ×ₗ OrderedTree :=
  toLex
    (⟨p.2.vertexCount, p.2.totalSelfLoops, p.2.totalMultEdges, p.1, p.2.rootSelfLoops⟩, p.2)

theorem branchKey_injective : Function.Injective branchKey := by
  intro p₁ p₂ h
  have hlex := toLex.injective h
  exact Prod.ext (congrArg (fun x ↦ x.1.parentEdgeMult) hlex) (congrArg (fun x ↦ x.2) hlex)

/-- Non-increasing canonical branch order on `ℕ × OrderedTree` (`a` precedes `b` iff
`branchKey b ≤ branchKey a`). -/
noncomputable def branchRevLe (a b : ℕ × OrderedTree) : Prop :=
  branchKey b ≤ branchKey a

theorem branchRevLe_eq_iff (a b : ℕ × OrderedTree) :
    branchRevLe a b ↔ branchKey b ≤ branchKey a :=
  Iff.rfl

scoped instance instIsTransBranchRevLe : IsTrans (ℕ × OrderedTree) branchRevLe where
  trans _ _ _ hab hbc := le_trans hbc hab

scoped instance instAntisymmBranchRevLe : Std.Antisymm branchRevLe where
  antisymm _ _ hab hba := branchKey_injective (le_antisymm hba hab)

scoped instance instTotalBranchRevLe : Std.Total branchRevLe where
  total a b := le_total (branchKey b) (branchKey a)

end OrderedTree

/-! ### 2. Recursive Canonical `OrderedTree` Representation of `RootedTreeMultigraph` -/

namespace RootedTreeMultigraph

section CanonicalOrderedTree

open scoped OrderedTree

private theorem descendantSubgraph_vertexCount_lt {V : Type*} (P : RootedTreeMultigraph V)
    [Fintype V] {v : V} [Fintype (P.isTree.sector P.root v)] (hv : P.graph.Adj P.root v) :
    (P.descendantSubgraph v).vertexCount < P.vertexCount := by
  have hlt : Fintype.card (P.isTree.sector P.root v) < Fintype.card V :=
    P.isTree.sectorGraph_card_lt hv.ne.symm
  rw [vertexCount_def, P.vertexCount_def]
  exact hlt

private noncomputable def rootedToOrderedTreeByFuel :
    ℕ → {V : Type u} → RootedTreeMultigraph V → [Fintype V] → OrderedTree
  | 0, _, P, _ => OrderedTree.node (P.selfLoops P.root) []
  | n + 1, _, P, _ =>
    let : DecidableRel OrderedTree.branchRevLe := Classical.decRel _
    let branches : Multiset (ℕ × OrderedTree) :=
      P.rootNeighbors.val.map fun v ↦
        let : DecidablePred (· ∈ P.isTree.sector P.root v) := Classical.decPred _
        (P.rootEdgeMult v, rootedToOrderedTreeByFuel n (P.descendantSubgraph v))
    OrderedTree.node (P.selfLoops P.root) (branches.sort OrderedTree.branchRevLe)

private theorem rootedToOrderedTreeByFuel_eq_of_le :
    ∀ (n₁ n₂ : ℕ) {V : Type u} (P : RootedTreeMultigraph V) [Fintype V],
      P.vertexCount ≤ n₁ → P.vertexCount ≤ n₂ →
      rootedToOrderedTreeByFuel n₁ P = rootedToOrderedTreeByFuel n₂ P := by
  intro n₁
  induction n₁ with
  | zero =>
    intro n₂ V P _ h₁ _
    have hpos := P.vertexCount_pos
    omega
  | succ m₁ ih =>
    intro n₂ V P _ h₁ h₂
    rcases n₂ with _ | m₂
    · have hpos := P.vertexCount_pos; omega
    · simp only [rootedToOrderedTreeByFuel]
      congr 2
      exact Multiset.map_congr rfl fun v hv ↦ by
        let : DecidablePred (· ∈ P.isTree.sector P.root v) := Classical.decPred _
        have hadj : P.graph.Adj P.root v := P.mem_rootNeighbors_iff.mp hv
        have hlt := P.descendantSubgraph_vertexCount_lt hadj
        exact congrArg (Prod.mk (P.rootEdgeMult v)) (ih m₂ (P.descendantSubgraph v)
          (by omega) (by omega))

/-- The canonical recursive ordered tree representation of a finite rooted tree-like multigraph
`P`, ordering children at each node in non-increasing order of `(v(P_v), s(P_v), e(P_v), e(uv),
s(v))` with recursive canonical `OrderedTree` tie-breaking (Section 3.1, lines 95–104). -/
noncomputable def rootedToOrderedTree {V : Type u} (P : RootedTreeMultigraph V) [Fintype V] :
    OrderedTree :=
  rootedToOrderedTreeByFuel P.vertexCount P

/-- The canonical recursive `OrderedTree` of the descendant subgraph $P_v$. -/
noncomputable def descendantOrderedTree {V : Type*} (P : RootedTreeMultigraph V) [Fintype V]
    (v : V) : OrderedTree := by
  classical
  exact (P.descendantSubgraph v).rootedToOrderedTree

@[simp, grind =]
theorem descendantSubgraph_rootedToOrderedTree {V : Type*} (P : RootedTreeMultigraph V)
    [Fintype V] (v : V) [Fintype (P.isTree.sector P.root v)] :
    (P.descendantSubgraph v).rootedToOrderedTree = P.descendantOrderedTree v := by
  unfold descendantOrderedTree
  congr!

/-- Unfolding characterization of `P.rootedToOrderedTree` in terms of `P.rootNeighbors` and
`OrderedTree.branchRevLe`. -/
theorem rootedToOrderedTree_eq {V : Type u} (P : RootedTreeMultigraph V) [Fintype V] :
    P.rootedToOrderedTree =
      let : DecidableRel OrderedTree.branchRevLe := Classical.decRel _
      OrderedTree.node (P.selfLoops P.root)
        ((P.rootNeighbors.val.map fun v ↦
            (P.rootEdgeMult v, P.descendantOrderedTree v)).sort
          OrderedTree.branchRevLe) := by
  have hpos := P.vertexCount_pos
  have hfuel : P.rootedToOrderedTree =
      rootedToOrderedTreeByFuel (P.vertexCount - 1 + 1) P :=
    rootedToOrderedTreeByFuel_eq_of_le P.vertexCount (P.vertexCount - 1 + 1) P le_rfl (by omega)
  rw [hfuel]
  simp only [rootedToOrderedTreeByFuel]
  congr 2
  refine Multiset.map_congr rfl fun v hv ↦ ?_
  classical
  have hadj : P.graph.Adj P.root v := P.mem_rootNeighbors_iff.mp hv
  have hlt := P.descendantSubgraph_vertexCount_lt hadj
  refine congrArg (Prod.mk (P.rootEdgeMult v)) ?_
  trans (P.descendantSubgraph v).rootedToOrderedTree
  · exact rootedToOrderedTreeByFuel_eq_of_le (P.vertexCount - 1)
      (P.descendantSubgraph v).vertexCount (P.descendantSubgraph v) (by omega) le_rfl
  · exact P.descendantSubgraph_rootedToOrderedTree v

private theorem rootedToOrderedTree_invariants_aux : ∀ n : ℕ, ∀ {V : Type u}
    (P : RootedTreeMultigraph V) [Fintype V], P.vertexCount ≤ n →
    P.rootedToOrderedTree.vertexCount = P.vertexCount ∧
      P.rootedToOrderedTree.totalSelfLoops = P.totalSelfLoops ∧
      P.rootedToOrderedTree.totalMultEdges = P.totalMultEdges ∧
      P.rootedToOrderedTree.rootSelfLoops = P.selfLoops P.root := by
  intro n
  induction n with
  | zero =>
    intro V P _ h
    have hpos := P.vertexCount_pos
    omega
  | succ m ih =>
    intro V P _ h
    let : DecidableRel OrderedTree.branchRevLe := Classical.decRel _
    have hsort :
        ((P.rootNeighbors.val.map fun v ↦
            (P.rootEdgeMult v, P.descendantOrderedTree v)).sort
          OrderedTree.branchRevLe : Multiset (ℕ × OrderedTree)) =
          P.rootNeighbors.val.map fun v ↦
            (P.rootEdgeMult v, P.descendantOrderedTree v) :=
      Multiset.sort_eq _ OrderedTree.branchRevLe
    have hchild : ∀ v ∈ P.rootNeighbors,
        (P.descendantOrderedTree v).vertexCount = P.descendantVertexCount v ∧
        (P.descendantOrderedTree v).totalSelfLoops = P.descendantSelfLoops v ∧
        (P.descendantOrderedTree v).totalMultEdges = P.descendantMultEdges v := by
      intro v hv
      classical
      have hlt := P.descendantSubgraph_vertexCount_lt (P.mem_rootNeighbors_iff.mp hv)
      obtain ⟨hv', hs', hm', _⟩ := ih (P.descendantSubgraph v) (by omega)
      rw [P.descendantSubgraph_rootedToOrderedTree v] at hv' hs' hm'
      rw [P.descendantSubgraph_vertexCount] at hv'
      rw [P.descendantSubgraph_totalSelfLoops] at hs'
      rw [P.descendantSubgraph_totalMultEdges] at hm'
      exact ⟨hv', hs', hm'⟩
    have hv_eq : P.rootedToOrderedTree.vertexCount = P.vertexCount := by
      rw [P.rootedToOrderedTree_eq, OrderedTree.vertexCount_node,
        ← Multiset.sum_coe, ← Multiset.map_coe, hsort, Multiset.map_map,
        P.vertexCount_eq_one_add_sum_rootNeighbors]
      congr 1
      change (P.rootNeighbors.val.map fun v ↦
        (P.descendantOrderedTree v).vertexCount).sum =
        P.rootNeighbors.sum P.descendantVertexCount
      rw [Multiset.map_congr rfl fun v hv ↦ (hchild v hv).1, Finset.sum_eq_multiset_sum]
    have hs_eq : P.rootedToOrderedTree.totalSelfLoops = P.totalSelfLoops := by
      rw [P.rootedToOrderedTree_eq, OrderedTree.totalSelfLoops_node,
        ← Multiset.sum_coe, ← Multiset.map_coe, hsort, Multiset.map_map,
        P.totalSelfLoops_eq_root_add_sum_rootNeighbors]
      congr 1
      change (P.rootNeighbors.val.map fun v ↦
        (P.descendantOrderedTree v).totalSelfLoops).sum =
        P.rootNeighbors.sum P.descendantSelfLoops
      rw [Multiset.map_congr rfl fun v hv ↦ (hchild v hv).2.1, Finset.sum_eq_multiset_sum]
    have hm_eq : P.rootedToOrderedTree.totalMultEdges = P.totalMultEdges := by
      rw [P.rootedToOrderedTree_eq, OrderedTree.totalMultEdges_node,
        ← Multiset.sum_coe, ← Multiset.map_coe, hsort, Multiset.map_map,
        P.totalMultEdges_eq_sum_rootNeighbors]
      change (P.rootNeighbors.val.map fun v ↦
        P.rootEdgeMult v + (P.descendantOrderedTree v).totalMultEdges).sum =
        P.rootNeighbors.sum fun v ↦ P.descendantMultEdges v + P.rootEdgeMult v
      rw [Multiset.map_congr rfl fun v hv ↦ by rw [(hchild v hv).2.2, add_comm],
        Finset.sum_eq_multiset_sum]
    have hr_eq : P.rootedToOrderedTree.rootSelfLoops = P.selfLoops P.root := by
      rw [P.rootedToOrderedTree_eq, OrderedTree.rootSelfLoops_node]
    exact ⟨hv_eq, hs_eq, hm_eq, hr_eq⟩

@[simp] theorem rootedToOrderedTree_vertexCount {V : Type*} (P : RootedTreeMultigraph V)
    [Fintype V] : P.rootedToOrderedTree.vertexCount = P.vertexCount :=
  (rootedToOrderedTree_invariants_aux P.vertexCount P le_rfl).1

@[simp] theorem rootedToOrderedTree_totalSelfLoops {V : Type*} (P : RootedTreeMultigraph V)
    [Fintype V] : P.rootedToOrderedTree.totalSelfLoops = P.totalSelfLoops :=
  (rootedToOrderedTree_invariants_aux P.vertexCount P le_rfl).2.1

@[simp] theorem rootedToOrderedTree_totalMultEdges {V : Type*} (P : RootedTreeMultigraph V)
    [Fintype V] : P.rootedToOrderedTree.totalMultEdges = P.totalMultEdges :=
  (rootedToOrderedTree_invariants_aux P.vertexCount P le_rfl).2.2.1

@[simp] theorem rootedToOrderedTree_rootSelfLoops {V : Type*} (P : RootedTreeMultigraph V)
    [Fintype V] : P.rootedToOrderedTree.rootSelfLoops = P.selfLoops P.root :=
  (rootedToOrderedTree_invariants_aux P.vertexCount P le_rfl).2.2.2

/-- The `OrderedTree.branchKey` of `(P.rootEdgeMult v, P.descendantOrderedTree v)` agrees with
`(P.childSignature P.root v, P.descendantOrderedTree v)` in `ChildSignature ×ₗ OrderedTree`. -/
theorem branchKey_descendant_eq {V : Type*} (P : RootedTreeMultigraph V) [Fintype V] (v : V) :
    OrderedTree.branchKey (P.rootEdgeMult v, P.descendantOrderedTree v) =
      toLex (P.childSignature P.root v, P.descendantOrderedTree v) := by
  classical
  unfold OrderedTree.branchKey
  apply toLex.injective.eq_iff.mpr
  refine Prod.ext ?_ rfl
  refine ChildSignature.ext ?_ ?_ ?_ ?_ ?_
  · rw [← P.descendantSubgraph_rootedToOrderedTree v, rootedToOrderedTree_vertexCount,
      P.descendantSubgraph_vertexCount, childSignature_vertices]
  · rw [← P.descendantSubgraph_rootedToOrderedTree v, rootedToOrderedTree_totalSelfLoops,
      P.descendantSubgraph_totalSelfLoops, childSignature_selfLoops]
  · rw [← P.descendantSubgraph_rootedToOrderedTree v, rootedToOrderedTree_totalMultEdges,
      P.descendantSubgraph_totalMultEdges, childSignature_multEdges]
  · exact (childSignature_root_parentEdgeMult P v).symm
  · rw [← P.descendantSubgraph_rootedToOrderedTree v, rootedToOrderedTree_rootSelfLoops,
      P.descendantSubgraph_selfLoops, P.coe_descendantSubgraph_root, childSignature_childSelfLoops]

private theorem Iso.map_rootNeighbors_val {V : Type*} {W : Type*}
    {P : RootedTreeMultigraph V} {Q : RootedTreeMultigraph W} [Fintype V] [Fintype W]
    (e : P.Iso Q) : P.rootNeighbors.val.map e = Q.rootNeighbors.val := by
  have himg : P.rootNeighbors.map e.toTreeRootedIso.toEquiv.toEmbedding = Q.rootNeighbors := by
    ext w
    simp only [Finset.mem_map, mem_rootNeighbors_iff]
    constructor
    · rintro ⟨v, hv, rfl⟩
      change Q.graph.Adj Q.root (e v)
      rw [← e.map_root, e.map_adj_iff]
      exact hv
    · intro hw
      refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      rw [← e.map_adj_iff, e.map_root, e.apply_symm_apply]
      exact hw
  simpa [Finset.map_val] using congrArg Finset.val himg

private theorem Iso.rootedToOrderedTree_eq_aux :
    ∀ n : ℕ, ∀ {V : Type u} {W : Type v}
      (P : RootedTreeMultigraph V) (Q : RootedTreeMultigraph W) [Fintype V] [Fintype W],
      P.vertexCount ≤ n → P.Iso Q → Q.rootedToOrderedTree = P.rootedToOrderedTree := by
  intro n
  induction n with
  | zero =>
    intro V W P Q _ _ h _
    have hpos := P.vertexCount_pos
    omega
  | succ m ih =>
    intro V W P Q _ _ h e
    rw [Q.rootedToOrderedTree_eq, P.rootedToOrderedTree_eq]
    have hroot : Q.selfLoops Q.root = P.selfLoops P.root := by
      rw [← e.map_root, e.map_selfLoops]
    have hmap : (Q.rootNeighbors.val.map fun w ↦
          (Q.rootEdgeMult w, Q.descendantOrderedTree w)) =
        P.rootNeighbors.val.map fun v ↦
          (P.rootEdgeMult v, P.descendantOrderedTree v) := by
      rw [← e.map_rootNeighbors_val, Multiset.map_map]
      refine Multiset.map_congr rfl fun v hv ↦ ?_
      classical
      have hadj : P.graph.Adj P.root v := P.mem_rootNeighbors_iff.mp hv
      have hlt := P.descendantSubgraph_vertexCount_lt hadj
      have hsub := ih (P.descendantSubgraph v) (Q.descendantSubgraph (e v))
        (by omega) (e.restrictDescendant v)
      rw [P.descendantSubgraph_rootedToOrderedTree, Q.descendantSubgraph_rootedToOrderedTree]
        at hsub
      simp only [Function.comp_apply, e.map_rootEdgeMult, hsub]
    rw [hroot, hmap]

/-- Isomorphic finite rooted tree-like multigraphs have identical canonical `OrderedTree`s. -/
theorem Iso.rootedToOrderedTree_eq {V : Type u} {W : Type v}
    {P : RootedTreeMultigraph V} {Q : RootedTreeMultigraph W} [Fintype V] [Fintype W]
    (e : P.Iso Q) : Q.rootedToOrderedTree = P.rootedToOrderedTree :=
  Iso.rootedToOrderedTree_eq_aux P.vertexCount P Q le_rfl e

namespace IsoClass

/-- The canonical recursive `OrderedTree` associated to an isomorphism class `c : IsoClass`. -/
noncomputable def toOrderedTree (c : IsoClass) : OrderedTree :=
  Quotient.liftOn c (fun a ↦ a.2.rootedToOrderedTree) fun _ _ ⟨e⟩ ↦
    e.rootedToOrderedTree_eq.symm

@[simp, grind =] theorem toOrderedTree_toIsoClass {V : Type*} [Fintype V]
    (P : RootedTreeMultigraph V) : P.toIsoClass.toOrderedTree = P.rootedToOrderedTree :=
  ((P.isoEquivMap (Fintype.equivFin V)).symm.rootedToOrderedTree_eq).symm

@[simp] theorem vertexCount_toOrderedTree (c : IsoClass) :
    c.toOrderedTree.vertexCount = c.vertexCount := by
  obtain ⟨n, P, rfl⟩ := c.exists_rep; simp

@[simp] theorem totalSelfLoops_toOrderedTree (c : IsoClass) :
    c.toOrderedTree.totalSelfLoops = c.totalSelfLoops := by
  obtain ⟨n, P, rfl⟩ := c.exists_rep; simp

@[simp] theorem totalMultEdges_toOrderedTree (c : IsoClass) :
    c.toOrderedTree.totalMultEdges = c.totalMultEdges := by
  obtain ⟨n, P, rfl⟩ := c.exists_rep; simp

@[simp] theorem rootSelfLoops_toOrderedTree (c : IsoClass) :
    c.toOrderedTree.rootSelfLoops = c.rootSelfLoops := by
  obtain ⟨n, P, rfl⟩ := c.exists_rep; simp

end IsoClass

private theorem exists_equiv_of_multiset_map_eq {α β γ : Type*} (s : Finset α) (t : Finset β)
    (f : α → γ) (g : β → γ) (h : s.val.map f = t.val.map g) :
    ∃ e : {x // x ∈ s} ≃ {y // y ∈ t}, ∀ x : {x // x ∈ s}, f x.1 = g (e x).1 := by
  classical
  induction s using Finset.induction_on generalizing t with
  | empty =>
    have ht : t = ∅ := by rw [← Finset.val_eq_zero, ← Multiset.map_eq_zero (f := g), ← h]; rfl
    subst ht; exact ⟨Equiv.equivOfIsEmpty _ _, fun x ↦ (Finset.notMem_empty x.1 x.2).elim⟩
  | @insert a s ha ih =>
    rw [Finset.insert_val_of_notMem ha, Multiset.map_cons] at h
    rcases Multiset.mem_map.mp (h ▸ Multiset.mem_cons_self (f a) _) with ⟨b, hb_val, hgb⟩
    have hb : b ∈ t := hb_val
    have ht_cons : t.val = b ::ₘ (t.erase b).val := by
      rw [← Finset.insert_val_of_notMem (Finset.notMem_erase b t), Finset.insert_erase hb]
    rw [ht_cons, Multiset.map_cons, hgb, Multiset.cons_inj_right] at h
    obtain ⟨e', he'⟩ := ih (t.erase b) h
    let toFun : {x // x ∈ insert a s} → {y // y ∈ t} := fun x ↦
      if hxa : x.1 = a then ⟨b, hb⟩
      else ⟨(e' ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hxa⟩).1,
        Finset.mem_of_mem_erase (e' ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hxa⟩).2⟩
    let invFun : {y // y ∈ t} → {x // x ∈ insert a s} := fun y ↦
      if hyb : y.1 = b then ⟨a, Finset.mem_insert_self a s⟩
      else ⟨(e'.symm ⟨y.1, Finset.mem_erase.mpr ⟨hyb, y.2⟩⟩).1,
        Finset.mem_insert_of_mem (e'.symm ⟨y.1, Finset.mem_erase.mpr ⟨hyb, y.2⟩⟩).2⟩
    refine ⟨⟨toFun, invFun, fun ⟨x, hx⟩ ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩, fun ⟨x, hx⟩ ↦ ?_⟩
    · ext; dsimp [toFun, invFun]; split_ifs with hxa h1 h2
      · exact hxa.symm
      · exact (h1 rfl).elim
      · exact (Finset.ne_of_mem_erase
          (e' ⟨x, (Finset.mem_insert.mp hx).resolve_left hxa⟩).2 h2).elim
      · exact congrArg Subtype.val
          (e'.symm_apply_apply ⟨x, (Finset.mem_insert.mp hx).resolve_left hxa⟩)
    · ext; dsimp [toFun, invFun]; split_ifs with hyb h1 h2
      · exact hyb.symm
      · exact (h1 rfl).elim
      · exact (ha (h2 ▸ (e'.symm ⟨y, Finset.mem_erase.mpr ⟨hyb, hy⟩⟩).2)).elim
      · exact congrArg Subtype.val
          (e'.apply_symm_apply ⟨y, Finset.mem_erase.mpr ⟨hyb, hy⟩⟩)
    · dsimp [toFun]; split_ifs with hxa
      · exact hxa ▸ hgb.symm
      · exact he' ⟨x, (Finset.mem_insert.mp hx).resolve_left hxa⟩

private theorem toOrderedTree_injective_aux :
    ∀ n : ℕ, ∀ c₁ c₂ : IsoClass, c₁.vertexCount ≤ n →
      c₁.toOrderedTree = c₂.toOrderedTree → c₁ = c₂ := by
  intro n
  induction n with
  | zero =>
    intro c₁ _ h _
    have hpos := c₁.vertexCount_pos
    omega
  | succ m ih =>
    intro c₁ c₂ h hc_eq
    obtain ⟨n₁, P, rfl⟩ := c₁.exists_rep
    obtain ⟨n₂, Q, rfl⟩ := c₂.exists_rep
    simp only [IsoClass.toOrderedTree_toIsoClass] at hc_eq
    rw [P.rootedToOrderedTree_eq, Q.rootedToOrderedTree_eq] at hc_eq
    injection hc_eq with hroot hlist
    let : DecidableRel OrderedTree.branchRevLe := Classical.decRel _
    have hmultiset :
        (P.rootNeighbors.val.map fun v ↦
            (P.rootEdgeMult v, P.descendantOrderedTree v)) =
          Q.rootNeighbors.val.map fun w ↦
            (Q.rootEdgeMult w, Q.descendantOrderedTree w) := by
      rw [← Multiset.sort_eq
          (P.rootNeighbors.val.map fun v ↦ (P.rootEdgeMult v, P.descendantOrderedTree v))
          OrderedTree.branchRevLe,
        hlist, Multiset.sort_eq _ OrderedTree.branchRevLe]
    obtain ⟨e₀, he₀⟩ := exists_equiv_of_multiset_map_eq P.rootNeighbors Q.rootNeighbors
      (fun v ↦ (P.rootEdgeMult v, P.descendantOrderedTree v))
      (fun w ↦ (Q.rootEdgeMult w, Q.descendantOrderedTree w)) hmultiset
    let eP : P.isTree.children P.root P.root ≃ {x // x ∈ P.rootNeighbors} :=
      Equiv.subtypeEquivRight fun v ↦ by
        rw [P.isTree.mem_children_iff, ← P.isChild_def, P.mem_rootNeighbors_iff_isChild]
    let eQ : Q.isTree.children Q.root Q.root ≃ {y // y ∈ Q.rootNeighbors} :=
      Equiv.subtypeEquivRight fun w ↦ by
        rw [Q.isTree.mem_children_iff, ← Q.isChild_def, Q.mem_rootNeighbors_iff_isChild]
    let e₁ := (eP.trans e₀).trans eQ.symm
    have hpair (u : P.isTree.children P.root P.root) :
        (P.rootEdgeMult u.1, P.descendantOrderedTree u.1) =
          (Q.rootEdgeMult (e₁ u).1, Q.descendantOrderedTree (e₁ u).1) :=
      he₀ (eP u)
    have hedge (u : P.isTree.children P.root P.root) :
        Q.rootEdgeMult (e₁ u).1 = P.rootEdgeMult u.1 :=
      congrArg Prod.fst (hpair u).symm
    have hiso (u : P.isTree.children P.root P.root) :
        Nonempty ((P.descendantSubgraph u.1).Iso (Q.descendantSubgraph (e₁ u).1)) := by
      classical
      have hadj : P.graph.Adj P.root u.1 := P.mem_rootNeighbors_iff.mp (eP u).2
      have hlt := P.descendantSubgraph_vertexCount_lt hadj
      rw [IsoClass.vertexCount_toIsoClass] at h
      have hcl : (P.descendantSubgraph u.1).toIsoClass =
          (Q.descendantSubgraph (e₁ u).1).toIsoClass := by
        refine ih _ _ (by rw [IsoClass.vertexCount_toIsoClass]; omega) ?_
        simpa only [IsoClass.toOrderedTree_toIsoClass, P.descendantSubgraph_rootedToOrderedTree,
          Q.descendantSubgraph_rootedToOrderedTree] using congrArg Prod.snd (hpair u)
      exact (toIsoClass_eq_iff _ _).mp hcl
    rw [toIsoClass_eq_iff]
    exact ⟨Iso.mkFirstLevel hroot.symm e₁ (fun u ↦ Classical.choice (hiso u)) hedge⟩

namespace IsoClass

/-- `IsoClass.toOrderedTree` is injective: two finite rooted tree-like multigraphs are isomorphic
if and only if they have identical canonical `OrderedTree`s. -/
theorem toOrderedTree_injective : Function.Injective toOrderedTree :=
  fun c₁ c₂ h ↦ toOrderedTree_injective_aux c₁.vertexCount c₁ c₂ le_rfl h

/-- Two finite rooted tree-like multigraphs are isomorphic iff their canonical `OrderedTree`s are
equal. -/
theorem toIsoClass_eq_iff_rootedToOrderedTree_eq {V W : Type*} [Fintype V] [Fintype W]
    (P : RootedTreeMultigraph V) (Q : RootedTreeMultigraph W) :
    Nonempty (P.Iso Q) ↔ P.rootedToOrderedTree = Q.rootedToOrderedTree := by
  rw [← toIsoClass_eq_iff, ← toOrderedTree_toIsoClass P, ← toOrderedTree_toIsoClass Q]
  exact toOrderedTree_injective.eq_iff.symm

/-- Scoped canonical total linear order on `IsoClass` induced by `toOrderedTree` (kept scoped to
avoid introducing a global noncomputable `DecidableEq IsoClass` instance). -/
noncomputable scoped instance instLinearOrder : LinearOrder IsoClass :=
  LinearOrder.lift' toOrderedTree toOrderedTree_injective

end IsoClass

private noncomputable def childSortKey {V : Type*} (P : RootedTreeMultigraph V) [Fintype V]
    (v : V) : OrderDual (ChildSignature ×ₗ OrderedTree) ×ₗ Fin (Fintype.card V) :=
  toLex (OrderDual.toDual
    (OrderedTree.branchKey (P.rootEdgeMult v, P.descendantOrderedTree v)),
    Fintype.equivFin V v)

private theorem childSortKey_injective {V : Type*} (P : RootedTreeMultigraph V) [Fintype V] :
    Function.Injective (childSortKey P) := by
  intro v₁ v₂ h
  exact (Fintype.equivFin V).injective (congrArg Prod.snd (toLex.injective h))

private noncomputable def childSortRel {V : Type*} (P : RootedTreeMultigraph V) [Fintype V]
    (v₁ v₂ : V) : Prop :=
  childSortKey P v₁ ≤ childSortKey P v₂

private instance instIsTransChildSortRel {V : Type*} (P : RootedTreeMultigraph V) [Fintype V] :
    IsTrans V (childSortRel P) where
  trans _ _ _ := le_trans

private instance instAntisymmChildSortRel {V : Type*} (P : RootedTreeMultigraph V) [Fintype V] :
    Std.Antisymm (childSortRel P) where
  antisymm _ _ h₁ h₂ := childSortKey_injective P (le_antisymm h₁ h₂)

private instance instTotalChildSortRel {V : Type*} (P : RootedTreeMultigraph V) [Fintype V] :
    Std.Total (childSortRel P) where
  total _ _ := le_total _ _

/-- The canonically tie-broken left-to-right ordering of the root children `P.rootNeighbors`
induced by `OrderedTree.branchKey` (combining Section 3.1 criteria (a)–(d) with recursive
`OrderedTree` tie-breaking). -/
noncomputable def canonicalChildOrderList {V : Type*} (P : RootedTreeMultigraph V) [Fintype V] :
    List V :=
  let : DecidableRel (childSortRel P) := Classical.decRel _
  P.rootNeighbors.val.sort (childSortRel P)

/-- The canonical tie-broken child order `P.canonicalChildOrderList` is a valid canonical child
ordering under criteria (a)–(d) (`P.IsCanonicallyOrderedAt P.root`). -/
theorem isCanonicallyOrderedAt_canonicalChildOrderList {V : Type*} (P : RootedTreeMultigraph V)
    [Fintype V] : P.IsCanonicallyOrderedAt P.root P.canonicalChildOrderList := by
  classical
  unfold canonicalChildOrderList
  rw [isCanonicallyOrderedAt_def]
  have hmem_sort : ∀ v : V,
      v ∈ P.rootNeighbors.val.sort (childSortRel P) ↔ v ∈ P.rootNeighbors := by
    intro v; rw [Multiset.mem_sort]; rfl
  have hcoe : (P.rootNeighbors.val.sort (childSortRel P) : Multiset V) = P.rootNeighbors.val :=
    Multiset.sort_eq P.rootNeighbors.val (childSortRel P)
  have hnodup : (P.rootNeighbors.val.sort (childSortRel P)).Nodup := by
    rw [← Multiset.coe_nodup, hcoe]; exact P.rootNeighbors.nodup
  have hpw_r : (P.rootNeighbors.val.sort (childSortRel P)).Pairwise (childSortRel P) :=
    Multiset.pairwise_sort _ (childSortRel P)
  refine ⟨hnodup, fun v ↦ ?_, hpw_r.imp fun {v₁ v₂} hle ↦ ?_⟩
  · rw [hmem_sort, P.mem_rootNeighbors_iff_isChild]
  · have hkey : OrderedTree.branchKey (P.rootEdgeMult v₂, P.descendantOrderedTree v₂) ≤
        OrderedTree.branchKey (P.rootEdgeMult v₁, P.descendantOrderedTree v₁) :=
      Prod.Lex.le_iff.mp hle |>.elim
        (fun hlt ↦ le_of_lt (OrderDual.ofDual_lt_ofDual.mpr hlt))
        (fun heq ↦ le_of_eq (congrArg OrderDual.ofDual heq.1).symm)
    rw [P.branchKey_descendant_eq v₁, P.branchKey_descendant_eq v₂] at hkey
    exact (Prod.Lex.toLex_le_toLex.mp hkey).elim le_of_lt fun heq ↦ le_of_eq heq.1

/-- On `tieBreakMultigraphFin9`, recursive canonical representation separates the two branches `1`
($P_4$) and `5` ($K_{1,3}$) that tied under flat criteria (a)–(d) in Section 3.1. -/
theorem tieBreak_descendant_orderedTree_ne :
    tieBreakMultigraphFin9.descendantOrderedTree 1 ≠
      tieBreakMultigraphFin9.descendantOrderedTree 5 := by
  classical
  intro heq
  rw [← tieBreakMultigraphFin9.descendantSubgraph_rootedToOrderedTree 1,
    ← tieBreakMultigraphFin9.descendantSubgraph_rootedToOrderedTree 5] at heq
  exact counterexample_flat_a_to_d_not_unique.2.2
    ((IsoClass.toIsoClass_eq_iff_rootedToOrderedTree_eq _ _).mpr heq)

end CanonicalOrderedTree

end RootedTreeMultigraph

end Papers.arxiv_2510_22302
