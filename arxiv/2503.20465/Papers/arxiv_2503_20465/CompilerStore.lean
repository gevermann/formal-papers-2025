module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziad Ismaili Alaoui, Detlef Plump,
   "Linear-Time Graph Programs without Preconditions", arXiv:2503.20465,
   https://arxiv.org/abs/2503.20465, DOI: https://doi.org/10.4204/EPTCS.417.3. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_20465.HostGraph
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Nodup

/-!
# GP 2 Compiler Graph Representations: Legacy (2020) vs. Enhanced Indexed Store

Formalizes the two GP 2 compiler enhancements introduced in Ziad Ismaili Alaoui and Detlef Plump,
*"Linear-Time Graph Programs without Preconditions"* (`arXiv:2503.20465`, Sections 2–5), together
with the 2020 legacy linked-list representation for exact complexity comparison:

1. **First Compiler Enhancement (Section 3, `main.tex:121-141`)**: each node stores a `5 × 3`
   (`15`-cell) array of linked lists of incident edges partitioned by `(EdgeMark, EdgeOrientation)`,
   enabling `O(1)` lookup of an incident edge with a specific mark and orientation.
2. **Second Compiler Enhancement (Section 5, `main.tex:154-177`)**: nodes are partitioned into
   `5` global linked lists indexed by `NodeMark` (plus a root pointer list), enabling `O(1)`
   lookup of a node with any specified mark.
3. **Legacy 2020 Compiler Model (Sections 2 & 4, `main.tex:117, 149`)**: single global node list
   and mark-agnostic incident edge lists, with exact linked-list scan attempt counter
   `listScanAttempts`.

## Main definitions

- `TimedResult`: value paired with an explicit primitive operation count.
- `IndexedGraphStore` and `IndexedGraphStore.Valid`: enhanced GP 2 runtime graph data structure.
- `IndexedGraphStore.findNodeByMark`, `findIncidentEdge`, `findNonLoopIncidentEdge`, `findRoot`,
  `isIsolatedNode`: `O(1)` matching queries.
- `IndexedGraphStore.updateNodeMark`, `updateRoot`, `updateNodeLabel`, `updateEdgeMark`:
  invariant-preserving `O(1)` doubly-linked-list splice updates.
- `LegacyGraphStore` and `listScanAttempts`: 2020 compiler representation and exact scan cost.

## Main results

- `IndexedGraphStore.Valid.sum_nodeLists_length` and `sum_edgeLists_length`: exact partition
  conservation across the 5 node buckets and 15 edge buckets per node.
- `IndexedGraphStore.findNodeByMark_eq_none_iff`, `findIncidentEdge_eq_none_iff`,
  `findNonLoopIncidentEdge_eq_none_iff`, `findRoot_eq_none_iff`, `isIsolatedNode_eq_true_iff`:
  soundness and completeness of all constant-time lookup operations.
- `IndexedGraphStore.Valid.updateNodeMark`, `updateRoot`, `updateNodeLabel`, `updateEdgeMark`:
  invariant preservation under graph updates.
-/

public section

namespace Papers.arxiv_2503_20465

/-- A computation result paired with its exact primitive operation count. -/
@[ext]
structure TimedResult (α : Type*) where
  /-- Returned value. -/
  val : α
  /-- Exact primitive operation count incurred. -/
  cost : ℕ

/-- Enhanced GP 2 runtime graph store (`main.tex:121-141, 154-177`): 5 global node lists indexed
by `NodeMark`, a `5 × 3` array of incident edge lists per node indexed by
`(EdgeMark, EdgeOrientation)`, and a root pointer list. -/
@[ext]
structure IndexedGraphStore {V E NL : Type*} (G : HostGraph V E NL) where
  /-- Five global linked lists of nodes partitioned by mark (`main.tex:154`). -/
  nodeLists : NodeMark → List V
  /-- Per-node `5 × 3` array of linked lists of incident edges (`main.tex:121`). -/
  edgeLists : V → EdgeMark → EdgeOrientation → List E
  /-- Pointer list of rooted nodes (`main.tex:69`). -/
  rootList : List V

namespace IndexedGraphStore

variable {V E NL : Type*} {G : HostGraph V E NL}

/-- Representation invariant stating that all buckets in `IndexedGraphStore` are duplicate-free
and partition nodes by mark, incident edges by `(mark, orientation)`, and roots accurately. -/
structure Valid [DecidableEq V] (S : IndexedGraphStore G) : Prop where
  /-- Every node-mark bucket has no duplicates. -/
  nodeLists_nodup : ∀ m : NodeMark, (S.nodeLists m).Nodup
  /-- Node-mark buckets contain precisely the vertices with that mark. -/
  mem_nodeLists : ∀ (m : NodeMark) (v : V), v ∈ S.nodeLists m ↔ G.nodeMark v = m
  /-- Every per-node `(mark, orientation)` edge bucket has no duplicates. -/
  edgeLists_nodup : ∀ (v : V) (m : EdgeMark) (o : EdgeOrientation), (S.edgeLists v m o).Nodup
  /-- Edge buckets contain precisely the incident edges of matching mark and orientation. -/
  mem_edgeLists : ∀ (v : V) (m : EdgeMark) (o : EdgeOrientation) (e : E),
    e ∈ S.edgeLists v m o ↔ G.edgeMark e = m ∧ G.edgeOrientation v e = some o
  /-- Root list has no duplicates. -/
  rootList_nodup : S.rootList.Nodup
  /-- Root list contains precisely the rooted vertices. -/
  mem_rootList : ∀ v : V, v ∈ S.rootList ↔ G.isRoot v = true

/-- Build a valid `IndexedGraphStore` from explicit duplicate-free enumerations of `V` and `E`. -/
def ofEnumerations [DecidableEq V] (G : HostGraph V E NL) (vs : List V) (es : List E) :
    IndexedGraphStore G where
  nodeLists m := vs.filter (fun v ↦ decide (G.nodeMark v = m))
  edgeLists v m o :=
    es.filter (fun e ↦ decide (G.edgeMark e = m ∧ G.edgeOrientation v e = some o))
  rootList := vs.filter (fun v ↦ G.isRoot v)

/-- `ofEnumerations` satisfies `Valid` whenever `vs` and `es` enumerate `V` and `E` without
duplicates. -/
theorem valid_ofEnumerations [DecidableEq V] (G : HostGraph V E NL) {vs : List V} {es : List E}
    (hvs_nodup : vs.Nodup) (hvs_mem : ∀ v : V, v ∈ vs)
    (hes_nodup : es.Nodup) (hes_mem : ∀ e : E, e ∈ es) :
    (ofEnumerations G vs es).Valid where
  nodeLists_nodup m := hvs_nodup.filter _
  mem_nodeLists m v := by
    simp [ofEnumerations, hvs_mem v]
  edgeLists_nodup v m o := hes_nodup.filter _
  mem_edgeLists v m o e := by
    simp [ofEnumerations, hes_mem e]
  rootList_nodup := hvs_nodup.filter _
  mem_rootList v := by
    simp [ofEnumerations, hvs_mem v]

/-- Build a valid `IndexedGraphStore` for any finite host graph. -/
noncomputable def ofHostGraph [Fintype V] [Fintype E] [DecidableEq V] (G : HostGraph V E NL) :
    IndexedGraphStore G :=
  ofEnumerations G Finset.univ.toList Finset.univ.toList

/-- `ofHostGraph` always satisfies the representation invariant `Valid`. -/
theorem valid_ofHostGraph [Fintype V] [Fintype E] [DecidableEq V] (G : HostGraph V E NL) :
    (ofHostGraph G).Valid :=
  valid_ofEnumerations G (Finset.nodup_toList _) (fun _ ↦ Finset.mem_toList.mpr (Finset.mem_univ _))
    (Finset.nodup_toList _) (fun _ ↦ Finset.mem_toList.mpr (Finset.mem_univ _))

/-- Sum of lengths of the 5 global node lists equals `|V|` (`main.tex:154`). -/
theorem Valid.sum_nodeLists_length [Fintype V] [DecidableEq V] {S : IndexedGraphStore G}
    (hS : S.Valid) :
    ∑ m : NodeMark, (S.nodeLists m).length = Fintype.card V := by
  have hlen : ∀ m : NodeMark,
      (S.nodeLists m).length = (Finset.univ.filter (fun v : V ↦ G.nodeMark v = m)).card := by
    intro m
    rw [← List.toFinset_card_of_nodup (hS.nodeLists_nodup m)]
    congr 1
    ext v
    simp [hS.mem_nodeLists]
  simp_rw [hlen]
  rw [← Finset.card_biUnion]
  · congr 1
    ext v
    simp
  · intro m₁ _ m₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
    exact hne (hv₁.symm.trans hv₂)

/-- Sum of lengths of the `5 × 3 = 15` edge lists at vertex `v` equals the number of edges
incident to `v` (`main.tex:121`). -/
theorem Valid.sum_edgeLists_length [Fintype E] [DecidableEq V]
    {S : IndexedGraphStore G} (hS : S.Valid) (v : V) :
    ∑ m : EdgeMark, ∑ o : EdgeOrientation, (S.edgeLists v m o).length =
      (Finset.univ.filter (fun e : E ↦ G.IsIncident v e)).card := by
  classical
  have hlen : ∀ (m : EdgeMark) (o : EdgeOrientation),
      (S.edgeLists v m o).length =
        (Finset.univ.filter (fun e : E ↦ G.edgeMark e = m ∧ G.edgeOrientation v e = some o)).card :=
    by
      intro m o
      rw [← List.toFinset_card_of_nodup (hS.edgeLists_nodup v m o)]
      congr 1
      ext e
      simp [hS.mem_edgeLists]
  simp_rw [hlen]
  rw [← Fintype.sum_prod_type']
  rw [← Finset.card_biUnion]
  · congr 1
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, Prod.exists]
    constructor
    · rintro ⟨m, o, _, ho⟩
      exact (HostGraph.exists_edgeOrientation_iff G v e).mp ⟨o, ho⟩
    · intro hinc
      rcases (HostGraph.exists_edgeOrientation_iff G v e).mpr hinc with ⟨o, ho⟩
      exact ⟨G.edgeMark e, o, rfl, ho⟩
  · intro p₁ _ p₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
    apply hne
    ext
    · exact he₁.1.symm.trans he₂.1
    · exact Option.some.inj (he₁.2.symm.trans he₂.2)

/-- Constant-time (`cost = 1`) lookup of a node with mark `m` via the head of `nodeLists m`
(`main.tex:154`). -/
@[expose]
def findNodeByMark (S : IndexedGraphStore G) (m : NodeMark) : TimedResult (Option V) :=
  ⟨(S.nodeLists m).head?, 1⟩

/-- `findNodeByMark` always takes exactly 1 operation. -/
@[simp]
theorem findNodeByMark_cost (S : IndexedGraphStore G) (m : NodeMark) :
    (S.findNodeByMark m).cost = 1 := rfl

/-- If `findNodeByMark` returns `some v`, then `v` has mark `m`. -/
theorem Valid.findNodeByMark_eq_some [DecidableEq V] {S : IndexedGraphStore G} (hS : S.Valid)
    {m : NodeMark} {v : V} (hv : (S.findNodeByMark m).val = some v) :
    G.nodeMark v = m :=
  (hS.mem_nodeLists m v).mp (List.mem_of_head? hv)

/-- `findNodeByMark` returns `none` iff no vertex in `G` has mark `m`. -/
theorem Valid.findNodeByMark_eq_none_iff [DecidableEq V] {S : IndexedGraphStore G} (hS : S.Valid)
    (m : NodeMark) :
    (S.findNodeByMark m).val = none ↔ ∀ v : V, G.nodeMark v ≠ m := by
  simp only [findNodeByMark, List.head?_eq_none_iff]
  constructor
  · intro hnil v hv
    have hmem : v ∈ S.nodeLists m := (hS.mem_nodeLists m v).mpr hv
    simp [hnil] at hmem
  · intro hnone
    cases h : S.nodeLists m with
    | nil => rfl
    | cons v _ =>
      exfalso
      have hmem : v ∈ S.nodeLists m := by simp [h]
      exact hnone v ((hS.mem_nodeLists m v).mp hmem)

/-- `findNodeByMark` succeeds iff some vertex in `G` has mark `m`. -/
theorem Valid.findNodeByMark_isSome_iff [DecidableEq V] {S : IndexedGraphStore G} (hS : S.Valid)
    (m : NodeMark) :
    (S.findNodeByMark m).val.isSome ↔ ∃ v : V, G.nodeMark v = m := by
  cases h : (S.findNodeByMark m).val with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists]
    exact (hS.findNodeByMark_eq_none_iff m).mp h
  | some v =>
    simp only [Option.isSome_some, true_iff]
    exact ⟨v, hS.findNodeByMark_eq_some h⟩

/-- Constant-time (`cost = 1`) lookup of an incident edge at `v` with mark `m` and orientation `o`
(`main.tex:121`). -/
@[expose]
def findIncidentEdge (S : IndexedGraphStore G) (v : V) (m : EdgeMark) (o : EdgeOrientation) :
    TimedResult (Option E) :=
  ⟨(S.edgeLists v m o).head?, 1⟩

/-- `findIncidentEdge` always takes exactly 1 operation. -/
@[simp]
theorem findIncidentEdge_cost (S : IndexedGraphStore G) (v : V) (m : EdgeMark)
    (o : EdgeOrientation) :
    (S.findIncidentEdge v m o).cost = 1 := rfl

/-- If `findIncidentEdge` returns `some e`, then `e` has mark `m` and orientation `o` at `v`. -/
theorem Valid.findIncidentEdge_eq_some [DecidableEq V] {S : IndexedGraphStore G} (hS : S.Valid)
    {v : V} {m : EdgeMark} {o : EdgeOrientation} {e : E}
    (he : (S.findIncidentEdge v m o).val = some e) :
    G.edgeMark e = m ∧ G.edgeOrientation v e = some o :=
  (hS.mem_edgeLists v m o e).mp (List.mem_of_head? he)

/-- `findIncidentEdge` returns `none` iff no edge has mark `m` and orientation `o` at `v`. -/
theorem Valid.findIncidentEdge_eq_none_iff [DecidableEq V] {S : IndexedGraphStore G} (hS : S.Valid)
    (v : V) (m : EdgeMark) (o : EdgeOrientation) :
    (S.findIncidentEdge v m o).val = none ↔
      ∀ e : E, ¬ (G.edgeMark e = m ∧ G.edgeOrientation v e = some o) := by
  simp only [findIncidentEdge, List.head?_eq_none_iff]
  constructor
  · intro hnil e he
    have hmem : e ∈ S.edgeLists v m o := (hS.mem_edgeLists v m o e).mpr he
    simp [hnil] at hmem
  · intro hnone
    cases h : S.edgeLists v m o with
    | nil => rfl
    | cons e _ =>
      exfalso
      have hmem : e ∈ S.edgeLists v m o := by simp [h]
      exact hnone e ((hS.mem_edgeLists v m o e).mp hmem)

/-- Constant-time (`cost ≤ 2`) lookup of a non-loop incident edge at `v` of mark `m` (checking
`outgoing` then `incoming`, as used by undirected DFS in `is-connected` and
`component-numbering`). -/
@[expose]
def findNonLoopIncidentEdge (S : IndexedGraphStore G) (v : V) (m : EdgeMark) :
    TimedResult (Option E) :=
  match (S.edgeLists v m .outgoing).head? with
  | some e => ⟨some e, 1⟩
  | none => ⟨(S.edgeLists v m .incoming).head?, 2⟩

/-- `findNonLoopIncidentEdge` always takes at most 2 operations. -/
theorem findNonLoopIncidentEdge_cost_le (S : IndexedGraphStore G) (v : V) (m : EdgeMark) :
    (S.findNonLoopIncidentEdge v m).cost ≤ 2 := by
  unfold findNonLoopIncidentEdge
  cases (S.edgeLists v m .outgoing).head? <;> simp

/-- Soundness of `findNonLoopIncidentEdge`. -/
theorem Valid.findNonLoopIncidentEdge_eq_some [DecidableEq V] {S : IndexedGraphStore G}
    (hS : S.Valid) {v : V} {m : EdgeMark} {e : E}
    (he : (S.findNonLoopIncidentEdge v m).val = some e) :
    G.edgeMark e = m ∧
      (G.edgeOrientation v e = some .outgoing ∨ G.edgeOrientation v e = some .incoming) := by
  unfold findNonLoopIncidentEdge at he
  cases hout : (S.edgeLists v m .outgoing).head? with
  | some e' =>
    simp only [hout] at he
    cases he
    have hmem := (hS.mem_edgeLists v m .outgoing e).mp (List.mem_of_head? hout)
    exact ⟨hmem.1, Or.inl hmem.2⟩
  | none =>
    simp only [hout] at he
    have hmem := (hS.mem_edgeLists v m .incoming e).mp (List.mem_of_head? he)
    exact ⟨hmem.1, Or.inr hmem.2⟩

/-- Completeness of `findNonLoopIncidentEdge`. -/
theorem Valid.findNonLoopIncidentEdge_eq_none_iff [DecidableEq V] {S : IndexedGraphStore G}
    (hS : S.Valid) (v : V) (m : EdgeMark) :
    (S.findNonLoopIncidentEdge v m).val = none ↔
      ∀ e : E, G.edgeMark e = m →
        G.edgeOrientation v e ≠ some .outgoing ∧ G.edgeOrientation v e ≠ some .incoming := by
  unfold findNonLoopIncidentEdge
  cases hout : (S.edgeLists v m .outgoing).head? with
  | some e =>
    simp only [reduceCtorEq, false_iff, not_forall]
    have hmem := (hS.mem_edgeLists v m .outgoing e).mp (List.mem_of_head? hout)
    exact ⟨e, hmem.1, fun h ↦ h.1 hmem.2⟩
  | none =>
    have hnoOut := (hS.findIncidentEdge_eq_none_iff v m .outgoing).mp hout
    have hnoIn := hS.findIncidentEdge_eq_none_iff v m .incoming
    simp only [findIncidentEdge] at hnoIn
    rw [hnoIn]
    constructor
    · intro h e hm
      exact ⟨fun ho ↦ hnoOut e ⟨hm, ho⟩, fun hi ↦ h e ⟨hm, hi⟩⟩
    · intro h e ⟨hm, hi⟩
      exact (h e hm).2 hi

/-- Constant-time (`cost = 1`) lookup of a rooted node via the head of `rootList`
(`main.tex:69`). -/
@[expose]
def findRoot (S : IndexedGraphStore G) : TimedResult (Option V) :=
  ⟨S.rootList.head?, 1⟩

/-- `findRoot` always takes exactly 1 operation. -/
@[simp]
theorem findRoot_cost (S : IndexedGraphStore G) : (S.findRoot).cost = 1 := rfl

/-- Soundness of `findRoot`. -/
theorem Valid.findRoot_eq_some [DecidableEq V] {S : IndexedGraphStore G} (hS : S.Valid) {v : V}
    (hv : S.findRoot.val = some v) : G.isRoot v = true :=
  (hS.mem_rootList v).mp (List.mem_of_head? hv)

/-- Completeness of `findRoot`. -/
theorem Valid.findRoot_eq_none_iff [DecidableEq V] {S : IndexedGraphStore G} (hS : S.Valid) :
    S.findRoot.val = none ↔ G.NoRoot := by
  simp only [findRoot, List.head?_eq_none_iff, HostGraph.noRoot_iff]
  constructor
  · intro hnil v
    by_contra h
    have ht : G.isRoot v = true := by cases h' : G.isRoot v <;> simp_all
    have hmem := (hS.mem_rootList v).mpr ht
    simp [hnil] at hmem
  · intro hno
    cases h : S.rootList with
    | nil => rfl
    | cons v _ =>
      exfalso
      have hmem : v ∈ S.rootList := by simp [h]
      have ht := (hS.mem_rootList v).mp hmem
      simp [hno v] at ht

/-- Constant-time (`cost = 15`) isolation check inspecting the heads of all `5 × 3 = 15` incident
edge lists of `v` (`main.tex:121, 146`). -/
@[expose]
def isIsolatedNode (S : IndexedGraphStore G) (v : V) : TimedResult Bool :=
  let allEmpty :=
    (S.edgeLists v .unmarked .incoming).isEmpty &&
    (S.edgeLists v .unmarked .outgoing).isEmpty &&
    (S.edgeLists v .unmarked .loop).isEmpty &&
    (S.edgeLists v .dashed .incoming).isEmpty &&
    (S.edgeLists v .dashed .outgoing).isEmpty &&
    (S.edgeLists v .dashed .loop).isEmpty &&
    (S.edgeLists v .red .incoming).isEmpty &&
    (S.edgeLists v .red .outgoing).isEmpty &&
    (S.edgeLists v .red .loop).isEmpty &&
    (S.edgeLists v .green .incoming).isEmpty &&
    (S.edgeLists v .green .outgoing).isEmpty &&
    (S.edgeLists v .green .loop).isEmpty &&
    (S.edgeLists v .blue .incoming).isEmpty &&
    (S.edgeLists v .blue .outgoing).isEmpty &&
    (S.edgeLists v .blue .loop).isEmpty
  ⟨allEmpty, 15⟩

/-- `isIsolatedNode` always takes exactly 15 bucket-head checks. -/
@[simp]
theorem isIsolatedNode_cost (S : IndexedGraphStore G) (v : V) :
    (S.isIsolatedNode v).cost = 15 := rfl

/-- `isIsolatedNode` returns `true` iff `v` has no incident edges. -/
theorem Valid.isIsolatedNode_eq_true_iff [DecidableEq V] {S : IndexedGraphStore G} (hS : S.Valid)
    (v : V) :
    (S.isIsolatedNode v).val = true ↔ ∀ e : E, ¬ G.IsIncident v e := by
  have hall : (S.isIsolatedNode v).val = true ↔
      ∀ (m : EdgeMark) (o : EdgeOrientation), S.edgeLists v m o = [] := by
    unfold isIsolatedNode
    simp only [Bool.and_eq_true, List.isEmpty_iff]
    constructor
    · intro h m o
      cases m <;> cases o <;> simp_all
    · intro h
      simp [h]
  rw [hall]
  constructor
  · intro h e hinc
    rcases (HostGraph.exists_edgeOrientation_iff G v e).mpr hinc with ⟨o, ho⟩
    have hmem : e ∈ S.edgeLists v (G.edgeMark e) o := (hS.mem_edgeLists v _ o e).mpr ⟨rfl, ho⟩
    rw [h (G.edgeMark e) o] at hmem
    simp at hmem
  · intro hno m o
    cases hl : S.edgeLists v m o with
    | nil => rfl
    | cons e _ =>
      exfalso
      have hmem : e ∈ S.edgeLists v m o := by simp [hl]
      have ⟨_, ho⟩ := (hS.mem_edgeLists v m o e).mp hmem
      exact hno e ((HostGraph.exists_edgeOrientation_iff G v e).mp ⟨o, ho⟩)

private def listInsertNodup {α : Type*} [DecidableEq α] (a : α) (l : List α) : List α :=
  if a ∈ l then l else a :: l

private theorem nodup_listInsertNodup {α : Type*} [DecidableEq α] {a : α} {l : List α}
    (hl : l.Nodup) : (listInsertNodup a l).Nodup := by
  unfold listInsertNodup
  split_ifs with h
  · exact hl
  · exact List.nodup_cons.mpr ⟨h, hl⟩

private theorem mem_listInsertNodup {α : Type*} [DecidableEq α] (a x : α) (l : List α) :
    x ∈ listInsertNodup a l ↔ x = a ∨ x ∈ l := by
  unfold listInsertNodup
  split_ifs with h
  · constructor
    · intro hx; exact Or.inr hx
    · rintro (rfl | hx)
      · exact h
      · exact hx
  · simp

private theorem mem_erase_of_nodup {α : Type*} [DecidableEq α] {a x : α} {l : List α}
    (hl : l.Nodup) : x ∈ l.erase a ↔ x ≠ a ∧ x ∈ l :=
  hl.mem_erase_iff

/-- Constant-time (`cost = 2`: doubly-linked-list splice out of old bucket and insert into new
bucket) node-mark update on `IndexedGraphStore`. -/
def updateNodeMark [DecidableEq V] (S : IndexedGraphStore G) (v : V) (m' : NodeMark) :
    TimedResult (IndexedGraphStore (G.setNodeMark v m')) :=
  let nl (m : NodeMark) : List V :=
    if m = m' then listInsertNodup v (S.nodeLists m) else (S.nodeLists m).erase v
  ⟨⟨nl, S.edgeLists, S.rootList⟩, 2⟩

/-- `updateNodeMark` always takes 2 pointer operations. -/
@[simp]
theorem updateNodeMark_cost [DecidableEq V] (S : IndexedGraphStore G) (v : V) (m' : NodeMark) :
    (S.updateNodeMark v m').cost = 2 := by rfl

/-- `updateNodeMark` preserves `Valid`. -/
theorem Valid.updateNodeMark [DecidableEq V] {S : IndexedGraphStore G} (hS : S.Valid)
    (v : V) (m' : NodeMark) : (S.updateNodeMark v m').val.Valid where
  nodeLists_nodup m := by
    dsimp [IndexedGraphStore.updateNodeMark]
    split_ifs
    · exact nodup_listInsertNodup (hS.nodeLists_nodup m)
    · exact (hS.nodeLists_nodup m).erase v
  mem_nodeLists m w := by
    dsimp [IndexedGraphStore.updateNodeMark]
    split_ifs with hm
    · rw [mem_listInsertNodup, hS.mem_nodeLists, HostGraph.setNodeMark_nodeMark]
      by_cases hw : w = v
      · simp [hw, hm]
      · simp [hw]
    · rw [mem_erase_of_nodup (hS.nodeLists_nodup m), hS.mem_nodeLists,
        HostGraph.setNodeMark_nodeMark]
      by_cases hw : w = v
      · simp [hw, Ne.symm hm]
      · simp [hw]
  edgeLists_nodup := hS.edgeLists_nodup
  mem_edgeLists w m o e := by
    dsimp [IndexedGraphStore.updateNodeMark]
    rw [hS.mem_edgeLists, (HostGraph.setNodeMark_sameStructure G v m').edgeOrientation_eq]
  rootList_nodup := hS.rootList_nodup
  mem_rootList := hS.mem_rootList

/-- Constant-time (`cost = 1`) root-flag update on `IndexedGraphStore`. -/
def updateRoot [DecidableEq V] (S : IndexedGraphStore G) (v : V) (b : Bool) :
    TimedResult (IndexedGraphStore (G.setRoot v b)) :=
  let rl := if b then listInsertNodup v S.rootList else S.rootList.erase v
  ⟨⟨S.nodeLists, S.edgeLists, rl⟩, 1⟩

/-- `updateRoot` always takes 1 pointer operation. -/
@[simp]
theorem updateRoot_cost [DecidableEq V] (S : IndexedGraphStore G) (v : V) (b : Bool) :
    (S.updateRoot v b).cost = 1 := by rfl

/-- `updateRoot` preserves `Valid`. -/
theorem Valid.updateRoot [DecidableEq V] {S : IndexedGraphStore G} (hS : S.Valid)
    (v : V) (b : Bool) : (S.updateRoot v b).val.Valid where
  nodeLists_nodup := hS.nodeLists_nodup
  mem_nodeLists := hS.mem_nodeLists
  edgeLists_nodup := hS.edgeLists_nodup
  mem_edgeLists w m o e := by
    dsimp [IndexedGraphStore.updateRoot]
    rw [hS.mem_edgeLists, (HostGraph.setRoot_sameStructure G v b).edgeOrientation_eq]
  rootList_nodup := by
    dsimp [IndexedGraphStore.updateRoot]
    cases b
    · exact hS.rootList_nodup.erase v
    · exact nodup_listInsertNodup hS.rootList_nodup
  mem_rootList w := by
    dsimp [IndexedGraphStore.updateRoot]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [mem_erase_of_nodup hS.rootList_nodup, hS.mem_rootList, HostGraph.setRoot_isRoot]
      by_cases hw : w = v <;> simp [hw]
    · simp only [↓reduceIte]
      rw [mem_listInsertNodup, hS.mem_rootList, HostGraph.setRoot_isRoot]
      by_cases hw : w = v <;> simp [hw]

/-- Constant-time (`cost = 1`) node-label update on `IndexedGraphStore`. -/
def updateNodeLabel [DecidableEq V] (S : IndexedGraphStore G) (v : V) (lbl : NL) :
    TimedResult (IndexedGraphStore (G.setNodeLabel v lbl)) :=
  ⟨⟨S.nodeLists, S.edgeLists, S.rootList⟩, 1⟩

/-- `updateNodeLabel` always takes 1 operation. -/
@[simp]
theorem updateNodeLabel_cost [DecidableEq V] (S : IndexedGraphStore G) (v : V) (lbl : NL) :
    (S.updateNodeLabel v lbl).cost = 1 := by rfl

/-- `updateNodeLabel` preserves `Valid`. -/
theorem Valid.updateNodeLabel [DecidableEq V] {S : IndexedGraphStore G} (hS : S.Valid)
    (v : V) (lbl : NL) : (S.updateNodeLabel v lbl).val.Valid where
  nodeLists_nodup := hS.nodeLists_nodup
  mem_nodeLists := hS.mem_nodeLists
  edgeLists_nodup := hS.edgeLists_nodup
  mem_edgeLists w m o e := by
    dsimp [IndexedGraphStore.updateNodeLabel]
    rw [hS.mem_edgeLists, (HostGraph.setNodeLabel_sameStructure G v lbl).edgeOrientation_eq]
  rootList_nodup := hS.rootList_nodup
  mem_rootList := hS.mem_rootList

/-- Constant-time (`cost = 4`: doubly-linked-list splice at `src e` and `tgt e`) edge-mark update
on `IndexedGraphStore`. -/
def updateEdgeMark [DecidableEq V] [DecidableEq E] (S : IndexedGraphStore G) (e : E)
    (m' : EdgeMark) : TimedResult (IndexedGraphStore (G.setEdgeMark e m')) :=
  let el (v : V) (m : EdgeMark) (o : EdgeOrientation) : List E :=
    if G.edgeOrientation v e = some o then
      if m = m' then listInsertNodup e (S.edgeLists v m o) else (S.edgeLists v m o).erase e
    else
      S.edgeLists v m o
  ⟨⟨S.nodeLists, el, S.rootList⟩, 4⟩

/-- `updateEdgeMark` always takes 4 pointer operations. -/
@[simp]
theorem updateEdgeMark_cost [DecidableEq V] [DecidableEq E] (S : IndexedGraphStore G) (e : E)
    (m' : EdgeMark) :
    (S.updateEdgeMark e m').cost = 4 := by rfl

/-- `updateEdgeMark` preserves `Valid`. -/
theorem Valid.updateEdgeMark [DecidableEq V] [DecidableEq E] {S : IndexedGraphStore G}
    (hS : S.Valid) (e : E) (m' : EdgeMark) : (S.updateEdgeMark e m').val.Valid where
  nodeLists_nodup := hS.nodeLists_nodup
  mem_nodeLists := hS.mem_nodeLists
  edgeLists_nodup v m o := by
    dsimp [IndexedGraphStore.updateEdgeMark]
    split_ifs
    · exact nodup_listInsertNodup (hS.edgeLists_nodup v m o)
    · exact (hS.edgeLists_nodup v m o).erase e
    · exact hS.edgeLists_nodup v m o
  mem_edgeLists v m o f := by
    dsimp [IndexedGraphStore.updateEdgeMark]
    rw [← (HostGraph.setEdgeMark_sameStructure G e m').edgeOrientation_eq v f]
    split_ifs with ho hm
    · rw [mem_listInsertNodup, hS.mem_edgeLists, HostGraph.setEdgeMark_edgeMark]
      by_cases hf : f = e
      · simp [hf, hm, ho]
      · simp [hf]
    · rw [mem_erase_of_nodup (hS.edgeLists_nodup v m o), hS.mem_edgeLists,
        HostGraph.setEdgeMark_edgeMark]
      by_cases hf : f = e
      · simp [hf, Ne.symm hm]
      · simp [hf]
    · rw [hS.mem_edgeLists, HostGraph.setEdgeMark_edgeMark]
      by_cases hf : f = e
      · simp [hf, ho]
      · simp [hf]
  rootList_nodup := hS.rootList_nodup
  mem_rootList := hS.mem_rootList

end IndexedGraphStore

/-- Exact number of list-element matching attempts when linearly scanning `l` for the first
element satisfying `p` (models the 2020 GP 2 compiler's mark-agnostic list scans in
`main.tex:93, 103, 117, 149`). -/
@[expose]
def listScanAttempts {α : Type*} (p : α → Bool) : List α → ℕ
  | [] => 0
  | a :: l => if p a then 1 else 1 + listScanAttempts p l

/-- Scanning a list never exceeds its length. -/
theorem listScanAttempts_le_length {α : Type*} (p : α → Bool) (l : List α) :
    listScanAttempts p l ≤ l.length := by
  induction l with
  | nil => simp [listScanAttempts]
  | cons a t ih =>
    simp only [listScanAttempts, List.length_cons]
    split_ifs
    · omega
    · omega

/-- If no element of `l` satisfies `p`, linear scanning examines every element of `l`. -/
theorem listScanAttempts_eq_length_of_forall_false {α : Type*} (p : α → Bool) {l : List α}
    (h : ∀ a ∈ l, p a = false) : listScanAttempts p l = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha : p a = false := h a (List.mem_cons_self)
    have ht : ∀ b ∈ t, p b = false := fun b hb ↦ h b (List.mem_cons_of_mem a hb)
    simp [listScanAttempts, ha, ih ht, Nat.add_comm]

/-- If every element in `l₁` fails `p` and `a` satisfies `p`, scanning `l₁ ++ a :: l₂` takes
exact `l₁.length + 1` attempts. -/
theorem listScanAttempts_append_cons_of_prefix_false {α : Type*} (p : α → Bool) {l₁ l₂ : List α}
    {a : α} (h₁ : ∀ x ∈ l₁, p x = false) (ha : p a = true) :
    listScanAttempts p (l₁ ++ a :: l₂) = l₁.length + 1 := by
  induction l₁ with
  | nil => simp [listScanAttempts, ha]
  | cons x t ih =>
    have hx : p x = false := h₁ x (List.mem_cons_self)
    have ht : ∀ y ∈ t, p y = false := fun y hy ↦ h₁ y (List.mem_cons_of_mem x hy)
    simp [listScanAttempts, hx, ih ht]
    omega

/-- Scanning a singleton list always performs exactly `1` attempt. -/
theorem listScanAttempts_singleton {α : Type*} (p : α → Bool) (a : α) :
    listScanAttempts p [a] = 1 := by
  simp [listScanAttempts]

/-- Legacy 2020 GP 2 compiler graph representation (`main.tex:117, 149`): a single global linked
list of all nodes and mark-agnostic per-node incident edge lists. -/
@[ext]
structure LegacyGraphStore {V E NL : Type*} (G : HostGraph V E NL) where
  /-- Single global linked list of all nodes in the host graph. -/
  allNodes : List V
  /-- Mark-agnostic incident edge list at each node. -/
  incidentList : V → List E

namespace LegacyGraphStore

variable {V E NL : Type*} {G : HostGraph V E NL}

/-- Representation invariant for `LegacyGraphStore`. -/
structure Valid (S : LegacyGraphStore G) : Prop where
  /-- Global node list is duplicate-free. -/
  allNodes_nodup : S.allNodes.Nodup
  /-- Global node list contains every vertex. -/
  mem_allNodes : ∀ v : V, v ∈ S.allNodes
  /-- Incident edge list at each node is duplicate-free. -/
  incidentList_nodup : ∀ v : V, (S.incidentList v).Nodup
  /-- Incident edge list at `v` contains precisely the edges incident to `v`. -/
  mem_incidentList : ∀ (v : V) (e : E), e ∈ S.incidentList v ↔ G.IsIncident v e

/-- Number of matching attempts to locate a node with mark `m` in the 2020 compiler's single
global node list (`main.tex:149`). -/
@[expose]
def nodeMarkScanCost (S : LegacyGraphStore G) (m : NodeMark) : ℕ :=
  listScanAttempts (fun v ↦ decide (G.nodeMark v = m)) S.allNodes

/-- `nodeMarkScanCost` expressed via `listScanAttempts` on `S.allNodes`. -/
theorem nodeMarkScanCost_eq_listScanAttempts (S : LegacyGraphStore G) (m : NodeMark) :
    S.nodeMarkScanCost m = listScanAttempts (fun v ↦ decide (G.nodeMark v = m)) S.allNodes :=
  rfl

/-- Number of matching attempts to locate an incident edge at `v` satisfying `pred` in the 2020
compiler's mark-agnostic edge list (`main.tex:93, 103, 117`). -/
@[expose]
def incidentEdgeScanCost (S : LegacyGraphStore G) (v : V) (pred : E → Bool) : ℕ :=
  listScanAttempts pred (S.incidentList v)

/-- `incidentEdgeScanCost` expressed via `listScanAttempts` on `S.incidentList v`. -/
theorem incidentEdgeScanCost_eq_listScanAttempts (S : LegacyGraphStore G) (v : V)
    (pred : E → Bool) :
    S.incidentEdgeScanCost v pred = listScanAttempts pred (S.incidentList v) :=
  rfl

end LegacyGraphStore

end Papers.arxiv_2503_20465
