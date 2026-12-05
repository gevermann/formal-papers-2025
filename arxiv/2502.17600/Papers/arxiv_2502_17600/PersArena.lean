module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Prosenjit Bose, Chaeyoon
   Chung, Jean-Lou De Carufel, John Iacono, Anil Maheshwari, Saeed Odak, Michiel Smid, Csaba D.
   Tóth, "Closest Pair Queries in Vertical Slabs and Tight Bounds on the Number of Possible
   Answers", arXiv:2502.17600, https://arxiv.org/abs/2502.17600. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17600.PersistentBTree
public import Papers.arxiv_2502_17600.PersistentBTreeInsert
public import Papers.arxiv_2502_17600.PersistentBTreeDelete

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Sarnak–Tarjan Node-Copying Persistent Arena (`arXiv:2502.17600`, Section 4)

This module defines the Sarnak–Tarjan (1986) node-copying persistent arena (`e = 3` extra
modification slots per physical node, in-degree `≤ 2` per live node) over our `(2, 5)`-B+-tree,
and proves the two-phase topological synchronization specifications (`syncLeaves_spec` and
`syncTree_spec`). Top-level `insert_spec`, `delete_spec`, and `searchArena_spec` live in
`PersArenaOps.lean`.
-/

public section

namespace Papers.arxiv_2502_17600

/-! ### Part 1: Fixed-size payloads, physical nodes, and persistent arena -/

/-- Fixed-size payload of a node in the persistent `(2, 5)`-B+-tree.
For internal nodes (`isLeaf = false`), `deg ∈ {2, 3, 4, 5}`, `seps 0 .. deg - 2` are the routing
separators, and `ch 0 .. deg - 1` are the physical addresses of the children.
For leaf nodes (`isLeaf = true`), `key` and `val` are the stored entry, and `hasPrev` / `prevPhys`
encode the physical address of the immediately preceding leaf in sorted key order. -/
@[ext]
structure NodePayload where
  /-- Whether this node is a leaf (`true`) or internal node (`false`). -/
  isLeaf : Bool
  /-- Child count (`0` for leaves, `2..5` for internal nodes). -/
  deg : ℕ
  /-- Leaf key (`0` for internal nodes). -/
  key : ℝ
  /-- Leaf segment index (`0` for internal nodes). -/
  val : ℕ
  /-- Routing separator keys for internal nodes. -/
  seps : Fin 4 → ℝ
  /-- Child physical arena addresses for internal nodes. -/
  ch : Fin 5 → ℕ
  /-- Whether a leaf has a predecessor leaf in key order. -/
  hasPrev : Bool
  /-- Physical arena address of the predecessor leaf (when `hasPrev = true`). -/
  prevPhys : ℕ

/-- Construct a leaf `NodePayload`. -/
@[expose, simps] def NodePayload.mkLeaf (key : ℝ) (val : ℕ) (prevPhys? : Option ℕ) :
    NodePayload where
  isLeaf := true
  deg := 0
  key := key
  val := val
  seps := fun _ ↦ 0
  ch := fun _ ↦ 0
  hasPrev := prevPhys?.isSome
  prevPhys := prevPhys?.getD 0

/-- Construct an internal `NodePayload` from a separator list and child physical addresses. -/
@[expose, simps] def NodePayload.mkInternal (seps : List ℝ) (chs : List ℕ) : NodePayload where
  isLeaf := false
  deg := chs.length
  key := 0
  val := 0
  seps := fun i ↦ seps.getD i.val 0
  ch := fun i ↦ chs.getD i.val 0
  hasPrev := false
  prevPhys := 0

/-- Default dummy payload (never read by valid snapshots). -/
@[expose] def NodePayload.default : NodePayload := NodePayload.mkLeaf 0 0 none

/-- A physical node in the Sarnak–Tarjan node-copying arena: one base payload plus up to `3`
timestamped modification slots (`e = 3 ≥ in-degree = 2`). -/
structure PhysNode where
  /-- Initial payload stored when this physical node was allocated. -/
  base : NodePayload
  /-- Number of occupied modification slots (`≤ 3`). -/
  modCount : ℕ
  /-- Version timestamps of the three modification slots. -/
  modVer : Fin 3 → ℕ
  /-- Payloads of the three modification slots. -/
  modPay : Fin 3 → NodePayload

/-- Create a fresh physical node with `0` used modification slots. -/
@[expose] def PhysNode.mkFresh (pay : NodePayload) : PhysNode where
  base := pay
  modCount := 0
  modVer := fun _ ↦ 0
  modPay := fun _ ↦ NodePayload.default

/-- Default dummy physical node. -/
@[expose] def PhysNode.default : PhysNode := PhysNode.mkFresh NodePayload.default

/-- Read the active `NodePayload` of `pn` at historical version `ver`. -/
@[expose] def PhysNode.readPayload (pn : PhysNode) (ver : ℕ) : NodePayload :=
  if 3 ≤ pn.modCount ∧ pn.modVer 2 ≤ ver then pn.modPay 2
  else if 2 ≤ pn.modCount ∧ pn.modVer 1 ≤ ver then pn.modPay 1
  else if 1 ≤ pn.modCount ∧ pn.modVer 0 ≤ ver then pn.modPay 0
  else pn.base

theorem PhysNode.readPayload_eq (pn : PhysNode) (ver : ℕ) :
    pn.readPayload ver =
      if 3 ≤ pn.modCount ∧ pn.modVer 2 ≤ ver then pn.modPay 2
      else if 2 ≤ pn.modCount ∧ pn.modVer 1 ≤ ver then pn.modPay 1
      else if 1 ≤ pn.modCount ∧ pn.modVer 0 ≤ ver then pn.modPay 0
      else pn.base := rfl

/-- Append a new modification `(ver, pay)` into the next free slot of `pn` (assuming
`pn.modCount < 3`). -/
@[expose] def PhysNode.addMod (pn : PhysNode) (ver : ℕ) (pay : NodePayload) : PhysNode where
  base := pn.base
  modCount := pn.modCount + 1
  modVer := fun i ↦ if i.val = pn.modCount then ver else pn.modVer i
  modPay := fun i ↦ if i.val = pn.modCount then pay else pn.modPay i

/-- Well-formedness of a physical node at current version `curVer`. -/
@[expose] def PhysNode.WF (pn : PhysNode) (curVer : ℕ) : Prop :=
  pn.modCount ≤ 3 ∧
  (∀ i : Fin 3, i.val < pn.modCount → pn.modVer i ≤ curVer) ∧
  (∀ i j : Fin 3, i.val < j.val → j.val < pn.modCount → pn.modVer i < pn.modVer j)

theorem PhysNode.WF.mono {pn : PhysNode} {v₁ v₂ : ℕ} (h : pn.WF v₁) (hle : v₁ ≤ v₂) :
    pn.WF v₂ :=
  ⟨h.1, fun i hi ↦ le_trans (h.2.1 i hi) hle, h.2.2⟩

theorem PhysNode.wf_mkFresh (pay : NodePayload) (v : ℕ) : (PhysNode.mkFresh pay).WF v :=
  ⟨by simp [PhysNode.mkFresh], fun _ h ↦ by simp [PhysNode.mkFresh] at h,
    fun _ _ _ h ↦ by simp [PhysNode.mkFresh] at h⟩

theorem PhysNode.readPayload_mkFresh (pay : NodePayload) (v : ℕ) :
    (PhysNode.mkFresh pay).readPayload v = pay := by
  simp [PhysNode.readPayload, PhysNode.mkFresh]

theorem PhysNode.wf_addMod {pn : PhysNode} {vOld ver : ℕ} (h : pn.WF vOld) (hlt : vOld < ver)
    (hmc : pn.modCount < 3) (pay : NodePayload) :
    (pn.addMod ver pay).WF ver := by
  refine ⟨by simp [PhysNode.addMod]; omega, fun i hi ↦ ?_, fun i j hij hj ↦ ?_⟩
  · simp only [PhysNode.addMod] at hi ⊢
    by_cases heq : i.val = pn.modCount
    · simp [heq]
    · simp only [heq, ↓reduceIte]
      exact le_of_lt (lt_of_le_of_lt (h.2.1 i (by omega)) hlt)
  · simp only [PhysNode.addMod] at hj ⊢
    by_cases hj_eq : j.val = pn.modCount
    · have hi_ne : i.val ≠ pn.modCount := by omega
      simp only [hj_eq, ↓reduceIte, hi_ne]
      exact lt_of_le_of_lt (h.2.1 i (by omega)) hlt
    · have hi_ne : i.val ≠ pn.modCount := by omega
      simp only [hj_eq, ↓reduceIte, hi_ne]
      exact h.2.2 i j hij (by omega)

theorem PhysNode.readPayload_addMod_self {pn : PhysNode} {vOld ver : ℕ} (_h : pn.WF vOld)
    (_hlt : vOld < ver) (hmc : pn.modCount < 3) (pay : NodePayload) :
    (pn.addMod ver pay).readPayload ver = pay := by
  rcases (by omega : pn.modCount = 0 ∨ pn.modCount = 1 ∨ pn.modCount = 2) with h | h | h <;>
    simp [PhysNode.readPayload, PhysNode.addMod, h]

theorem PhysNode.readPayload_addMod_old {pn : PhysNode} {vOld ver v : ℕ} (_h : pn.WF vOld)
    (hlt : vOld < ver) (hv : v ≤ vOld) (hmc : pn.modCount < 3) (pay : NodePayload) :
    (pn.addMod ver pay).readPayload v = pn.readPayload v := by
  have hnot : ¬ ver ≤ v := by omega
  rcases (by omega : pn.modCount = 0 ∨ pn.modCount = 1 ∨ pn.modCount = 2) with h | h | h <;>
    simp [PhysNode.readPayload, PhysNode.addMod, h, hnot]

theorem PhysNode.readPayload_of_ge {pn : PhysNode} {vOld ver : ℕ} (h : pn.WF vOld)
    (hle : vOld ≤ ver) : pn.readPayload ver = pn.readPayload vOld := by
  have h0 : pn.modCount ≥ 1 → pn.modVer 0 ≤ vOld := fun hm ↦ h.2.1 0 (by omega)
  have h1 : pn.modCount ≥ 2 → pn.modVer 1 ≤ vOld := fun hm ↦ h.2.1 1 (by omega)
  have h2 : pn.modCount ≥ 3 → pn.modVer 2 ≤ vOld := fun hm ↦ h.2.1 2 (by omega)
  unfold PhysNode.readPayload
  by_cases c2 : 3 ≤ pn.modCount
  · have hv2 := h2 c2; simp [c2, hv2, le_trans hv2 hle]
  · by_cases c1 : 2 ≤ pn.modCount
    · have hv1 := h1 c1; simp [c2, c1, hv1, le_trans hv1 hle]
    · by_cases c0 : 1 ≤ pn.modCount
      · have hv0 := h0 c0; simp [c2, c1, c0, hv0, le_trans hv0 hle]
      · simp [c2, c1, c0]

/-- Append-only arena of physical nodes. -/
structure PersArena where
  /-- Total number of allocated physical nodes. -/
  size : ℕ
  /-- Physical node stored at each arena address. -/
  node : ℕ → PhysNode

/-- Empty persistent arena. -/
@[expose, simps] def PersArena.empty : PersArena where
  size := 0
  node := fun _ ↦ PhysNode.default

/-- Allocate a new physical node at index `a.size`, returning `(a', a.size)`. -/
@[expose] def PersArena.alloc (a : PersArena) (pn : PhysNode) : PersArena × ℕ :=
  ({ size := a.size + 1, node := fun q ↦ if q = a.size then pn else a.node q }, a.size)

/-- Overwrite physical node `p` in place (used strictly for appending a modification slot). -/
@[expose] def PersArena.setNode (a : PersArena) (p : ℕ) (pn : PhysNode) : PersArena where
  size := a.size
  node := fun q ↦ if q = p then pn else a.node q

/-- Arena-level well-formedness at version `curVer`. -/
@[expose] def PersArena.WF (a : PersArena) (curVer : ℕ) : Prop :=
  ∀ p < a.size, (a.node p).WF curVer

theorem PersArena.WF.mono {a : PersArena} {v₁ v₂ : ℕ} (h : a.WF v₁) (hle : v₁ ≤ v₂) :
    a.WF v₂ :=
  fun p hp ↦ (h p hp).mono hle

/-- Synchronization of a single logical node `lid` to target payload `pay` at version `ver`. -/
@[expose] noncomputable def syncOne (lid : ℕ) (pay : NodePayload) (ver : ℕ)
    (a : PersArena) (physOf : ℕ → Option ℕ) : PersArena × (ℕ → Option ℕ) × ℕ := by
  classical
  exact match physOf lid with
  | none =>
    let (a', pNew) := a.alloc (PhysNode.mkFresh pay)
    (a', fun x ↦ if x = lid then some pNew else physOf x, pNew)
  | some p =>
    let pn := a.node p
    if pn.readPayload ver = pay then
      (a, physOf, p)
    else if pn.modCount < 3 then
      (a.setNode p (pn.addMod ver pay), physOf, p)
    else
      let (a', pNew) := a.alloc (PhysNode.mkFresh pay)
      (a', fun x ↦ if x = lid then some pNew else physOf x, pNew)

/-! ### Part 2: Two-phase topological synchronization (`syncLeaves` + `syncTree`) -/

/-- Phase 1: synchronize every leaf in `leaves` from left to right, threading each leaf's
final physical address as the `prevPhys?` pointer of the next leaf. -/
@[expose] noncomputable def syncLeaves (ver : ℕ) :
    List (ℕ × ℝ × ℕ) → Option ℕ → PersArena → (ℕ → Option ℕ) →
      PersArena × (ℕ → Option ℕ)
  | [], _, a, physOf => (a, physOf)
  | (lid, key, val) :: rest, prevPhys?, a, physOf =>
    let pay := NodePayload.mkLeaf key val prevPhys?
    let (a1, phys1, pNew) := syncOne lid pay ver a physOf
    syncLeaves ver rest (some pNew) a1 phys1

/-- Phase 2: synchronize every internal node of `t` bottom-up (children before parent). -/
@[expose] noncomputable def syncTree (ver : ℕ) (t : BTree) (a : PersArena)
    (physOf : ℕ → Option ℕ) : PersArena × (ℕ → Option ℕ) :=
  match t with
  | .leaf _ _ _ => (a, physOf)
  | .node nid seps cs =>
    let (a1, phys1) := syncList cs a physOf
    let chPhys := cs.map fun c ↦ (phys1 c.rootId).getD 0
    let pay := NodePayload.mkInternal seps chPhys
    let (a2, phys2, _) := syncOne nid pay ver a1 phys1
    (a2, phys2)
where
  /-- Synchronize a list of child subtrees from left to right. -/
  syncList : List BTree → PersArena → (ℕ → Option ℕ) → PersArena × (ℕ → Option ℕ)
    | [], a, physOf => (a, physOf)
    | c :: rest, a, physOf =>
      let (a1, phys1) := syncTree ver c a physOf
      syncList rest a1 phys1

/-- Full two-phase synchronization of a new tree `t` at version `ver`. -/
@[expose] noncomputable def syncFull (ver : ℕ) (t : BTree) (a : PersArena)
    (physOf : ℕ → Option ℕ) : PersArena × (ℕ → Option ℕ) :=
  let (a1, phys1) := syncLeaves ver t.leaves none a physOf
  syncTree ver t a1 phys1

theorem syncFull_eq (ver : ℕ) (t : BTree) (a : PersArena) (physOf : ℕ → Option ℕ) :
    syncFull ver t a physOf =
      let (a1, phys1) := syncLeaves ver t.leaves none a physOf
      syncTree ver t a1 phys1 := rfl

/-- Combined partially persistent `(2, 5)`-B+-tree state. -/
structure PersTreeState where
  /-- Current logical `(2, 5)`-B+-tree (`none` when empty). -/
  tree? : Option BTree
  /-- Persistent physical node arena. -/
  arena : PersArena
  /-- Map from logical node IDs to their latest physical arena address. -/
  physOf : ℕ → Option ℕ
  /-- Next fresh logical node ID to allocate. -/
  nextId : ℕ
  /-- Current version timestamp. -/
  curVer : ℕ

/-- Initial empty persistent tree state at version `0`. -/
@[expose, simps] def PersTreeState.empty : PersTreeState where
  tree? := none
  arena := PersArena.empty
  physOf := fun _ ↦ none
  nextId := 0
  curVer := 0

/-- Physical address of the current root (or `none` if the tree is empty). -/
@[expose] def PersTreeState.rootPhys? (st : PersTreeState) : Option ℕ :=
  st.tree?.bind fun t ↦ st.physOf t.rootId

theorem PersTreeState.rootPhys?_eq (st : PersTreeState) :
    st.rootPhys? = st.tree?.bind fun t ↦ st.physOf t.rootId := rfl

/-- Current list of logical IDs live in `t?`. -/
@[expose] def liveIds (t? : Option BTree) : List ℕ :=
  match t? with
  | none => []
  | some t => t.idList

@[simp] theorem liveIds_none : liveIds none = [] := rfl
@[simp] theorem liveIds_some (t : BTree) : liveIds (some t) = t.idList := rfl

/-- Current list of leaves in `t?`. -/
@[expose] def liveLeaves (t? : Option BTree) : List (ℕ × ℝ × ℕ) :=
  match t? with
  | none => []
  | some t => t.leaves

@[simp] theorem liveLeaves_none : liveLeaves none = [] := rfl
@[simp] theorem liveLeaves_some (t : BTree) : liveLeaves (some t) = t.leaves := rfl

/-- Internal logical IDs of a `BTree` (excluding leaves). -/
@[expose] def BTree.internalIds : BTree → List ℕ
  | .leaf _ _ _ => []
  | .node nid _ cs => nid :: cs.flatMap BTree.internalIds

@[simp] theorem BTree.internalIds_leaf (id : ℕ) (key : ℝ) (val : ℕ) :
    (BTree.leaf id key val).internalIds = [] := by rw [BTree.internalIds]

@[simp] theorem BTree.internalIds_node (nid : ℕ) (seps : List ℝ) (cs : List BTree) :
    (BTree.node nid seps cs).internalIds = nid :: cs.flatMap BTree.internalIds := by
  rw [BTree.internalIds]

/-- Helper: `modCount` of logical ID `lid` in `(a, phys)`. -/
@[expose] def nodeModCount (a : PersArena) (phys : ℕ → Option ℕ) (lid : ℕ) : ℕ :=
  match phys lid with
  | none => 0
  | some p => (a.node p).modCount

theorem nodeModCount_eq (a : PersArena) (phys : ℕ → Option ℕ) (lid : ℕ) :
    nodeModCount a phys lid = match phys lid with | none => 0 | some p => (a.node p).modCount := rfl

/-- Potential of the persistent arena: sum of `modCount` over all currently live nodes. -/
@[expose] def arenaPot (t? : Option BTree) (a : PersArena) (physOf : ℕ → Option ℕ) : ℕ :=
  ((liveIds t?).map (nodeModCount a physOf)).sum

theorem arenaPot_eq (t? : Option BTree) (a : PersArena) (physOf : ℕ → Option ℕ) :
    arenaPot t? a physOf = ((liveIds t?).map (nodeModCount a physOf)).sum := rfl

/-- Ephemeral `(2, 5)`-B+-tree potential of `t?`. -/
@[expose] def treePot (t? : Option BTree) : ℕ :=
  match t? with
  | none => 0
  | some t => t.potential

@[simp] theorem treePot_none : treePot none = 0 := rfl
@[simp] theorem treePot_some (t : BTree) : treePot (some t) = t.potential := rfl

/-- Insert `(key, val)` into a partially persistent `(2, 5)`-B+-tree, producing version
`st.curVer + 1`. -/
@[expose] noncomputable def PersTreeState.insert (st : PersTreeState) (key : ℝ) (val : ℕ) :
    PersTreeState :=
  let ver' := st.curVer + 1
  let (t', nextId') := btreeInsert st.tree? key val st.nextId
  let (a', phys') := syncFull ver' t' st.arena st.physOf
  { tree? := some t', arena := a', physOf := phys', nextId := nextId', curVer := ver' }

theorem PersTreeState.insert_eq (st : PersTreeState) (key : ℝ) (val : ℕ) :
    st.insert key val =
      let ver' := st.curVer + 1
      let (t', nextId') := btreeInsert st.tree? key val st.nextId
      let (a', phys') := syncFull ver' t' st.arena st.physOf
      { tree? := some t', arena := a', physOf := phys', nextId := nextId', curVer := ver' } := rfl

/-- Delete `key` from a partially persistent `(2, 5)`-B+-tree, producing version
`st.curVer + 1`. -/
@[expose] noncomputable def PersTreeState.delete (st : PersTreeState) (key : ℝ) :
    PersTreeState :=
  let ver' := st.curVer + 1
  let (t'?, nextId') := btreeDelete st.tree? key st.nextId
  match t'? with
  | none =>
    { tree? := none, arena := st.arena, physOf := st.physOf, nextId := nextId', curVer := ver' }
  | some t' =>
    let (a', phys') := syncFull ver' t' st.arena st.physOf
    { tree? := some t', arena := a', physOf := phys', nextId := nextId', curVer := ver' }

theorem PersTreeState.delete_eq (st : PersTreeState) (key : ℝ) :
    st.delete key =
      let ver' := st.curVer + 1
      let (t'?, nextId') := btreeDelete st.tree? key st.nextId
      match t'? with
      | none =>
        { tree? := none, arena := st.arena, physOf := st.physOf, nextId := nextId', curVer := ver' }
      | some t' =>
        let (a', phys') := syncFull ver' t' st.arena st.physOf
        { tree? := some t', arena := a', physOf := phys', nextId := nextId', curVer := ver' } := rfl

/-! ### Part 3: Snapshot fidelity predicate and `searchArena` -/

/-- Exact `(lid, prevLid?)` pairs along a leaf list starting with predecessor `prev?`. -/
@[expose] def prevPairsFrom (prev? : Option ℕ) : List (ℕ × ℝ × ℕ) → List (ℕ × Option ℕ)
  | [] => []
  | (lid, _, _) :: rest => (lid, prev?) :: prevPairsFrom (some lid) rest

/-- Recursive predicate asserting that `arena` at version `ver` faithfully represents the
internal nodes of `t` with physical map `physOf`. -/
@[expose] def TreeSyncedAt (a : PersArena) (physOf : ℕ → Option ℕ) (ver : ℕ) : BTree → Prop
  | .leaf _ _ _ => True
  | .node nid seps cs =>
      (∃ p, physOf nid = some p ∧ p < a.size ∧
        (a.node p).readPayload ver =
          NodePayload.mkInternal seps (cs.map fun c ↦ (physOf c.rootId).getD 0)) ∧
      ∀ c ∈ cs, TreeSyncedAt a physOf ver c

@[simp] theorem treeSyncedAt_leaf (a : PersArena) (physOf : ℕ → Option ℕ) (ver id : ℕ)
    (key : ℝ) (val : ℕ) : TreeSyncedAt a physOf ver (.leaf id key val) := by
  rw [TreeSyncedAt]; trivial

theorem treeSyncedAt_node_iff (a : PersArena) (physOf : ℕ → Option ℕ) (ver nid : ℕ)
    (seps : List ℝ) (cs : List BTree) :
    TreeSyncedAt a physOf ver (.node nid seps cs) ↔
      (∃ p, physOf nid = some p ∧ p < a.size ∧
        (a.node p).readPayload ver =
          NodePayload.mkInternal seps (cs.map fun c ↦ (physOf c.rootId).getD 0)) ∧
      ∀ c ∈ cs, TreeSyncedAt a physOf ver c := by
  rw [TreeSyncedAt]

/-- Leaf-chain synchronization predicate at version `ver`. -/
@[expose] def LeavesSyncedAt (a : PersArena) (physOf : ℕ → Option ℕ) (ver : ℕ) :
    List (ℕ × ℝ × ℕ) → Option ℕ → Prop
  | [], _ => True
  | (lid, key, val) :: rest, prevPhys? =>
      ∃ p, physOf lid = some p ∧ p < a.size ∧
        (a.node p).readPayload ver = NodePayload.mkLeaf key val prevPhys? ∧
        LeavesSyncedAt a physOf ver rest (some p)

/-- Complete snapshot fidelity predicate: `a` at version `ver` faithfully stores `t`. -/
@[expose] def SnapshotMatches (a : PersArena) (physOf : ℕ → Option ℕ) (ver : ℕ)
    (t : BTree) : Prop :=
  LeavesSyncedAt a physOf ver t.leaves none ∧ TreeSyncedAt a physOf ver t

/-- Global injectivity of `physOf` on all mapped logical IDs. -/
@[expose] def PhysInj (physOf : ℕ → Option ℕ) : Prop :=
  ∀ x y q, physOf x = some q → physOf y = some q → x = y

/-- Full invariant of `PersTreeState`. -/
@[expose] def PersStateWF (st : PersTreeState) : Prop :=
  (match st.tree? with | none => True | some t => ∃ h, t.WF h ⊥ ⊤) ∧
  (match st.tree? with | none => True | some t => t.IdsWF st.nextId) ∧
  (∀ lid p, st.physOf lid = some p → lid < st.nextId ∧ p < st.arena.size) ∧
  (∀ lid ∈ liveIds st.tree?, ∃ p, st.physOf lid = some p) ∧
  PhysInj st.physOf ∧
  st.arena.WF st.curVer ∧
  (match st.tree? with | none => True | some t => SnapshotMatches st.arena st.physOf st.curVer t)

theorem persStateWF_empty : PersStateWF PersTreeState.empty :=
  ⟨trivial, trivial, fun _ _ h ↦ by simp at h, fun _ h ↦ by simp at h,
    fun _ _ _ h ↦ by simp at h, fun _ h ↦ by simp at h, trivial⟩

/-- Routing index inside a fixed-size internal `NodePayload` (`deg ∈ {2, 3, 4, 5}`). -/
@[expose] noncomputable def payloadRouteIdx (pay : NodePayload) (x : ℝ) : ℕ := by
  classical
  exact
    if 2 ≤ pay.deg ∧ x < pay.seps 0 then 0
    else if 3 ≤ pay.deg ∧ x < pay.seps 1 then 1
    else if 4 ≤ pay.deg ∧ x < pay.seps 2 then 2
    else if 5 ≤ pay.deg ∧ x < pay.seps 3 then 3
    else pay.deg - 1

theorem payloadRouteIdx_lt_deg {pay : NodePayload} {x : ℝ} (h2 : 2 ≤ pay.deg) :
    payloadRouteIdx pay x < pay.deg := by
  dsimp only [payloadRouteIdx]; split_ifs <;> omega

theorem payloadRouteIdx_eq_zero {pay : NodePayload} {x : ℝ} (h2 : 2 ≤ pay.deg)
    (h0 : x < pay.seps 0) : payloadRouteIdx pay x = 0 := by
  simp [payloadRouteIdx, h2, h0]

theorem payloadRouteIdx_eq_one {pay : NodePayload} {x : ℝ} (h3 : 3 ≤ pay.deg)
    (h0 : pay.seps 0 ≤ x) (h1 : x < pay.seps 1) : payloadRouteIdx pay x = 1 := by
  simp [payloadRouteIdx, h3, not_lt.mpr h0, h1]

theorem payloadRouteIdx_eq_two {pay : NodePayload} {x : ℝ} (h4 : 4 ≤ pay.deg)
    (h0 : pay.seps 0 ≤ x) (h1 : pay.seps 1 ≤ x) (h2' : x < pay.seps 2) :
    payloadRouteIdx pay x = 2 := by
  simp [payloadRouteIdx, h4, not_lt.mpr h0, not_lt.mpr h1, h2']

theorem payloadRouteIdx_eq_three {pay : NodePayload} {x : ℝ} (h5 : 5 ≤ pay.deg)
    (h0 : pay.seps 0 ≤ x) (h1 : pay.seps 1 ≤ x) (h2' : pay.seps 2 ≤ x) (h3 : x < pay.seps 3) :
    payloadRouteIdx pay x = 3 := by
  simp [payloadRouteIdx, h5, not_lt.mpr h0, not_lt.mpr h1, not_lt.mpr h2', h3]

theorem payloadRouteIdx_eq_last {pay : NodePayload} {x : ℝ}
    (h0 : ¬ (2 ≤ pay.deg ∧ x < pay.seps 0)) (h1 : ¬ (3 ≤ pay.deg ∧ x < pay.seps 1))
    (h2' : ¬ (4 ≤ pay.deg ∧ x < pay.seps 2)) (h3 : ¬ (5 ≤ pay.deg ∧ x < pay.seps 3)) :
    payloadRouteIdx pay x = pay.deg - 1 := by
  simp [payloadRouteIdx, h0, h1, h2', h3]

/-- Version-stamped predecessor search in `PersArena` from physical root `currP` with depth fuel. -/
@[expose] noncomputable def searchArena (a : PersArena) (currP : ℕ) (ver : ℕ) (b : ℝ) :
    ℕ → Option (ℝ × ℕ)
  | 0 => none
  | fuel + 1 => by
    classical
    let pay := (a.node currP).readPayload ver
    exact if pay.isLeaf then
      if pay.key ≤ b then some (pay.key, pay.val)
      else if pay.hasPrev then
        let prevPay := (a.node pay.prevPhys).readPayload ver
        some (prevPay.key, prevPay.val)
      else none
    else
      let j := payloadRouteIdx pay b
      let nextP := if h : j < 5 then pay.ch ⟨j, h⟩ else 0
      searchArena a nextP ver b fuel

theorem searchArena_succ_leaf_of_le {a : PersArena} {currP ver fuel : ℕ} {b : ℝ}
    (hleaf : ((a.node currP).readPayload ver).isLeaf = true)
    (hle : ((a.node currP).readPayload ver).key ≤ b) :
    searchArena a currP ver b (fuel + 1) =
      some (((a.node currP).readPayload ver).key, ((a.node currP).readPayload ver).val) := by
  rw [searchArena]; simp [hleaf, hle]

theorem searchArena_succ_leaf_of_gt_noPrev {a : PersArena} {currP ver fuel : ℕ} {b : ℝ}
    (hleaf : ((a.node currP).readPayload ver).isLeaf = true)
    (hgt : ¬ ((a.node currP).readPayload ver).key ≤ b)
    (hnp : ((a.node currP).readPayload ver).hasPrev = false) :
    searchArena a currP ver b (fuel + 1) = none := by
  rw [searchArena]; simp [hleaf, hgt, hnp]

theorem searchArena_succ_leaf_of_gt_prev {a : PersArena} {currP ver fuel : ℕ} {b : ℝ}
    (hleaf : ((a.node currP).readPayload ver).isLeaf = true)
    (hgt : ¬ ((a.node currP).readPayload ver).key ≤ b)
    (hp : ((a.node currP).readPayload ver).hasPrev = true) :
    searchArena a currP ver b (fuel + 1) =
      some (((a.node ((a.node currP).readPayload ver).prevPhys).readPayload ver).key,
        ((a.node ((a.node currP).readPayload ver).prevPhys).readPayload ver).val) := by
  rw [searchArena]; simp [hleaf, hgt, hp]

theorem searchArena_succ_internal {a : PersArena} {currP ver fuel : ℕ} {b : ℝ}
    (hleaf : ((a.node currP).readPayload ver).isLeaf = false) :
    searchArena a currP ver b (fuel + 1) =
      let pay := (a.node currP).readPayload ver
      let j := payloadRouteIdx pay b
      searchArena a (if h : j < 5 then pay.ch ⟨j, h⟩ else 0) ver b fuel := by
  rw [searchArena]; simp [hleaf]

/-- Indicator `1` iff `lid` was previously mapped AND was copied to a new physical address. -/
@[expose] noncomputable def isCopied (physOld physNew : ℕ → Option ℕ) (lid : ℕ) : ℕ := by
  classical
  exact if (physOld lid).isSome ∧ physNew lid ≠ physOld lid then 1 else 0

/-! ### Part 4: Structural helpers on `BTree.internalIds`, `prevPairsFrom`, and snapshots -/

theorem mem_idList_of_mem_internalIds {t : BTree} {lid : ℕ} (h : lid ∈ t.internalIds) :
    lid ∈ t.idList := by
  match t with
  | .leaf _ _ _ => simp at h
  | .node nid seps cs =>
    simp only [BTree.internalIds_node, List.mem_cons, List.mem_flatMap] at h
    simp only [BTree.idList_node, List.mem_cons, List.mem_flatMap]
    rcases h with rfl | ⟨c, hc, hlc⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨c, hc, mem_idList_of_mem_internalIds hlc⟩
termination_by sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem hc
  decreasing_tactic

theorem leaf_ids_disjoint_internalIds {t : BTree} (hnd : t.idList.Nodup) :
    List.Disjoint (t.leaves.map Prod.fst) t.internalIds := by
  match t with
  | .leaf _ _ _ => intro a _ h; simp at h
  | .node nid seps cs =>
    rw [BTree.idList_node, List.nodup_cons] at hnd
    rcases hnd with ⟨hnid_not, hfm_nd⟩
    have hpw := List.nodup_flatMap.mp hfm_nd
    have hpw2 := List.pairwise_iff_getElem.mp hpw.2
    intro lid hleaf hint
    simp only [BTree.leaves_node, List.map_flatMap, List.mem_flatMap, List.mem_map] at hleaf
    rcases hleaf with ⟨c, hc, ⟨e, he, rfl⟩⟩
    have hlid_c : e.1 ∈ c.idList := c.mem_idList_of_mem_leaves he
    simp only [BTree.internalIds_node, List.mem_cons, List.mem_flatMap] at hint
    rcases hint with rfl | ⟨d, hd, hld⟩
    · exact hnid_not (List.mem_flatMap.mpr ⟨c, hc, hlid_c⟩)
    · rcases List.getElem_of_mem hc with ⟨i, hi, rfl⟩
      rcases List.getElem_of_mem hd with ⟨j, hj, rfl⟩
      by_cases hij : i = j
      · subst hij
        exact leaf_ids_disjoint_internalIds (hpw.1 _ (List.getElem_mem hi))
          (List.mem_map.mpr ⟨e, he, rfl⟩) hld
      · have hld' : e.1 ∈ (cs[j]'hj).idList := mem_idList_of_mem_internalIds hld
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact hpw2 i j hi hj hlt hlid_c hld'
        · exact hpw2 j i hj hi hgt hld' hlid_c
termination_by sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem (List.getElem_mem hi)
  decreasing_tactic

theorem leaves_map_fst_nodup {t : BTree} (hnd : t.idList.Nodup) :
    (t.leaves.map Prod.fst).Nodup := by
  match t with
  | .leaf _ _ _ => simp
  | .node nid seps cs =>
    rw [BTree.idList_node, List.nodup_cons] at hnd
    have hpw := List.nodup_flatMap.mp hnd.2
    have hpw2 := List.pairwise_iff_getElem.mp hpw.2
    rw [BTree.leaves_node, List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun c hc ↦ leaves_map_fst_nodup (hpw.1 c hc), ?_⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij a ha hb
    rcases List.mem_map.mp ha with ⟨ea, hea, rfl⟩
    rcases List.mem_map.mp hb with ⟨eb, heb, hEq⟩
    exact hpw2 i j hi hj hij ((cs[i]'hi).mem_idList_of_mem_leaves hea)
      (hEq ▸ (cs[j]'hj).mem_idList_of_mem_leaves heb)
termination_by sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem hc
  decreasing_tactic

theorem sum_map_idList_eq (t : BTree) (f : ℕ → ℕ) :
    (t.idList.map f).sum = ((t.leaves.map Prod.fst).map f).sum + (t.internalIds.map f).sum := by
  match t with
  | .leaf id _ _ => simp
  | .node nid seps cs =>
    simp only [BTree.idList_node, BTree.leaves_node, BTree.internalIds_node, List.map_cons,
      List.sum_cons, List.map_flatMap]
    suffices h : (cs.flatMap fun c ↦ c.idList.map f).sum =
        (cs.flatMap fun c ↦ (c.leaves.map Prod.fst).map f).sum +
          (cs.flatMap fun c ↦ c.internalIds.map f).sum by omega
    have hcs : ∀ c ∈ cs, (c.idList.map f).sum =
        ((c.leaves.map Prod.fst).map f).sum + (c.internalIds.map f).sum := fun c hc ↦
      sum_map_idList_eq c f
    clear * - hcs
    induction cs with
    | nil => simp
    | cons c rest ih =>
      simp only [List.flatMap_cons, List.sum_append]
      have h1 := hcs c (by simp)
      have h2 := ih (fun x hx ↦ hcs x (by simp [hx]))
      omega
termination_by sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem hc
  decreasing_tactic

theorem readPayload_of_internalNodeAt {a : PersArena} {phys : ℕ → Option ℕ} {ver : ℕ}
    {t : BTree} (hsync : TreeSyncedAt a phys ver t) {nid deg : ℕ}
    {sepFn : Fin 4 → ℝ} {chFn : Fin 5 → ℕ}
    (hat : t.internalNodeAt nid = some (.internal deg sepFn chFn)) :
    ∃ p, phys nid = some p ∧ p < a.size ∧
      (∀ i : Fin 5, ∀ cid, chFn i = cid + 1 → cid ∈ t.idList) ∧
      (a.node p).readPayload ver =
        { isLeaf := false
          deg := deg
          key := 0
          val := 0
          seps := sepFn
          ch := fun i ↦ match chFn i with | 0 => 0 | cid + 1 => (phys cid).getD 0
          hasPrev := false
          prevPhys := 0 } := by
  match t with
  | .leaf _ _ _ => simp at hat
  | .node id seps cs =>
    rw [TreeSyncedAt] at hsync
    rcases hsync with ⟨⟨p, hp, hplt, hpay⟩, hcs_sync⟩
    rw [BTree.internalNodeAt_node] at hat
    by_cases heq : id = nid
    · subst heq; rw [ite_eq_left rfl] at hat
      rcases LogicalNode.internal.inj (Option.some.inj hat) with ⟨rfl, rfl, rfl⟩
      refine ⟨p, hp, hplt, fun i cid hci ↦ ?_, ?_⟩
      · cases hget : cs[i.val]? with
        | none => simp [hget] at hci
        | some c =>
          simp only [hget] at hci
          have hrc : c.rootId = cid := by omega
          simp only [BTree.idList_node, List.mem_cons, List.mem_flatMap]
          exact Or.inr ⟨c, List.mem_of_getElem? hget, hrc ▸ c.rootId_mem_idList⟩
      · rw [hpay]; refine NodePayload.ext rfl (List.length_map ..) rfl rfl rfl ?_ rfl rfl
        funext i
        cases hget : cs[i.val]? <;> simp [List.getD_eq_getElem?_getD, List.getElem?_map, hget]
    · rw [ite_eq_right heq] at hat
      rcases List.exists_of_findSome?_eq_some hat with ⟨⟨c, hc⟩, _, hcat⟩
      rcases readPayload_of_internalNodeAt (hcs_sync c hc) hcat with ⟨p', hp', hlt', hmem', hpay'⟩
      exact ⟨p', hp', hlt', fun i cid hci ↦ by
        simp only [BTree.idList_node, List.mem_cons, List.mem_flatMap]
        exact Or.inr ⟨c, hc, hmem' i cid hci⟩, hpay'⟩
termination_by sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem hc
  decreasing_tactic

theorem mem_insertLeafSorted {e x : ℕ × ℝ × ℕ} {L : List (ℕ × ℝ × ℕ)}
    (hx : x ∈ insertLeafSorted e L) : x = e ∨ x ∈ L := by
  induction L with
  | nil => simp only [insertLeafSorted_nil, List.mem_singleton] at hx; exact Or.inl hx
  | cons a as ih =>
    by_cases hlt : e.2.1 < a.2.1
    · rw [insertLeafSorted_cons_of_lt hlt] at hx
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact Or.inl rfl
      · exact Or.inr hrest
    · rw [insertLeafSorted_cons_of_le (not_lt.mp hlt)] at hx
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact Or.inr (by simp)
      · exact (ih hrest).imp_right (List.mem_cons_of_mem _)

theorem mem_removeLeafByKey {key : ℝ} {x : ℕ × ℝ × ℕ} {L : List (ℕ × ℝ × ℕ)}
    (hx : x ∈ removeLeafByKey key L) : x ∈ L := by
  induction L with
  | nil => simp at hx
  | cons a as ih =>
    by_cases heq : a.2.1 = key
    · rw [removeLeafByKey_cons_of_eq heq] at hx; exact List.mem_cons_of_mem _ hx
    · rw [removeLeafByKey_cons_of_ne heq] at hx
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hrest)

theorem prevPairsFrom_insertLeafSorted (e : ℕ × ℝ × ℕ) (L : List (ℕ × ℝ × ℕ))
    (prev? : Option ℕ) :
    ∃ w? : Option ℕ, ∀ x ∈ prevPairsFrom prev? (insertLeafSorted e L),
      x.1 = e.1 ∨ x ∈ prevPairsFrom prev? L ∨ some x.1 = w? := by
  induction L generalizing prev? with
  | nil =>
    exact ⟨none, fun x hx ↦ by
      simp only [insertLeafSorted_nil, prevPairsFrom, List.mem_singleton] at hx
      subst hx; exact Or.inl rfl⟩
  | cons a as ih =>
    rcases a with ⟨aid, ak, av⟩
    by_cases hlt : e.2.1 < ak
    · rw [insertLeafSorted_cons_of_lt hlt]
      refine ⟨some aid, fun x hx ↦ ?_⟩
      simp only [prevPairsFrom, List.mem_cons] at hx ⊢
      rcases hx with rfl | rfl | hrest
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl (Or.inr hrest))
    · rw [insertLeafSorted_cons_of_le (not_lt.mp hlt)]
      rcases ih (some aid) with ⟨w?, hw⟩
      refine ⟨w?, fun x hx ↦ ?_⟩
      simp only [prevPairsFrom, List.mem_cons] at hx ⊢
      rcases hx with rfl | hrest
      · exact Or.inr (Or.inl (Or.inl rfl))
      · rcases hw x hrest with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl (Or.inr h2))
        · exact Or.inr (Or.inr h3)

theorem prevPairsFrom_removeLeafByKey (key : ℝ) (L : List (ℕ × ℝ × ℕ))
    (prev? : Option ℕ) :
    ∃ w? : Option ℕ, ∀ x ∈ prevPairsFrom prev? (removeLeafByKey key L),
      x ∈ prevPairsFrom prev? L ∨ some x.1 = w? := by
  induction L generalizing prev? with
  | nil => exact ⟨none, fun x hx ↦ by simp [prevPairsFrom] at hx⟩
  | cons a as ih =>
    rcases a with ⟨aid, ak, av⟩
    by_cases heq : ak = key
    · rw [removeLeafByKey_cons_of_eq heq]
      cases as with
      | nil => exact ⟨none, fun x hx ↦ by simp [prevPairsFrom] at hx⟩
      | cons b bs =>
        rcases b with ⟨bid, bk, bv⟩
        refine ⟨some bid, fun x hx ↦ ?_⟩
        simp only [prevPairsFrom, List.mem_cons] at hx ⊢
        rcases hx with rfl | hrest
        · exact Or.inr rfl
        · exact Or.inl (Or.inr (Or.inr hrest))
    · rw [removeLeafByKey_cons_of_ne heq]
      rcases ih (some aid) with ⟨w?, hw⟩
      refine ⟨w?, fun x hx ↦ ?_⟩
      simp only [prevPairsFrom, List.mem_cons] at hx ⊢
      rcases hx with rfl | hrest
      · exact Or.inl (Or.inl rfl)
      · exact (hw x hrest).imp_left Or.inr

theorem leaf_payload_of_leavesSyncedAt {a : PersArena} {phys : ℕ → Option ℕ} {ver : ℕ}
    {L : List (ℕ × ℝ × ℕ)} {prevId0? : Option ℕ} {prevPhys? : Option ℕ}
    (hprev : prevId0?.bind phys = prevPhys?)
    (hsync : LeavesSyncedAt a phys ver L prevPhys?)
    (hnd : (L.map Prod.fst).Nodup)
    {lid : ℕ} {key : ℝ} {val : ℕ} {prevId? : Option ℕ}
    (hmemL : (lid, key, val) ∈ L)
    (hmemP : (lid, prevId?) ∈ prevPairsFrom prevId0? L) :
    ∃ p, phys lid = some p ∧ p < a.size ∧
      (a.node p).readPayload ver = NodePayload.mkLeaf key val (prevId?.bind phys) := by
  induction L generalizing prevId0? prevPhys? with
  | nil => simp at hmemL
  | cons hd tl ih =>
    rcases hd with ⟨hid, hk, hv⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases hsync with ⟨p0, hp0, hp0_lt, hpay0, htl_sync⟩
    simp only [List.mem_cons, Prod.mk.injEq] at hmemL
    simp only [prevPairsFrom, List.mem_cons, Prod.mk.injEq] at hmemP
    rcases hmemL with ⟨heq, rfl, rfl⟩ | hmem_tl
    · subst heq
      rcases hmemP with ⟨_, rfl⟩ | hmemP_tl
      · exact ⟨p0, hp0, hp0_lt, by simpa [hprev] using hpay0⟩
      · exfalso
        have hfst : ∀ (q? : Option ℕ) (M : List (ℕ × ℝ × ℕ)) (x : ℕ × Option ℕ),
            x ∈ prevPairsFrom q? M → x.1 ∈ M.map Prod.fst := by
          intro q? M
          induction M generalizing q? with
          | nil => intro x hx; simp [prevPairsFrom] at hx
          | cons m ms ihm =>
            rcases m with ⟨mid, _, _⟩
            intro x hx
            simp only [prevPairsFrom, List.mem_cons] at hx
            rcases hx with rfl | hx'
            · simp
            · exact List.mem_cons_of_mem _ (ihm (some mid) x hx')
        exact hnd.1 (hfst (some lid) tl (lid, prevId?) hmemP_tl)
    · rcases hmemP with ⟨heq, _⟩ | hmemP_tl
      · subst heq
        exact absurd (List.mem_map.mpr ⟨(lid, key, val), hmem_tl, rfl⟩) hnd.1
      · exact ih (prevId0? := some hid) (prevPhys? := some p0)
          (by simp [hp0]) htl_sync hnd.2 hmem_tl hmemP_tl

theorem prevId_mem_of_prevPairsFrom {L : List (ℕ × ℝ × ℕ)} {prevId0? : Option ℕ}
    {lid pid : ℕ} (hmem : (lid, some pid) ∈ prevPairsFrom prevId0? L) :
    prevId0? = some pid ∨ pid ∈ L.map Prod.fst := by
  induction L generalizing prevId0? with
  | nil => simp [prevPairsFrom] at hmem
  | cons hd tl ih =>
    rcases hd with ⟨hid, _, _⟩
    simp only [prevPairsFrom, List.mem_cons, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, hEq⟩ | htl
    · exact Or.inl hEq.symm
    · rcases ih htl with hEq | hmem'
      · exact Or.inr (by simp [Option.some.inj hEq])
      · exact Or.inr (List.mem_cons_of_mem _ hmem')

theorem leavesSyncedAt_mono {a a' : PersArena} {phys phys' : ℕ → Option ℕ} {ver : ℕ}
    {L : List (ℕ × ℝ × ℕ)} {prevPhys? : Option ℕ}
    (hsync : LeavesSyncedAt a phys ver L prevPhys?)
    (hsize : a.size ≤ a'.size)
    (hphys : ∀ e ∈ L, phys' e.1 = phys e.1)
    (hnode : ∀ e ∈ L, ∀ q, phys e.1 = some q → a'.node q = a.node q) :
    LeavesSyncedAt a' phys' ver L prevPhys? := by
  induction L generalizing prevPhys? with
  | nil => trivial
  | cons hd tl ih =>
    rcases hd with ⟨lid, k, v⟩
    rcases hsync with ⟨p, hp, hplt, hpay, htl⟩
    refine ⟨p, (hphys (lid, k, v) (by simp)).trans hp, lt_of_lt_of_le hplt hsize, ?_, ?_⟩
    · rw [hnode (lid, k, v) (by simp) p hp]; exact hpay
    · exact ih htl (fun e he ↦ hphys e (by simp [he]))
        (fun e he q hq ↦ hnode e (by simp [he]) q hq)

theorem treeSyncedAt_mono {a a' : PersArena} {phys phys' : ℕ → Option ℕ} {ver : ℕ}
    {t : BTree} (hsync : TreeSyncedAt a phys ver t)
    (hsize : a.size ≤ a'.size)
    (hphys : ∀ lid ∈ t.idList, phys' lid = phys lid)
    (hnode : ∀ lid ∈ t.internalIds, ∀ q, phys lid = some q → a'.node q = a.node q) :
    TreeSyncedAt a' phys' ver t := by
  match t with
  | .leaf _ _ _ => rw [TreeSyncedAt]; trivial
  | .node nid seps cs =>
    rw [TreeSyncedAt] at hsync ⊢
    rcases hsync with ⟨⟨p, hp, hplt, hpay⟩, hcs⟩
    have hch_eq : (cs.map fun c ↦ (phys' c.rootId).getD 0) =
        (cs.map fun c ↦ (phys c.rootId).getD 0) := by
      apply List.map_congr_left
      intro c hc
      have hrc : c.rootId ∈ (BTree.node nid seps cs).idList := by
        simp only [BTree.idList_node, List.mem_cons, List.mem_flatMap]
        exact Or.inr ⟨c, hc, c.rootId_mem_idList⟩
      rw [hphys c.rootId hrc]
    refine ⟨⟨p, (hphys nid (by simp)).trans hp, lt_of_lt_of_le hplt hsize, ?_⟩,
      fun c hc ↦ ?_⟩
    · rw [hnode nid (by simp) p hp, hpay, hch_eq]
    · exact treeSyncedAt_mono (hcs c hc) hsize
        (fun lid hl ↦ hphys lid (by
          simp only [BTree.idList_node, List.mem_cons, List.mem_flatMap]; exact Or.inr ⟨c, hc, hl⟩))
        (fun lid hl q hq ↦ hnode lid (by
          simp only [BTree.internalIds_node, List.mem_cons, List.mem_flatMap]
          exact Or.inr ⟨c, hc, hl⟩) q hq)
termination_by sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem hc
  decreasing_tactic

/-! ### Part 5: Single-node `syncOne` and two-phase amortization (`syncLeaves` + `syncTree`) -/

/-- Complete specification of one `syncOne` step. -/
theorem syncOne_props {lid : ℕ} {pay : NodePayload} {vOld ver : ℕ}
    {a : PersArena} {phys : ℕ → Option ℕ}
    (ha_wf : a.WF ver)
    (hdom : ∀ x q, phys x = some q → q < a.size)
    (hinj : PhysInj phys)
    (hlt : vOld < ver)
    (hlid_wf : ∀ p, phys lid = some p → (a.node p).WF vOld) :
    let (a', phys', pNew) := syncOne lid pay ver a phys
    a.size ≤ a'.size ∧
    a'.WF ver ∧
    phys' lid = some pNew ∧
    pNew < a'.size ∧
    (a'.node pNew).readPayload ver = pay ∧
    (∀ x, x ≠ lid → phys' x = phys x) ∧
    (∀ x q, phys' x = some q → q < a'.size) ∧
    PhysInj phys' ∧
    (∀ p < a.size, ∀ v ≤ vOld, (a'.node p).readPayload v = (a.node p).readPayload v) ∧
    (∀ x q, x ≠ lid → phys x = some q → a'.node q = a.node q) ∧
    (∀ dirty : ℕ,
      (∀ p, phys lid = some p → (a.node p).readPayload ver ≠ pay → 1 ≤ dirty) →
      (phys lid = none → 1 ≤ dirty) →
      (a'.size - a.size) + nodeModCount a' phys' lid + 2 * isCopied phys phys' lid ≤
        nodeModCount a phys lid + dirty) := by
  classical
  dsimp only [syncOne]
  cases hpl : phys lid with
  | none =>
    dsimp only [PersArena.alloc]
    refine ⟨by omega, ?_, by simp, by omega, ?_, fun x hx ↦ by simp [hx], ?_, ?_, ?_, ?_, ?_⟩
    · intro q hq
      dsimp only at hq
      by_cases hqe : q = a.size
      · subst hqe; simpa using PhysNode.wf_mkFresh pay ver
      · simp only [hqe, ↓reduceIte]; exact ha_wf q (by omega)
    · simp [PhysNode.readPayload_mkFresh]
    · intro x q hq
      by_cases hx : x = lid
      · subst hx; simp at hq; omega
      · simp only [hx, ↓reduceIte] at hq; exact Nat.lt_succ_of_lt (hdom x q hq)
    · intro x y q hx hy
      by_cases hxl : x = lid <;> by_cases hyl : y = lid
      · exact hxl.trans hyl.symm
      · simp only [hxl, ↓reduceIte, hyl] at hx hy
        have := Option.some.inj hx; subst this; have := hdom y a.size hy; omega
      · simp only [hxl, ↓reduceIte, hyl] at hx hy
        have := Option.some.inj hy; subst this; have := hdom x a.size hx; omega
      · simp only [hxl, ↓reduceIte, hyl] at hx hy
        exact hinj x y q hx hy
    · intro p hp v _; simp [ne_of_lt hp]
    · intro x q _ hq; simp [ne_of_lt (hdom x q hq)]
    · intro dirty _ hnone
      have h1 := hnone rfl
      simp only [nodeModCount, hpl, isCopied, ↓reduceIte, Option.isSome_none, Bool.false_eq_true,
        false_and, PhysNode.mkFresh]
      omega
  | some p =>
    dsimp only
    have hp_lt : p < a.size := hdom lid p hpl
    have hp_wf : (a.node p).WF vOld := hlid_wf p hpl
    by_cases hsame : (a.node p).readPayload ver = pay
    · rw [ite_eq_left hsame]
      dsimp only
      refine ⟨le_rfl, ha_wf, hpl, hp_lt, hsame, fun _ _ ↦ rfl, hdom, hinj,
        fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, ?_⟩
      intro dirty _ _
      simp only [Nat.sub_self, zero_add, isCopied, ne_eq, not_true_eq_false, and_false,
        ↓reduceIte, mul_zero, add_zero]
      omega
    · rw [ite_eq_right hsame]
      by_cases hmc : (a.node p).modCount < 3
      · rw [ite_eq_left hmc]
        dsimp only
        refine ⟨le_rfl, ?_, hpl, hp_lt, ?_, fun _ _ ↦ rfl, hdom, hinj, ?_, ?_, ?_⟩
        · intro q hq
          simp only [PersArena.setNode]
          by_cases hqp : q = p
          · subst hqp; simp only [↓reduceIte]; exact PhysNode.wf_addMod hp_wf hlt hmc pay
          · simp only [hqp, ↓reduceIte]; exact ha_wf q hq
        · simp only [PersArena.setNode, ↓reduceIte]
          exact PhysNode.readPayload_addMod_self hp_wf hlt hmc pay
        · intro q hq v hv
          simp only [PersArena.setNode]
          by_cases hqp : q = p
          · subst hqp; simp only [↓reduceIte]
            exact PhysNode.readPayload_addMod_old hp_wf hlt hv hmc pay
          · simp only [hqp, ↓reduceIte]
        · intro x q hx hq
          simp only [PersArena.setNode]
          have hqp : q ≠ p := fun h ↦ hx (hinj x lid p (h ▸ hq) hpl)
          simp [hqp]
        · intro dirty hchg _
          have h1 := hchg p rfl hsame
          simp only [PersArena.setNode, nodeModCount, hpl, ↓reduceIte, PhysNode.addMod,
            Nat.sub_self, zero_add, isCopied, ne_eq, not_true_eq_false, and_false, mul_zero,
            add_zero]
          omega
      · rw [ite_eq_right hmc]
        have hmc3 : (a.node p).modCount = 3 := by have := hp_wf.1; omega
        dsimp only [PersArena.alloc]
        refine ⟨by omega, ?_, by simp, by omega, ?_, fun x hx ↦ by simp [hx], ?_, ?_, ?_, ?_, ?_⟩
        · intro q hq
          dsimp only at hq
          by_cases hqe : q = a.size
          · subst hqe; simpa using PhysNode.wf_mkFresh pay ver
          · simp only [hqe, ↓reduceIte]; exact ha_wf q (by omega)
        · simp [PhysNode.readPayload_mkFresh]
        · intro x q hq
          by_cases hx : x = lid
          · subst hx; simp at hq; omega
          · simp only [hx, ↓reduceIte] at hq; exact Nat.lt_succ_of_lt (hdom x q hq)
        · intro x y q hx hy
          by_cases hxl : x = lid <;> by_cases hyl : y = lid
          · exact hxl.trans hyl.symm
          · simp only [hxl, ↓reduceIte, hyl] at hx hy
            have := Option.some.inj hx; subst this; have := hdom y a.size hy; omega
          · simp only [hxl, ↓reduceIte, hyl] at hx hy
            have := Option.some.inj hy; subst this; have := hdom x a.size hx; omega
          · simp only [hxl, ↓reduceIte, hyl] at hx hy
            exact hinj x y q hx hy
        · intro q hq v _; simp [ne_of_lt hq]
        · intro x q _ hq; simp [ne_of_lt (hdom x q hq)]
        · intro dirty _ _
          have hne_p : some a.size ≠ some p := fun h ↦ by
            have := Option.some.inj h; omega
          simp only [nodeModCount, hpl, ↓reduceIte, PhysNode.mkFresh, isCopied,
            Option.isSome_some, true_and]
          rw [ite_eq_left hne_p]
          omega

/-- Phase 1 specification (`syncLeaves`). -/
theorem syncLeaves_spec {vOld ver : ℕ} {L : List (ℕ × ℝ × ℕ)}
    {prevId0? : Option ℕ} {prevPhys? : Option ℕ}
    {a0 a : PersArena} {phys0 phys : ℕ → Option ℕ}
    (initD : ℕ → ℕ)
    (ha_wf : a.WF ver)
    (hdom : ∀ x q, phys x = some q → q < a.size)
    (hinj : PhysInj phys)
    (hlt : vOld < ver)
    (hnd : (L.map Prod.fst).Nodup)
    (hl_old : ∀ e ∈ L, phys e.1 = phys0 e.1 ∧
      ∀ p, phys e.1 = some p → a.node p = a0.node p ∧ (a.node p).WF vOld)
    (hprev_link : match prevId0? with
      | none => prevPhys? = none
      | some pid => phys pid = prevPhys?)
    (hdirty : ∀ lid key val prevId?,
      (lid, key, val) ∈ L →
      (lid, prevId?) ∈ prevPairsFrom prevId0? L →
      initD lid = 0 →
      ∃ p, phys0 lid = some p ∧
        (a0.node p).readPayload vOld = NodePayload.mkLeaf key val (prevId?.bind phys0) ∧
        ∀ pid, prevId? = some pid → (phys0 pid).isSome) :
    let (a', phys') := syncLeaves ver L prevPhys? a phys
    a.size ≤ a'.size ∧
    a'.WF ver ∧
    (∀ x, x ∉ L.map Prod.fst → phys' x = phys x) ∧
    (∀ x q, phys' x = some q → q < a'.size) ∧
    PhysInj phys' ∧
    (∀ p < a.size, ∀ v ≤ vOld, (a'.node p).readPayload v = (a.node p).readPayload v) ∧
    (∀ x q, x ∉ L.map Prod.fst → phys x = some q → a'.node q = a.node q) ∧
    LeavesSyncedAt a' phys' ver L prevPhys? ∧
    (a'.size - a.size) +
      ((L.map Prod.fst).map (nodeModCount a' phys')).sum +
      ((L.map Prod.fst).map (isCopied phys0 phys')).sum ≤
        ((L.map Prod.fst).map (nodeModCount a0 phys0)).sum +
        ((L.map Prod.fst).map initD).sum +
        (match prevId0? with | none => 0 | some pid => isCopied phys0 phys pid) := by
  classical
  induction L generalizing prevId0? prevPhys? a phys with
  | nil =>
    dsimp only [syncLeaves, LeavesSyncedAt]
    refine ⟨le_rfl, ha_wf, fun _ _ ↦ rfl, hdom, hinj, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl,
      trivial, by simp⟩
  | cons hd tl ih =>
    rcases hd with ⟨lid, key, val⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases hnd with ⟨hlid_not_tl, htl_nd⟩
    set pay := NodePayload.mkLeaf key val prevPhys?
    have hl_lid := hl_old (lid, key, val) (by simp)
    have hstep := syncOne_props (lid := lid) (pay := pay) ha_wf hdom hinj hlt
      (fun p hp ↦ (hl_lid.2 p hp).2)
    rcases h1_eq : syncOne lid pay ver a phys with ⟨a1, phys1, pNew⟩
    rw [h1_eq] at hstep
    rcases hstep with ⟨hsz1, ha1_wf, hp1_lid, hpNew_lt, hpay1, hphys1_ne, hdom1, hinj1,
      hback1, hnode1_ne, hpot1⟩
    set prevCop := match prevId0? with | none => 0 | some pid => isCopied phys0 phys pid
    have hpot_lid : (a1.size - a.size) + nodeModCount a1 phys1 lid + 2 * isCopied phys0 phys1 lid ≤
        nodeModCount a0 phys0 lid + initD lid + prevCop := by
      have hcop_eq : isCopied phys phys1 lid = isCopied phys0 phys1 lid := by
        simp [isCopied, hl_lid.1]
      have hmc_eq : nodeModCount a phys lid = nodeModCount a0 phys0 lid := by
        simp only [nodeModCount, hl_lid.1]
        cases h0 : phys0 lid with
        | none => rfl
        | some p0 => dsimp only; rw [(hl_lid.2 p0 (hl_lid.1.trans h0)).1]
      rw [← hcop_eq, ← hmc_eq, add_assoc (nodeModCount a phys lid)]
      apply hpot1 (initD lid + prevCop)
      · intro p hp hne
        by_contra hlt1
        have hzero_d : initD lid = 0 := by omega
        have hzero_c : prevCop = 0 := by omega
        rcases hdirty lid key val prevId0? (by simp) (by simp [prevPairsFrom]) hzero_d with
          ⟨p0, hp0, hpay0, hprev_some⟩
        have hp_eq : p = p0 := Option.some.inj ((hl_lid.1.symm.trans hp).symm.trans hp0)
        subst hp_eq
        have hprev_eq : prevId0?.bind phys0 = prevPhys? := by
          cases hpi : prevId0? with
          | none => simp only [hpi] at hprev_link; exact hprev_link.symm
          | some pid =>
            simp only [hpi] at hprev_link
            simp only [Option.bind_some]
            have hps := hprev_some pid hpi
            have hc0 : isCopied phys0 phys pid = 0 := by simpa [prevCop, hpi] using hzero_c
            simp only [isCopied, hps, true_and] at hc0
            by_cases hpeq : phys pid = phys0 pid
            · rw [← hprev_link, hpeq]
            · simp [hpeq] at hc0
        have hread_eq : (a.node p).readPayload ver = (a0.node p).readPayload vOld := by
          rw [(hl_lid.2 p hp).1]
          exact PhysNode.readPayload_of_ge (by rw [← (hl_lid.2 p hp).1]; exact (hl_lid.2 p hp).2)
            (le_of_lt hlt)
        exact hne (by rw [hread_eq, hpay0, hprev_eq])
      · intro hnone
        by_contra hlt1
        have hzero_d : initD lid = 0 := by omega
        rcases hdirty lid key val prevId0? (by simp) (by simp [prevPairsFrom]) hzero_d with
          ⟨p0, hp0, _, _⟩
        rw [← hl_lid.1, hnone] at hp0; simp at hp0
    have hrec := ih (prevId0? := some lid) (prevPhys? := some pNew) (a := a1) (phys := phys1)
      ha1_wf hdom1 hinj1 htl_nd
      (fun e he ↦ by
        have hne : e.1 ≠ lid := fun h ↦ hlid_not_tl (h ▸ List.mem_map.mpr ⟨e, he, rfl⟩)
        have h0 := hl_old e (by simp [he])
        refine ⟨(hphys1_ne e.1 hne).trans h0.1, fun q hq ↦ ?_⟩
        have hq0 : phys e.1 = some q := (hphys1_ne e.1 hne).symm.trans hq
        rw [hnode1_ne e.1 q hne hq0]
        exact h0.2 q hq0)
      hp1_lid
      (fun l' k' v' pid' hml hmp hd0 ↦
        hdirty l' k' v' pid' (by simp [hml]) (by simp [prevPairsFrom, hmp]) hd0)
    dsimp only [syncLeaves]
    rw [h1_eq]
    dsimp only
    rcases h2_eq : syncLeaves ver tl (some pNew) a1 phys1 with ⟨a2, phys2⟩
    dsimp only
    rw [h2_eq] at hrec
    rcases hrec with ⟨hsz2, ha2_wf, hphys2_out, hdom2, hinj2, hback2, hnode2_out, hsync2, hpot2⟩
    have hphys2_lid : phys2 lid = some pNew :=
      (hphys2_out lid hlid_not_tl).trans hp1_lid
    have hnode2_lid : a2.node pNew = a1.node pNew :=
      hnode2_out lid pNew hlid_not_tl hp1_lid
    refine ⟨le_trans hsz1 hsz2, ha2_wf, ?_, hdom2, hinj2, ?_, ?_, ?_, ?_⟩
    · intro x hx
      simp only [List.map_cons, List.mem_cons, not_or] at hx
      exact (hphys2_out x hx.2).trans (hphys1_ne x hx.1)
    · intro p hp v hv
      exact (hback2 p (lt_of_lt_of_le hp hsz1) v hv).trans (hback1 p hp v hv)
    · intro x q hx hq
      simp only [List.map_cons, List.mem_cons, not_or] at hx
      have hq1 : phys1 x = some q := (hphys1_ne x hx.1).trans hq
      exact (hnode2_out x q hx.2 hq1).trans (hnode1_ne x q hx.1 hq)
    · exact ⟨pNew, hphys2_lid, lt_of_lt_of_le hpNew_lt hsz2, by rw [hnode2_lid]; exact hpay1,
        hsync2⟩
    · have hmc2_lid : nodeModCount a2 phys2 lid = nodeModCount a1 phys1 lid := by
        simp [nodeModCount, hphys2_lid, hp1_lid, hnode2_lid]
      have hcop2_lid : isCopied phys0 phys2 lid = isCopied phys0 phys1 lid := by
        simp [isCopied, hphys2_lid, hp1_lid]
      dsimp only at hpot2
      simp only [List.map_cons, List.sum_cons, hmc2_lid, hcop2_lid]
      cases prevId0? <;> dsimp only [prevCop] at hpot_lid ⊢ <;> omega

/-- Phase 2 specification (`syncTree`). -/
theorem syncTree_spec {vOld ver : ℕ} {t : BTree} {h : ℕ} {lo : WithBot ℝ} {hi : WithTop ℝ}
    {a0 a : PersArena} {phys0 phys : ℕ → Option ℕ}
    (initD : ℕ → ℕ)
    (hwf : t.WF h lo hi)
    (hnd : t.idList.Nodup)
    (ha_wf : a.WF ver)
    (hdom : ∀ x q, phys x = some q → q < a.size)
    (hinj : PhysInj phys)
    (hlt : vOld < ver)
    (hint_old : ∀ lid ∈ t.internalIds, phys lid = phys0 lid ∧
      ∀ p, phys lid = some p → a.node p = a0.node p ∧ (a.node p).WF vOld)
    (hleaves_live : ∀ e ∈ t.leaves, ∃ p, phys e.1 = some p)
    (hdirty_int : ∀ (nid : ℕ) (seps : List ℝ) (cs : List BTree),
      t.internalNodeAt nid = some (.internal cs.length (fun i ↦ seps.getD i.val 0)
        (fun i ↦ match cs[i.val]? with | some c => c.rootId + 1 | none => 0)) →
      initD nid = 0 →
      ∃ p, phys0 nid = some p ∧
        (∀ c ∈ cs, (phys0 c.rootId).isSome) ∧
        (a0.node p).readPayload vOld =
          NodePayload.mkInternal seps (cs.map fun c ↦ (phys0 c.rootId).getD 0)) :
    let (a', phys') := syncTree ver t a phys
    a.size ≤ a'.size ∧
    a'.WF ver ∧
    (∀ x, x ∉ t.internalIds → phys' x = phys x) ∧
    (∀ x q, phys' x = some q → q < a'.size) ∧
    PhysInj phys' ∧
    (∀ p < a.size, ∀ v ≤ vOld, (a'.node p).readPayload v = (a.node p).readPayload v) ∧
    (∀ x q, x ∉ t.internalIds → phys x = some q → a'.node q = a.node q) ∧
    TreeSyncedAt a' phys' ver t ∧
    (∃ p, phys' t.rootId = some p) ∧
    (a'.size - a.size) +
      (t.internalIds.map (nodeModCount a' phys')).sum +
      isCopied phys0 phys' t.rootId ≤
        (t.internalIds.map (nodeModCount a0 phys0)).sum +
        (t.internalIds.map initD).sum +
        ((t.leaves.map Prod.fst).map (isCopied phys0 phys)).sum := by
  classical
  induction h generalizing t lo hi a phys with
  | zero =>
    cases t with
    | node _ _ _ => exact hwf.elim
    | leaf id k v =>
      dsimp only [syncTree]
      refine ⟨le_rfl, ha_wf, fun _ _ ↦ rfl, hdom, hinj, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl,
        treeSyncedAt_leaf .., by simpa using hleaves_live (id, k, v) (by simp), by simp⟩
  | succ h' ih =>
    cases t with
    | leaf _ _ _ => exact hwf.elim
    | node nid seps cs =>
      rcases hwf with ⟨h2, h5, hlen, hcs⟩
      rw [BTree.idList_node, List.nodup_cons] at hnd
      rcases hnd with ⟨hnid_not, hfm_nd⟩
      have hpw := List.nodup_flatMap.mp hfm_nd
      have hsyncList : ∀ (l : List BTree) (_hl_sub : ∀ c ∈ l, c ∈ cs)
          (_hl_pw : l.Pairwise fun c₁ c₂ ↦ List.Disjoint c₁.idList c₂.idList)
          (aL : PersArena) (physL : ℕ → Option ℕ),
          aL.WF ver →
          (∀ x q, physL x = some q → q < aL.size) →
          PhysInj physL →
          (∀ lid ∈ l.flatMap BTree.internalIds, physL lid = phys0 lid ∧
            ∀ p, physL lid = some p → aL.node p = a0.node p ∧ (aL.node p).WF vOld) →
          (∀ lid ∈ l.flatMap (fun c ↦ c.leaves.map Prod.fst), physL lid = phys lid) →
          (∀ e ∈ l.flatMap BTree.leaves, ∃ p, physL e.1 = some p) →
          let (aM, physM) := syncTree.syncList ver l aL physL
          aL.size ≤ aM.size ∧
          aM.WF ver ∧
          (∀ x, x ∉ l.flatMap BTree.internalIds → physM x = physL x) ∧
          (∀ x q, physM x = some q → q < aM.size) ∧
          PhysInj physM ∧
          (∀ p < aL.size, ∀ v ≤ vOld, (aM.node p).readPayload v = (aL.node p).readPayload v) ∧
          (∀ x q, x ∉ l.flatMap BTree.internalIds → physL x = some q → aM.node q = aL.node q) ∧
          (∀ c ∈ l, TreeSyncedAt aM physM ver c) ∧
          (∀ c ∈ l, ∃ p, physM c.rootId = some p) ∧
          (aM.size - aL.size) +
            ((l.flatMap BTree.internalIds).map (nodeModCount aM physM)).sum +
            (l.map fun c ↦ isCopied phys0 physM c.rootId).sum ≤
              ((l.flatMap BTree.internalIds).map (nodeModCount a0 phys0)).sum +
              ((l.flatMap BTree.internalIds).map initD).sum +
              ((l.flatMap fun c ↦ c.leaves.map Prod.fst).map (isCopied phys0 phys)).sum := by
        intro l
        induction l with
        | nil =>
          intro _ _ aL physL haL hdomL hinjL _ _ _
          dsimp only [syncTree.syncList]
          exact ⟨le_rfl, haL, fun _ _ ↦ rfl, hdomL, hinjL, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl,
            fun _ h ↦ by simp at h, fun _ h ↦ by simp at h, by simp⟩
        | cons c rest ihL =>
          intro hl_sub hl_pw aL physL haL hdomL hinjL hintL hlvEq hlvLive
          rw [List.pairwise_cons] at hl_pw
          have hc_cs : c ∈ cs := hl_sub c (by simp)
          rcases List.getElem_of_mem hc_cs with ⟨ci, hci, hci_eq⟩
          have hc_wf : c.WF h' (childLo lo seps ci) (childHi hi seps ci) := hci_eq ▸ hcs ci hci
          have hc_nd : c.idList.Nodup := hpw.1 c hc_cs
          have hc_dirty : ∀ (nid' : ℕ) (seps' : List ℝ) (cs' : List BTree),
              c.internalNodeAt nid' = some (.internal cs'.length (fun i ↦ seps'.getD i.val 0)
                (fun i ↦ match cs'[i.val]? with | some d => d.rootId + 1 | none => 0)) →
              initD nid' = 0 →
              ∃ p, phys0 nid' = some p ∧
                (∀ d ∈ cs', (phys0 d.rootId).isSome) ∧
                (a0.node p).readPayload vOld =
                  NodePayload.mkInternal seps' (cs'.map fun d ↦ (phys0 d.rootId).getD 0) := by
            intro nid' seps' cs' hcat hd0
            have hnid'_in_c : nid' ∈ c.idList := by
              by_contra hnot
              rw [c.internalNodeAt_eq_none_of_not_mem hnot] at hcat; simp at hcat
            have hpar : (BTree.node nid seps cs).internalNodeAt nid' = c.internalNodeAt nid' := by
              have hfull_nd : (BTree.node nid seps cs).idList.Nodup := by
                rw [BTree.idList_node, List.nodup_cons]; exact ⟨hnid_not, hfm_nd⟩
              rw [← hci_eq]
              exact BTree.internalNodeAt_node_child hfull_nd hci (hci_eq.symm ▸ hnid'_in_c)
            exact hdirty_int nid' seps' cs' (hpar.trans hcat) hd0
          have hc_spec := ih hc_wf hc_nd haL hdomL hinjL
            (fun lid hl ↦ hintL lid (by simp [hl]))
            (fun e he ↦ hlvLive e (by simp [he]))
            hc_dirty
          simp only [syncTree.syncList]
          rcases h1_eq : syncTree ver c aL physL with ⟨a1, phys1⟩
          rw [h1_eq] at hc_spec
          rcases hc_spec with ⟨hsz1, ha1_wf, hphys1_out, hdom1, hinj1, hback1, hnode1_out,
            hsync1, hroot1, hpot1⟩
          have hdisj_c_rest : ∀ d ∈ rest, List.Disjoint c.idList d.idList := hl_pw.1
          have hnot_c_int : ∀ lid ∈ rest.flatMap BTree.internalIds, lid ∉ c.internalIds := by
            intro lid hl hlc
            rcases List.mem_flatMap.mp hl with ⟨d, hd, hld⟩
            exact hdisj_c_rest d hd (mem_idList_of_mem_internalIds hlc)
              (mem_idList_of_mem_internalIds hld)
          have hnot_c_lv : ∀ lid ∈ rest.flatMap (fun d ↦ d.leaves.map Prod.fst),
              lid ∉ c.internalIds := by
            intro lid hl hlc
            rcases List.mem_flatMap.mp hl with ⟨d, hd, hld⟩
            rcases List.mem_map.mp hld with ⟨e, he, rfl⟩
            exact hdisj_c_rest d hd (mem_idList_of_mem_internalIds hlc)
              (d.mem_idList_of_mem_leaves he)
          have hrest_spec := ihL (fun d hd ↦ hl_sub d (by simp [hd])) hl_pw.2 a1 phys1
            ha1_wf hdom1 hinj1
            (fun lid hl ↦ by
              have hnot := hnot_c_int lid hl
              have h0 := hintL lid (by simp [hl])
              refine ⟨(hphys1_out lid hnot).trans h0.1, fun q hq ↦ ?_⟩
              have hqL : physL lid = some q := (hphys1_out lid hnot).symm.trans hq
              rw [hnode1_out lid q hnot hqL]
              exact h0.2 q hqL)
            (fun lid hl ↦ (hphys1_out lid (hnot_c_lv lid hl)).trans (hlvEq lid (by simp [hl])))
            (fun e he ↦ by
              have hnot := hnot_c_lv e.1 (by
                rcases List.mem_flatMap.mp he with ⟨d, hd, hde⟩
                exact List.mem_flatMap.mpr ⟨d, hd, List.mem_map.mpr ⟨e, hde, rfl⟩⟩)
              rcases hlvLive e (by simp [he]) with ⟨p, hp⟩
              exact ⟨p, (hphys1_out e.1 hnot).trans hp⟩)
          rcases h2_eq : syncTree.syncList ver rest a1 phys1 with ⟨a2, phys2⟩
          rw [h2_eq] at hrest_spec
          rcases hrest_spec with ⟨hsz2, ha2_wf, hphys2_out, hdom2, hinj2, hback2, hnode2_out,
            hsync2, hroot2, hpot2⟩
          have hc_not_rest : ∀ lid ∈ c.idList, lid ∉ rest.flatMap BTree.internalIds := by
            intro lid hl hlr
            rcases List.mem_flatMap.mp hlr with ⟨d, hd, hld⟩
            exact hdisj_c_rest d hd hl (mem_idList_of_mem_internalIds hld)
          refine ⟨le_trans hsz1 hsz2, ha2_wf, ?_, hdom2, hinj2, ?_, ?_, ?_, ?_, ?_⟩
          · intro x hx
            simp only [List.flatMap_cons, List.mem_append, not_or] at hx
            exact (hphys2_out x hx.2).trans (hphys1_out x hx.1)
          · intro p hp v hv
            exact (hback2 p (lt_of_lt_of_le hp hsz1) v hv).trans (hback1 p hp v hv)
          · intro x q hx hq
            simp only [List.flatMap_cons, List.mem_append, not_or] at hx
            have hq1 : phys1 x = some q := (hphys1_out x hx.1).trans hq
            exact (hnode2_out x q hx.2 hq1).trans (hnode1_out x q hx.1 hq)
          · intro d hd
            simp only [List.mem_cons] at hd
            rcases hd with rfl | hd'
            · exact treeSyncedAt_mono hsync1 hsz2
                (fun lid hl ↦ hphys2_out lid (hc_not_rest lid hl))
                (fun lid hl q hq ↦
                  hnode2_out lid q (hc_not_rest lid (mem_idList_of_mem_internalIds hl)) hq)
            · exact hsync2 d hd'
          · intro d hd
            simp only [List.mem_cons] at hd
            rcases hd with rfl | hd'
            · rcases hroot1 with ⟨p, hp⟩
              exact ⟨p, (hphys2_out d.rootId (hc_not_rest d.rootId d.rootId_mem_idList)).trans hp⟩
            · exact hroot2 d hd'
          · have hmc_c : (c.internalIds.map (nodeModCount a2 phys2)).sum =
                (c.internalIds.map (nodeModCount a1 phys1)).sum := by
              congr 1; apply List.map_congr_left
              intro lid hl
              have hnot := hc_not_rest lid (mem_idList_of_mem_internalIds hl)
              simp only [nodeModCount, hphys2_out lid hnot]
              cases hq : phys1 lid with
              | none => rfl
              | some q => dsimp only; rw [hnode2_out lid q hnot hq]
            have hcop_c_root : isCopied phys0 phys2 c.rootId = isCopied phys0 phys1 c.rootId := by
              simp [isCopied, hphys2_out c.rootId (hc_not_rest c.rootId c.rootId_mem_idList)]
            have hcop_c_lv : ((c.leaves.map Prod.fst).map (isCopied phys0 physL)).sum =
                ((c.leaves.map Prod.fst).map (isCopied phys0 phys)).sum := by
              congr 1; apply List.map_congr_left
              intro lid hl
              simp [isCopied, hlvEq lid (by simp [hl])]
            simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
              List.sum_cons, hmc_c, hcop_c_root]
            rw [hcop_c_lv] at hpot1
            omega
      have hlist := hsyncList cs (fun _ h ↦ h) hpw.2 a phys ha_wf hdom hinj
        (fun lid hl ↦ hint_old lid (by simp [hl]))
        (fun _ _ ↦ rfl)
        (fun e he ↦ hleaves_live e (by simp [he]))
      simp only [syncTree]
      rcases hM_eq : syncTree.syncList ver cs a phys with ⟨aM, physM⟩
      rw [hM_eq] at hlist
      rcases hlist with ⟨hszM, haM_wf, hphysM_out, hdomM, hinjM, hbackM, hnodeM_out,
        hsyncM, hrootM, hpotM⟩
      have hnid_not_cs : nid ∉ cs.flatMap BTree.internalIds := fun h ↦ by
        rcases List.mem_flatMap.mp h with ⟨c, hc, hlc⟩
        exact hnid_not (List.mem_flatMap.mpr ⟨c, hc, mem_idList_of_mem_internalIds hlc⟩)
      have hnid_old := hint_old nid (by simp)
      have hphysM_nid : physM nid = phys0 nid :=
        (hphysM_out nid hnid_not_cs).trans hnid_old.1
      have hnid_wf : ∀ p, physM nid = some p → aM.node p = a0.node p ∧ (aM.node p).WF vOld := by
        intro p hp
        have hp0 : phys nid = some p := (hphysM_out nid hnid_not_cs).symm.trans hp
        rw [hnodeM_out nid p hnid_not_cs hp0]
        exact hnid_old.2 p hp0
      set pay := NodePayload.mkInternal seps (cs.map fun c ↦ (physM c.rootId).getD 0)
      have hstep := syncOne_props (lid := nid) (pay := pay) haM_wf hdomM hinjM hlt
        (fun p hp ↦ (hnid_wf p hp).2)
      rcases h2_eq : syncOne nid pay ver aM physM with ⟨a2, phys2, pNew⟩
      rw [h2_eq] at hstep
      rcases hstep with ⟨hsz2, ha2_wf, hp2_nid, hpNew_lt, hpay2, hphys2_ne, hdom2, hinj2,
        hback2, hnode2_ne, hpot2⟩
      set chCop := (cs.map fun c ↦ isCopied phys0 physM c.rootId).sum
      have hpot_nid : (a2.size - aM.size) + nodeModCount a2 phys2 nid +
          2 * isCopied phys0 phys2 nid ≤ nodeModCount a0 phys0 nid + initD nid + chCop := by
        have hcop_eq : isCopied physM phys2 nid = isCopied phys0 phys2 nid := by
          simp [isCopied, hphysM_nid]
        have hmc_eq : nodeModCount aM physM nid = nodeModCount a0 phys0 nid := by
          simp only [nodeModCount, hphysM_nid]
          cases h0 : phys0 nid with
          | none => rfl
          | some p0 => dsimp only; rw [(hnid_wf p0 (hphysM_nid.trans h0)).1]
        rw [← hcop_eq, ← hmc_eq, add_assoc (nodeModCount aM physM nid)]
        apply hpot2 (initD nid + chCop)
        · intro p hp hne
          by_contra hlt1
          have hzero_d : initD nid = 0 := by omega
          have hzero_c : chCop = 0 := by omega
          have hself_at : (BTree.node nid seps cs).internalNodeAt nid =
              some (.internal cs.length (fun i ↦ seps.getD i.val 0)
                (fun i ↦ match cs[i.val]? with | some c => c.rootId + 1 | none => 0)) := by
            rw [BTree.internalNodeAt_node, ite_eq_left rfl]; rfl
          rcases hdirty_int nid seps cs hself_at hzero_d with ⟨p0, hp0, hch_some, hpay0⟩
          have hp_eq : p = p0 := Option.some.inj ((hphysM_nid.symm.trans hp).symm.trans hp0)
          subst hp_eq
          have hch_eq : (cs.map fun c ↦ (physM c.rootId).getD 0) =
              (cs.map fun c ↦ (phys0 c.rootId).getD 0) := by
            apply List.map_congr_left
            intro c hc
            have hcop0 : isCopied phys0 physM c.rootId = 0 := by
              have hle := List.le_sum_of_mem
                (List.mem_map.mpr ⟨c, hc, rfl⟩ :
                  isCopied phys0 physM c.rootId ∈ cs.map fun d ↦ isCopied phys0 physM d.rootId)
              omega
            have hs := hch_some c hc
            simp only [isCopied, hs, true_and] at hcop0
            by_cases hpeq : physM c.rootId = phys0 c.rootId
            · rw [hpeq]
            · simp [hpeq] at hcop0
          have hread_eq : (aM.node p).readPayload ver = (a0.node p).readPayload vOld := by
            rw [(hnid_wf p hp).1]
            exact PhysNode.readPayload_of_ge (by rw [← (hnid_wf p hp).1]; exact (hnid_wf p hp).2)
              (le_of_lt hlt)
          exact hne (by rw [hread_eq, hpay0, ← hch_eq])
        · intro hnone
          by_contra hlt1
          have hzero_d : initD nid = 0 := by omega
          have hself_at : (BTree.node nid seps cs).internalNodeAt nid =
              some (.internal cs.length (fun i ↦ seps.getD i.val 0)
                (fun i ↦ match cs[i.val]? with | some c => c.rootId + 1 | none => 0)) := by
            rw [BTree.internalNodeAt_node, ite_eq_left rfl]; rfl
          rcases hdirty_int nid seps cs hself_at hzero_d with ⟨p0, hp0, _, _⟩
          rw [← hphysM_nid, hnone] at hp0; simp at hp0
      have hch_phys2 : (cs.map fun c ↦ (phys2 c.rootId).getD 0) =
          (cs.map fun c ↦ (physM c.rootId).getD 0) := by
        apply List.map_congr_left
        intro c hc
        have hne : c.rootId ≠ nid := fun h ↦
          hnid_not (List.mem_flatMap.mpr ⟨c, hc, h ▸ c.rootId_mem_idList⟩)
        rw [hphys2_ne c.rootId hne]
      refine ⟨le_trans hszM hsz2, ha2_wf, ?_, hdom2, hinj2, ?_, ?_, ?_, ⟨pNew, hp2_nid⟩, ?_⟩
      · intro x hx
        simp only [BTree.internalIds, List.mem_cons, not_or] at hx
        exact (hphys2_ne x hx.1).trans (hphysM_out x hx.2)
      · intro p hp v hv
        exact (hback2 p (lt_of_lt_of_le hp hszM) v hv).trans (hbackM p hp v hv)
      · intro x q hx hq
        simp only [BTree.internalIds, List.mem_cons, not_or] at hx
        have hqM : physM x = some q := (hphysM_out x hx.2).trans hq
        exact (hnode2_ne x q hx.1 hqM).trans (hnodeM_out x q hx.2 hq)
      · rw [TreeSyncedAt]
        refine ⟨⟨pNew, hp2_nid, hpNew_lt, by rw [hpay2, hch_phys2]⟩, fun c hc ↦ ?_⟩
        exact treeSyncedAt_mono (hsyncM c hc) hsz2
          (fun lid hl ↦ hphys2_ne lid (fun h ↦ hnid_not (List.mem_flatMap.mpr ⟨c, hc, h ▸ hl⟩)))
          (fun lid hl q hq ↦ hnode2_ne lid q
            (fun h ↦ hnid_not (List.mem_flatMap.mpr ⟨c, hc, h ▸ mem_idList_of_mem_internalIds hl⟩))
            hq)
      · have hmc_cs : ((cs.flatMap BTree.internalIds).map (nodeModCount a2 phys2)).sum =
            ((cs.flatMap BTree.internalIds).map (nodeModCount aM physM)).sum := by
          congr 1; apply List.map_congr_left
          intro lid hl
          have hne : lid ≠ nid := fun h ↦ hnid_not_cs (h ▸ hl)
          simp only [nodeModCount, hphys2_ne lid hne]
          cases hq : physM lid with
          | none => rfl
          | some q => dsimp only; rw [hnode2_ne lid q hne hq]
        have hlv_sum_eq :
            ((BTree.node nid seps cs).leaves.map Prod.fst).map (isCopied phys0 phys) =
            (cs.flatMap fun c ↦ c.leaves.map Prod.fst).map (isCopied phys0 phys) := by
          simp [List.map_flatMap]
        simp only [BTree.internalIds_node, BTree.rootId_node, List.map_cons, List.sum_cons,
          hlv_sum_eq, hmc_cs]
        omega

end Papers.arxiv_2502_17600
