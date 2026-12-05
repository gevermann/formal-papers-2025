module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Amit Hasan Arovi, Ruslan Nikolaev,
   "Fixing Non-blocking Data Structures for Better Compatibility with Memory Reclamation
   Schemes", arXiv:2504.06254, https://arxiv.org/abs/2504.06254, DOI:
   https://doi.org/10.1145/3774934.3786455. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Papers.arxiv_2504_06254.HazardPointers
import Mathlib.Data.Finset.Card

/-!
# SCOT for the Natarajan-Mittal Lock-Free Binary Search Tree

Formalizes the leaf-oriented Natarajan-Mittal external BST with dual edge marks (`flagged` and
`tagged`), multi-edge tagged-chain physical unlinking, 5 hazard pointers per thread (`current`,
`leaf`, `parent`, `successor`, `ancestor`), and Safe Concurrent Optimistic Traversals (SCOT) from
`arXiv:2504.06254` (§3, Fig. 3 `fig:SCOTNM`, `main.tex:306-318`; §4.3, `main.tex:412-420`).

The transition system `nmLTS mode P K` is parameterized by `mode : NmValidationMode` so that the
full SCOT algorithm (`.scot`), the ablated variant that validates only `tagged` edges and omits
validation on `flagged` leaf edges (`.taggedOnly`, `main.tex:418`), and naive HP traversal
(`.naive`, `main.tex:186-188, 451`) share the exact same concurrent tree semantics, heap, and
adversarial SMR reclaimer.

## Main definitions

* `Papers.arxiv_2504_06254.NmHpIdx`, `nmHpCurrent`, `nmHpLeaf`, `nmHpParent`, `nmHpSuccessor`,
  `nmHpAncestor`: the 5 hazard pointer slots (`Fin 5`) used by SCOT for the Natarajan-Mittal tree
  (no 6th hazard pointer is required, `main.tex:414, 418`).
* `Papers.arxiv_2504_06254.NmDir`, `Papers.arxiv_2504_06254.NmEdge`,
  `Papers.arxiv_2504_06254.NmNode`, `Papers.arxiv_2504_06254.NmSlotStatus`,
  `Papers.arxiv_2504_06254.NmSlot`: leaf-oriented BST nodes with independent `flagged` and
  `tagged` edge bits and SMR lifecycle status (including `.freed` ABA recycling).
* `Papers.arxiv_2504_06254.NmTaggedChain`: consecutive chain of tagged internal nodes and
  flagged sibling leaves excised in a single CAS (`main.tex:311`, Fig. 3 `fig:SCOTNM`).
* `Papers.arxiv_2504_06254.NmValidationMode`, `Papers.arxiv_2504_06254.NmState`,
  `Papers.arxiv_2504_06254.nmInit`, `Papers.arxiv_2504_06254.NmLabel`,
  `Papers.arxiv_2504_06254.nmStep`, `Papers.arxiv_2504_06254.nmLTS`,
  `Papers.arxiv_2504_06254.NmDerefAddrs`: concurrent Natarajan-Mittal tree LTS.

## Main results

* `Papers.arxiv_2504_06254.nm_duplicate_indices_strictly_ascending`: all HP duplication pairs
  used in SCOT tree traversal preserve ascending scan order (`src.val < dst.val`).

See `NatarajanMittal` for the memory-safety and bounded-limbo theorems (`nmTree_scot_memory_safe`,
`nmTree_scot_bounded_limbo`) and `NatarajanMittalExamples` for the counterexamples and non-vacuity
witness (`nmTree_scot_nonvacuity`).
-/

public section

namespace Papers.arxiv_2504_06254

open Cslib

universe u

/-! ### 5 Hazard Pointer Indices (`main.tex:414, 418`) -/

/-- The five hazard pointer slot indices used by SCOT for the Natarajan-Mittal tree
(`main.tex:414, 418`). -/
abbrev NmHpIdx := Fin 5

/-- Slot 0: `current` (lowest node currently being protected / considered). -/
@[expose]
def nmHpCurrent : NmHpIdx := ⟨0, by omega⟩

/-- Slot 1: `leaf` (validated current node being inspected). -/
@[expose]
def nmHpLeaf : NmHpIdx := ⟨1, by omega⟩

/-- Slot 2: `parent` (immediate parent of the current node). -/
@[expose]
def nmHpParent : NmHpIdx := ⟨2, by omega⟩

/-- Slot 3: `successor` (last untagged node at the entry to a tagged/flagged region). -/
@[expose]
def nmHpSuccessor : NmHpIdx := ⟨3, by omega⟩

/-- Slot 4: `ancestor` (parent of `successor`, whose clean edge to `successor` SCOT validates). -/
@[expose]
def nmHpAncestor : NmHpIdx := ⟨4, by omega⟩

/-- All HP duplication transitions in SCOT's Natarajan-Mittal traversal (`current → leaf`,
`leaf → parent`, `leaf → successor`, `leaf → ancestor`, `parent → ancestor`) move strictly
upward in slot index (`src.val < dst.val`), preserving `ascending_duplicate_scan_safe`. -/
theorem nm_duplicate_indices_strictly_ascending :
    nmHpCurrent.val < nmHpLeaf.val ∧
    nmHpLeaf.val < nmHpParent.val ∧
    nmHpLeaf.val < nmHpSuccessor.val ∧
    nmHpLeaf.val < nmHpAncestor.val ∧
    nmHpParent.val < nmHpAncestor.val := by
  decide

/-- Update a single slot in a 5-HP table. -/
@[expose]
def setHp5 {P : Type u} [DecidableEq P] (hp : HpTable P 5) (p : P) (i : NmHpIdx)
    (a : Option ℕ) : HpTable P 5 :=
  Function.update hp p (Function.update (hp p) i a)

/-- Clear all five HP slots of thread `p`. -/
@[expose]
def clearHp5 {P : Type u} [DecidableEq P] (hp : HpTable P 5) (p : P) : HpTable P 5 :=
  Function.update hp p (fun _ => none)

/-- Updating slot `i` of thread `p` leaves distinct slot `j ≠ i` unchanged. -/
theorem setHp5_ne_idx {P : Type u} [DecidableEq P] (hp : HpTable P 5) (p : P)
    {i j : NmHpIdx} (hij : j ≠ i) (a : Option ℕ) :
    setHp5 hp p i a p j = hp p j := by
  simp [setHp5, hij]

/-! ### Natarajan-Mittal Tree Nodes, Edges, and SMR Heap -/

/-- Child branch direction in a binary search tree. -/
inductive NmDir where
  /-- Left child branch. -/
  | left
  /-- Right child branch. -/
  | right
  deriving @[expose] DecidableEq

/-- Opposite child branch (`left ↔ right`). -/
@[expose]
def NmDir.other : NmDir → NmDir
  | .left => .right
  | .right => .left

/-- A child pointer carrying the two Natarajan-Mittal mark bits: `flagged` (leaf marked for
logical deletion) and `tagged` (sibling edge marked for physical chain excision)
(`main.tex:309`). -/
@[ext]
structure NmEdge where
  /-- Heap address of the target child node. -/
  target : ℕ
  /-- Flag bit (`true` iff the child edge is flagged for leaf deletion). -/
  flagged : Bool
  /-- Tag bit (`true` iff the child edge is tagged as part of a deletable chain). -/
  tagged : Bool
  deriving @[expose] DecidableEq

namespace NmEdge

/-- Construct an unmarked (clean) child edge pointing to `addr`. -/
@[expose]
def clean (addr : ℕ) : NmEdge := ⟨addr, false, false⟩

/-- Construct a flagged child edge pointing to `addr`. -/
@[expose]
def mkFlagged (addr : ℕ) : NmEdge := ⟨addr, true, false⟩

/-- Construct a tagged child edge pointing to `addr`. -/
@[expose]
def mkTagged (addr : ℕ) : NmEdge := ⟨addr, false, true⟩

/-- Whether the edge carries neither a flag nor a tag bit. -/
@[expose]
def isClean (e : NmEdge) : Bool := !e.flagged && !e.tagged

/-- Whether the edge is either flagged or tagged (`!e.isClean`). -/
@[expose]
def isMarked (e : NmEdge) : Bool := e.flagged || e.tagged

end NmEdge

/-- A node of the leaf-oriented external Natarajan-Mittal BST (`main.tex:308`): internal routing
nodes carry `left` and `right` child edges, while external leaf nodes store keys. -/
inductive NmNode (K : Type u) where
  /-- Internal routing node (`routeKey = none` for sentinel super-root). -/
  | internal (routeKey : Option K) (left right : NmEdge)
  /-- External leaf node (`key = none` for sentinel boundary leaves). -/
  | leaf (key : Option K)
  deriving @[expose] DecidableEq

/-- Select the `left` or `right` child edge from a pair of edges. -/
@[expose]
def childOf (el er : NmEdge) : NmDir → NmEdge
  | .left => el
  | .right => er

/-- Replace the `left` or `right` child edge of an internal node. -/
@[expose]
def setChildOf (el er : NmEdge) (d : NmDir) (e : NmEdge) : NmEdge × NmEdge :=
  match d with
  | .left => (e, er)
  | .right => (el, e)

/-- Extract the child edge in direction `d` if `nd` is internal (`none` for leaves). -/
@[expose]
def NmNode.child? {K : Type u} : NmNode K → NmDir → Option NmEdge
  | .internal _ el er, d => some (childOf el er d)
  | .leaf _, _ => none

/-- Update child edge `d` of an internal node to `e` (no-op on leaves). -/
@[expose]
def NmNode.setChild {K : Type u} (nd : NmNode K) (d : NmDir) (e : NmEdge) : NmNode K :=
  match nd with
  | .internal rk el er =>
      let (el', er') := setChildOf el er d e
      .internal rk el' er'
  | .leaf kv => .leaf kv

/-- SMR lifecycle status of a Natarajan-Mittal tree heap slot. -/
inductive NmSlotStatus (K : Type u) where
  /-- Never allocated. -/
  | unallocated
  /-- Currently allocated and reachable in the live tree. -/
  | live (node : NmNode K)
  /-- Retired by physical unlinking and sitting in the limbo list. -/
  | retired (node : NmNode K)
  /-- Reclaimed by SMR (dereferencing causes use-after-free; eligible for ABA recycling). -/
  | freed
  deriving @[expose] DecidableEq

/-- A heap cell for the Natarajan-Mittal tree pairing SMR status with ghost generation `ver`. -/
@[ext]
structure NmSlot (K : Type u) where
  /-- SMR lifecycle status. -/
  status : NmSlotStatus K
  /-- Ghost allocation generation counter (incremented on allocation/recycling). -/
  ver : ℕ
  deriving @[expose] DecidableEq

/-- A heap slot is allocated and currently live. -/
@[expose]
def NmSlot.IsLive {K : Type u} (slot : NmSlot K) : Prop :=
  ∃ nd, slot.status = .live nd

/-- A heap slot is safe to dereference (`live` or `retired`, never `freed` or `unallocated`). -/
@[expose]
def NmSlot.IsLiveOrRetired {K : Type u} (slot : NmSlot K) : Prop :=
  ∃ nd, slot.status = .live nd ∨ slot.status = .retired nd

/-- Extract the stored tree node when the slot is `live` or `retired`. -/
@[expose]
def NmSlot.node? {K : Type u} (slot : NmSlot K) : Option (NmNode K) :=
  match slot.status with
  | .live nd => some nd
  | .retired nd => some nd
  | .unallocated => none
  | .freed => none

/-- Read child edge `d` from a heap slot (`none` if leaf, unallocated, or freed). -/
@[expose]
def NmSlot.child? {K : Type u} (slot : NmSlot K) (d : NmDir) : Option NmEdge :=
  match slot.node? with
  | some nd => nd.child? d
  | none => none

/-- Move a `.live` tree slot into `.retired` while keeping its node and generation. -/
@[expose]
def retireNmSlot {K : Type u} (slot : NmSlot K) : NmSlot K :=
  match slot.status with
  | .live nd => { slot with status := .retired nd }
  | _ => slot

/-- Update child `d` of a `.live` tree slot to `e`. -/
@[expose]
def setLiveChild {K : Type u} (slot : NmSlot K) (d : NmDir) (e : NmEdge) : NmSlot K :=
  match slot.status with
  | .live nd => { slot with status := .live (nd.setChild d e) }
  | _ => slot

/-- Retire every address in `addrs` within `heap`. -/
@[expose]
def retireNmList {K : Type u} (heap : ℕ → NmSlot K) (addrs : List ℕ) : ℕ → NmSlot K :=
  fun a => if a ∈ addrs then retireNmSlot (heap a) else heap a

/-- Permanent sentinel super-root address (`0`). -/
@[expose]
def nmRootAddr : ℕ := 0

/-- Initial left sentinel leaf address (`1`). -/
@[expose]
def nmLeftSentinel : ℕ := 1

/-- Initial right sentinel leaf address (`2`). -/
@[expose]
def nmRightSentinel : ℕ := 2

/-- Initial empty Natarajan-Mittal tree heap: super-root `0` with clean sentinel leaves `1, 2`. -/
@[expose]
def nmInitHeap (K : Type u) : ℕ → NmSlot K := fun a =>
  match a with
  | 0 => { status := .live (.internal none (NmEdge.clean 1) (NmEdge.clean 2)), ver := 1 }
  | 1 => { status := .live (.leaf none), ver := 1 }
  | 2 => { status := .live (.leaf none), ver := 1 }
  | _ => { status := .unallocated, ver := 0 }

/-! ### Tagged Chains and Marked Paths -/

/-- A non-empty chain of live internal nodes `chain` starting at `first` whose on-path child edges
are `tagged` leading to `surv`, and whose off-path sibling edges are `flagged` leading to live
leaves `deadLeaves` (`main.tex:309-311`, Fig. 3 `fig:SCOTNM`). -/
inductive NmTaggedChain {K : Type u} (heap : ℕ → NmSlot K) :
    ℕ → List ℕ → List ℕ → ℕ → Prop where
  /-- Single tagged internal node `u` with tagged child `surv` and flagged sibling leaf. -/
  | single (u deadLeaf surv : ℕ) (rk : Option K) (el er : NmEdge) (dTag : NmDir)
      (hlive : (heap u).status = .live (.internal rk el er))
      (htag : childOf el er dTag = NmEdge.mkTagged surv)
      (hflag : childOf el er dTag.other = NmEdge.mkFlagged deadLeaf)
      (hleaf : ∃ kv, (heap deadLeaf).status = .live (.leaf kv)) :
      NmTaggedChain heap u [u] [deadLeaf] surv
  /-- Tagged internal node `u` followed by a further tagged chain from `v` to `surv`. -/
  | cons (u v deadLeaf surv : ℕ) (vs ls : List ℕ) (rk : Option K) (el er : NmEdge) (dTag : NmDir)
      (hlive : (heap u).status = .live (.internal rk el er))
      (htag : childOf el er dTag = NmEdge.mkTagged v)
      (hflag : childOf el er dTag.other = NmEdge.mkFlagged deadLeaf)
      (hleaf : ∃ kv, (heap deadLeaf).status = .live (.leaf kv))
      (hrest : NmTaggedChain heap v vs ls surv) :
      NmTaggedChain heap u (u :: vs) (deadLeaf :: ls) surv

/-- Reachability from live node `u` to `v` via zero or more marked (`flagged` or `tagged`) child
edges in `heap`. -/
inductive NmMarkedPath {K : Type u} (heap : ℕ → NmSlot K) : ℕ → ℕ → Prop where
  /-- Zero-step path from `u` to itself. -/
  | refl (u : ℕ) : NmMarkedPath heap u u
  /-- One marked child edge `e` (`flagged || tagged`) from live `u` followed by a marked path. -/
  | step {u w v : ℕ} (rk : Option K) (el er : NmEdge) (d : NmDir) (e : NmEdge)
      (hlive : (heap u).status = .live (.internal rk el er))
      (hchild : childOf el er d = e)
      (hmarked : e.isMarked = true)
      (htgt : e.target = w)
      (hrest : NmMarkedPath heap w v) :
      NmMarkedPath heap u v

/-! ### Concurrent Natarajan-Mittal Tree Operational Semantics (`main.tex:412-420`) -/

/-- Validation mode controlling whether SCOT's ancestor→successor check is applied on both
`tagged` and `flagged` edges (`.scot`), only on `tagged` edges (`.taggedOnly`, `main.tex:418`),
or omitted altogether (`.naive`, `main.tex:186-188, 451`). -/
inductive NmValidationMode where
  /-- Full SCOT: validates `(ancestor, dirA) == clean successor` on both `tagged` and `flagged`. -/
  | scot
  /-- Ablated SCOT: validates ancestor→successor only on `tagged` edges, not `flagged` leaves. -/
  | taggedOnly
  /-- Naive HP: validates only local edge equality `(curr, dir) == e`, never ancestor→successor. -/
  | naive
  deriving @[expose] DecidableEq

/-- Local traversal phase for a thread searching the Natarajan-Mittal tree with 5 HPs. -/
inductive NmPhase (K : Type u) where
  /-- Thread is idle (holding no hazard pointers). -/
  | idle
  /-- Thread is at validated node `curr` (in `nmHpLeaf`) with `anc` (`nmHpAncestor`), clean
  branch `dirA`, `succ` (`nmHpSuccessor`), and `par` (`nmHpParent`). -/
  | atNode (key : K) (anc : ℕ) (dirA : NmDir) (succ : ℕ) (par : ℕ) (curr : ℕ)
  /-- Thread read edge `e` from `(curr, dir)` and wrote `e.target` into `nmHpCurrent`; it must
  now validate `e` according to `NmValidationMode`. -/
  | validate (key : K) (anc : ℕ) (dirA : NmDir) (succ : ℕ) (par : ℕ) (curr : ℕ)
      (dir : NmDir) (e : NmEdge)
  deriving DecidableEq

/-- Global state of the Natarajan-Mittal tree with 5 hazard pointers per thread. -/
@[ext]
structure NmState (P K : Type u) where
  /-- Explicit SMR tree heap with retirement and ABA-permitting freeing. -/
  heap : ℕ → NmSlot K
  /-- Five hazard pointer slots per thread (`current`, `leaf`, `parent`, `successor`,
  `ancestor`). -/
  hp : HpTable P 5
  /-- Per-thread search control state. -/
  threads : P → NmPhase K

/-- Initial state of `nmLTS` (empty tree with sentinel super-root `0` and leaves `1, 2`). -/
@[expose]
def nmInit (P K : Type u) : NmState P K where
  heap := nmInitHeap K
  hp := fun _ _ => none
  threads := fun _ => .idle

/-- Transition labels of `nmLTS`. -/
inductive NmLabel (P K : Type u) where
  /-- Thread `p` starts a tree search for `key` at `nmRootAddr`. -/
  | start (p : P) (key : K)
  /-- Thread `p` dereferences `curr` to read child edge `dir` (or detect a leaf). -/
  | readChild (p : P) (dir : NmDir)
  /-- Thread `p` runs HP / SCOT validation for the candidate child in `nmHpCurrent`. -/
  | validateChild (p : P)
  /-- Thread `p` finishes search and clears its 5 hazard pointers. -/
  | finish (p : P)
  /-- Atomic leaf insertion splitting live clean edge `(parent, dir) → oldLeaf` into a new internal
  node `newInt` routing to `oldLeaf` and `newLeaf` (`newInt`, `newLeaf` fresh or recycled). -/
  | insertLeaf (p : P) (parent : ℕ) (dir : NmDir) (newInt newLeaf : ℕ) (rk k : K)
  /-- Logical deletion step 1 (`main.tex:309`): flags clean edge `(parent, dir) → leaf`. -/
  | flagLeaf (p : P) (parent : ℕ) (dir : NmDir)
  /-- Logical deletion step 2 (`main.tex:309`): tags clean sibling edge `(parent, dir)` once
  `(parent, dir.other)` is already flagged. -/
  | tagSibling (p : P) (parent : ℕ) (dir : NmDir)
  /-- Physical deletion (`main.tex:311`, Fig. 3 `fig:SCOTNM`): single-CAS excision of tagged chain
  `chain` and flagged sibling leaves `deadLeaves` from clean `(anc, dirA) → first` to `surv`,
  retiring all nodes in `chain ++ deadLeaves`. -/
  | unlinkTaggedChain (p : P) (anc : ℕ) (dirA : NmDir) (chain deadLeaves : List ℕ) (surv : ℕ)
  /-- Adversarial SMR reclamation of an unprotected `.retired` slot to `.freed`. -/
  | reclaim (addr : ℕ)
  deriving DecidableEq

/-- Helper setting all four validated traversal HPs (`leaf`, `parent`, `successor`, `ancestor`)
to `nmRootAddr`. -/
@[expose]
def nmResetRootHp {P : Type u} [DecidableEq P] (hp : HpTable P 5) (p : P) : HpTable P 5 :=
  setHp5 (setHp5 (setHp5 (setHp5 (clearHp5 hp p) p nmHpLeaf (some nmRootAddr))
    p nmHpParent (some nmRootAddr)) p nmHpSuccessor (some nmRootAddr))
    p nmHpAncestor (some nmRootAddr)

/-- Whether validation of marked edge `e` under `mode` requires SCOT's ancestor→successor check
(`main.tex:416-418`). -/
@[expose]
def NmValidationMode.usesScotCheck (mode : NmValidationMode) (e : NmEdge) : Bool :=
  match mode with
  | .scot => e.flagged || e.tagged
  | .taggedOnly => e.tagged
  | .naive => false

/-- Transition relation of the concurrent Natarajan-Mittal tree under `mode`. -/
inductive nmStep {P K : Type u} [DecidableEq P] (mode : NmValidationMode) :
    NmState P K → NmLabel P K → NmState P K → Prop where
  | start {s : NmState P K} {p : P} {key : K} (hidle : s.threads p = .idle) :
      nmStep mode s (.start p key)
        { s with
          hp := nmResetRootHp s.hp p
          threads := Function.update s.threads p
            (.atNode key nmRootAddr .left nmRootAddr nmRootAddr nmRootAddr) }
  | readChild_internal {s : NmState P K} {p : P} {key : K} {anc succ par curr : ℕ}
      {dirA dir : NmDir} {e : NmEdge}
      (hth : s.threads p = .atNode key anc dirA succ par curr)
      (hchild : (s.heap curr).child? dir = some e) :
      nmStep mode s (.readChild p dir)
        { s with
          hp := setHp5 s.hp p nmHpCurrent (some e.target)
          threads := Function.update s.threads p
            (.validate key anc dirA succ par curr dir e) }
  | readChild_leaf {s : NmState P K} {p : P} {key : K} {anc succ par curr : ℕ}
      {dirA dir : NmDir}
      (hth : s.threads p = .atNode key anc dirA succ par curr)
      (hnone : (s.heap curr).child? dir = none) :
      nmStep mode s (.readChild p dir)
        { s with
          hp := clearHp5 s.hp p
          threads := Function.update s.threads p .idle }
  | validate_clean_ok {s : NmState P K} {p : P} {key : K} {anc succ par curr : ℕ}
      {dirA dir : NmDir} {e : NmEdge}
      (hth : s.threads p = .validate key anc dirA succ par curr dir e)
      (hclean : e.isClean = true)
      (hval : (s.heap curr).child? dir = some e) :
      nmStep mode s (.validateChild p)
        { s with
          hp := setHp5 (setHp5 (setHp5 (setHp5 s.hp p nmHpLeaf (some e.target))
            p nmHpParent (some curr)) p nmHpSuccessor (some e.target))
            p nmHpAncestor (some curr)
          threads := Function.update s.threads p
            (.atNode key curr dir e.target curr e.target) }
  | validate_marked_scot_ok {s : NmState P K} {p : P} {key : K} {anc succ par curr : ℕ}
      {dirA dir : NmDir} {e : NmEdge}
      (hth : s.threads p = .validate key anc dirA succ par curr dir e)
      (hmk : e.isMarked = true)
      (hscot_mode : mode.usesScotCheck e = true)
      (hscot : (s.heap anc).child? dirA = some (NmEdge.clean succ)) :
      nmStep mode s (.validateChild p)
        { s with
          hp := setHp5 (setHp5 s.hp p nmHpLeaf (some e.target)) p nmHpParent (some curr)
          threads := Function.update s.threads p (.atNode key anc dirA succ curr e.target) }
  | validate_marked_local_ok {s : NmState P K} {p : P} {key : K} {anc succ par curr : ℕ}
      {dirA dir : NmDir} {e : NmEdge}
      (hth : s.threads p = .validate key anc dirA succ par curr dir e)
      (hmk : e.isMarked = true)
      (hlocal_mode : mode.usesScotCheck e = false)
      (hval : (s.heap curr).child? dir = some e) :
      nmStep mode s (.validateChild p)
        { s with
          hp := setHp5 (setHp5 s.hp p nmHpLeaf (some e.target)) p nmHpParent (some curr)
          threads := Function.update s.threads p (.atNode key anc dirA succ curr e.target) }
  | validate_fail {s : NmState P K} {p : P} {key : K} {anc succ par curr : ℕ}
      {dirA dir : NmDir} {e : NmEdge}
      (hth : s.threads p = .validate key anc dirA succ par curr dir e)
      (hfail : if mode.usesScotCheck e then (s.heap anc).child? dirA ≠ some (NmEdge.clean succ)
               else (s.heap curr).child? dir ≠ some e) :
      nmStep mode s (.validateChild p)
        { s with
          hp := nmResetRootHp s.hp p
          threads := Function.update s.threads p
            (.atNode key nmRootAddr .left nmRootAddr nmRootAddr nmRootAddr) }
  | finish {s : NmState P K} {p : P} {key : K} {anc succ par curr : ℕ} {dirA : NmDir}
      (hth : s.threads p = .atNode key anc dirA succ par curr) :
      nmStep mode s (.finish p)
        { s with
          hp := clearHp5 s.hp p
          threads := Function.update s.threads p .idle }
  | insertLeaf {s : NmState P K} {p : P} {parent newInt newLeaf oldLeaf : ℕ} {dir : NmDir}
      {rk k : K} {prk : Option K} {el er : NmEdge}
      (hpar_live : (s.heap parent).status = .live (.internal prk el er))
      (hchild : childOf el er dir = NmEdge.clean oldLeaf)
      (hold_leaf : ∃ kv, (s.heap oldLeaf).status = .live (.leaf kv))
      (hfree_int : (s.heap newInt).status = .unallocated ∨ (s.heap newInt).status = .freed)
      (hfree_leaf : (s.heap newLeaf).status = .unallocated ∨ (s.heap newLeaf).status = .freed)
      (hne_new : newInt ≠ newLeaf) :
      nmStep mode s (.insertLeaf p parent dir newInt newLeaf rk k)
        { s with
          heap := fun a =>
            if a = newInt then
              { status := .live (.internal (some rk) (NmEdge.clean oldLeaf) (NmEdge.clean newLeaf))
                ver := (s.heap newInt).ver + 1 }
            else if a = newLeaf then
              { status := .live (.leaf (some k)), ver := (s.heap newLeaf).ver + 1 }
            else if a = parent then
              setLiveChild (s.heap parent) dir (NmEdge.clean newInt)
            else s.heap a }
  | flagLeaf {s : NmState P K} {p : P} {parent leafAddr : ℕ} {dir : NmDir}
      {prk : Option K} {el er : NmEdge}
      (hne_root : parent ≠ nmRootAddr)
      (hpar_live : (s.heap parent).status = .live (.internal prk el er))
      (hchild : childOf el er dir = NmEdge.clean leafAddr)
      (hleaf : ∃ kv, (s.heap leafAddr).status = .live (.leaf kv)) :
      nmStep mode s (.flagLeaf p parent dir)
        { s with
          heap := Function.update s.heap parent
            (setLiveChild (s.heap parent) dir (NmEdge.mkFlagged leafAddr)) }
  | tagSibling {s : NmState P K} {p : P} {parent sibAddr deadLeaf : ℕ} {dir : NmDir}
      {prk : Option K} {el er : NmEdge}
      (hne_root : parent ≠ nmRootAddr)
      (hpar_live : (s.heap parent).status = .live (.internal prk el er))
      (hflag_other : childOf el er dir.other = NmEdge.mkFlagged deadLeaf)
      (hclean_sib : childOf el er dir = NmEdge.clean sibAddr) :
      nmStep mode s (.tagSibling p parent dir)
        { s with
          heap := Function.update s.heap parent
            (setLiveChild (s.heap parent) dir (NmEdge.mkTagged sibAddr)) }
  | unlinkTaggedChain {s : NmState P K} {p : P} {anc first surv : ℕ} {dirA : NmDir}
      {rest deadLeaves : List ℕ} {ark : Option K} {el er : NmEdge}
      (hanc_live : (s.heap anc).status = .live (.internal ark el er))
      (hanc_child : childOf el er dirA = NmEdge.clean first)
      (hchain : NmTaggedChain s.heap first (first :: rest) deadLeaves surv) :
      nmStep mode s (.unlinkTaggedChain p anc dirA (first :: rest) deadLeaves surv)
        { s with
          heap := fun a =>
            if a = anc then setLiveChild (s.heap anc) dirA (NmEdge.clean surv)
            else retireNmList s.heap ((first :: rest) ++ deadLeaves) a }
  | reclaim {s : NmState P K} {addr : ℕ} {nd : NmNode K}
      (hret : (s.heap addr).status = .retired nd)
      (hunprot : ¬ IsProtected s.hp addr) :
      nmStep mode s (.reclaim addr)
        { s with heap := Function.update s.heap addr { s.heap addr with status := .freed } }

/-- Labeled transition system for the concurrent Natarajan-Mittal BST under `mode`. -/
@[expose]
def nmLTS (mode : NmValidationMode) (P K : Type u) [DecidableEq P] :
    LTS (NmState P K) (NmLabel P K) where
  Tr := nmStep mode

/-- Heap addresses dereferenced by a transition of `nmLTS`. -/
@[expose]
def NmDerefAddrs {P K : Type u} (mode : NmValidationMode) (s : NmState P K) :
    NmLabel P K → Set ℕ
  | .readChild p _ =>
      match s.threads p with
      | .atNode _ _ _ _ _ curr => {curr}
      | _ => ∅
  | .validateChild p =>
      match s.threads p with
      | .validate _ anc _ _ _ curr _ e =>
          if mode.usesScotCheck e then {anc} else {curr}
      | _ => ∅
  | _ => ∅

/-! ### Semantic API Lemmas -/

section SemanticAPI

theorem nmHpCurrent_val : nmHpCurrent.val = 0 := rfl
theorem nmHpLeaf_val : nmHpLeaf.val = 1 := rfl
theorem nmHpParent_val : nmHpParent.val = 2 := rfl
theorem nmHpSuccessor_val : nmHpSuccessor.val = 3 := rfl
theorem nmHpAncestor_val : nmHpAncestor.val = 4 := rfl

@[simp] theorem nmHpCurrent_ne_leaf : nmHpCurrent ≠ nmHpLeaf := by decide
@[simp] theorem nmHpCurrent_ne_parent : nmHpCurrent ≠ nmHpParent := by decide
@[simp] theorem nmHpCurrent_ne_successor : nmHpCurrent ≠ nmHpSuccessor := by decide
@[simp] theorem nmHpCurrent_ne_ancestor : nmHpCurrent ≠ nmHpAncestor := by decide
@[simp] theorem nmHpLeaf_ne_current : nmHpLeaf ≠ nmHpCurrent := by decide
@[simp] theorem nmHpLeaf_ne_parent : nmHpLeaf ≠ nmHpParent := by decide
@[simp] theorem nmHpLeaf_ne_successor : nmHpLeaf ≠ nmHpSuccessor := by decide
@[simp] theorem nmHpLeaf_ne_ancestor : nmHpLeaf ≠ nmHpAncestor := by decide
@[simp] theorem nmHpParent_ne_current : nmHpParent ≠ nmHpCurrent := by decide
@[simp] theorem nmHpParent_ne_leaf : nmHpParent ≠ nmHpLeaf := by decide
@[simp] theorem nmHpParent_ne_successor : nmHpParent ≠ nmHpSuccessor := by decide
@[simp] theorem nmHpParent_ne_ancestor : nmHpParent ≠ nmHpAncestor := by decide
@[simp] theorem nmHpSuccessor_ne_current : nmHpSuccessor ≠ nmHpCurrent := by decide
@[simp] theorem nmHpSuccessor_ne_leaf : nmHpSuccessor ≠ nmHpLeaf := by decide
@[simp] theorem nmHpSuccessor_ne_parent : nmHpSuccessor ≠ nmHpParent := by decide
@[simp] theorem nmHpSuccessor_ne_ancestor : nmHpSuccessor ≠ nmHpAncestor := by decide
@[simp] theorem nmHpAncestor_ne_current : nmHpAncestor ≠ nmHpCurrent := by decide
@[simp] theorem nmHpAncestor_ne_leaf : nmHpAncestor ≠ nmHpLeaf := by decide
@[simp] theorem nmHpAncestor_ne_parent : nmHpAncestor ≠ nmHpParent := by decide
@[simp] theorem nmHpAncestor_ne_successor : nmHpAncestor ≠ nmHpSuccessor := by decide

@[simp] theorem setHp5_self_same {P : Type u} [DecidableEq P] (hp : HpTable P 5) (p : P)
    (i : NmHpIdx) (a : Option ℕ) : setHp5 hp p i a p i = a := by simp [setHp5]

@[simp] theorem setHp5_self_ne {P : Type u} [DecidableEq P] (hp : HpTable P 5) (p : P)
    {i j : NmHpIdx} (h : j ≠ i) (a : Option ℕ) : setHp5 hp p i a p j = hp p j :=
  setHp5_ne_idx hp p h a

@[simp] theorem setHp5_ne {P : Type u} [DecidableEq P] (hp : HpTable P 5) {p q : P}
    (h : q ≠ p) (i : NmHpIdx) (a : Option ℕ) (j : NmHpIdx) :
    setHp5 hp p i a q j = hp q j := by simp [setHp5, Function.update_of_ne h]

@[simp] theorem clearHp5_self {P : Type u} [DecidableEq P] (hp : HpTable P 5) (p : P)
    (i : NmHpIdx) : clearHp5 hp p p i = none := by simp [clearHp5]

@[simp] theorem clearHp5_ne {P : Type u} [DecidableEq P] (hp : HpTable P 5) {p q : P}
    (h : q ≠ p) (i : NmHpIdx) : clearHp5 hp p q i = hp q i := by
  simp [clearHp5, Function.update_of_ne h]

@[simp] theorem nmResetRootHp_self_current {P : Type u} [DecidableEq P]
    (hp : HpTable P 5) (p : P) : nmResetRootHp hp p p nmHpCurrent = none := by
  simp [nmResetRootHp]

@[simp] theorem nmResetRootHp_self_leaf {P : Type u} [DecidableEq P]
    (hp : HpTable P 5) (p : P) : nmResetRootHp hp p p nmHpLeaf = some nmRootAddr := by
  simp [nmResetRootHp]

@[simp] theorem nmResetRootHp_self_parent {P : Type u} [DecidableEq P]
    (hp : HpTable P 5) (p : P) : nmResetRootHp hp p p nmHpParent = some nmRootAddr := by
  simp [nmResetRootHp]

@[simp] theorem nmResetRootHp_self_successor {P : Type u} [DecidableEq P]
    (hp : HpTable P 5) (p : P) : nmResetRootHp hp p p nmHpSuccessor = some nmRootAddr := by
  simp [nmResetRootHp]

@[simp] theorem nmResetRootHp_self_ancestor {P : Type u} [DecidableEq P]
    (hp : HpTable P 5) (p : P) : nmResetRootHp hp p p nmHpAncestor = some nmRootAddr := by
  simp [nmResetRootHp]

@[simp] theorem nmResetRootHp_ne {P : Type u} [DecidableEq P]
    (hp : HpTable P 5) {p q : P} (h : q ≠ p) (j : NmHpIdx) :
    nmResetRootHp hp p q j = hp q j := by
  simp [nmResetRootHp, h]

@[simp] theorem NmDir.other_left : NmDir.left.other = .right := rfl
@[simp] theorem NmDir.other_right : NmDir.right.other = .left := rfl
@[simp] theorem NmDir.other_other (d : NmDir) : d.other.other = d := by cases d <;> rfl
@[simp] theorem NmDir.other_ne (d : NmDir) : d.other ≠ d := by cases d <;> decide
@[simp] theorem NmDir.ne_other (d : NmDir) : d ≠ d.other := by cases d <;> decide

@[simp] theorem NmEdge.clean_target (a : ℕ) : (NmEdge.clean a).target = a := rfl
@[simp] theorem NmEdge.clean_flagged (a : ℕ) : (NmEdge.clean a).flagged = false := rfl
@[simp] theorem NmEdge.clean_tagged (a : ℕ) : (NmEdge.clean a).tagged = false := rfl
@[simp] theorem NmEdge.mkFlagged_target (a : ℕ) : (NmEdge.mkFlagged a).target = a := rfl
@[simp] theorem NmEdge.mkFlagged_flagged (a : ℕ) : (NmEdge.mkFlagged a).flagged = true := rfl
@[simp] theorem NmEdge.mkFlagged_tagged (a : ℕ) : (NmEdge.mkFlagged a).tagged = false := rfl
@[simp] theorem NmEdge.mkTagged_target (a : ℕ) : (NmEdge.mkTagged a).target = a := rfl
@[simp] theorem NmEdge.mkTagged_flagged (a : ℕ) : (NmEdge.mkTagged a).flagged = false := rfl
@[simp] theorem NmEdge.mkTagged_tagged (a : ℕ) : (NmEdge.mkTagged a).tagged = true := rfl

@[simp] theorem NmEdge.clean_isClean (a : ℕ) : (NmEdge.clean a).isClean = true := rfl
@[simp] theorem NmEdge.clean_isMarked (a : ℕ) : (NmEdge.clean a).isMarked = false := rfl
@[simp] theorem NmEdge.mkFlagged_isClean (a : ℕ) : (NmEdge.mkFlagged a).isClean = false := rfl
@[simp] theorem NmEdge.mkFlagged_isMarked (a : ℕ) : (NmEdge.mkFlagged a).isMarked = true := rfl
@[simp] theorem NmEdge.mkTagged_isClean (a : ℕ) : (NmEdge.mkTagged a).isClean = false := rfl
@[simp] theorem NmEdge.mkTagged_isMarked (a : ℕ) : (NmEdge.mkTagged a).isMarked = true := rfl

@[simp] theorem NmEdge.clean_inj {a b : ℕ} : NmEdge.clean a = NmEdge.clean b ↔ a = b :=
  ⟨fun h => congrArg NmEdge.target h, fun h => h ▸ rfl⟩
@[simp] theorem NmEdge.mkFlagged_inj {a b : ℕ} :
    NmEdge.mkFlagged a = NmEdge.mkFlagged b ↔ a = b :=
  ⟨fun h => congrArg NmEdge.target h, fun h => h ▸ rfl⟩
@[simp] theorem NmEdge.mkTagged_inj {a b : ℕ} :
    NmEdge.mkTagged a = NmEdge.mkTagged b ↔ a = b :=
  ⟨fun h => congrArg NmEdge.target h, fun h => h ▸ rfl⟩

@[simp] theorem NmEdge.clean_ne_mkFlagged (a b : ℕ) : NmEdge.clean a ≠ NmEdge.mkFlagged b := by
  intro h; have := congrArg NmEdge.flagged h; simp at this
@[simp] theorem NmEdge.mkFlagged_ne_clean (a b : ℕ) : NmEdge.mkFlagged a ≠ NmEdge.clean b :=
  (NmEdge.clean_ne_mkFlagged b a).symm
@[simp] theorem NmEdge.clean_ne_mkTagged (a b : ℕ) : NmEdge.clean a ≠ NmEdge.mkTagged b := by
  intro h; have := congrArg NmEdge.tagged h; simp at this
@[simp] theorem NmEdge.mkTagged_ne_clean (a b : ℕ) : NmEdge.mkTagged a ≠ NmEdge.clean b :=
  (NmEdge.clean_ne_mkTagged b a).symm
@[simp] theorem NmEdge.mkFlagged_ne_mkTagged (a b : ℕ) :
    NmEdge.mkFlagged a ≠ NmEdge.mkTagged b := by
  intro h; have := congrArg NmEdge.flagged h; simp at this
@[simp] theorem NmEdge.mkTagged_ne_mkFlagged (a b : ℕ) :
    NmEdge.mkTagged a ≠ NmEdge.mkFlagged b :=
  (NmEdge.mkFlagged_ne_mkTagged b a).symm

theorem NmEdge.isClean_eq_true_iff (e : NmEdge) :
    e.isClean = true ↔ e.flagged = false ∧ e.tagged = false := by
  cases e with | mk t f g => cases f <;> cases g <;> simp [NmEdge.isClean]

theorem NmEdge.isMarked_eq_true_iff (e : NmEdge) :
    e.isMarked = true ↔ e.flagged = true ∨ e.tagged = true := by
  cases e with | mk t f g => cases f <;> cases g <;> simp [NmEdge.isMarked]

theorem NmEdge.isMarked_of_isClean_false {e : NmEdge} (h : e.isClean = false) :
    e.isMarked = true := by
  cases e with | mk t f g => cases f <;> cases g <;> simp_all [NmEdge.isClean, NmEdge.isMarked]

theorem NmEdge.isClean_of_isMarked_false {e : NmEdge} (h : e.isMarked = false) :
    e.isClean = true := by
  cases e with | mk t f g => cases f <;> cases g <;> simp_all [NmEdge.isClean, NmEdge.isMarked]

theorem NmEdge.eq_clean_of_isClean {e : NmEdge} (h : e.isClean = true) :
    e = NmEdge.clean e.target := by
  cases e with | mk t f g => cases f <;> cases g <;> simp_all [NmEdge.isClean, NmEdge.clean]

@[simp] theorem childOf_left (el er : NmEdge) : childOf el er .left = el := rfl
@[simp] theorem childOf_right (el er : NmEdge) : childOf el er .right = er := rfl

@[simp] theorem setChildOf_left (el er e : NmEdge) : setChildOf el er .left e = (e, er) := rfl
@[simp] theorem setChildOf_right (el er e : NmEdge) : setChildOf el er .right e = (el, e) := rfl

@[simp] theorem childOf_setChildOf_self (el er : NmEdge) (d : NmDir) (e : NmEdge) :
    childOf (setChildOf el er d e).1 (setChildOf el er d e).2 d = e := by
  cases d <;> rfl

@[simp] theorem childOf_setChildOf_ne (el er : NmEdge) {d d' : NmDir} (h : d' ≠ d) (e : NmEdge) :
    childOf (setChildOf el er d e).1 (setChildOf el er d e).2 d' = childOf el er d' := by
  cases d <;> cases d' <;> simp_all

@[simp] theorem NmNode.child?_internal {K : Type u} (rk : Option K) (el er : NmEdge) (d : NmDir) :
    (NmNode.internal rk el er).child? d = some (childOf el er d) := rfl

@[simp] theorem NmNode.child?_leaf {K : Type u} (kv : Option K) (d : NmDir) :
    (NmNode.leaf kv).child? d = none := rfl

@[simp] theorem NmNode.setChild_internal {K : Type u} (rk : Option K) (el er : NmEdge)
    (d : NmDir) (e : NmEdge) :
    (NmNode.internal rk el er).setChild d e =
      .internal rk (setChildOf el er d e).1 (setChildOf el er d e).2 := by
  cases d <;> rfl

@[simp] theorem NmNode.setChild_leaf {K : Type u} (kv : Option K) (d : NmDir) (e : NmEdge) :
    (NmNode.leaf kv).setChild d e = .leaf kv := rfl

theorem NmSlot.isLive_iff {K : Type u} (slot : NmSlot K) :
    slot.IsLive ↔ ∃ nd, slot.status = .live nd := Iff.rfl

theorem NmSlot.isLiveOrRetired_iff {K : Type u} (slot : NmSlot K) :
    slot.IsLiveOrRetired ↔ ∃ nd, slot.status = .live nd ∨ slot.status = .retired nd := Iff.rfl

@[simp] theorem NmSlot.node?_live {K : Type u} (nd : NmNode K) (v : ℕ) :
    (NmSlot.mk (.live nd) v).node? = some nd := rfl
@[simp] theorem NmSlot.node?_retired {K : Type u} (nd : NmNode K) (v : ℕ) :
    (NmSlot.mk (.retired nd) v).node? = some nd := rfl
@[simp] theorem NmSlot.node?_unallocated {K : Type u} (v : ℕ) :
    (NmSlot.mk (.unallocated : NmSlotStatus K) v).node? = none := rfl
@[simp] theorem NmSlot.node?_freed {K : Type u} (v : ℕ) :
    (NmSlot.mk (.freed : NmSlotStatus K) v).node? = none := rfl

theorem NmSlot.node?_of_live {K : Type u} {slot : NmSlot K} {nd : NmNode K}
    (h : slot.status = .live nd) : slot.node? = some nd := by cases slot; cases h; rfl
theorem NmSlot.node?_of_retired {K : Type u} {slot : NmSlot K} {nd : NmNode K}
    (h : slot.status = .retired nd) : slot.node? = some nd := by cases slot; cases h; rfl
theorem NmSlot.node?_of_unallocated {K : Type u} {slot : NmSlot K}
    (h : slot.status = .unallocated) : slot.node? = none := by cases slot; cases h; rfl
theorem NmSlot.node?_of_freed {K : Type u} {slot : NmSlot K}
    (h : slot.status = .freed) : slot.node? = none := by cases slot; cases h; rfl

@[simp] theorem NmSlot.child?_live {K : Type u} (nd : NmNode K) (v : ℕ) (d : NmDir) :
    (NmSlot.mk (.live nd) v).child? d = nd.child? d := rfl
@[simp] theorem NmSlot.child?_retired {K : Type u} (nd : NmNode K) (v : ℕ) (d : NmDir) :
    (NmSlot.mk (.retired nd) v).child? d = nd.child? d := rfl
@[simp] theorem NmSlot.child?_unallocated {K : Type u} (v : ℕ) (d : NmDir) :
    (NmSlot.mk (.unallocated : NmSlotStatus K) v).child? d = none := rfl
@[simp] theorem NmSlot.child?_freed {K : Type u} (v : ℕ) (d : NmDir) :
    (NmSlot.mk (.freed : NmSlotStatus K) v).child? d = none := rfl

theorem NmSlot.child?_of_live {K : Type u} {slot : NmSlot K} {nd : NmNode K}
    (h : slot.status = .live nd) (d : NmDir) : slot.child? d = nd.child? d := by
  cases slot; cases h; rfl
theorem NmSlot.child?_of_retired {K : Type u} {slot : NmSlot K} {nd : NmNode K}
    (h : slot.status = .retired nd) (d : NmDir) : slot.child? d = nd.child? d := by
  cases slot; cases h; rfl

@[simp] theorem retireNmSlot_live {K : Type u} (nd : NmNode K) (v : ℕ) :
    retireNmSlot (NmSlot.mk (.live nd) v) = ⟨.retired nd, v⟩ := rfl
@[simp] theorem retireNmSlot_retired {K : Type u} (nd : NmNode K) (v : ℕ) :
    retireNmSlot (NmSlot.mk (.retired nd) v) = ⟨.retired nd, v⟩ := rfl
@[simp] theorem retireNmSlot_unallocated {K : Type u} (v : ℕ) :
    retireNmSlot (NmSlot.mk (.unallocated : NmSlotStatus K) v) = ⟨.unallocated, v⟩ := rfl
@[simp] theorem retireNmSlot_freed {K : Type u} (v : ℕ) :
    retireNmSlot (NmSlot.mk (.freed : NmSlotStatus K) v) = ⟨.freed, v⟩ := rfl

theorem retireNmSlot_status_of_live {K : Type u} {slot : NmSlot K} {nd : NmNode K}
    (h : slot.status = .live nd) : (retireNmSlot slot).status = .retired nd := by
  cases slot; cases h; rfl
theorem retireNmSlot_status_of_retired {K : Type u} {slot : NmSlot K} {nd : NmNode K}
    (h : slot.status = .retired nd) : (retireNmSlot slot).status = .retired nd := by
  cases slot; cases h; rfl
@[simp] theorem retireNmSlot_ver {K : Type u} (slot : NmSlot K) :
    (retireNmSlot slot).ver = slot.ver := by rcases slot with ⟨st, v⟩; cases st <;> rfl

@[simp] theorem setLiveChild_live {K : Type u} (nd : NmNode K) (v : ℕ) (d : NmDir) (e : NmEdge) :
    setLiveChild (NmSlot.mk (.live nd) v) d e = ⟨.live (nd.setChild d e), v⟩ := rfl
@[simp] theorem setLiveChild_retired {K : Type u} (nd : NmNode K) (v : ℕ)
    (d : NmDir) (e : NmEdge) :
    setLiveChild (NmSlot.mk (.retired nd) v) d e = ⟨.retired nd, v⟩ := rfl
@[simp] theorem setLiveChild_unallocated {K : Type u} (v : ℕ) (d : NmDir) (e : NmEdge) :
    setLiveChild (NmSlot.mk (.unallocated : NmSlotStatus K) v) d e = ⟨.unallocated, v⟩ := rfl
@[simp] theorem setLiveChild_freed {K : Type u} (v : ℕ) (d : NmDir) (e : NmEdge) :
    setLiveChild (NmSlot.mk (.freed : NmSlotStatus K) v) d e = ⟨.freed, v⟩ := rfl

theorem setLiveChild_status_of_live {K : Type u} {slot : NmSlot K} {nd : NmNode K}
    (h : slot.status = .live nd) (d : NmDir) (e : NmEdge) :
    (setLiveChild slot d e).status = .live (nd.setChild d e) := by cases slot; cases h; rfl
@[simp] theorem setLiveChild_ver {K : Type u} (slot : NmSlot K) (d : NmDir) (e : NmEdge) :
    (setLiveChild slot d e).ver = slot.ver := by rcases slot with ⟨st, v⟩; cases st <;> rfl

@[simp] theorem retireNmList_of_mem {K : Type u} (heap : ℕ → NmSlot K) {addrs : List ℕ} {a : ℕ}
    (h : a ∈ addrs) : retireNmList heap addrs a = retireNmSlot (heap a) := by
  simp [retireNmList, h]

@[simp] theorem retireNmList_of_not_mem {K : Type u} (heap : ℕ → NmSlot K) {addrs : List ℕ} {a : ℕ}
    (h : a ∉ addrs) : retireNmList heap addrs a = heap a := by
  simp [retireNmList, h]

theorem nmRootAddr_eq_zero : nmRootAddr = 0 := rfl

@[simp] theorem nmInitHeap_zero (K : Type u) :
    nmInitHeap K 0 =
      { status := .live (.internal none (NmEdge.clean 1) (NmEdge.clean 2)), ver := 1 } := rfl
@[simp] theorem nmInitHeap_one (K : Type u) :
    nmInitHeap K 1 = { status := .live (.leaf none), ver := 1 } := rfl
@[simp] theorem nmInitHeap_two (K : Type u) :
    nmInitHeap K 2 = { status := .live (.leaf none), ver := 1 } := rfl
@[simp] theorem nmInitHeap_of_ge_three (K : Type u) {a : ℕ} (h : 3 ≤ a) :
    nmInitHeap K a = { status := .unallocated, ver := 0 } := by
  rcases a with _ | _ | _ | k
  · omega
  · omega
  · omega
  · rfl

@[simp] theorem nmInit_heap (P K : Type u) : (nmInit P K).heap = nmInitHeap K := rfl
@[simp] theorem nmInit_hp (P K : Type u) (p : P) (i : Fin 5) : (nmInit P K).hp p i = none := rfl
@[simp] theorem nmInit_threads (P K : Type u) (p : P) : (nmInit P K).threads p = .idle := rfl

@[simp] theorem NmValidationMode.usesScotCheck_scot (e : NmEdge) :
    NmValidationMode.scot.usesScotCheck e = (e.flagged || e.tagged) := rfl
@[simp] theorem NmValidationMode.usesScotCheck_taggedOnly (e : NmEdge) :
    NmValidationMode.taggedOnly.usesScotCheck e = e.tagged := rfl
@[simp] theorem NmValidationMode.usesScotCheck_naive (e : NmEdge) :
    NmValidationMode.naive.usesScotCheck e = false := rfl

@[simp] theorem NmDerefAddrs_readChild {P K : Type u} (mode : NmValidationMode)
    (s : NmState P K) (p : P) (d : NmDir) :
    NmDerefAddrs mode s (.readChild p d) =
      match s.threads p with | .atNode _ _ _ _ _ curr => {curr} | _ => ∅ := rfl

@[simp] theorem NmDerefAddrs_validateChild {P K : Type u} (mode : NmValidationMode)
    (s : NmState P K) (p : P) :
    NmDerefAddrs mode s (.validateChild p) =
      match s.threads p with
      | .validate _ anc _ _ _ curr _ e => if mode.usesScotCheck e then {anc} else {curr}
      | _ => ∅ := rfl

@[simp] theorem NmDerefAddrs_start {P K : Type u} (mode : NmValidationMode) (s : NmState P K)
    (p : P) (k : K) : NmDerefAddrs mode s (.start p k) = ∅ := rfl
@[simp] theorem NmDerefAddrs_finish {P K : Type u} (mode : NmValidationMode) (s : NmState P K)
    (p : P) : NmDerefAddrs mode s (.finish p) = ∅ := rfl
@[simp] theorem NmDerefAddrs_insertLeaf {P K : Type u} (mode : NmValidationMode) (s : NmState P K)
    (p : P) (par : ℕ) (d : NmDir) (ni nl : ℕ) (rk k : K) :
    NmDerefAddrs mode s (.insertLeaf p par d ni nl rk k) = ∅ := rfl
@[simp] theorem NmDerefAddrs_flagLeaf {P K : Type u} (mode : NmValidationMode) (s : NmState P K)
    (p : P) (par : ℕ) (d : NmDir) : NmDerefAddrs mode s (.flagLeaf p par d) = ∅ := rfl
@[simp] theorem NmDerefAddrs_tagSibling {P K : Type u} (mode : NmValidationMode) (s : NmState P K)
    (p : P) (par : ℕ) (d : NmDir) : NmDerefAddrs mode s (.tagSibling p par d) = ∅ := rfl
@[simp] theorem NmDerefAddrs_unlinkTaggedChain {P K : Type u} (mode : NmValidationMode)
    (s : NmState P K) (p : P) (anc : ℕ) (d : NmDir) (c dl : List ℕ) (sv : ℕ) :
    NmDerefAddrs mode s (.unlinkTaggedChain p anc d c dl sv) = ∅ := rfl
@[simp] theorem NmDerefAddrs_reclaim {P K : Type u} (mode : NmValidationMode) (s : NmState P K)
    (a : ℕ) : NmDerefAddrs mode s (.reclaim a) = ∅ := rfl

end SemanticAPI

end Papers.arxiv_2504_06254
